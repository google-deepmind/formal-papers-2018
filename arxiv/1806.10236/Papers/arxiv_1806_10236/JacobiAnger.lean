module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongwan Haah, "Product Decomposition of
   Periodic Functions in Quantum Signal Processing", arXiv:1806.10236,
   https://arxiv.org/abs/1806.10236, DOI: https://doi.org/10.22331/q-2019-10-07-190. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_1806_10236.Laurent

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Hamiltonian Simulation and Jacobi–Anger Expansion (Section 5 of `arXiv:1806.10236`)

This module formalizes Section 5 (`main.tex:1073–1136`) of Jeongwan Haah, *Product Decomposition
of Periodic Functions in Quantum Signal Processing* (`arXiv:1806.10236`):

- `besselJ_nat_eq_tsum`: series representation of $J_n(\tau)$ from Mathlib's `Complex.besselJ`;
- `jacobiAnger_expansion`: $\exp(\tau(z - z^{-1})/2) = \sum_{k \in \mathbb{Z}} J_k(\tau) z^k$
  (`eq:JacobiAnger`, `main.tex:1075–1077`) together with absolute summability;
- `besselJ_symm_neg_arg` and `besselJ_symm_neg_index` (recalling `Complex.besselJ_int_neg` and
  `Complex.besselJ_neg_int`, `main.tex:1083–1084`);
- `norm_besselJ_le_one` and `besselJ_decay_bound`: $|J_k(\tau)| \le (e |\tau| / (2|k|))^{|k|}$
  (`eq:JAbound`, `main.tex:1109`);
- `jacobiAngerPartialA`, `jacobiAngerPartialB`, purity, degree bounds, and
  `jacobiAnger_truncation_bound` (`main.tex:1120–1136`).
-/

public section

namespace Papers.arxiv_1806_10236

open LaurentPolynomial

/-- Series representation of `Complex.besselJ (n : ℂ) τ` for natural index $n$. -/
theorem besselJ_nat_eq_tsum (n : ℕ) (τ : ℂ) :
    Complex.besselJ (n : ℂ) τ =
      ∑' m : ℕ, ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
        (τ / 2) ^ (2 * m + n) := by
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_natCast]
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [smul_eq_mul, Complex.regularizedHGFunCoeff, Multiset.map_zero,
    Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have hGamma : Complex.Gamma ((n : ℂ) + 1 + (m : ℂ)) = ((m + n).factorial : ℂ) := by
    have hadd : (n : ℂ) + 1 + (m : ℂ) = ((m + n : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_nat_eq_factorial]
  rw [hGamma]
  have hpow : (-((τ / 2) ^ 2)) ^ m = (-1 : ℂ) ^ m * (τ / 2) ^ (2 * m) := by
    rw [show -((τ / 2) ^ 2) = (-1 : ℂ) * (τ / 2) ^ 2 by ring, mul_pow, ← pow_mul]
  rw [hpow, pow_add]
  ring

/-- Helper: summability of the two-index product expansion of $\exp(\tau(z - z^{-1})/2)$. -/
private theorem summable_norm_exp_pair (τ z : ℂ) :
    Summable fun x : ℕ × ℕ ↦
      ‖(((τ / 2) * z) ^ x.1 / (x.1.factorial : ℂ)) *
        ((-(τ / 2) * z⁻¹) ^ x.2 / (x.2.factorial : ℂ))‖ := by
  have h1 : Summable fun p : ℕ ↦ ‖((τ / 2) * z) ^ p / (p.factorial : ℂ)‖ := by
    simpa [norm_div, norm_pow, Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖(τ / 2) * z‖
  have h2 : Summable fun q : ℕ ↦ ‖(-(τ / 2) * z⁻¹) ^ q / (q.factorial : ℂ)‖ := by
    simpa [norm_div, norm_pow, Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖-(τ / 2) * z⁻¹‖
  simpa only [norm_mul] using h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

/-- Equivalence between `(k : ℤ) × ℕ` and `ℕ × ℕ` pairing `(p, q)` with `(p - q, min p q)`. -/
private def intNatEquiv : (Σ _ : ℤ, ℕ) ≃ ℕ × ℕ where
  toFun
    | ⟨Int.ofNat n, m⟩ => (m + n, m)
    | ⟨Int.negSucc n, m⟩ => (m, m + n + 1)
  invFun pq := ⟨(pq.1 : ℤ) - (pq.2 : ℤ), min pq.1 pq.2⟩
  left_inv
    | ⟨Int.ofNat n, m⟩ => by
      dsimp only
      have hsub : ((m + n : ℕ) : ℤ) - (m : ℤ) = Int.ofNat n := by
        rw [Int.ofNat_eq_natCast]; omega
      have hmin : min (m + n) m = m := Nat.min_eq_right (Nat.le_add_right m n)
      exact Sigma.ext hsub (heq_of_eq hmin)
    | ⟨Int.negSucc n, m⟩ => by
      dsimp only
      have hsub : (m : ℤ) - ((m + n + 1 : ℕ) : ℤ) = Int.negSucc n := by
        rw [Int.negSucc_eq]; omega
      have hmin : min m (m + n + 1) = m := Nat.min_eq_left (by omega)
      exact Sigma.ext hsub (heq_of_eq hmin)
  right_inv := fun ⟨p, q⟩ ↦ by
    dsimp only
    rcases le_or_gt q p with hqp | hpq
    · have hsub : (p : ℤ) - (q : ℤ) = Int.ofNat (p - q) := by
        rw [Int.ofNat_eq_natCast]; omega
      have hmin : min p q = q := Nat.min_eq_right hqp
      rw [hsub, hmin]
      dsimp only
      exact Prod.ext (by omega) rfl
    · have hsub : (p : ℤ) - (q : ℤ) = Int.negSucc (q - p - 1) := by
        rw [Int.negSucc_eq]; omega
      have hmin : min p q = p := Nat.min_eq_left hpq.le
      rw [hsub, hmin]
      dsimp only
      exact Prod.ext rfl (by omega)

/-- **Jacobi–Anger Expansion (`eq:JacobiAnger`, `main.tex:1075–1077`)**:
For all $\tau \in \mathbb{C}$ and $z \in \mathbb{C} \setminus \{0\}$, the series
$\sum_{k \in \mathbb{Z}} J_k(\tau) z^k$ is absolutely summable and equals
$\exp(\tau (z - z^{-1}) / 2)$. -/
theorem jacobiAnger_expansion (τ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun k : ℤ ↦ ‖Complex.besselJ (k : ℂ) τ * z ^ k‖) ∧
    Complex.exp (τ * (z - z⁻¹) / 2) = ∑' k : ℤ, Complex.besselJ (k : ℂ) τ * z ^ k := by
  let F : ℕ × ℕ → ℂ := fun x ↦
    (((τ / 2) * z) ^ x.1 / (x.1.factorial : ℂ)) *
      ((-(τ / 2) * z⁻¹) ^ x.2 / (x.2.factorial : ℂ))
  have hF_norm : Summable (fun x : ℕ × ℕ ↦ ‖F x‖) := summable_norm_exp_pair τ z
  have hF_sigma_norm : Summable (fun s : Σ _ : ℤ, ℕ ↦ ‖F (intNatEquiv s)‖) :=
    (intNatEquiv.summable_iff (f := fun x ↦ ‖F x‖)).mpr hF_norm
  have hF_sigma : Summable (fun s : Σ _ : ℤ, ℕ ↦ F (intNatEquiv s)) :=
    hF_sigma_norm.of_norm
  have hfiber : ∀ k : ℤ, ∑' m : ℕ, F (intNatEquiv ⟨k, m⟩) = Complex.besselJ (k : ℂ) τ * z ^ k := by
    intro k
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, besselJ_nat_eq_tsum n τ,
        ← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      simp only [F, intNatEquiv, Equiv.coe_fn_mk]
      have hzpow : z ^ (m + n) * (z⁻¹) ^ m = z ^ n := by
        rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
      have hneg : (-(τ / 2) * z⁻¹) ^ m = (-1 : ℂ) ^ m * (τ / 2) ^ m * (z⁻¹) ^ m := by
        rw [show -(τ / 2) * z⁻¹ = (-1 : ℂ) * (τ / 2) * z⁻¹ by ring, mul_pow, mul_pow]
      rw [mul_pow, hneg]
      calc
        (τ / 2) ^ (m + n) * z ^ (m + n) / ((m + n).factorial : ℂ) *
            ((-1 : ℂ) ^ m * (τ / 2) ^ m * (z⁻¹) ^ m / (m.factorial : ℂ))
            = ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
              ((τ / 2) ^ (m + n) * (τ / 2) ^ m) * (z ^ (m + n) * (z⁻¹) ^ m) := by ring
        _ = ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
              (τ / 2) ^ (2 * m + n) * z ^ n := by
              rw [← pow_add, show m + n + m = 2 * m + n by omega, hzpow]
    | negSucc n =>
      set r : ℕ := n + 1
      have hcast : (Int.negSucc n : ℂ) = -((r : ℤ) : ℂ) := by
        rw [Int.negSucc_eq]; push_cast [r]; ring
      have hzpow_neg : z ^ Int.negSucc n = (z⁻¹) ^ r := by
        rw [Int.negSucc_eq, show -((n : ℤ) + 1) = -(r : ℤ) by omega, zpow_neg, zpow_natCast,
          inv_pow]
      rw [hcast, Complex.besselJ_neg_int (r : ℤ) τ, Int.cast_natCast, zpow_natCast,
        besselJ_nat_eq_tsum r τ, hzpow_neg, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      simp only [F, intNatEquiv, Equiv.coe_fn_mk]
      have hzpow : z ^ m * (z⁻¹) ^ (m + r) = (z⁻¹) ^ r := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
      have hneg : (-(τ / 2) * z⁻¹) ^ (m + r) =
          (-1 : ℂ) ^ (m + r) * (τ / 2) ^ (m + r) * (z⁻¹) ^ (m + r) := by
        rw [show -(τ / 2) * z⁻¹ = (-1 : ℂ) * (τ / 2) * z⁻¹ by ring, mul_pow, mul_pow]
      have hmr : m + n + 1 = m + r := by omega
      rw [hmr, mul_pow, hneg]
      calc
        (τ / 2) ^ m * z ^ m / (m.factorial : ℂ) *
            ((-1 : ℂ) ^ (m + r) * (τ / 2) ^ (m + r) * (z⁻¹) ^ (m + r) / ((m + r).factorial : ℂ))
            = (-1 : ℂ) ^ r *
              (((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + r).factorial : ℂ))) *
                ((τ / 2) ^ m * (τ / 2) ^ (m + r))) * (z ^ m * (z⁻¹) ^ (m + r)) := by
              rw [pow_add]; ring
        _ = (-1 : ℂ) ^ r *
              (((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + r).factorial : ℂ))) *
                (τ / 2) ^ (2 * m + r)) * (z⁻¹) ^ r := by
              rw [← pow_add, show m + (m + r) = 2 * m + r by omega, hzpow]
  have hnorm_sum : Summable (fun k : ℤ ↦ ‖Complex.besselJ (k : ℂ) τ * z ^ k‖) := by
    have hsigma_outer : Summable (fun k : ℤ ↦ ∑' m : ℕ, ‖F (intNatEquiv ⟨k, m⟩)‖) :=
      hF_sigma_norm.sigma
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsigma_outer
    rw [← hfiber k]
    exact norm_tsum_le_tsum_norm (hF_sigma_norm.comp_injective (sigma_mk_injective (i := k)))
  have hexp : Complex.exp (τ * (z - z⁻¹) / 2) = ∑' k : ℤ, Complex.besselJ (k : ℂ) τ * z ^ k := by
    have hsplit : τ * (z - z⁻¹) / 2 = (τ / 2) * z + (-(τ / 2) * z⁻¹) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have h1 : Summable fun p : ℕ ↦ ‖((τ / 2) * z) ^ p / (p.factorial : ℂ)‖ := by
      simpa [norm_div, norm_pow, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖(τ / 2) * z‖
    have h2 : Summable fun q : ℕ ↦ ‖(-(τ / 2) * z⁻¹) ^ q / (q.factorial : ℂ)‖ := by
      simpa [norm_div, norm_pow, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖-(τ / 2) * z⁻¹‖
    rw [tsum_mul_tsum_of_summable_norm h1 h2]
    change ∑' x : ℕ × ℕ, F x = _
    rw [← intNatEquiv.tsum_eq F,
      hF_sigma.tsum_sigma' (fun b ↦ hF_sigma.comp_injective (sigma_mk_injective (i := b)))]
    exact tsum_congr hfiber
  exact ⟨hnorm_sum, hexp⟩

/-- Symmetry $J_k(-\tau) = (-1)^k J_k(\tau)$ (`main.tex:1083`), recalling Mathlib. -/
theorem besselJ_symm_neg_arg (k : ℤ) (τ : ℂ) :
    Complex.besselJ (k : ℂ) (-τ) = (-1) ^ k * Complex.besselJ (k : ℂ) τ :=
  Complex.besselJ_int_neg k τ

/-- Symmetry $J_{-k}(\tau) = (-1)^k J_k(\tau)$ (`main.tex:1084`), recalling Mathlib. -/
theorem besselJ_symm_neg_index (k : ℤ) (τ : ℂ) :
    Complex.besselJ (-(k : ℂ)) τ = (-1) ^ k * Complex.besselJ (k : ℂ) τ :=
  Complex.besselJ_neg_int k τ

/-- For integer $k$ and real $\tau$, $J_k(\tau)$ is real. -/
theorem besselJ_int_real_im (k : ℤ) (τ : ℝ) : (Complex.besselJ (k : ℂ) (τ : ℂ)).im = 0 := by
  have hnat : ∀ n : ℕ, (Complex.besselJ (n : ℂ) (τ : ℂ)).im = 0 := by
    intro n
    rw [besselJ_nat_eq_tsum n (τ : ℂ)]
    have hterm_real : ∀ m : ℕ,
        (((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
          ((τ : ℂ) / 2) ^ (2 * m + n)).im = 0 := by
      intro m
      have hcast :
          ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
            ((τ : ℂ) / 2) ^ (2 * m + n) =
          ((((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + n).factorial : ℝ))) *
            (τ / 2) ^ (2 * m + n) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hconj : starRingEnd ℂ (∑' m : ℕ,
        ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
          ((τ : ℂ) / 2) ^ (2 * m + n)) =
        ∑' m : ℕ,
          ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))) *
            ((τ : ℂ) / 2) ^ (2 * m + n) := by
      rw [Complex.conj_tsum]
      refine tsum_congr fun m ↦ Complex.conj_eq_iff_im.mpr (hterm_real m)
    exact Complex.conj_eq_iff_im.mp hconj
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hnat n
  | negSucc n =>
    set r : ℕ := n + 1
    have hcast : (Int.negSucc n : ℂ) = -((r : ℤ) : ℂ) := by
      rw [Int.negSucc_eq]; push_cast [r]; ring
    rw [hcast, Complex.besselJ_neg_int (r : ℤ) (τ : ℂ), Int.cast_natCast, zpow_natCast]
    have hsign : ((-1 : ℂ) ^ r) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by push_cast; rfl
    rw [hsign, Complex.im_ofReal_mul, hnat r, mul_zero]

/-- Discrete root-of-unity orthogonality sum. -/
theorem sum_root_of_unity_eq {M : ℕ} (hM : 0 < M) (d : ℤ) :
    (∑ j ∈ Finset.range M,
      Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I) ^ d) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  set ω : ℂ := Complex.exp ((2 * Real.pi / (M : ℝ) : ℝ) * Complex.I)
  have hterm : ∀ j : ℕ,
      Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I) ^ d =
        (ω ^ d) ^ j := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, mul_comm d (j : ℤ), zpow_mul, zpow_natCast]
    congr 1
    simp only [ω, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hωM : ω ^ ((M : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, ← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          (2 * Real.pi : ℂ) * Complex.I := by
        have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hM0]
      rw [harg, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hωM]
  · have hωd_ne : ω ^ d ≠ 1 := by
      intro h1
      have hexp : ω ^ d =
          Complex.exp (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
        simp only [ω, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      rw [hexp, Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hre := congr_arg Complex.im hq
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have him1 : ((((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)).im =
          2 * Real.pi * (d : ℝ) / (M : ℝ) := by simp
      have him2 : ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
          (q : ℝ) * (2 * Real.pi) := by
        have : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      rw [him1, him2] at hre
      have hd_eq : (d : ℝ) = (M : ℝ) * (q : ℝ) := by
        have h1' : 2 * Real.pi * (d : ℝ) = 2 * Real.pi * ((M : ℝ) * (q : ℝ)) := by
          have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
          have := (div_eq_iff hM0).mp hre
          linarith
        exact mul_left_cancel₀ (ne_of_gt hpi) h1'
      have hd_int : d = (M : ℤ) * q := by exact_mod_cast hd_eq
      exact hdvd ⟨q, hd_int⟩
    have hgeom := geom_sum_mul (ω ^ d) M
    have hpowM : (ω ^ d) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm d (M : ℤ), zpow_mul, zpow_natCast,
        ← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          (2 * Real.pi : ℂ) * Complex.I := by
        have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hM0]
      rw [harg, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hpowM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωd_ne)

/-- Helper: saddle-point / circle-radius bound on `‖Complex.besselJ k τ‖` for any radius $R > 0$
via discrete roots-of-unity averaging of the Jacobi–Anger expansion (`main.tex:1098–1109`). -/
private theorem norm_besselJ_le_of_radius (k : ℤ) (τ : ℝ) {R : ℝ} (hR : 0 < R) :
    ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤
      R ^ (-k) * Real.exp (|τ / 2 * (R - R⁻¹)|) := by
  set B : ℝ := R ^ (-k) * Real.exp (|τ / 2 * (R - R⁻¹)|)
  let term : ℕ → ℕ → ℂ := fun M j ↦
    let z : ℂ := (R : ℂ) * Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I)
    z ^ (-k) * Complex.exp ((τ : ℂ) * (z - z⁻¹) / 2)
  have havg_bound : ∀ M : ℕ, 0 < M → ‖(M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j‖ ≤ B := by
    intro M hM
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsum_le : ‖∑ j ∈ Finset.range M, term M j‖ ≤ (M : ℝ) * B := by
      calc
        ‖∑ j ∈ Finset.range M, term M j‖ ≤ ∑ j ∈ Finset.range M, ‖term M j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range M, B := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [term]
          set θ : ℝ := 2 * Real.pi * (j : ℝ) / (M : ℝ)
          set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
          have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          have hnorm_z : ‖(R : ℂ) * u‖ = R := by
            rw [norm_mul, Complex.norm_of_nonneg hR.le, hu_norm, mul_one]
          have hre_arg :
              ((τ : ℂ) * ((R : ℂ) * u - ((R : ℂ) * u)⁻¹) / 2).re =
                τ / 2 * (R - R⁻¹) * Real.cos θ := by
            have hu_inv : u⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
              rw [← Complex.exp_neg]; congr 1; ring
            have hu_re : u.re = Real.cos θ := by
              dsimp only [u]
              rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
                ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im]
              ring
            have hu_inv_re : (u⁻¹).re = Real.cos θ := by
              rw [hu_inv, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
                ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, Real.cos_neg]
              ring
            rw [mul_inv, show ((R : ℂ)⁻¹) = ((R⁻¹ : ℝ) : ℂ) by simp,
              show (τ : ℂ) * ((R : ℂ) * u - (R⁻¹ : ℝ) * u⁻¹) / 2 =
                ((τ / 2 : ℝ) : ℂ) * ((R : ℂ) * u - ((R⁻¹ : ℝ) : ℂ) * u⁻¹) by push_cast; ring,
              Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul,
              Complex.re_ofReal_mul, hu_re, hu_inv_re]
            ring
          rw [norm_mul, norm_zpow, hnorm_z, Complex.norm_exp, hre_arg]
          refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hR.le (-k))
          apply Real.exp_le_exp.mpr
          have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          calc
            τ / 2 * (R - R⁻¹) * Real.cos θ
                ≤ |τ / 2 * (R - R⁻¹) * Real.cos θ| := le_abs_self _
            _ = |τ / 2 * (R - R⁻¹)| * |Real.cos θ| := abs_mul _ _
            _ ≤ |τ / 2 * (R - R⁻¹)| * 1 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
            _ = |τ / 2 * (R - R⁻¹)| := mul_one _
        _ = (M : ℝ) * B := by simp
    calc
      (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, term M j‖ ≤ (M : ℝ)⁻¹ * ((M : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hMpos.le)
      _ = B := by field_simp [ne_of_gt hMpos]
  have hsumR : Summable (fun m : ℤ ↦ ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖) :=
    (jacobiAnger_expansion (τ : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hR))).1
  have hdiff_le : ∀ M : ℕ, 0 < M →
      ‖(M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j - Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤
      R ^ (-k) * ∑' m : ℤ,
        if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
          ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖
        else 0 := by
    intro M hM
    have hexpand : ∀ j ∈ Finset.range M,
        term M j = ∑' m : ℤ, Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) *
          Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I) ^ (m - k) := by
      intro j _
      dsimp only [term]
      set u : ℂ := Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I)
      have hu0 : u ≠ 0 := Complex.exp_ne_zero _
      have hz0 : (R : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)) hu0
      rw [(jacobiAnger_expansion (τ : ℂ) hz0).2, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [mul_zpow, mul_zpow, zpow_sub₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)),
        zpow_sub₀ hu0, zpow_neg, zpow_neg, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hsumm_j : ∀ j ∈ Finset.range M,
        Summable fun m : ℤ ↦ Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) *
          Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I) ^ (m - k) := by
      intro j _
      apply Summable.of_norm
      have hscale : Summable fun m : ℤ ↦
          R ^ (-k) * ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ :=
        hsumR.mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hscale
      have hu_norm : ‖Complex.exp ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, hu_norm, one_zpow, mul_one,
        Complex.norm_of_nonneg hR.le, zpow_sub₀ (ne_of_gt hR), norm_mul, norm_zpow,
        Complex.norm_of_nonneg hR.le, zpow_neg, div_eq_inv_mul]
      exact le_of_eq (by ring)
    have havg_tsum :
        (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j =
        ∑' m : ℤ,
          if (M : ℤ) ∣ (m - k) then
            Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k)
          else 0 := by
      rw [Finset.sum_congr rfl hexpand, ← Summable.tsum_finsetSum hsumm_j, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [← Finset.mul_sum, sum_root_of_unity_eq hM (m - k)]
      split_ifs with hdvd
      · have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hM0]
      · simp
    rw [havg_tsum]
    have hsumm_filt : Summable fun m : ℤ ↦
        if (M : ℤ) ∣ (m - k) then Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) else 0 := by
      apply Summable.of_norm
      have hscale : Summable fun m : ℤ ↦
          R ^ (-k) * ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ :=
        hsumR.mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hscale
      split_ifs
      · rw [norm_mul, zpow_sub₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)), norm_div,
          norm_mul, norm_zpow, norm_zpow, Complex.norm_of_nonneg hR.le, zpow_neg,
          div_eq_inv_mul]
        exact le_of_eq (by ring)
      · rw [norm_zero]
        exact mul_nonneg (zpow_nonneg hR.le (-k)) (norm_nonneg _)
    have hsingle_summ : Summable fun m : ℤ ↦
        if m = k then Complex.besselJ (k : ℂ) (τ : ℂ) else 0 :=
      summable_of_ne_finset_zero (s := {k}) fun m hm ↦ by
        rw [Finset.mem_singleton] at hm; simp [hm]
    have hpeel :
        (∑' m : ℤ, if (M : ℤ) ∣ (m - k) then
            Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) else 0) -
          Complex.besselJ (k : ℂ) (τ : ℂ) =
        ∑' m : ℤ, if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
            Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) else 0 := by
      have hsingle : Complex.besselJ (k : ℂ) (τ : ℂ) =
          ∑' m : ℤ, if m = k then Complex.besselJ (k : ℂ) (τ : ℂ) else 0 := by
        rw [tsum_ite_eq]
      conv_lhs => rw [hsingle]
      rw [← hsumm_filt.tsum_sub hsingle_summ]
      refine tsum_congr fun m ↦ ?_
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk]
    rw [hpeel]
    have hsumm_tail_norm : Summable fun m : ℤ ↦
        ‖if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
          Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) else 0‖ := by
      have hscale : Summable fun m : ℤ ↦
          R ^ (-k) * ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ :=
        hsumR.mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hscale
      split_ifs
      · rw [norm_mul, zpow_sub₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)), norm_div,
          norm_mul, norm_zpow, norm_zpow, Complex.norm_of_nonneg hR.le, zpow_neg,
          div_eq_inv_mul]
        exact le_of_eq (by ring)
      · rw [norm_zero]
        exact mul_nonneg (zpow_nonneg hR.le (-k)) (norm_nonneg _)
    calc
      ‖∑' m : ℤ, if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
          Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) else 0‖
          ≤ ∑' m : ℤ, ‖if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
              Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ (m - k) else 0‖ :=
            norm_tsum_le_tsum_norm hsumm_tail_norm
      _ = R ^ (-k) * ∑' m : ℤ,
            if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
              ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖
            else 0 := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          split_ifs
          · rw [norm_mul, zpow_sub₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)), norm_div,
              norm_mul, norm_zpow, norm_zpow, Complex.norm_of_nonneg hR.le, zpow_neg,
              div_eq_inv_mul]
            ring
          · simp
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hRk_pos : 0 < R ^ (-k) := zpow_pos hR (-k)
  have hlt : (∑' m : ℤ, ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖) - δ / R ^ (-k) <
      ∑' m : ℤ, ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ := by
    linarith [div_pos hδ hRk_pos]
  obtain ⟨s, hs⟩ := ((tendsto_order.mp hsumR.hasSum).1 _ hlt).exists
  set M : ℕ := s.sup (fun m ↦ (m - k).natAbs) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have htail_le :
      (∑' m : ℤ, if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
          ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ else 0) ≤
        δ / R ^ (-k) := by
    have hdisj : ∀ m ∈ s, ¬((M : ℤ) ∣ (m - k) ∧ m ≠ k) := by
      rintro m hm ⟨hdvd, hne⟩
      have hle_abs : (m - k).natAbs < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℤ ↦ (x - k).natAbs) hm)
      have hpos_abs : 0 < (m - k).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hM_le : M ≤ (m - k).natAbs := Nat.le_of_dvd hpos_abs (Int.ofNat_dvd_left.mp hdvd)
      omega
    have hle_compl :
        (∑' m : ℤ, if (M : ℤ) ∣ (m - k) ∧ m ≠ k then
            ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ else 0) ≤
        ∑' m : ℤ, if m ∉ s then
            ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ else 0 := by
      apply Summable.tsum_le_tsum
      · intro m
        by_cases hm : m ∈ s
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hdisj m hm)),
            ite_eq_right_iff.mpr (fun h ↦ absurd hm h)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
          split_ifs
          · exact le_rfl
          · exact norm_nonneg _
      · exact hsumR.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
      · exact hsumR.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
    have hcompl_eq :
        (∑' m : ℤ, if m ∉ s then
            ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ else 0) =
        (∑' m : ℤ, ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖) -
          ∑ m ∈ s, ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ := by
      have hs_eq : (∑ m ∈ s, ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖) =
          ∑' m : ℤ, if m ∈ s then ‖Complex.besselJ (m : ℂ) (τ : ℂ) * (R : ℂ) ^ m‖ else 0 := by
        rw [tsum_eq_sum (s := s) (fun m hm ↦ by simp [hm])]
        exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
      rw [hs_eq, ← hsumR.tsum_sub (summable_of_ne_finset_zero (s := s) (fun m hm ↦ by simp [hm]))]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ s <;> simp [hm]
    linarith [hle_compl, hcompl_eq, hs]
  have h1 := havg_bound M hM_pos
  have h2 := hdiff_le M hM_pos
  have htri : ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤
      ‖(M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j‖ +
      ‖(M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j - Complex.besselJ (k : ℂ) (τ : ℂ)‖ := by
    have := norm_sub_le ((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j)
      ((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, term M j - Complex.besselJ (k : ℂ) (τ : ℂ))
    simpa only [sub_sub_cancel] using this
  have hprod : R ^ (-k) * (δ / R ^ (-k)) = δ := mul_div_cancel₀ δ (ne_of_gt hRk_pos)
  nlinarith [htri, h1, h2, mul_le_mul_of_nonneg_left htail_le hRk_pos.le, hprod]

/-- Uniform bound $|J_k(\tau)| \le 1$ for all $k \in \mathbb{Z}$ and $\tau \in \mathbb{R}$. -/
theorem norm_besselJ_le_one (k : ℤ) (τ : ℝ) : ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤ 1 := by
  have h := norm_besselJ_le_of_radius k τ (R := 1) one_pos
  simpa using h

/-- **Superexponential Bessel Decay Bound (`eq:JAbound`, `main.tex:1109`)**:
For every nonzero integer $k$ and every real $\tau$,
$|J_k(\tau)| \le (e |\tau| / (2 |k|))^{|k|}$. -/
theorem besselJ_decay_bound {k : ℤ} (hk : k ≠ 0) (τ : ℝ) :
    ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤
      (Real.exp 1 * |τ| / (2 * (k.natAbs : ℝ))) ^ k.natAbs := by
  set n : ℕ := k.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr hk
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_eq : ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ =
      ‖Complex.besselJ (n : ℂ) ((|τ| : ℝ) : ℂ)‖ := by
    have hk_eq : ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ = ‖Complex.besselJ (n : ℂ) (τ : ℂ)‖ := by
      rcases Int.natAbs_eq k with hpos | hneg
      · rw [hpos, Int.cast_natCast]
      · rw [hneg, Int.cast_neg, Int.cast_natCast]
        have h := Complex.besselJ_neg_int (n : ℤ) (τ : ℂ)
        rw [Int.cast_natCast] at h
        rw [h, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    rw [hk_eq]
    rcases le_or_gt 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ]
    · rw [abs_of_neg hτ, Complex.ofReal_neg]
      have h := Complex.besselJ_int_neg (n : ℤ) (τ : ℂ)
      rw [Int.cast_natCast] at h
      rw [h, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  rw [hnorm_eq]
  set t : ℝ := |τ|
  by_cases ht0 : t = 0
  · rw [ht0, Complex.ofReal_zero, Complex.besselJ_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Nat.cast_eq_zero.mp h) (Nat.pos_iff_ne_zero.mp hn))]
    simp
  have ht_pos : 0 < t := lt_of_le_of_ne (abs_nonneg τ) (Ne.symm ht0)
  by_cases hregime : t < 2 * (n : ℝ)
  · set R : ℝ := 2 * (n : ℝ) / t
    have hR_gt1 : 1 < R := (one_lt_div ht_pos).mpr hregime
    have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
    have hbound := norm_besselJ_le_of_radius (n : ℤ) t hR_pos
    rw [Int.cast_natCast] at hbound
    have hexp_le : |t / 2 * (R - R⁻¹)| ≤ (n : ℝ) := by
      have hRsub_pos : 0 < R - R⁻¹ := by
        have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt1
        linarith
      rw [abs_of_pos (mul_pos (half_pos ht_pos) hRsub_pos)]
      have hinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      have htR : t / 2 * R = (n : ℝ) := by
        dsimp only [R]; field_simp [ne_of_gt ht_pos]
      nlinarith
    calc
      ‖Complex.besselJ (n : ℂ) (t : ℂ)‖
          ≤ R ^ (-(n : ℤ)) * Real.exp (|t / 2 * (R - R⁻¹)|) := hbound
      _ ≤ R ^ (-(n : ℤ)) * Real.exp (n : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (zpow_nonneg hR_pos.le _)
      _ = (Real.exp 1 * t / (2 * (n : ℝ))) ^ n := by
            rw [zpow_neg, zpow_natCast, show Real.exp (n : ℝ) = Real.exp 1 ^ n by
              rw [← Real.exp_nat_mul, mul_one], ← inv_pow, ← mul_pow]
            congr 1
            dsimp only [R]
            field_simp [ne_of_gt ht_pos, ne_of_gt hnR]
  · push Not at hregime
    have hge1 : 1 ≤ Real.exp 1 * t / (2 * (n : ℝ)) := by
      have h1 : 1 ≤ t / (2 * (n : ℝ)) := (one_le_div (by positivity)).mpr hregime
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      rw [mul_div_assoc]
      nlinarith
    exact (norm_besselJ_le_one (n : ℤ) t).trans (one_le_pow₀ hge1)

/-- Reciprocal (even-index) partial sum $\tilde{A}(z)$ of the Jacobi–Anger expansion
(`main.tex:1124`). -/
noncomputable def jacobiAngerPartialA (τ : ℝ) (N : ℕ) : ℂ[T;T⁻¹] :=
  ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Even,
    LaurentPolynomial.C (Complex.besselJ (k : ℂ) (τ : ℂ)) * LaurentPolynomial.T k

/-- Anti-reciprocal (odd-index) partial sum $\tilde{B}(z)$ of the Jacobi–Anger expansion
(`main.tex:1126`), satisfying $\tilde{A}(z) + i \tilde{B}(z) = \sum_{|k| \le N} J_k(\tau) z^k$. -/
noncomputable def jacobiAngerPartialB (τ : ℝ) (N : ℕ) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C (-Complex.I) *
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd,
      LaurentPolynomial.C (Complex.besselJ (k : ℂ) (τ : ℂ)) * LaurentPolynomial.T k

/-- Helper: coefficient of a finite sum of `C (f j) * T j`. -/
private theorem coeff_sum_C_mul_T (s : Finset ℤ) (f : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, LaurentPolynomial.C (f j) * LaurentPolynomial.T j).coeff k =
      if k ∈ s then f k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change (LaurentPolynomial.C (f a) * LaurentPolynomial.T a).coeff k +
      (∑ j ∈ s, LaurentPolynomial.C (f j) * LaurentPolynomial.T j).coeff k = _
    rw [ih, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · simp [Ne.symm hka, hka]

/-- `jacobiAngerPartialA τ N` is pure real reciprocal of degree $\le N$ (`main.tex:1124, 1139`). -/
theorem jacobiAngerPartialA_properties (τ : ℝ) (N : ℕ) :
    HasLaurentDegreeLe N (jacobiAngerPartialA τ N) ∧
    IsRealLaurent (jacobiAngerPartialA τ N) ∧
    IsReciprocal (jacobiAngerPartialA τ N) ∧
    IsPureLaurent (jacobiAngerPartialA τ N) := by
  have hcoeff : ∀ k : ℤ, (jacobiAngerPartialA τ N).coeff k =
      if k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Even then
        Complex.besselJ (k : ℂ) (τ : ℂ) else 0 :=
    coeff_sum_C_mul_T _ _
  have hdeg : HasLaurentDegreeLe N (jacobiAngerPartialA τ N) := by
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [hcoeff]
    refine ite_eq_right_iff.mpr fun hmem ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have : |k| ≤ (N : ℤ) := abs_le.mpr hmem.1
    linarith
  have hreal : IsRealLaurent (jacobiAngerPartialA τ N) := by
    rw [isRealLaurent_iff]
    intro k
    rw [hcoeff]
    split_ifs
    · exact besselJ_int_real_im k τ
    · simp
  have hrec : IsReciprocal (jacobiAngerPartialA τ N) := by
    rw [isReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, hcoeff, hcoeff]
    have hmem_iff : -k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Even ↔
        k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Even := by
      simp only [Finset.mem_filter, Finset.mem_Icc, even_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩
    by_cases hk : k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Even
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mpr hk) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      have hev : Even k := (Finset.mem_filter.mp hk).2
      rw [Int.cast_neg, Complex.besselJ_neg_int k (τ : ℂ), hev.neg_one_zpow, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mp h) hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  exact ⟨hdeg, hreal, hrec,
    ⟨isRealOnCircle_of_isReal_of_isReciprocal hreal hrec, Or.inl ⟨hreal, hrec⟩⟩⟩

/-- `jacobiAngerPartialB τ N` is pure anti-reciprocal real-on-circle of degree $\le N$
(`main.tex:1126, 1139`). -/
theorem jacobiAngerPartialB_properties (τ : ℝ) (N : ℕ) :
    HasLaurentDegreeLe N (jacobiAngerPartialB τ N) ∧
    IsRealLaurent (LaurentPolynomial.C Complex.I * jacobiAngerPartialB τ N) ∧
    IsAntiReciprocal (LaurentPolynomial.C Complex.I * jacobiAngerPartialB τ N) ∧
    IsPureLaurent (jacobiAngerPartialB τ N) := by
  set S : ℂ[T;T⁻¹] := ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd,
    LaurentPolynomial.C (Complex.besselJ (k : ℂ) (τ : ℂ)) * LaurentPolynomial.T k
  have hIS : LaurentPolynomial.C Complex.I * jacobiAngerPartialB τ N = S := by
    rw [jacobiAngerPartialB, ← mul_assoc, ← map_mul, mul_neg, Complex.I_mul_I, neg_neg,
      map_one, one_mul]
  have hScoeff : ∀ k : ℤ, S.coeff k =
      if k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd then
        Complex.besselJ (k : ℂ) (τ : ℂ) else 0 :=
    coeff_sum_C_mul_T _ _
  have hSdeg : HasLaurentDegreeLe N S := by
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [hScoeff]
    refine ite_eq_right_iff.mpr fun hmem ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have : |k| ≤ (N : ℤ) := abs_le.mpr hmem.1
    linarith
  have hdeg : HasLaurentDegreeLe N (jacobiAngerPartialB τ N) :=
    hasLaurentDegreeLe_C_mul (-Complex.I) hSdeg
  have hreal : IsRealLaurent S := by
    rw [isRealLaurent_iff]
    intro k
    rw [hScoeff]
    split_ifs
    · exact besselJ_int_real_im k τ
    · simp
  have hanti : IsAntiReciprocal S := by
    rw [isAntiReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply]
    change S.coeff (-k) = -(S.coeff k)
    rw [hScoeff, hScoeff]
    have hmem_iff : -k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd ↔
        k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc, odd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩
    by_cases hk : k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mpr hk) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      have hodd : Odd k := (Finset.mem_filter.mp hk).2
      rw [Int.cast_neg, Complex.besselJ_neg_int k (τ : ℂ), hodd.neg_one_zpow]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mp h) hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk), neg_zero]
  rw [hIS]
  exact ⟨hdeg, hreal, hanti,
    ⟨isRealOnCircle_of_I_mul_real_antiReciprocal (by rwa [hIS]) (by rwa [hIS]),
      Or.inr ⟨by rwa [hIS], by rwa [hIS]⟩⟩⟩

/-- Combined evaluation of `jacobiAngerPartialA` and `jacobiAngerPartialB` equals the
symmetric partial sum $\sum_{|k| \le N} J_k(\tau) z^k$ (`main.tex:1122–1126`). -/
theorem evalC_jacobiAngerPartial_add (τ : ℝ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    evalC z (jacobiAngerPartialA τ N) + Complex.I * evalC z (jacobiAngerPartialB τ N) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k := by
  have hIB : Complex.I * evalC z (jacobiAngerPartialB τ N) =
      evalC z (∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd,
        LaurentPolynomial.C (Complex.besselJ (k : ℂ) (τ : ℂ)) * LaurentPolynomial.T k) := by
    rw [jacobiAngerPartialB, evalC_mul hz, evalC_C, ← mul_assoc, mul_neg, Complex.I_mul_I,
      neg_neg, one_mul]
  rw [hIB, jacobiAngerPartialA, evalC_sum, evalC_sum]
  have hterm : ∀ k : ℤ,
      evalC z (LaurentPolynomial.C (Complex.besselJ (k : ℂ) (τ : ℂ)) * LaurentPolynomial.T k) =
        Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k := fun k ↦ by
    rw [evalC_mul hz, evalC_C, evalC_T]
  simp_rw [hterm]
  have hnot : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ ¬Even k) =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter Odd := by
    refine Finset.filter_congr fun k _ ↦ Int.not_even_iff_odd
  rw [← hnot]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- **Section 5 Jacobi–Anger Truncation Bound** (`main.tex:1128–1136`):
For any $\tau \in \mathbb{R}$, $\varepsilon > 0$, and truncation degree $N \in \mathbb{N}$
satisfying $e |\tau| \le N$ and $2 \cdot (1/2)^N \le \varepsilon$ (i.e.,
$N = \Omega(|\tau| + \log(1/\varepsilon))$), the partial sum
$\tilde{A}(z) + i \tilde{B}(z)$ approximates $\exp(\tau(z - z^{-1})/2)$ to within
$\varepsilon$ uniformly on $U(1)$. -/
theorem jacobiAnger_truncation_bound (τ : ℝ) {ε : ℝ} {N : ℕ}
    (hN_tau : Real.exp 1 * |τ| ≤ (N : ℝ))
    (hN_eps : 2 * (1 / 2 : ℝ) ^ N ≤ ε) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp ((τ : ℂ) * (z - z⁻¹) / 2) -
      (evalC z (jacobiAngerPartialA τ N) + Complex.I * evalC z (jacobiAngerPartialB τ N))‖
      ≤ ε := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  obtain ⟨hsum_norm, hexp⟩ := jacobiAnger_expansion (τ : ℂ) hz0
  rw [hexp, evalC_jacobiAngerPartial_add τ N hz0]
  set s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hpeel :
      (∑' k : ℤ, Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k) -
        ∑ k ∈ s, Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k =
      ∑' k : ℤ, if k ∉ s then Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k else 0 := by
    have hs_eq : (∑ k ∈ s, Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k) =
        ∑' k : ℤ, if k ∈ s then Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k else 0 := by
      rw [tsum_eq_sum (s := s) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    rw [hs_eq, ← hsum_norm.of_norm.tsum_sub
      (summable_of_ne_finset_zero (s := s) (fun k hk ↦ by simp [hk]))]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hpeel]
  have htail_summ : Summable fun k : ℤ ↦
      ‖if k ∉ s then Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k else 0‖ :=
    hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      by_cases hk : k ∈ s
      · simp only [hk, not_true_eq_false, ↓reduceIte, norm_zero, norm_nonneg]
      · simp [hk]
  have hterm_le : ∀ k : ℤ, k ∉ s →
      ‖Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k‖ ≤ (1 / 2 : ℝ) ^ k.natAbs := by
    intro k hk
    rw [norm_mul, norm_zpow, hz, one_zpow, mul_one]
    have hgt : N < k.natAbs := by
      rw [Finset.mem_Icc] at hk
      omega
    have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hgt
    have hbase : Real.exp 1 * |τ| / (2 * (k.natAbs : ℝ)) ≤ (1 / 2 : ℝ) := by
      have hkpos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNle : (N : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_le.mpr hgt.le
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖
          ≤ (Real.exp 1 * |τ| / (2 * (k.natAbs : ℝ))) ^ k.natAbs :=
            besselJ_decay_bound hk0 τ
      _ ≤ (1 / 2 : ℝ) ^ k.natAbs :=
            pow_le_pow_left₀ (by positivity) hbase _
  have hgeom_has : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1 + m)) (2 * (1 / 2 : ℝ) ^ (N + 1)) := by
    have h : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1 + m)) =
        fun m : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m := by
      ext m; rw [pow_add]
    rw [h]
    simpa [mul_comm] using hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ (N + 1))
  let f₁ : ℤ → ℝ := fun k ↦ if (N : ℤ) < k then (1 / 2 : ℝ) ^ k.natAbs else 0
  let f₂ : ℤ → ℝ := fun k ↦ if k < -(N : ℤ) then (1 / 2 : ℝ) ^ k.natAbs else 0
  have hf₁ : HasSum f₁ (2 * (1 / 2 : ℝ) ^ (N + 1)) := by
    let g₁ : ℕ → ℤ := fun m ↦ ((N + 1 + m : ℕ) : ℤ)
    have hg₁ : Function.Injective g₁ := fun a b h ↦ by simp only [g₁] at h; omega
    rw [← hg₁.hasSum_iff (f := f₁) (by
      intro k hk
      simp only [f₁]
      split_ifs with hlt
      · exfalso; apply hk
        refine ⟨(k - (N : ℤ) - 1).toNat, ?_⟩
        simp only [g₁]; omega
      · rfl)]
    refine hgeom_has.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, f₁, g₁]
    rw [ite_eq_left (by omega), Int.natAbs_natCast]
  have hf₂ : HasSum f₂ (2 * (1 / 2 : ℝ) ^ (N + 1)) := by
    let g₂ : ℕ → ℤ := fun m ↦ -((N + 1 + m : ℕ) : ℤ)
    have hg₂ : Function.Injective g₂ := fun a b h ↦ by simp only [g₂] at h; omega
    rw [← hg₂.hasSum_iff (f := f₂) (by
      intro k hk
      simp only [f₂]
      split_ifs with hlt
      · exfalso; apply hk
        refine ⟨(-k - (N : ℤ) - 1).toNat, ?_⟩
        simp only [g₂]; omega
      · rfl)]
    refine hgeom_has.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, f₂, g₂]
    rw [ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast]
  have hf_has : HasSum (fun k : ℤ ↦ if k ∉ s then (1 / 2 : ℝ) ^ k.natAbs else 0)
      (2 * (1 / 2 : ℝ) ^ (N + 1) + 2 * (1 / 2 : ℝ) ^ (N + 1)) := by
    refine (hf₁.add hf₂).congr_fun fun k ↦ ?_
    simp only [f₁, f₂, s, Finset.mem_Icc]
    by_cases h1 : (N : ℤ) < k
    · have h2 : ¬(k < -(N : ℤ)) := by omega
      have h3 : ¬(-(N : ℤ) ≤ k ∧ k ≤ (N : ℤ)) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : k < -(N : ℤ)
      · have h3 : ¬(-(N : ℤ) ≤ k ∧ k ≤ (N : ℤ)) := by omega
        simp [h1, h2, h3]
      · have h3 : -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by omega
        simp [h1, h2, h3]
  calc
    ‖∑' k : ℤ, if k ∉ s then Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k else 0‖
        ≤ ∑' k : ℤ, ‖if k ∉ s then Complex.besselJ (k : ℂ) (τ : ℂ) * z ^ k else 0‖ :=
          norm_tsum_le_tsum_norm htail_summ
    _ ≤ ∑' k : ℤ, if k ∉ s then (1 / 2 : ℝ) ^ k.natAbs else 0 := by
          apply Summable.tsum_le_tsum _ htail_summ hf_has.summable
          intro k
          by_cases hk : k ∈ s
          · simp [hk]
          · simp only [hk, not_false_eq_true, ↓reduceIte]
            exact hterm_le k hk
    _ = 2 * (1 / 2 : ℝ) ^ (N + 1) + 2 * (1 / 2 : ℝ) ^ (N + 1) := hf_has.tsum_eq
    _ = 2 * (1 / 2 : ℝ) ^ N := by rw [pow_succ]; ring
    _ ≤ ε := hN_eps

end Papers.arxiv_1806_10236

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Papers.arxiv_1810_09793.UmbralExamples
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import Papers.arxiv_1810_09793.SJSeriesTransform
public import Papers.arxiv_1810_09793.HermiteConnection
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Sobolev-Jacobi Connection Coefficients and Generating Function `A(λ, μ)`

Middle part of Section 5.6 (Eqs. (105)–(107)) of *Operational Methods in the Study of
Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`), proved under
standard Lean axioms.

## Main declarations

- `sjConnCoeff`, `sjConnCoeff_of_even_add`, `sjConnCoeff_sub_two_mul`, `Gamma_nat_add_half`,
  `sjConnCoeff_eq_Gamma_ratio`, `sjConnCoeff_eq_umbralEval`: explicit Sobolev-Jacobi connection
  coefficients `A_{M, n}` and their Gamma-ratio and umbral formulas (L1211–1229).
- `sjConnGenA`, `sjConnGenA_hasSum`, `sjConnGenA_hasSum_regularizedHGFun`, `norm_sjConnGenA_le`,
  `sjConnGenAPS`, `sjConnGenAUM`, `inUmbralPSDomain_sjConnGenAUM`, `umbralEvalPS_sjConnGenAUM`:
  connection generating function `A(λ, μ)`, `_0F_1` expansion, growth bound, and umbral series
  identity (L1236–1247).

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 5.6 (L1209–1249).
-/

public section

namespace Papers.arxiv_1810_09793

open Finset
open scoped BigOperators

/-! ### Sobolev-Jacobi Connection Coefficients and Generating Function `A(λ, μ)` -/

private lemma even_add_iff_two_dvd_sub {M n : ℕ} (h : n ≤ M) : Even (M + n) ↔ 2 ∣ (M - n) := by
  rw [even_iff_two_dvd]; omega

theorem cast_choose_eq_div {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℂ) = (n.factorial : ℂ) / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]
  exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk :
    n.choose k * (k.factorial * (n - k).factorial) = n.factorial)

/-- Explicit connection coefficients `A_{M, n}` of `\tilde{P}_n^{(-1, -1)}(x)` (L1211–1215). -/
def sjConnCoeff (K : Type*) [Field K] (M n : ℕ) : K :=
  if n ≤ M ∧ 2 ∣ (M - n) then
    (Nat.choose (2 * n) n : K) * (M.factorial : K) * (((M + n) / 2).factorial : K) /
      (((M + n).factorial : K) * (((M - n) / 2).factorial : K))
  else 0

theorem sjConnCoeff_def (K : Type*) [Field K] (M n : ℕ) :
    sjConnCoeff K M n = if n ≤ M ∧ 2 ∣ (M - n) then
      (Nat.choose (2 * n) n : K) * (M.factorial : K) * (((M + n) / 2).factorial : K) /
        (((M + n).factorial : K) * (((M - n) / 2).factorial : K))
    else 0 := by rfl

theorem sjConnCoeff_of_even_add (K : Type*) [Field K] {M n : ℕ} (hle : n ≤ M)
    (heven : Even (M + n)) :
    sjConnCoeff K M n =
      (Nat.choose (2 * n) n : K) * (M.factorial : K) * (((M + n) / 2).factorial : K) /
        (((M + n).factorial : K) * (((M - n) / 2).factorial : K)) := by
  rw [sjConnCoeff_def, ite_eq_left_iff.mpr fun h ↦
    (h ⟨hle, (even_add_iff_two_dvd_sub hle).mp heven⟩).elim]

theorem sjConnCoeff_sub_two_mul (K : Type*) [Field K] {M n : ℕ} (hn : 2 * n ≤ M) :
    sjConnCoeff K M (M - 2 * n) =
      (Nat.choose (2 * (M - 2 * n)) (M - 2 * n) : K) * (M.factorial : K) *
        ((M - n).factorial : K) / (((2 * (M - n)).factorial : K) * (n.factorial : K)) := by
  rw [sjConnCoeff_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, ⟨n, by omega⟩⟩).elim,
    show M + (M - 2 * n) = 2 * (M - n) by omega,
    show (2 * (M - n)) / 2 = M - n by omega, show (M - (M - 2 * n)) / 2 = n by omega]

theorem isNotNonposInt_nat_add_half (r : ℕ) : IsNotNonposInt ((r : ℂ) + 1 / 2) :=
  isNotNonposInt_of_re_pos (by
    rw [Complex.add_re, Complex.natCast_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
    positivity)

theorem isNotNonposInt_nat_sub_half (n : ℕ) : IsNotNonposInt ((n : ℂ) - 1 / 2) := by
  simpa using isNotNonposInt_sub_half n

/-- Half-integer Gamma duplication formula `Γ(m + 1/2) = √π (2m)! / (4^m m!)` (L1220). -/
theorem Gamma_nat_add_half (m : ℕ) :
    Complex.Gamma ((m : ℂ) + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) * ((2 * m).factorial : ℂ) / ((4 : ℂ) ^ m * (m.factorial : ℂ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add, Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow Real.pi_pos.le]; norm_num
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℂ) + 1 + 1 / 2 = ((m : ℂ) + 1 / 2) + 1 by ring,
      Complex.Gamma_add_one _ (isNotNonposInt_ne_zero (isNotNonposInt_nat_add_half m)), ih,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    push_cast
    field_simp [pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0),
      Nat.cast_ne_zero.mpr m.factorial_ne_zero,
      show ((m : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m]; ring

/-- Gamma-ratio formula for `A_{M, M - 2n}` (L1226). -/
theorem sjConnCoeff_eq_Gamma_ratio {M n : ℕ} (hn : 2 * n ≤ M) :
    sjConnCoeff ℂ M (M - 2 * n) =
      (M.factorial : ℂ) / ((n.factorial : ℂ) * ((M - 2 * n).factorial : ℂ)) *
        (Complex.Gamma (((M - 2 * n : ℕ) : ℂ) + 1 / 2) /
          ((4 : ℂ) ^ n * Complex.Gamma (((M - n : ℕ) : ℂ) + 1 / 2))) := by
  rw [sjConnCoeff_sub_two_mul ℂ hn, Gamma_nat_add_half (M - 2 * n), Gamma_nat_add_half (M - n),
    cast_choose_eq_div (show M - 2 * n ≤ 2 * (M - 2 * n) by omega),
    show 2 * (M - 2 * n) - (M - 2 * n) = M - 2 * n by omega,
    show (4 : ℂ) ^ (M - n) = (4 : ℂ) ^ (M - 2 * n) * (4 : ℂ) ^ n by
      rw [← pow_add, show M - 2 * n + n = M - n by omega]]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
    pow_ne_zero (M - 2 * n) (by norm_num : (4 : ℂ) ≠ 0),
    pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- Umbral representation of `A_{M, M - 2n}` (L1227–1229):
`A_{M, M - 2n} = (M! / (n! (M-2n)!)) Î((uv)^{M-2n+1/2} (v/4)^n)`. -/
theorem sjConnCoeff_eq_umbralEval {M n : ℕ} (hn : 2 * n ≤ M) :
    sjConnCoeff ℂ M (M - 2 * n) =
      (M.factorial : ℂ) / ((n.factorial : ℂ) * ((M - 2 * n).factorial : ℂ)) *
        umbralEval (((4 : ℂ)⁻¹ ^ n) •
          (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (((M - 2 * n : ℕ) : ℂ) + 1 / 2) *
            vVar () (((M - 2 * n : ℕ) : ℂ) + 1 / 2) * vVar () (n : ℂ))) := by
  rw [sjConnCoeff_eq_Gamma_ratio hn, map_smul, smul_eq_mul, mul_assoc (uVar () _), vVar_mul_vVar,
    show (((M - 2 * n : ℕ) : ℂ) + 1 / 2) + (n : ℂ) = (((M - n : ℕ) : ℂ) + 1 / 2) by
      rw [show M - n = M - 2 * n + n by omega]; push_cast; ring,
    umbralEval_uVar_mul_vVar (isNotNonposInt_ne_zero (isNotNonposInt_nat_add_half _))
      (isNotNonposInt_ne_zero (isNotNonposInt_nat_add_half _)), inv_pow]; ring

/-- Generating function `A(λ, μ) = ∑_{M, n ≥ 0} (λ^M / M!) μ^n A_{M, n}` (L1236). -/
noncomputable def sjConnGenA (lam mu : ℂ) : ℂ :=
  ∑' M : ℕ, (lam ^ M / (M.factorial : ℂ)) * ∑ n ∈ range (M + 1), mu ^ n * sjConnCoeff ℂ M n

theorem sjConnGenA_def (lam mu : ℂ) :
    sjConnGenA lam mu = ∑' M : ℕ, (lam ^ M / (M.factorial : ℂ)) *
      ∑ n ∈ range (M + 1), mu ^ n * sjConnCoeff ℂ M n := by rfl

theorem hypergeomCoeff_nil_half (r k : ℕ) :
    hypergeomCoeff [] [(r : ℂ) + 1 / 2] k = Complex.Gamma ((r : ℂ) + 1 / 2) /
      (Complex.Gamma (((r + k : ℕ) : ℂ) + 1 / 2) * (k.factorial : ℂ)) := by
  have hr := isNotNonposInt_nat_add_half r
  rw [hypergeomCoeff_def, List.map_nil, List.prod_nil, List.map_singleton, List.prod_singleton,
    ascPochhammer_eval_eq_Gamma_div hr k,
    show (r : ℂ) + 1 / 2 + (k : ℂ) = ((r + k : ℕ) : ℂ) + 1 / 2 by push_cast; ring]
  field_simp [isNotNonposInt_Gamma_ne_zero hr,
    isNotNonposInt_Gamma_ne_zero (isNotNonposInt_nat_add_half (r + k)),
    Nat.cast_ne_zero.mpr k.factorial_ne_zero]

theorem norm_hypergeomCoeff_nil_half_mul_le (r k : ℕ) (z : ℂ) :
    ‖hypergeomCoeff [] [(r : ℂ) + 1 / 2] k * (z / 4) ^ k‖ ≤
      (‖z‖ / 2) ^ k / (k.factorial : ℝ) := by
  have hge : (1 / 2 : ℝ) ^ k ≤ ‖(ascPochhammer ℂ k).eval ((r : ℂ) + 1 / 2)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, norm_mul, pow_succ]
      exact mul_le_mul ih ((show (1 / 2 : ℝ) ≤ ((r : ℂ) + 1 / 2 + (k : ℂ)).re by
        simp; linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]).trans
        (Complex.re_le_norm _)) (by positivity) (norm_nonneg _)
  have hinv : (‖(ascPochhammer ℂ k).eval ((r : ℂ) + 1 / 2)‖)⁻¹ ≤ (2 : ℝ) ^ k := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) hge) (by positivity), ← inv_pow]
    simpa [one_div] using hge
  rw [hypergeomCoeff_def, List.map_nil, List.prod_nil, List.map_singleton, List.prod_singleton,
    norm_mul, norm_div, norm_one, norm_mul, norm_pow, norm_div, Complex.norm_natCast,
    Complex.norm_ofNat, div_pow, show 1 / (‖(ascPochhammer ℂ k).eval ((r : ℂ) + 1 / 2)‖ *
      (k.factorial : ℝ)) * (‖z‖ ^ k / (4 : ℝ) ^ k) =
      (‖(ascPochhammer ℂ k).eval ((r : ℂ) + 1 / 2)‖)⁻¹ *
        (‖z‖ ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) by ring]
  refine (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq ?_
  rw [div_pow, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
  field_simp [(Nat.cast_pos.mpr k.factorial_pos).ne', pow_ne_zero k (two_ne_zero (α := ℝ))]

theorem hasSum_hypergeomCoeff_nil_half (r : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ hypergeomCoeff [] [(r : ℂ) + 1 / 2] k * z ^ k)
      (Complex.Gamma ((r : ℂ) + 1 / 2) * Complex.regularizedHGFun 0 {(r : ℂ) + 1 / 2} z) := by
  have hsum : HasSum (fun k : ℕ ↦ z ^ k * Complex.regularizedHGFunCoeff 0 {(r : ℂ) + 1 / 2} k)
      (Complex.regularizedHGFun 0 {(r : ℂ) + 1 / 2} z) := by
    rw [show Complex.regularizedHGFun 0 {(r : ℂ) + 1 / 2} z =
        ∑' k : ℕ, z ^ k * Complex.regularizedHGFunCoeff 0 {(r : ℂ) + 1 / 2} k by
      rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
        ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
      dsimp only; congr 1; funext k; simp [mul_comm]]
    exact (Complex.summable_pow_mul_regularizedHGFunCoeff_zero z).hasSum
  refine (hsum.mul_left (Complex.Gamma ((r : ℂ) + 1 / 2))).congr_fun fun k ↦ ?_
  have hc := hypergeomCoeff_eq_mul_regularizedHGFunCoeff [] [(r : ℂ) + 1 / 2]
    (fun β hβ ↦ by simpa [List.mem_singleton.mp hβ] using isNotNonposInt_nat_add_half r) k
  simp only [List.map_singleton, List.prod_singleton, Multiset.coe_nil,
    Multiset.coe_singleton] at hc
  rw [hc]; ring

theorem norm_regularizedHGFun_half_le (r : ℕ) (z : ℂ) :
    ‖Complex.Gamma ((r : ℂ) + 1 / 2) * Complex.regularizedHGFun 0 {(r : ℂ) + 1 / 2} (z / 4)‖ ≤
      Real.exp (‖z‖ / 2) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (‖z‖ / 2)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_hypergeomCoeff_nil_half_mul_le r k z) hexp.summable
  rw [← (hasSum_hypergeomCoeff_nil_half r (z / 4)).tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum
    (fun k ↦ norm_hypergeomCoeff_nil_half_mul_le r k z) hexp.summable).trans_eq
    (by rw [hexp.tsum_eq, Real.exp_eq_exp_ℝ]))

/-- Bijection reindexing `(M, k)` with `2k ≤ M` onto `(M - 2k, k)`. -/
def sigmaHalfEquiv : (Σ M : ℕ, Fin (M / 2 + 1)) ≃ ℕ × ℕ where
  toFun p := (p.1 - 2 * p.2.1, p.2.1)
  invFun q := ⟨q.1 + 2 * q.2, ⟨q.2, by omega⟩⟩
  left_inv p := by
    rcases p with ⟨M, ⟨k, hk⟩⟩
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
  right_inv q := by rcases q with ⟨r, k⟩; exact Prod.ext (by dsimp; omega) rfl

@[simp] theorem sigmaHalfEquiv_apply (p : Σ M : ℕ, Fin (M / 2 + 1)) :
    sigmaHalfEquiv p = (p.1 - 2 * p.2.1, p.2.1) := by rfl

/-- `(r, k)`-summand of the connection generating function `A(λ, μ)` (Section 5.6, Eq. (107)). -/
noncomputable def sjConnATerm (lam mu : ℂ) (r k : ℕ) : ℂ :=
  ((lam * mu) ^ r / (r.factorial : ℂ)) *
    (hypergeomCoeff [] [(r : ℂ) + 1 / 2] k * (lam ^ 2 / 4) ^ k)

theorem sjConnATerm_def (lam mu : ℂ) (r k : ℕ) :
    sjConnATerm lam mu r k =
      ((lam * mu) ^ r / (r.factorial : ℂ)) *
        (hypergeomCoeff [] [(r : ℂ) + 1 / 2] k * (lam ^ 2 / 4) ^ k) := by rfl

theorem summable_expSeries_norm (x : ℝ) (hx : 0 ≤ x) :
    Summable fun k : ℕ ↦ ‖x ^ k / (k.factorial : ℝ)‖ :=
  (NormedSpace.expSeries_div_hasSum_exp x).summable.congr fun k ↦
    (Real.norm_of_nonneg (div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg k.factorial))).symm

theorem norm_sjConnATerm_le (lam mu : ℂ) (p : ℕ × ℕ) :
    ‖sjConnATerm lam mu p.1 p.2‖ ≤
      (‖lam * mu‖ ^ p.1 / (p.1.factorial : ℝ)) *
        ((‖lam ^ 2‖ / 2) ^ p.2 / (p.2.factorial : ℝ)) := by
  rw [sjConnATerm, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_hypergeomCoeff_nil_half_mul_le p.1 p.2 (lam ^ 2))
    (by positivity)

theorem summable_norm_sjConnATerm (lam mu : ℂ) :
    Summable fun p : ℕ × ℕ ↦ ‖sjConnATerm lam mu p.1 p.2‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_sjConnATerm_le lam mu)
    (summable_mul_of_summable_norm (summable_expSeries_norm ‖lam * mu‖ (norm_nonneg _))
      (summable_expSeries_norm (‖lam ^ 2‖ / 2) (by positivity)))

private lemma sum_fin_sjConnATerm (lam mu : ℂ) (M : ℕ) :
    ∑ k : Fin (M / 2 + 1), sjConnATerm lam mu (M - 2 * k.1) k.1 =
      (lam ^ M / (M.factorial : ℂ)) * ∑ n ∈ range (M + 1), mu ^ n * sjConnCoeff ℂ M n := by
  rw [sum_range_step_two M _ fun n _ hnd ↦ by
    rw [sjConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, mul_zero],
    Fin.sum_univ_eq_sum_range fun k ↦ sjConnATerm lam mu (M - 2 * k) k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  have hle : 2 * k ≤ M := by omega
  have hpow : lam ^ (M - 2 * k) * lam ^ (2 * k) = lam ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [sjConnATerm, hypergeomCoeff_nil_half, sjConnCoeff_eq_Gamma_ratio hle,
    show M - 2 * k + k = M - k by omega, mul_pow, div_pow, ← pow_mul, ← hpow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
    pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0),
    isNotNonposInt_Gamma_ne_zero (isNotNonposInt_nat_add_half (M - k))]

private lemma tsum_sjConnATerm_eq (lam mu : ℂ) :
    ∑' p : ℕ × ℕ, sjConnATerm lam mu p.1 p.2 = sjConnGenA lam mu := by
  have hsig : Summable fun p : Σ M : ℕ, Fin (M / 2 + 1) ↦
      sjConnATerm lam mu (p.1 - 2 * p.2.1) p.2.1 :=
    sigmaHalfEquiv.summable_iff.mpr (summable_norm_sjConnATerm lam mu).of_norm
  rw [← sigmaHalfEquiv.tsum_eq fun p : ℕ × ℕ ↦ sjConnATerm lam mu p.1 p.2]
  change ∑' p : Σ M : ℕ, Fin (M / 2 + 1), sjConnATerm lam mu (p.1 - 2 * p.2.1) p.2.1 = _
  rw [hsig.tsum_sigma' fun M ↦ (hasSum_fintype _).summable]
  simp_rw [tsum_fintype, sum_fin_sjConnATerm, sjConnGenA_def]

/-- Defining series convergence for `sjConnGenA` (L1236). -/
theorem sjConnGenA_hasSum (lam mu : ℂ) :
    HasSum (fun M : ℕ ↦ (lam ^ M / (M.factorial : ℂ)) *
        ∑ n ∈ range (M + 1), mu ^ n * sjConnCoeff ℂ M n) (sjConnGenA lam mu) := by
  have hsig : Summable fun p : Σ M : ℕ, Fin (M / 2 + 1) ↦
      sjConnATerm lam mu (p.1 - 2 * p.2.1) p.2.1 :=
    sigmaHalfEquiv.summable_iff.mpr (summable_norm_sjConnATerm lam mu).of_norm
  exact ((hsig.sigma.congr fun M ↦ tsum_fintype _).congr (sum_fin_sjConnATerm lam mu)).hasSum

/-- Hypergeometric `_0F_1` expansion of `A(λ, μ)` (L1247):
`A(λ, μ) = ∑_{M ≥ 0} ((λ μ)^M / M!) _0F_1(M + 1/2; λ^2 / 4)`. -/
theorem sjConnGenA_hasSum_regularizedHGFun (lam mu : ℂ) :
    HasSum (fun r : ℕ ↦ ((lam * mu) ^ r / (r.factorial : ℂ)) *
        (Complex.Gamma ((r : ℂ) + 1 / 2) *
          Complex.regularizedHGFun 0 {(r : ℂ) + 1 / 2} (lam ^ 2 / 4)))
      (sjConnGenA lam mu) := by
  have hsum := (summable_norm_sjConnATerm lam mu).of_norm
  have hsig : Summable fun p : Σ _ : ℕ, ℕ ↦ sjConnATerm lam mu p.1 p.2 :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hsum
  rw [← tsum_sjConnATerm_eq,
    hsum.tsum_prod' fun r ↦ hsum.comp_injective (Prod.mk_right_injective r)]
  exact hsig.sigma.hasSum.congr_fun fun r ↦
    ((hasSum_hypergeomCoeff_nil_half r (lam ^ 2 / 4)).mul_left
      ((lam * mu) ^ r / (r.factorial : ℂ))).tsum_eq.symm

/-- Exponential-order growth bound `‖A(λ, μ)‖ ≤ exp(‖λ‖ ‖μ‖ + ‖λ‖^2 / 2)`. -/
theorem norm_sjConnGenA_le (lam mu : ℂ) :
    ‖sjConnGenA lam mu‖ ≤ Real.exp (‖lam‖ * ‖mu‖ + ‖lam‖ ^ 2 / 2) := by
  have hf := summable_expSeries_norm ‖lam * mu‖ (norm_nonneg _)
  have hg := summable_expSeries_norm (‖lam ^ 2‖ / 2) (by positivity)
  rw [← tsum_sjConnATerm_eq]
  refine (norm_tsum_le_tsum_norm (summable_norm_sjConnATerm lam mu)).trans
    (((summable_norm_sjConnATerm lam mu).tsum_le_tsum (norm_sjConnATerm_le lam mu)
      (summable_mul_of_summable_norm hf hg)).trans_eq ?_)
  rw [← tsum_mul_tsum_of_summable_norm hf hg,
    (NormedSpace.expSeries_div_hasSum_exp ‖lam * mu‖).tsum_eq,
    (NormedSpace.expSeries_div_hasSum_exp (‖lam ^ 2‖ / 2)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add, norm_mul, norm_pow]

/-- Formal power series `A(λ, μ)` in `λ` (L1236). -/
noncomputable def sjConnGenAPS (mu : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun M ↦ ((M.factorial : ℂ)⁻¹) * ∑ n ∈ range (M + 1), mu ^ n * sjConnCoeff ℂ M n

@[simp]
theorem coeff_sjConnGenAPS (mu : ℂ) (M : ℕ) :
    PowerSeries.coeff M (sjConnGenAPS mu) =
      ((M.factorial : ℂ)⁻¹) * ∑ n ∈ range (M + 1), mu ^ n * sjConnCoeff ℂ M n := by
  simp [sjConnGenAPS]

/-- Umbral formal power series `\sqrt{uv} ∑_{M ≥ 0} (λ^M / M!) H_M(μ uv, v/4)` (L1238–1243). -/
noncomputable def sjConnGenAUM (mu : ℂ) :
    PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
  PowerSeries.mk fun M ↦ ((M.factorial : ℂ)⁻¹) • (uVar () (1 / 2) * vVar () (1 / 2) *
    bivHermite M (mu • (uVar () 1 * vVar () 1)) ((4 : ℂ)⁻¹ • vVar () 1))

theorem inUmbralDomain_smul {𝒰 𝒱 𝒳 : Type*} (c : ℂ)
    {P : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)} (hP : InUmbralDomain P) :
    InUmbralDomain (c • P) := by
  rw [inUmbralDomain_iff] at hP ⊢; exact fun α hα ↦ hP α (Finsupp.support_smul hα)

theorem inUmbralDomain_sum {𝒰 𝒱 𝒳 ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) (hf : ∀ i ∈ s, InUmbralDomain (f i)) :
    InUmbralDomain (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, inUmbralDomain_iff]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, inUmbralDomain_iff]; intro α hα
    rcases mem_union.mp (Finsupp.support_add hα) with h1 | h2
    · exact (inUmbralDomain_iff _).mp (hf a (mem_insert_self a s)) α h1
    · exact (inUmbralDomain_iff _).mp (ih fun i hi ↦ hf i (mem_insert_of_mem hi)) α h2

theorem inUmbralDomain_uVar_mul_vVar {a b : ℂ} (ha : IsNotNonposInt a) :
    InUmbralDomain (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () a * vVar () b) := by
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, genMonomial_def,
    inUmbralDomain_iff]
  intro α hα; rcases mem_singleton.mp (Finsupp.support_single_subset hα) with rfl
  rw [isAdmissibleExp_iff]; intro u _; rcases u with ⟨⟩; simpa using ha

private lemma sjConnA_umbral_term (mu : ℂ) {M k : ℕ} (hle : 2 * k ≤ M) :
    uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (1 / 2) * vVar () (1 / 2) *
        (((hermiteMatchingCoeff M k : ℕ) : AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) *
          (mu • (uVar () 1 * vVar () 1)) ^ (M - 2 * k) * ((4 : ℂ)⁻¹ • vVar () 1) ^ k) =
      ((hermiteMatchingCoeff M k : ℂ) * mu ^ (M - 2 * k) * (4 : ℂ)⁻¹ ^ k) •
        (uVar () (((M - 2 * k : ℕ) : ℂ) + 1 / 2) * vVar () (((M - k : ℕ) : ℂ) + 1 / 2)) := by
  rw [smul_pow, smul_pow, mul_pow, uVar_pow, vVar_pow, vVar_pow,
    show ((hermiteMatchingCoeff M k : ℕ) : AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) =
      (hermiteMatchingCoeff M k : ℂ) • 1 by rw [← Algebra.algebraMap_eq_smul_one, map_natCast]]
  simp only [mul_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← mul_assoc]
  congr 1
  · ring
  · have hv : (1 / 2 : ℂ) + ((M - 2 * k : ℕ) : ℂ) + (k : ℂ) = ((M - k : ℕ) : ℂ) + 1 / 2 := by
      rw [show M - k = M - 2 * k + k by omega]; push_cast; ring
    calc _ = (uVar () (1 / 2) * uVar () (M - 2 * k : ℕ)) *
            (vVar () (1 / 2) * vVar () (M - 2 * k : ℕ) * vVar () k) := by ring
      _ = _ := by rw [uVar_mul_uVar, vVar_mul_vVar, vVar_mul_vVar, hv, add_comm (1 / 2 : ℂ)]

/-- Admissibility of `sjConnGenAUM` in `InUmbralPSDomain` (L1238–1243). -/
theorem inUmbralPSDomain_sjConnGenAUM (mu : ℂ) : InUmbralPSDomain (sjConnGenAUM mu) := by
  rw [inUmbralPSDomain_iff]; intro M
  simp only [sjConnGenAUM, PowerSeries.coeff_mk, bivHermite_eq_sum_matchingCoeff, Finset.mul_sum]
  refine inUmbralDomain_smul _ (inUmbralDomain_sum _ _ fun k hk ↦ ?_)
  rw [mem_range] at hk; rw [sjConnA_umbral_term mu (by omega)]
  exact inUmbralDomain_smul _ (inUmbralDomain_uVar_mul_vVar (isNotNonposInt_nat_add_half _))

/-- Umbral power series identity `Î(\sqrt{uv} e^{λ μ uv + λ^2 v/4}) = A(λ, μ)` (L1238–1243). -/
theorem umbralEvalPS_sjConnGenAUM (mu : ℂ) :
    umbralEvalPS (sjConnGenAUM mu) = sjConnGenAPS mu := by
  ext M
  rw [coeff_umbralEvalPS, coeff_sjConnGenAPS, sjConnGenAUM, PowerSeries.coeff_mk, map_smul,
    smul_eq_mul, bivHermite_eq_sum_matchingCoeff, Finset.mul_sum, map_sum,
    sum_range_step_two M _ fun n _ hnd ↦ by
      rw [sjConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, mul_zero]]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  have hle : 2 * k ≤ M := by omega
  rw [sjConnA_umbral_term mu hle, map_smul, smul_eq_mul,
    umbralEval_uVar_mul_vVar (isNotNonposInt_ne_zero (isNotNonposInt_nat_add_half _))
      (isNotNonposInt_ne_zero (isNotNonposInt_nat_add_half _)),
    sjConnCoeff_eq_Gamma_ratio hle, hermiteMatchingCoeff_cast (K := ℂ) hle, inv_pow]; ring

end Papers.arxiv_1810_09793

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Galvin, "An elementary proof of an
   isoperimetric inequality for paths with finite $p$-variation", arXiv:1801.00303v1,
   https://arxiv.org/abs/1801.00303. Original paper copyright (c) 2016-2018 George Galvin
   (August 2016 manuscript, submitted 2017-12-31), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_00303.Variation
public import Papers.arxiv_1801_00303.TriangleRemoval
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeries

/-!
# Real Riemann Zeta Bounds and Young's Recursive Polygonal $L^q$ Reduction

Real Dirichlet-series partial-sum bounds for `(riemannZeta (s : ℂ)).re - 1` when `1 < s`,
together with Young's recursive interior-point removal reduction bounding the $L^q$ norm of the
winding number of a closed polygonal interpolant `P.interp γ` by a partial zeta sum and by
`(riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1`, formalized from George Galvin, *An elementary
proof of an isoperimetric inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1801_00303.summable_one_div_nat_add_one_rpow`,
  `Papers.arxiv_1801_00303.riemannZeta_re_eq_tsum_one_div_nat_add_one_rpow`,
  `Papers.arxiv_1801_00303.sum_one_div_nat_rpow_le_riemannZeta_re_sub_one`,
  `Papers.arxiv_1801_00303.one_lt_riemannZeta_re`: summability, real-part Dirichlet series
  representation, finite partial-sum upper bound, and strict lower bound `1 < (riemannZeta s).re`
  for real `1 < s`.
- `Papers.arxiv_1801_00303.rpow_integral_abs_planarWindingNumber_interp_le_sum`,
  `Papers.arxiv_1801_00303.rpow_integral_abs_planarWindingNumber_interp_le`,
  `Papers.arxiv_1801_00303.rpow_double_integral_abs_planarWindingNumber_interp_le`,
  `Papers.arxiv_1801_00303.lintegral_abs_planarWindingNumber_interp_rpow_le`: recursive
  point-removal polygonal $L^q$ bounds in finite-sum, Riemann-zeta, iterated double-integral, and
  extended-real `lintegral` forms.

## Source correspondence

Corresponds to Section 3 (`Lemma 3.2`, Eq. (14), `GalvinWindingNumber.tex` lines 280–375) of
`arXiv:1801.00303v1`.

## Formalization notes

The single-step partition selection bound used in the inductive step applies the $p$-th power form
`exists_mem_fin_pVariationSeminorm_rpow_le` from `Variation.lean`, matching
`GalvinWindingNumber.tex` lines 284–298; the standing assumption `1 ≤ q` from Theorem 1.1 is made
explicit for Minkowski's inequality. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_1801_00303

/-! ### 1. Real Riemann zeta partial-sum bounds (`1 < s`) -/

/-- Summability of the shifted real $p$-series `n ↦ 1 / ((n : ℝ) + 1) ^ s` for `1 < s`. -/
theorem summable_one_div_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ s) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs)
  simpa only [Nat.cast_add, Nat.cast_one] using hsum

/-- Dirichlet series representation of `(riemannZeta (s : ℂ)).re` for real `1 < s`. -/
theorem riemannZeta_re_eq_tsum_one_div_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
  have hs_re : 1 < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
  have hterm : ∀ n : ℕ, 1 / (n + 1 : ℂ) ^ (s : ℂ) = ((1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hn s, Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Every finite partial sum `∑ m ∈ Finset.Ico 2 N, 1 / (m : ℝ) ^ s` is bounded above by
`(riemannZeta (s : ℂ)).re - 1` when `1 < s`. -/
theorem sum_one_div_nat_rpow_le_riemannZeta_re_sub_one {s : ℝ} (hs : 1 < s) (N : ℕ) :
    (∑ m ∈ Finset.Ico 2 N, 1 / (m : ℝ) ^ s) ≤ (riemannZeta (s : ℂ)).re - 1 := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ s
  have hg_sum : Summable g := summable_one_div_nat_add_one_rpow hs
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by positivity
  let S : Finset ℕ := (Finset.Ico 2 N).image (· - 1)
  have hzero_notMem : (0 : ℕ) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_Ico]
    rintro ⟨m, hm, hm0⟩
    omega
  have hinj : Set.InjOn (· - 1 : ℕ → ℕ) (Finset.Ico 2 N) := by
    intro a ha b hb hab
    rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
    dsimp only at hab
    omega
  have hS_eq : (∑ n ∈ S, g n) = ∑ m ∈ Finset.Ico 2 N, 1 / (m : ℝ) ^ s := by
    rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
    simp only [g, hcast]
  have hle : (∑ n ∈ insert 0 S, g n) ≤ ∑' n : ℕ, g n :=
    hg_sum.sum_le_tsum (insert 0 S) fun n _ ↦ hg_nonneg n
  rw [Finset.sum_insert hzero_notMem, hS_eq,
    ← riemannZeta_re_eq_tsum_one_div_nat_add_one_rpow hs] at hle
  have hg0 : g 0 = 1 := by simp [g]
  linarith

/-- For real `1 < s`, `(riemannZeta (s : ℂ)).re` is strictly greater than `1`. -/
theorem one_lt_riemannZeta_re {s : ℝ} (hs : 1 < s) : 1 < (riemannZeta (s : ℂ)).re := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ s
  have hg_sum : Summable g := summable_one_div_nat_add_one_rpow hs
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by positivity
  have hle : (∑ n ∈ ({0, 1} : Finset ℕ), g n) ≤ ∑' n : ℕ, g n :=
    hg_sum.sum_le_tsum {0, 1} fun n _ ↦ hg_nonneg n
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
    ← riemannZeta_re_eq_tsum_one_div_nat_add_one_rpow hs] at hle
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : 0 < g 1 := by simp only [g]; positivity
  linarith

/-! ### 2. Young's recursive point-removal polygonal $L^q$ bounds -/

private lemma rpow_integral_abs_planarWindingNumber_interp_le_sum_aux {p q : ℝ} (hp : 0 < p)
    (hq1 : 1 ≤ q) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    ∀ (k : ℕ) (P : StrictPartition 1), P.r = k →
      (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q) ^ (1 / q) ≤
        (1 / 2 : ℝ) ^ (1 / q) * (∑ m ∈ Finset.Ico 2 P.r, 1 / (m : ℝ) ^ (2 / (p * q))) *
          pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)
  | 0, P, hk => by exact absurd hk P.hr.ne'
  | n + 1, P, hk => by
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hV_nonneg : 0 ≤ pVariationSeminorm p γ (Icc 0 1) :=
      pVariationSeminorm_nonneg p γ (Icc 0 1)
    rcases le_or_gt P.r 2 with hr2 | hr3
    · have hzero : ∀ z : EuclideanSpace ℝ (Fin 2),
          |planarWindingNumber (P.interp γ) z| ^ q = 0 := fun z ↦ by
        rw [planarWindingNumber_interp_eq_zero_of_le_two P hr2 hclosed z, abs_zero,
          Real.zero_rpow hq0.ne']
      simp_rw [hzero, integral_zero]
      rw [Real.zero_rpow (one_div_ne_zero hq0.ne')]
      positivity
    · have h2 : 2 ≤ P.r := by omega
      have hn2 : 2 ≤ n := by omega
      obtain ⟨j, hj⟩ := exists_mem_fin_pVariationSeminorm_rpow_le hp hvar P h2
      let Q : StrictPartition 1 := P.eraseInterior h2 j
      have hQr : Q.r = n := by rw [P.eraseInterior_r h2 j, hk, Nat.add_sub_cancel]
      have hIH :=
        rpow_integral_abs_planarWindingNumber_interp_le_sum_aux hp hq1 hclosed hvar n Q hQr
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
        planarWindingNumber (P.interp γ) z - planarWindingNumber (Q.interp γ) z
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ planarWindingNumber (Q.interp γ) z
      have hf_lp : MemLp f (ENNReal.ofReal q) volume :=
        (memLp_planarWindingNumber_interp P hclosed q).sub
          (memLp_planarWindingNumber_interp Q hclosed q)
      have hg_lp : MemLp g (ENNReal.ofReal q) volume :=
        memLp_planarWindingNumber_interp Q hclosed q
      have hmink := rpow_integral_abs_add_le hq1 hf_lp hg_lp
      have hint_fg : (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q) =
          ∫ z : EuclideanSpace ℝ (Fin 2), |f z + g z| ^ q :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only [f, g]; rw [sub_add_cancel])
      let W : ℝ := pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j)))
      let V : ℝ := pVariationSeminorm p γ (Icc 0 1)
      have hW_nonneg : 0 ≤ W := pVariationSeminorm_nonneg p γ _
      have hr1_pos : 0 < (P.r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (P.r : ℝ) := by exact_mod_cast h2
        linarith
      have hPr_sub : (P.r : ℝ) - 1 = (n : ℝ) := by
        have hcast : (P.r : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hk
        linarith
      have hstep_sq :
          (∫ z : EuclideanSpace ℝ (Fin 2), |f z| ^ q) ≤
            (1 / 2 : ℝ) * (1 / (n : ℝ) ^ (2 / p)) * V ^ 2 := by
        have htri :=
          integral_abs_planarWindingNumber_eraseInterior_rpow_le hp hq0 hclosed hvar P h2 j
        have hW2 : W ^ 2 ≤ (2 / ((P.r : ℝ) - 1)) ^ (2 / p) * V ^ 2 := by
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hW_nonneg p) hj
            (div_nonneg zero_le_two hp.le)
          rw [← Real.rpow_mul hW_nonneg, mul_div_cancel₀ 2 hp.ne', Real.rpow_two,
            Real.mul_rpow (div_nonneg zero_le_two hr1_pos.le) (Real.rpow_nonneg hV_nonneg p),
            ← Real.rpow_mul hV_nonneg, mul_div_cancel₀ 2 hp.ne', Real.rpow_two] at hpow
          exact hpow
        have hconst_nonneg : 0 ≤ 1 / (2 * (2 : ℝ) ^ (2 / p)) := by positivity
        have hle := htri.trans (mul_le_mul_of_nonneg_left hW2 hconst_nonneg)
        refine hle.trans_eq ?_
        rw [hPr_sub, Real.div_rpow zero_le_two (by positivity : 0 ≤ (n : ℝ))]
        have h2p_ne : (2 : ℝ) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        field_simp [h2p_ne]
      have hstep_rpow :
          (∫ z : EuclideanSpace ℝ (Fin 2), |f z| ^ q) ^ (1 / q) ≤
            (1 / 2 : ℝ) ^ (1 / q) * (1 / (n : ℝ) ^ (2 / (p * q))) * V ^ (2 / q) := by
        have hint_nonneg : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), |f z| ^ q :=
          integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) q
        have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hpow := Real.rpow_le_rpow hint_nonneg hstep_sq (one_div_nonneg.mpr hq0.le)
        refine hpow.trans_eq ?_
        rw [Real.mul_rpow (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / (n : ℝ) ^ (2 / p)))
            (sq_nonneg V),
          Real.mul_rpow (by norm_num) (by positivity),
          Real.div_rpow zero_le_one (Real.rpow_nonneg hn_nonneg _), Real.one_rpow,
          ← Real.rpow_mul hn_nonneg, ← Real.rpow_two V, ← Real.rpow_mul hV_nonneg]
        have hexp1 : 2 / p * (1 / q) = 2 / (p * q) := by ring
        have hexp2 : (2 : ℝ) * (1 / q) = 2 / q := by ring
        rw [hexp1, hexp2]
      calc (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q) ^ (1 / q)
          = (∫ z : EuclideanSpace ℝ (Fin 2), |f z + g z| ^ q) ^ (1 / q) := by rw [hint_fg]
        _ ≤ (∫ z : EuclideanSpace ℝ (Fin 2), |f z| ^ q) ^ (1 / q) +
              (∫ z : EuclideanSpace ℝ (Fin 2), |g z| ^ q) ^ (1 / q) := hmink
        _ ≤ (1 / 2 : ℝ) ^ (1 / q) * (1 / (n : ℝ) ^ (2 / (p * q))) * V ^ (2 / q) +
              (1 / 2 : ℝ) ^ (1 / q) *
                (∑ m ∈ Finset.Ico 2 n, 1 / (m : ℝ) ^ (2 / (p * q))) * V ^ (2 / q) := by
            refine add_le_add hstep_rpow ?_
            simpa only [hQr] using hIH
        _ = (1 / 2 : ℝ) ^ (1 / q) *
              ((∑ m ∈ Finset.Ico 2 n, 1 / (m : ℝ) ^ (2 / (p * q))) +
                1 / (n : ℝ) ^ (2 / (p * q))) * V ^ (2 / q) := by ring
        _ = (1 / 2 : ℝ) ^ (1 / q) *
              (∑ m ∈ Finset.Ico 2 P.r, 1 / (m : ℝ) ^ (2 / (p * q))) * V ^ (2 / q) := by
            rw [hk, Finset.sum_Ico_succ_top hn2]

/-- **Recursive point-removal $L^q$ bound (finite-sum form).** For `0 < p`, `1 ≤ q`, a closed
path `γ` (`γ 0 = γ 1`) of finite $p$-variation on `[0, 1]`, and any `P : StrictPartition 1`, the
$L^q$ norm of `planarWindingNumber (P.interp γ)` is bounded by `(1 / 2) ^ (1 / q)` times the
partial Dirichlet sum `∑ m ∈ Finset.Ico 2 P.r, 1 / (m : ℝ) ^ (2 / (p * q))` times
`pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)`. -/
theorem rpow_integral_abs_planarWindingNumber_interp_le_sum {p q : ℝ} (hp : 0 < p)
    (hq1 : 1 ≤ q) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) (P : StrictPartition 1) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * (∑ m ∈ Finset.Ico 2 P.r, 1 / (m : ℝ) ^ (2 / (p * q))) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) :=
  rpow_integral_abs_planarWindingNumber_interp_le_sum_aux hp hq1 hclosed hvar P.r P rfl

/-- **Polygonal $L^q$ winding bound (Riemann zeta form).** Under `0 < p`, `1 ≤ q`, `q < 2 / p`,
`γ 0 = γ 1`, and finite $p$-variation on `[0, 1]`, the $L^q$ norm of
`planarWindingNumber (P.interp γ)` for every `P : StrictPartition 1` is bounded uniformly in `P`
by `(1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)`. -/
theorem rpow_integral_abs_planarWindingNumber_interp_le {p q : ℝ} (hp : 0 < p)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) (P : StrictPartition 1) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpq_pos : 0 < p * q := mul_pos hp hq0
  have hpq_lt : p * q < 2 := (lt_div_iff₀' hp).mp hq2
  have hs : 1 < 2 / (p * q) := (one_lt_div hpq_pos).mpr hpq_lt
  have hsum_le := sum_one_div_nat_rpow_le_riemannZeta_re_sub_one hs P.r
  have hbase := rpow_integral_abs_planarWindingNumber_interp_le_sum hp hq1 hclosed hvar P
  refine hbase.trans ?_
  have hV_nonneg : 0 ≤ pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) :=
    Real.rpow_nonneg (pVariationSeminorm_nonneg p γ (Icc 0 1)) _
  have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (1 / q) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hhalf_nonneg) hV_nonneg

/-- **Iterated double-integral polygonal $L^q$ winding bound.** Coordinate double-integral version
of `rpow_integral_abs_planarWindingNumber_interp_le` over `(x, y) ↦ planeVec x y`. -/
theorem rpow_double_integral_abs_planarWindingNumber_interp_le {p q : ℝ} (hp : 0 < p)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) (P : StrictPartition 1) :
    (∫ x : ℝ, ∫ y : ℝ, |planarWindingNumber (P.interp γ) (planeVec x y)| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  rw [← integral_plane_eq_double_integral
    (integrable_abs_planarWindingNumber_interp_rpow P hclosed hq0)]
  exact rpow_integral_abs_planarWindingNumber_interp_le hp hq1 hq2 hclosed hvar P

/-- **Extended-real `lintegral` polygonal $L^q$ winding bound.** Upper bound for
`∫⁻ z, ENNReal.ofReal (|planarWindingNumber (P.interp γ) z| ^ q)` uniform across all
`P : StrictPartition 1`, suited for passing to the Fatou limit along uniform subdivisions. -/
theorem lintegral_abs_planarWindingNumber_interp_rpow_le {p q : ℝ} (hp : 0 < p)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) (P : StrictPartition 1) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (|planarWindingNumber (P.interp γ) z| ^ q)) ≤
      ENNReal.ofReal
        (((1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
          pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)) ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hint := integrable_abs_planarWindingNumber_interp_rpow P hclosed hq0
  have hlin : (∫⁻ z : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (|planarWindingNumber (P.interp γ) z| ^ q)) =
      ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) q)).symm
  rw [hlin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound := rpow_integral_abs_planarWindingNumber_interp_le hp hq1 hq2 hclosed hvar P
  have hint_nonneg :
      0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber (P.interp γ) z| ^ q :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nonneg (1 / q)) hbound hq0.le
  rwa [← Real.rpow_mul hint_nonneg, one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow

end Papers.arxiv_1801_00303

end

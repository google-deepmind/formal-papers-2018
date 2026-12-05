module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Doyle, Shikhin Sethi, "Conway's
   doughnuts", arXiv:1804.04024 (v1), https://arxiv.org/abs/1804.04024. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   the companion `README.md`.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Orientation
public import Papers.arxiv_1804_04024.Holonomy

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Conway's Doughnuts and the Cyclotomic Sine Identity

This module formalizes Section 5 of Peter Doyle and Shikhin Sethi, *Conway's doughnuts*
(`arXiv:1804.04024v1`): the cyclotomic sine product identity, the corner fan existence and
closed-form radial/angular coordinates inside an oriented Euclidean triangle, the general existence
theorem for Conway's `n`-doughnuts (`n ≥ 2` outer fans, `n ≥ 3` inner isosceles triangles), and its
specializations at `n = 2, 3, 4` plus non-vacuity on `ℂ` at `n = 5`.

Throughout, `\tau = 2\pi`, so `\frac{k}{2n}\tau = \frac{k\pi}{n}`.

## Main declarations

- `norm_exp_I_sub_exp_I`, `cyclotomic_sin_abs_prod`, `cyclotomic_sin_identity`,
  `cyclotomic_sin_ratio`: cyclotomic sine product identity and ratio form.
- `isValidTriangleAngles_corner`, `corner_fan_exists`, `corner_fan_exterior_oangle`,
  `corner_fan_dist_eq`, `corner_fan_oangle_eq`: corner fan construction and coordinates.
- `conway_doughnut_outside_exists`, `conway_doughnut_exists`: general `n`-doughnut theorem.
- `conway_doughnut_n2_collapse`, `conway_doughnut_n3_morley`, `conway_doughnut_n4_conway`,
  `conway_doughnut_n5_nonempty_complex`: low-`n` specializations and non-vacuity on `ℂ`.

## Source correspondence

- `dough.tex` Section 5 (lines 300--441; Theorem 5, Propositions 6--7, Figures 6--8).
-/

public section

namespace Papers.arxiv_1804_04024

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

/-! ### Cyclotomic Sine Identity -/

/-- Chord length on the unit circle: `|e^{i\alpha} - e^{i\beta}| = 2 |\sin((\alpha - \beta)/2)|`. -/
theorem norm_exp_I_sub_exp_I (α β : ℝ) :
    ‖Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  have hfac : Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β) =
      Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma cpow_sub_one_eq_prod {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    z ^ n - 1 =
      ∏ k ∈ Finset.range n, (z - Complex.exp (2 * Real.pi * Complex.I * k / n)) := by
  have hpos : 0 < n := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have heval := congrArg (Polynomial.eval z) (Polynomial.X_pow_sub_one_eq_prod hpos hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at heval
  have hinj : Set.InjOn (fun k : ℕ ↦ ζ ^ k) (Finset.range n : Set ℕ) := fun a ha b hb hab ↦
    hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hsub : (Finset.range n).image (fun k : ℕ ↦ ζ ^ k) ⊆ Polynomial.nthRootsFinset n (1 : ℂ) := by
    intro η hη; rcases Finset.mem_image.mp hη with ⟨k, _, rfl⟩
    rw [Polynomial.mem_nthRootsFinset hpos, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hcard : (Polynomial.nthRootsFinset n (1 : ℂ)).card ≤
      ((Finset.range n).image (fun k : ℕ ↦ ζ ^ k)).card := by
    rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [heval, (Finset.eq_of_subset_of_card_le hsub hcard).symm,
    Finset.prod_image (by simpa using hinj)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1; simp only [ζ, ← Complex.exp_nat_mul]; congr 1; ring

/-- Absolute-value form of the cyclotomic sine product identity. -/
theorem cyclotomic_sin_abs_prod {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    2 * |Real.sin (n * θ)| =
      ∏ k ∈ Finset.range n, (2 * |Real.sin (θ + (k : ℝ) * Real.pi / n)|) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz := congrArg (‖·‖) (cpow_sub_one_eq_prod hn (Complex.exp (Complex.I * (2 * θ : ℝ))))
  have hlhs : ‖Complex.exp (Complex.I * (2 * θ : ℝ)) ^ n - 1‖ = 2 * |Real.sin (n * θ)| := by
    rw [← Complex.exp_nat_mul,
      show (n : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)) = Complex.I * ((2 * (n * θ) : ℝ) : ℂ) by
        push_cast; ring,
      show (1 : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) by simp, norm_exp_I_sub_exp_I]
    congr 3; ring
  rw [hlhs, norm_prod] at hz; rw [hz]
  refine Finset.prod_bij (fun k _ ↦ if k = 0 then 0 else n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; split_ifs <;> omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; split_ifs at hab <;> omega
  · intro j hj; rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp [hj0]⟩
    · exact ⟨n - j, Finset.mem_range.mpr (by omega), by simp [show n - j ≠ 0 by omega]; omega⟩
  · intro k hk; rw [Finset.mem_range] at hk
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_sub_exp_I,
      show (2 * θ - 2 * Real.pi * (k : ℝ) / (n : ℝ)) / 2 = θ - (k : ℝ) * Real.pi / n by ring]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      have hsub : θ - (k : ℝ) * Real.pi / n =
          (θ + ((n - k : ℕ) : ℝ) * Real.pi / n) - Real.pi := by
        rw [Nat.cast_sub hk.le, sub_mul, sub_div, mul_div_cancel_left₀ _ hne]; ring
      rw [hsub, Real.sin_sub_pi, abs_neg]

private lemma cyclotomic_sin_rhs_shift {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (2 : ℝ) ^ (n - 1) *
        ∏ k ∈ Finset.range n, Real.sin (θ + Real.pi / n + (k : ℝ) * Real.pi / n) =
      -((2 : ℝ) ^ (n - 1) *
        ∏ k ∈ Finset.range n, Real.sin (θ + (k : ℝ) * Real.pi / n)) := by
  rw [← mul_neg]; congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Finset.prod_range_succ, Finset.prod_range_succ',
    show θ + Real.pi / (m + 1 : ℕ) + (m : ℝ) * Real.pi / (m + 1 : ℕ) = θ + Real.pi by
      push_cast; field_simp [hm1]; ring,
    Real.sin_add_pi, mul_neg]
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
  · simp

/-- The cyclotomic sine product identity:
`\sin(n\theta) = 2^{n-1} \prod_{k=0}^{n-1} \sin(\theta + k\pi/n)`. -/
theorem cyclotomic_sin_identity {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    Real.sin (n * θ) =
      (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.range n, Real.sin (θ + (k : ℝ) * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let P : ℝ → Prop := fun x ↦
    Real.sin (n * x) =
      (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.range n, Real.sin (x + (k : ℝ) * Real.pi / n)
  have hstep : ∀ x : ℝ, P x ↔ P (x + Real.pi / n) := fun x ↦ by
    have hl : Real.sin (n * (x + Real.pi / n)) = -Real.sin (n * x) := by
      rw [show (n : ℝ) * (x + Real.pi / n) = (n : ℝ) * x + Real.pi by field_simp [hn_pos.ne'],
        Real.sin_add_pi]
    simp only [P, hl, cyclotomic_sin_rhs_shift hn x, neg_inj]
  have hbase : ∀ φ : ℝ, 0 ≤ φ → φ < Real.pi / n → P φ := fun φ hφ0 hφlt ↦ by
    dsimp only [P]
    rcases eq_or_lt_of_le hφ0 with rfl | hφpos
    · rw [mul_zero, Real.sin_zero,
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < n)) (by simp), mul_zero]
    · have habs := cyclotomic_sin_abs_prod hn φ
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Finset.abs_prod] at habs
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < n)]
        rw [pow_succ', Nat.pred_eq_sub_one]
      rw [hpow, mul_assoc] at habs
      have habs' := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) habs
      have hlpos : 0 < Real.sin (n * φ) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hn_pos hφpos) ((lt_div_iff₀' hn_pos).mp hφlt)
      have hrpos : 0 < ∏ k ∈ Finset.range n, Real.sin (φ + (k : ℝ) * Real.pi / n) := by
        refine Finset.prod_pos fun k hk ↦ Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have hk1 : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
        calc φ + (k : ℝ) * Real.pi / n
            < Real.pi / n + (k : ℝ) * Real.pi / n := by linarith
          _ = ((k : ℝ) + 1) * Real.pi / n := by ring
          _ ≤ (n : ℝ) * Real.pi / n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le) hn_pos.le
          _ = Real.pi := by field_simp [hn_pos.ne']
      rwa [abs_of_pos hlpos, abs_of_pos hrpos] at habs'
  have hshift_int : ∀ (m : ℤ) (φ : ℝ), P φ → P (φ + (m : ℝ) * (Real.pi / n)) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro φ h; simpa using h
    | succ k ih =>
      intro φ h
      rw [show φ + ((k + 1 : ℤ) : ℝ) * (Real.pi / n) =
        φ + (k : ℝ) * (Real.pi / n) + Real.pi / n by push_cast; ring]
      exact (hstep _).mp (ih φ h)
    | pred k ih =>
      intro φ h; have ih' := ih φ h
      rw [show φ + (((-k : ℤ) : ℝ) * (Real.pi / n)) =
        φ + (((-k - 1 : ℤ) : ℝ) * (Real.pi / n)) + Real.pi / n by push_cast; ring] at ih'
      exact (hstep _).mpr ih'
  set d : ℝ := Real.pi / n; have hd : 0 < d := div_pos Real.pi_pos hn_pos
  set m : ℤ := ⌊θ / d⌋; set φ : ℝ := θ - (m : ℝ) * d
  have hφ0 : 0 ≤ φ := sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le (θ / d)))
  have hφlt : φ < d := by
    have hmul : θ < ((m : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (θ / d))
    linarith [show φ = θ - (m : ℝ) * d from rfl]
  simpa [P, φ, d] using hshift_int m φ (hbase φ hφ0 hφlt)

/-- Ratio form of the cyclotomic sine identity matching the corner-fan holonomy product. -/
theorem cyclotomic_sin_ratio {n : ℕ} (hn : 1 ≤ n) {b c : ℝ}
    (hc : ∀ k : Fin n, Real.sin (c + (k.1 : ℝ) * Real.pi / n) ≠ 0)
    (hnc : Real.sin (n * c) ≠ 0) :
    (∏ k : Fin n,
        Real.sin (b + (k.1 : ℝ) * Real.pi / n) /
          Real.sin (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) =
      Real.sin (n * b) / Real.sin (n * c) := by
  rw [Finset.prod_div_distrib]
  have hrev : (∏ k : Fin n, Real.sin (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) =
      ∏ k : Fin n, Real.sin (c + (k.1 : ℝ) * Real.pi / n) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
    have hk : n - 1 - k.1 = (Fin.revPerm k).1 := by simp [Fin.val_rev]; omega
    rw [hk]
  rw [hrev]
  have hden : (∏ k : Fin n, Real.sin (c + (k.1 : ℝ) * Real.pi / n)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc k
  rw [div_eq_div_iff hden hnc]
  have hb := cyclotomic_sin_identity hn b
  have hc_id := cyclotomic_sin_identity hn c
  rw [← Fin.prod_univ_eq_prod_range] at hb hc_id
  rw [hb, hc_id]; ring

/-! ### Corner Proposition -/

section PlaneGeometry

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]
  [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-- Each triangle shape in the corner fan of an `n`-doughnut has valid positive interior angles
summing to `\pi`. -/
theorem isValidTriangleAngles_corner {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / n)
    (k : Fin n) :
    IsValidTriangleAngles a
      (b + (k.1 : ℝ) * Real.pi / n)
      (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [isValidTriangleAngles_iff]
  refine ⟨ha, by positivity, by positivity, ?_⟩
  rw [Nat.cast_sub (by omega : k.1 ≤ n - 1), Nat.cast_sub hn, Nat.cast_one]
  have hsum : a + (b + (k.1 : ℝ) * Real.pi / n) +
      (c + ((n : ℝ) - 1 - (k.1 : ℝ)) * Real.pi / n) =
      (a + b + c) + ((n : ℝ) - 1) * Real.pi / n := by ring
  rw [hsum, habc]; field_simp [hn_pos.ne']; ring

/-- **Corner Proposition**: for `a + b + c = \pi / n`, the `n` triangle shapes
`\Delta(a, b + k\pi/n, c + (n-1-k)\pi/n)` (`0 \le k < n`) fit together uniquely as a fan
at `V_A` from `V_B` to `V_C` inside `\Delta(na, nb, nc)`. -/
theorem corner_fan_exists {V_A V_B V_C : P} {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / n)
    (hABC : HasTriangleShape V_A V_B V_C (n * a) (n * b) (n * c)) :
    ∃! Q : Fin (n + 1) → P,
      Q 0 = V_B ∧ Q (Fin.last n) = V_C ∧
      ∀ k : Fin n, HasTriangleShape V_A (Q k.castSucc) (Q k.succ)
        a (b + (k.1 : ℝ) * Real.pi / n) (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n) := by
  let fa : Fin n → ℝ := fun _ ↦ a
  let fb : Fin n → ℝ := fun k ↦ b + (k.1 : ℝ) * Real.pi / n
  let fc : Fin n → ℝ := fun k ↦ c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n
  have hvalid : ∀ k : Fin n, IsValidTriangleAngles (fa k) (fb k) (fc k) :=
    fun k ↦ isValidTriangleAngles_corner hn ha hb hc habc k
  let Q : Fin (n + 1) → P := ringPoint V_A V_B fb fc fa
  have hQ0 : Q 0 = V_B := ringPoint_zero V_A V_B fb fc fa
  have hQfan : ∀ k : Fin n, HasTriangleShape V_A (Q k.castSucc) (Q k.succ) (fa k) (fb k) (fc k) :=
    fun k ↦ (ringPoint_hasTriangleShape hABC.ne₂₁ (fun j ↦ (hvalid j).cyclic) k).cyclic.cyclic
  have hc_ne : ∀ k : Fin n, Real.sin (c + (k.1 : ℝ) * Real.pi / n) ≠ 0 := fun k ↦ by
    have hv := (hvalid k.rev).sin_ne_zero₃
    have hidx : n - 1 - k.rev.1 = k.1 := by simp [Fin.val_rev]; omega
    rwa [show fc k.rev = c + (k.1 : ℝ) * Real.pi / n by simp only [fc, hidx]] at hv
  have hprod : ∏ k : Fin n, Real.sin (fb k) / Real.sin (fc k) =
      Real.sin (n * b) / Real.sin (n * c) :=
    cyclotomic_sin_ratio hn hc_ne hABC.valid.sin_ne_zero₃
  have houter : HasTriangleShape V_A V_B (Q (Fin.last n)) (n * a) (n * b) (n * c) := by
    simpa [hQ0] using hasTriangleShape_of_fan (by simpa [hQ0] using hABC.ne₂₁) hQfan
      hABC.valid (by simp [fa]) hprod
  refine ⟨Q, ⟨hQ0, hasTriangleShape_unique₃ houter hABC, hQfan⟩, ?_⟩
  rintro Q' ⟨hQ'0, _, hQ'fan⟩; funext k
  induction k using Fin.induction with
  | zero => exact hQ'0.trans hQ0.symm
  | succ i ih =>
    have h1 := (hQ'fan i).cyclic; rw [ih] at h1
    exact hasTriangleShape_unique₂ h1 (hQfan i).cyclic

/-- At every interior vertex `Q_k` (`1 ≤ k < n`) of a corner fan, the oriented angle facing the
doughnut hole (`\measuredangle(Q_{k-1}, Q_k, Q_{k+1})`) equals `a + (n - 1)\pi / n`
(and the reversed fan-side angle equals `b + c + \pi`). -/
theorem corner_fan_exterior_oangle {V_A : P} {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (habc : a + b + c = Real.pi / n) {Q : Fin (n + 1) → P}
    (hfan : ∀ j : Fin n, HasTriangleShape V_A (Q j.castSucc) (Q j.succ)
      a (b + (j.1 : ℝ) * Real.pi / n) (c + ((n - 1 - j.1 : ℕ) : ℝ) * Real.pi / n))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∡ (Q ⟨k - 1, by omega⟩) (Q ⟨k, by omega⟩) (Q ⟨k + 1, by omega⟩) =
      ((a + ((n - 1 : ℕ) : ℝ) * Real.pi / n : ℝ) : Real.Angle) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprev := hfan ⟨k - 1, by omega⟩; have hnext := hfan ⟨k, hkn⟩
  have hprev_succ : (⟨k - 1, by omega⟩ : Fin n).succ = ⟨k, by omega⟩ := by ext; simp; omega
  rw [show (⟨k - 1, by omega⟩ : Fin n).castSucc = ⟨k - 1, by omega⟩ from rfl, hprev_succ] at hprev
  rw [show (⟨k, hkn⟩ : Fin n).castSucc = ⟨k, by omega⟩ from rfl,
    show (⟨k, hkn⟩ : Fin n).succ = ⟨k + 1, by omega⟩ from rfl] at hnext
  have h2 : ∡ V_A (Q ⟨k, by omega⟩) (Q ⟨k - 1, by omega⟩) =
      ((c + ((n - k : ℕ) : ℝ) * Real.pi / n : ℝ) : Real.Angle) := by
    simpa [show n - 1 - (k - 1) = n - k by omega] using hprev.oangle₃
  have hrev_angle : ∡ (Q ⟨k + 1, by omega⟩) (Q ⟨k, by omega⟩) (Q ⟨k - 1, by omega⟩) =
      ((b + c + Real.pi : ℝ) : Real.Angle) := by
    rw [← EuclideanGeometry.oangle_add hnext.ne₃₂ hnext.ne₁₂ hprev.ne₂₃, hnext.oangle₂, h2,
      ← Real.Angle.coe_add]
    congr 1; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']; ring
  rw [oangle_rev, hrev_angle, neg_eq_iff_add_eq_zero, ← Real.Angle.coe_add]
  have h2pi : b + c + Real.pi + (a + ((n - 1 : ℕ) : ℝ) * Real.pi / n) = 2 * Real.pi := by
    rw [Nat.cast_sub hn, Nat.cast_one,
      show b + c + Real.pi + (a + ((n : ℝ) - 1) * Real.pi / n) =
        (a + b + c) + Real.pi + ((n : ℝ) - 1) * Real.pi / n by ring, habc]
    field_simp [hn_pos.ne']; ring
  rw [h2pi, Real.Angle.coe_two_pi]

/-- Closed-form distance from the corner vertex `V_A` to the `k`-th fan vertex `Q_k`. -/
theorem corner_fan_dist_eq {V_A V_B : P} {n : ℕ} {a b c : ℝ} {Q : Fin (n + 1) → P}
    (hQ0 : Q 0 = V_B)
    (hfan : ∀ j : Fin n, HasTriangleShape V_A (Q j.castSucc) (Q j.succ)
      a (b + (j.1 : ℝ) * Real.pi / n) (c + ((n - 1 - j.1 : ℕ) : ℝ) * Real.pi / n))
    (k : Fin (n + 1)) :
    dist (Q k) V_A = dist V_B V_A *
      ∏ j ∈ Finset.range k.1,
        Real.sin (b + (j : ℝ) * Real.pi / n) /
          Real.sin (c + ((n - 1 - j : ℕ) : ℝ) * Real.pi / n) := by
  induction k using Fin.induction with
  | zero => simp [hQ0]
  | succ i ih =>
    rw [Fin.val_succ, Finset.prod_range_succ, (hfan i).cyclic.dist_eq_mul_sin_div_sin, ih,
      Fin.val_castSucc]; ring

/-- Closed-form oriented angle `\measuredangle(V_B, V_A, Q_k) = k \cdot a` at `V_A`. -/
theorem corner_fan_oangle_eq {V_A V_B : P} {n : ℕ} {a b c : ℝ} {Q : Fin (n + 1) → P}
    (hQ0 : Q 0 = V_B)
    (hfan : ∀ j : Fin n, HasTriangleShape V_A (Q j.castSucc) (Q j.succ)
      a (b + (j.1 : ℝ) * Real.pi / n) (c + ((n - 1 - j.1 : ℕ) : ℝ) * Real.pi / n))
    (k : Fin (n + 1)) :
    ∡ V_B V_A (Q k) = (((k.1 : ℝ) * a : ℝ) : Real.Angle) := by
  induction k using Fin.induction with
  | zero => simp [hQ0]
  | succ i ih =>
    have hBA : V_B ≠ V_A := by
      have h0 := (hfan ⟨0, Nat.zero_lt_of_lt i.isLt⟩).ne₂₁
      rwa [show (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin n).castSucc = 0 from rfl, hQ0] at h0
    rw [← EuclideanGeometry.oangle_add hBA (hfan i).ne₂₁ (hfan i).ne₃₁, ih, (hfan i).oangle₁,
      ← Real.Angle.coe_add]
    congr 1; rw [Fin.val_castSucc, Fin.val_succ]; push_cast; ring

/-! ### Conway's Doughnuts -/

private lemma shared_edge_vertex_of_fans {V_A V_B : P} {n : ℕ} (hn : 2 ≤ n)
    {a b c : ℝ} {QA QB : Fin (n + 1) → P} (hQA0 : QA 0 = V_B)
    (hQA : ∀ k : Fin n, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
      a (b + (k.1 : ℝ) * Real.pi / n) (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n))
    (hQBlast : QB (Fin.last n) = V_A)
    (hQB : ∀ k : Fin n, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
      b (c + (k.1 : ℝ) * Real.pi / n) (a + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) :
    QA ⟨1, by omega⟩ = QB ⟨n - 1, by omega⟩ := by
  have h1 := hQA ⟨0, by omega⟩
  rw [show (⟨0, by omega⟩ : Fin n).castSucc = 0 from rfl, hQA0,
    show (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ from rfl] at h1
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.sub_zero] at h1
  have h2 := hQB ⟨n - 1, by omega⟩
  have h2s : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by ext; simp; omega
  rw [show (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ from rfl, h2s, hQBlast] at h2
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, add_zero] at h2
  exact hasTriangleShape_unique₃ h1 h2.cyclic.cyclic

/-- **Conway's doughnuts (outer ring)**: for every `n ≥ 2` and triangle `(V_A, V_B, V_C)` of shape
`\Delta(na, nb, nc)` with `a + b + c = \pi / n`, the three corner fans `QA, QB, QC` exist and share
their three outer edge triangles (`QA 1 = QB (n - 1)`, `QB 1 = QC (n - 1)`, `QC 1 = QA (n - 1)`). -/
theorem conway_doughnut_outside_exists {V_A V_B V_C : P} {n : ℕ} (hn : 2 ≤ n)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = Real.pi / n)
    (hABC : HasTriangleShape V_A V_B V_C (n * a) (n * b) (n * c)) :
    ∃ QA QB QC : Fin (n + 1) → P,
      (QA 0 = V_B ∧ QA (Fin.last n) = V_C ∧
        ∀ k : Fin n, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
          a (b + (k.1 : ℝ) * Real.pi / n) (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) ∧
      (QB 0 = V_C ∧ QB (Fin.last n) = V_A ∧
        ∀ k : Fin n, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
          b (c + (k.1 : ℝ) * Real.pi / n) (a + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) ∧
      (QC 0 = V_A ∧ QC (Fin.last n) = V_B ∧
        ∀ k : Fin n, HasTriangleShape V_C (QC k.castSucc) (QC k.succ)
          c (a + (k.1 : ℝ) * Real.pi / n) (b + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) ∧
      QA ⟨1, by omega⟩ = QB ⟨n - 1, by omega⟩ ∧
      QB ⟨1, by omega⟩ = QC ⟨n - 1, by omega⟩ ∧
      QC ⟨1, by omega⟩ = QA ⟨n - 1, by omega⟩ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨QA, ⟨hQA0, hQAlast, hQA⟩, _⟩ := corner_fan_exists hn1 ha hb hc habc hABC
  obtain ⟨QB, ⟨hQB0, hQBlast, hQB⟩, _⟩ :=
    corner_fan_exists hn1 hb hc ha (by linarith) hABC.cyclic
  obtain ⟨QC, ⟨hQC0, hQClast, hQC⟩, _⟩ :=
    corner_fan_exists hn1 hc ha hb (by linarith) hABC.cyclic.cyclic
  exact ⟨QA, QB, QC, ⟨hQA0, hQAlast, hQA⟩, ⟨hQB0, hQBlast, hQB⟩, ⟨hQC0, hQClast, hQC⟩,
    shared_edge_vertex_of_fans hn hQA0 hQA hQBlast hQB,
    shared_edge_vertex_of_fans hn hQB0 hQB hQClast hQC,
    shared_edge_vertex_of_fans hn hQC0 hQC hQAlast hQA⟩

private lemma inner_isosceles_of_fans {V_A V_B : P} {n : ℕ} (hn : 3 ≤ n)
    {a b c : ℝ} (habc : a + b + c = Real.pi / n) {QA QB : Fin (n + 1) → P} (hQA0 : QA 0 = V_B)
    (hQA : ∀ k : Fin n, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
      a (b + (k.1 : ℝ) * Real.pi / n) (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n))
    (hQB : ∀ k : Fin n, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
      b (c + (k.1 : ℝ) * Real.pi / n) (a + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n))
    (hshared : QA ⟨1, by omega⟩ = QB ⟨n - 1, by omega⟩) :
    HasTriangleShape (QB ⟨n - 2, by omega⟩) (QA ⟨2, by omega⟩) (QA ⟨1, by omega⟩)
      (Real.pi / n) (Real.pi / n) (((n - 2 : ℕ) : ℝ) * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let O : P := QA ⟨1, by omega⟩
  let Qr : Fin 4 → P := ![QA ⟨2, by omega⟩, V_A, V_B, QB ⟨n - 2, by omega⟩]
  let ar : Fin 4 → ℝ := ![c + ((n - 2 : ℕ) : ℝ) * Real.pi / n, a, b, Real.pi / n]
  let br : Fin 4 → ℝ := ![a, b, c + ((n - 2 : ℕ) : ℝ) * Real.pi / n, Real.pi / n]
  let cr : Fin 4 → ℝ := ![b + Real.pi / n, c + ((n - 1 : ℕ) : ℝ) * Real.pi / n,
    a + Real.pi / n, ((n - 2 : ℕ) : ℝ) * Real.pi / n]
  have hQA1 : HasTriangleShape V_A (QA ⟨1, by omega⟩) (QA ⟨2, by omega⟩)
      a (b + Real.pi / n) (c + ((n - 2 : ℕ) : ℝ) * Real.pi / n) := by
    have h := hQA ⟨1, by omega⟩
    rw [show (⟨1, by omega⟩ : Fin n).castSucc = ⟨1, by omega⟩ from rfl,
      show (⟨1, by omega⟩ : Fin n).succ = ⟨2, by omega⟩ from rfl] at h
    simpa [show n - 1 - 1 = n - 2 by omega] using h
  have hQA0' : HasTriangleShape V_A V_B (QA ⟨1, by omega⟩)
      a b (c + ((n - 1 : ℕ) : ℝ) * Real.pi / n) := by
    have h := hQA ⟨0, by omega⟩
    rw [show (⟨0, by omega⟩ : Fin n).castSucc = 0 from rfl, hQA0,
      show (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ from rfl] at h
    simpa using h
  have hQBn2 : HasTriangleShape V_B (QB ⟨n - 2, by omega⟩) (QA ⟨1, by omega⟩)
      b (c + ((n - 2 : ℕ) : ℝ) * Real.pi / n) (a + Real.pi / n) := by
    have h := hQB ⟨n - 2, by omega⟩
    have hs2 : (⟨n - 2, by omega⟩ : Fin n).succ = ⟨n - 1, by omega⟩ := by ext; simp; omega
    rw [show (⟨n - 2, by omega⟩ : Fin n).castSucc = ⟨n - 2, by omega⟩ from rfl, hs2,
      ← hshared] at h
    simpa [show n - 1 - (n - 2) = 1 by omega] using h
  have hvalid : ∀ i : Fin 4, IsValidTriangleAngles (ar i) (br i) (cr i) := fun i ↦ by
    fin_cases i
    · exact hQA1.cyclic.cyclic.valid
    · exact hQA0'.valid
    · exact hQBn2.valid
    · change IsValidTriangleAngles (Real.pi / n) (Real.pi / n) (((n - 2 : ℕ) : ℝ) * Real.pi / n)
      rw [isValidTriangleAngles_iff]
      refine ⟨div_pos Real.pi_pos hn_pos, div_pos Real.pi_pos hn_pos,
        div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hn_pos, ?_⟩
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; field_simp [hn_pos.ne']; ring
  have hsum : holonomyAngle cr = 2 * Real.pi := by
    rw [holonomyAngle_def, Fin.sum_univ_four]
    simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
      show b + Real.pi / n + (c + ((n : ℝ) - 1) * Real.pi / n) + (a + Real.pi / n) +
        ((n : ℝ) - 2) * Real.pi / n = (a + b + c) + (2 * (n : ℝ) - 1) * Real.pi / n by ring, habc]
    field_simp [hn_pos.ne']; ring
  have hperm : ∃ τ : Equiv.Perm (Fin 4), ∀ i : Fin 4, ar i = br (τ i) :=
    ⟨⟨![2, 0, 1, 3], ![1, 2, 0, 3], by intro x; fin_cases x <;> rfl,
      by intro x; fin_cases x <;> rfl⟩, fun i ↦ by fin_cases i <;> rfl⟩
  have hprev : ∀ (i : Fin 4) (hi : i.1 + 1 < 4),
      HasTriangleShape (Qr i) (Qr ⟨i.1 + 1, hi⟩) O (ar i) (br i) (cr i) := fun i hi ↦ by
    fin_cases i
    · exact hQA1.cyclic.cyclic
    · exact hQA0'
    · exact hQBn2
    · exact absurd hi (by decide)
  exact hasTriangleShape_closing_of_ez_holonomy (m := 4) (by omega) hQA1.ne₃₂ hvalid hsum hperm
    hprev

/-- **Conway's doughnuts**: for every `n ≥ 3` and triangle `(V_A, V_B, V_C)` of shape
`\Delta(na, nb, nc)` with `a + b + c = \pi / n`, the three corner fans `QA, QB, QC` share their
three outer edge triangles and enclose three inner isosceles triangles of shape
`\Delta(\pi/n, \pi/n, (n - 2)\pi/n)`. -/
theorem conway_doughnut_exists {V_A V_B V_C : P} {n : ℕ} (hn : 3 ≤ n)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = Real.pi / n)
    (hABC : HasTriangleShape V_A V_B V_C (n * a) (n * b) (n * c)) :
    ∃ QA QB QC : Fin (n + 1) → P,
      (QA 0 = V_B ∧ QA (Fin.last n) = V_C ∧
        ∀ k : Fin n, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
          a (b + (k.1 : ℝ) * Real.pi / n) (c + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) ∧
      (QB 0 = V_C ∧ QB (Fin.last n) = V_A ∧
        ∀ k : Fin n, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
          b (c + (k.1 : ℝ) * Real.pi / n) (a + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) ∧
      (QC 0 = V_A ∧ QC (Fin.last n) = V_B ∧
        ∀ k : Fin n, HasTriangleShape V_C (QC k.castSucc) (QC k.succ)
          c (a + (k.1 : ℝ) * Real.pi / n) (b + ((n - 1 - k.1 : ℕ) : ℝ) * Real.pi / n)) ∧
      QA ⟨1, by omega⟩ = QB ⟨n - 1, by omega⟩ ∧
      QB ⟨1, by omega⟩ = QC ⟨n - 1, by omega⟩ ∧
      QC ⟨1, by omega⟩ = QA ⟨n - 1, by omega⟩ ∧
      HasTriangleShape (QB ⟨n - 2, by omega⟩) (QA ⟨2, by omega⟩) (QA ⟨1, by omega⟩)
        (Real.pi / n) (Real.pi / n) (((n - 2 : ℕ) : ℝ) * Real.pi / n) ∧
      HasTriangleShape (QC ⟨n - 2, by omega⟩) (QB ⟨2, by omega⟩) (QB ⟨1, by omega⟩)
        (Real.pi / n) (Real.pi / n) (((n - 2 : ℕ) : ℝ) * Real.pi / n) ∧
      HasTriangleShape (QA ⟨n - 2, by omega⟩) (QC ⟨2, by omega⟩) (QC ⟨1, by omega⟩)
        (Real.pi / n) (Real.pi / n) (((n - 2 : ℕ) : ℝ) * Real.pi / n) := by
  obtain ⟨QA, QB, QC, ⟨hQA0, hQAlast, hQA⟩, ⟨hQB0, hQBlast, hQB⟩, ⟨hQC0, hQClast, hQC⟩,
    hsAB, hsBC, hsCA⟩ := conway_doughnut_outside_exists (by omega) ha hb hc habc hABC
  exact ⟨QA, QB, QC, ⟨hQA0, hQAlast, hQA⟩, ⟨hQB0, hQBlast, hQB⟩, ⟨hQC0, hQClast, hQC⟩,
    hsAB, hsBC, hsCA,
    inner_isosceles_of_fans hn habc hQA0 hQA hQB hsAB,
    inner_isosceles_of_fans hn (by linarith) hQB0 hQB hQC hsBC,
    inner_isosceles_of_fans hn (by linarith) hQC0 hQC hQA hsCA⟩

/-! ### Low-Degree Specializations (`n = 2, 3, 4`) -/

/-- For `n = 2`, the doughnut hole collapses to a single point (the incenter):
`QA 1 = QB 1 = QC 1`. -/
theorem conway_doughnut_n2_collapse {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / 2)
    (hABC : HasTriangleShape V_A V_B V_C (2 * a) (2 * b) (2 * c)) :
    ∃ QA QB QC : Fin 3 → P,
      (QA 0 = V_B ∧ QA (Fin.last 2) = V_C ∧
        ∀ k : Fin 2, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
          a (b + (k.1 : ℝ) * Real.pi / 2) (c + ((2 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 2)) ∧
      (QB 0 = V_C ∧ QB (Fin.last 2) = V_A ∧
        ∀ k : Fin 2, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
          b (c + (k.1 : ℝ) * Real.pi / 2) (a + ((2 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 2)) ∧
      (QC 0 = V_A ∧ QC (Fin.last 2) = V_B ∧
        ∀ k : Fin 2, HasTriangleShape V_C (QC k.castSucc) (QC k.succ)
          c (a + (k.1 : ℝ) * Real.pi / 2) (b + ((2 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 2)) ∧
      QA 1 = QB 1 ∧ QB 1 = QC 1 := by
  obtain ⟨QA, QB, QC, hQA, hQB, hQC, hsAB, hsBC, _⟩ := conway_doughnut_outside_exists (n := 2)
    (by omega) ha hb hc (by simpa using habc) (by simpa using hABC)
  exact ⟨QA, QB, QC, by simpa using hQA, by simpa using hQB, by simpa using hQC, hsAB, hsBC⟩

/-- For `n = 3`, the doughnut specializes to Morley's trisector theorem: `QB 1 = QC 2`,
`QA 2 = QC 1`, and `(QB 1, QA 2, QA 1)` is equilateral with shape `\Delta(\pi/3, \pi/3, \pi/3)`. -/
theorem conway_doughnut_n3_morley {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / 3)
    (hABC : HasTriangleShape V_A V_B V_C (3 * a) (3 * b) (3 * c)) :
    ∃ QA QB QC : Fin 4 → P,
      (QA 0 = V_B ∧ QA (Fin.last 3) = V_C ∧
        ∀ k : Fin 3, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
          a (b + (k.1 : ℝ) * Real.pi / 3) (c + ((3 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 3)) ∧
      (QB 0 = V_C ∧ QB (Fin.last 3) = V_A ∧
        ∀ k : Fin 3, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
          b (c + (k.1 : ℝ) * Real.pi / 3) (a + ((3 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 3)) ∧
      (QC 0 = V_A ∧ QC (Fin.last 3) = V_B ∧
        ∀ k : Fin 3, HasTriangleShape V_C (QC k.castSucc) (QC k.succ)
          c (a + (k.1 : ℝ) * Real.pi / 3) (b + ((3 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 3)) ∧
      QA 1 = QB 2 ∧ QB 1 = QC 2 ∧ QA 2 = QC 1 ∧
      HasTriangleShape (QB 1) (QA 2) (QA 1) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  obtain ⟨QA, QB, QC, hQA, hQB, hQC, hsAB, hsBC, hsCA, hinner, _, _⟩ := conway_doughnut_exists
    (n := 3) (by omega) ha hb hc (by simpa using habc) (by simpa using hABC)
  exact ⟨QA, QB, QC, by simpa using hQA, by simpa using hQB, by simpa using hQC,
    hsAB, hsBC, hsCA.symm, by simpa using hinner⟩

private lemma n4_inner_oangle {V_A : P} {a b c : ℝ}
    (habc : a + b + c = Real.pi / 4) {QA : Fin 5 → P} {P_prev P_next : P}
    (hQA : ∀ k : Fin 4, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
      a (b + (k.1 : ℝ) * Real.pi / 4) (c + ((4 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 4))
    (hiso1 : HasTriangleShape P_prev (QA 2) (QA 1) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2))
    (hiso2 : HasTriangleShape (QA 2) P_next (QA 3) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)) :
    ∡ P_prev (QA 2) P_next = ((a + Real.pi / 4 : ℝ) : Real.Angle) := by
  have hext : ∡ (QA 1) (QA 2) (QA 3) = ((a + 3 * Real.pi / 4 : ℝ) : Real.Angle) := by
    simpa [mul_div_assoc] using corner_fan_exterior_oangle (n := 4) (by omega)
      (by simpa using habc) (by simpa using hQA) (k := 2) (by omega) (by omega)
  have hsum : ∡ (QA 1) (QA 2) P_prev + ∡ P_prev (QA 2) P_next + ∡ P_next (QA 2) (QA 3) =
      ∡ (QA 1) (QA 2) (QA 3) := by
    rw [EuclideanGeometry.oangle_add hiso1.ne₃₂ hiso1.ne₁₂ hiso2.ne₂₁,
      EuclideanGeometry.oangle_add hiso1.ne₃₂ hiso2.ne₂₁ hiso2.ne₃₁]
  rw [hiso1.oangle₂, hiso2.oangle₁, hext,
    ← show ((Real.pi / 4 : ℝ) : Real.Angle) + ((a + Real.pi / 4 : ℝ) : Real.Angle) +
      ((Real.pi / 4 : ℝ) : Real.Angle) = ((a + 3 * Real.pi / 4 : ℝ) : Real.Angle) by
      rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]; congr 1; ring] at hsum
  exact add_left_cancel (add_right_cancel hsum)

/-- For `n = 4`, the three inner hole vertices `(QB 2, QC 2, QA 2)` form a triangle of shape
`\Delta(b + \pi/4, c + \pi/4, a + \pi/4)`. -/
theorem conway_doughnut_n4_conway {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / 4)
    (hABC : HasTriangleShape V_A V_B V_C (4 * a) (4 * b) (4 * c)) :
    ∃ QA QB QC : Fin 5 → P,
      (QA 0 = V_B ∧ QA (Fin.last 4) = V_C ∧
        ∀ k : Fin 4, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
          a (b + (k.1 : ℝ) * Real.pi / 4) (c + ((4 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 4)) ∧
      (QB 0 = V_C ∧ QB (Fin.last 4) = V_A ∧
        ∀ k : Fin 4, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
          b (c + (k.1 : ℝ) * Real.pi / 4) (a + ((4 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 4)) ∧
      (QC 0 = V_A ∧ QC (Fin.last 4) = V_B ∧
        ∀ k : Fin 4, HasTriangleShape V_C (QC k.castSucc) (QC k.succ)
          c (a + (k.1 : ℝ) * Real.pi / 4) (b + ((4 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 4)) ∧
      QA 1 = QB 3 ∧ QB 1 = QC 3 ∧ QC 1 = QA 3 ∧
      HasTriangleShape (QB 2) (QA 2) (QA 1) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape (QC 2) (QB 2) (QB 1) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape (QA 2) (QC 2) (QC 1) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape (QB 2) (QC 2) (QA 2)
        (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) := by
  obtain ⟨QA, QB, QC, ⟨hQA0, hQAlast, hQA⟩, ⟨hQB0, hQBlast, hQB⟩, ⟨hQC0, hQClast, hQC⟩,
    hsAB, hsBC, hsCA, hiA, hiB, hiC⟩ := conway_doughnut_exists (n := 4) (by omega) ha hb hc
      (by simpa using habc) (by simpa using hABC)
  have h24 : (2 : ℝ) * Real.pi / 4 = Real.pi / 2 := by ring
  simp only [Nat.cast_ofNat] at hQA hQB hQC
  simp only [Nat.reduceSub, Nat.cast_ofNat, h24] at hiA hiB hiC
  have hsAB' : QA 1 = QB 3 := hsAB; have hsBC' : QB 1 = QC 3 := hsBC
  have hsCA' : QC 1 = QA 3 := hsCA
  have h_valid := (isValidTriangleAngles_iff (b + Real.pi / 4) (c + Real.pi / 4)
    (a + Real.pi / 4)).mpr ⟨by positivity, by positivity, by positivity, by linarith⟩
  have h_angA := n4_inner_oangle habc hQA hiA (by rwa [← hsCA'])
  have h_angB := n4_inner_oangle (by linarith) hQB hiB (by rwa [← hsAB'])
  have h_angC := n4_inner_oangle (by linarith) hQC hiC (by rwa [← hsBC'])
  exact ⟨QA, QB, QC, ⟨hQA0, hQAlast, hQA⟩, ⟨hQB0, hQBlast, hQB⟩, ⟨hQC0, hQClast, hQC⟩,
    hsAB', hsBC', hsCA', hiA, hiB, hiC,
    (hasTriangleShape_iff _ _ _ _ _ _).mpr ⟨h_valid, h_angB, h_angC, h_angA⟩⟩

end PlaneGeometry

/-! ### Concrete Non-Vacuity on `ℂ` (`n = 5`) -/

section ComplexNonVacuity

/-- Real finrank of `ℂ` as a local `Fact` instance for the `n = 5` non-vacuity witness. -/
local instance instFinrankRealComplexDoughnuts : Fact (Module.finrank ℝ ℂ = 2) :=
  Complex.finrank_real_complex_fact

/-- Standard complex orientation as a local `Module.Oriented` instance for the `n = 5` witness. -/
noncomputable local instance instOrientedComplexDoughnuts : Module.Oriented ℝ ℂ (Fin 2) :=
  ⟨Complex.orientation⟩

/-- Non-vacuity sanity check on `ℂ` for `n = 5` with `a = \pi/30`, `b = \pi/15`, `c = \pi/10`
(so the outer triangle is a `(\pi/6, \pi/3, \pi/2)` right triangle): a genuine 5-doughnut
configuration with outer corner fans and three inner isosceles triangles exists in `ℂ`. -/
theorem conway_doughnut_n5_nonempty_complex :
    ∃ V_A V_B V_C : ℂ,
      HasTriangleShape V_A V_B V_C
        (5 * (Real.pi / 30)) (5 * (Real.pi / 15)) (5 * (Real.pi / 10)) ∧
      ∃ QA QB QC : Fin 6 → ℂ,
        (QA 0 = V_B ∧ QA (Fin.last 5) = V_C ∧
          ∀ k : Fin 5, HasTriangleShape V_A (QA k.castSucc) (QA k.succ)
            (Real.pi / 30) (Real.pi / 15 + (k.1 : ℝ) * Real.pi / 5)
            (Real.pi / 10 + ((5 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 5)) ∧
        (QB 0 = V_C ∧ QB (Fin.last 5) = V_A ∧
          ∀ k : Fin 5, HasTriangleShape V_B (QB k.castSucc) (QB k.succ)
            (Real.pi / 15) (Real.pi / 10 + (k.1 : ℝ) * Real.pi / 5)
            (Real.pi / 30 + ((5 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 5)) ∧
        (QC 0 = V_A ∧ QC (Fin.last 5) = V_B ∧
          ∀ k : Fin 5, HasTriangleShape V_C (QC k.castSucc) (QC k.succ)
            (Real.pi / 10) (Real.pi / 30 + (k.1 : ℝ) * Real.pi / 5)
            (Real.pi / 15 + ((5 - 1 - k.1 : ℕ) : ℝ) * Real.pi / 5)) ∧
        QA 1 = QB 4 ∧ QB 1 = QC 4 ∧ QC 1 = QA 4 ∧
        HasTriangleShape (QB 3) (QA 2) (QA 1) (Real.pi / 5) (Real.pi / 5) (3 * Real.pi / 5) ∧
        HasTriangleShape (QC 3) (QB 2) (QB 1) (Real.pi / 5) (Real.pi / 5) (3 * Real.pi / 5) ∧
        HasTriangleShape (QA 3) (QC 2) (QC 1) (Real.pi / 5) (Real.pi / 5) (3 * Real.pi / 5) := by
  obtain ⟨V_A, V_B, V_C, hABC⟩ := exists_hasTriangleShape (V := ℂ) (P := ℂ)
    ((isValidTriangleAngles_iff (5 * (Real.pi / 30)) (5 * (Real.pi / 15))
      (5 * (Real.pi / 10))).mpr ⟨by positivity, by positivity, by positivity, by ring⟩)
  refine ⟨V_A, V_B, V_C, hABC, ?_⟩
  simpa using conway_doughnut_exists (n := 5) (by omega) (by positivity) (by positivity)
    (by positivity) (show Real.pi / 30 + Real.pi / 15 + Real.pi / 10 = Real.pi / ((5 : ℕ) : ℝ) by
      push_cast; ring) (by simpa using hABC)

end ComplexNonVacuity

end Papers.arxiv_1804_04024

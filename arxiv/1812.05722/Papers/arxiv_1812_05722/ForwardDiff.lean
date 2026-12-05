module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Mecheri, Sid Ahmed Ould Ahmed
   Mahmoud, "Classes of operators related to m-isometric operators", arXiv:1812.05722,
   https://arxiv.org/abs/1812.05722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_05722.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Coprime.Basic

/-!
# Forward-Difference Calculus, GCD Reduction, and Power-Bounded $(m, C)$-Isometries

Forward-difference operators on complex sequences, polynomial Bézout reduction for common
annihilators, greatest-common-divisor reduction for powers of $(m, C)$-isometries, and
power-preserving / power-bounded rigidity for $(m, C)$-isometric operators in
Salah Mecheri and Sid Ahmed Ould Ahmed Mahmoud,
*Classes of operators related to $m$-isometric operators* (`arXiv:1812.05722`),
formalized in Lean with standard Lean axioms:

1. **Forward difference operators and shift polynomials on `ℕ → ℂ`**:
   `stepFwdDiff`, binomial expansion `iterated_stepFwdDiff` and signed variant
   `iterated_stepFwdDiff_signed`, the left-shift endomorphism `shiftEnd`, and polynomial
   evaluation `aeval_one_sub_X_pow_shiftEnd`.
2. **Polynomial coprimality and repaired GCD sequence annihilator (Lemma 2.9, `main.tex`,
   lines 297–312)**: coprimality of cyclotomic-like quotients in `ℂ[X]` via root analysis and
   Bézout's identity, yielding `lemma2_2_repaired` (Hedayatian–Moghaddam [HYM], Lemma 3.15).
3. **GCD reduction and coprime-exponent corollaries (Theorem 2.10 and Corollary 2.11, `main.tex`,
   lines 315–351)**: `theorem2_4`, `corollary2_2_part1`, `corollary2_2_part2`, and
   `corollary2_2_part3`.
4. **Power invariance and power-bounded reduction (`main.tex`, lines 230 and 294)**:
   unconditional proofs of `IsMCIsometry.pow` (Chō–Ko–Lee [CKL], Theorem 2.1) and
   `IsMCIsometry.isOneCIsometry_of_powerBounded` (Chō–Ko–Lee [CKL], Theorem 3.1).

## Main declarations

- `Papers.arxiv_1812_05722.stepFwdDiff`,
  `Papers.arxiv_1812_05722.stepFwdDiff_def`,
  `Papers.arxiv_1812_05722.stepFwdDiff_apply`,
  `Papers.arxiv_1812_05722.iterated_stepFwdDiff`,
  `Papers.arxiv_1812_05722.iterated_stepFwdDiff_signed`,
  `Papers.arxiv_1812_05722.shiftEnd`,
  `Papers.arxiv_1812_05722.shiftEnd_def`,
  `Papers.arxiv_1812_05722.shiftEnd_apply`,
  `Papers.arxiv_1812_05722.aeval_one_sub_X_pow_shiftEnd`.
- `Papers.arxiv_1812_05722.lemma2_2_repaired`.
- `Papers.arxiv_1812_05722.theorem2_4`,
  `Papers.arxiv_1812_05722.corollary2_2_part1`,
  `Papers.arxiv_1812_05722.corollary2_2_part2`,
  `Papers.arxiv_1812_05722.corollary2_2_part3`.
- `Papers.arxiv_1812_05722.IsMCIsometry.pow`,
  `Papers.arxiv_1812_05722.IsMCIsometry.isOneCIsometry_of_powerBounded`.

## Source correspondence

- `main.tex` (`arXiv:1812.05722`):
  - Lemma 2.9 (Hedayatian–Moghaddam [HYM], Lemma 3.15; lines 297–312, equations `(2.1)`–`(2.3)`):
    `stepFwdDiff`, `iterated_stepFwdDiff`, `iterated_stepFwdDiff_signed`, `shiftEnd`,
    `aeval_one_sub_X_pow_shiftEnd`, `lemma2_2_repaired`.
  - Theorem 2.10 (greatest-common-divisor reduction for powers of $(m, C)$-isometries,
    lines 315–334): `theorem2_4`.
  - Corollary 2.11 (coprime-exponent corollaries for $(m, C)$-isometries, lines 339–351):
    `corollary2_2_part1`, `corollary2_2_part2`, `corollary2_2_part3`.
  - Power invariance of $(m, C)$-isometries (Chō–Ko–Lee [CKL], Theorem 2.1, cited at line 230):
    `IsMCIsometry.pow`.
  - Power-bounded $(m, C)$-isometries are $(1, C)$-isometries (Chō–Ko–Lee [CKL], Theorem 3.1,
    cited at line 294): `IsMCIsometry.isOneCIsometry_of_powerBounded`.

## Formalization notes

- In `main.tex`, Lemma 2.9 equation `(2.3)` (line 309) transposes the order $p = \min(m, l)$ and
  step size $q = \gcd(r, s)$ in the summation limits and indices (writing
  $\sum_{0 \le k \le q} (-1)^k \binom{q}{k} a_{pk} = 0$ instead of
  $\sum_{0 \le k \le p} (-1)^k \binom{p}{k} a_{qk + j} = 0$ for all $j \ge 0$, and repeating the
  same index swap in the proof of Theorem 2.10 at line 331). `lemma2_2_repaired` formalizes the
  mathematically valid identity with order $\min(m, l)$, step size $\gcd(r, s)$, and arbitrary
  shift $j \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_1812_05722

open InnerProductSpace ContinuousLinearMap Polynomial PaperLib.InnerProductSpace
open scoped InnerProductSpace

/-! ### 1. Forward Difference Operators and Shift Endomorphism on Sequences -/

section ForwardDiff

/-- Forward difference `ℂ`-linear endomorphism with step size `r` on complex sequences:
`(stepFwdDiff r a) j = a (j + r) - a j`. -/
@[expose] def stepFwdDiff (r : ℕ) : Module.End ℂ (ℕ → ℂ) where
  toFun a j := a (j + r) - a j
  map_add' _ _ := by ext; dsimp; ring
  map_smul' _ _ := by ext; dsimp; ring

/-- Definitional expansion of `stepFwdDiff`. -/
theorem stepFwdDiff_def (r : ℕ) :
    stepFwdDiff r =
      { toFun := fun a j ↦ a (j + r) - a j
        map_add' := fun _ _ ↦ by ext; dsimp; ring
        map_smul' := fun _ _ ↦ by ext; dsimp; ring } :=
  rfl

/-- Pointwise evaluation of `stepFwdDiff`. -/
@[simp]
theorem stepFwdDiff_apply (r : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    stepFwdDiff r a j = a (j + r) - a j :=
  rfl

/-- Binomial expansion of the `m`-fold iterate of `stepFwdDiff r`:
`((stepFwdDiff r ^ m) a) j = ∑ k ∈ Finset.range (m + 1), (-1)^(m - k) * choose m k • a (r * k + j)`.
-/
theorem iterated_stepFwdDiff (r m : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    ((stepFwdDiff r ^ m) a) j =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • a (r * k + j) := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    simp
  | succ m ih =>
    have hsucc : ((stepFwdDiff r ^ (m + 1)) a) j =
        ((stepFwdDiff r ^ m) a) (j + r) - ((stepFwdDiff r ^ m) a) j := by
      rw [pow_succ', mul_apply_eq_comp]
      rfl
    rw [hsucc, ih (j + r), ih j]
    have hshift :
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • a (r * k + (j + r)) =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m + 1 - (k + 1)) * (m.choose k : ℤ)) • a (r * (k + 1) + j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
      congr 2
      ring
    rw [hshift, Finset.sum_range_succ' (fun k ↦
      ((-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ)) • a (r * k + j)) (m + 1)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero, zero_add]
    have hchoose :
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℤ)) • a (r * (k + 1) + j) =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m + 1 - (k + 1)) * (m.choose k : ℤ)) • a (r * (k + 1) + j) +
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m + 1 - (k + 1)) * (m.choose (k + 1) : ℤ)) • a (r * (k + 1) + j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_smul]
    rw [hchoose, Finset.sum_range_succ (fun k ↦
      ((-1 : ℤ) ^ (m + 1 - (k + 1)) * (m.choose (k + 1) : ℤ)) • a (r * (k + 1) + j)) m,
      Finset.sum_range_succ' (fun k ↦
      ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • a (r * k + j)) m]
    simp only [Nat.cast_one, mul_one, Nat.sub_self, pow_zero, Nat.choose_zero_right, mul_zero,
      zero_add, Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero, pow_succ']
    have htail :
        ∑ k ∈ Finset.range m,
          ((-1 : ℤ) ^ (m + 1 - (k + 1)) * (m.choose (k + 1) : ℤ)) • a (r * (k + 1) + j) =
        -(∑ k ∈ Finset.range m,
          ((-1 : ℤ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℤ)) • a (r * (k + 1) + j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      have hsub : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ', neg_one_mul, neg_mul, neg_smul]
    rw [htail]
    simp only [neg_one_mul, neg_smul]
    abel

/-- Signed complex-coefficient expansion of the `m`-fold iterate of `stepFwdDiff r`:
`((stepFwdDiff r ^ m) a) j = (-1)^m * ∑ k ∈ range (m + 1), (-1)^k * choose m k * a (r * k + j)`.
-/
theorem iterated_stepFwdDiff_signed (r m : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    ((stepFwdDiff r ^ m) a) j =
      (-1 : ℂ) ^ m *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ k * (m.choose k : ℂ) * a (r * k + j) := by
  rw [iterated_stepFwdDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  push_cast
  have hsign : (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := by
    have h2 : (-1 : ℂ) ^ (m - k) * ((-1 : ℂ) ^ 2) ^ k = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    simpa using h2
  rw [hsign]
  ring

private lemma iterated_stepFwdDiff_eq_zero_iff (r m : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    ((stepFwdDiff r ^ m) a) j = 0 ↔
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ k * (m.choose k : ℂ) * a (r * k + j) = 0 := by
  rw [iterated_stepFwdDiff_signed, mul_eq_zero]
  simp

/-- Left-shift `ℂ`-linear endomorphism `(shiftEnd a) j = a (j + 1)` on `ℕ → ℂ`. -/
@[expose] def shiftEnd : Module.End ℂ (ℕ → ℂ) where
  toFun a j := a (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `shiftEnd`. -/
theorem shiftEnd_def :
    shiftEnd =
      { toFun := fun a j ↦ a (j + 1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Pointwise evaluation of `shiftEnd`. -/
@[simp]
theorem shiftEnd_apply (a : ℕ → ℂ) (j : ℕ) : shiftEnd a j = a (j + 1) :=
  rfl

private lemma shiftEnd_pow_apply (r : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    (shiftEnd ^ r) a j = a (j + r) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, shiftEnd_apply, ih]
    congr 1
    omega

private lemma one_sub_shiftEnd_pow_apply (r : ℕ) (a : ℕ → ℂ) :
    (1 - shiftEnd ^ r) a = -stepFwdDiff r a := by
  ext j
  simp [shiftEnd_pow_apply]

/-- Polynomial evaluation of `(1 - X ^ r) ^ m` at `shiftEnd` equals
`((-1 : ℤ) ^ m) • (stepFwdDiff r ^ m)`. -/
theorem aeval_one_sub_X_pow_shiftEnd (r m : ℕ) (a : ℕ → ℂ) :
    Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X ^ r) ^ m) a =
      ((-1 : ℤ) ^ m) • ((stepFwdDiff r ^ m) a) := by
  rw [map_pow, map_sub, map_one, map_pow, Polynomial.aeval_X]
  induction m with
  | zero =>
    rw [pow_zero, one_apply_eq_self, pow_zero, one_zsmul, pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zsmul,
      one_sub_shiftEnd_pow_apply, smul_neg, pow_succ', neg_one_mul, neg_smul, pow_succ',
      mul_apply_eq_comp]

end ForwardDiff

/-! ### 2. Polynomial Coprimality and Repaired GCD Sequence Lemma -/

section PolynomialBezout

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma isCoprime_geom_sum_of_no_common_root {P Q : ℂ[X]} (hP : P ≠ 0)
    (hroot : ∀ z : ℂ, P.eval z = 0 → Q.eval z = 0 → False) :
    IsCoprime.{0} P Q := by
  let g := EuclideanDomain.gcd P Q
  have hg_dvd_P : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hg_dvd_Q : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hg_ne : g ≠ 0 := fun hg0 ↦ hP (zero_dvd_iff.mp (hg0 ▸ hg_dvd_P))
  have hdeg : g.natDegree = 0 := by
    by_contra hdeg_ne
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (Polynomial.degree_ne_of_natDegree_ne hdeg_ne)
    rw [Polynomial.IsRoot] at hz
    exact hroot z (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hg_dvd_P hz)
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hg_dvd_Q hz)
  have hg_eq : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc_ne : g.coeff 0 ≠ 0 := by
    intro hc0
    apply hg_ne
    rw [hg_eq, hc0, map_zero]
  refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA P Q,
    Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB P Q, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab P Q
  calc
    Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA P Q * P +
        Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB P Q * Q
      = Polynomial.C (g.coeff 0)⁻¹ *
          (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) := by
          ring
    _ = Polynomial.C (g.coeff 0)⁻¹ * g := by rw [← hbez]
    _ = Polynomial.C (g.coeff 0)⁻¹ * Polynomial.C (g.coeff 0) :=
          congr_arg (Polynomial.C (g.coeff 0)⁻¹ * ·) hg_eq
    _ = Polynomial.C ((g.coeff 0)⁻¹ * g.coeff 0) := (map_mul _ _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hc_ne, map_one]

private lemma isCoprime_cyclotomic_quotients {r' s' q : ℕ} (hr' : 1 ≤ r')
    (hcop : Nat.Coprime r' s') :
    IsCoprime.{0}
      (∑ u ∈ Finset.range r', ((Polynomial.X : ℂ[X]) ^ q) ^ u)
      (∑ v ∈ Finset.range s', ((Polynomial.X : ℂ[X]) ^ q) ^ v) := by
  let A : ℂ[X] := ∑ u ∈ Finset.range r', ((Polynomial.X : ℂ[X]) ^ q) ^ u
  let B : ℂ[X] := ∑ v ∈ Finset.range s', ((Polynomial.X : ℂ[X]) ^ q) ^ v
  have hA_eval1 : A.eval 1 = (r' : ℂ) := by
    simp [A, eval_finset_sum]
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hA_eval1
    exact Nat.cast_ne_zero.mpr (by omega) hA_eval1.symm
  refine isCoprime_geom_sum_of_no_common_root hA_ne fun z hzA hzB ↦ ?_
  have hzA' : ∑ u ∈ Finset.range r', (z ^ q) ^ u = 0 := by
    simpa [A, eval_finset_sum] using hzA
  have hzB' : ∑ v ∈ Finset.range s', (z ^ q) ^ v = 0 := by
    simpa [B, eval_finset_sum] using hzB
  have hzr : (z ^ q) ^ r' = 1 := by
    have hmul := mul_geom_sum (z ^ q) r'
    rw [hzA', mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hzs : (z ^ q) ^ s' = 1 := by
    have hmul := mul_geom_sum (z ^ q) s'
    rw [hzB', mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hzq_ne : z ^ q ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hr')] at hzr
    exact zero_ne_one hzr
  have hbez := Nat.gcd_eq_gcd_ab r' s'
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hzq1 : z ^ q = 1 := by
    calc
      z ^ q = (z ^ q) ^ (1 : ℤ) := (zpow_one _).symm
      _ = (z ^ q) ^ ((r' : ℤ) * Nat.gcdA r' s' + (s' : ℤ) * Nat.gcdB r' s') := by rw [← hbez]
      _ = ((z ^ q) ^ (r' : ℤ)) ^ Nat.gcdA r' s' * ((z ^ q) ^ (s' : ℤ)) ^ Nat.gcdB r' s' := by
            rw [zpow_add₀ hzq_ne, zpow_mul, zpow_mul]
      _ = 1 := by simp [zpow_natCast, hzr, hzs]
  rw [hzq1, one_geom_sum] at hzA'
  exact Nat.cast_ne_zero.mpr (by omega) hzA'

private lemma isCoprime_cyclotomic_quotient_one_sub {r' q : ℕ} (hr' : 1 ≤ r') :
    IsCoprime.{0}
      (∑ u ∈ Finset.range r', ((Polynomial.X : ℂ[X]) ^ q) ^ u)
      ((1 : ℂ[X]) - Polynomial.X ^ q) := by
  let A : ℂ[X] := ∑ u ∈ Finset.range r', ((Polynomial.X : ℂ[X]) ^ q) ^ u
  have hA_eval1 : A.eval 1 = (r' : ℂ) := by
    simp [A, eval_finset_sum]
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hA_eval1
    exact Nat.cast_ne_zero.mpr (by omega) hA_eval1.symm
  refine isCoprime_geom_sum_of_no_common_root hA_ne fun z hzA hz1 ↦ ?_
  have hzA' : ∑ u ∈ Finset.range r', (z ^ q) ^ u = 0 := by
    simpa [A, eval_finset_sum] using hzA
  have hzq1 : z ^ q = 1 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X] at hz1
    exact (sub_eq_zero.mp hz1).symm
  rw [hzq1, one_geom_sum] at hzA'
  exact Nat.cast_ne_zero.mpr (by omega) hzA'

private lemma one_sub_X_pow_gcd_mem_ideal {r s m l : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ U V : ℂ[X],
      ((1 : ℂ[X]) - Polynomial.X ^ Nat.gcd r s) ^ min m l =
        U * ((1 : ℂ[X]) - Polynomial.X ^ r) ^ m +
          V * ((1 : ℂ[X]) - Polynomial.X ^ s) ^ l := by
  set q := Nat.gcd r s
  set r' := r / q
  set s' := s / q
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_left s (by omega)
  have hqr : q * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hqs : q * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hr' : 1 ≤ r' := by
    rcases Nat.eq_zero_or_pos r' with hr0 | hr_pos
    · rw [hr0, mul_zero] at hqr
      omega
    · exact hr_pos
  have hs' : 1 ≤ s' := by
    rcases Nat.eq_zero_or_pos s' with hs0 | hs_pos
    · rw [hs0, mul_zero] at hqs
      omega
    · exact hs_pos
  have hcop : Nat.Coprime r' s' := Nat.coprime_div_gcd_div_gcd hq_pos
  let A : ℂ[X] := ∑ u ∈ Finset.range r', ((Polynomial.X : ℂ[X]) ^ q) ^ u
  let B : ℂ[X] := ∑ v ∈ Finset.range s', ((Polynomial.X : ℂ[X]) ^ q) ^ v
  have hfac_r : (1 : ℂ[X]) - Polynomial.X ^ r = ((1 : ℂ[X]) - Polynomial.X ^ q) * A := by
    have hmul := mul_geom_sum ((Polynomial.X : ℂ[X]) ^ q) r'
    calc
      (1 : ℂ[X]) - Polynomial.X ^ r = (1 : ℂ[X]) - ((Polynomial.X : ℂ[X]) ^ q) ^ r' := by
        rw [← hqr, pow_mul]
      _ = -(((Polynomial.X : ℂ[X]) ^ q) ^ r' - 1) := by ring
      _ = -(((Polynomial.X : ℂ[X]) ^ q - 1) * A) := by rw [hmul]
      _ = ((1 : ℂ[X]) - Polynomial.X ^ q) * A := by ring
  have hfac_s : (1 : ℂ[X]) - Polynomial.X ^ s = ((1 : ℂ[X]) - Polynomial.X ^ q) * B := by
    have hmul := mul_geom_sum ((Polynomial.X : ℂ[X]) ^ q) s'
    calc
      (1 : ℂ[X]) - Polynomial.X ^ s = (1 : ℂ[X]) - ((Polynomial.X : ℂ[X]) ^ q) ^ s' := by
        rw [← hqs, pow_mul]
      _ = -(((Polynomial.X : ℂ[X]) ^ q) ^ s' - 1) := by ring
      _ = -(((Polynomial.X : ℂ[X]) ^ q - 1) * B) := by rw [hmul]
      _ = ((1 : ℂ[X]) - Polynomial.X ^ q) * B := by ring
  have hAB : IsCoprime.{0} A B := isCoprime_cyclotomic_quotients hr' hcop
  have hA1 : IsCoprime.{0} A ((1 : ℂ[X]) - Polynomial.X ^ q) :=
    isCoprime_cyclotomic_quotient_one_sub hr'
  have hB1 : IsCoprime.{0} B ((1 : ℂ[X]) - Polynomial.X ^ q) :=
    isCoprime_cyclotomic_quotient_one_sub hs'
  rcases le_total m l with hml | hlm
  · have hcop' : IsCoprime.{0} (A ^ m) (((1 : ℂ[X]) - Polynomial.X ^ q) ^ (l - m) * B ^ l) :=
      (hA1.pow (m := m) (n := l - m)).mul_right (hAB.pow (m := m) (n := l))
    obtain ⟨U, V, hUV⟩ := hcop'
    refine ⟨U, V, ?_⟩
    rw [min_eq_left hml, hfac_r, hfac_s, mul_pow, mul_pow]
    calc
      ((1 : ℂ[X]) - Polynomial.X ^ q) ^ m
        = ((1 : ℂ[X]) - Polynomial.X ^ q) ^ m *
            (U * A ^ m + V * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ (l - m) * B ^ l)) := by
          rw [hUV, mul_one]
      _ = U * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ m * A ^ m) +
            V * ((((1 : ℂ[X]) - Polynomial.X ^ q) ^ m *
              ((1 : ℂ[X]) - Polynomial.X ^ q) ^ (l - m)) * B ^ l) := by
          ring
      _ = U * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ m * A ^ m) +
            V * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ l * B ^ l) := by
          rw [← pow_add, Nat.add_sub_of_le hml]
  · have hcop' : IsCoprime.{0} (((1 : ℂ[X]) - Polynomial.X ^ q) ^ (m - l) * A ^ m) (B ^ l) :=
      (hB1.symm.pow (m := m - l) (n := l)).mul_left (hAB.pow (m := m) (n := l))
    obtain ⟨U, V, hUV⟩ := hcop'
    refine ⟨U, V, ?_⟩
    rw [min_eq_right hlm, hfac_r, hfac_s, mul_pow, mul_pow]
    calc
      ((1 : ℂ[X]) - Polynomial.X ^ q) ^ l
        = ((1 : ℂ[X]) - Polynomial.X ^ q) ^ l *
            (U * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ (m - l) * A ^ m) + V * B ^ l) := by
          rw [hUV, mul_one]
      _ = U * ((((1 : ℂ[X]) - Polynomial.X ^ q) ^ l *
              ((1 : ℂ[X]) - Polynomial.X ^ q) ^ (m - l)) * A ^ m) +
            V * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ l * B ^ l) := by
          ring
      _ = U * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ m * A ^ m) +
            V * (((1 : ℂ[X]) - Polynomial.X ^ q) ^ l * B ^ l) := by
          rw [← pow_add, Nat.add_sub_of_le hlm]

/-- If a complex sequence `a : ℕ → ℂ` is annihilated by both the `m`-th forward difference of step
`r` and the `l`-th forward difference of step `s` (`1 ≤ r, s`), then it is annihilated by the
`min m l`-th forward difference of step `Nat.gcd r s` (generalizing `main.tex`, Lemma 2.9 to all
`m, l : ℕ`). -/
theorem lemma2_2_repaired (a : ℕ → ℂ) {r s m l : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ha_r : ∀ j : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (m.choose k : ℂ) * a (r * k + j) = 0)
    (ha_s : ∀ j : ℕ,
      ∑ k ∈ Finset.range (l + 1), (-1 : ℂ) ^ k * (l.choose k : ℂ) * a (s * k + j) = 0) :
    ∀ j : ℕ,
      ∑ k ∈ Finset.range (min m l + 1),
        (-1 : ℂ) ^ k * ((min m l).choose k : ℂ) * a (Nat.gcd r s * k + j) = 0 := by
  have hdiff_r : (stepFwdDiff r ^ m) a = 0 := by
    ext j
    exact (iterated_stepFwdDiff_eq_zero_iff r m a j).mpr (ha_r j)
  have hdiff_s : (stepFwdDiff s ^ l) a = 0 := by
    ext j
    exact (iterated_stepFwdDiff_eq_zero_iff s l a j).mpr (ha_s j)
  obtain ⟨U, V, hUV⟩ := one_sub_X_pow_gcd_mem_ideal (m := m) (l := l) hr hs
  have hsmul_q : ((-1 : ℤ) ^ min m l) • ((stepFwdDiff (Nat.gcd r s) ^ min m l) a) = 0 := by
    calc
      ((-1 : ℤ) ^ min m l) • ((stepFwdDiff (Nat.gcd r s) ^ min m l) a)
        = Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X ^ Nat.gcd r s) ^ min m l) a :=
          (aeval_one_sub_X_pow_shiftEnd (Nat.gcd r s) (min m l) a).symm
      _ = Polynomial.aeval shiftEnd
            (U * ((1 : ℂ[X]) - Polynomial.X ^ r) ^ m +
              V * ((1 : ℂ[X]) - Polynomial.X ^ s) ^ l) a := by
          rw [hUV]
      _ = Polynomial.aeval shiftEnd U
              (Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X ^ r) ^ m) a) +
            Polynomial.aeval shiftEnd V
              (Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X ^ s) ^ l) a) := by
          simp [map_add, map_mul, mul_apply_eq_comp]
      _ = Polynomial.aeval shiftEnd U (((-1 : ℤ) ^ m) • ((stepFwdDiff r ^ m) a)) +
            Polynomial.aeval shiftEnd V (((-1 : ℤ) ^ l) • ((stepFwdDiff s ^ l) a)) := by
          rw [aeval_one_sub_X_pow_shiftEnd, aeval_one_sub_X_pow_shiftEnd]
      _ = 0 := by simp [hdiff_r, hdiff_s]
  have hdiff_q : (stepFwdDiff (Nat.gcd r s) ^ min m l) a = 0 := by
    have hmul := congr_arg (fun f : ℕ → ℂ ↦ ((-1 : ℤ) ^ min m l) • f) hsmul_q
    simp only [smul_zero, smul_smul, ← mul_pow] at hmul
    simpa using hmul
  intro j
  exact (iterated_stepFwdDiff_eq_zero_iff (Nat.gcd r s) (min m l) a j).mp (congr_fun hdiff_q j)

end PolynomialBezout

/-! ### 3. GCD Reduction and Coprime-Exponent Corollaries for $(m, C)$-Isometries -/

section GCDReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isMCIsometry_pow_iff_stepFwdDiff {m r : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H} :
    IsMCIsometry m C (T ^ r) ↔
      ∀ x : H, ((stepFwdDiff r ^ m) (fun j ↦ ⟪(T ^ j) x, C ((T ^ j) x)⟫_ℂ)) 0 = 0 := by
  rw [isMCIsometry_iff_inner hC]
  refine forall_congr' fun x ↦ ?_
  rw [iterated_stepFwdDiff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h using 2 with k
    rw [add_zero, ← pow_mul]
  · convert h using 2 with k
    rw [add_zero, ← pow_mul]

/-- If `T ^ r` is an `(m, C)`-isometry and `T ^ s` is an `(l, C)`-isometry with `1 ≤ r, s`, then
`T ^ Nat.gcd r s` is a `(min m l, C)`-isometry (generalizing `main.tex`, Theorem 2.10 to all
`m, l : ℕ`). -/
theorem theorem2_4 {r s m l : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hTr : IsMCIsometry m C (T ^ r)) (hTs : IsMCIsometry l C (T ^ s)) :
    IsMCIsometry (min m l) C (T ^ Nat.gcd r s) := by
  rw [isMCIsometry_pow_iff_stepFwdDiff hC] at hTr hTs ⊢
  intro x
  let a : ℕ → ℂ := fun j ↦ ⟪(T ^ j) x, C ((T ^ j) x)⟫_ℂ
  have ha_r : ∀ j : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (m.choose k : ℂ) * a (r * k + j) = 0 := by
    intro j
    refine (iterated_stepFwdDiff_eq_zero_iff r m a j).mp ?_
    have hj := hTr ((T ^ j) x)
    convert hj using 1
    rw [iterated_stepFwdDiff, iterated_stepFwdDiff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp only [a]
    rw [pow_add, mul_apply_eq_comp, add_zero]
  have ha_s : ∀ j : ℕ,
      ∑ k ∈ Finset.range (l + 1), (-1 : ℂ) ^ k * (l.choose k : ℂ) * a (s * k + j) = 0 := by
    intro j
    refine (iterated_stepFwdDiff_eq_zero_iff s l a j).mp ?_
    have hj := hTs ((T ^ j) x)
    convert hj using 1
    rw [iterated_stepFwdDiff, iterated_stepFwdDiff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp only [a]
    rw [pow_add, mul_apply_eq_comp, add_zero]
  exact (iterated_stepFwdDiff_eq_zero_iff (Nat.gcd r s) (min m l) a 0).mpr
    (lemma2_2_repaired a hr hs ha_r ha_s 0)

/-- If `T` is an `(m, C)`-isometry (`1 ≤ m`) and `T ^ s` is a `(1, C)`-isometry (`1 ≤ s`), then
`T` is a `(1, C)`-isometry (`main.tex`, Corollary 2.11(1)). -/
theorem corollary2_2_part1 {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsMCIsometry m C T) (hTs : IsMCIsometry 1 C (T ^ s)) :
    IsMCIsometry 1 C T := by
  have hT1 : IsMCIsometry m C (T ^ 1) := by simpa using hT
  have hg : IsMCIsometry (min m 1) C (T ^ Nat.gcd 1 s) :=
    theorem2_4 le_rfl hs hC hT1 hTs
  simpa [min_eq_right hm] using hg

/-- If `T ^ r` and `T ^ (r + 1)` are both `(m, C)`-isometries (`1 ≤ r`), then `T` is an
`(m, C)`-isometry (generalizing `main.tex`, Corollary 2.11(2) to all `m : ℕ`). -/
theorem corollary2_2_part2 {r m : ℕ} (hr : 1 ≤ r) {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hTr : IsMCIsometry m C (T ^ r)) (hTr1 : IsMCIsometry m C (T ^ (r + 1))) :
    IsMCIsometry m C T := by
  have hg : IsMCIsometry (min m m) C (T ^ Nat.gcd r (r + 1)) :=
    theorem2_4 hr (by omega) hC hTr hTr1
  have hcop : Nat.gcd r (r + 1) = 1 := by simp
  simpa [hcop] using hg

/-- If `T ^ r` is an `(m, C)`-isometry and `T ^ (r + 1)` is an `(l, C)`-isometry with `1 ≤ r` and
`m < l`, then `T` is an `(m, C)`-isometry (generalizing `main.tex`, Corollary 2.11(3) to all
`m : ℕ`). -/
theorem corollary2_2_part3 {r m l : ℕ} (hr : 1 ≤ r) (hml : m < l)
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hTr : IsMCIsometry m C (T ^ r)) (hTr1 : IsMCIsometry l C (T ^ (r + 1))) :
    IsMCIsometry m C T := by
  have hg : IsMCIsometry (min m l) C (T ^ Nat.gcd r (r + 1)) :=
    theorem2_4 hr (by omega) hC hTr hTr1
  have hcop : Nat.gcd r (r + 1) = 1 := by simp
  simpa [hcop, min_eq_left (Nat.le_of_lt hml)] using hg

end GCDReduction

/-! ### 4. Power Invariance and Power-Bounded Rigidity for $(m, C)$-Isometries -/

section PowerAndPowerBounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every power `T ^ k` (`k : ℕ`) of an `(m, C)`-isometry `T` is again an `(m, C)`-isometry
(generalizing Chō–Ko–Lee [CKL], Theorem 2.1 to all `k : ℕ`). -/
theorem IsMCIsometry.pow {m k : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H} (hT : IsMCIsometry m C T) :
    IsMCIsometry m C (T ^ k) := by
  have hdvd : ((1 : ℂ[X]) - Polynomial.X) ^ m ∣ ((1 : ℂ[X]) - Polynomial.X ^ k) ^ m := by
    refine pow_dvd_pow_of_dvd ?_ m
    refine ⟨∑ u ∈ Finset.range k, (Polynomial.X : ℂ[X]) ^ u, ?_⟩
    have hmul := mul_geom_sum (Polynomial.X : ℂ[X]) k
    calc
      (1 : ℂ[X]) - Polynomial.X ^ k = -((Polynomial.X : ℂ[X]) ^ k - 1) := by ring
      _ = -(((Polynomial.X : ℂ[X]) - 1) * ∑ u ∈ Finset.range k, (Polynomial.X : ℂ[X]) ^ u) := by
        rw [hmul]
      _ = ((1 : ℂ[X]) - Polynomial.X) * ∑ u ∈ Finset.range k, (Polynomial.X : ℂ[X]) ^ u := by
        ring
  obtain ⟨Q, hQ⟩ := hdvd
  rw [isMCIsometry_pow_iff_stepFwdDiff hC]
  intro x
  let a : ℕ → ℂ := fun j ↦ ⟪(T ^ j) x, C ((T ^ j) x)⟫_ℂ
  have hdiff1 : (stepFwdDiff 1 ^ m) a = 0 := by
    ext j
    have hj := (isMCIsometry_pow_iff_stepFwdDiff hC (r := 1)).mp (by simpa using hT) ((T ^ j) x)
    convert hj using 1
    rw [iterated_stepFwdDiff, iterated_stepFwdDiff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only [a]
    rw [pow_add, mul_apply_eq_comp, one_mul, add_zero]
  have hsmul_k : ((-1 : ℤ) ^ m) • ((stepFwdDiff k ^ m) a) = 0 := by
    calc
      ((-1 : ℤ) ^ m) • ((stepFwdDiff k ^ m) a)
        = Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X ^ k) ^ m) a :=
          (aeval_one_sub_X_pow_shiftEnd k m a).symm
      _ = Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X) ^ m * Q) a := by rw [hQ]
      _ = Polynomial.aeval shiftEnd Q
            (Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X) ^ m) a) := by
          rw [mul_comm, map_mul, mul_apply_eq_comp]
      _ = Polynomial.aeval shiftEnd Q
            (Polynomial.aeval shiftEnd (((1 : ℂ[X]) - Polynomial.X ^ 1) ^ m) a) := by
          simp
      _ = Polynomial.aeval shiftEnd Q (((-1 : ℤ) ^ m) • ((stepFwdDiff 1 ^ m) a)) := by
          rw [aeval_one_sub_X_pow_shiftEnd]
      _ = 0 := by simp [hdiff1]
  have hdiffk : (stepFwdDiff k ^ m) a = 0 := by
    have hmul := congr_arg (fun f : ℕ → ℂ ↦ ((-1 : ℤ) ^ m) • f) hsmul_k
    simp only [smul_zero, smul_smul, ← mul_pow] at hmul
    simpa using hmul
  exact congr_fun hdiffk 0

private lemma mcDeltaEnd_add_one_pow_one {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T : H →L[ℂ] H) :
    ∀ k : ℕ, ((mcDeltaEnd C T + 1) ^ k) 1 = (T.adjoint ^ k) * conjOp C (T ^ k)
  | 0 => by simp [hC.conjOp_one]
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, mcDeltaEnd_add_one_pow_one hC T k]
    simp only [LinearMap.add_apply, mcDeltaEnd_apply, one_apply_eq_self, sub_add_cancel]
    rw [pow_succ', pow_succ, hC.conjOp_mul]
    noncomm_ring

private lemma adjoint_pow_mul_conjOp_pow_eq_sum {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T : H →L[ℂ] H) (k : ℕ) :
    (T.adjoint ^ k) * conjOp C (T ^ k) =
      ∑ j ∈ Finset.range (k + 1), k.choose j • mcIsometryOp j C T := by
  rw [← mcDeltaEnd_add_one_pow_one hC T k, (Commute.one_right (mcDeltaEnd C T)).add_pow k,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul,
    mcIsometryOp_eq_mcDeltaEnd_pow hC]

private lemma mcIsometryOp_eq_zero_of_le {m j : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} (hT : IsMCIsometry m C T) (hmj : m ≤ j) :
    mcIsometryOp j C T = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  clear hmj
  induction d with
  | zero => simpa using isMCIsometry_iff.mp hT
  | succ d ih =>
    rw [← add_assoc, mcIsometryOp_succ hC, ih]
    simp

private lemma sub_pow_le_factorial_mul_choose :
    ∀ p k : ℕ, p ≤ k → (k - p) ^ p ≤ p.factorial * k.choose p
  | 0, _, _ => by simp
  | p + 1, k, hpk => by
    have h1 : (p + 1).factorial * k.choose (p + 1) = (k - p) * (p.factorial * k.choose p) := by
      have hfac1 := Nat.choose_mul_factorial_mul_factorial hpk
      have hfac2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hpk)
      have hsub : (k - p).factorial = (k - p) * (k - (p + 1)).factorial := by
        have heq : k - p = (k - (p + 1)) + 1 := by omega
        rw [heq, Nat.factorial_succ]
      have hpos : 0 < (k - (p + 1)).factorial := Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (p + 1).factorial * k.choose (p + 1) * (k - (p + 1)).factorial
          = k.choose (p + 1) * (p + 1).factorial * (k - (p + 1)).factorial := by ring
        _ = k.factorial := hfac1
        _ = k.choose p * p.factorial * (k - p).factorial := hfac2.symm
        _ = (k - p) * (p.factorial * k.choose p) * (k - (p + 1)).factorial := by
          rw [hsub]
          ring
    rw [h1, pow_succ']
    exact Nat.mul_le_mul (by omega)
      (le_trans (Nat.pow_le_pow_left (by omega) p)
        (sub_pow_le_factorial_mul_choose p k (Nat.le_of_succ_le hpk)))

/-- Every power-bounded `(m, C)`-isometry is a `(1, C)`-isometry. -/
theorem IsMCIsometry.isOneCIsometry_of_powerBounded {m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H} (hT : IsMCIsometry m C T)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    IsMCIsometry 1 C T := by
  classical
  rw [isMCIsometry_iff]
  by_contra h1
  have hm_gt : 1 < m := by
    by_contra hle
    exact h1 (mcIsometryOp_eq_zero_of_le hC hT (by omega))
  let S : Finset ℕ := (Finset.range m).filter (fun j ↦ mcIsometryOp j C T ≠ 0)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_gt, h1⟩
  have hS : S.Nonempty := ⟨1, h1S⟩
  let p := S.max' hS
  have hpS : p ∈ S := Finset.max'_mem S hS
  have hpm : p < m := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
  have hp_ne : mcIsometryOp p C T ≠ 0 := (Finset.mem_filter.mp hpS).2
  have hp1 : 1 ≤ p := Finset.le_max' S 1 h1S
  have hp_top : ∀ j : ℕ, p < j → mcIsometryOp j C T = 0 := by
    intro j hpj
    rcases lt_or_ge j m with hjm | hmj
    · by_contra hj0
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj0⟩
      exact not_lt_of_ge (Finset.le_max' S j hjS) hpj
    · exact mcIsometryOp_eq_zero_of_le hC hT hmj
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (T ^ 0)).trans (hM 0)
  let B : ℝ := ∑ j ∈ Finset.range p, ‖mcIsometryOp j C T‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let c : ℝ := ‖mcIsometryOp p C T‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hp_ne
  let K : ℝ := (p.factorial : ℝ) * (M ^ 2 + (p + 1 : ℝ) ^ (p - 1) * B)
  let n : ℕ := Nat.ceil (K / c) + 1
  have hn1 : 1 ≤ n := by omega
  let k : ℕ := p + n
  have hpk : p ≤ k := Nat.le_add_right p n
  have hsum_eq :
      (T.adjoint ^ k) * conjOp C (T ^ k) =
        (∑ j ∈ Finset.range p, k.choose j • mcIsometryOp j C T) +
          k.choose p • mcIsometryOp p C T := by
    rw [adjoint_pow_mul_conjOp_pow_eq_sum hC T k]
    have hsub : Finset.range (p + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.add_le_add_right hpk 1)
    rw [← Finset.sum_subset hsub (fun j _ hj_not ↦ ?_), Finset.sum_range_succ]
    have hpj : p < j := by
      rw [Finset.mem_range] at hj_not
      omega
    rw [hp_top j hpj, smul_zero]
  have hnorm_lhs : ‖(T.adjoint ^ k) * conjOp C (T ^ k)‖ ≤ M ^ 2 := by
    calc
      ‖(T.adjoint ^ k) * conjOp C (T ^ k)‖
        ≤ ‖T.adjoint ^ k‖ * ‖conjOp C (T ^ k)‖ := norm_mul_le _ _
      _ = ‖(T ^ k).adjoint‖ * ‖T ^ k‖ := by
          rw [norm_conjOp]
          congr 1
          simp [← star_eq_adjoint, star_pow]
      _ = ‖T ^ k‖ * ‖T ^ k‖ := by rw [← star_eq_adjoint, norm_star]
      _ ≤ M * M := mul_le_mul (hM k) (hM k) (norm_nonneg _) hM0
      _ = M ^ 2 := (sq M).symm
  have hnorm_tail :
      ∑ j ∈ Finset.range p, (k.choose j : ℝ) * ‖mcIsometryOp j C T‖ ≤
        (k : ℝ) ^ (p - 1) * B := by
    calc
      ∑ j ∈ Finset.range p, (k.choose j : ℝ) * ‖mcIsometryOp j C T‖
        ≤ ∑ j ∈ Finset.range p, (k : ℝ) ^ (p - 1) * ‖mcIsometryOp j C T‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjp : j ≤ p - 1 := by
            have := Finset.mem_range.mp hj
            omega
          have hchoose : (k.choose j : ℝ) ≤ (k : ℝ) ^ (p - 1) := by
            exact_mod_cast le_trans (Nat.choose_le_pow k j)
              (Nat.pow_le_pow_right (by omega : 1 ≤ k) hjp)
          exact mul_le_mul_of_nonneg_right hchoose (norm_nonneg _)
      _ = (k : ℝ) ^ (p - 1) * B := by rw [← Finset.mul_sum]
  have hchoose_bound : (k.choose p : ℝ) * c ≤ M ^ 2 + (k : ℝ) ^ (p - 1) * B := by
    have heq : k.choose p • mcIsometryOp p C T =
        (T.adjoint ^ k) * conjOp C (T ^ k) -
          ∑ j ∈ Finset.range p, k.choose j • mcIsometryOp j C T :=
      eq_sub_of_add_eq' hsum_eq.symm
    calc
      (k.choose p : ℝ) * c = ‖k.choose p • mcIsometryOp p C T‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      _ ≤ ‖(T.adjoint ^ k) * conjOp C (T ^ k)‖ +
            ‖∑ j ∈ Finset.range p, k.choose j • mcIsometryOp j C T‖ := by
          rw [heq]
          exact norm_sub_le _ _
      _ ≤ M ^ 2 + ∑ j ∈ Finset.range p, (k.choose j : ℝ) * ‖mcIsometryOp j C T‖ := by
          refine add_le_add hnorm_lhs ?_
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      _ ≤ M ^ 2 + (k : ℝ) ^ (p - 1) * B := add_le_add_right hnorm_tail (M ^ 2)
  have hfac_cast : ((k - p : ℕ) : ℝ) ^ p ≤ (p.factorial : ℝ) * (k.choose p : ℝ) := by
    exact_mod_cast sub_pow_le_factorial_mul_choose p k hpk
  have hkp : k - p = n := Nat.add_sub_cancel_left p n
  have hn_pow_pos : 0 < (n : ℝ) ^ (p - 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (p - 1) :=
    one_le_pow₀ (by exact_mod_cast hn1)
  have hk_pow : (k : ℝ) ^ (p - 1) ≤ (p + 1 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1) := by
    have hkle : (k : ℝ) ≤ (p + 1 : ℝ) * (n : ℝ) := by
      have : p + n ≤ (p + 1) * n := by
        calc
          p + n = p * 1 + n := by ring
          _ ≤ p * n + n := Nat.add_le_add_right (Nat.mul_le_mul_left p hn1) n
          _ = (p + 1) * n := by ring
      exact_mod_cast this
    calc
      (k : ℝ) ^ (p - 1) ≤ ((p + 1 : ℝ) * (n : ℝ)) ^ (p - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hkle _
      _ = (p + 1 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1) := mul_pow _ _ _
  have hlin : (n : ℝ) * c ≤ K := by
    have hstep : ((n : ℝ) * c) * (n : ℝ) ^ (p - 1) ≤ K * (n : ℝ) ^ (p - 1) := by
      calc
        ((n : ℝ) * c) * (n : ℝ) ^ (p - 1)
          = ((n : ℝ) ^ (p - 1) * (n : ℝ)) * c := by ring
        _ = (n : ℝ) ^ (p - 1 + 1) * c := by rw [pow_succ]
        _ = ((k - p : ℕ) : ℝ) ^ p * c := by rw [hkp, Nat.sub_add_cancel hp1]
        _ ≤ ((p.factorial : ℝ) * (k.choose p : ℝ)) * c :=
          mul_le_mul_of_nonneg_right hfac_cast hc_pos.le
        _ = (p.factorial : ℝ) * ((k.choose p : ℝ) * c) := by ring
        _ ≤ (p.factorial : ℝ) * (M ^ 2 + (k : ℝ) ^ (p - 1) * B) :=
          mul_le_mul_of_nonneg_left hchoose_bound (Nat.cast_nonneg _)
        _ ≤ (p.factorial : ℝ) *
              (M ^ 2 * (n : ℝ) ^ (p - 1) +
                ((p + 1 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1)) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hk_pow hB0)
          nlinarith [sq_nonneg M]
        _ = K * (n : ℝ) ^ (p - 1) := by
          dsimp only [K]
          ring
    exact le_of_mul_le_mul_right hstep hn_pow_pos
  have hceil : K / c < (n : ℝ) := by
    have hle : K / c ≤ (Nat.ceil (K / c) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (K / c) : ℝ) < (n : ℝ) := by
      dsimp only [n]
      push_cast
      linarith
    exact lt_of_le_of_lt hle hlt
  have hgt : K < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hceil
  linarith

end PowerAndPowerBounded

end Papers.arxiv_1812_05722

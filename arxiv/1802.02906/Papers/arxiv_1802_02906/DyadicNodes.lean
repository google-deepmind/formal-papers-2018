module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Polynomial.RudinShapiro.DyadicSpectrum

/-!
# Squared-Modulus Circle Lifts and Dyadic Node Identities for Rudin–Shapiro Polynomials

This module formalizes the squared-modulus functions $R_k(t) = |P_k(e^{it})|^2$ and
$R_k(t) = |Q_k(e^{it})|^2$, their quotient lifts to $K = \mathbb{R} / 2\pi\mathbb{Z}$, the dyadic
nodes $z_j = e^{i t_j}$ ($t_j = 2\pi j / 2^k$), the two-step dyadic evaluation formulas of
Section 3, and the consecutive-node product identities of Section 4 from Tamás Erdélyi,
*Improved results on the oscillation of the modulus of the Rudin-Shapiro polynomials on the unit
circle* (`arXiv:1802.02906`), proved from standard Lean axioms:

1. **Squared-modulus functions and circle lifts (`main.tex`, lines 115–120, 156, 238–241)**:
   `rsModSqP`, `rsModSqQ`, continuity, $2\pi$-periodicity, complementarity
   $R_k^P(t) + R_k^Q(t) = 2^{k+1}$, half-period shift symmetry $R_k^P(t + \pi) = R_k^Q(t)$,
   reflection identity $R_k(t) - 2^k = 2^k - R_k(t + \pi)$, and quotient lifts `rsModSqPCircle`
   and `rsModSqQCircle` on `AddCircle (2 * Real.pi)`.
2. **Dyadic angles and unit-circle nodes (`main.tex`, lines 165, 180–181)**:
   `dyadicAngle` ($t_j = 2\pi j / 2^k$), `dyadicNode` ($z_j = e^{i t_j}$), uniform spacing,
   strict monotonicity, endpoint bounds on $[0, 2\pi]$, pairwise disjointness of open dyadic
   subintervals, and half- and quarter-period root-of-unity powers $z_j^{2^{k-1}} = (-1)^j$ and
   $z_j^{2^{k-2}} = i^j$.
3. **Two-step dyadic evaluation and product identities (`main.tex`, Lemma 3.1 on lines 180–186 and
   equations (4.2)–(4.3) on lines 202–214)**:
   `lemma_3_1_even`, `lemma_3_1_odd`, combined parity-split `lemma_3_1` (with exponent
   $(-1)^{(j-1)/2}$ on odd $j \in \mathbb{Z}$ for $k \ge 2$), the $k = 1, j = 1$ boundary check
   `not_lemma_3_1_odd_one` showing why referencing $P_{k-2}, Q_{k-2}$ on line 180 requires
   $k \ge 2$ ($n = 2^k \ge 4$), companion $Q_k$ formulas `eval_rudinShapiroQ_dyadicNode_even` and
   `eval_rudinShapiroQ_dyadicNode_odd`, explicit parity-branch chains `dyadic_product_even_P`
   (eq. (4.2)) and `dyadic_product_odd_P` (eq. (4.3)), and combined consecutive-node product
   identities `dyadic_product_identity_P` and `dyadic_product_identity_Q`.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Papers.arxiv_1802_02906

/-! ### Squared-Modulus Functions and Circle Lifts -/

section ModSq

/-- The squared modulus $R_k^P(t) = |P_k(e^{it})|^2$ of the $k$-th Rudin–Shapiro polynomial on the
unit circle. -/
def rsModSqP (k : ℕ) (t : ℝ) : ℝ :=
  ‖(Polynomial.rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2

/-- The squared modulus $R_k^Q(t) = |Q_k(e^{it})|^2$ of the $k$-th companion Rudin–Shapiro
polynomial on the unit circle. -/
def rsModSqQ (k : ℕ) (t : ℝ) : ℝ :=
  ‖(Polynomial.rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2

/-- Defining equation for `rsModSqP`. -/
theorem rsModSqP_def (k : ℕ) (t : ℝ) :
    rsModSqP k t = ‖(Polynomial.rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2 := by rfl

/-- Defining equation for `rsModSqQ`. -/
theorem rsModSqQ_def (k : ℕ) (t : ℝ) :
    rsModSqQ k t = ‖(Polynomial.rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2 := by rfl

/-- Base value $|P_0(e^{it})|^2 = 1$. -/
@[simp, grind =] theorem rsModSqP_zero (t : ℝ) : rsModSqP 0 t = 1 := by simp [rsModSqP_def]

/-- Base value $|Q_0(e^{it})|^2 = 1$. -/
@[simp, grind =] theorem rsModSqQ_zero (t : ℝ) : rsModSqQ 0 t = 1 := by simp [rsModSqQ_def]

/-- Nonnegativity of $|P_k(e^{it})|^2$. -/
theorem rsModSqP_nonneg (k : ℕ) (t : ℝ) : 0 ≤ rsModSqP k t := sq_nonneg _

/-- Nonnegativity of $|Q_k(e^{it})|^2$. -/
theorem rsModSqQ_nonneg (k : ℕ) (t : ℝ) : 0 ≤ rsModSqQ k t := sq_nonneg _

/-- Continuity of $t \mapsto |P_k(e^{it})|^2$. -/
theorem continuous_rsModSqP (k : ℕ) : Continuous (rsModSqP k) := by
  rw [_root_.funext (rsModSqP_def k)]
  fun_prop

/-- Continuity of $t \mapsto |Q_k(e^{it})|^2$. -/
theorem continuous_rsModSqQ (k : ℕ) : Continuous (rsModSqQ k) := by
  rw [_root_.funext (rsModSqQ_def k)]
  fun_prop

private lemma exp_I_mul_add_two_pi (t : ℝ) :
    Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- $2\pi$-periodicity of $t \mapsto |P_k(e^{it})|^2$. -/
theorem periodic_rsModSqP (k : ℕ) : Function.Periodic (rsModSqP k) (2 * Real.pi) := fun t ↦ by
  simp only [rsModSqP_def, exp_I_mul_add_two_pi]

/-- $2\pi$-periodicity of $t \mapsto |Q_k(e^{it})|^2$. -/
theorem periodic_rsModSqQ (k : ℕ) : Function.Periodic (rsModSqQ k) (2 * Real.pi) := fun t ↦ by
  simp only [rsModSqQ_def, exp_I_mul_add_two_pi]

/-- Parallelogram complementarity identity $|P_k(e^{it})|^2 + |Q_k(e^{it})|^2 = 2^{k+1}$. -/
theorem rsModSqP_add_rsModSqQ (k : ℕ) (t : ℝ) :
    rsModSqP k t + rsModSqQ k t = (2 : ℝ) ^ (k + 1) :=
  Polynomial.norm_eval_rudinShapiroP_exp_sq_add_Q_sq k t

/-- Half-period shift symmetry $|P_k(e^{i(t+\pi)})|^2 = |Q_k(e^{it})|^2$. -/
theorem rsModSqP_add_pi (k : ℕ) (t : ℝ) : rsModSqP k (t + Real.pi) = rsModSqQ k t := by
  simp only [rsModSqP_def, rsModSqQ_def, Complex.ofReal_add,
    Polynomial.norm_eval_rudinShapiroP_exp_add_pi]

/-- Half-period shift symmetry $|Q_k(e^{i(t+\pi)})|^2 = |P_k(e^{it})|^2$. -/
theorem rsModSqQ_add_pi (k : ℕ) (t : ℝ) : rsModSqQ k (t + Real.pi) = rsModSqP k t := by
  simp only [rsModSqP_def, rsModSqQ_def, Complex.ofReal_add,
    Polynomial.norm_eval_rudinShapiroQ_exp_add_pi]

/-- Half-period reflection identity $|P_k(e^{it})|^2 - 2^k = 2^k - |P_k(e^{i(t+\pi)})|^2$. -/
theorem rsModSqP_sub_add_shift (k : ℕ) (t : ℝ) :
    rsModSqP k t - (2 : ℝ) ^ k = (2 : ℝ) ^ k - rsModSqP k (t + Real.pi) := by
  have hsum := rsModSqP_add_rsModSqQ k t
  rw [pow_succ] at hsum
  rw [rsModSqP_add_pi]
  linarith

/-- Half-period reflection identity $|Q_k(e^{it})|^2 - 2^k = 2^k - |Q_k(e^{i(t+\pi)})|^2$. -/
theorem rsModSqQ_sub_add_shift (k : ℕ) (t : ℝ) :
    rsModSqQ k t - (2 : ℝ) ^ k = (2 : ℝ) ^ k - rsModSqQ k (t + Real.pi) := by
  have hsum := rsModSqP_add_rsModSqQ k t
  rw [pow_succ] at hsum
  rw [rsModSqQ_add_pi]
  linarith

/-- Mean-level equivalence $|P_k(e^{it})|^2 = 2^k \iff |Q_k(e^{it})|^2 = 2^k$. -/
theorem rsModSqP_eq_two_pow_iff_Q (k : ℕ) (t : ℝ) :
    rsModSqP k t = (2 : ℝ) ^ k ↔ rsModSqQ k t = (2 : ℝ) ^ k := by
  have hsum := rsModSqP_add_rsModSqQ k t
  rw [pow_succ] at hsum
  constructor <;> intro h <;> linarith

/-- The squared modulus $|P_k(e^{it})|^2$ descended to `AddCircle (2 * Real.pi)`. -/
def rsModSqPCircle (k : ℕ) : AddCircle (2 * Real.pi) → ℝ := (periodic_rsModSqP k).lift

/-- The squared modulus $|Q_k(e^{it})|^2$ descended to `AddCircle (2 * Real.pi)`. -/
def rsModSqQCircle (k : ℕ) : AddCircle (2 * Real.pi) → ℝ := (periodic_rsModSqQ k).lift

/-- Defining equation for `rsModSqPCircle`. -/
theorem rsModSqPCircle_def (k : ℕ) : rsModSqPCircle k = (periodic_rsModSqP k).lift := by rfl

/-- Defining equation for `rsModSqQCircle`. -/
theorem rsModSqQCircle_def (k : ℕ) : rsModSqQCircle k = (periodic_rsModSqQ k).lift := by rfl

/-- Quotient evaluation of `rsModSqPCircle` on a real angle $t$. -/
@[simp, grind =] theorem rsModSqPCircle_coe (k : ℕ) (t : ℝ) :
    rsModSqPCircle k (t : AddCircle (2 * Real.pi)) = rsModSqP k t := by rfl

/-- Quotient evaluation of `rsModSqQCircle` on a real angle $t$. -/
@[simp, grind =] theorem rsModSqQCircle_coe (k : ℕ) (t : ℝ) :
    rsModSqQCircle k (t : AddCircle (2 * Real.pi)) = rsModSqQ k t := by rfl

/-- Continuity of `rsModSqPCircle` on `AddCircle (2 * Real.pi)`. -/
theorem continuous_rsModSqPCircle (k : ℕ) : Continuous (rsModSqPCircle k) :=
  (continuous_rsModSqP k).quotient_liftOn' _

/-- Continuity of `rsModSqQCircle` on `AddCircle (2 * Real.pi)`. -/
theorem continuous_rsModSqQCircle (k : ℕ) : Continuous (rsModSqQCircle k) :=
  (continuous_rsModSqQ k).quotient_liftOn' _

/-- Complementarity identity $|P_k(e^{ix})|^2 + |Q_k(e^{ix})|^2 = 2^{k+1}$ on
`AddCircle (2 * Real.pi)`. -/
theorem rsModSqPCircle_add_rsModSqQCircle (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqPCircle k x + rsModSqQCircle k x = (2 : ℝ) ^ (k + 1) :=
  QuotientAddGroup.induction_on x fun t ↦ rsModSqP_add_rsModSqQ k t

/-- Half-period shift symmetry on `AddCircle (2 * Real.pi)` for $P_k$. -/
theorem rsModSqPCircle_add_pi (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqPCircle k (x + (Real.pi : AddCircle (2 * Real.pi))) = rsModSqQCircle k x :=
  QuotientAddGroup.induction_on x fun t ↦ by
    rw [← QuotientAddGroup.mk_add]
    exact rsModSqP_add_pi k t

/-- Half-period shift symmetry on `AddCircle (2 * Real.pi)` for $Q_k$. -/
theorem rsModSqQCircle_add_pi (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqQCircle k (x + (Real.pi : AddCircle (2 * Real.pi))) = rsModSqPCircle k x :=
  QuotientAddGroup.induction_on x fun t ↦ by
    rw [← QuotientAddGroup.mk_add]
    exact rsModSqQ_add_pi k t

/-- Half-period antisymmetry of $|P_k(e^{ix})|^2 - 2^k$ on `AddCircle (2 * Real.pi)`. -/
theorem rsModSqPCircle_sub_eq_neg_add_pi (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqPCircle k x - (2 : ℝ) ^ k =
      -(rsModSqPCircle k (x + (Real.pi : AddCircle (2 * Real.pi))) - (2 : ℝ) ^ k) :=
  QuotientAddGroup.induction_on x fun t ↦ by
    rw [← QuotientAddGroup.mk_add, rsModSqPCircle_coe, rsModSqPCircle_coe, rsModSqP_sub_add_shift]
    ring

/-- Half-period antisymmetry of $|Q_k(e^{ix})|^2 - 2^k$ on `AddCircle (2 * Real.pi)`. -/
theorem rsModSqQCircle_sub_eq_neg_add_pi (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqQCircle k x - (2 : ℝ) ^ k =
      -(rsModSqQCircle k (x + (Real.pi : AddCircle (2 * Real.pi))) - (2 : ℝ) ^ k) :=
  QuotientAddGroup.induction_on x fun t ↦ by
    rw [← QuotientAddGroup.mk_add, rsModSqQCircle_coe, rsModSqQCircle_coe, rsModSqQ_sub_add_shift]
    ring

/-- Mean-level equivalence $|P_k(e^{ix})|^2 = 2^k \iff |Q_k(e^{ix})|^2 = 2^k$ on
`AddCircle (2 * Real.pi)`. -/
theorem rsModSqPCircle_eq_two_pow_iff_Q (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqPCircle k x = (2 : ℝ) ^ k ↔ rsModSqQCircle k x = (2 : ℝ) ^ k :=
  QuotientAddGroup.induction_on x fun t ↦ rsModSqP_eq_two_pow_iff_Q k t

end ModSq

/-! ### Dyadic Angles and Unit-Circle Nodes -/

section Nodes

/-- The $j$-th dyadic angle $t_j = 2\pi j / 2^k$ at level $k$. -/
def dyadicAngle (k : ℕ) (j : ℤ) : ℝ := 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)

/-- The $j$-th dyadic unit-circle node $z_j = e^{i t_j}$ at level $k$. -/
def dyadicNode (k : ℕ) (j : ℤ) : ℂ := Complex.exp (Complex.I * dyadicAngle k j)

/-- Defining equation for `dyadicAngle`. -/
theorem dyadicAngle_def (k : ℕ) (j : ℤ) :
    dyadicAngle k j = 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) := by rfl

/-- Defining equation for `dyadicNode`. -/
theorem dyadicNode_def (k : ℕ) (j : ℤ) :
    dyadicNode k j = Complex.exp (Complex.I * dyadicAngle k j) := by rfl

/-- Initial dyadic angle $t_0 = 0$. -/
@[simp, grind =] theorem dyadicAngle_zero (k : ℕ) : dyadicAngle k 0 = 0 := by
  simp [dyadicAngle_def]

/-- Full-period dyadic angle $t_{2^k} = 2\pi$. -/
@[simp, grind =] theorem dyadicAngle_two_pow (k : ℕ) : dyadicAngle k (2 ^ k) = 2 * Real.pi := by
  rw [dyadicAngle_def]
  have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-- Consecutive dyadic angles have uniform spacing $t_{j+1} - t_j = 2\pi / 2^k$. -/
theorem dyadicAngle_succ_sub (k : ℕ) (j : ℤ) :
    dyadicAngle k (j + 1) - dyadicAngle k j = 2 * Real.pi / (2 ^ k : ℝ) := by
  rw [dyadicAngle_def, dyadicAngle_def]
  push_cast
  ring

/-- The dyadic angles $j \mapsto 2\pi j / 2^k$ are strictly increasing in $j \in \mathbb{Z}$. -/
theorem strictMono_dyadicAngle (k : ℕ) : StrictMono (dyadicAngle k) := fun a b hab ↦ by
  rw [dyadicAngle_def, dyadicAngle_def]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Int.cast_lt.mpr hab) Real.two_pi_pos) hpos

/-- Strict ordering $t_j < t_{j+1}$ between consecutive dyadic angles. -/
theorem dyadicAngle_lt_succ (k : ℕ) (j : ℤ) : dyadicAngle k j < dyadicAngle k (j + 1) :=
  strictMono_dyadicAngle k (by omega)

/-- For $j \in \{0, \dots, 2^k - 1\}$, the left endpoint satisfies $0 \le t_j$. -/
theorem dyadicAngle_nonneg (k : ℕ) (j : Fin (2 ^ k)) : 0 ≤ dyadicAngle k j.1 := by
  rw [← dyadicAngle_zero k]
  exact (strictMono_dyadicAngle k).monotone (Int.natCast_nonneg j.1)

/-- For $j \in \{0, \dots, 2^k - 1\}$, the right endpoint satisfies $t_{j+1} \le 2\pi$. -/
theorem dyadicAngle_succ_le_two_pi (k : ℕ) (j : Fin (2 ^ k)) :
    dyadicAngle k (j.1 + 1) ≤ 2 * Real.pi := by
  rw [← dyadicAngle_two_pow k]
  exact (strictMono_dyadicAngle k).monotone (by exact_mod_cast j.2 : (j.1 : ℤ) + 1 ≤ 2 ^ k)

/-- The open dyadic subintervals $(t_j, t_{j+1})$ for $j \in \{0, \dots, 2^k - 1\}$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_dyadicIoo (k : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (2 ^ k)))
      (fun j : Fin (2 ^ k) ↦ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1))) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : dyadicAngle k (j₁.1 + 1) ≤ dyadicAngle k j₂.1 :=
      (strictMono_dyadicAngle k).monotone (by omega : (j₁.1 : ℤ) + 1 ≤ j₂.1)
    linarith [ht₁.2, ht₂.1]
  · have hle : dyadicAngle k (j₂.1 + 1) ≤ dyadicAngle k j₁.1 :=
      (strictMono_dyadicAngle k).monotone (by omega : (j₂.1 : ℤ) + 1 ≤ j₁.1)
    linarith [ht₂.2, ht₁.1]

/-- Every dyadic node $z_j = e^{i t_j}$ lies on the unit circle $|z_j| = 1$. -/
@[simp, grind =] theorem norm_dyadicNode (k : ℕ) (j : ℤ) : ‖dyadicNode k j‖ = 1 := by
  rw [dyadicNode_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Half-order power of a dyadic node: $z_j^{2^{k-1}} = (-1)^j$ for $k \ge 1$. -/
theorem dyadicNode_pow_half {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (dyadicNode k j) ^ (2 ^ (k - 1)) = (-1 : ℂ) ^ j := by
  rw [dyadicNode_def, dyadicAngle_def, ← Complex.exp_nat_mul]
  have h2k : (2 : ℂ) ^ k = 2 * (2 : ℂ) ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hne : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp :
      ((2 ^ (k - 1) : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) : ℝ) : ℂ)) =
        (j : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast; rw [h2k]; field_simp [hne]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Quarter-order power of a dyadic node: $z_j^{2^{k-2}} = i^j$ for $k \ge 2$. -/
theorem dyadicNode_pow_quarter {k : ℕ} (hk : 2 ≤ k) (j : ℤ) :
    (dyadicNode k j) ^ (2 ^ (k - 2)) = Complex.I ^ j := by
  rw [dyadicNode_def, dyadicAngle_def, ← Complex.exp_nat_mul]
  have h2k : (2 : ℂ) ^ k = 4 * (2 : ℂ) ^ (k - 2) := by
    have hsplit : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add]; ring
  have hne : (2 : ℂ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp :
      ((2 ^ (k - 2) : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) : ℝ) : ℂ)) =
        (j : ℂ) * (((Real.pi : ℂ) / 2) * Complex.I) := by
    push_cast; rw [h2k]; field_simp [hne]; ring
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

end Nodes

/-! ### Two-Step Dyadic Evaluation Formulas and Product Identities -/

section EvaluationIdentities

private lemma eval_rudinShapiroP_add_two (m : ℕ) (z : ℂ) :
    (Polynomial.rudinShapiroP (m + 2)).eval z =
      (1 + z ^ (2 ^ (m + 1))) * (Polynomial.rudinShapiroP m).eval z +
        z ^ (2 ^ m) * (1 - z ^ (2 ^ (m + 1))) * (Polynomial.rudinShapiroQ m).eval z := by
  rw [Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroQ_succ]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

private lemma eval_rudinShapiroQ_add_two (m : ℕ) (z : ℂ) :
    (Polynomial.rudinShapiroQ (m + 2)).eval z =
      (1 - z ^ (2 ^ (m + 1))) * (Polynomial.rudinShapiroP m).eval z +
        z ^ (2 ^ m) * (1 + z ^ (2 ^ (m + 1))) * (Polynomial.rudinShapiroQ m).eval z := by
  rw [Polynomial.rudinShapiroQ_succ, Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroQ_succ]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

private lemma neg_one_zpow_two_mul (u : ℤ) : (-1 : ℂ) ^ (2 * u) = 1 := by
  rw [zpow_mul]; norm_num

private lemma neg_one_zpow_two_mul_add_one (u : ℤ) : (-1 : ℂ) ^ (2 * u + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul, zpow_one, one_mul]

private lemma I_zpow_two_mul (u : ℤ) : Complex.I ^ (2 * u) = (-1 : ℂ) ^ u := by
  rw [zpow_mul, show Complex.I ^ (2 : ℤ) = -1 by simp]

private lemma I_zpow_two_mul_add_one (u : ℤ) :
    Complex.I ^ (2 * u + 1) = (-1 : ℂ) ^ u * Complex.I := by
  rw [zpow_add₀ Complex.I_ne_zero, I_zpow_two_mul, zpow_one]

private lemma dyadicNode_add_two_pow_half_even (m : ℕ) (u : ℤ) :
    (dyadicNode (m + 2) (2 * u)) ^ (2 ^ (m + 1)) = 1 := by
  have h := dyadicNode_pow_half (by omega : 1 ≤ m + 2) (2 * u)
  rwa [show m + 2 - 1 = m + 1 by omega, neg_one_zpow_two_mul] at h

private lemma dyadicNode_add_two_pow_half_odd (m : ℕ) (u : ℤ) :
    (dyadicNode (m + 2) (2 * u + 1)) ^ (2 ^ (m + 1)) = -1 := by
  have h := dyadicNode_pow_half (by omega : 1 ≤ m + 2) (2 * u + 1)
  rwa [show m + 2 - 1 = m + 1 by omega, neg_one_zpow_two_mul_add_one] at h

/-- Even-index dyadic evaluation identity $P_k(z_{2u}) = 2 P_{k-2}(z_{2u})$ for $k \ge 2$ and
$u \in \mathbb{Z}$. -/
theorem lemma_3_1_even {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    (Polynomial.rudinShapiroP k).eval (dyadicNode k (2 * u)) =
      2 * (Polynomial.rudinShapiroP (k - 2)).eval (dyadicNode k (2 * u)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [eval_rudinShapiroP_add_two, dyadicNode_add_two_pow_half_even, Nat.add_sub_cancel]
  ring

/-- Odd-index dyadic evaluation identity $P_k(z_{2u+1}) = (-1)^u (2i) Q_{k-2}(z_{2u+1})$ for
$k \ge 2$ and $u \in \mathbb{Z}$. -/
theorem lemma_3_1_odd {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    (Polynomial.rudinShapiroP k).eval (dyadicNode k (2 * u + 1)) =
      (-1 : ℂ) ^ u * (2 * Complex.I) *
        (Polynomial.rudinShapiroQ (k - 2)).eval (dyadicNode k (2 * u + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqtr : (dyadicNode (m + 2) (2 * u + 1)) ^ (2 ^ m) = (-1 : ℂ) ^ u * Complex.I := by
    simpa only [Nat.add_sub_cancel, I_zpow_two_mul_add_one] using
      dyadicNode_pow_quarter (by omega : 2 ≤ m + 2) (2 * u + 1)
  rw [eval_rudinShapiroP_add_two, dyadicNode_add_two_pow_half_odd, hqtr, Nat.add_sub_cancel]
  ring

/-- Combined parity-split dyadic evaluation identity for $P_k(z_j)$ ($k \ge 2$, $j \in \mathbb{Z}$):
$P_k(z_j) = 2 P_{k-2}(z_j)$ when $j = 2u$ is even, and
$P_k(z_j) = (-1)^{(j-1)/2} 2i \, Q_{k-2}(z_j)$ when $j = 2u + 1$ is odd. -/
theorem lemma_3_1 {k : ℕ} (hk : 2 ≤ k) (j : ℤ) :
    (∀ u : ℤ, j = 2 * u →
      (Polynomial.rudinShapiroP k).eval (dyadicNode k j) =
        2 * (Polynomial.rudinShapiroP (k - 2)).eval (dyadicNode k j)) ∧
    (∀ u : ℤ, j = 2 * u + 1 →
      (Polynomial.rudinShapiroP k).eval (dyadicNode k j) =
        (-1 : ℂ) ^ ((j - 1) / 2) * 2 * Complex.I *
          (Polynomial.rudinShapiroQ (k - 2)).eval (dyadicNode k j)) := by
  refine ⟨fun u hj ↦ ?_, fun u hj ↦ ?_⟩
  · subst hj
    exact lemma_3_1_even hk u
  · subst hj
    have hdiv : (2 * u + 1 - 1) / 2 = u := by omega
    rw [hdiv, mul_assoc ((-1 : ℂ) ^ u) 2 Complex.I]
    exact lemma_3_1_odd hk u

/-- Boundary check at $k = 1, j = 1$: $z_1 = -1$ gives $P_1(z_1) = 0$, whereas
$(-1)^{(1-1)/2} 2i \, Q_0(z_1) = 2i \neq 0$, confirming that the two-step dyadic reduction requires
$k \ge 2$ ($2^k \ge 4$). -/
theorem not_lemma_3_1_odd_one :
    (Polynomial.rudinShapiroP 1).eval (dyadicNode 1 1) = 0 ∧
      (Polynomial.rudinShapiroP 1).eval (dyadicNode 1 1) ≠
        (-1 : ℂ) ^ (((1 : ℤ) - 1) / 2) * 2 * Complex.I *
          (Polynomial.rudinShapiroQ (1 - 2)).eval (dyadicNode 1 1) := by
  have hnode : dyadicNode 1 1 = -1 := by
    simpa using dyadicNode_pow_half (le_rfl : 1 ≤ 1) 1
  have hevalP : (Polynomial.rudinShapiroP 1).eval (dyadicNode 1 1) = 0 := by
    rw [Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroP_zero,
      Polynomial.rudinShapiroQ_zero, hnode]
    simp
  refine ⟨hevalP, ?_⟩
  rw [hevalP, show (1 - 2 : ℕ) = 0 by rfl, Polynomial.rudinShapiroQ_zero, Polynomial.eval_one,
    show ((1 : ℤ) - 1) / 2 = 0 by omega, zpow_zero, one_mul, mul_one]
  exact (mul_ne_zero two_ne_zero Complex.I_ne_zero).symm

/-- Companion even-index dyadic evaluation identity
$Q_k(z_{2u}) = (-1)^u \cdot 2 \, Q_{k-2}(z_{2u})$ for $k \ge 2$ and $u \in \mathbb{Z}$. -/
theorem eval_rudinShapiroQ_dyadicNode_even {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    (Polynomial.rudinShapiroQ k).eval (dyadicNode k (2 * u)) =
      (-1 : ℂ) ^ u * 2 * (Polynomial.rudinShapiroQ (k - 2)).eval (dyadicNode k (2 * u)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqtr : (dyadicNode (m + 2) (2 * u)) ^ (2 ^ m) = (-1 : ℂ) ^ u := by
    simpa only [Nat.add_sub_cancel, I_zpow_two_mul] using
      dyadicNode_pow_quarter (by omega : 2 ≤ m + 2) (2 * u)
  rw [eval_rudinShapiroQ_add_two, dyadicNode_add_two_pow_half_even, hqtr, Nat.add_sub_cancel]
  ring

/-- Companion odd-index dyadic evaluation identity $Q_k(z_{2u+1}) = 2 P_{k-2}(z_{2u+1})$ for
$k \ge 2$ and $u \in \mathbb{Z}$. -/
theorem eval_rudinShapiroQ_dyadicNode_odd {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    (Polynomial.rudinShapiroQ k).eval (dyadicNode k (2 * u + 1)) =
      2 * (Polynomial.rudinShapiroP (k - 2)).eval (dyadicNode k (2 * u + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [eval_rudinShapiroQ_add_two, dyadicNode_add_two_pow_half_odd, Nat.add_sub_cancel]
  ring

/-- Squared modulus at even dyadic angles: $R_k^P(t_{2u}) = 4 R_{k-2}^P(t_{2u})$ for $k \ge 2$. -/
theorem rsModSqP_dyadicAngle_even {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    rsModSqP k (dyadicAngle k (2 * u)) = 4 * rsModSqP (k - 2) (dyadicAngle k (2 * u)) := by
  rw [rsModSqP_def, rsModSqP_def, ← dyadicNode_def, lemma_3_1_even hk u, norm_mul, mul_pow]
  norm_num

/-- Squared modulus at odd dyadic angles: $R_k^P(t_{2u+1}) = 4 R_{k-2}^Q(t_{2u+1})$ for
$k \ge 2$. -/
theorem rsModSqP_dyadicAngle_odd {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    rsModSqP k (dyadicAngle k (2 * u + 1)) = 4 * rsModSqQ (k - 2) (dyadicAngle k (2 * u + 1)) := by
  rw [rsModSqP_def, rsModSqQ_def, ← dyadicNode_def, lemma_3_1_odd hk u, norm_mul, norm_mul,
    norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_mul, Complex.norm_I, mul_one, mul_pow]
  norm_num

/-- Companion squared modulus at even dyadic angles: $R_k^Q(t_{2u}) = 4 R_{k-2}^Q(t_{2u})$ for
$k \ge 2$. -/
theorem rsModSqQ_dyadicAngle_even {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    rsModSqQ k (dyadicAngle k (2 * u)) = 4 * rsModSqQ (k - 2) (dyadicAngle k (2 * u)) := by
  rw [rsModSqQ_def, rsModSqQ_def, ← dyadicNode_def, eval_rudinShapiroQ_dyadicNode_even hk u,
    norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_pow]
  norm_num

/-- Companion squared modulus at odd dyadic angles: $R_k^Q(t_{2u+1}) = 4 R_{k-2}^P(t_{2u+1})$ for
$k \ge 2$. -/
theorem rsModSqQ_dyadicAngle_odd {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    rsModSqQ k (dyadicAngle k (2 * u + 1)) = 4 * rsModSqP (k - 2) (dyadicAngle k (2 * u + 1)) := by
  rw [rsModSqQ_def, rsModSqP_def, ← dyadicNode_def, eval_rudinShapiroQ_dyadicNode_odd hk u,
    norm_mul, mul_pow]
  norm_num

/-- Level-$(k-2)$ complementarity relation
$4 R_{k-2}^Q(t) - 2^k = -4 (R_{k-2}^P(t) - 2^k / 4)$ for $k \ge 2$. -/
theorem four_mul_rsModSqQ_sub_two_pow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    4 * rsModSqQ (k - 2) t - (2 : ℝ) ^ k = -4 * (rsModSqP (k - 2) t - (2 : ℝ) ^ k / 4) := by
  have hsum := rsModSqP_add_rsModSqQ (k - 2) t
  have hpow : (2 : ℝ) ^ (k - 2 + 1) = (2 : ℝ) ^ k / 2 := by
    have hsplit : k = (k - 2 + 1) + 1 := by omega
    conv_rhs => rw [hsplit]
    rw [pow_succ]; ring
  linarith

/-- Even-branch consecutive-node product chain ($j = 2u$, $k \ge 2$):
$16 (R_{k-2}^P(t_{2u}) - 2^k / 4)(R_{k-2}^P(t_{2u+1}) - 2^k / 4)
= (R_k^P(t_{2u}) - 2^k)(R_k^Q(t_{2u+1}) - 2^k)
= (R_k^P(t_{2u}) - 2^k)(2^k - R_k^P(t_{2u+1}))$. -/
theorem dyadic_product_even_P {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    16 * (rsModSqP (k - 2) (dyadicAngle k (2 * u)) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (2 * u + 1)) - (2 ^ k : ℝ) / 4) =
      (rsModSqP k (dyadicAngle k (2 * u)) - 2 ^ k) *
        (rsModSqQ k (dyadicAngle k (2 * u + 1)) - 2 ^ k) ∧
    (rsModSqP k (dyadicAngle k (2 * u)) - 2 ^ k) *
        (rsModSqQ k (dyadicAngle k (2 * u + 1)) - 2 ^ k) =
      (rsModSqP k (dyadicAngle k (2 * u)) - 2 ^ k) *
        (2 ^ k - rsModSqP k (dyadicAngle k (2 * u + 1))) := by
  refine ⟨?_, ?_⟩
  · rw [rsModSqP_dyadicAngle_even hk u, rsModSqQ_dyadicAngle_odd hk u]
    ring
  · have hsum := rsModSqP_add_rsModSqQ k (dyadicAngle k (2 * u + 1))
    rw [pow_succ] at hsum
    have hQ : rsModSqQ k (dyadicAngle k (2 * u + 1)) - (2 : ℝ) ^ k =
        (2 : ℝ) ^ k - rsModSqP k (dyadicAngle k (2 * u + 1)) := by linarith
    rw [hQ]

/-- Odd-branch consecutive-node product chain ($j = 2u + 1$, $k \ge 2$):
$16 (R_{k-2}^P(t_{2u+1}) - 2^k / 4)(R_{k-2}^P(t_{2u+2}) - 2^k / 4)
= (R_k^Q(t_{2u+1}) - 2^k)(R_k^P(t_{2u+2}) - 2^k)
= (2^k - R_k^P(t_{2u+1}))(R_k^P(t_{2u+2}) - 2^k)$. -/
theorem dyadic_product_odd_P {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    16 * (rsModSqP (k - 2) (dyadicAngle k (2 * u + 1)) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (2 * u + 1 + 1)) - (2 ^ k : ℝ) / 4) =
      (rsModSqQ k (dyadicAngle k (2 * u + 1)) - 2 ^ k) *
        (rsModSqP k (dyadicAngle k (2 * u + 1 + 1)) - 2 ^ k) ∧
    (rsModSqQ k (dyadicAngle k (2 * u + 1)) - 2 ^ k) *
        (rsModSqP k (dyadicAngle k (2 * u + 1 + 1)) - 2 ^ k) =
      (2 ^ k - rsModSqP k (dyadicAngle k (2 * u + 1))) *
        (rsModSqP k (dyadicAngle k (2 * u + 1 + 1)) - 2 ^ k) := by
  refine ⟨?_, ?_⟩
  · rw [show 2 * u + 1 + 1 = 2 * (u + 1) by ring, rsModSqQ_dyadicAngle_odd hk u,
      rsModSqP_dyadicAngle_even hk (u + 1)]
    ring
  · have hsum := rsModSqP_add_rsModSqQ k (dyadicAngle k (2 * u + 1))
    rw [pow_succ] at hsum
    have hQ : rsModSqQ k (dyadicAngle k (2 * u + 1)) - (2 : ℝ) ^ k =
        (2 : ℝ) ^ k - rsModSqP k (dyadicAngle k (2 * u + 1)) := by linarith
    rw [hQ]

/-- Consecutive-node product identity for $P_k$: for $k \ge 2$ and $j \in \mathbb{Z}$,
$(R_k^P(t_j) - 2^k)(R_k^P(t_{j+1}) - 2^k) =
-16 (R_{k-2}^P(t_j) - 2^k / 4)(R_{k-2}^P(t_{j+1}) - 2^k / 4)$. -/
theorem dyadic_product_identity_P {k : ℕ} (hk : 2 ≤ k) (j : ℤ) :
    (rsModSqP k (dyadicAngle k j) - 2 ^ k) * (rsModSqP k (dyadicAngle k (j + 1)) - 2 ^ k) =
      -16 * (rsModSqP (k - 2) (dyadicAngle k j) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (j + 1)) - (2 ^ k : ℝ) / 4) := by
  rcases Int.even_or_odd j with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨h1, h2⟩ := dyadic_product_even_P hk u
    rw [← two_mul u]
    linarith
  · obtain ⟨h1, h2⟩ := dyadic_product_odd_P hk u
    linarith

/-- Consecutive-node product identity for $Q_k$: for $k \ge 2$ and $j \in \mathbb{Z}$,
$(R_k^Q(t_j) - 2^k)(R_k^Q(t_{j+1}) - 2^k) =
-16 (R_{k-2}^Q(t_j) - 2^k / 4)(R_{k-2}^Q(t_{j+1}) - 2^k / 4)$. -/
theorem dyadic_product_identity_Q {k : ℕ} (hk : 2 ≤ k) (j : ℤ) :
    (rsModSqQ k (dyadicAngle k j) - 2 ^ k) * (rsModSqQ k (dyadicAngle k (j + 1)) - 2 ^ k) =
      -16 * (rsModSqQ (k - 2) (dyadicAngle k j) - (2 ^ k : ℝ) / 4) *
        (rsModSqQ (k - 2) (dyadicAngle k (j + 1)) - (2 ^ k : ℝ) / 4) := by
  have hQ : ∀ t : ℝ, rsModSqQ k t - (2 : ℝ) ^ k = -(rsModSqP k t - (2 : ℝ) ^ k) := fun t ↦ by
    have hsum := rsModSqP_add_rsModSqQ k t; rw [pow_succ] at hsum; linarith
  have hQ2 : ∀ t : ℝ, rsModSqQ (k - 2) t - (2 : ℝ) ^ k / 4 =
      -(rsModSqP (k - 2) t - (2 : ℝ) ^ k / 4) := fun t ↦ by
    linarith [four_mul_rsModSqQ_sub_two_pow hk t]
  rw [hQ, hQ, hQ2, hQ2]
  linear_combination dyadic_product_identity_P hk j

end EvaluationIdentities

end Papers.arxiv_1802_02906

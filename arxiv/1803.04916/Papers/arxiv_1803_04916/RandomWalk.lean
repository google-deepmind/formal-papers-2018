module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model A: Random Walks and the Space Process $\mathbb{S}^A$ (Section 3.A)

This module formalizes Section 3.A (Equations (2)–(6)) of
Luca Curcuraci, *"On non-commutativity in quantum theory (II): toy models for non-commutative
kinematics"* (`arXiv:1803.04916v2`, `b2.tex`), verified in Lean 4
with standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1803.04916».latticeSet`, `Papers.«arxiv-1803.04916».randomWalkPos`,
  `Papers.«arxiv-1803.04916».intRandomWalkPos`: the 1-D lattice $\mathbb{Z}_l$ and random-walk
  partial sums $S_N = Y_0 + \sum_{i=1}^N Y_i$.
* `Papers.«arxiv-1803.04916».intBinomialWalkKernel`,
  `Papers.«arxiv-1803.04916».binomialWalkKernel`,
  `Papers.«arxiv-1803.04916».intBinomialWalkKernel_succ`,
  `Papers.«arxiv-1803.04916».sum_intBinomialWalkKernel_eq_one`,
  `Papers.«arxiv-1803.04916».intBinomialWalkKernel_shift`: conditional binomial transition kernel
  $P[S_N = d \mid Y_0 = y_0]$, recurrence, normalization, and shift invariance; plus the Eq. (3)
  witnesses `Papers.«arxiv-1803.04916».literalEq3Formula`,
  `Papers.«arxiv-1803.04916».intBinomialWalkKernel_ne_literalEq3Formula_unshifted`, and
  `Papers.«arxiv-1803.04916».intBinomialWalkKernel_ne_literalEq3Formula_swapped`.
* `Papers.«arxiv-1803.04916».intRandomWalkTotalProb`,
  `Papers.«arxiv-1803.04916».intRandomWalkTotalProb_eq_sum_Icc`,
  `Papers.«arxiv-1803.04916».tsum_intRandomWalkTotalProb_eq_one`,
  `Papers.«arxiv-1803.04916».bernoulliStepMeasure`,
  `Papers.«arxiv-1803.04916».isProbabilityMeasure_bernoulliStepMeasure`,
  `Papers.«arxiv-1803.04916».bernoulliWalkStep`,
  `Papers.«arxiv-1803.04916».prob_intRandomWalkPos_bernoulliPi_eq_intBinomialWalkKernel`,
  `Papers.«arxiv-1803.04916».prob_intRandomWalkPos_total_eq_intRandomWalkTotalProb`: Eq. (4) total
  probability over $\mathbb{Z}$ and its inductive `Measure.pi` Bernoulli random-walk derivation.
* `Papers.«arxiv-1803.04916».spaceProcessEval`,
  `Papers.«arxiv-1803.04916».spaceProcess_singleTime_prob_eq_prod`,
  `Papers.«arxiv-1803.04916».spaceProcess_twoTime_prob_eq_prod`,
  `Papers.«arxiv-1803.04916».walkPairwiseJointProb`, `Papers.«arxiv-1803.04916».doubleProdEq6`,
  `Papers.«arxiv-1803.04916».doubleProdEq6_eq_trueJoint_mul_marginals_pow`,
  `Papers.«arxiv-1803.04916».exists_doubleProdEq6_ne_trueJoint`: space process $\mathbb{S}^A$
  single- and two-time product laws and the Eq. (6) double-product comparison.
-/

@[expose] public section

namespace Papers.arxiv_1803_04916

open MeasureTheory
open scoped ENNReal

/-! ### Section 3.A: One-dimensional lattice and random walk -/

/-- The one-dimensional lattice $\mathbb{Z}_l = \{x \in \mathbb{R} \mid \exists n \in \mathbb{Z},
x = l n\}$ with spacing $l \in \mathbb{R}$. -/
def latticeSet (l : ℝ) : Set ℝ := {x : ℝ | ∃ n : ℤ, x = l * (n : ℝ)}

lemma latticeSet_def (l : ℝ) : latticeSet l = {x : ℝ | ∃ n : ℤ, x = l * (n : ℝ)} := rfl

@[simp, grind =]
lemma mem_latticeSet_iff (l x : ℝ) : x ∈ latticeSet l ↔ ∃ n : ℤ, x = l * (n : ℝ) := Iff.rfl

/-- The origin $0$ belongs to the lattice $\mathbb{Z}_l$ for every spacing $l \in \mathbb{R}$. -/
theorem zero_mem_latticeSet (l : ℝ) : (0 : ℝ) ∈ latticeSet l := ⟨0, by simp⟩

/-- Every integer multiple $l n$ belongs to $\mathbb{Z}_l$. -/
theorem mul_intCast_mem_latticeSet (l : ℝ) (n : ℤ) : l * (n : ℝ) ∈ latticeSet l := ⟨n, rfl⟩

/-- The lattice $\mathbb{Z}_l$ is closed under addition. -/
theorem add_mem_latticeSet {l x y : ℝ} (hx : x ∈ latticeSet l) (hy : y ∈ latticeSet l) :
    x + y ∈ latticeSet l := by
  rcases hx with ⟨n, rfl⟩; rcases hy with ⟨m, rfl⟩
  exact ⟨n + m, by push_cast; ring⟩

/-- The lattice $\mathbb{Z}_l$ is closed under negation. -/
theorem neg_mem_latticeSet {l x : ℝ} (hx : x ∈ latticeSet l) : -x ∈ latticeSet l := by
  rcases hx with ⟨n, rfl⟩
  exact ⟨-n, by push_cast; ring⟩

/-- The lattice $\mathbb{Z}_l$ is closed under subtraction. -/
theorem sub_mem_latticeSet {l x y : ℝ} (hx : x ∈ latticeSet l) (hy : y ∈ latticeSet l) :
    x - y ∈ latticeSet l := by
  rw [sub_eq_add_neg]; exact add_mem_latticeSet hx (neg_mem_latticeSet hy)

/-- For unit lattice spacing $l = 1$, $\mathbb{Z}_1$ is the image of $\mathbb{Z}$ in
$\mathbb{R}$. -/
theorem latticeSet_one_eq_range_intCast : latticeSet 1 = Set.range ((↑) : ℤ → ℝ) := by
  ext x; simp [eq_comm]

/-- Position $S_N(\omega) = Y_0(\omega) + \sum_{i=1}^N Y_i(\omega)$ of a real-valued
discrete-time random walk at time step $N \in \mathbb{N}$ starting from $Y_0$. -/
def randomWalkPos {Ω : Type*} (Y₀ : Ω → ℝ) (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  Y₀ ω + ∑ i ∈ Finset.range N, Y (i + 1) ω

lemma randomWalkPos_def {Ω : Type*} (Y₀ : Ω → ℝ) (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    randomWalkPos Y₀ Y N ω = Y₀ ω + ∑ i ∈ Finset.range N, Y (i + 1) ω := rfl

@[simp]
lemma randomWalkPos_zero {Ω : Type*} (Y₀ : Ω → ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    randomWalkPos Y₀ Y 0 ω = Y₀ ω := by simp [randomWalkPos]

@[simp]
lemma randomWalkPos_succ {Ω : Type*} (Y₀ : Ω → ℝ) (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    randomWalkPos Y₀ Y (N + 1) ω = randomWalkPos Y₀ Y N ω + Y (N + 1) ω := by
  simp [randomWalkPos, Finset.sum_range_succ, add_assoc]

/-- Position $S_N(\omega) = Y_0(\omega) + \sum_{i=1}^N Y_i(\omega)$ of an integer-valued
discrete-time random walk at time step $N \in \mathbb{N}$ starting from $Y_0$. -/
def intRandomWalkPos {Ω : Type*} (Y₀ : Ω → ℤ) (Y : ℕ → Ω → ℤ) (N : ℕ) (ω : Ω) : ℤ :=
  Y₀ ω + ∑ i ∈ Finset.range N, Y (i + 1) ω

lemma intRandomWalkPos_def {Ω : Type*} (Y₀ : Ω → ℤ) (Y : ℕ → Ω → ℤ) (N : ℕ) (ω : Ω) :
    intRandomWalkPos Y₀ Y N ω = Y₀ ω + ∑ i ∈ Finset.range N, Y (i + 1) ω := rfl

@[simp]
lemma intRandomWalkPos_zero {Ω : Type*} (Y₀ : Ω → ℤ) (Y : ℕ → Ω → ℤ) (ω : Ω) :
    intRandomWalkPos Y₀ Y 0 ω = Y₀ ω := by simp [intRandomWalkPos]

@[simp]
lemma intRandomWalkPos_succ {Ω : Type*} (Y₀ : Ω → ℤ) (Y : ℕ → Ω → ℤ) (N : ℕ) (ω : Ω) :
    intRandomWalkPos Y₀ Y (N + 1) ω = intRandomWalkPos Y₀ Y N ω + Y (N + 1) ω := by
  simp [intRandomWalkPos, Finset.sum_range_succ, add_assoc]

/-- Conditional transition probability kernel $P[S_N = d \mid Y_0 = y_0]$ of a $1$-D unit-lattice
random walk after $N$ steps with probability $p$ of stepping by $-1$ and $1 - p$ of stepping by
$+1$. -/
def intBinomialWalkKernel (N : ℕ) (p : ℝ) (y₀ d : ℤ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    if d - y₀ = (N : ℤ) - 2 * (n : ℤ) then
      (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)
    else 0

lemma intBinomialWalkKernel_def (N : ℕ) (p : ℝ) (y₀ d : ℤ) :
    intBinomialWalkKernel N p y₀ d =
      ∑ n ∈ Finset.range (N + 1),
        if d - y₀ = (N : ℤ) - 2 * (n : ℤ) then
          (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)
        else 0 := rfl

/-- Conditional transition probability kernel $P[S_N = d \mid Y_0 = y_0]$ of a $1$-D random walk
on the lattice $\mathbb{Z}_l$ of spacing $l \in \mathbb{R}$ after $N$ steps with probability $p$
of stepping by $-l$ and $1 - p$ of stepping by $+l$. -/
noncomputable def binomialWalkKernel (N : ℕ) (l p y₀ d : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    @ite ℝ (d - y₀ = ((N : ℝ) - 2 * (n : ℝ)) * l) (Classical.propDecidable _)
      ((N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)) 0

lemma binomialWalkKernel_def (N : ℕ) (l p y₀ d : ℝ) :
    binomialWalkKernel N l p y₀ d =
      ∑ n ∈ Finset.range (N + 1),
        @ite ℝ (d - y₀ = ((N : ℝ) - 2 * (n : ℝ)) * l) (Classical.propDecidable _)
          ((N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)) 0 := rfl

/-- At unit spacing $l = 1$, the real lattice kernel `binomialWalkKernel` coincides with
`intBinomialWalkKernel` on integer lattice sites. -/
@[simp]
theorem binomialWalkKernel_one (N : ℕ) (p : ℝ) (y₀ d : ℤ) :
    binomialWalkKernel N 1 p (y₀ : ℝ) (d : ℝ) = intBinomialWalkKernel N p y₀ d := by
  rw [binomialWalkKernel_def, intBinomialWalkKernel_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcond : ((d : ℝ) - (y₀ : ℝ) = (N : ℝ) - 2 * (n : ℝ)) ↔
      (d - y₀ = (N : ℤ) - 2 * (n : ℤ)) := by exact_mod_cast Iff.rfl
  simp [mul_one, hcond]

/-- For $p \in [0, 1]$, the binomial random-walk transition kernel is nonnegative. -/
theorem intBinomialWalkKernel_nonneg (N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (y₀ d : ℤ) :
    0 ≤ intBinomialWalkKernel N p y₀ d := by
  rw [intBinomialWalkKernel_def]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs
  · have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp₁; positivity
  · exact le_rfl

/-- When $d - y_0 = N - 2n$ for $n \le N$, the conditional transition kernel evaluates to the
binomial probability $\binom{N}{n} p^n (1 - p)^{N - n}$. -/
theorem intBinomialWalkKernel_eq_choose {N n : ℕ} (hn : n ≤ N) (p : ℝ) (y₀ d : ℤ)
    (hd : d - y₀ = (N : ℤ) - 2 * (n : ℤ)) :
    intBinomialWalkKernel N p y₀ d = (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) := by
  rw [intBinomialWalkKernel_def, Finset.sum_eq_single n]
  · simp [hd]
  · intro m _ hmn
    exact ite_eq_right_iff.mpr fun hdm ↦ (hmn (Int.ofNat.inj (by omega))).elim
  · exact fun hn_not ↦ (hn_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim

/-- The conditional binomial random-walk kernel vanishes for target positions $d < y_0 - N$
outside the reachable $N$-step light cone. -/
theorem intBinomialWalkKernel_eq_zero_of_lt (N : ℕ) (p : ℝ) (y₀ d : ℤ)
    (hd : d < y₀ - (N : ℤ)) : intBinomialWalkKernel N p y₀ d = 0 := by
  rw [intBinomialWalkKernel_def]
  refine Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ ?_
  have hn_le : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  omega

/-- The conditional binomial random-walk kernel vanishes for target positions $d > y_0 + N$
outside the reachable $N$-step light cone. -/
theorem intBinomialWalkKernel_eq_zero_of_gt (N : ℕ) (p : ℝ) (y₀ d : ℤ)
    (hd : y₀ + (N : ℤ) < d) : intBinomialWalkKernel N p y₀ d = 0 := by
  rw [intBinomialWalkKernel_def]
  exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- The conditional binomial random-walk kernel depends only on the net displacement $d - y_0$:
$P[S_N = d \mid Y_0 = y_0] = P[S_N = d - y_0 \mid Y_0 = 0]$. -/
theorem intBinomialWalkKernel_shift (N : ℕ) (p : ℝ) (y₀ d : ℤ) :
    intBinomialWalkKernel N p y₀ d = intBinomialWalkKernel N p 0 (d - y₀) := by
  simp [intBinomialWalkKernel]

/-- The conditional binomial random-walk kernel sums to $1$ over all reachable positions
$d \in [y_0 - N, y_0 + N]$. -/
theorem sum_intBinomialWalkKernel_eq_one (N : ℕ) (p : ℝ) (y₀ : ℤ) :
    ∑ d ∈ Finset.Icc (y₀ - (N : ℤ)) (y₀ + (N : ℤ)), intBinomialWalkKernel N p y₀ d = 1 := by
  simp_rw [intBinomialWalkKernel_def]
  rw [Finset.sum_comm]
  have hinner : ∀ n ∈ Finset.range (N + 1),
      (∑ d ∈ Finset.Icc (y₀ - (N : ℤ)) (y₀ + (N : ℤ)),
        if d - y₀ = (N : ℤ) - 2 * (n : ℤ) then
          (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)
        else 0) = (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) := by
    intro n hn
    have hn_le : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    let d₀ : ℤ := y₀ + (N : ℤ) - 2 * (n : ℤ)
    have hd₀_mem : d₀ ∈ Finset.Icc (y₀ - (N : ℤ)) (y₀ + (N : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by dsimp [d₀]; omega, by dsimp [d₀]; omega⟩
    rw [Finset.sum_eq_single d₀]
    · simp [show d₀ - y₀ = (N : ℤ) - 2 * (n : ℤ) by dsimp [d₀]; omega]
    · refine fun d _ hdd₀ ↦ ite_eq_right_iff.mpr fun hd_eq ↦ ?_
      exfalso; apply hdd₀; dsimp [d₀]; omega
    · exact fun hd₀_not ↦ (hd₀_not hd₀_mem).elim
  rw [Finset.sum_congr rfl hinner]
  have hbinom := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at hbinom
  exact (Finset.sum_congr rfl fun n _ ↦ by ring).trans hbinom.symm

/-- The literal printed right-hand side of Equation (3) (`b2.tex` line
327) at $l = 1$: $\binom{N}{(d + N) / 2} p^{(d + N) / 2} (1 - p)^{(N - d) / 2}$ when $d \in
[-N, N]$ and $d + N$ is even, and $0$ otherwise. -/
def literalEq3Formula (N : ℕ) (p : ℝ) (d : ℤ) : ℝ :=
  if _h : -(N : ℤ) ≤ d ∧ d ≤ (N : ℤ) ∧ (d + (N : ℤ)) % 2 = 0 then
    let k : ℕ := ((d + (N : ℤ)) / 2).toNat
    (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  else 0

lemma literalEq3Formula_def (N : ℕ) (p : ℝ) (d : ℤ) :
    literalEq3Formula N p d =
      if _h : -(N : ℤ) ≤ d ∧ d ≤ (N : ℤ) ∧ (d + (N : ℤ)) % 2 = 0 then
        let k : ℕ := ((d + (N : ℤ)) / 2).toNat
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)
      else 0 := rfl

/-- For a $1$-step symmetric walk ($N = 1, p = 1/2$) starting at $y_0 = 2$, the conditional
probability of reaching $d = 3$ is $1/2$. -/
theorem intBinomialWalkKernel_one_half_two_three :
    intBinomialWalkKernel 1 (1 / 2) 2 3 = 1 / 2 := by
  rw [intBinomialWalkKernel_eq_choose (n := 0) (by omega) _ _ _ (by omega)]
  norm_num

/-- Discrepancy witness (missing $-y_0$ shift) for printed Equation (3): when $N = 1, p = 1/2,
y_0 = 2, d = 3$, the true conditional probability $P[S_1 = 3 \mid Y_0 = 2] = 1/2$ differs from
`literalEq3Formula 1 (1 / 2) 3 = 0`. -/
theorem intBinomialWalkKernel_ne_literalEq3Formula_unshifted :
    intBinomialWalkKernel 1 (1 / 2) 2 3 ≠ literalEq3Formula 1 (1 / 2) 3 := by
  rw [intBinomialWalkKernel_one_half_two_three, literalEq3Formula_def]
  split_ifs with h
  · omega
  · norm_num

/-- Discrepancy witness (exponent swap $p \leftrightarrow 1 - p$ from `b2.tex` line 314) for
printed Equation (3): even at $y_0 = 0$ ($N = 1, p = 1/3, d = 1$), the true walk probability is
$1 - p = 2/3$, whereas `literalEq3Formula 1 (1 / 3) 1` evaluates to $p = 1/3$. -/
theorem intBinomialWalkKernel_ne_literalEq3Formula_swapped :
    intBinomialWalkKernel 1 (1 / 3) 0 1 = 2 / 3 ∧
      literalEq3Formula 1 (1 / 3) 1 = 1 / 3 ∧
      intBinomialWalkKernel 1 (1 / 3) 0 1 ≠ literalEq3Formula 1 (1 / 3) 1 := by
  have htrue : intBinomialWalkKernel 1 (1 / 3) 0 1 = 2 / 3 := by
    rw [intBinomialWalkKernel_eq_choose (n := 0) (by omega) _ _ _ (by omega)]; norm_num
  have hlit : literalEq3Formula 1 (1 / 3) 1 = 1 / 3 := by
    rw [literalEq3Formula_def]
    split_ifs with h
    · norm_num
    · omega
  exact ⟨htrue, hlit, by rw [htrue, hlit]; norm_num⟩

/-- Total probability $P[S_N = d] = \sum_{y_0 \in \mathbb{Z}} P[S_N = d \mid Y_0 = y_0] \pi(y_0)$
of finding the unit-lattice random walk at site $d \in \mathbb{Z}$ at time $N$, given an initial
distribution $\pi : \mathbb{Z} \to \mathbb{R}$ (Equation (4)). -/
noncomputable def intRandomWalkTotalProb (N : ℕ) (p : ℝ) (π : ℤ → ℝ) (d : ℤ) : ℝ :=
  ∑' y₀ : ℤ, intBinomialWalkKernel N p y₀ d * π y₀

lemma intRandomWalkTotalProb_def (N : ℕ) (p : ℝ) (π : ℤ → ℝ) (d : ℤ) :
    intRandomWalkTotalProb N p π d = ∑' y₀ : ℤ, intBinomialWalkKernel N p y₀ d * π y₀ := rfl

private lemma intBinomialWalkKernel_eq_zero_of_abs_sub_gt (N : ℕ) (p : ℝ) (y₀ d : ℤ)
    (h : d < y₀ - (N : ℤ) ∨ y₀ + (N : ℤ) < d) : intBinomialWalkKernel N p y₀ d = 0 := by
  rcases h with hlt | hgt
  · exact intBinomialWalkKernel_eq_zero_of_lt N p y₀ d hlt
  · exact intBinomialWalkKernel_eq_zero_of_gt N p y₀ d hgt

/-- For fixed $(N, d)$, `intRandomWalkTotalProb` reduces to the finite light-cone sum over
$y_0 \in [d - N, d + N]$. -/
theorem intRandomWalkTotalProb_eq_sum_Icc (N : ℕ) (p : ℝ) (π : ℤ → ℝ) (d : ℤ) :
    intRandomWalkTotalProb N p π d =
      ∑ y₀ ∈ Finset.Icc (d - (N : ℤ)) (d + (N : ℤ)), intBinomialWalkKernel N p y₀ d * π y₀ := by
  rw [intRandomWalkTotalProb_def]
  refine tsum_eq_sum fun y₀ hy₀ ↦ ?_
  rw [Finset.mem_Icc] at hy₀
  rw [intBinomialWalkKernel_eq_zero_of_abs_sub_gt N p y₀ d (by omega), zero_mul]

/-- If $p \in [0, 1]$ and $\pi(y_0) \ge 0$ for all $y_0 \in \mathbb{Z}$, then
`intRandomWalkTotalProb N p π d` is nonnegative at every site $d \in \mathbb{Z}$. -/
theorem intRandomWalkTotalProb_nonneg (N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {π : ℤ → ℝ} (hπ : ∀ y₀ : ℤ, 0 ≤ π y₀) (d : ℤ) :
    0 ≤ intRandomWalkTotalProb N p π d := by
  rw [intRandomWalkTotalProb_def]
  exact tsum_nonneg fun y₀ ↦ mul_nonneg (intBinomialWalkKernel_nonneg N hp₀ hp₁ y₀ d) (hπ y₀)

/-- If the initial distribution $\pi : \mathbb{Z} \to \mathbb{R}$ is nonnegative, summable, and
sums to $1$, then the total random-walk distribution `intRandomWalkTotalProb N p π` is summable
over $d \in \mathbb{Z}$ with total sum $\sum'_{d \in \mathbb{Z}} P[S_N = d] = 1$. -/
theorem tsum_intRandomWalkTotalProb_eq_one (N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {π : ℤ → ℝ} (hπ_nonneg : ∀ y₀ : ℤ, 0 ≤ π y₀) (hπ_sum : Summable π)
    (hπ : ∑' y₀ : ℤ, π y₀ = 1) :
    Summable (intRandomWalkTotalProb N p π) ∧ ∑' d : ℤ, intRandomWalkTotalProb N p π d = 1 := by
  let f : ℤ × ℤ → ℝ := fun q ↦ intBinomialWalkKernel N p q.1 q.2 * π q.1
  have hf_nonneg : 0 ≤ f := fun q ↦
    mul_nonneg (intBinomialWalkKernel_nonneg N hp₀ hp₁ q.1 q.2) (hπ_nonneg q.1)
  have hf_row : ∀ y₀ : ℤ, HasSum (fun d : ℤ ↦ f (y₀, d)) (π y₀) := fun y₀ ↦ by
    have hsum_val :
        ∑ d ∈ Finset.Icc (y₀ - (N : ℤ)) (y₀ + (N : ℤ)), f (y₀, d) = π y₀ := by
      simp only [f, ← Finset.sum_mul, sum_intBinomialWalkKernel_eq_one, one_mul]
    rw [← hsum_val]
    refine hasSum_sum_of_ne_finset_zero fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    simp only [f, intBinomialWalkKernel_eq_zero_of_abs_sub_gt N p y₀ d (by omega), zero_mul]
  have hf_prod : Summable f := (summable_prod_of_nonneg hf_nonneg).mpr
    ⟨fun y₀ ↦ (hf_row y₀).summable, by simpa only [(hf_row _).tsum_eq] using hπ_sum⟩
  have hf_swap : Summable (Function.uncurry fun d y₀ ↦ f (y₀, d)) := hf_prod.prod_symm
  refine ⟨?_, ?_⟩
  · change Summable fun d : ℤ ↦ ∑' y₀ : ℤ, Function.uncurry (fun d y₀ ↦ f (y₀, d)) (d, y₀)
    exact hf_swap.prod
  · change (∑' d : ℤ, ∑' y₀ : ℤ, f (y₀, d)) = 1
    rw [← hf_swap.tsum_comm]
    simpa only [(hf_row _).tsum_eq] using hπ

/-! ### Bernoulli product-space construction and inductive binomial law -/

/-- Single-step Bernoulli measure on `Bool`, assigning probability $1 - p$ to `+1` (`true`) and
probability $p$ to $-1$ (`false`). -/
noncomputable def bernoulliStepMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false

lemma bernoulliStepMeasure_def (p : ℝ) :
    bernoulliStepMeasure p =
      ENNReal.ofReal (1 - p) • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false := rfl

/-- For $p \in [0, 1]$, `bernoulliStepMeasure p` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliStepMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliStepMeasure p) := by
  constructor
  rw [bernoulliStepMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀,
    sub_add_cancel, ENNReal.ofReal_one]

@[simp]
lemma bernoulliStepMeasure_real_singleton_true {p : ℝ} (hp₁ : p ≤ 1) :
    (bernoulliStepMeasure p).real {true} = 1 - p := by
  rw [bernoulliStepMeasure_def,
    measureReal_add_apply (by simp [smul_apply]) (by simp [smul_apply]),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    Measure.dirac_real_apply, Measure.dirac_real_apply]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

@[simp]
lemma bernoulliStepMeasure_real_singleton_false {p : ℝ} (hp₀ : 0 ≤ p) :
    (bernoulliStepMeasure p).real {false} = p := by
  rw [bernoulliStepMeasure_def,
    measureReal_add_apply (by simp [smul_apply]) (by simp [smul_apply]),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    Measure.dirac_real_apply, Measure.dirac_real_apply]
  simp [ENNReal.toReal_ofReal hp₀]

/-- Step increment at time index $k \in \mathbb{N}$ of an $N$-step unit-lattice Bernoulli random
walk on $\mathrm{Fin}\, N \to \mathrm{Bool}$, taking $+1$ on `true`, $-1$ on `false`, and $0$
for $k = 0$ or $k > N$. -/
def bernoulliWalkStep (N : ℕ) (ω : Fin N → Bool) (k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ N then (if ω ⟨k - 1, by omega⟩ then 1 else -1) else 0

lemma bernoulliWalkStep_def (N : ℕ) (ω : Fin N → Bool) (k : ℕ) :
    bernoulliWalkStep N ω k =
      if h : 1 ≤ k ∧ k ≤ N then (if ω ⟨k - 1, by omega⟩ then 1 else -1) else 0 := rfl

@[simp]
lemma intRandomWalkPos_bernoulliWalkStep (N : ℕ) (y₀ : ℤ) (ω : Fin N → Bool) :
    intRandomWalkPos (fun _ ↦ y₀) (fun k ω' ↦ bernoulliWalkStep N ω' k) N ω =
      y₀ + ∑ i : Fin N, if ω i then 1 else -1 := by
  rw [intRandomWalkPos_def]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ bernoulliWalkStep N ω (i + 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbound : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ N := ⟨Nat.succ_pos _, i.isLt⟩
  simp [bernoulliWalkStep, hbound]

/-- One-step Pascal recurrence for `intBinomialWalkKernel`:
$P[S_{N+1} = d \mid Y_0 = y_0] = (1 - p) P[S_N = d - 1 \mid Y_0 = y_0] +
p P[S_N = d + 1 \mid Y_0 = y_0]$. -/
theorem intBinomialWalkKernel_succ (N : ℕ) (p : ℝ) (y₀ d : ℤ) :
    intBinomialWalkKernel (N + 1) p y₀ d =
      (1 - p) * intBinomialWalkKernel N p y₀ (d - 1) +
        p * intBinomialWalkKernel N p y₀ (d + 1) := by
  rw [intBinomialWalkKernel_def, intBinomialWalkKernel_def, intBinomialWalkKernel_def,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ']
  have hsplit : ∀ k ∈ Finset.range (N + 1),
      (if d - y₀ = ((N + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) then
        (((N + 1).choose (k + 1) : ℕ) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N + 1 - (k + 1))
      else 0) =
      (if (d - 1) - y₀ = (N : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) then
        (N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N + 1 - (k + 1)) else 0) +
      p * (if (d + 1) - y₀ = (N : ℤ) - 2 * (k : ℤ) then
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) else 0) := by
    intro k _
    rw [show N + 1 - (k + 1) = N - k by omega]
    split_ifs
    all_goals first | omega | (rw [Nat.choose_succ_succ, Nat.cast_add]; ring) | ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hzero :
      (if d - y₀ = ((N + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) then
        (((N + 1).choose 0 : ℕ) : ℝ) * p ^ 0 * (1 - p) ^ (N + 1 - 0) else 0) =
      if (d - 1) - y₀ = (N : ℤ) - 2 * ((0 : ℕ) : ℤ) then
        (N.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (N + 1 - 0) else 0 := by
    split_ifs <;> first | omega | simp
  rw [hzero, add_right_comm]
  congr 1
  rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
    ite_self, add_zero, ← Finset.sum_range_succ' (fun n ↦
      if (d - 1) - y₀ = (N : ℤ) - 2 * (n : ℤ) then
        (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N + 1 - n) else 0) N]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hpow : N + 1 - n = (N - n) + 1 := by omega
  split_ifs
  · simp [hpow, pow_succ]; ring
  · simp

/-- Inductive binomial random-walk law on the product Bernoulli space: for $p \in [0, 1]$, the
`Measure.pi` probability that the $N$-step walk starting at $y_0$ ends at $d \in \mathbb{Z}$
equals `intBinomialWalkKernel N p y₀ d`. -/
theorem prob_intRandomWalkPos_bernoulliPi_eq_intBinomialWalkKernel
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ) (y₀ d : ℤ) :
    (Measure.pi (fun _ : Fin N ↦ bernoulliStepMeasure p)).real
        {ω | intRandomWalkPos (fun _ ↦ y₀) (fun k ω ↦ bernoulliWalkStep N ω k) N ω = d} =
      intBinomialWalkKernel N p y₀ d := by
  have hprob : IsProbabilityMeasure (bernoulliStepMeasure p) :=
    isProbabilityMeasure_bernoulliStepMeasure hp₀ hp₁
  induction N generalizing d with
  | zero =>
    rw [intBinomialWalkKernel_def, Finset.sum_range_one]
    by_cases hy : y₀ = d
    · subst hy; simp
    · simp [hy, sub_ne_zero.mpr (Ne.symm hy)]
  | succ N ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Bool) (Fin.last N)
    let μ : Fin (N + 1) → Measure Bool := fun _ ↦ bernoulliStepMeasure p
    let ν : Measure (Bool × (Fin N → Bool)) :=
      (bernoulliStepMeasure p).prod (Measure.pi (fun _ : Fin N ↦ bernoulliStepMeasure p))
    have hmp : MeasurePreserving e (Measure.pi μ) ν :=
      measurePreserving_piFinSuccAbove μ (Fin.last N)
    let S : Set (Fin (N + 1) → Bool) :=
      {ω | intRandomWalkPos (fun _ ↦ y₀)
        (fun k ω ↦ bernoulliWalkStep (N + 1) ω k) (N + 1) ω = d}
    have hmeas : (Measure.pi μ).real S = ν.real (e.symm ⁻¹' S) := by
      simp only [Measure.real]
      rw [hmp.symm.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet)]
    let A_true : Set (Fin N → Bool) :=
      {ω' | intRandomWalkPos (fun _ ↦ y₀) (fun k ω'' ↦ bernoulliWalkStep N ω'' k) N ω' = d - 1}
    let A_false : Set (Fin N → Bool) :=
      {ω' | intRandomWalkPos (fun _ ↦ y₀) (fun k ω'' ↦ bernoulliWalkStep N ω'' k) N ω' = d + 1}
    have hpre : e.symm ⁻¹' S = ({true} ×ˢ A_true) ∪ ({false} ×ˢ A_false) := by
      ext ⟨b, ω'⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      change intRandomWalkPos (fun _ ↦ y₀)
          (fun k ω ↦ bernoulliWalkStep (N + 1) ω k) (N + 1) (e.symm (b, ω')) = d ↔
        (b = true ∧
          intRandomWalkPos (fun _ ↦ y₀) (fun k ω'' ↦ bernoulliWalkStep N ω'' k) N ω' = d - 1) ∨
        (b = false ∧
          intRandomWalkPos (fun _ ↦ y₀) (fun k ω'' ↦ bernoulliWalkStep N ω'' k) N ω' = d + 1)
      rw [intRandomWalkPos_bernoulliWalkStep, intRandomWalkPos_bernoulliWalkStep]
      have hsum :
          (∑ i : Fin (N + 1), if (e.symm (b, ω')) i then (1 : ℤ) else -1) =
            (∑ j : Fin N, if ω' j then (1 : ℤ) else -1) + (if b then 1 else -1) := by
        rw [Fin.sum_univ_castSucc]
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_apply_same, ← Fin.succAbove_last,
          Fin.insertNth_apply_succAbove]
      rw [hsum]
      cases b <;> simp <;> omega
    have hdisj : Disjoint ({true} ×ˢ A_true) ({false} ×ˢ A_false) := by
      rw [Set.disjoint_left]
      rintro ⟨b, ω'⟩ ⟨hb1, _⟩ ⟨hb2, _⟩
      simp only [Set.mem_singleton_iff] at hb1 hb2
      rw [hb1] at hb2
      exact Bool.noConfusion hb2
    rw [hmeas, hpre, measureReal_union hdisj MeasurableSet.of_discrete,
      measureReal_prod_prod, measureReal_prod_prod,
      bernoulliStepMeasure_real_singleton_true hp₁,
      bernoulliStepMeasure_real_singleton_false hp₀,
      ih (d - 1), ih (d + 1), intBinomialWalkKernel_succ]

/-- Law of total probability on `ℤ × (Fin N → Bool)` equipped with the product measure
`π_meas.prod (Measure.pi (fun _ : Fin N ↦ bernoulliStepMeasure p))`: for any initial
probability measure `π_meas : Measure ℤ`, the probability of `S_N = d` equals
`intRandomWalkTotalProb N p (fun y₀ ↦ π_meas.real {y₀}) d`. -/
theorem prob_intRandomWalkPos_total_eq_intRandomWalkTotalProb
    (N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (π_meas : Measure ℤ) [IsProbabilityMeasure π_meas] (d : ℤ) :
    (π_meas.prod (Measure.pi (fun _ : Fin N ↦ bernoulliStepMeasure p))).real
        {ω | intRandomWalkPos Prod.fst (fun k ω' ↦ bernoulliWalkStep N ω'.2 k) N ω = d} =
      intRandomWalkTotalProb N p (fun y₀ ↦ π_meas.real {y₀}) d := by
  have hprob : IsProbabilityMeasure (bernoulliStepMeasure p) :=
    isProbabilityMeasure_bernoulliStepMeasure hp₀ hp₁
  let ν := π_meas.prod (Measure.pi (fun _ : Fin N ↦ bernoulliStepMeasure p))
  let E : Set (ℤ × (Fin N → Bool)) :=
    {ω | intRandomWalkPos Prod.fst (fun k ω' ↦ bernoulliWalkStep N ω'.2 k) N ω = d}
  let cone : Finset ℤ := Finset.Icc (d - (N : ℤ)) (d + (N : ℤ))
  let slice : ℤ → Set (Fin N → Bool) := fun y₀ ↦
    {ω' | intRandomWalkPos (fun _ ↦ y₀) (fun k ω'' ↦ bernoulliWalkStep N ω'' k) N ω' = d}
  have hsum_bd : ∀ ω' : Fin N → Bool,
      -(N : ℤ) ≤ (∑ i : Fin N, if ω' i then (1 : ℤ) else -1) ∧
        (∑ i : Fin N, if ω' i then (1 : ℤ) else -1) ≤ (N : ℤ) := fun ω' ↦ by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (-1 : ℤ) ≤ (if ω' i then (1 : ℤ) else -1) := fun i _ ↦ by cases ω' i <;> simp
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (if ω' i then (1 : ℤ) else -1) ≤ (1 : ℤ) := fun i _ ↦ by cases ω' i <;> simp
    have hl := Finset.card_nsmul_le_sum Finset.univ _ (-1 : ℤ) h1
    have hu := Finset.sum_le_card_nsmul Finset.univ _ (1 : ℤ) h2
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl hu
    exact ⟨by omega, by omega⟩
  have hE_eq : E = ⋃ y₀ ∈ cone, ({y₀} ×ˢ slice y₀) := by
    ext ⟨y₀, ω'⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Finset.mem_Icc,
      E, cone, slice]
    refine ⟨fun hpos ↦ ⟨y₀, ?_, rfl, by simpa [intRandomWalkPos] using hpos⟩,
      fun ⟨y, _, hyeq, hpos⟩ ↦ hyeq ▸ by simpa [intRandomWalkPos] using hpos⟩
    have hrew : intRandomWalkPos (fun _ ↦ y₀) (fun k ω'' ↦ bernoulliWalkStep N ω'' k) N ω' = d :=
      by simpa [intRandomWalkPos] using hpos
    rw [intRandomWalkPos_bernoulliWalkStep] at hrew
    have ⟨hl, hu⟩ := hsum_bd ω'
    omega
  have hdisj : Set.PairwiseDisjoint (cone : Set ℤ) fun y₀ ↦ ({y₀} ×ˢ slice y₀) := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨y, ω'⟩ ⟨hy1, _⟩ ⟨hy2, _⟩
    simp only [Set.mem_singleton_iff] at hy1 hy2
    exact hne (hy1.symm.trans hy2)
  change ν.real E = intRandomWalkTotalProb N p (fun y₀ ↦ π_meas.real {y₀}) d
  rw [hE_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    intRandomWalkTotalProb_eq_sum_Icc]
  refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [measureReal_prod_prod,
    prob_intRandomWalkPos_bernoulliPi_eq_intBinomialWalkKernel hp₀ hp₁ N y₀ d, mul_comm]

/-- Pushforward formulation of `prob_intRandomWalkPos_total_eq_intRandomWalkTotalProb`:
the `Measure.map` distribution of $S_N$ on `ℤ × (Fin N → Bool)` at $d \in \mathbb{Z}$ equals
`intRandomWalkTotalProb`. -/
theorem map_intRandomWalkPos_total_eq_intRandomWalkTotalProb
    (N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (π_meas : Measure ℤ) [IsProbabilityMeasure π_meas] (d : ℤ) :
    ((π_meas.prod (Measure.pi (fun _ : Fin N ↦ bernoulliStepMeasure p))).map
        (fun ω ↦ intRandomWalkPos Prod.fst (fun k ω' ↦ bernoulliWalkStep N ω'.2 k) N ω)).real
        {d} =
      intRandomWalkTotalProb N p (fun y₀ ↦ π_meas.real {y₀}) d := by
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton d)]
  exact prob_intRandomWalkPos_total_eq_intRandomWalkTotalProb N hp₀ hp₁ π_meas d

/-! ### Section 3.A (continued): The space process $\mathbb{S}^A$ -/

/-- Evaluation of the $M$-walk space process $\mathbb{S}^A_N(\omega) = (S^{(1)}_N(\omega_1),
\dots, S^{(M)}_N(\omega_M))$ at discrete time step $N$ on the product sample space
$\Omega_{\mathbb{S}^A} = \prod_{i : \mathrm{Fin}\, M} \Omega_i$. -/
def spaceProcessEval {M : ℕ} {Ω : Fin M → Type*}
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N : ℕ) (ω : ∀ i : Fin M, Ω i) (i : Fin M) : ℤ :=
  S i N (ω i)

lemma spaceProcessEval_def {M : ℕ} {Ω : Fin M → Type*}
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N : ℕ) (ω : ∀ i : Fin M, Ω i) (i : Fin M) :
    spaceProcessEval S N ω i = S i N (ω i) := rfl

@[simp, grind =]
lemma spaceProcessEval_apply {M : ℕ} {Ω : Fin M → Type*}
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N : ℕ) (ω : ∀ i : Fin M, Ω i) (i : Fin M) :
    spaceProcessEval S N ω i = S i N (ω i) := rfl

/-- Single-time product factorization of the space process probability distribution:
$\tilde{P}^A[\mathbb{S}^A_N = \mathbf{s}_N] = \prod_{i=1}^M P_i[S^{(i)}_N = s_i]$. -/
theorem spaceProcess_singleTime_prob_eq_prod {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i)) [∀ i, SigmaFinite (P i)]
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N : ℕ) (s : Fin M → ℤ) :
    (Measure.pi P).real {ω | spaceProcessEval S N ω = s} =
      ∏ i : Fin M, (P i).real {ω_i | S i N ω_i = s i} := by
  have hset :
      {ω : ∀ i : Fin M, Ω i | spaceProcessEval S N ω = s} =
        Set.univ.pi (fun i ↦ {ω_i : Ω i | S i N ω_i = s i}) := by
    ext ω; simp [funext_iff]
  simp only [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]

/-- Two-time joint product factorization of the space process probability distribution:
$\tilde{P}^A[\mathbb{S}^A_N = \mathbf{s}_N, \mathbb{S}^A_T = \mathbf{s}'_T] =
\prod_{i=1}^M P_i[S^{(i)}_N = s_i \wedge S^{(i)}_T = s'_i]$. -/
theorem spaceProcess_twoTime_prob_eq_prod {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i)) [∀ i, SigmaFinite (P i)]
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) :
    (Measure.pi P).real {ω | spaceProcessEval S N ω = s ∧ spaceProcessEval S T ω = s'} =
      ∏ i : Fin M, (P i).real {ω_i | S i N ω_i = s i ∧ S i T ω_i = s' i} := by
  have hset :
      {ω : ∀ i : Fin M, Ω i | spaceProcessEval S N ω = s ∧ spaceProcessEval S T ω = s'} =
        Set.univ.pi (fun i ↦ {ω_i : Ω i | S i N ω_i = s i ∧ S i T ω_i = s' i}) := by
    ext ω; simp [funext_iff, forall_and]
  simp only [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]

/-- Pairwise two-time probability factor $P[S_N^{(i)} = s_i, S_T^{(j)} = s'_j]$ for walks
$i, j \in \mathrm{Fin}\, M$: for $i = j$ this is the single-walk two-time joint probability
$P_i[S_N^{(i)} = s_i \wedge S_T^{(i)} = s'_i]$, and for $i \neq j$ it is the product of
independent marginals $P_i[S_N^{(i)} = s_i] P_j[S_T^{(j)} = s'_j]$. -/
noncomputable def walkPairwiseJointProb {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i))
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) (i j : Fin M) : ℝ :=
  if i = j then
    (P i).real {ω_i | S i N ω_i = s i ∧ S i T ω_i = s' i}
  else
    (P i).real {ω_i | S i N ω_i = s i} * (P j).real {ω_j | S j T ω_j = s' j}

lemma walkPairwiseJointProb_def {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i))
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) (i j : Fin M) :
    walkPairwiseJointProb P S N T s s' i j =
      if i = j then
        (P i).real {ω_i | S i N ω_i = s i ∧ S i T ω_i = s' i}
      else
        (P i).real {ω_i | S i N ω_i = s i} * (P j).real {ω_j | S j T ω_j = s' j} := rfl

@[simp]
lemma walkPairwiseJointProb_self {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i))
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) (i : Fin M) :
    walkPairwiseJointProb P S N T s s' i i =
      (P i).real {ω_i | S i N ω_i = s i ∧ S i T ω_i = s' i} := by
  simp [walkPairwiseJointProb]

lemma walkPairwiseJointProb_of_ne {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i))
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) {i j : Fin M} (h : i ≠ j) :
    walkPairwiseJointProb P S N T s s' i j =
      (P i).real {ω_i | S i N ω_i = s i} * (P j).real {ω_j | S j T ω_j = s' j} := by
  simp [walkPairwiseJointProb, h]

/-- The literal double product $\prod_{i,j=1}^M P[S_N^{(i)} = s_i, S_T^{(j)} = s'_j]$ over all
pairs $(i, j) \in (\mathrm{Fin}\, M)^2$ appearing on the right-hand side of printed equation
(6). -/
noncomputable def doubleProdEq6 {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i))
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) : ℝ :=
  ∏ i : Fin M, ∏ j : Fin M, walkPairwiseJointProb P S N T s s' i j

lemma doubleProdEq6_def {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i))
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) :
    doubleProdEq6 P S N T s s' =
      ∏ i : Fin M, ∏ j : Fin M, walkPairwiseJointProb P S N T s s' i j := rfl

private lemma prod_ite_eq_one_else_const {M : ℕ} (i : Fin M) (c : ℝ) :
    (∏ j : Fin M, if j = i then (1 : ℝ) else c) = c ^ (M - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, one_mul]
  have hcongr :
      (∏ j ∈ Finset.univ.erase i, if j = i then (1 : ℝ) else c) =
        ∏ _j ∈ Finset.univ.erase i, c :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- The literal double product `doubleProdEq6` equals the true two-time joint probability of the
space process multiplied by the $(M - 1)$-th powers of the single-time marginal probabilities
at times $N$ and $T$. -/
theorem doubleProdEq6_eq_trueJoint_mul_marginals_pow {M : ℕ} {Ω : Fin M → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i : Fin M, Measure (Ω i)) [∀ i, SigmaFinite (P i)]
    (S : ∀ i : Fin M, ℕ → Ω i → ℤ) (N T : ℕ) (s s' : Fin M → ℤ) :
    doubleProdEq6 P S N T s s' =
      (Measure.pi P).real {ω | spaceProcessEval S N ω = s ∧ spaceProcessEval S T ω = s'} *
        ((Measure.pi P).real {ω | spaceProcessEval S N ω = s}) ^ (M - 1) *
        ((Measure.pi P).real {ω | spaceProcessEval S T ω = s'}) ^ (M - 1) := by
  rw [doubleProdEq6_def, spaceProcess_twoTime_prob_eq_prod, spaceProcess_singleTime_prob_eq_prod,
    spaceProcess_singleTime_prob_eq_prod]
  let f : Fin M → ℝ := fun i ↦ (P i).real {ω_i | S i N ω_i = s i ∧ S i T ω_i = s' i}
  let a : Fin M → ℝ := fun i ↦ (P i).real {ω_i | S i N ω_i = s i}
  let b : Fin M → ℝ := fun j ↦ (P j).real {ω_j | S j T ω_j = s' j}
  have hsplit : ∀ i j : Fin M,
      walkPairwiseJointProb P S N T s s' i j =
        (if j = i then f i else 1) * ((if j = i then 1 else a i) * (if i = j then 1 else b j)) := by
    intro i j
    rw [walkPairwiseJointProb_def]
    by_cases hij : i = j
    · subst hij; simp [f]
    · simp [hij, Ne.symm hij, a, b]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hdiag : (∏ i : Fin M, ∏ j : Fin M, if j = i then f i else 1) = ∏ i : Fin M, f i :=
    Finset.prod_congr rfl fun i _ ↦ by simp
  have ha :
      (∏ i : Fin M, ∏ j : Fin M, if j = i then 1 else a i) = (∏ i : Fin M, a i) ^ (M - 1) := by
    simp_rw [prod_ite_eq_one_else_const, Finset.prod_pow]
  have hb :
      (∏ i : Fin M, ∏ j : Fin M, if i = j then 1 else b j) = (∏ j : Fin M, b j) ^ (M - 1) := by
    rw [Finset.prod_comm]
    simp_rw [prod_ite_eq_one_else_const, Finset.prod_pow]
  rw [hdiag, ha, hb, mul_assoc]

private noncomputable def uniformFin4Measure : Measure (Fin 4) :=
  (1 / 4 : ℝ≥0∞) •
    (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private instance instIsProbabilityMeasureUniformFin4Measure :
    IsProbabilityMeasure uniformFin4Measure := by
  constructor
  simp only [uniformFin4Measure, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_div]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma dirac_fin4_real_apply (a : Fin 4) (E : Set (Fin 4)) :
    (Measure.dirac a).real E = @ite ℝ (a ∈ E) (Classical.propDecidable _) 1 0 := by
  classical
  rw [Measure.real, Measure.dirac_apply' a MeasurableSet.of_discrete, Set.indicator_apply]
  split_ifs <;> simp

private lemma uniformFin4Measure_real_apply (E : Set (Fin 4)) :
    uniformFin4Measure.real E =
      (@ite ℝ ((0 : Fin 4) ∈ E) (Classical.propDecidable _) 1 0 +
        @ite ℝ ((1 : Fin 4) ∈ E) (Classical.propDecidable _) 1 0 +
        @ite ℝ ((2 : Fin 4) ∈ E) (Classical.propDecidable _) 1 0 +
        @ite ℝ ((3 : Fin 4) ∈ E) (Classical.propDecidable _) 1 0) / 4 := by
  rw [uniformFin4Measure, measureReal_ennreal_smul_apply,
    measureReal_add_apply, measureReal_add_apply, measureReal_add_apply,
    dirac_fin4_real_apply, dirac_fin4_real_apply, dirac_fin4_real_apply, dirac_fin4_real_apply]
  norm_num; ring

/-- Concrete $M = 2$ counterexample to printed equation (6): for two independent symmetric
unit-step random walks ($p = 1/2 \in (0, 1)$), the literal double product `doubleProdEq6`
strictly differs from the true two-time joint probability of the space process. -/
theorem exists_doubleProdEq6_ne_trueJoint :
    ∃ (P : Fin 2 → Measure (Fin 4)) (_ : ∀ i, IsProbabilityMeasure (P i))
      (S : ∀ _i : Fin 2, ℕ → Fin 4 → ℤ) (s s' : Fin 2 → ℤ),
      (∀ i : Fin 2, (P i).real {ω_i | S i 1 ω_i = s i} = 1 / 2) ∧
      (∀ i : Fin 2, (P i).real {ω_i | S i 2 ω_i = s' i} = 1 / 2) ∧
      (Measure.pi P).real {ω | spaceProcessEval S 1 ω = s ∧ spaceProcessEval S 2 ω = s'} =
        1 / 16 ∧
      doubleProdEq6 P S 1 2 s s' ≠
        (Measure.pi P).real {ω | spaceProcessEval S 1 ω = s ∧ spaceProcessEval S 2 ω = s'} := by
  let P : Fin 2 → Measure (Fin 4) := fun _ ↦ uniformFin4Measure
  let Y₀ : Fin 4 → ℤ := fun _ ↦ 0
  let Y : ℕ → Fin 4 → ℤ := fun k ω ↦ match k with
    | 1 => if ω = 0 ∨ ω = 1 then 1 else -1
    | 2 => if ω = 1 ∨ ω = 2 then 1 else -1
    | _ => 1
  let S : ∀ _i : Fin 2, ℕ → Fin 4 → ℤ := fun _ ↦ intRandomWalkPos Y₀ Y
  let s : Fin 2 → ℤ := fun _ ↦ 1
  let s' : Fin 2 → ℤ := fun _ ↦ 0
  have hm1 : ∀ i : Fin 2, (P i).real {ω_i | S i 1 ω_i = s i} = 1 / 2 := fun i ↦ by
    dsimp [P, S, s, Y₀, Y]; rw [uniformFin4Measure_real_apply]; simp; norm_num
  have hm2 : ∀ i : Fin 2, (P i).real {ω_i | S i 2 ω_i = s' i} = 1 / 2 := fun i ↦ by
    dsimp [P, S, s', Y₀, Y]; rw [uniformFin4Measure_real_apply]; simp; norm_num
  have hjoint : ∀ i : Fin 2, (P i).real {ω_i | S i 1 ω_i = s i ∧ S i 2 ω_i = s' i} = 1 / 4 :=
    fun i ↦ by dsimp [P, S, s, s', Y₀, Y]; rw [uniformFin4Measure_real_apply]; simp
  have h12 :
      (Measure.pi P).real {ω | spaceProcessEval S 1 ω = s ∧ spaceProcessEval S 2 ω = s'} =
        1 / 16 := by
    rw [spaceProcess_twoTime_prob_eq_prod, Fin.prod_univ_two, hjoint 0]; norm_num
  refine ⟨P, fun _ ↦ inferInstance, S, s, s', hm1, hm2, h12, ?_⟩
  have h1 : (Measure.pi P).real {ω | spaceProcessEval S 1 ω = s} = 1 / 4 := by
    rw [spaceProcess_singleTime_prob_eq_prod, Fin.prod_univ_two, hm1 0]; norm_num
  have h2 : (Measure.pi P).real {ω | spaceProcessEval S 2 ω = s'} = 1 / 4 := by
    rw [spaceProcess_singleTime_prob_eq_prod, Fin.prod_univ_two, hm2 0]; norm_num
  rw [doubleProdEq6_eq_trueJoint_mul_marginals_pow, h12, h1, h2]; norm_num

end Papers.arxiv_1803_04916

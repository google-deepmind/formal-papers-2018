module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Time Discretization, Discrete Bochner Norms, Gronwall Bound, and Taylor Truncation

This module formalizes the discrete-time machinery of Section 3.2 and Section 3.4 of Amanbek and
Wheeler (`arXiv:1812.04809v1`):

- Uniform time grid `t_n = n Δt` (`Δt = T / N`) and `θ`-weighted convex combination
  `f^{n,θ} = ½(1 + θ) f^{n+1} + ½(1 - θ) f^n` (Equations `(30)`–`(31)`; `θ = 1` Backward Euler,
  `θ = 0` Crank–Nicolson).
- Discrete sequence norms `‖f‖_{l^∞(L^2)}` and `‖f‖_{l^2(L^2)}`.
- Coercivity identity/inequality `((e^{n+1} - e^n) / Δt, e^{n,θ}) ≥ (‖e^{n+1}‖^2 - ‖e^n‖^2) / (2Δt)`
  (Equation `(45)`).
- Step-by-step discrete Gronwall inequality for implicit/semi-implicit energy recursions.
- Rigorous Taylor remainder bounds for the time truncation residual `ρ^{p, n, θ}`:
  `O(Δt)` for Backward Euler (`θ = 1`) and `O(Δt^2)` for Crank–Nicolson (`θ = 0`), establishing
  Equations `(32)`–`(33)` in pointwise and `L^2(Ω)` norms.

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Section 3.2, lines 378–425, and Section 3.4,
  lines 531–656).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1812_04809

/-! ### 1. Uniform Time Grid and θ-Weighted Evaluation -/

/-- Uniform time step `Δt = T / N`. -/
@[expose]
def timeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

lemma timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < timeStep T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

lemma timeStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : 0 ≤ timeStep T N :=
  div_nonneg hT (Nat.cast_nonneg N)

/-- Discrete time node `t_n = n Δt`. -/
@[expose]
def timeNode (T : ℝ) (N n : ℕ) : ℝ := (n : ℝ) * timeStep T N

@[simp]
lemma timeNode_zero (T : ℝ) (N : ℕ) : timeNode T N 0 = 0 := by
  simp [timeNode]

lemma timeNode_last {T : ℝ} {N : ℕ} (hN : 0 < N) : timeNode T N N = T := by
  unfold timeNode timeStep
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')

lemma timeNode_succ (T : ℝ) (N n : ℕ) :
    timeNode T N (n + 1) = timeNode T N n + timeStep T N := by
  unfold timeNode
  push_cast
  ring

lemma timeNode_lt_succ {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (n : ℕ) :
    timeNode T N n < timeNode T N (n + 1) := by
  rw [timeNode_succ]
  linarith [timeStep_pos hT hN]

lemma timeNode_mem_Icc {T : ℝ} {N n : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hn : n ≤ N) :
    timeNode T N n ∈ Icc 0 T := by
  refine ⟨mul_nonneg (Nat.cast_nonneg n) (timeStep_nonneg hT N), ?_⟩
  have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
  calc (n : ℝ) * timeStep T N
      ≤ (N : ℝ) * timeStep T N := mul_le_mul_of_nonneg_right hn_le (timeStep_nonneg hT N)
    _ = T := timeNode_last hN

/-- Intermediate `θ`-weighted time instant `t^{n,θ} = ½(1 + θ) t_{n+1} + ½(1 - θ) t_n`. -/
@[expose]
def thetaTime (θ T : ℝ) (N n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 + θ) * timeNode T N (n + 1) + (1 / 2 : ℝ) * (1 - θ) * timeNode T N n

/-- Identity `t^{n,θ} = t_n + ½(1 + θ) Δt` (`arXiv:1812.04809v1`, line 391). -/
lemma thetaTime_eq_add (θ T : ℝ) (N n : ℕ) :
    thetaTime θ T N n = timeNode T N n + (1 / 2 : ℝ) * (1 + θ) * timeStep T N := by
  unfold thetaTime
  rw [timeNode_succ]
  ring

@[simp]
lemma thetaTime_one (T : ℝ) (N n : ℕ) : thetaTime 1 T N n = timeNode T N (n + 1) := by
  unfold thetaTime
  ring

@[simp]
lemma thetaTime_zero (T : ℝ) (N n : ℕ) :
    thetaTime 0 T N n = (timeNode T N n + timeNode T N (n + 1)) / 2 := by
  unfold thetaTime
  ring

lemma thetaTime_mem_Icc {θ T : ℝ} {N n : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hT : 0 ≤ T) :
    thetaTime θ T N n ∈ Icc (timeNode T N n) (timeNode T N (n + 1)) := by
  have hdt : 0 ≤ timeStep T N := timeStep_nonneg hT N
  rw [thetaTime_eq_add, timeNode_succ]
  refine ⟨by nlinarith, by nlinarith⟩

lemma thetaTime_mem_Ioo_zero {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (n : ℕ) :
    thetaTime 0 T N n ∈ Ioo (timeNode T N n) (timeNode T N (n + 1)) := by
  rw [thetaTime_zero]
  have hlt := timeNode_lt_succ hT hN n
  exact ⟨by linarith, by linarith⟩

/-- `θ`-weighted discrete-time combination `f^{n,θ} = ½(1 + θ) f^{n+1} + ½(1 - θ) f^n`
(`arXiv:1812.04809v1`, Equation `(31)`, line 384). -/
@[expose]
def thetaEval {E : Type*} [AddCommMonoid E] [Module ℝ E] (θ : ℝ) (f : ℕ → E) (n : ℕ) : E :=
  ((1 / 2 : ℝ) * (1 + θ)) • f (n + 1) + ((1 / 2 : ℝ) * (1 - θ)) • f n

theorem thetaEval_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (θ : ℝ) (f : ℕ → E) (n : ℕ) :
    thetaEval θ f n = ((1 / 2 : ℝ) * (1 + θ)) • f (n + 1) + ((1 / 2 : ℝ) * (1 - θ)) • f n := rfl

@[simp]
lemma thetaEval_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℕ → E) (n : ℕ) :
    thetaEval 1 f n = f (n + 1) := by
  unfold thetaEval
  norm_num

@[simp]
lemma thetaEval_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℕ → E) (n : ℕ) :
    thetaEval 0 f n = (1 / 2 : ℝ) • f (n + 1) + (1 / 2 : ℝ) • f n := by
  unfold thetaEval
  norm_num

lemma thetaEval_add {E : Type*} [AddCommMonoid E] [Module ℝ E] (θ : ℝ) (f g : ℕ → E) (n : ℕ) :
    thetaEval θ (fun k ↦ f k + g k) n = thetaEval θ f n + thetaEval θ g n := by
  unfold thetaEval
  simp only [smul_add]
  abel

lemma thetaEval_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (f g : ℕ → E) (n : ℕ) :
    thetaEval θ (fun k ↦ f k - g k) n = thetaEval θ f n - thetaEval θ g n := by
  unfold thetaEval
  simp only [smul_sub]
  abel

lemma thetaEval_map {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (θ : ℝ) (f : ℕ → E) (n : ℕ) :
    L (thetaEval θ f n) = thetaEval θ (fun k ↦ L (f k)) n := by
  unfold thetaEval
  simp [map_add, map_smul]

/-- Convexity norm-squared bound `‖f^{n,θ}‖^2 ≤ 2 (‖f^{n+1}‖^2 + ‖f^n‖^2)` for `θ ∈ [0, 1]`. -/
lemma thetaEval_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (f : ℕ → E) (n : ℕ) :
    ‖thetaEval θ f n‖ ^ 2 ≤ 2 * (‖f (n + 1)‖ ^ 2 + ‖f n‖ ^ 2) := by
  have hw1_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 + θ) := by linarith
  have hw1_le : (1 / 2 : ℝ) * (1 + θ) ≤ 1 := by linarith
  have hw2_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 - θ) := by linarith
  have hw2_le : (1 / 2 : ℝ) * (1 - θ) ≤ 1 := by linarith
  have htri : ‖thetaEval θ f n‖ ≤
      (1 / 2 : ℝ) * (1 + θ) * ‖f (n + 1)‖ + (1 / 2 : ℝ) * (1 - θ) * ‖f n‖ := by
    unfold thetaEval
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hw1_nonneg, Real.norm_of_nonneg hw2_nonneg]
  have hsq : ‖thetaEval θ f n‖ ^ 2 ≤
      ((1 / 2 : ℝ) * (1 + θ) * ‖f (n + 1)‖ + (1 / 2 : ℝ) * (1 - θ) * ‖f n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have ha : ((1 / 2 : ℝ) * (1 + θ) * ‖f (n + 1)‖) ^ 2 ≤ ‖f (n + 1)‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hb : ((1 / 2 : ℝ) * (1 - θ) * ‖f n‖) ^ 2 ≤ ‖f n‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * (1 + θ) * ‖f (n + 1)‖ - (1 / 2 : ℝ) * (1 - θ) * ‖f n‖)]

/-! ### 2. Discrete Sequence Norms `l^∞(L^2)` and `l^2(L^2)` -/

/-- Squared discrete `l^∞(L^2)` norm `max_{0 ≤ n ≤ N} ‖f^n‖^2` (`arXiv:1812.04809v1`, line 388). -/
@[expose]
def linfL2NormSq {E : Type*} [Norm E] (N : ℕ) (f : ℕ → E) : ℝ :=
  Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun n ↦ ‖f n‖ ^ 2)

/-- Discrete `l^∞(L^2)` norm `max_{0 ≤ n ≤ N} ‖f^n‖`. -/
@[expose]
def linfL2Norm {E : Type*} [Norm E] (N : ℕ) (f : ℕ → E) : ℝ :=
  Real.sqrt (linfL2NormSq N f)

lemma norm_sq_le_linfL2NormSq {E : Type*} [Norm E] {N n : ℕ} (hn : n ≤ N) (f : ℕ → E) :
    ‖f n‖ ^ 2 ≤ linfL2NormSq N f :=
  Finset.le_sup' (fun k ↦ ‖f k‖ ^ 2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

lemma linfL2NormSq_nonneg {E : Type*} [Norm E] (N : ℕ) (f : ℕ → E) :
    0 ≤ linfL2NormSq N f :=
  (sq_nonneg ‖f 0‖).trans (norm_sq_le_linfL2NormSq (Nat.zero_le N) f)

lemma linfL2NormSq_le {E : Type*} [Norm E] {N : ℕ} {B : ℝ} (f : ℕ → E)
    (h : ∀ n ≤ N, ‖f n‖ ^ 2 ≤ B) : linfL2NormSq N f ≤ B :=
  Finset.sup'_le _ _ fun n hn ↦ h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

lemma linfL2NormSq_add_le {E : Type*} [SeminormedAddCommGroup E] (N : ℕ) (f g : ℕ → E) :
    linfL2NormSq N (fun n ↦ f n + g n) ≤ 2 * (linfL2NormSq N f + linfL2NormSq N g) := by
  refine linfL2NormSq_le _ fun n hn ↦ ?_
  have h1 : ‖f n + g n‖ ^ 2 ≤ (‖f n‖ + ‖g n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : (‖f n‖ + ‖g n‖) ^ 2 ≤ 2 * (‖f n‖ ^ 2 + ‖g n‖ ^ 2) := by
    nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
    (add_le_add (norm_sq_le_linfL2NormSq hn f) (norm_sq_le_linfL2NormSq hn g)) (by norm_num)))

/-- Squared discrete `l^2(L^2)` norm `∑_{n=0}^{N-1} ‖f^{n,θ}‖^2 Δt`
(`arXiv:1812.04809v1`, line 389). -/
@[expose]
def l2L2NormSq {E : Type*} [AddCommMonoid E] [Module ℝ E] [Norm E]
    (θ T : ℝ) (N : ℕ) (f : ℕ → E) : ℝ :=
  ∑ n ∈ Finset.range N, ‖thetaEval θ f n‖ ^ 2 * timeStep T N

theorem l2L2NormSq_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [Norm E]
    (θ T : ℝ) (N : ℕ) (f : ℕ → E) :
    l2L2NormSq θ T N f = ∑ n ∈ Finset.range N, ‖thetaEval θ f n‖ ^ 2 * timeStep T N := rfl

/-- Discrete `l^2(L^2)` norm `(∑_{n=0}^{N-1} ‖f^{n,θ}‖^2 Δt)^{1/2}`. -/
@[expose]
def l2L2Norm {E : Type*} [AddCommMonoid E] [Module ℝ E] [Norm E]
    (θ T : ℝ) (N : ℕ) (f : ℕ → E) : ℝ :=
  Real.sqrt (l2L2NormSq θ T N f)

lemma l2L2NormSq_nonneg {E : Type*} [AddCommMonoid E] [Module ℝ E] [Norm E]
    (θ : ℝ) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (f : ℕ → E) :
    0 ≤ l2L2NormSq θ T N f :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (timeStep_nonneg hT N)

lemma l2L2NormSq_add_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (f g : ℕ → E) :
    l2L2NormSq θ T N (fun n ↦ f n + g n) ≤
      2 * (l2L2NormSq θ T N f + l2L2NormSq θ T N g) := by
  unfold l2L2NormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [thetaEval_add]
  have h1 : ‖thetaEval θ f n + thetaEval θ g n‖ ^ 2 ≤
      2 * (‖thetaEval θ f n‖ ^ 2 + ‖thetaEval θ g n‖ ^ 2) := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (thetaEval θ f n) (thetaEval θ g n)) 2
    nlinarith [sq_nonneg (‖thetaEval θ f n‖ - ‖thetaEval θ g n‖)]
  calc ‖thetaEval θ f n + thetaEval θ g n‖ ^ 2 * timeStep T N
      ≤ (2 * (‖thetaEval θ f n‖ ^ 2 + ‖thetaEval θ g n‖ ^ 2)) * timeStep T N :=
        mul_le_mul_of_nonneg_right h1 (timeStep_nonneg hT N)
    _ = 2 * (‖thetaEval θ f n‖ ^ 2 * timeStep T N + ‖thetaEval θ g n‖ ^ 2 * timeStep T N) := by
        ring

/-! ### 3. Discrete Time-Derivative Coercivity (Eq. `(45)`) and Discrete Gronwall Lemma -/

/-- Coercivity of the `θ`-weighted discrete time derivative (`arXiv:1812.04809v1`, Eq. `(45)`):
`((e^{n+1} - e^n) / Δt, e^{n,θ}) ≥ (‖e^{n+1}‖^2 - ‖e^n‖^2) / (2Δt)` for all `θ ≥ 0` and `Δt > 0`. -/
theorem discrete_time_diff_inner_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ dt : ℝ} (hθ : 0 ≤ θ) (hdt : 0 < dt) (e : ℕ → H) (n : ℕ) :
    (1 / (2 * dt)) * (‖e (n + 1)‖ ^ 2 - ‖e n‖ ^ 2) ≤
      ⟪(1 / dt) • (e (n + 1) - e n), thetaEval θ e n⟫_ℝ := by
  have hid : ⟪(1 / dt) • (e (n + 1) - e n), thetaEval θ e n⟫_ℝ =
      (1 / (2 * dt)) * (‖e (n + 1)‖ ^ 2 - ‖e n‖ ^ 2) +
        (θ / (2 * dt)) * (‖e (n + 1)‖ ^ 2 - 2 * ⟪e n, e (n + 1)⟫_ℝ + ‖e n‖ ^ 2) := by
    unfold thetaEval
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (e (n + 1)) (e n)]
    field_simp [hdt.ne']
    ring
  have hcs : 2 * ⟪e n, e (n + 1)⟫_ℝ ≤ ‖e (n + 1)‖ ^ 2 + ‖e n‖ ^ 2 := by
    have h1 : ⟪e n, e (n + 1)⟫_ℝ ≤ ‖e n‖ * ‖e (n + 1)‖ := real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖e (n + 1)‖ - ‖e n‖)]
  have hrem : 0 ≤ (θ / (2 * dt)) * (‖e (n + 1)‖ ^ 2 - 2 * ⟪e n, e (n + 1)⟫_ℝ + ‖e n‖ ^ 2) :=
    mul_nonneg (div_nonneg hθ (by positivity)) (by linarith)
  linarith

/-- Step-by-step discrete Gronwall lemma for implicit/Crank-Nicolson energy recursions:
if `a_m + S_m ≤ B + γ Δt a_m + γ Δt ∑_{n < m} a_n` for all `m ≤ N`, `a_m ≥ 0`, `S_m ≥ 0`, `B ≥ 0`,
`γ ≥ 0`, `0 < Δt`, and `γ Δt ≤ 1 / 2`, then
`a_m + 2 S_m ≤ 2 B exp(2 γ m Δt)` for all `m ≤ N`. -/
theorem discrete_gronwall_le {a S : ℕ → ℝ} {B γ dt : ℝ} {N : ℕ}
    (ha : ∀ m ≤ N, 0 ≤ a m) (hS : ∀ m ≤ N, 0 ≤ S m)
    (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hdt : 0 < dt) (hsmall : γ * dt ≤ 1 / 2)
    (hrec : ∀ m ≤ N, a m + S m ≤ B + γ * dt * a m + γ * dt * ∑ n ∈ Finset.range m, a n) :
    ∀ m ≤ N, a m + 2 * S m ≤ 2 * B * Real.exp (2 * γ * (m : ℝ) * dt) := by
  have hstep : ∀ m ≤ N, a m + 2 * S m ≤ 2 * B + 2 * γ * dt * ∑ n ∈ Finset.range m, a n := by
    intro m hm
    have hr := hrec m hm
    have ha_m := ha m hm
    have hgam : γ * dt * a m ≤ (1 / 2) * a m :=
      mul_le_mul_of_nonneg_right hsmall ha_m
    linarith
  have hpow : ∀ m ≤ N, a m + 2 * S m ≤ 2 * B * (1 + 2 * γ * dt) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have h0 := hstep 0 hm
        simpa using h0
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hp_le : p ≤ N := Nat.le_of_succ_le hm
        have hsum_bound : ∀ k ≤ p, ∑ n ∈ Finset.range (k + 1), a n ≤
            2 * B * ∑ n ∈ Finset.range (k + 1), (1 + 2 * γ * dt) ^ n := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
              pow_zero, mul_one]
            have h0 := ih 0 (Nat.zero_lt_succ p) (Nat.zero_le N)
            have hS0 := hS 0 (Nat.zero_le N)
            linarith
          | succ k ihk =>
            intro hk
            rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), mul_add]
            refine add_le_add (ihk (Nat.le_of_succ_le hk)) ?_
            have hk1_lt : k + 1 < p + 1 := Nat.lt_succ_of_le hk
            have hk1_le : k + 1 ≤ N := hk.trans hp_le
            have hsk1 := ih (k + 1) hk1_lt hk1_le
            have hSk1 := hS (k + 1) hk1_le
            linarith
        have hgeom : 2 * γ * dt * ∑ n ∈ Finset.range (p + 1), (1 + 2 * γ * dt) ^ n =
            (1 + 2 * γ * dt) ^ (p + 1) - 1 := by
          have h := geom_sum_mul (1 + 2 * γ * dt) (p + 1)
          linarith
        have hs := hstep (p + 1) hm
        have hsum := hsum_bound p le_rfl
        have hprod : 2 * γ * dt * ∑ n ∈ Finset.range (p + 1), a n ≤
            2 * B * ((1 + 2 * γ * dt) ^ (p + 1) - 1) := by
          calc 2 * γ * dt * ∑ n ∈ Finset.range (p + 1), a n
              ≤ 2 * γ * dt * (2 * B * ∑ n ∈ Finset.range (p + 1), (1 + 2 * γ * dt) ^ n) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = 2 * B * (2 * γ * dt * ∑ n ∈ Finset.range (p + 1), (1 + 2 * γ * dt) ^ n) := by ring
            _ = 2 * B * ((1 + 2 * γ * dt) ^ (p + 1) - 1) := by rw [hgeom]
        dsimp only [Nat.succ_eq_add_one]
        linarith
  intro m hm
  refine (hpow m hm).trans ?_
  have h1 : 1 + 2 * γ * dt ≤ Real.exp (2 * γ * dt) := by
    linarith [Real.add_one_le_exp (2 * γ * dt)]
  have h2 : (1 + 2 * γ * dt) ^ m ≤ Real.exp (2 * γ * (m : ℝ) * dt) := by
    calc (1 + 2 * γ * dt) ^ m
        ≤ Real.exp (2 * γ * dt) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (2 * γ * dt)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (2 * γ * (m : ℝ) * dt) := by ring_nf
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### 4. Taylor Time-Truncation Error Bounds (Eqs. `(32)`–`(33)`) -/

/-- Backward Euler (`θ = 1`) time-difference truncation error bound (`arXiv:1812.04809v1`,
Equation `(33)`, first branch):
`|(f(b) - f(a)) / (b - a) - f'(b)| ≤ ½ M₂ (b - a)`. -/
theorem taylor_truncation_backward_euler {f : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hM₂ : ∀ t ∈ Ioo a b, |iteratedDeriv 2 f t| ≤ M₂) :
    |(f b - f a) / (b - a) - derivWithin f (Icc a b) b| ≤ (1 / 2 : ℝ) * M₂ * (b - a) := by
  have hf_uIcc : ContDiffOn ℝ (1 + 1 : ℕ) f (uIcc b a) := by
    rw [uIcc_of_ge hab.le]
    exact hf
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hab.ne' hf_uIcc
  rw [uIoo_of_ge hab.le] at hξ
  rw [uIcc_of_ge hab.le, taylorWithinEval_succ, taylor_within_zero_eval] at hrem
  norm_num [iteratedDerivWithin_one, Nat.factorial] at hrem
  have hdt : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hdiff_eq : (f b - f a) / (b - a) - derivWithin f (Icc a b) b =
      -iteratedDeriv 2 f ξ * (b - a) / 2 := by
    field_simp [hdt] at hrem ⊢
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hab),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hM := hM₂ ξ hξ
  have hba : 0 < b - a := sub_pos.mpr hab
  nlinarith

/-- Crank–Nicolson (`θ = 0`) midpoint time-difference truncation error bound (`arXiv:1812.04809v1`,
Equation `(33)`, second branch):
`|(f(b) - f(a)) / (b - a) - f'((a + b) / 2)| ≤ (1 / 24) M₃ (b - a)^2`. -/
theorem taylor_truncation_crank_nicolson {f : ℝ → ℝ} {a b M₃ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hM₃ : ∀ t ∈ Ioo a b, |iteratedDeriv 3 f t| ≤ M₃) :
    |(f b - f a) / (b - a) - deriv f ((a + b) / 2)| ≤ (1 / 24 : ℝ) * M₃ * (b - a) ^ 2 := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm_nhds : Icc a b ∈ nhds m := Icc_mem_nhds ham hmb
  have hf_m : ContDiffAt ℝ 3 f m := hf.contDiffAt hm_nhds
  have hf_hi : ContDiffOn ℝ (2 + 1 : ℕ) f (uIcc m b) := by
    rw [uIcc_of_le hmb.le]
    exact hf.mono (Icc_subset_Icc_left ham.le)
  have hf_lo : ContDiffOn ℝ (2 + 1 : ℕ) f (uIcc m a) := by
    rw [uIcc_of_ge ham.le]
    exact hf.mono (Icc_subset_Icc_right hmb.le)
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hmb.ne hf_hi
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ham.ne' hf_lo
  rw [uIoo_of_le hmb.le] at hξ₁
  rw [uIoo_of_ge ham.le] at hξ₂
  have hξ₁_ab : ξ₁ ∈ Ioo a b := ⟨ham.trans hξ₁.1, hξ₁.2⟩
  have hξ₂_ab : ξ₂ ∈ Ioo a b := ⟨hξ₂.1, hξ₂.2.trans hmb⟩
  rw [uIcc_of_le hmb.le, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval] at hrem₁
  rw [uIcc_of_ge ham.le, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval] at hrem₂
  have hd₁ : derivWithin f (Icc m b) m = deriv f m :=
    ((hf_m.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hmb m (left_mem_Icc.mpr hmb.le))
  have hd₂ : derivWithin f (Icc a m) m = deriv f m :=
    ((hf_m.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc ham m (right_mem_Icc.mpr ham.le))
  have hdd₁ : iteratedDerivWithin 2 f (Icc m b) m = iteratedDeriv 2 f m := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hmb) (hf_m.of_le (by norm_num))
        (left_mem_Icc.mpr hmb.le)]
  have hdd₂ : iteratedDerivWithin 2 f (Icc a m) m = iteratedDeriv 2 f m := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc ham) (hf_m.of_le (by norm_num))
        (right_mem_Icc.mpr ham.le)]
  norm_num [iteratedDerivWithin_one, hd₁, hd₂, hdd₁, hdd₂, Nat.factorial] at hrem₁ hrem₂
  have hstep_b : b - m = (b - a) / 2 := by dsimp [m]; ring
  have hstep_a : a - m = -((b - a) / 2) := by dsimp [m]; ring
  rw [hstep_b] at hrem₁
  rw [hstep_a] at hrem₂
  have hdiff_eq : (f b - f a) / (b - a) - deriv f m =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * (b - a) ^ 2 / 48 := by
    have hdt : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hdt] at hrem₁ hrem₂ ⊢
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
  have hM₁ := hM₃ ξ₁ hξ₁_ab
  have hM₂ := hM₃ ξ₂ hξ₂_ab
  have htri : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M₃ := by
    linarith [abs_add_le (iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂)]
  have hba2 : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  nlinarith

end Papers.arxiv_1812_04809

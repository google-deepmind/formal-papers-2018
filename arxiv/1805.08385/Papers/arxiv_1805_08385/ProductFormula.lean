module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1805_08385.MixingLemma

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Product formulas, exponential tail bound, and randomized first-order simulation

This module defines the ideal Hamiltonian evolution `V(λ)`, the deterministic and permuted
Lie–Trotter–Suzuki product formulas (`S₁`, `S₁ʳᵉᵛ`, `S₂ₖ^σ`), the general stage-ordered product
and average evolution (`eq:avg`), and a list-based Cauchy-product Taylor-series engine for
products of matrix exponentials. It proves the exponential tail bound (`lem:tail`) and the
randomized first-order error bound (`thm:frst`) of Childs–Ostrander–Su (`arXiv:1805.08385`).

## Main definitions

* `Papers.arxiv_1805_08385.maxOpNorm`: spectral-norm maximum `Λ := max_j ‖H_j‖`.
* `Papers.arxiv_1805_08385.idealEvolution`: ideal evolution `V(λ) := exp (λ ∑_j H_j)`.
* `Papers.arxiv_1805_08385.firstOrderFormula`, `firstOrderRevFormula`: `S₁(λ)` and `S₁ʳᵉᵛ(λ)`.
* `Papers.arxiv_1805_08385.suzukiCoeff`: Suzuki recursion weight `p_k := 1 / (4 - 4^(1/(2k-1)))`.
* `Papers.arxiv_1805_08385.permutedSuzuki`: permuted `(2k)`th-order formula `S₂ₖ^σ(λ)`.
* `Papers.arxiv_1805_08385.stageProduct`, `avgEvolution`: general stage-ordered product and
  uniformly permuted average evolution (`eq:avg`).
* `Papers.arxiv_1805_08385.taylorTermList`: `s`th-order Taylor term of a finite product of
  matrix exponentials.

## Main results

* `Papers.arxiv_1805_08385.exp_tail_bound`: Lemma 5 (`lem:tail`), bounding the `κ`-tail of the
  complex exponential series by `|x|^κ / κ! * exp |x|`.
* `Papers.arxiv_1805_08385.hasSum_taylorTermList`: convergence of `taylorTermList` to the
  product of matrix exponentials.
* `Papers.arxiv_1805_08385.randomized_first_order_error_bound`: Theorem 1 (`thm:frst`),
  diamond-norm error bound for the randomized first-order product formula.
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Lemma 5: Exponential tail bound (`lem:tail`) -/

/-- Shifting a `tsum` over `ℕ` when terms below `κ` vanish. -/
private theorem tsum_eq_tsum_add_of_eq_zero_of_lt {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] {f : ℕ → α} {κ : ℕ} (h : ∀ s < κ, f s = 0) :
    (∑' s : ℕ, f s) = ∑' n : ℕ, f (κ + n) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => κ + n.1) ?_ ?_ ?_
  · intro a b hab
    exact Subtype.ext (Nat.add_left_cancel hab)
  · intro s hs
    have hge : κ ≤ s := by
      by_contra hlt
      push Not at hlt
      exact hs (h s hlt)
    refine ⟨⟨s - κ, ?_⟩, Nat.add_sub_of_le hge⟩
    change f (κ + (s - κ)) ≠ 0
    rw [Nat.add_sub_of_le hge]
    exact hs
  · intro n
    rfl

/-- Nonnegative real exponential tail bound: `∑_{n=0}^∞ r^(κ+n) / (κ+n)! ≤ r^κ / κ! * exp r`. -/
theorem real_exp_tail_bound {r : ℝ} (hr : 0 ≤ r) (κ : ℕ) :
    (∑' n : ℕ, r ^ (κ + n) / (Nat.factorial (κ + n) : ℝ)) ≤
      r ^ κ / (Nat.factorial κ : ℝ) * Real.exp r := by
  have hexp : HasSum (fun n : ℕ => r ^ n / (Nat.factorial n : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have hrhs_hasSum :
      HasSum (fun n : ℕ => (r ^ κ / (Nat.factorial κ : ℝ)) * (r ^ n / (Nat.factorial n : ℝ)))
        ((r ^ κ / (Nat.factorial κ : ℝ)) * Real.exp r) :=
    hexp.mul_left _
  have hle : ∀ n : ℕ,
      r ^ (κ + n) / (Nat.factorial (κ + n) : ℝ) ≤
        (r ^ κ / (Nat.factorial κ : ℝ)) * (r ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have hfac : Nat.factorial κ * Nat.factorial n ≤ Nat.factorial (κ + n) := by
      have h1 : (κ + n).choose κ * (Nat.factorial κ * Nat.factorial n) = Nat.factorial (κ + n) := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right κ n)
        rw [Nat.add_sub_cancel_left] at this
        rw [← mul_assoc]
        exact this
      have hpos : 1 ≤ (κ + n).choose κ := Nat.choose_pos (Nat.le_add_right κ n)
      calc
        Nat.factorial κ * Nat.factorial n = 1 * (Nat.factorial κ * Nat.factorial n) :=
          (one_mul _).symm
        _ ≤ (κ + n).choose κ * (Nat.factorial κ * Nat.factorial n) :=
          Nat.mul_le_mul_right _ hpos
        _ = Nat.factorial (κ + n) := h1
    have hfacR :
        (Nat.factorial κ : ℝ) * (Nat.factorial n : ℝ) ≤ (Nat.factorial (κ + n) : ℝ) := by
      exact_mod_cast hfac
    have hfac_pos : (0 : ℝ) < (Nat.factorial κ : ℝ) * (Nat.factorial n : ℝ) := by positivity
    rw [pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) hfac_pos hfacR
  have hlhs_summable : Summable (fun n : ℕ => r ^ (κ + n) / (Nat.factorial (κ + n) : ℝ)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hrhs_hasSum.summable
  calc
    (∑' n : ℕ, r ^ (κ + n) / (Nat.factorial (κ + n) : ℝ))
        ≤ ∑' n : ℕ, (r ^ κ / (Nat.factorial κ : ℝ)) * (r ^ n / (Nat.factorial n : ℝ)) :=
          hlhs_summable.tsum_le_tsum hle hrhs_hasSum.summable
    _ = (r ^ κ / (Nat.factorial κ : ℝ)) * Real.exp r := hrhs_hasSum.tsum_eq

/-- Shifted-index form of Lemma 5 (`lem:tail`):
`‖∑_{n=0}^∞ x^(κ+n) / (κ+n)!‖ ≤ ‖x‖^κ / κ! * exp ‖x‖`. -/
theorem exp_tail_bound_shift (x : ℂ) (κ : ℕ) :
    ‖∑' n : ℕ, x ^ (κ + n) / (Nat.factorial (κ + n) : ℂ)‖ ≤
      ‖x‖ ^ κ / (Nat.factorial κ : ℝ) * Real.exp ‖x‖ := by
  have hnorm_sum : Summable (fun n : ℕ => ‖x ^ (κ + n) / (Nat.factorial (κ + n) : ℂ)‖) := by
    have h0 : Summable (fun s : ℕ => ‖x‖ ^ s / (Nat.factorial s : ℝ)) :=
      NormedSpace.expSeries_div_summable ‖x‖
    have h1 : Summable (fun n : ℕ => ‖x‖ ^ (κ + n) / (Nat.factorial (κ + n) : ℝ)) :=
      h0.comp_injective (add_right_injective κ)
    exact h1.congr fun n => by simp [norm_pow]
  calc
    ‖∑' n : ℕ, x ^ (κ + n) / (Nat.factorial (κ + n) : ℂ)‖
        ≤ ∑' n : ℕ, ‖x ^ (κ + n) / (Nat.factorial (κ + n) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ℕ, ‖x‖ ^ (κ + n) / (Nat.factorial (κ + n) : ℝ) := by
          refine tsum_congr fun n => by simp [norm_pow]
    _ ≤ ‖x‖ ^ κ / (Nat.factorial κ : ℝ) * Real.exp ‖x‖ := real_exp_tail_bound (norm_nonneg x) κ

/-- **Lemma 5 (`lem:tail`)** of Childs–Ostrander–Su (`arXiv:1805.08385`):
for any `x ∈ ℂ` and `κ ∈ ℕ`, `|∑_{s=κ}^∞ x^s / s!| ≤ |x|^κ / κ! * exp |x|`. -/
theorem exp_tail_bound (x : ℂ) (κ : ℕ) :
    ‖∑' s : ℕ, if κ ≤ s then x ^ s / (Nat.factorial s : ℂ) else 0‖ ≤
      ‖x‖ ^ κ / (Nat.factorial κ : ℝ) * Real.exp ‖x‖ := by
  have heq :
      (∑' s : ℕ, if κ ≤ s then x ^ s / (Nat.factorial s : ℂ) else 0) =
        ∑' n : ℕ, x ^ (κ + n) / (Nat.factorial (κ + n) : ℂ) := by
    rw [tsum_eq_tsum_add_of_eq_zero_of_lt (κ := κ)]
    · refine tsum_congr fun n => by simp
    · intro s hs
      simp [not_le.mpr hs]
  rw [heq]
  exact exp_tail_bound_shift x κ

/-! ### Product formula definitions -/

/-- Reversing `List.finRange L` is the same as mapping `Fin.rev` over `List.finRange L`. -/
theorem reverse_finRange (L : ℕ) :
    (List.finRange L).reverse = (List.finRange L).map Fin.rev := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange, List.getElem_map]
  ext
  simp only [Fin.val_rev, Fin.val_cast]
  omega

/-- Suzuki weight `p_k := 1 / (4 - 4^(1 / (2k - 1)))` (`eq:pf2k`, used for `k > 1`). -/
noncomputable def suzukiCoeff (k : ℕ) : ℝ :=
  1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))

/-- Explicit formula for `suzukiCoeff k`. -/
theorem suzukiCoeff_eq (k : ℕ) :
    suzukiCoeff k = 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1))) := by
  rfl

section MatrixProducts

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The spectral-norm maximum `Λ := max_j ‖H_j‖` over a finite family of matrices (with `0` when
`L = 0`). -/
noncomputable def maxOpNorm {L : ℕ} (H : Fin L → Matrix d d ℂ) : ℝ :=
  ((Finset.univ.sup fun j : Fin L => ‖H j‖₊ : NNReal) : ℝ)

/-- `maxOpNorm H` is nonnegative. -/
theorem maxOpNorm_nonneg {L : ℕ} (H : Fin L → Matrix d d ℂ) : 0 ≤ maxOpNorm H :=
  NNReal.coe_nonneg _

/-- Each summand `H j` has spectral norm at most `maxOpNorm H`. -/
theorem norm_le_maxOpNorm {L : ℕ} (H : Fin L → Matrix d d ℂ) (j : Fin L) :
    ‖H j‖ ≤ maxOpNorm H := by
  change (‖H j‖₊ : ℝ) ≤ ((Finset.univ.sup fun i : Fin L => ‖H i‖₊ : NNReal) : ℝ)
  exact_mod_cast Finset.le_sup (f := fun i : Fin L => ‖H i‖₊) (Finset.mem_univ j)

/-- The spectral norm of `∑_j H_j` is at most `maxOpNorm H * L`. -/
theorem norm_sum_le_maxOpNorm_mul {L : ℕ} (H : Fin L → Matrix d d ℂ) :
    ‖∑ j : Fin L, H j‖ ≤ maxOpNorm H * (L : ℝ) := by
  calc
    ‖∑ j : Fin L, H j‖ ≤ ∑ j : Fin L, ‖H j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin L, maxOpNorm H := Finset.sum_le_sum fun j _ => norm_le_maxOpNorm H j
    _ = maxOpNorm H * (L : ℝ) := by simp [mul_comm]

/-- Ideal Hamiltonian evolution `V(λ) := exp (λ ∑_{j=1}^L H_j)` (`eq:idealexp`). -/
noncomputable def idealEvolution {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) : Matrix d d ℂ :=
  NormedSpace.exp (lam • ∑ j : Fin L, H j)

/-- Explicit formula for `idealEvolution`. -/
theorem idealEvolution_eq {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    idealEvolution H lam = NormedSpace.exp (lam • ∑ j : Fin L, H j) := by
  rfl

/-- First-order Lie product formula `S₁(λ) := ∏_{j=1}^L exp (λ H_j)`. -/
noncomputable def firstOrderFormula {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    Matrix d d ℂ :=
  ((List.finRange L).map fun j => NormedSpace.exp (lam • H j)).prod

/-- Reversed first-order Lie product formula `S₁ʳᵉᵛ(λ) := ∏_{j=L}^1 exp (λ H_j)`. -/
noncomputable def firstOrderRevFormula {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    Matrix d d ℂ :=
  (((List.finRange L).reverse).map fun j => NormedSpace.exp (lam • H j)).prod

/-- Permuted `(2k)`th-order Suzuki product formula `S₂ₖ^σ(λ)` (`eq:permpf`, `eq:permpf2`),
defined recursively for `k ≥ 1` (with `permutedSuzuki 0` defaulting to `1`). -/
noncomputable def permutedSuzuki {L : ℕ} :
    ℕ → Equiv.Perm (Fin L) → (Fin L → Matrix d d ℂ) → ℂ → Matrix d d ℂ
  | 0, _, _, _ => 1
  | 1, σ, H, lam =>
    ((List.finRange L).map fun j => NormedSpace.exp ((lam / 2) • H (σ j))).prod *
      (((List.finRange L).reverse).map fun j => NormedSpace.exp ((lam / 2) • H (σ j))).prod
  | k + 2, σ, H, lam =>
    let p : ℂ := (suzukiCoeff (k + 2) : ℂ)
    let prev := permutedSuzuki (k + 1) σ H
    prev (p * lam) ^ 2 * prev ((1 - 4 * p) * lam) * prev (p * lam) ^ 2

/-- Second-order base formula `S₂^σ(λ)`. -/
theorem permutedSuzuki_one {L : ℕ} (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    permutedSuzuki 1 σ H lam =
      ((List.finRange L).map fun j => NormedSpace.exp ((lam / 2) • H (σ j))).prod *
        (((List.finRange L).reverse).map fun j => NormedSpace.exp ((lam / 2) • H (σ j))).prod := by
  rfl

/-- Recursive step for `S_{2(k+2)}^σ(λ)`. -/
theorem permutedSuzuki_succ_succ {L : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    permutedSuzuki (k + 2) σ H lam =
      permutedSuzuki (k + 1) σ H ((suzukiCoeff (k + 2) : ℂ) * lam) ^ 2 *
        permutedSuzuki (k + 1) σ H ((1 - 4 * (suzukiCoeff (k + 2) : ℂ)) * lam) *
        permutedSuzuki (k + 1) σ H ((suzukiCoeff (k + 2) : ℂ) * lam) ^ 2 := by
  rfl

/-- Stage-ordered exponential product
`∏_{a=1}^κ ∏_{b=1}^L exp (q_a λ H_{σ(π_a(b))})` (Eq. (331)–(335) / inside `eq:avg`). -/
noncomputable def stageProduct {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) : Matrix d d ℂ :=
  ((List.finRange κ).map fun a =>
    ((List.finRange L).map fun b =>
      NormedSpace.exp (((q a : ℂ) * lam) • H (σ (π a b)))).prod).prod

/-- Explicit formula for `stageProduct`. -/
theorem stageProduct_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    stageProduct q π σ H lam =
      ((List.finRange κ).map fun a =>
        ((List.finRange L).map fun b =>
          NormedSpace.exp (((q a : ℂ) * lam) • H (σ (π a b)))).prod).prod := by
  rfl

/-- Average evolution operator `1/L! ∑_{σ ∈ Sym(L)} ∏_{a,b} exp (q_a λ H_{σ(π_a(b))})`
(`eq:avg`). -/
noncomputable def avgEvolution {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) : Matrix d d ℂ :=
  ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageProduct q π σ H lam

/-- Explicit formula for `avgEvolution`. -/
theorem avgEvolution_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    avgEvolution q π H lam =
      ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageProduct q π σ H lam := by
  rfl

/-! ### Unitarity of evolutions for Hermitian summands -/

/-- The ideal evolution `V(-it)` of Hermitian summands is unitary. -/
theorem idealEvolution_mem_unitaryGroup {L : ℕ} {H : Fin L → Matrix d d ℂ}
    (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    idealEvolution H (-Complex.I * (t : ℂ)) ∈ Matrix.unitaryGroup d ℂ := by
  have hsum : (∑ j : Fin L, H j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hH j).eq
  exact exp_neg_I_smul_mem_unitaryGroup hsum t

/-- A list product of unitaries is unitary. -/
theorem list_prod_mem_unitaryGroup {l : List (Matrix d d ℂ)}
    (hl : ∀ U ∈ l, U ∈ Matrix.unitaryGroup d ℂ) :
    l.prod ∈ Matrix.unitaryGroup d ℂ := by
  induction l with
  | nil => exact (Matrix.unitaryGroup d ℂ).one_mem
  | cons U rest ih =>
    rw [List.prod_cons]
    exact (Matrix.unitaryGroup d ℂ).mul_mem
      (hl U (List.mem_cons_self ..))
      (ih fun V hV => hl V (List.mem_cons_of_mem U hV))

/-- `S₁(-it)` is unitary when all `H_j` are Hermitian. -/
theorem firstOrderFormula_mem_unitaryGroup {L : ℕ} {H : Fin L → Matrix d d ℂ}
    (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    firstOrderFormula H (-Complex.I * (t : ℂ)) ∈ Matrix.unitaryGroup d ℂ := by
  refine list_prod_mem_unitaryGroup ?_
  intro U hU
  rcases List.mem_map.mp hU with ⟨j, _, rfl⟩
  exact exp_neg_I_smul_mem_unitaryGroup (hH j) t

/-- `S₁ʳᵉᵛ(-it)` is unitary when all `H_j` are Hermitian. -/
theorem firstOrderRevFormula_mem_unitaryGroup {L : ℕ} {H : Fin L → Matrix d d ℂ}
    (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    firstOrderRevFormula H (-Complex.I * (t : ℂ)) ∈ Matrix.unitaryGroup d ℂ := by
  refine list_prod_mem_unitaryGroup ?_
  intro U hU
  rcases List.mem_map.mp hU with ⟨j, _, rfl⟩
  exact exp_neg_I_smul_mem_unitaryGroup (hH j) t

/-- `S₂ₖ^σ(-it)` is unitary when all `H_j` are Hermitian. -/
theorem permutedSuzuki_mem_unitaryGroup {L : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin L))
    {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    permutedSuzuki k σ H (-Complex.I * (t : ℂ)) ∈ Matrix.unitaryGroup d ℂ := by
  induction k generalizing t with
  | zero => exact (Matrix.unitaryGroup d ℂ).one_mem
  | succ k ih =>
    cases k with
    | zero =>
      simp only [permutedSuzuki]
      refine (Matrix.unitaryGroup d ℂ).mul_mem ?_ ?_
      · refine list_prod_mem_unitaryGroup ?_
        intro U hU
        rcases List.mem_map.mp hU with ⟨j, _, rfl⟩
        have harg : (-Complex.I * (t : ℂ)) / 2 = -Complex.I * ((t / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg]
        exact exp_neg_I_smul_mem_unitaryGroup (hH (σ j)) (t / 2)
      · refine list_prod_mem_unitaryGroup ?_
        intro U hU
        rcases List.mem_map.mp hU with ⟨j, _, rfl⟩
        have harg : (-Complex.I * (t : ℂ)) / 2 = -Complex.I * ((t / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg]
        exact exp_neg_I_smul_mem_unitaryGroup (hH (σ j)) (t / 2)
    | succ k =>
      simp only [permutedSuzuki]
      have h1 : (suzukiCoeff (k + 2) : ℂ) * (-Complex.I * (t : ℂ)) =
          -Complex.I * ((suzukiCoeff (k + 2) * t : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : (1 - 4 * (suzukiCoeff (k + 2) : ℂ)) * (-Complex.I * (t : ℂ)) =
          -Complex.I * (((1 - 4 * suzukiCoeff (k + 2)) * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2]
      refine (Matrix.unitaryGroup d ℂ).mul_mem ?_ ?_
      · refine (Matrix.unitaryGroup d ℂ).mul_mem ?_ ?_
        · exact (Matrix.unitaryGroup d ℂ).pow_mem (ih (suzukiCoeff (k + 2) * t)) 2
        · exact ih ((1 - 4 * suzukiCoeff (k + 2)) * t)
      · exact (Matrix.unitaryGroup d ℂ).pow_mem (ih (suzukiCoeff (k + 2) * t)) 2

/-- Raising `V(λ / r)` to the `r`th power recovers `V(λ)` for `r > 0`. -/
theorem idealEvolution_div_pow {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ)
    {r : ℕ} (hr : 0 < r) :
    idealEvolution H (lam / (r : ℂ)) ^ r = idealEvolution H lam := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [idealEvolution, idealEvolution, ← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ r, smul_smul, mul_div_cancel₀ _ hrC]

/-- The `r`-fold composition of `𝒱(λ / r)` equals `𝒱(λ)` for `r > 0`. -/
theorem unitaryChannel_idealEvolution_pow {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ)
    {r : ℕ} (hr : 0 < r) :
    unitaryChannel (idealEvolution H (lam / (r : ℂ))) ^ r =
      unitaryChannel (idealEvolution H lam) := by
  rw [unitaryChannel_pow, idealEvolution_div_pow H lam hr]

/-! ### List-based Cauchy-product Taylor series for products of matrix exponentials -/

/-- The `s`th-order Taylor term of the product `∏_{A ∈ factors} exp A`. -/
noncomputable def taylorTermList : List (Matrix d d ℂ) → ℕ → Matrix d d ℂ
  | [], s => if s = 0 then 1 else 0
  | A :: rest, s =>
    ∑ i ∈ Finset.range (s + 1),
      (((Nat.factorial i : ℂ)⁻¹ • A ^ i) * taylorTermList rest (s - i))

/-- Base equation for `taylorTermList` on the empty list. -/
theorem taylorTermList_nil (s : ℕ) :
    taylorTermList ([] : List (Matrix d d ℂ)) s = if s = 0 then 1 else 0 := by
  rfl

/-- Recursive equation for `taylorTermList` on a cons list. -/
theorem taylorTermList_cons (A : Matrix d d ℂ) (rest : List (Matrix d d ℂ)) (s : ℕ) :
    taylorTermList (A :: rest) s =
      ∑ i ∈ Finset.range (s + 1),
        (((Nat.factorial i : ℂ)⁻¹ • A ^ i) * taylorTermList rest (s - i)) := by
  rfl

/-- Single-factor formula `taylorTermList [A] s = (s!)⁻¹ • A^s`. -/
theorem taylorTermList_singleton (A : Matrix d d ℂ) (s : ℕ) :
    taylorTermList [A] s = (Nat.factorial s : ℂ)⁻¹ • A ^ s := by
  rw [taylorTermList_cons]
  rw [Finset.sum_eq_single s]
  · simp [taylorTermList_nil]
  · intro i hi hne
    have hsub : s - i ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    simp [taylorTermList_nil, hsub]
  · intro hs
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hs

/-- Degree-0 term of `taylorTermList` is the identity matrix. -/
theorem taylorTermList_zero (factors : List (Matrix d d ℂ)) :
    taylorTermList factors 0 = 1 := by
  induction factors with
  | nil => simp [taylorTermList]
  | cons A rest ih => simp [taylorTermList, ih]

/-- Degree-1 term of `taylorTermList` is the sum of the factors. -/
theorem taylorTermList_one (factors : List (Matrix d d ℂ)) :
    taylorTermList factors 1 = factors.sum := by
  induction factors with
  | nil => simp [taylorTermList]
  | cons A rest ih =>
    simp [taylorTermList, Finset.sum_range_succ, taylorTermList_zero, ih, add_comm]

/-- Spectral-norm bound on `taylorTermList factors s`. -/
theorem norm_taylorTermList_le (factors : List (Matrix d d ℂ)) (s : ℕ) :
    ‖taylorTermList factors s‖ ≤ (factors.map fun A => ‖A‖).sum ^ s / (Nat.factorial s : ℝ) := by
  induction factors generalizing s with
  | nil =>
    cases s with
    | zero => simpa [taylorTermList] using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
    | succ s => simp [taylorTermList]
  | cons A rest ih =>
    simp only [taylorTermList, List.map_cons, List.sum_cons]
    set S : ℝ := (rest.map fun B => ‖B‖).sum
    have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
      exact norm_nonneg B
    calc
      ‖∑ i ∈ Finset.range (s + 1),
          (((Nat.factorial i : ℂ)⁻¹ • A ^ i) * taylorTermList rest (s - i))‖
          ≤ ∑ i ∈ Finset.range (s + 1),
              ‖(((Nat.factorial i : ℂ)⁻¹ • A ^ i) * taylorTermList rest (s - i))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (s + 1),
            (‖A‖ ^ i / (Nat.factorial i : ℝ)) * (S ^ (s - i) / (Nat.factorial (s - i) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpow : ‖A ^ i‖ ≤ ‖A‖ ^ i := by
            cases i with
            | zero => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
            | succ i => exact norm_pow_le' A (Nat.succ_pos i)
          have h1 : ‖(Nat.factorial i : ℂ)⁻¹ • A ^ i‖ ≤ ‖A‖ ^ i / (Nat.factorial i : ℝ) := by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
          calc
            ‖((Nat.factorial i : ℂ)⁻¹ • A ^ i) * taylorTermList rest (s - i)‖
                ≤ ‖(Nat.factorial i : ℂ)⁻¹ • A ^ i‖ * ‖taylorTermList rest (s - i)‖ :=
                  Matrix.l2_opNorm_mul _ _
            _ ≤ (‖A‖ ^ i / (Nat.factorial i : ℝ)) *
                  (S ^ (s - i) / (Nat.factorial (s - i) : ℝ)) :=
                  mul_le_mul h1 (ih (s - i)) (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (s + 1),
            (s.choose i : ℝ) * ‖A‖ ^ i * S ^ (s - i)) / (Nat.factorial s : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hchoose :
              (s.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (s - i) : ℝ) =
                (Nat.factorial s : ℝ) := by
            have := Nat.choose_mul_factorial_mul_factorial his
            exact_mod_cast (by
              linarith [mul_assoc (s.choose i) (Nat.factorial i) (Nat.factorial (s - i))] :
              s.choose i * Nat.factorial i * Nat.factorial (s - i) = Nat.factorial s)
          have hpos1 : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          have hpos2 : (Nat.factorial (s - i) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - i))
          have hpos3 : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
          field_simp
          rw [← hchoose]
          ring
      _ = (‖A‖ + S) ^ s / (Nat.factorial s : ℝ) := by
          rw [add_pow]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring

/-- The norms of `taylorTermList factors` are summable. -/
theorem summable_norm_taylorTermList (factors : List (Matrix d d ℂ)) :
    Summable fun s : ℕ => ‖taylorTermList factors s‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_taylorTermList_le factors)
    (NormedSpace.expSeries_div_summable (factors.map fun A => ‖A‖).sum)

/-- The `taylorTermList` series sums to the product of the exponentials of the factors. -/
theorem hasSum_taylorTermList (factors : List (Matrix d d ℂ)) :
    HasSum (taylorTermList factors) ((factors.map NormedSpace.exp).prod) := by
  induction factors with
  | nil =>
    have h0 : taylorTermList ([] : List (Matrix d d ℂ)) = fun s => if s = 0 then 1 else 0 := rfl
    rw [h0, List.map_nil, List.prod_nil]
    exact hasSum_ite_eq (0 : ℕ) (1 : Matrix d d ℂ)
  | cons A rest ih =>
    have hf_norm : Summable (fun i : ℕ => ‖(Nat.factorial i : ℂ)⁻¹ • A ^ i‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
        (NormedSpace.expSeries_div_summable ‖A‖)
      rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      cases i with
      | zero => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
      | succ i => exact norm_pow_le' A (Nat.succ_pos i)
    have hf_hasSum : HasSum (fun i : ℕ => (Nat.factorial i : ℂ)⁻¹ • A ^ i) (NormedSpace.exp A) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
    have htsum := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm
      (summable_norm_taylorTermList rest)
    rw [hf_hasSum.tsum_eq, ih.tsum_eq] at htsum
    have hs : Summable (taylorTermList (A :: rest)) :=
      (summable_norm_taylorTermList (A :: rest)).of_norm
    simpa only [List.map_cons, List.prod_cons, taylorTermList, htsum] using hs.hasSum

/-- Concatenation of factor lists corresponds to the Cauchy product of `taylorTermList`. -/
theorem taylorTermList_append (l₁ l₂ : List (Matrix d d ℂ)) (s : ℕ) :
    taylorTermList (l₁ ++ l₂) s =
      ∑ i ∈ Finset.range (s + 1), taylorTermList l₁ i * taylorTermList l₂ (s - i) := by
  induction l₁ generalizing s with
  | nil =>
    simp only [List.nil_append, taylorTermList]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h0
  | cons A rest ih =>
    simp only [List.cons_append, taylorTermList, ih]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    have hL :
        (∑ i ∈ Finset.range (s + 1),
          ∑ j ∈ Finset.range (s - i + 1),
            ((Nat.factorial i : ℂ)⁻¹ • A ^ i) *
              (taylorTermList rest j * taylorTermList l₂ (s - i - j))) =
        ∑ p ∈ (Finset.range (s + 1)).sigma (fun i => Finset.range (s - i + 1)),
          ((Nat.factorial p.1 : ℂ)⁻¹ • A ^ p.1) *
            (taylorTermList rest p.2 * taylorTermList l₂ (s - p.1 - p.2)) :=
      (Finset.sum_sigma (Finset.range (s + 1)) (fun i => Finset.range (s - i + 1))
        (fun p => ((Nat.factorial p.1 : ℂ)⁻¹ • A ^ p.1) *
          (taylorTermList rest p.2 * taylorTermList l₂ (s - p.1 - p.2)))).symm
    have hR :
        (∑ k ∈ Finset.range (s + 1),
          ∑ i ∈ Finset.range (k + 1),
            ((Nat.factorial i : ℂ)⁻¹ • A ^ i) *
              (taylorTermList rest (k - i) * taylorTermList l₂ (s - k))) =
        ∑ q ∈ (Finset.range (s + 1)).sigma (fun k => Finset.range (k + 1)),
          ((Nat.factorial q.2 : ℂ)⁻¹ • A ^ q.2) *
            (taylorTermList rest (q.1 - q.2) * taylorTermList l₂ (s - q.1)) :=
      (Finset.sum_sigma (Finset.range (s + 1)) (fun k => Finset.range (k + 1))
        (fun q => ((Nat.factorial q.2 : ℂ)⁻¹ • A ^ q.2) *
          (taylorTermList rest (q.1 - q.2) * taylorTermList l₂ (s - q.1)))).symm
    rw [hL, hR]
    refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      have hfst : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst h
      have hsnd : a₁ = a₂ := eq_of_heq (Sigma.mk.inj h).2
      subst hsnd
      have hb : b₁ = b₂ := by omega
      subst hb
      rfl
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq
      refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
        omega
      · exact Sigma.ext (Nat.add_sub_of_le hq.2) (heq_of_eq rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp
      have h1 : p.1 + p.2 - p.1 = p.2 := Nat.add_sub_cancel_left p.1 p.2
      have h2 : s - (p.1 + p.2) = s - p.1 - p.2 := (Nat.sub_sub s p.1 p.2).symm
      rw [h1, h2]

/-- Scaling all factors by `c` scales the `s`th Taylor term by `c ^ s`. -/
theorem taylorTermList_map_smul (c : ℂ) (factors : List (Matrix d d ℂ)) (s : ℕ) :
    taylorTermList (factors.map (c • ·)) s = c ^ s • taylorTermList factors s := by
  induction factors generalizing s with
  | nil =>
    cases s with
    | zero => simp [taylorTermList]
    | succ s => simp [taylorTermList]
  | cons A rest ih =>
    simp only [List.map_cons, taylorTermList, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih (s - i), smul_pow, smul_comm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
      Nat.add_sub_of_le his]

/-- Second-order symmetry identity:
`taylorTermList factors 2 + taylorTermList factors.reverse 2 = factors.sum ^ 2`. -/
theorem taylorTermList_two_add_reverse (factors : List (Matrix d d ℂ)) :
    taylorTermList factors 2 + taylorTermList factors.reverse 2 = factors.sum ^ 2 := by
  induction factors with
  | nil => simp [taylorTermList]
  | cons A rest ih =>
    have hL : taylorTermList (A :: rest) 2 =
        ((2 : ℂ)⁻¹ • A ^ 2) + A * rest.sum + taylorTermList rest 2 := by
      simp only [taylorTermList, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add]
      norm_num [Nat.factorial]
      rw [taylorTermList_zero, taylorTermList_one, Matrix.mul_one]
      abel
    have hR : taylorTermList (A :: rest).reverse 2 =
        taylorTermList rest.reverse 2 + rest.sum * A + ((2 : ℂ)⁻¹ • A ^ 2) := by
      rw [List.reverse_cons, taylorTermList_append]
      have hsingle : ∀ k : ℕ, taylorTermList [A] k = (Nat.factorial k : ℂ)⁻¹ • A ^ k := by
        intro k
        simp only [taylorTermList]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i hi hne
          have hsub : k - i ≠ 0 := by
            have := Finset.mem_range.mp hi
            omega
          simp [hsub]
        · intro hk
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hsingle]
      norm_num [Nat.factorial]
      rw [taylorTermList_zero, taylorTermList_one, List.sum_reverse, Matrix.one_mul]
      abel
    rw [hL, hR, List.sum_cons]
    have hhalf : ((2 : ℂ)⁻¹ • A ^ 2) + ((2 : ℂ)⁻¹ • A ^ 2) = A ^ 2 := by
      rw [← add_smul]
      norm_num
    calc
      ((2 : ℂ)⁻¹ • A ^ 2 + A * rest.sum + taylorTermList rest 2) +
          (taylorTermList rest.reverse 2 + rest.sum * A + (2 : ℂ)⁻¹ • A ^ 2)
          = ((2 : ℂ)⁻¹ • A ^ 2 + (2 : ℂ)⁻¹ • A ^ 2) + A * rest.sum + rest.sum * A +
              (taylorTermList rest 2 + taylorTermList rest.reverse 2) := by abel
      _ = A ^ 2 + A * rest.sum + rest.sum * A + rest.sum ^ 2 := by rw [hhalf, ih]
      _ = (A + rest.sum) ^ 2 := by
            rw [sq, sq, sq, add_mul, mul_add, mul_add]
            abel

/-! ### Helper for tail norm bounds on series differences -/

/-- If two matrices have absolutely summable series `f` and `g` agreeing on all indices `s < κ`,
and `‖f (κ + n) - g (κ + n)‖ ≤ M n` for all `n` with `M` summable, then `‖A - B‖ ≤ ∑' n, M n`. -/
theorem norm_sub_le_tsum_tail {A B : Matrix d d ℂ} {f g : ℕ → Matrix d d ℂ}
    (hf : HasSum f A) (hg : HasSum g B)
    (hf_norm : Summable fun s => ‖f s‖) (hg_norm : Summable fun s => ‖g s‖)
    {κ : ℕ} (hmatch : ∀ s < κ, f s = g s)
    {M : ℕ → ℝ} (hM_sum : Summable M)
    (hbound : ∀ n : ℕ, ‖f (κ + n) - g (κ + n)‖ ≤ M n) :
    ‖A - B‖ ≤ ∑' n : ℕ, M n := by
  have hdiff : HasSum (fun s => f s - g s) (A - B) := hf.sub hg
  have hshift_eq : (∑' s : ℕ, (f s - g s)) = ∑' n : ℕ, (f (κ + n) - g (κ + n)) :=
    tsum_eq_tsum_add_of_eq_zero_of_lt fun s hs => by rw [hmatch s hs, sub_self]
  have hnorm_diff : Summable (fun n : ℕ => ‖f (κ + n) - g (κ + n)‖) := by
    have h0 : Summable (fun s : ℕ => ‖f s‖ + ‖g s‖) := hf_norm.add hg_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
      (h0.comp_injective (add_right_injective κ))
  rw [← hdiff.tsum_eq, hshift_eq]
  exact (norm_tsum_le_tsum_norm hnorm_diff).trans (hnorm_diff.tsum_le_tsum hbound hM_sum)

/-! ### Theorem 1: Randomized first-order error bound (`thm:frst`) -/

/-- `HasSum` for `idealEvolution` derived directly via `hasSum_taylorTermList`. -/
private theorem hasSum_idealEvolution_aux {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    HasSum (fun s : ℕ => (Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s)
      (idealEvolution H lam) := by
  have hsingle : ∀ s : ℕ,
      taylorTermList [lam • ∑ j : Fin L, H j] s =
        (Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s := by
    intro s
    simp only [taylorTermList]
    rw [Finset.sum_eq_single s]
    · simp
    · intro i hi hne
      have hsub : s - i ≠ 0 := by
        have := Finset.mem_range.mp hi
        omega
      simp [hsub]
    · intro hs
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hs
  have h0 := hasSum_taylorTermList [lam • ∑ j : Fin L, H j]
  rw [List.map_singleton, List.prod_singleton] at h0
  exact h0.congr_fun fun s => (hsingle s).symm

/-- Spectral-norm error bound for the deterministic first-order product formula `S₁(λ)`. -/
theorem norm_firstOrderFormula_sub_idealEvolution_le {L : ℕ}
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    ‖firstOrderFormula H lam - idealEvolution H lam‖ ≤
      (maxOpNorm H * ‖lam‖ * (L : ℝ)) ^ 2 * Real.exp (maxOpNorm H * ‖lam‖ * (L : ℝ)) := by
  let l : List (Matrix d d ℂ) := (List.finRange L).map fun j => lam • H j
  have hS : firstOrderFormula H lam = (l.map NormedSpace.exp).prod := by
    simp [firstOrderFormula, l, List.map_map, Function.comp_def]
  have hf : HasSum (taylorTermList l) (firstOrderFormula H lam) := by
    rw [hS]; exact hasSum_taylorTermList l
  have hV := hasSum_idealEvolution_aux H lam
  let r : ℝ := maxOpNorm H * ‖lam‖ * (L : ℝ)
  have hr0 : 0 ≤ r :=
    mul_nonneg (mul_nonneg (maxOpNorm_nonneg H) (norm_nonneg lam)) (Nat.cast_nonneg L)
  have hl_sum : (l.map fun A => ‖A‖).sum ≤ r := by
    have h1 : (l.map fun A => ‖A‖).sum = ∑ j : Fin L, ‖lam • H j‖ := by
      simp [l, List.map_map, Function.comp_def, Fin.sum_univ_def]
    rw [h1]
    calc
      ∑ j : Fin L, ‖lam • H j‖ = ∑ j : Fin L, ‖lam‖ * ‖H j‖ := by
        refine Finset.sum_congr rfl fun j _ => norm_smul lam (H j)
      _ ≤ ∑ _j : Fin L, ‖lam‖ * maxOpNorm H :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_le_maxOpNorm H j) (norm_nonneg _)
      _ = r := by simp [r]; ring
  have hHsum : ‖lam • ∑ j : Fin L, H j‖ ≤ r := by
    rw [norm_smul]
    calc
      ‖lam‖ * ‖∑ j : Fin L, H j‖ ≤ ‖lam‖ * (maxOpNorm H * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_maxOpNorm_mul H) (norm_nonneg _)
      _ = r := by simp [r]; ring
  have hV_term : ∀ s : ℕ,
      ‖(Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s‖ ≤ r ^ s / (Nat.factorial s : ℝ) := by
    intro s
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases s with
    | zero => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
    | succ s =>
      exact (norm_pow_le' _ (Nat.succ_pos s)).trans (pow_le_pow_left₀ (norm_nonneg _) hHsum _)
  have hV_norm : Summable fun s : ℕ => ‖(Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hV_term
      (NormedSpace.expSeries_div_summable r)
  have hmatch : ∀ s < 2,
      taylorTermList l s = (Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s := by
    intro s hs
    interval_cases s
    · simp [taylorTermList_zero]
    · rw [taylorTermList_one]
      have hls : l.sum = lam • ∑ j : Fin L, H j := by
        rw [Finset.smul_sum]
        simp [l, Fin.sum_univ_def]
      simp [hls]
  have hM_sum : Summable fun n : ℕ => 2 * (r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ)) :=
    ((NormedSpace.expSeries_div_summable r).comp_injective
      (add_right_injective 2)).mul_left 2
  have hbound : ∀ n : ℕ,
      ‖taylorTermList l (2 + n) -
        (Nat.factorial (2 + n) : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ (2 + n)‖ ≤
        2 * (r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ)) := by
    intro n
    have h1 : ‖taylorTermList l (2 + n)‖ ≤ r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ) :=
      (norm_taylorTermList_le l (2 + n)).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact norm_nonneg B) hl_sum _)
          (by positivity))
    have h2 := hV_term (2 + n)
    calc
      ‖taylorTermList l (2 + n) -
          (Nat.factorial (2 + n) : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ (2 + n)‖
          ≤ ‖taylorTermList l (2 + n)‖ +
              ‖(Nat.factorial (2 + n) : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ (2 + n)‖ :=
            norm_sub_le _ _
      _ ≤ r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ) +
            r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ) := add_le_add h1 h2
      _ = 2 * (r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ)) := (two_mul _).symm
  calc
    ‖firstOrderFormula H lam - idealEvolution H lam‖
        ≤ ∑' n : ℕ, 2 * (r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ)) :=
          norm_sub_le_tsum_tail hf hV (summable_norm_taylorTermList l) hV_norm hmatch hM_sum hbound
    _ = 2 * ∑' n : ℕ, r ^ (2 + n) / (Nat.factorial (2 + n) : ℝ) := tsum_mul_left
    _ ≤ 2 * (r ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp r) :=
          mul_le_mul_of_nonneg_left (real_exp_tail_bound hr0 2) (by norm_num)
    _ = r ^ 2 * Real.exp r := by
          have : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [this]
          ring

/-- Spectral-norm error bound for the reversed first-order product formula `S₁ʳᵉᵛ(λ)`. -/
theorem norm_firstOrderRevFormula_sub_idealEvolution_le {L : ℕ}
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    ‖firstOrderRevFormula H lam - idealEvolution H lam‖ ≤
      (maxOpNorm H * ‖lam‖ * (L : ℝ)) ^ 2 * Real.exp (maxOpNorm H * ‖lam‖ * (L : ℝ)) := by
  let Hrev : Fin L → Matrix d d ℂ := fun j => H j.rev
  have hSrev : firstOrderRevFormula H lam = firstOrderFormula Hrev lam := by
    simp only [firstOrderRevFormula, firstOrderFormula, Hrev, reverse_finRange, List.map_map]
    rfl
  have hVrev : idealEvolution Hrev lam = idealEvolution H lam := by
    simp only [idealEvolution, Hrev]
    congr 2
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  have hmax : maxOpNorm Hrev = maxOpNorm H := by
    simp only [maxOpNorm]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j _ =>
        Finset.le_sup (f := fun i : Fin L => ‖H i‖₊) (Finset.mem_univ j.rev)
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i : Fin L => ‖Hrev i‖₊) (Finset.mem_univ j.rev)
      simpa [Hrev] using this
  rw [hSrev, ← hVrev, ← hmax]
  exact norm_firstOrderFormula_sub_idealEvolution_le Hrev lam

/-- Spectral-norm error bound for the average `(S₁(λ) + S₁ʳᵉᵛ(λ)) / 2`. -/
theorem norm_avg_firstOrder_sub_idealEvolution_le {L : ℕ}
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    ‖((2 : ℂ)⁻¹ • firstOrderFormula H lam + (2 : ℂ)⁻¹ • firstOrderRevFormula H lam) -
        idealEvolution H lam‖ ≤
      (maxOpNorm H * ‖lam‖ * (L : ℝ)) ^ 3 / 3 * Real.exp (maxOpNorm H * ‖lam‖ * (L : ℝ)) := by
  let l : List (Matrix d d ℂ) := (List.finRange L).map fun j => lam • H j
  have hS₁ : firstOrderFormula H lam = (l.map NormedSpace.exp).prod := by
    simp [firstOrderFormula, l, List.map_map, Function.comp_def]
  have hS₂ : firstOrderRevFormula H lam = (l.reverse.map NormedSpace.exp).prod := by
    simp [firstOrderRevFormula, l, List.map_reverse, List.map_map, Function.comp_def]
  have hf₁ : HasSum (taylorTermList l) (firstOrderFormula H lam) := by
    rw [hS₁]; exact hasSum_taylorTermList l
  have hf₂ : HasSum (taylorTermList l.reverse) (firstOrderRevFormula H lam) := by
    rw [hS₂]; exact hasSum_taylorTermList l.reverse
  let f : ℕ → Matrix d d ℂ := fun s =>
    (2 : ℂ)⁻¹ • taylorTermList l s + (2 : ℂ)⁻¹ • taylorTermList l.reverse s
  have hf : HasSum f ((2 : ℂ)⁻¹ • firstOrderFormula H lam +
      (2 : ℂ)⁻¹ • firstOrderRevFormula H lam) :=
    (hf₁.const_smul (2 : ℂ)⁻¹).add (hf₂.const_smul (2 : ℂ)⁻¹)
  have hV := hasSum_idealEvolution_aux H lam
  let r : ℝ := maxOpNorm H * ‖lam‖ * (L : ℝ)
  have hr0 : 0 ≤ r :=
    mul_nonneg (mul_nonneg (maxOpNorm_nonneg H) (norm_nonneg lam)) (Nat.cast_nonneg L)
  have hl_sum : (l.map fun A => ‖A‖).sum ≤ r := by
    have h1 : (l.map fun A => ‖A‖).sum = ∑ j : Fin L, ‖lam • H j‖ := by
      simp [l, List.map_map, Function.comp_def, Fin.sum_univ_def]
    rw [h1]
    calc
      ∑ j : Fin L, ‖lam • H j‖ = ∑ j : Fin L, ‖lam‖ * ‖H j‖ := by
        refine Finset.sum_congr rfl fun j _ => norm_smul lam (H j)
      _ ≤ ∑ _j : Fin L, ‖lam‖ * maxOpNorm H :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_le_maxOpNorm H j) (norm_nonneg _)
      _ = r := by simp [r]; ring
  have hlrev_sum : (l.reverse.map fun A => ‖A‖).sum ≤ r := by
    rw [List.map_reverse, List.sum_reverse]
    exact hl_sum
  have hHsum : ‖lam • ∑ j : Fin L, H j‖ ≤ r := by
    rw [norm_smul]
    calc
      ‖lam‖ * ‖∑ j : Fin L, H j‖ ≤ ‖lam‖ * (maxOpNorm H * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_maxOpNorm_mul H) (norm_nonneg _)
      _ = r := by simp [r]; ring
  have hV_term : ∀ s : ℕ,
      ‖(Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s‖ ≤ r ^ s / (Nat.factorial s : ℝ) := by
    intro s
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases s with
    | zero => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
    | succ s =>
      exact (norm_pow_le' _ (Nat.succ_pos s)).trans (pow_le_pow_left₀ (norm_nonneg _) hHsum _)
  have hf_term : ∀ s : ℕ, ‖f s‖ ≤ r ^ s / (Nat.factorial s : ℝ) := by
    intro s
    have h1 : ‖taylorTermList l s‖ ≤ r ^ s / (Nat.factorial s : ℝ) :=
      (norm_taylorTermList_le l s).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact norm_nonneg B) hl_sum _)
          (by positivity))
    have h2 : ‖taylorTermList l.reverse s‖ ≤ r ^ s / (Nat.factorial s : ℝ) :=
      (norm_taylorTermList_le l.reverse s).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact norm_nonneg B) hlrev_sum _)
          (by positivity))
    calc
      ‖f s‖ ≤ ‖(2 : ℂ)⁻¹ • taylorTermList l s‖ + ‖(2 : ℂ)⁻¹ • taylorTermList l.reverse s‖ :=
        norm_add_le _ _
      _ = (2 : ℝ)⁻¹ * ‖taylorTermList l s‖ + (2 : ℝ)⁻¹ * ‖taylorTermList l.reverse s‖ := by
        simp [norm_smul]
      _ ≤ (2 : ℝ)⁻¹ * (r ^ s / (Nat.factorial s : ℝ)) +
            (2 : ℝ)⁻¹ * (r ^ s / (Nat.factorial s : ℝ)) := by linarith
      _ = r ^ s / (Nat.factorial s : ℝ) := by ring
  have hf_norm : Summable fun s => ‖f s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf_term
      (NormedSpace.expSeries_div_summable r)
  have hV_norm : Summable fun s => ‖(Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hV_term
      (NormedSpace.expSeries_div_summable r)
  have hls : l.sum = lam • ∑ j : Fin L, H j := by
    rw [Finset.smul_sum]
    simp [l, Fin.sum_univ_def]
  have hmatch : ∀ s < 3, f s = (Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s := by
    intro s hs
    interval_cases s
    · simp only [f, taylorTermList_zero, ← add_smul, Nat.factorial_zero, Nat.cast_one, inv_one,
        pow_zero, one_smul]
      norm_num
    · simp only [f, taylorTermList_one, List.sum_reverse, hls, ← add_smul, Nat.factorial_one,
        Nat.cast_one, inv_one, pow_one, one_smul]
      norm_num
    · simp only [f, ← smul_add, taylorTermList_two_add_reverse, hls]
      norm_num [Nat.factorial]
  have hM_sum : Summable fun n : ℕ => 2 * (r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ)) :=
    ((NormedSpace.expSeries_div_summable r).comp_injective
      (add_right_injective 3)).mul_left 2
  have hbound : ∀ n : ℕ,
      ‖f (3 + n) - (Nat.factorial (3 + n) : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ (3 + n)‖ ≤
        2 * (r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ)) := by
    intro n
    calc
      ‖f (3 + n) - (Nat.factorial (3 + n) : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ (3 + n)‖
          ≤ ‖f (3 + n)‖ +
              ‖(Nat.factorial (3 + n) : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ (3 + n)‖ :=
            norm_sub_le _ _
      _ ≤ r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ) +
            r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ) :=
          add_le_add (hf_term (3 + n)) (hV_term (3 + n))
      _ = 2 * (r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ)) := (two_mul _).symm
  calc
    ‖((2 : ℂ)⁻¹ • firstOrderFormula H lam + (2 : ℂ)⁻¹ • firstOrderRevFormula H lam) -
        idealEvolution H lam‖
        ≤ ∑' n : ℕ, 2 * (r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ)) :=
          norm_sub_le_tsum_tail hf hV hf_norm hV_norm hmatch hM_sum hbound
    _ = 2 * ∑' n : ℕ, r ^ (3 + n) / (Nat.factorial (3 + n) : ℝ) := tsum_mul_left
    _ ≤ 2 * (r ^ 3 / (Nat.factorial 3 : ℝ) * Real.exp r) :=
          mul_le_mul_of_nonneg_left (real_exp_tail_bound hr0 3) (by norm_num)
    _ = r ^ 3 / 3 * Real.exp r := by
          have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          rw [this]
          ring

/-- **Theorem 1 (Randomized first-order error bound, `thm:frst`)** of Childs–Ostrander–Su
(`arXiv:1805.08385`): for Hermitian matrices `{H_j}_{j=1}^L`, `t ∈ ℝ`, and positive integer `r`,
the `r`-segment randomized first-order product formula satisfies
`‖𝒱(-it) - (1/2^r) (𝒮₁(-it/r) + 𝒮₁ʳᵉᵛ(-it/r))^r‖_◇ ≤ (Λ|t|L)^4 / r^3 * exp(2 Λ|t|L/r) +
2 (Λ|t|L)^3 / (3 r^2) * exp(Λ|t|L/r)`. -/
theorem randomized_first_order_error_bound {L r : ℕ} (hr : 0 < r)
    {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
      (((2 : ℂ) ^ r)⁻¹ •
        ((unitaryChannel (firstOrderFormula H (-Complex.I * (t : ℂ) / (r : ℂ))) +
          unitaryChannel (firstOrderRevFormula H (-Complex.I * (t : ℂ) / (r : ℂ)))) ^ r))) ≤
      (maxOpNorm H * |t| * (L : ℝ)) ^ 4 / (r : ℝ) ^ 3 *
        Real.exp (2 * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) +
      2 * (maxOpNorm H * |t| * (L : ℝ)) ^ 3 / (3 * (r : ℝ) ^ 2) *
        Real.exp (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ)) := by
  let lam : ℂ := -Complex.I * (t : ℂ) / (r : ℂ)
  have hlam_eq : lam = -Complex.I * ((t / (r : ℝ) : ℝ) : ℂ) := by
    simp only [lam]
    push_cast
    ring
  have hlam_norm : ‖lam‖ = |t| / (r : ℝ) := by
    rw [hlam_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, Nat.abs_cast]
  let U : Fin 2 → Matrix d d ℂ := ![firstOrderFormula H lam, firstOrderRevFormula H lam]
  let p : Fin 2 → ℝ := fun _ => (2 : ℝ)⁻¹
  let ℰ₁ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
    ∑ j : Fin 2, (p j : ℂ) • unitaryChannel (U j)
  let 𝒱₁ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := unitaryChannel (idealEvolution H lam)
  have hℰ₁_eq : ℰ₁ = (2 : ℂ)⁻¹ • (unitaryChannel (firstOrderFormula H lam) +
      unitaryChannel (firstOrderRevFormula H lam)) := by
    simp [ℰ₁, U, p, Fin.sum_univ_two, smul_add]
  have hpow_eq :
      ((2 : ℂ) ^ r)⁻¹ •
        ((unitaryChannel (firstOrderFormula H lam) +
          unitaryChannel (firstOrderRevFormula H lam)) ^ r) = ℰ₁ ^ r := by
    rw [hℰ₁_eq, smul_pow, inv_pow]
  have h𝒱pow : 𝒱₁ ^ r = unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) :=
    unitaryChannel_idealEvolution_pow H (-Complex.I * (t : ℂ)) hr
  have hV_unit : idealEvolution H lam ∈ Matrix.unitaryGroup d ℂ := by
    rw [hlam_eq]
    exact idealEvolution_mem_unitaryGroup hH (t / (r : ℝ))
  have hU_unit : ∀ j ∈ (Finset.univ : Finset (Fin 2)), U j ∈ Matrix.unitaryGroup d ℂ := by
    intro j _
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, U, Matrix.cons_val_zero]
      rw [hlam_eq]; exact firstOrderFormula_mem_unitaryGroup hH (t / (r : ℝ))
    · simp only [Fin.mk_one, Fin.isValue, U, Matrix.cons_val_one]
      rw [hlam_eq]; exact firstOrderRevFormula_mem_unitaryGroup hH (t / (r : ℝ))
  have hp : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ p j := fun _ _ => by norm_num [p]
  have hpsum : ∑ j ∈ (Finset.univ : Finset (Fin 2)), p j = 1 := by
    norm_num [p, Fin.sum_univ_two]
  let x : ℝ := maxOpNorm H * ‖lam‖ * (L : ℝ)
  have hx_eq : x = maxOpNorm H * |t| * (L : ℝ) / (r : ℝ) := by
    simp only [x, hlam_norm]
    ring
  let a : ℝ := x ^ 2 * Real.exp x
  let b : ℝ := x ^ 3 / 3 * Real.exp x
  have ha : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ‖U j - idealEvolution H lam‖ ≤ a := by
    intro j _
    fin_cases j
    · exact norm_firstOrderFormula_sub_idealEvolution_le H lam
    · exact norm_firstOrderRevFormula_sub_idealEvolution_le H lam
  have hb : ‖(∑ j ∈ (Finset.univ : Finset (Fin 2)), (p j : ℂ) • U j) -
      idealEvolution H lam‖ ≤ b := by
    simpa [U, p, Fin.sum_univ_two] using norm_avg_firstOrder_sub_idealEvolution_le H lam
  have hmix : diamondNorm (ℰ₁ - 𝒱₁) ≤ a ^ 2 + 2 * b :=
    mixing_lemma hV_unit hp hpsum ha hb
  have hℰ₁_le : diamondNorm ℰ₁ ≤ 1 :=
    diamondNorm_convexComb_unitaryChannel_le_one hU_unit hp hpsum
  have h𝒱₁_le : diamondNorm 𝒱₁ ≤ 1 := diamondNorm_unitaryChannel_le_one hV_unit
  rw [hpow_eq, ← h𝒱pow, diamondNorm_sub_comm]
  calc
    diamondNorm (ℰ₁ ^ r - 𝒱₁ ^ r)
        ≤ (r : ℝ) * diamondNorm (ℰ₁ - 𝒱₁) := diamondNorm_pow_sub_pow_le hℰ₁_le h𝒱₁_le r
    _ ≤ (r : ℝ) * (a ^ 2 + 2 * b) := mul_le_mul_of_nonneg_left hmix (Nat.cast_nonneg r)
    _ = (maxOpNorm H * |t| * (L : ℝ)) ^ 4 / (r : ℝ) ^ 3 *
          Real.exp (2 * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) +
        2 * (maxOpNorm H * |t| * (L : ℝ)) ^ 3 / (3 * (r : ℝ) ^ 2) *
          Real.exp (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ)) := by
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
        have hexp2 : Real.exp (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ)) ^ 2 =
            Real.exp (2 * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) := by
          rw [sq, ← Real.exp_add, two_mul]
        simp only [a, b, mul_pow, hx_eq, hexp2]
        field_simp

end MatrixProducts

end Papers.arxiv_1805_08385

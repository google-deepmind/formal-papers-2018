module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_02867.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of the Hammerstein Integral Equation to the 2-Dimensional Operator $V_{k,n}$

Proof of Proposition 3.2 (Eq. (3.2)) of Golibjon Botirov and Benedikt Jahnel,
*Phase transitions for a model with uncountable spin space on the Cayley tree: the general case*
(`arXiv:1803.02867v1`): exact evaluation of the odd-root moment integrals Eq. (4.3) and Eq. (4.4),
action of the Hammerstein operator $H_k$ on the 2-dimensional invariant subspace spanned by $1$
and $\sqrt[2n+1]{4(t - \tfrac{1}{2})}$, and the equivalence between continuous solutions of
$H_k \varphi = \varphi$ and fixed points of $V_{k,n}$.

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `ansatzFun`: the affine odd-root function
  $\varphi_{C_1, C_2}(t) = C_1 + C_2 \theta \sqrt[2n+1]{4(t - \tfrac{1}{2})}$ in
  $C([0,1], \mathbb{R})$.
- `integral_oddRoot_pow_even`, `integral_oddRoot_pow_odd`: evaluation of the odd-root moment
  integrals $\int_0^1 (u - \tfrac{1}{2})^{p/(2n+1)}\, du$ for even and odd $p \in \mathbb{N}$.
- `hammersteinOp_ansatzFun`: invariance identity
  $H_k(\varphi_{C_1, C_2}) = \varphi_{V_{k,n}(C_1, C_2)}$.
- `proposition1_hammerstein_iff`: Proposition 3.2 (Eq. (3.2)), characterizing
  all solutions $\varphi \in C([0,1], \mathbb{R})$ of $H_k \varphi = \varphi$ as
  $\varphi_{C_1, C_2}$ with $(C_1, C_2)$ a fixed point of $V_{k,n}$ (together with uniqueness of
  $(C_1, C_2)$ when $\theta \neq 0$).

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (4.3), Eq. (4.4): `integral_oddRoot_pow_odd`, `integral_oddRoot_pow_even`.
- Proposition 3.2, Eq. (3.2), Eq. (4.1), Eq. (4.2), Eq. (4.5):
  `ansatzFun`, `hammersteinOp_ansatzFun`, `proposition1_hammerstein_iff`,
  `ansatzFun_injective_of_ne_zero`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

/-! ### 1. Odd-Root Moment Integrals on $[0, 1]$ -/

section OddRootMoments

/-- Odd-root moment integral for odd powers $p = 2r + 1$:
$\int_0^1 \left(\sqrt[2n+1]{u - \tfrac{1}{2}}\right)^{2r+1}\, du = 0$. -/
theorem integral_oddRoot_pow_odd (n r : ℕ) :
    ∫ u in (0 : ℝ)..1, (oddRoot n (u - 1 / 2)) ^ (2 * r + 1) = 0 := by
  let g : ℝ → ℝ := fun s ↦ (oddRoot n s) ^ (2 * r + 1)
  have hshift :
      (∫ u in (0 : ℝ)..1, g (u - 1 / 2)) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), g s := by
    have h := (intervalIntegral.integral_comp_sub_right (f := g) (a := 0) (b := 1) (1 / 2 : ℝ)).symm
    have ha : (0 : ℝ) - 1 / 2 = -(1 / 2) := by norm_num
    have hb : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [ha, hb] at h
    norm_num
  change (∫ u in (0 : ℝ)..1, g (u - 1 / 2)) = 0
  rw [hshift]
  have hcont : Continuous g := (continuous_oddRoot n).pow (2 * r + 1)
  have hsplit :
      (∫ s in (-1 / 2 : ℝ)..(1 / 2), g s) =
        (∫ s in (-1 / 2 : ℝ)..0, g s) + ∫ s in (0 : ℝ)..(1 / 2), g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hneg :
      (∫ s in (-1 / 2 : ℝ)..0, g s) = -∫ s in (0 : ℝ)..(1 / 2), g s := by
    have hrefl := intervalIntegral.integral_comp_neg (f := g) (a := -1 / 2) (b := 0)
    have ha : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hb : -(0 : ℝ) = 0 := by norm_num
    rw [ha, hb] at hrefl
    have hodd : ∀ s : ℝ, g (-s) = -g s := fun s ↦ by
      simp only [g, oddRoot_neg]
      exact Odd.neg_pow ⟨r, rfl⟩ (oddRoot n s)
    simp_rw [hodd] at hrefl
    rw [intervalIntegral.integral_neg] at hrefl
    linarith
  rw [hsplit, hneg, neg_add_cancel]

/-- Odd-root moment integral for even powers $p = 2r$:
$\int_0^1 \left(\sqrt[2n+1]{u - \tfrac{1}{2}}\right)^{2r}\, du =
\frac{2n + 1}{2n + 1 + 2r} \cdot 2^{-\frac{2r}{2n+1}}$. -/
theorem integral_oddRoot_pow_even (n r : ℕ) :
    ∫ u in (0 : ℝ)..1, (oddRoot n (u - 1 / 2)) ^ (2 * r) =
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (r : ℝ))) *
        (2 : ℝ) ^ (-(2 * (r : ℝ)) / (2 * (n : ℝ) + 1)) := by
  let g : ℝ → ℝ := fun s ↦ (oddRoot n s) ^ (2 * r)
  have hshift :
      (∫ u in (0 : ℝ)..1, g (u - 1 / 2)) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), g s := by
    have h := (intervalIntegral.integral_comp_sub_right (f := g) (a := 0) (b := 1) (1 / 2 : ℝ)).symm
    have ha : (0 : ℝ) - 1 / 2 = -(1 / 2) := by norm_num
    have hb : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [ha, hb] at h
    norm_num
  change (∫ u in (0 : ℝ)..1, g (u - 1 / 2)) = _
  rw [hshift]
  have hcont : Continuous g := (continuous_oddRoot n).pow (2 * r)
  have hsplit :
      (∫ s in (-1 / 2 : ℝ)..(1 / 2), g s) =
        (∫ s in (-1 / 2 : ℝ)..0, g s) + ∫ s in (0 : ℝ)..(1 / 2), g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have heven_int :
      (∫ s in (-1 / 2 : ℝ)..0, g s) = ∫ s in (0 : ℝ)..(1 / 2), g s := by
    have hrefl := intervalIntegral.integral_comp_neg (f := g) (a := -1 / 2) (b := 0)
    have ha : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hb : -(0 : ℝ) = 0 := by norm_num
    rw [ha, hb] at hrefl
    have heven : ∀ s : ℝ, g (-s) = g s := fun s ↦ by
      simp only [g, oddRoot_neg]
      exact Even.neg_pow ⟨r, by ring⟩ (oddRoot n s)
    simp_rw [heven] at hrefl
    exact hrefl
  rw [hsplit, heven_int, ← two_mul]
  let α : ℝ := (2 * (r : ℝ)) / (2 * (n : ℝ) + 1)
  have hα_neg1 : -1 < α := by
    have : 0 ≤ α := by positivity
    linarith
  have hcongr :
      (∫ s in (0 : ℝ)..(1 / 2), g s) = ∫ s in (0 : ℝ)..(1 / 2), s ^ α := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    simp only [g, oddRoot_of_nonneg n hs.1, ← Real.rpow_natCast, ← Real.rpow_mul hs.1, α]
    congr 1
    push_cast
    ring
  rw [hcongr, integral_rpow (Or.inl hα_neg1)]
  have h0 : (0 : ℝ) ^ (α + 1) = 0 := Real.zero_rpow (by linarith)
  rw [h0, sub_zero]
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hden2 : 2 * (n : ℝ) + 1 + 2 * (r : ℝ) ≠ 0 := by positivity
  have hexp :
      ((1 / 2 : ℝ)) ^ (α + 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (r : ℝ)) / (2 * (n : ℝ) + 1)) := by
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hhalf, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    simp only [α]
    field_simp
    ring
  rw [hexp]
  have hcoeff :
      2 * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (r : ℝ)) / (2 * (n : ℝ) + 1)) / (α + 1)) =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (r : ℝ))) *
          (2 : ℝ) ^ (-(2 * (r : ℝ)) / (2 * (n : ℝ) + 1)) := by
    simp only [α]
    field_simp
    ring
  exact hcoeff

end OddRootMoments

/-! ### 2. Affine Odd-Root Ansatz and Action of $H_k$ -/

section HammersteinAnsatz

/-- The affine odd-root function
$\varphi_{C_1, C_2}(t) = C_1 + C_2 \theta \sqrt[2n+1]{4(t - \tfrac{1}{2})}$ on $[0, 1]$. -/
@[expose] noncomputable def ansatzFun (n : ℕ) (θ C₁ C₂ : ℝ) : C(Spin, ℝ) where
  toFun t := C₁ + C₂ * θ * oddRoot n (4 * ((t : ℝ) - 1 / 2))
  continuous_toFun := by
    have h1 : Continuous fun t : Spin ↦ (4 : ℝ) * ((t : ℝ) - 1 / 2) :=
      continuous_const.mul (continuous_subtype_val.sub continuous_const)
    exact continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))

/-- Pointwise evaluation of `ansatzFun`. -/
@[simp, grind =] theorem ansatzFun_apply (n : ℕ) (θ C₁ C₂ : ℝ) (t : Spin) :
    ansatzFun n θ C₁ C₂ t = C₁ + C₂ * θ * oddRoot n (4 * ((t : ℝ) - 1 / 2)) := rfl

/-- When $\theta \neq 0$, the representation $\varphi = \mathrm{ansatzFun}\,n\,\theta\,C_1\,C_2$
uniquely determines $(C_1, C_2) \in \mathbb{R}^2$. -/
theorem ansatzFun_injective_of_ne_zero (n : ℕ) {θ : ℝ} (hθ : θ ≠ 0)
    {C₁ C₂ D₁ D₂ : ℝ} (heq : ansatzFun n θ C₁ C₂ = ansatzFun n θ D₁ D₂) :
    C₁ = D₁ ∧ C₂ = D₂ := by
  have h_half := DFunLike.congr_fun heq ⟨1 / 2, by norm_num⟩
  have h_one := DFunLike.congr_fun heq ⟨1, by norm_num⟩
  simp only [ansatzFun_apply] at h_half h_one
  norm_num at h_half h_one
  refine ⟨h_half, ?_⟩
  have hroot_ne : oddRoot n 2 ≠ 0 := ((oddRoot_pos_iff n 2).mpr (by norm_num)).ne'
  have hmul : C₂ * (θ * oddRoot n 2) = D₂ * (θ * oddRoot n 2) := by linarith
  exact mul_right_cancel₀ (mul_ne_zero hθ hroot_ne) hmul

private lemma sum_range_two_mul_add_one_eq_even_add_odd (m : ℕ) (b : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * m + 1), b i =
      (∑ j ∈ Finset.range (m + 1), b (2 * j)) + ∑ j ∈ Finset.range m, b (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ q ih =>
    have hstep : 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [Finset.sum_range_succ (fun j ↦ b (2 * j)) (q + 1),
        Finset.sum_range_succ (fun j ↦ b (2 * j + 1)) q]
    have e1 : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
    rw [e1]
    ring

/-- Splitting a binomial-weighted sum over $i \in \{0, \dots, k\}$ into even indices $i = 2j$
and odd indices $i = 2j + 1$ for $j \in \{0, \dots, \lfloor k/2 \rfloor\}$. -/
private lemma sum_choose_eq_even_add_odd (k : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * a i =
      (∑ j ∈ Finset.range (k / 2 + 1), (Nat.choose k (2 * j) : ℝ) * a (2 * j)) +
        ∑ j ∈ Finset.range (k / 2 + 1), (Nat.choose k (2 * j + 1) : ℝ) * a (2 * j + 1) := by
  let b : ℕ → ℝ := fun i ↦ (Nat.choose k i : ℝ) * a i
  change ∑ i ∈ Finset.range (k + 1), b i =
    (∑ j ∈ Finset.range (k / 2 + 1), b (2 * j)) + ∑ j ∈ Finset.range (k / 2 + 1), b (2 * j + 1)
  have hb_gt : ∀ i, k < i → b i = 0 := fun i hi ↦ by
    simp [b, Nat.choose_eq_zero_of_lt hi]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) / 2 = m := by omega
    rw [hm, sum_range_two_mul_add_one_eq_even_add_odd]
    conv_rhs => rw [Finset.sum_range_succ (fun j ↦ b (2 * j + 1)) m]
    rw [hb_gt (2 * m + 1) (by omega), add_zero]
  · have hm : (2 * m + 1) / 2 = m := by omega
    have hstep : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hm, hstep]
    have hpad :
        (∑ i ∈ Finset.range (2 * (m + 1)), b i) =
          ∑ i ∈ Finset.range (2 * (m + 1) + 1), b i := by
      rw [Finset.sum_range_succ, hb_gt (2 * (m + 1)) (by omega), add_zero]
    rw [hpad, sum_range_two_mul_add_one_eq_even_add_odd]
    conv_lhs => rw [Finset.sum_range_succ (fun j ↦ b (2 * j)) (m + 1)]
    rw [hb_gt (2 * (m + 1)) (by omega), add_zero]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun u ↦ ∑ j ∈ s, f j u) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext u
      simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Evaluation of $\int_0^1 \varphi_{C_1, C_2}(u)^k\, du$, matching the first coordinate of
$V_{k,n}(C_1, C_2)$. -/
theorem integral_ansatzFun_pow (k n : ℕ) (θ C₁ C₂ : ℝ) :
    ∫ u : Spin, (ansatzFun n θ C₁ C₂ u) ^ k ∂spinPrior = (reducedOp k n θ (C₁, C₂)).1 := by
  simp_rw [ansatzFun_apply]
  rw [integral_spinPrior_eq_intervalIntegral
    (fun u : ℝ ↦ (C₁ + C₂ * θ * oddRoot n (4 * (u - 1 / 2))) ^ k)]
  have hexpand : ∀ u : ℝ,
      (C₁ + C₂ * θ * oddRoot n (4 * (u - 1 / 2))) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) * C₁ ^ (k - i) * (θ * C₂) ^ i *
            (2 : ℝ) ^ ((2 * (i : ℝ)) / (2 * (n : ℝ) + 1))) *
            (oddRoot n (u - 1 / 2)) ^ i := by
    intro u
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h4 : oddRoot n (4 * (u - 1 / 2)) = oddRoot n 4 * oddRoot n (u - 1 / 2) :=
      oddRoot_mul n 4 (u - 1 / 2)
    have h4pow : (oddRoot n 4) ^ i = (2 : ℝ) ^ ((2 * (i : ℝ)) / (2 * (n : ℝ) + 1)) := by
      rw [oddRoot_of_nonneg n (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [h4, mul_pow, mul_pow, mul_pow, h4pow]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul, mul_assoc]
    rw [sum_choose_eq_even_add_odd]
    have hodd_sum :
        (∑ j ∈ Finset.range (k / 2 + 1),
          (Nat.choose k (2 * j + 1) : ℝ) *
            (C₁ ^ (k - (2 * j + 1)) * ((θ * C₂) ^ (2 * j + 1) *
              ((2 : ℝ) ^ ((2 * ((2 * j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
                ∫ u in (0 : ℝ)..1, (oddRoot n (u - 1 / 2)) ^ (2 * j + 1))))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_oddRoot_pow_odd n j, mul_zero, mul_zero, mul_zero, mul_zero]
    rw [hodd_sum, add_zero, reducedOp_fst]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_oddRoot_pow_even n j]
    have h2pow :
        (2 : ℝ) ^ ((2 * ((2 * j : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
          (2 : ℝ) ^ (-(2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) =
            (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    calc (Nat.choose k (2 * j) : ℝ) * (C₁ ^ (k - 2 * j) * ((θ * C₂) ^ (2 * j) *
          ((2 : ℝ) ^ ((2 * ((2 * j : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
            (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
              (2 : ℝ) ^ (-(2 * (j : ℝ)) / (2 * (n : ℝ) + 1))))))
      _ = (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
            ((2 : ℝ) ^ ((2 * ((2 * j : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
              (2 : ℝ) ^ (-(2 * (j : ℝ)) / (2 * (n : ℝ) + 1))) *
            C₁ ^ (k - 2 * j) * (θ * C₂) ^ (2 * j) := by ring
      _ = (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
            (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
            C₁ ^ (k - 2 * j) * (θ * C₂) ^ (2 * j) := by rw [h2pow]
  · intro i _
    exact (continuous_const.mul (((continuous_oddRoot n).comp
      (continuous_id.sub continuous_const)).pow i)).intervalIntegrable _ _

/-- Evaluation of $\int_0^1 \sqrt[2n+1]{u - \tfrac{1}{2}} \varphi_{C_1, C_2}(u)^k\, du$,
matching the second coordinate of $V_{k,n}(C_1, C_2)$. -/
theorem integral_oddRoot_mul_ansatzFun_pow (k n : ℕ) (θ C₁ C₂ : ℝ) :
    ∫ u : Spin, oddRoot n ((u : ℝ) - 1 / 2) * (ansatzFun n θ C₁ C₂ u) ^ k ∂spinPrior =
      (reducedOp k n θ (C₁, C₂)).2 := by
  simp_rw [ansatzFun_apply]
  rw [integral_spinPrior_eq_intervalIntegral
    (fun u : ℝ ↦ oddRoot n (u - 1 / 2) * (C₁ + C₂ * θ * oddRoot n (4 * (u - 1 / 2))) ^ k)]
  have hexpand : ∀ u : ℝ,
      oddRoot n (u - 1 / 2) * (C₁ + C₂ * θ * oddRoot n (4 * (u - 1 / 2))) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) * C₁ ^ (k - i) * (θ * C₂) ^ i *
            (2 : ℝ) ^ ((2 * (i : ℝ)) / (2 * (n : ℝ) + 1))) *
            (oddRoot n (u - 1 / 2)) ^ (i + 1) := by
    intro u
    rw [add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h4 : oddRoot n (4 * (u - 1 / 2)) = oddRoot n 4 * oddRoot n (u - 1 / 2) :=
      oddRoot_mul n 4 (u - 1 / 2)
    have h4pow : (oddRoot n 4) ^ i = (2 : ℝ) ^ ((2 * (i : ℝ)) / (2 * (n : ℝ) + 1)) := by
      rw [oddRoot_of_nonneg n (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [h4, mul_pow, mul_pow, mul_pow, h4pow, pow_succ']
    ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul, mul_assoc]
    rw [sum_choose_eq_even_add_odd]
    have heven_sum :
        (∑ j ∈ Finset.range (k / 2 + 1),
          (Nat.choose k (2 * j) : ℝ) *
            (C₁ ^ (k - 2 * j) * ((θ * C₂) ^ (2 * j) *
              ((2 : ℝ) ^ ((2 * ((2 * j : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
                ∫ u in (0 : ℝ)..1, (oddRoot n (u - 1 / 2)) ^ (2 * j + 1))))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_oddRoot_pow_odd n j, mul_zero, mul_zero, mul_zero, mul_zero]
    rw [heven_sum, zero_add, reducedOp_snd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow_eq : (2 * j + 1) + 1 = 2 * (j + 1) := by omega
    rw [hpow_eq, integral_oddRoot_pow_even n (j + 1)]
    have h2pow :
        (2 : ℝ) ^ ((2 * ((2 * j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
          (2 : ℝ) ^ (-(2 * ((j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) =
            (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    have hden_eq : 2 * (n : ℝ) + 1 + 2 * ((j + 1 : ℕ) : ℝ) =
        2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1 := by
      push_cast
      ring
    rw [hden_eq]
    calc (Nat.choose k (2 * j + 1) : ℝ) * (C₁ ^ (k - (2 * j + 1)) * ((θ * C₂) ^ (2 * j + 1) *
          ((2 : ℝ) ^ ((2 * ((2 * j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
            (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ (-(2 * ((j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1))))))
      _ = (Nat.choose k (2 * j + 1) : ℝ) *
            ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
            ((2 : ℝ) ^ ((2 * ((2 * j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) *
              (2 : ℝ) ^ (-(2 * ((j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1))) *
            C₁ ^ (k - (2 * j + 1)) * (θ * C₂) ^ (2 * j + 1) := by ring
      _ = (Nat.choose k (2 * j + 1) : ℝ) *
            ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
            (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
            C₁ ^ (k - (2 * j + 1)) * (θ * C₂) ^ (2 * j + 1) := by rw [h2pow]
  · intro i _
    exact (continuous_const.mul (((continuous_oddRoot n).comp
      (continuous_id.sub continuous_const)).pow (i + 1))).intervalIntegrable _ _

/-- Zeroth odd-root moment $C_1(f) = \int_0^1 f(u)^k\, du$ of $f \in C([0,1], \mathbb{R})$. -/
noncomputable def momentZero (k : ℕ) (f : C(Spin, ℝ)) : ℝ :=
  ∫ u : Spin, (f u) ^ k ∂spinPrior

/-- First odd-root moment $C_2(f) = \int_0^1 \sqrt[2n+1]{u - \tfrac{1}{2}}\, f(u)^k\, du$ of
$f \in C([0,1], \mathbb{R})$. -/
noncomputable def momentOne (k n : ℕ) (f : C(Spin, ℝ)) : ℝ :=
  ∫ u : Spin, oddRoot n ((u : ℝ) - 1 / 2) * (f u) ^ k ∂spinPrior

/-- For every $f \in C([0,1], \mathbb{R})$, the image $H_k f$ lies in the 2-dimensional affine
odd-root subspace with coordinates $(C_1(f), C_2(f))$:
$$(H_k f)(t) = C_1(f) + C_2(f)\theta \sqrt[2n+1]{4(t - \tfrac{1}{2})}.$$ -/
theorem hammersteinOp_eq_ansatzFun (k n : ℕ) (θ : ℝ) (f : C(Spin, ℝ)) :
    hammersteinOp k n θ f = ansatzFun n θ (momentZero k f) (momentOne k n f) := by
  ext t
  rw [hammersteinOp_apply, ansatzFun_apply, momentZero, momentOne]
  have hint_const : Integrable (fun u : Spin ↦ (f u) ^ k) spinPrior :=
    (f.continuous.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_odd : Integrable
      (fun u : Spin ↦ oddRoot n ((u : ℝ) - 1 / 2) * (f u) ^ k) spinPrior := by
    have hcont : Continuous fun u : Spin ↦
        oddRoot n ((u : ℝ) - 1 / 2) * (f u) ^ k :=
      ((continuous_oddRoot n).comp (continuous_subtype_val.sub continuous_const)).mul
        (f.continuous.pow k)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ u : Spin,
      hammersteinKernel n θ t.1 u.1 * (f u) ^ k =
        (f u) ^ k +
          (θ * oddRoot n (4 * ((t : ℝ) - 1 / 2))) *
            (oddRoot n ((u : ℝ) - 1 / 2) * (f u) ^ k) := by
    intro u
    rw [hammersteinKernel_def]
    have hmul4 :
        4 * ((t : ℝ) - 1 / 2) * ((u : ℝ) - 1 / 2) =
          (4 * ((t : ℝ) - 1 / 2)) * ((u : ℝ) - 1 / 2) := by ring
    rw [hmul4, oddRoot_mul]
    ring
  simp_rw [hpoint]
  rw [integral_add hint_const (hint_odd.const_mul _), integral_const_mul]
  ring

/-- Invariance of the 2-dimensional affine odd-root subspace under $H_k$:
$$H_k(\varphi_{C_1, C_2}) = \varphi_{V_{k,n}(C_1, C_2)}.$$ -/
theorem hammersteinOp_ansatzFun (k n : ℕ) (θ C₁ C₂ : ℝ) :
    hammersteinOp k n θ (ansatzFun n θ C₁ C₂) =
      ansatzFun n θ (reducedOp k n θ (C₁, C₂)).1 (reducedOp k n θ (C₁, C₂)).2 := by
  rw [hammersteinOp_eq_ansatzFun, momentZero, momentOne, integral_ansatzFun_pow,
    integral_oddRoot_mul_ansatzFun_pow]

/-- **Hammerstein–2D reduction**: A continuous function
$\varphi \in C([0,1], \mathbb{R})$ is a solution of the Hammerstein integral equation
$H_k \varphi = \varphi$ if and only if
$\varphi(t) = C_1 + C_2 \theta \sqrt[2n+1]{4(t - \tfrac{1}{2})}$ for some fixed point
$(C_1, C_2) \in \mathbb{R}^2$ of the 2-dimensional operator $V_{k,n}$. -/
theorem proposition1_hammerstein_iff (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ)) :
    hammersteinOp k n θ φ = φ ↔
      ∃ p : ℝ × ℝ, reducedOp k n θ p = p ∧ φ = ansatzFun n θ p.1 p.2 := by
  constructor
  · intro hfix
    have hform : φ = ansatzFun n θ (momentZero k φ) (momentOne k n φ) :=
      hfix.symm.trans (hammersteinOp_eq_ansatzFun k n θ φ)
    refine ⟨(momentZero k φ, momentOne k n φ), ?_, hform⟩
    have hm0 : momentZero k φ = (reducedOp k n θ (momentZero k φ, momentOne k n φ)).1 := by
      conv_lhs => rw [hform]
      exact integral_ansatzFun_pow k n θ (momentZero k φ) (momentOne k n φ)
    have hm1 : momentOne k n φ = (reducedOp k n θ (momentZero k φ, momentOne k n φ)).2 := by
      conv_lhs => rw [hform]
      exact integral_oddRoot_mul_ansatzFun_pow k n θ (momentZero k φ) (momentOne k n φ)
    exact Prod.ext hm0.symm hm1.symm
  · rintro ⟨⟨C₁, C₂⟩, hp, rfl⟩
    rw [hammersteinOp_ansatzFun, hp]

end HammersteinAnsatz

end Papers.arxiv_1803_02867

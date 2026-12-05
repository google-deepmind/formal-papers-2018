module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CircleSumset
public import Papers.arxiv_1811_06510.TwoCubeRates

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Section 4.3 Cosine-Moment and Raikov–Kemperman Torus Claim

This module formalizes the Section 4.3 sublevel measure claim (lines 1837–1842 and 1958–2029)
from Rao and Yehudayoff, *"Anti-concentration in most directions"* (`arXiv:1811.06510v2`,
`CC BY 4.0`):

1. **Continuous torus extension (`circleSinSum`)**: lifts
   `D(θ) = ∑ j ∈ G, sin^2(2 π d_j θ)` continuously to `UnitAddCircle` via
   `(1 - (fourier (2 * d_j) θ).re) / 2`, proves subadditivity `D(∑ θ_i) ≤ m ∑ D(θ_i)`, and
   computes `E_θ[D(θ)] = |G| / 2` when `d_j ≠ 0` on `G`.
2. **Cosine moment and Markov bound (`integral_sub_two_mul_circleSinSum_pow_le`,
   `haarAddCircle_circleSinSum_le_quarter`)**: expands `(|G| - 2 D(θ))^{2ℓ}` via Fourier characters
   on `UnitAddCircle` to get `E_θ[(|G| - 2 D(θ))^{2ℓ}] ≤ 2^{-2ℓ} r_ℓ(A)`, yielding
   `Pr_θ[D(θ) ≤ λ n / 4] ≤ r_ℓ(A) / (λ n)^{2ℓ}`.
3. **Sublevel bound (`haarAddCircle_circleSinSum_lt_le`)**: applies
   `AddCircle.haarAddCircle_real_iterAdd_ge_of_ne_univ` to `{θ : UnitAddCircle | D(θ) ≤ ρ}` to
   prove `Pr_θ[D(θ) < ρ] ≤ 4 r_ℓ(A) / ((λ n)^{2ℓ} * √(λ n)) * √ρ` for all `0 ≤ ρ ≤ λ n / 4`.

## Main declarations

* `Papers.arxiv_1811_06510.circleSinSum`:
  continuous torus function representing `D(θ) = ∑ j ∈ G, sin^2(2 π d_j θ)` on `UnitAddCircle`.
* `Papers.arxiv_1811_06510.haarAddCircle_circleSinSum_lt_le`:
  Section 4.3 `Claim` upper bound on `Pr_θ[D(θ) < ρ]`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Section 4.3 `Claim` and proof (lines 1837–1842, 1958–2029):
    `circleSinSum`, `integral_sub_two_mul_circleSinSum_pow_le`,
    `haarAddCircle_circleSinSum_le_quarter`, `haarAddCircle_circleSinSum_lt_le`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Pointwise

namespace Papers.arxiv_1811_06510

section Section43Claim

/-- Continuous torus extension of `D(θ) = ∑ j ∈ G, sin^2(2 π d_j θ)` on `UnitAddCircle`. -/
noncomputable def circleSinSum {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n))
    (θ : UnitAddCircle) : ℝ :=
  ∑ j ∈ G, (1 - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) / 2

/-- Definitional unfolding of `circleSinSum`. -/
theorem circleSinSum_def {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n)) (θ : UnitAddCircle) :
    circleSinSum u v G θ =
      ∑ j ∈ G, (1 - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) / 2 :=
  rfl

/-- Value of `circleSinSum` at `(t : UnitAddCircle)` equals `∑ j ∈ G, sin^2(2 π d_j t)`. -/
theorem circleSinSum_coe {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n)) (t : ℝ) :
    circleSinSum u v G (t : UnitAddCircle) =
      ∑ j ∈ G, Real.sin (2 * Real.pi * (twoCubeDiff u v j : ℝ) * t) ^ 2 := by
  rw [circleSinSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ↑(2 * twoCubeDiff u v j) * (t : ℂ) =
      ((2 * (2 * Real.pi * (twoCubeDiff u v j : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]
  linarith [Real.cos_two_mul' (2 * Real.pi * (twoCubeDiff u v j : ℝ) * t),
    Real.sin_sq_add_cos_sq (2 * Real.pi * (twoCubeDiff u v j : ℝ) * t)]

/-- `circleSinSum` is nonnegative everywhere on `UnitAddCircle`. -/
theorem circleSinSum_nonneg {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n))
    (θ : UnitAddCircle) : 0 ≤ circleSinSum u v G θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [circleSinSum_coe]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `circleSinSum` is `0` at `0 : UnitAddCircle`. -/
theorem circleSinSum_zero {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n)) :
    circleSinSum u v G 0 = 0 := by
  change circleSinSum u v G ((0 : ℝ) : UnitAddCircle) = 0
  rw [circleSinSum_coe]
  simp

/-- `circleSinSum u v G` is continuous on `UnitAddCircle`. -/
theorem continuous_circleSinSum {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n)) :
    Continuous (circleSinSum u v G) := by
  change Continuous fun θ : UnitAddCircle ↦
    ∑ j ∈ G, (1 - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) / 2
  fun_prop

private lemma abs_sin_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |Real.sin (∑ i ∈ s, f i)| ≤ ∑ i ∈ s, |Real.sin (f i)| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.sin_add]
    have htri : |Real.sin (f a) * Real.cos (∑ i ∈ s, f i) +
          Real.cos (f a) * Real.sin (∑ i ∈ s, f i)| ≤
        |Real.sin (f a)| * 1 + 1 * |Real.sin (∑ i ∈ s, f i)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
    linarith

/-- Subadditive quadratic inequality for `circleSinSum`:
`D(∑_{i : Fin m} θ_i) ≤ m * ∑_{i : Fin m} D(θ_i)`. -/
theorem circleSinSum_sum_le {n : ℕ} (u v : Fin n → ℤ) (G : Finset (Fin n))
    (m : ℕ+) (θs : Fin m → UnitAddCircle) :
    circleSinSum u v G (∑ i : Fin m, θs i) ≤
      (m : ℝ) * ∑ i : Fin m, circleSinSum u v G (θs i) := by
  choose ts hts using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (θs i)
  have hsum_eq : ∑ i : Fin m, θs i = ((∑ i : Fin m, ts i : ℝ) : UnitAddCircle) := by
    have hq : ((∑ i : Fin m, ts i : ℝ) : UnitAddCircle) =
        ∑ i : Fin m, (ts i : UnitAddCircle) :=
      map_sum (QuotientAddGroup.mk' _) ts Finset.univ
    rw [hq]
    refine Finset.sum_congr rfl fun i _ ↦ (hts i).symm
  rw [hsum_eq, circleSinSum_coe]
  have hrhs_eq : ∑ i : Fin m, circleSinSum u v G (θs i) =
      ∑ i : Fin m, ∑ j ∈ G, Real.sin (2 * Real.pi * (twoCubeDiff u v j : ℝ) * ts i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hts i, circleSinSum_coe]
  rw [hrhs_eq, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let x : Fin m → ℝ := fun i ↦ 2 * Real.pi * (twoCubeDiff u v j : ℝ) * ts i
  have hmul_sum : 2 * Real.pi * (twoCubeDiff u v j : ℝ) * ∑ i : Fin m, ts i =
      ∑ i : Fin m, x i := by
    rw [Finset.mul_sum]
  rw [hmul_sum]
  have habs := abs_sin_sum_le (Finset.univ : Finset (Fin m)) x
  have hsq1 : Real.sin (∑ i : Fin m, x i) ^ 2 ≤ (∑ i : Fin m, |Real.sin (x i)|) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin (∑ i : Fin m, x i))]) habs
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun i ↦ |Real.sin (x i)|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  exact hsq1.trans hcs

/-- Expectation of `circleSinSum u v G` over `UnitAddCircle` is `|G| / 2` whenever every
`d_j ≠ 0` on `j ∈ G`. -/
theorem integral_circleSinSum {n : ℕ} {u v : Fin n → ℤ} {G : Finset (Fin n)}
    (hd : ∀ j ∈ G, twoCubeDiff u v j ≠ 0) :
    ∫ θ : UnitAddCircle, circleSinSum u v G θ ∂AddCircle.haarAddCircle = (G.card : ℝ) / 2 := by
  have hint : ∀ j : Fin n, Integrable (fun θ : UnitAddCircle ↦
      (1 - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) / 2)
      AddCircle.haarAddCircle := fun j ↦
    ((continuous_const.sub (Complex.continuous_re.comp
      (_root_.fourier _).continuous)).div_const 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : circleSinSum u v G = fun θ : UnitAddCircle ↦
      ∑ j ∈ G, (1 - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) / 2 := rfl
  rw [hsum, integral_finsetSum G (fun j _ ↦ hint j)]
  have hterm : ∀ j ∈ G, ∫ θ : UnitAddCircle,
      (1 - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) / 2
        ∂AddCircle.haarAddCircle = (1 / 2 : ℝ) := by
    intro j hj
    have hint_f : Integrable (fun θ : UnitAddCircle ↦
        (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ)) AddCircle.haarAddCircle :=
      (_root_.fourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_re : Integrable (fun θ : UnitAddCircle ↦
        (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re) AddCircle.haarAddCircle :=
      (Complex.continuous_re.comp (_root_.fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre : ∫ θ : UnitAddCircle, (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re
        ∂AddCircle.haarAddCircle =
        (∫ θ : UnitAddCircle, _root_.fourier (2 * twoCubeDiff u v j) θ
          ∂AddCircle.haarAddCircle).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_f
    have hfour := integral_fourier_haarAddCircle (2 * twoCubeDiff u v j)
    have hne : (2 * twoCubeDiff u v j : ℤ) ≠ 0 := mul_ne_zero (by decide) (hd j hj)
    simp only [hne, ↓reduceIte] at hfour
    rw [hfour, Complex.zero_re] at hre
    have hsub_int : ∫ θ : UnitAddCircle,
        ((1 : ℝ) - (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re)
          ∂AddCircle.haarAddCircle = 1 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint_re, integral_const, hre]
      simp
    rw [integral_div, hsub_int]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Cosine moment bound: `E_θ[(|G| - 2 D(θ))^{2ℓ}] ≤ 2^{-2ℓ} r_ℓ(A)`. -/
theorem integral_sub_two_mul_circleSinSum_pow_le {n : ℕ} (u v : Fin n → ℤ)
    (G : Finset (Fin n)) (ℓ : ℕ) :
    ∫ θ : UnitAddCircle, ((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle ≤
      (2 : ℝ) ^ (-(2 * (ℓ : ℤ))) * (twoCubeCollisionCount u v ℓ : ℝ) := by
  classical
  let E : Finset (ℤ × Fin n) := ({1, -1} : Finset ℤ) ×ˢ G
  have hcoe_eq : ∀ θ : UnitAddCircle,
      (((G.card : ℝ) - 2 * circleSinSum u v G θ : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∑ p ∈ E, _root_.fourier (2 * p.1 * twoCubeDiff u v p.2) θ := by
    intro θ
    have hsumE : ∑ p ∈ E, _root_.fourier (2 * p.1 * twoCubeDiff u v p.2) θ =
        ∑ j ∈ G, (_root_.fourier (2 * twoCubeDiff u v j) θ +
          _root_.fourier (-(2 * twoCubeDiff u v j)) θ) := by
      rw [Finset.sum_product, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [neg_mul]
    have hre : ∀ j ∈ G,
        (_root_.fourier (2 * twoCubeDiff u v j) θ +
          _root_.fourier (-(2 * twoCubeDiff u v j)) θ : ℂ) =
        ((2 * (_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℝ) : ℂ) := by
      intro j _
      rw [_root_.fourier_neg]
      simpa [mul_comm] using Complex.add_conj (_root_.fourier (2 * twoCubeDiff u v j) θ)
    rw [hsumE, Finset.sum_congr rfl hre, circleSinSum_def]
    push_cast
    rw [Finset.mul_sum]
    have hsum_terms : ∑ j ∈ G, (2 : ℂ) *
          ((1 - ((_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℂ)) / 2) =
        (G.card : ℂ) - ∑ j ∈ G, ((_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℂ) := by
      have hterm : ∀ j ∈ G, (2 : ℂ) *
          ((1 - ((_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℂ)) / 2) =
          1 - ((_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℂ) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hsum_terms]
    have hhalf : (1 / 2 : ℂ) * ∑ j ∈ G,
          ((2 : ℂ) * ((_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℂ)) =
        ∑ j ∈ G, ((_root_.fourier (2 * twoCubeDiff u v j) θ : ℂ).re : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hhalf]
    ring
  have hpow_eq : ∀ θ : UnitAddCircle,
      ((((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * ℓ) : ℝ) : ℂ) =
        (1 / 2 : ℂ) ^ (2 * ℓ) *
          ∑ s ∈ Fintype.piFinset (fun _ : Fin (2 * ℓ) ↦ E),
            _root_.fourier (2 * ∑ k : Fin (2 * ℓ), (s k).1 * twoCubeDiff u v (s k).2) θ := by
    intro θ
    have hpowC := congrArg (· ^ (2 * ℓ)) (hcoe_eq θ)
    push_cast at hpowC ⊢
    rw [hpowC, mul_pow, Finset.sum_pow']
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod_four : ∀ (t : Finset (Fin (2 * ℓ))) (a : Fin (2 * ℓ) → ℤ),
        ∏ k ∈ t, _root_.fourier (a k) θ = _root_.fourier (∑ k ∈ t, a k) θ := by
      intro t a
      induction t using Finset.induction with
      | empty => simp
      | @insert k t hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, ← _root_.fourier_add]
    rw [hprod_four Finset.univ fun k ↦ 2 * (s k).1 * twoCubeDiff u v (s k).2]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  let F := (Fintype.piFinset (fun _ : Fin (2 * ℓ) ↦ E)).filter
    fun s ↦ ∑ k : Fin (2 * ℓ), (s k).1 * twoCubeDiff u v (s k).2 = 0
  have hint_lhs :
      ((∫ θ : UnitAddCircle, ((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
        (1 / 2 : ℂ) ^ (2 * ℓ) * (F.card : ℂ) := by
    have hofReal :
        ∫ θ : UnitAddCircle, ((((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * ℓ) : ℝ) : ℂ)
            ∂AddCircle.haarAddCircle =
          ((∫ θ : UnitAddCircle, ((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * ℓ)
            ∂AddCircle.haarAddCircle : ℝ) : ℂ) :=
      integral_ofReal (μ := AddCircle.haarAddCircle) (𝕜 := ℂ)
    rw [← hofReal]
    simp_rw [hpow_eq, integral_const_mul, integral_finsetSum _ (fun s _ ↦
      (_root_.fourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    congr 1
    simp_rw [integral_fourier_haarAddCircle]
    have hzero_iff : ∀ s : Fin (2 * ℓ) → ℤ × Fin n,
        (2 * ∑ k : Fin (2 * ℓ), (s k).1 * twoCubeDiff u v (s k).2 = 0) ↔
          ∑ k : Fin (2 * ℓ), (s k).1 * twoCubeDiff u v (s k).2 = 0 := fun s ↦ by omega
    simp_rw [hzero_iff, Finset.sum_boole, F]
  have hre_eq :
      ∫ θ : UnitAddCircle, ((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle =
        (2 : ℝ) ^ (-(2 * (ℓ : ℤ))) * (F.card : ℝ) := by
    have hre := congrArg Complex.re hint_lhs
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    have hcastC : (1 / 2 : ℂ) ^ (2 * ℓ) * (F.card : ℂ) =
        (((1 / 2 : ℝ) ^ (2 * ℓ) * (F.card : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcastC, Complex.ofReal_re]
    have hpow2 : (1 / 2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ (-(2 * (ℓ : ℤ))) := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
    rw [hpow2]
  have hcard_le : F.card ≤ twoCubeCollisionCount u v ℓ := by
    rw [twoCubeCollisionCount_def]
    refine Finset.card_le_card_of_injOn (fun s ↦ (fun k ↦ (s k).1, fun k ↦ (s k).2)) ?_ ?_
    · intro s hs
      dsimp only [F] at hs
      simp_rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset] at hs ⊢
      exact ⟨⟨fun k ↦ (Finset.mem_product.mp (hs.1 k)).1, Finset.mem_univ _⟩, hs.2⟩
    · intro s _ t _ hst
      exact funext fun k ↦
        Prod.ext (congrFun (congrArg Prod.fst hst) k) (congrFun (congrArg Prod.snd hst) k)
  rw [hre_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (by positivity)

/-- Base Markov bound at `ρ = λ n / 4`:
`haarAddCircle.real {θ | D(θ) ≤ λ n / 4} ≤ r_ℓ(A) / (λ n)^{2ℓ}`. -/
theorem haarAddCircle_circleSinSum_le_quarter {n : ℕ} (u v : Fin n → ℤ)
    (G : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam) (hn : 0 < n)
    (hG : lam * (n : ℝ) ≤ (G.card : ℝ)) (ℓ : ℕ+) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
        {θ : UnitAddCircle | circleSinSum u v G θ ≤ lam * (n : ℝ) / 4} ≤
      (twoCubeCollisionCount u v ℓ : ℝ) / (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) := by
  let S := {θ : UnitAddCircle | circleSinSum u v G θ ≤ lam * (n : ℝ) / 4}
  let f : UnitAddCircle → ℝ := fun θ ↦ ((G.card : ℝ) - 2 * circleSinSum u v G θ) ^ (2 * (ℓ : ℕ))
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_const.mul (continuous_circleSinSum u v G))).pow _
  have hf_int : Integrable f AddCircle.haarAddCircle :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_nn : ∀ θ : UnitAddCircle, 0 ≤ f θ := fun θ ↦ Even.pow_nonneg (even_two_mul _) _
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_circleSinSum u v G) continuous_const).measurableSet
  have hlamn_pos : 0 < lam * (n : ℝ) := mul_pos hlam (by exact_mod_cast hn)
  have hf_on_S : ∀ θ ∈ S, (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) ≤ f θ := by
    intro θ hθ
    have hD : circleSinSum u v G θ ≤ lam * (n : ℝ) / 4 := hθ
    have hbase : lam * (n : ℝ) / 2 ≤ (G.card : ℝ) - 2 * circleSinSum u v G θ := by linarith
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hmarkov : (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) *
        (AddCircle.haarAddCircle : Measure UnitAddCircle).real S ≤
      ∫ θ : UnitAddCircle, f θ ∂AddCircle.haarAddCircle := by
    calc
      (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) *
          (AddCircle.haarAddCircle : Measure UnitAddCircle).real S
        = ∫ _θ in S, (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) ∂AddCircle.haarAddCircle := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in S, f θ ∂AddCircle.haarAddCircle :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hf_int.integrableOn hS_meas hf_on_S
      _ ≤ ∫ θ : UnitAddCircle, f θ ∂AddCircle.haarAddCircle :=
            setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  have hmom := integral_sub_two_mul_circleSinSum_pow_le u v G (ℓ : ℕ)
  have hpow_pos : 0 < (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) := pow_pos (by positivity) _
  have hdiv : (AddCircle.haarAddCircle : Measure UnitAddCircle).real S ≤
      ((2 : ℝ) ^ (-(2 * (ℓ : ℤ))) * (twoCubeCollisionCount u v ℓ : ℝ)) /
        (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) :=
    (le_div_iff₀' hpow_pos).mpr (hmarkov.trans hmom)
  refine hdiv.trans_eq ?_
  have hpow2 : (lam * (n : ℝ) / 2) ^ (2 * (ℓ : ℕ)) =
      (2 : ℝ) ^ (-(2 * (ℓ : ℤ))) * (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) := by
    rw [div_pow, div_eq_mul_inv, mul_comm, ← zpow_natCast (2 : ℝ), ← zpow_neg]
    simp
  rw [hpow2, mul_div_mul_left _ _ (by positivity)]

/-- **Section 4.3 Claim**: for any coordinate subset `G ⊆ Fin n` with `d_j ≠ 0` on `G`,
`|G| ≥ λ n > 0`, `0 ≤ ρ ≤ λ n / 4`, and integer `ℓ ≥ 1`:
`Pr_θ[D(θ) < ρ] ≤ 4 r_ℓ(A) / ((λ n)^{2ℓ} * √(λ n)) * √ρ`. -/
theorem haarAddCircle_circleSinSum_lt_le {n : ℕ} {u v : Fin n → ℤ} {G : Finset (Fin n)}
    (hd : ∀ j ∈ G, twoCubeDiff u v j ≠ 0) {lam : ℝ} (hlam : 0 < lam) (hn : 0 < n)
    (hG : lam * (n : ℝ) ≤ (G.card : ℝ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ lam * (n : ℝ) / 4)
    (ℓ : ℕ+) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
        {θ : UnitAddCircle | circleSinSum u v G θ < ρ} ≤
      4 * (twoCubeCollisionCount u v ℓ : ℝ) /
          ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) * Real.sqrt (lam * (n : ℝ))) * Real.sqrt ρ := by
  have hlamn_pos : 0 < lam * (n : ℝ) := mul_pos hlam (by exact_mod_cast hn)
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · have hemp : {θ : UnitAddCircle | circleSinSum u v G θ < 0} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact circleSinSum_nonneg u v G θ
    rw [hemp, Measure.real_def]
    simp
  · let Sρ := {θ : UnitAddCircle | circleSinSum u v G θ ≤ ρ}
    let Sq := {θ : UnitAddCircle | circleSinSum u v G θ ≤ lam * (n : ℝ) / 4}
    have hSρ_closed : IsClosed Sρ :=
      isClosed_le (continuous_circleSinSum u v G) continuous_const
    have hSρ_compact : IsCompact Sρ := hSρ_closed.isCompact
    have hSρ_ne : Sρ.Nonempty := ⟨0, by dsimp [Sρ]; rw [circleSinSum_zero]; exact hρ0⟩
    let q : ℝ := Real.sqrt (lam * (n : ℝ) / (4 * ρ))
    have hq_ge1 : 1 ≤ q := by
      rw [Real.one_le_sqrt, one_le_div (by positivity)]
      linarith
    let m0 : ℕ := Nat.floor q
    have hm0_pos : 0 < m0 := Nat.floor_pos.mpr hq_ge1
    let m : ℕ+ := ⟨m0, hm0_pos⟩
    have hm_le_q : (m : ℝ) ≤ q := Nat.floor_le (by linarith)
    have hq_lt_succ : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
    have hm_sq : (m : ℝ) ^ 2 * ρ ≤ lam * (n : ℝ) / 4 := by
      have h1 : (m : ℝ) ^ 2 ≤ q ^ 2 :=
        pow_le_pow_left₀ (by exact_mod_cast hm0_pos.le) hm_le_q 2
      have hq2 : q ^ 2 = lam * (n : ℝ) / (4 * ρ) :=
        Real.sq_sqrt (by positivity)
      calc
        (m : ℝ) ^ 2 * ρ ≤ (lam * (n : ℝ) / (4 * ρ)) * ρ :=
            mul_le_mul_of_nonneg_right (hq2 ▸ h1) hρ0
        _ = lam * (n : ℝ) / 4 := by field_simp
    have hiter_sub : Set.iterAdd m Sρ ⊆ Sq := by
      intro θ hθ
      obtain ⟨θs, hθs, rfl⟩ := Set.mem_iterAdd_iff_exists_fin_sum.mp hθ
      have hsum := circleSinSum_sum_le u v G m θs
      have hle_sum : ∑ i : Fin m, circleSinSum u v G (θs i) ≤ (m : ℝ) * ρ := by
        calc
          ∑ i : Fin m, circleSinSum u v G (θs i) ≤ ∑ _i : Fin m, ρ :=
              Finset.sum_le_sum fun i _ ↦ hθs i
          _ = (m : ℝ) * ρ := by simp
      have hm_le : (m : ℝ) * ∑ i : Fin m, circleSinSum u v G (θs i) ≤ (m : ℝ) ^ 2 * ρ := by
        calc
          (m : ℝ) * ∑ i : Fin m, circleSinSum u v G (θs i)
            ≤ (m : ℝ) * ((m : ℝ) * ρ) := mul_le_mul_of_nonneg_left hle_sum (by positivity)
          _ = (m : ℝ) ^ 2 * ρ := by ring
      exact hsum.trans (hm_le.trans hm_sq)
    have hSq_ne_univ : Sq ≠ Set.univ := by
      intro huniv
      have hpt : ∀ θ : UnitAddCircle, circleSinSum u v G θ ≤ lam * (n : ℝ) / 4 := fun θ ↦ by
        have h : θ ∈ Sq := huniv ▸ Set.mem_univ θ
        exact h
      have hint_le : ∫ θ : UnitAddCircle, circleSinSum u v G θ ∂AddCircle.haarAddCircle ≤
          lam * (n : ℝ) / 4 := by
        have hc : Continuous (circleSinSum u v G) := continuous_circleSinSum u v G
        calc
          ∫ θ : UnitAddCircle, circleSinSum u v G θ ∂AddCircle.haarAddCircle
            ≤ ∫ _θ : UnitAddCircle, lam * (n : ℝ) / 4 ∂AddCircle.haarAddCircle :=
                integral_mono (hc.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) (integrable_const _) hpt
          _ = lam * (n : ℝ) / 4 := by simp
      rw [integral_circleSinSum hd] at hint_le
      linarith
    have hiter_ne_univ : Set.iterAdd m Sρ ≠ Set.univ := fun huniv ↦
      hSq_ne_univ (Set.univ_subset_iff.mp (huniv ▸ hiter_sub))
    have hirk := AddCircle.haarAddCircle_real_iterAdd_ge_of_ne_univ hSρ_compact hSρ_ne m
      hiter_ne_univ
    have hmono_iter : (AddCircle.haarAddCircle : Measure UnitAddCircle).real (Set.iterAdd m Sρ) ≤
        (AddCircle.haarAddCircle : Measure UnitAddCircle).real Sq := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hiter_sub)
    have hquarter := haarAddCircle_circleSinSum_le_quarter u v G hlam hn hG ℓ
    have hlt_sub : {θ : UnitAddCircle | circleSinSum u v G θ < ρ} ⊆ Sρ :=
      fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
    have hlt_le : (AddCircle.haarAddCircle : Measure UnitAddCircle).real
        {θ : UnitAddCircle | circleSinSum u v G θ < ρ} ≤
        (AddCircle.haarAddCircle : Measure UnitAddCircle).real Sρ := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hlt_sub)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0_pos
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0_pos
    have htwo_m : q < 2 * (m : ℝ) := by linarith
    have hm_lower : Real.sqrt (lam * (n : ℝ)) / (4 * Real.sqrt ρ) < (m : ℝ) := by
      have hq_eq : q = Real.sqrt (lam * (n : ℝ)) / (2 * Real.sqrt ρ) := by
        dsimp [q]
        rw [Real.sqrt_div hlamn_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) ρ,
          show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hq_half : Real.sqrt (lam * (n : ℝ)) / (4 * Real.sqrt ρ) = q / 2 := by
        rw [hq_eq]
        ring
      linarith
    have hm_inv : 1 / (m : ℝ) ≤ 4 * Real.sqrt ρ / Real.sqrt (lam * (n : ℝ)) := by
      rw [div_le_div_iff₀ hm_pos (Real.sqrt_pos.mpr hlamn_pos)]
      have h1 : Real.sqrt (lam * (n : ℝ)) < 4 * Real.sqrt ρ * (m : ℝ) := by
        calc
          Real.sqrt (lam * (n : ℝ)) = (Real.sqrt (lam * (n : ℝ)) / (4 * Real.sqrt ρ)) *
              (4 * Real.sqrt ρ) := by field_simp
          _ < (m : ℝ) * (4 * Real.sqrt ρ) :=
              mul_lt_mul_of_pos_right hm_lower (by positivity)
          _ = 4 * Real.sqrt ρ * (m : ℝ) := by ring
      linarith
    have hSρ_le : (AddCircle.haarAddCircle : Measure UnitAddCircle).real Sρ ≤
        (1 / (m : ℝ)) * ((twoCubeCollisionCount u v ℓ : ℝ) / (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ))) := by
      have h1 : (m : ℝ) * (AddCircle.haarAddCircle : Measure UnitAddCircle).real Sρ ≤
          (twoCubeCollisionCount u v ℓ : ℝ) / (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) :=
        hirk.trans (hmono_iter.trans hquarter)
      calc
        (AddCircle.haarAddCircle : Measure UnitAddCircle).real Sρ
          = (1 / (m : ℝ)) * ((m : ℝ) *
              (AddCircle.haarAddCircle : Measure UnitAddCircle).real Sρ) := by
              field_simp
        _ ≤ (1 / (m : ℝ)) *
              ((twoCubeCollisionCount u v ℓ : ℝ) / (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (hlt_le.trans hSρ_le).trans ?_
    have hrhs_le : (1 / (m : ℝ)) *
          ((twoCubeCollisionCount u v ℓ : ℝ) / (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ))) ≤
        (4 * Real.sqrt ρ / Real.sqrt (lam * (n : ℝ))) *
          ((twoCubeCollisionCount u v ℓ : ℝ) / (lam * (n : ℝ)) ^ (2 * (ℓ : ℕ))) :=
      mul_le_mul_of_nonneg_right hm_inv (by positivity)
    refine hrhs_le.trans_eq ?_
    ring

end Section43Claim

end Papers.arxiv_1811_06510

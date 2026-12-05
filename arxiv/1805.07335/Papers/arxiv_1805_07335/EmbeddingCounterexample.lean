module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v1),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.ConvexApplications
public import Papers.arxiv_1805_07335.Counterexamples

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Embedding Sharpness, Non-Closed-Range Counterexample, and Unbounded Section 3 Witnesses

Sharpness theorems and explicit Hilbert-space witnesses complementing Sections 2 and 3 of
`arXiv:1805.07335v1`:

## Main declarations

1. **Counterexample to Lemma 2.1 without closed-range `IsBoundedBelowCLM i`**:
   - `not_isBoundedBelowCLM_lpTwoQuarterDiagCLM`, `rightShiftCLM`, `leftShiftCLM`, `skewShiftCLM`,
     `skewShiftOp`, `isMaximalMonotoneAlong_skewShiftOp`, `isBoundedMap_skewShiftOp`:
     on $Y = X = \ell^2(\mathbb{N}; \mathbb{R})$ with the injective, compact, dense-range diagonal
     embedding $i = \text{`lpTwoQuarterDiagCLM`}$ ($i(y)_k = 4^{-(k+1)} y_k$, which is not bounded
     below), the continuous linear skew-shift operator $S y - \frac{1}{4} S^* y$ defines a bounded,
     single-valued, full-domain $i$-maximal monotone operator `skewShiftOp`.
   - `zero_notMem_closure_perturbDuality_skewShiftOp_frontier`:
     for every $\varepsilon \in [0, 1]$, $0 \notin \mathrm{cl}\, T^\varepsilon(\partial B_1(0))$.
   - `quarticEpsSeq`, `tendsto_quarticEpsSeq_mul_filtrationScale_zero`,
     `exists_hilbertEpsSelection_frontier_zero_skewShiftOp`:
     even under the filtration-calibrated tolerance sequence $\varepsilon_n = (n + 1)^{-4}$
     satisfying $\varepsilon_n \cdot \text{`filtrationScale`}\ F\ n \to 0$ on
     $F = \text{`lpTwoBrowderTonFiltration`}$, for every $n \ge 8$ and $\varepsilon \in [0, 1]$
     there exist a continuous map $f_n : Y_n \to Y_n$ that is simultaneously an
     `IsHilbertEpsSelection` and an `IsEpsSelection` of $T_n$ at tolerance $\varepsilon_n$ and a
     frontier point $z_n \in \partial D_n$ with $\tilde{T}_{n, \varepsilon_n}(z_n) = 0$.
     Thus `IsBoundedBelowCLM i` is indispensable in Section 2 (`main.tex`, lines 204–210).
2. **Hahn–Banach density theorem for $i$-maximal monotone maps with bounded fibers**:
   - `denseRange_of_isMaximalMonotoneAlong_of_isBounded_fiber`,
     `denseRange_of_isMaximalMonotoneAlong_of_isLocallyBoundedMap`,
     `not_isLocallyBoundedMap_of_isMaximalMonotoneAlong_of_not_denseRange`,
     `surjective_of_isBoundedBelowCLM_of_isMaximalMonotoneAlong_of_isLocallyBoundedMap`:
     if $T : Y \to 2^{X^*}$ is maximal monotone along $i : Y \toL[\mathbb{R}] X$ and admits even a
     single bounded fiber $T(y_0)$ in $X^*$, Hahn–Banach separation forces `DenseRange i` (since
     any nonzero annihilator $\psi \in i(Y)^\perp$ adds an unbounded line $f_0 + \mathbb{R}\psi$
     to every fiber). Together with `[CompleteSpace Y]` and `IsBoundedBelowCLM i`, this forces
     surjectivity of $i$.
3. **Infinite-dimensional unbounded monotone operator witness for Section 3**:
   - `deadzoneRamp`, `unboundedSuperlinearVec`, `unboundedSuperlinearDual`,
     `isDemicontinuous_unboundedSuperlinearDual`, `isMonotoneOnSpace_unboundedSuperlinearDual`,
     `isMaximalMonotoneOnSpace_unboundedSuperlinearDual`,
     `not_isBoundedMap_unboundedSuperlinearDual`, `surjective_unboundedSuperlinearDual`:
     a norm-continuous, maximal monotone, coercive operator on $\ell^2(\mathbb{N}; \mathbb{R})$ that
     is unbounded on the closed unit ball (`¬ IsBoundedMap`), witnessing that the Section 3
     perturbation and surjectivity theorems apply genuinely beyond `IsBoundedMap`.
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal lp

namespace Papers.arxiv_1805_07335

/-! ### Part 1: Counterexample to Lemma 2.1 without `IsBoundedBelowCLM i` -/

section NonClosedRangeCounterexample

/-- The compact diagonal embedding `lpTwoQuarterDiagCLM` on $\ell^2(\mathbb{N}; \mathbb{R})$ is
injective, compact, and has dense range, but is not bounded below (`¬ IsBoundedBelowCLM`). -/
theorem not_isBoundedBelowCLM_lpTwoQuarterDiagCLM :
    ¬ IsBoundedBelowCLM lpTwoQuarterDiagCLM := by
  intro hbb
  obtain ⟨c, hc, hbound⟩ := isBoundedBelowCLM_iff.mp hbb
  have htwo_pow (d : ℕ) : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (d + 1) := by
    induction d with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ' 2 (m + 1)]
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hk_pow : (k : ℝ) + 1 ≤ (4 : ℝ) ^ (k + 1) :=
    (htwo_pow k).trans (pow_le_pow_left₀ zero_le_two (by norm_num) (k + 1))
  let ek : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1
  have hek_norm : ‖ek‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have himg : lpTwoQuarterDiagCLM ek = (4 : ℝ)⁻¹ ^ (k + 1) • ek := by
    ext m
    by_cases hmk : m = k
    · subst hmk; simp [ek, lp.single_apply]
    · simp [ek, lp.single_apply, hmk]
  have himg_norm : ‖lpTwoQuarterDiagCLM ek‖ = (4 : ℝ)⁻¹ ^ (k + 1) := by
    rw [himg, norm_smul, hek_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hle := hbound ek
  rw [hek_norm, mul_one, himg_norm] at hle
  have hmul : c * (4 : ℝ) ^ (k + 1) ≤ 1 := by
    calc
      c * (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ)⁻¹ ^ (k + 1) * (4 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hgt : 1 < c * (4 : ℝ) ^ (k + 1) := by
    have h1 : 1 / c < (4 : ℝ) ^ (k + 1) := by linarith
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  linarith

private lemma denseRange_lpTwoQuarterDiag : DenseRange lpTwoQuarterDiagCLM := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp
    ((lp.hasSum_single ENNReal.ofNat_ne_top y).tendsto_sum_nat)) ε hε
  refine ⟨∑ k ∈ Finset.range n, lp.single 2 k ((4 : ℝ) ^ (k + 1) * y k), ?_⟩
  have himg : lpTwoQuarterDiagCLM (∑ k ∈ Finset.range n, lp.single 2 k ((4 : ℝ) ^ (k + 1) * y k)) =
      ∑ k ∈ Finset.range n, lp.single 2 k (y k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext m
    by_cases hmk : m = k
    · subst hmk
      simp only [lpTwoQuarterDiagCLM_apply, lp.single_apply_self]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    · simp [lp.single_apply, hmk]
  rw [himg, dist_comm]
  exact hn n le_rfl

private lemma hasSum_mul_coord (u v : ℓ^2(ℕ, ℝ)) :
    HasSum (fun m : ℕ ↦ (u : ℕ → ℝ) m * (v : ℕ → ℝ) m) (inner ℝ u v) :=
  (lp.hasSum_inner (𝕜 := ℝ) u v).congr_fun fun m ↦ by
    simp [RCLike.inner_apply, mul_comm]

private def rightShiftRaw (y : ℓ^2(ℕ, ℝ)) (k : ℕ) : ℝ :=
  if k = 0 then 0 else y (k - 1)

private lemma memℓp_rightShiftRaw (y : ℓ^2(ℕ, ℝ)) : Memℓp (rightShiftRaw y) 2 := by
  have hy_sum : Summable (fun m : ℕ ↦ ‖y m‖ ^ (2 : ℝ)) :=
    y.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hshift : Summable (fun k : ℕ ↦ ‖rightShiftRaw y (k + 1)‖ ^ (2 : ℝ)) :=
    hy_sum.congr fun k ↦ by simp [rightShiftRaw]
  exact memℓp_gen ((summable_nat_add_iff 1).mp hshift)

private lemma norm_sq_rightShiftRaw (y : ℓ^2(ℕ, ℝ)) :
    ‖(⟨rightShiftRaw y, memℓp_rightShiftRaw y⟩ : ℓ^2(ℕ, ℝ))‖ ^ 2 = ‖y‖ ^ 2 := by
  let sy : ℓ^2(ℕ, ℝ) := ⟨rightShiftRaw y, memℓp_rightShiftRaw y⟩
  change ‖sy‖ ^ 2 = ‖y‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  let g : ℕ → ℝ := fun k ↦ (sy : ℕ → ℝ) k * (sy : ℕ → ℝ) k
  have hs1 : HasSum (fun k : ℕ ↦ g (k + 1))
      ((inner ℝ y y + ∑ i ∈ Finset.range 1, g i) - ∑ i ∈ Finset.range 1, g i) := by
    rw [add_sub_cancel_right]
    exact (hasSum_mul_coord y y).congr_fun fun k ↦ by simp [g, sy, rightShiftRaw]
  have hs2 := (hasSum_nat_add_iff' 1).mp hs1
  have hg0 : g 0 = 0 := by simp [g, sy, rightShiftRaw]
  simp only [Finset.sum_range_one, hg0, add_zero] at hs2
  exact (hasSum_mul_coord sy sy).unique hs2

/-- Right-shift continuous linear isometry $S : \ell^2(\mathbb{N}; \mathbb{R}) \toL[\mathbb{R}]
\ell^2(\mathbb{N}; \mathbb{R})$ sending $(y_0, y_1, \dots) \mapsto (0, y_0, y_1, \dots)$. -/
noncomputable def rightShiftCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨rightShiftRaw y, memℓp_rightShiftRaw y⟩
      map_add' := fun x y ↦ by
        ext k
        rw [lp.coeFn_add, Pi.add_apply]
        change rightShiftRaw (x + y) k = rightShiftRaw x k + rightShiftRaw y k
        by_cases hk : k = 0 <;> simp [rightShiftRaw, hk]
      map_smul' := fun c y ↦ by
        ext k
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change rightShiftRaw (c • y) k = c * rightShiftRaw y k
        by_cases hk : k = 0 <;> simp [rightShiftRaw, hk] }
    1 fun y ↦ by
      let sy : ℓ^2(ℕ, ℝ) := ⟨rightShiftRaw y, memℓp_rightShiftRaw y⟩
      change ‖sy‖ ≤ 1 * ‖y‖
      rw [one_mul]
      have hsq := norm_sq_rightShiftRaw y
      change ‖sy‖ ^ 2 = ‖y‖ ^ 2 at hsq
      nlinarith [norm_nonneg sy, norm_nonneg y]

@[simp, grind =] theorem rightShiftCLM_apply_zero (y : ℓ^2(ℕ, ℝ)) :
    rightShiftCLM y 0 = 0 := by
  unfold rightShiftCLM
  rw [LinearMap.mkContinuous_apply]
  change rightShiftRaw y 0 = 0
  simp [rightShiftRaw]

@[simp, grind =] theorem rightShiftCLM_apply_succ (y : ℓ^2(ℕ, ℝ)) (m : ℕ) :
    rightShiftCLM y (m + 1) = y m := by
  unfold rightShiftCLM
  rw [LinearMap.mkContinuous_apply]
  change rightShiftRaw y (m + 1) = y m
  simp [rightShiftRaw]

/-- Isometric property `‖rightShiftCLM y‖ = ‖y‖` on `ℓ^2(ℕ, ℝ)`. -/
theorem norm_rightShiftCLM (y : ℓ^2(ℕ, ℝ)) : ‖rightShiftCLM y‖ = ‖y‖ := by
  have hsq : ‖rightShiftCLM y‖ ^ 2 = ‖y‖ ^ 2 := by
    unfold rightShiftCLM
    rw [LinearMap.mkContinuous_apply]
    exact norm_sq_rightShiftRaw y
  nlinarith [norm_nonneg (rightShiftCLM y), norm_nonneg y]

private lemma memℓp_leftShiftRaw (y : ℓ^2(ℕ, ℝ)) : Memℓp (fun m : ℕ ↦ y (m + 1)) 2 := by
  have hy_sum : Summable (fun m : ℕ ↦ ‖y m‖ ^ (2 : ℝ)) :=
    y.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact memℓp_gen ((summable_nat_add_iff 1).mpr hy_sum)

private lemma norm_sq_leftShiftRaw_le (y : ℓ^2(ℕ, ℝ)) :
    ‖(⟨fun m : ℕ ↦ y (m + 1), memℓp_leftShiftRaw y⟩ : ℓ^2(ℕ, ℝ))‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  let ly : ℓ^2(ℕ, ℝ) := ⟨fun m : ℕ ↦ y (m + 1), memℓp_leftShiftRaw y⟩
  change ‖ly‖ ^ 2 ≤ ‖y‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  let g : ℕ → ℝ := fun k ↦ (y : ℕ → ℝ) k * (y : ℕ → ℝ) k
  have hs1 := (hasSum_nat_add_iff' 1).mpr (hasSum_mul_coord y y : HasSum g (inner ℝ y y))
  simp only [Finset.sum_range_one] at hs1
  have heq := (hasSum_mul_coord ly ly).unique hs1
  linarith [mul_self_nonneg (y 0)]

/-- Left-shift continuous linear contraction $S^* : \ell^2(\mathbb{N}; \mathbb{R}) \toL[\mathbb{R}]
\ell^2(\mathbb{N}; \mathbb{R})$ sending $(y_0, y_1, y_2, \dots) \mapsto (y_1, y_2, \dots)$. -/
noncomputable def leftShiftCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun m ↦ y (m + 1), memℓp_leftShiftRaw y⟩
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl }
    1 fun y ↦ by
      let ly : ℓ^2(ℕ, ℝ) := ⟨fun m : ℕ ↦ y (m + 1), memℓp_leftShiftRaw y⟩
      change ‖ly‖ ≤ 1 * ‖y‖
      rw [one_mul]
      have hsq := norm_sq_leftShiftRaw_le y
      change ‖ly‖ ^ 2 ≤ ‖y‖ ^ 2 at hsq
      nlinarith [norm_nonneg ly, norm_nonneg y]

@[simp, grind =] theorem leftShiftCLM_apply (y : ℓ^2(ℕ, ℝ)) (m : ℕ) :
    leftShiftCLM y m = y (m + 1) := by
  unfold leftShiftCLM
  rw [LinearMap.mkContinuous_apply]
  rfl

theorem norm_leftShiftCLM_le (y : ℓ^2(ℕ, ℝ)) : ‖leftShiftCLM y‖ ≤ ‖y‖ := by
  have hsq : ‖leftShiftCLM y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    unfold leftShiftCLM
    rw [LinearMap.mkContinuous_apply]
    exact norm_sq_leftShiftRaw_le y
  nlinarith [norm_nonneg (leftShiftCLM y), norm_nonneg y]

/-- Weighted skew-adjoint shift $A = S - \frac{1}{4} S^*$ on $\ell^2(\mathbb{N}; \mathbb{R})$,
satisfying $\langle A y, i(y) \rangle = 0$ for $i = \text{`lpTwoQuarterDiagCLM`}$. -/
noncomputable def skewShiftCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  rightShiftCLM - (1 / 4 : ℝ) • leftShiftCLM

theorem skewShiftCLM_def : skewShiftCLM = rightShiftCLM - (1 / 4 : ℝ) • leftShiftCLM := by
  unfold skewShiftCLM; rfl

/-- Exact orthogonality $\langle (S - \frac{1}{4} S^*) y, i(y) \rangle_{\ell^2} = 0$ along
$i = \text{`lpTwoQuarterDiagCLM`}$ for every $y \in \ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem inner_skewShiftCLM_lpTwoQuarterDiagCLM (y : ℓ^2(ℕ, ℝ)) :
    inner ℝ (skewShiftCLM y) (lpTwoQuarterDiagCLM y) = 0 := by
  rw [skewShiftCLM_def, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real]
  let g : ℕ → ℝ := fun k ↦ (rightShiftCLM y : ℕ → ℝ) k * (lpTwoQuarterDiagCLM y : ℕ → ℝ) k
  have hL := hasSum_mul_coord (leftShiftCLM y) (lpTwoQuarterDiagCLM y)
  have hscaled : HasSum (fun m : ℕ ↦ g (m + 1))
      ((((1 / 4 : ℝ) * inner ℝ (leftShiftCLM y) (lpTwoQuarterDiagCLM y)) +
        ∑ i ∈ Finset.range 1, g i) - ∑ i ∈ Finset.range 1, g i) := by
    rw [add_sub_cancel_right]
    refine (hL.mul_left (1 / 4 : ℝ)).congr_fun fun m ↦ ?_
    simp only [g, rightShiftCLM_apply_succ, leftShiftCLM_apply, lpTwoQuarterDiagCLM_apply]
    rw [pow_succ' (4 : ℝ)⁻¹ (m + 1)]
    ring
  have hR_shift := (hasSum_nat_add_iff' 1).mp hscaled
  have hg0 : g 0 = 0 := by simp [g]
  simp only [Finset.sum_range_one, hg0, add_zero] at hR_shift
  have hR_eq := (hasSum_mul_coord (rightShiftCLM y) (lpTwoQuarterDiagCLM y)).unique hR_shift
  linarith

/-- Single-valued continuous linear operator $T(y) = \{J(A y)\} \subseteq (\ell^2)^*$ induced by
`skewShiftCLM`. -/
noncomputable def skewShiftOp (y : ℓ^2(ℕ, ℝ)) : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)) :=
  {InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y)}

theorem skewShiftOp_def (y : ℓ^2(ℕ, ℝ)) :
    skewShiftOp y = {InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y)} := by
  unfold skewShiftOp; rfl

/-- `skewShiftOp` is maximal monotone along `lpTwoQuarterDiagCLM`. -/
theorem isMaximalMonotoneAlong_skewShiftOp :
    IsMaximalMonotoneAlong lpTwoQuarterDiagCLM skewShiftOp := by
  refine isMaximalMonotoneAlong_singleton_of_demicontinuous denseRange_lpTwoQuarterDiag ?_ ?_
  · have hcont_strong : Continuous (fun y : ℓ^2(ℕ, ℝ) ↦
        InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y)) :=
      (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).continuous.comp skewShiftCLM.continuous
    exact WeakDual.continuous_of_continuous_eval fun x ↦
      (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp hcont_strong
  · rw [isMonotoneAlong_iff]
    intro y₁ x₁ hx₁ y₂ x₂ hx₂
    rw [Set.mem_singleton_iff] at hx₁ hx₂
    subst hx₁ hx₂
    rw [← map_sub, ← map_sub, InnerProductSpace.toDual_apply_apply,
      inner_skewShiftCLM_lpTwoQuarterDiagCLM]

/-- `skewShiftOp` maps bounded subsets of $\ell^2(\mathbb{N}; \mathbb{R})$ to bounded subsets of
$(\ell^2(\mathbb{N}; \mathbb{R}))^*$ (`IsBoundedMap skewShiftOp`). -/
theorem isBoundedMap_skewShiftOp : IsBoundedMap skewShiftOp := by
  rw [isBoundedMap_iff]
  intro B hB
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℓ^2(ℕ, ℝ))).mp hB
  let R₀ := max R 0
  refine isBounded_iff_forall_norm_le.mpr ⟨‖skewShiftCLM‖ * R₀, fun g hg ↦ ?_⟩
  obtain ⟨y, hy, hmem⟩ := mem_setImage_iff.mp hg
  rw [skewShiftOp_def, Set.mem_singleton_iff] at hmem
  subst hmem
  rw [LinearIsometryEquiv.norm_map]
  have hyR : ‖y‖ ≤ R₀ :=
    (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
  exact (skewShiftCLM.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hyR (norm_nonneg skewShiftCLM))

private lemma norm_lpTwoQuarterDiagCLM_le_quarter (y : ℓ^2(ℕ, ℝ)) :
    ‖lpTwoQuarterDiagCLM y‖ ≤ (1 / 4 : ℝ) * ‖y‖ := by
  have h1 : ‖lpTwoQuarterDiagCLM y‖ ≤ ‖(1 / 4 : ℝ) • y‖ := by
    refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
    rw [lpTwoQuarterDiagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul]
    have h4_nn : ‖(4 : ℝ)⁻¹ ^ (k + 1)‖ = (4 : ℝ)⁻¹ ^ (k + 1) :=
      Real.norm_of_nonneg (by positivity)
    have hq_nn : ‖(1 / 4 : ℝ)‖ = 1 / 4 := Real.norm_of_nonneg (by norm_num)
    rw [h4_nn, hq_nn]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y k))
    calc
      (4 : ℝ)⁻¹ ^ (k + 1) ≤ (4 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 1 k)
      _ = 1 / 4 := by norm_num
  rwa [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1

private lemma dualityMap_lpTwo_eq (x : ℓ^2(ℕ, ℝ)) :
    NormedSpace.dualityMap ℝ x = InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) x :=
  (NormedSpace.dualityMapP_two (E := ℓ^2(ℕ, ℝ)) (x := x)).symm.trans
    (InnerProductSpace.dualityMapP_two_eq_toDual x)

/-- For every $\varepsilon \in [0, 1]$, $0$ lies strictly outside the norm closure of
$(T + \varepsilon J \circ i)(\partial B_1(0))$ for $T = \text{`skewShiftOp`}$ and
$i = \text{`lpTwoQuarterDiagCLM`}$ (every boundary value has dual norm $\ge 1 / 2$). -/
theorem zero_notMem_closure_perturbDuality_skewShiftOp_frontier
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (0 : StrongDual ℝ ℓ^2(ℕ, ℝ)) ∉
      closure (setImage (perturbDuality lpTwoQuarterDiagCLM skewShiftOp ε)
        (frontier (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1))) := by
  have hsub : setImage (perturbDuality lpTwoQuarterDiagCLM skewShiftOp ε)
      (frontier (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) ⊆
      (Metric.ball (0 : StrongDual ℝ ℓ^2(ℕ, ℝ)) (1 / 2))ᶜ := by
    intro g hg
    obtain ⟨y, hy_fr, hy_mem⟩ := mem_setImage_iff.mp hg
    rw [frontier_ball (0 : ℓ^2(ℕ, ℝ)) one_ne_zero, mem_sphere_zero_iff_norm] at hy_fr
    rw [mem_perturbDuality_iff, skewShiftOp_def, Set.mem_singleton_iff] at hy_mem
    have hg_eq : g = InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y) +
        ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM y) := eq_add_of_sub_eq hy_mem
    have hskew_ge : (3 / 4 : ℝ) ≤ ‖InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y)‖ := by
      rw [LinearIsometryEquiv.norm_map, skewShiftCLM_def, sub_apply, smul_apply]
      have hR : ‖rightShiftCLM y‖ = 1 := (norm_rightShiftCLM y).trans hy_fr
      have hL : ‖(1 / 4 : ℝ) • leftShiftCLM y‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_leftShiftCLM_le y, hy_fr]
      have htri : ‖rightShiftCLM y‖ ≤
          ‖rightShiftCLM y - (1 / 4 : ℝ) • leftShiftCLM y‖ +
            ‖(1 / 4 : ℝ) • leftShiftCLM y‖ := by
        simpa using norm_add_le (rightShiftCLM y - (1 / 4 : ℝ) • leftShiftCLM y)
          ((1 / 4 : ℝ) • leftShiftCLM y)
      linarith
    have hpert_le : ‖ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM y)‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hε.1, NormedSpace.norm_dualityMap]
      have hq := norm_lpTwoQuarterDiagCLM_le_quarter y
      rw [hy_fr, mul_one] at hq
      nlinarith [hε.2, norm_nonneg (lpTwoQuarterDiagCLM y)]
    have hg_ge : (1 / 2 : ℝ) ≤ ‖g‖ := by
      have htri : ‖InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y)‖ ≤
          ‖g‖ + ‖ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM y)‖ := by
        rw [hg_eq]
        simpa using norm_sub_le
          (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM y) +
            ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM y))
          (ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM y))
      linarith
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    exact hg_ge
  exact fun hcl ↦
    closure_minimal hsub Metric.isOpen_ball.isClosed_compl hcl
      (Metric.mem_ball_self (by norm_num))

private lemma apply_eq_zero_of_mem_lpTwoCoordSubspace {n : ℕ} {h : ℓ^2(ℕ, ℝ)}
    (hh : h ∈ lpTwoCoordSubspace n) {k : ℕ} (hk : n ≤ k) : h k = 0 := by
  let S : Submodule ℝ ℓ^2(ℕ, ℝ) :=
    { carrier := {u : ℓ^2(ℕ, ℝ) | ∀ m ≥ n, u m = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {a b} ha hb m hm ↦ by simp [ha m hm, hb m hm]
      smul_mem' := fun c {a} ha m hm ↦ by simp [ha m hm] }
  have hle : lpTwoCoordSubspace n ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩ m hm
    have hjn : j < n := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hmj : m ≠ j := by omega
    simp [lp.single_apply, hmj]
  exact hle hh k hk

/-- Explicit upper bound `filtrationScale lpTwoBrowderTonFiltration n ≤ n + 1` on the coordinate
Browder–Ton filtration of $\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem filtrationScale_lpTwoBrowderTonFiltration_le (n : ℕ) :
    filtrationScale lpTwoBrowderTonFiltration n ≤ (n : ℝ) + 1 := by
  let F := lpTwoBrowderTonFiltration
  rw [filtrationScale_def]
  have hop : ‖((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n)‖ ≤ n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n) fun u ↦ ?_
    obtain ⟨hv, hhv, hveq⟩ := F.mem_subspace_iff.mp u.2
    have hu_equiv : ((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n) u =
        ⟨hv, hhv⟩ := by
      change (F.subspaceEquiv n).symm u = ⟨hv, hhv⟩
      apply (F.subspaceEquiv n).injective
      rw [(F.subspaceEquiv n).apply_symm_apply]
      exact Subtype.ext hveq.symm
    let hv' : ℓ^2(ℕ, ℝ) := hv
    have hnorm_lhs :
        ‖((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n) u‖ = ‖hv'‖ := by
      rw [hu_equiv]
      rfl
    have hnorm_rhs : ‖u‖ = ‖lpTwoCompactDiagCLM hv'‖ := by
      rw [← Submodule.norm_coe, ← hveq]
      rfl
    rw [hnorm_lhs, hnorm_rhs]
    have hmono : ‖hv'‖ ≤ ‖(n : ℝ) • lpTwoCompactDiagCLM hv'‖ := by
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
      by_cases hkn : k < n
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpTwoCompactDiagCLM_apply,
          norm_mul, norm_mul]
        have hn_nn : ‖(n : ℝ)‖ = n := Real.norm_of_nonneg (Nat.cast_nonneg n)
        have hk_nn : ‖((k : ℝ) + 1)⁻¹‖ = ((k : ℝ) + 1)⁻¹ :=
          Real.norm_of_nonneg (by positivity)
        rw [hn_nn, hk_nn]
        have hk_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hkn
        have h1 : 1 ≤ (n : ℝ) * ((k : ℝ) + 1)⁻¹ :=
          (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
        calc
          ‖hv' k‖ = 1 * ‖hv' k‖ := (one_mul _).symm
          _ ≤ ((n : ℝ) * ((k : ℝ) + 1)⁻¹) * ‖hv' k‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = (n : ℝ) * (((k : ℝ) + 1)⁻¹ * ‖hv' k‖) := by ring
      · have hzero : hv' k = 0 :=
          apply_eq_zero_of_mem_lpTwoCoordSubspace hhv (le_of_not_gt hkn)
        simp [hzero]
    rwa [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hmono
  linarith

/-- Filtration-calibrated tolerance sequence $\varepsilon_n = (n + 1)^{-4}$. -/
noncomputable def quarticEpsSeq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ ^ 4

theorem quarticEpsSeq_def (n : ℕ) : quarticEpsSeq n = ((n : ℝ) + 1)⁻¹ ^ 4 := by
  unfold quarticEpsSeq; rfl

/-- Strict positivity `0 < quarticEpsSeq n` for all `n : ℕ`. -/
theorem quarticEpsSeq_pos (n : ℕ) : 0 < quarticEpsSeq n := by
  rw [quarticEpsSeq_def]; positivity

/-- `quarticEpsSeq` satisfies the filtration-calibrated Section 2 decay condition
`quarticEpsSeq n * filtrationScale lpTwoBrowderTonFiltration n → 0` as `n → ∞`. -/
theorem tendsto_quarticEpsSeq_mul_filtrationScale_zero :
    Tendsto (fun n ↦ quarticEpsSeq n * filtrationScale lpTwoBrowderTonFiltration n)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (fun n ↦ mul_nonneg (quarticEpsSeq_pos n).le
      (filtrationScale_pos lpTwoBrowderTonFiltration n).le)
    fun n ↦ ?_
  have hsc := filtrationScale_lpTwoBrowderTonFiltration_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc
    quarticEpsSeq n * filtrationScale lpTwoBrowderTonFiltration n ≤
        ((n : ℝ) + 1)⁻¹ ^ 4 * ((n : ℝ) + 1) := by
      rw [← quarticEpsSeq_def]
      exact mul_le_mul_of_nonneg_left hsc (quarticEpsSeq_pos n).le
    _ = ((n : ℝ) + 1)⁻¹ ^ 3 := by field_simp [hn_pos.ne']
    _ ≤ ((n : ℝ) + 1)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by linarith)) (by omega)
    _ = 1 / ((n : ℝ) + 1) := by rw [pow_one, one_div]

private lemma two_mul_add_one_pow_four_lt_four_pow {n : ℕ} (hn : 8 ≤ n) :
    2 * ((n : ℝ) + 1) ^ 4 < (4 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((8 + (k + 1) : ℕ) : ℝ) + 1 = (((8 + k : ℕ) : ℝ) + 2) := by push_cast; ring
    rw [hstep]
    have hx : (8 : ℝ) ≤ ((8 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 8 k
    have hpoly : (((8 + k : ℕ) : ℝ) + 2) ^ 4 ≤ 4 * (((8 + k : ℕ) : ℝ) + 1) ^ 4 := by
      set x : ℝ := ((8 + k : ℕ) : ℝ)
      have hid : 4 * (x + 1) ^ 4 - (x + 2) ^ 4 =
          (x ^ 2 - 2) * (3 * x ^ 2 + 8 * x + 6) := by ring
      have h1 : 0 ≤ x ^ 2 - 2 := by nlinarith
      have h2 : 0 ≤ 3 * x ^ 2 + 8 * x + 6 := by nlinarith
      nlinarith [mul_nonneg h1 h2]
    have hpow : (4 : ℝ) ^ (8 + (k + 1)) = 4 * (4 : ℝ) ^ (8 + k) := by
      rw [← Nat.add_assoc, pow_succ']
    linarith

private noncomputable def skewFrontierSliceElem (n : ℕ) (hn : 1 ≤ n) :
    lpTwoBrowderTonFiltration.subspace n :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1, by
    let e : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1
    have he_mem : (n : ℝ) • e ∈ lpTwoCoordSubspace n :=
      Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩)
    have himg : lpTwoCompactDiagCLM ((n : ℝ) • e) = e := by
      ext k
      by_cases hkn : k = n - 1
      · subst hkn
        have hk1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
        simp only [e, lpTwoCompactDiagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self, mul_one, hk1]
        exact inv_mul_cancel₀ (by positivity)
      · simp [e, lp.single_apply, hkn]
    exact Submodule.mem_map.mpr ⟨(n : ℝ) • e, he_mem, himg⟩⟩

private lemma skewFrontierSliceElem_mem_frontier {n : ℕ} (hn : 1 ≤ n) :
    skewFrontierSliceElem n hn ∈
      frontier (lpTwoBrowderTonFiltration.slice n (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) := by
  let F := lpTwoBrowderTonFiltration
  let zn := skewFrontierSliceElem n hn
  have hnorm : ‖zn‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, ?_⟩
  · set r : ℝ := max 0 (1 - δ / 2)
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨r • zn, ?_, ?_⟩
    · rw [F.mem_slice_iff, Metric.mem_ball, dist_zero_right, SetLike.val_smul, norm_smul,
        Submodule.norm_coe, hnorm, mul_one, Real.norm_of_nonneg hr0]
      exact hr1
    · rw [dist_eq_norm]
      have hsub : zn - r • zn = (1 - r) • zn := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
      linarith [le_max_right 0 (1 - δ / 2)]
  · rw [(F.isOpen_slice n Metric.isOpen_ball).interior_eq, F.mem_slice_iff, Metric.mem_ball,
      dist_zero_right, Submodule.norm_coe, hnorm]
    exact lt_irrefl 1

private lemma hilbertNorm_regSkew_frontier_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let F := lpTwoBrowderTonFiltration
    let zn := skewFrontierSliceElem n (by omega)
    let g_zn : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
      InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM (zn : ℓ^2(ℕ, ℝ))) +
        ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM (zn : ℓ^2(ℕ, ℝ)))
    F.hilbertNorm n (F.approxDual lpTwoQuarterDiagCLM n g_zn) ≤ 2 * (4 : ℝ)⁻¹ ^ n := by
  intro F zn g_zn
  have hε0 : 0 ≤ ε := hε.1
  let h_rep : F.hilbertSubspace n := F.approxDualHilbert lpTwoQuarterDiagCLM n g_zn
  have hnorm_eq : F.hilbertNorm n (F.approxDual lpTwoQuarterDiagCLM n g_zn) = ‖h_rep‖ := by
    rw [F.hilbertNorm_def, F.subspaceEquiv_symm_approxDual]
  rw [hnorm_eq]
  by_cases hh0 : h_rep = 0
  · rw [hh0, norm_zero]; positivity
  have hh_pos : 0 < ‖h_rep‖ := norm_pos_iff.mpr hh0
  suffices hpair : ‖h_rep‖ ^ 2 ≤ (2 * (4 : ℝ)⁻¹ ^ n) * ‖h_rep‖ by
    have hsq : ‖h_rep‖ * ‖h_rep‖ ≤ (2 * (4 : ℝ)⁻¹ ^ n) * ‖h_rep‖ := by
      simpa only [sq] using hpair
    exact le_of_mul_le_mul_right hsq hh_pos
  rw [← real_inner_self_eq_norm_sq, F.inner_approxDualHilbert]
  let u_rep : F.subspace n := F.subspaceEquiv n h_rep
  obtain ⟨hv, hhv, hveq⟩ := F.mem_subspace_iff.mp u_rep.2
  let h_vec : ℓ^2(ℕ, ℝ) := hv
  have h_embed_eq : F.embed (h_rep : F.H) = lpTwoCompactDiagCLM h_vec := by
    have h1 : F.embed (h_rep : F.H) = (u_rep : ℓ^2(ℕ, ℝ)) :=
      (F.coe_subspaceEquiv_apply n h_rep).symm
    exact h1.trans hveq.symm
  have hvec_norm_eq : ‖h_vec‖ = ‖h_rep‖ := by
    have hinj : hv = (h_rep : F.H) :=
      F.injective_embed (hveq.trans (F.coe_subspaceEquiv_apply n h_rep).symm)
    have h1 : ‖hv‖ = ‖h_rep‖ := by rw [← Submodule.norm_coe, ← hinj]
    exact h1
  rw [h_embed_eq]
  let w : ℓ^2(ℕ, ℝ) := lpTwoQuarterDiagCLM (lpTwoCompactDiagCLM h_vec)
  change g_zn w ≤ (2 * (4 : ℝ)⁻¹ ^ n) * ‖h_rep‖
  have hwn : w n = 0 := by
    have hhn : h_vec n = 0 :=
      apply_eq_zero_of_mem_lpTwoCoordSubspace hhv le_rfl
    simp [w, hhn]
  let e_pred : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1
  have hR_e : rightShiftCLM e_pred = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 := by
    ext k; cases k with
    | zero =>
      have hn0 : 0 ≠ n := by omega
      simp [lp.single_apply, hn0]
    | succ m =>
      by_cases hmn : m + 1 = n
      · have hm_eq : m = n - 1 := by omega
        rw [rightShiftCLM_apply_succ, hmn, hm_eq]
        simp [e_pred, lp.single_apply]
      · have hm_ne : m ≠ n - 1 := by omega
        rw [rightShiftCLM_apply_succ]
        simp [e_pred, lp.single_apply, hm_ne, hmn]
  have hL_e : leftShiftCLM e_pred = lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 2) 1 := by
    ext k
    rw [leftShiftCLM_apply]
    by_cases hkn : k = n - 2
    · subst hkn
      have hk1 : n - 2 + 1 = n - 1 := by omega
      rw [hk1]
      simp [e_pred, lp.single_apply]
    · have hk_ne : k + 1 ≠ n - 1 := by omega
      simp [e_pred, lp.single_apply, hk_ne, hkn]
  have hval : g_zn w =
      -(1 / 4 : ℝ) * w (n - 2) + ε * ((4 : ℝ)⁻¹ ^ n * w (n - 1)) := by
    change (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM e_pred) +
      ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM e_pred)) w = _
    rw [add_apply, smul_apply, smul_eq_mul, dualityMap_lpTwo_eq,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      skewShiftCLM_def, sub_apply, smul_apply,
      hR_e, hL_e, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      lp.inner_single_left, lp.inner_single_left, hwn]
    have hq_e : lpTwoQuarterDiagCLM e_pred =
        (4 : ℝ)⁻¹ ^ n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1 := by
      ext k
      by_cases hkn : k = n - 1
      · subst hkn
        have hk1 : n - 1 + 1 = n := by omega
        simp [e_pred, lp.single_apply, hk1]
      · simp [e_pred, lp.single_apply, hkn]
    rw [hq_e, inner_smul_left, RCLike.conj_to_real, lp.inner_single_left]
    simp only [RCLike.inner_apply, conj_trivial, mul_one, zero_sub]
    ring
  have hw_n2 : |(1 / 4 : ℝ) * w (n - 2)| ≤ (4 : ℝ)⁻¹ ^ n * ‖h_rep‖ := by
    have hpow : (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ (n - 2 + 1) = (4 : ℝ)⁻¹ ^ n := by
      have hk : n - 2 + 1 + 1 = n := by omega
      rw [one_div, ← pow_succ' (4 : ℝ)⁻¹ (n - 2 + 1), hk]
    have hcoord : |h_vec (n - 2)| ≤ ‖h_rep‖ := by
      rw [← hvec_norm_eq]
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h_vec (n - 2)
    have hinv_le : (((n - 2 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 (n - 2))
    simp only [w, lpTwoQuarterDiagCLM_apply, lpTwoCompactDiagCLM_apply]
    have hrew : (1 / 4 : ℝ) * ((4 : ℝ)⁻¹ ^ (n - 2 + 1) *
        ((((n - 2 : ℕ) : ℝ) + 1)⁻¹ * h_vec (n - 2))) =
        (4 : ℝ)⁻¹ ^ n * ((((n - 2 : ℕ) : ℝ) + 1)⁻¹ * h_vec (n - 2)) := by
      rw [← mul_assoc, hpow]
    rw [hrew, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n - 2 : ℕ) : ℝ) + 1)⁻¹)]
    have h1 : (((n - 2 : ℕ) : ℝ) + 1)⁻¹ * |h_vec (n - 2)| ≤ 1 * ‖h_rep‖ :=
      mul_le_mul hinv_le hcoord (abs_nonneg _) zero_le_one
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n)
  have hw_n1 : |ε * ((4 : ℝ)⁻¹ ^ n * w (n - 1))| ≤ (4 : ℝ)⁻¹ ^ n * ‖h_rep‖ := by
    have hcoord : |h_vec (n - 1)| ≤ ‖h_rep‖ := by
      rw [← hvec_norm_eq]
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h_vec (n - 1)
    have hfac_le : ε * (4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 := by
      have hp1 : (4 : ℝ)⁻¹ ^ (n - 1 + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      have hp2 : (((n - 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 (n - 1))
      have hp12 : (4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 := by
        simpa only [one_mul] using mul_le_mul hp1 hp2 (by positivity) zero_le_one
      calc
        ε * (4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹ =
            ε * ((4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹) := by ring
        _ ≤ 1 * 1 := mul_le_mul hε.2 hp12 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    simp only [w, lpTwoQuarterDiagCLM_apply, lpTwoCompactDiagCLM_apply]
    have hrew : ε * ((4 : ℝ)⁻¹ ^ n * ((4 : ℝ)⁻¹ ^ (n - 1 + 1) *
        ((((n - 1 : ℕ) : ℝ) + 1)⁻¹ * h_vec (n - 1)))) =
        (4 : ℝ)⁻¹ ^ n * ((ε * (4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹) *
          h_vec (n - 1)) := by ring
    have hfac_nn : 0 ≤ ε * (4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹ :=
      mul_nonneg (mul_nonneg hε0 (by positivity)) (by positivity)
    rw [hrew, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n),
      abs_of_nonneg hfac_nn]
    have hprod : (ε * (4 : ℝ)⁻¹ ^ (n - 1 + 1) * (((n - 1 : ℕ) : ℝ) + 1)⁻¹) *
        |h_vec (n - 1)| ≤ 1 * ‖h_rep‖ :=
      mul_le_mul hfac_le hcoord (abs_nonneg _) zero_le_one
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n)
  rw [hval]
  calc
    -(1 / 4 : ℝ) * w (n - 2) + ε * ((4 : ℝ)⁻¹ ^ n * w (n - 1)) ≤
        |(1 / 4 : ℝ) * w (n - 2)| + |ε * ((4 : ℝ)⁻¹ ^ n * w (n - 1))| := by
      have h1 : -(1 / 4 : ℝ) * w (n - 2) ≤ |(1 / 4 : ℝ) * w (n - 2)| := by
        simpa only [neg_mul] using neg_le_abs ((1 / 4 : ℝ) * w (n - 2))
      linarith [le_abs_self (ε * ((4 : ℝ)⁻¹ ^ n * w (n - 1)))]
    _ ≤ (4 : ℝ)⁻¹ ^ n * ‖h_rep‖ + (4 : ℝ)⁻¹ ^ n * ‖h_rep‖ := add_le_add hw_n2 hw_n1
    _ = (2 * (4 : ℝ)⁻¹ ^ n) * ‖h_rep‖ := by ring

/-- **Refutation of Lemma 2.1 (`main.tex`, lines 204–210) without `IsBoundedBelowCLM i`**:
for $F = \text{`lpTwoBrowderTonFiltration`}$, the injective compact dense-range embedding
$i = \text{`lpTwoQuarterDiagCLM`}$, the bounded $i$-maximal monotone operator
$T = \text{`skewShiftOp`}$, every $\varepsilon \in [0, 1]$ (where
$0 \notin \mathrm{cl}\, T^\varepsilon(\partial B_1(0))$), and the filtration-calibrated tolerance
sequence $\varepsilon_n = \text{`quarticEpsSeq`}\ n$ (satisfying
$\varepsilon_n \cdot \text{`filtrationScale`}\ F\ n \to 0$), every filtration level $n \ge 8$
admits a continuous map $f_n : Y_n \to Y_n$ that is simultaneously an `IsHilbertEpsSelection` and
an `IsEpsSelection` of $T_n$ at tolerance $\varepsilon_n$, yet its finite-rank regularization
$\tilde{T}_{n, \varepsilon_n}(z_n) = f_n(z_n) + \varepsilon J_n(z_n)$ vanishes at a boundary point
$z_n \in \partial D_n$. -/
theorem exists_hilbertEpsSelection_frontier_zero_skewShiftOp {n : ℕ} (hn : 8 ≤ n)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (f : lpTwoBrowderTonFiltration.subspace n → lpTwoBrowderTonFiltration.subspace n)
      (z : lpTwoBrowderTonFiltration.subspace n),
      IsHilbertEpsSelection lpTwoBrowderTonFiltration n
        (fun x ↦ lpTwoBrowderTonFiltration.approxMap lpTwoQuarterDiagCLM n skewShiftOp x.1)
        (quarticEpsSeq n) f ∧
      IsEpsSelection
        (fun x : lpTwoBrowderTonFiltration.subspace n ↦
          lpTwoBrowderTonFiltration.approxMap lpTwoQuarterDiagCLM n skewShiftOp (x : ℓ^2(ℕ, ℝ)))
        (quarticEpsSeq n) f ∧
      z ∈ frontier (lpTwoBrowderTonFiltration.slice n (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) ∧
      regApproxMap lpTwoBrowderTonFiltration lpTwoQuarterDiagCLM n f ε z = 0 := by
  let F := lpTwoBrowderTonFiltration
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let r : ℝ := 2 * (4 : ℝ)⁻¹ ^ n
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < quarticEpsSeq n := by
    rw [quarticEpsSeq_def]
    have hpow := two_mul_add_one_pow_four_lt_four_pow hn
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 4 := by positivity
    have hdiv : 2 / (4 : ℝ) ^ n < 1 / ((n : ℝ) + 1) ^ 4 := by
      rw [div_lt_div_iff₀ h4_pos hn_pos, one_mul]
      exact hpow
    calc
      r = 2 / (4 : ℝ) ^ n := by dsimp [r]; rw [inv_pow, div_eq_mul_inv]
      _ < 1 / ((n : ℝ) + 1) ^ 4 := hdiv
      _ = ((n : ℝ) + 1)⁻¹ ^ 4 := by rw [one_div, inv_pow]
  let Tn : F.subspace n → F.subspace n := fun x ↦
    F.approxDual lpTwoQuarterDiagCLM n
      (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM (x : ℓ^2(ℕ, ℝ))))
  have hTn_cont : Continuous Tn :=
    (F.approxDual lpTwoQuarterDiagCLM n).continuous.comp
      ((InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).continuous.comp
        (skewShiftCLM.continuous.comp continuous_subtype_val))
  let Jn : F.subspace n → F.subspace n :=
    fun x ↦ F.approxDuality lpTwoQuarterDiagCLM n (x : ℓ^2(ℕ, ℝ))
  have hJn_cont : Continuous Jn :=
    (F.continuous_approxDuality lpTwoQuarterDiagCLM n).comp continuous_subtype_val
  let Rn : F.subspace n → F.subspace n := fun x ↦ Tn x + ε • Jn x
  have hRn_cont : Continuous Rn := hTn_cont.add (hJn_cont.const_smul ε)
  have hHnorm_cont : Continuous (fun x : F.subspace n ↦ F.hilbertNorm n (Rn x)) :=
    ((F.subspaceEquiv n).symm.continuous.comp hRn_cont).norm
  let f : F.subspace n → F.subspace n :=
    fun x ↦ Tn x - (r / max r (F.hilbertNorm n (Rn x))) • Rn x
  have hf_cont : Continuous f :=
    hTn_cont.sub (((continuous_const.div (continuous_const.max hHnorm_cont)
      fun _ ↦ (hr_pos.trans_le (le_max_left _ _)).ne')).smul hRn_cont)
  have hdiff_H (x : F.subspace n) : F.hilbertNorm n (f x - Tn x) ≤ r := by
    have hsub : f x - Tn x = -((r / max r (F.hilbertNorm n (Rn x))) • Rn x) := by
      dsimp [f]; abel
    rw [hsub, F.hilbertNorm_def, map_neg, norm_neg, map_smul, norm_smul, ← F.hilbertNorm_def]
    have hnn : 0 ≤ r / max r (F.hilbertNorm n (Rn x)) :=
      div_nonneg hr_pos.le (hr_pos.le.trans (le_max_left _ _))
    rw [Real.norm_of_nonneg hnn, div_mul_eq_mul_div,
      div_le_iff₀ (hr_pos.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr_pos.le
  have hembed_le_one (u : F.subspace n) : ‖u‖ ≤ F.hilbertNorm n u := by
    obtain ⟨hv, hhv, hveq⟩ := F.mem_subspace_iff.mp u.2
    have hu_equiv : (F.subspaceEquiv n).symm u = ⟨hv, hhv⟩ := by
      apply (F.subspaceEquiv n).injective
      rw [(F.subspaceEquiv n).apply_symm_apply]
      exact Subtype.ext hveq.symm
    let hv' : ℓ^2(ℕ, ℝ) := hv
    have hnorm_rhs : F.hilbertNorm n u = ‖hv'‖ := by
      rw [F.hilbertNorm_def, hu_equiv]
      rfl
    have hnorm_lhs : ‖u‖ = ‖lpTwoCompactDiagCLM hv'‖ := by
      rw [← Submodule.norm_coe, ← hveq]
      rfl
    rw [hnorm_lhs, hnorm_rhs]
    refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
    rw [lpTwoCompactDiagCLM_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 k))
  let zn := skewFrontierSliceElem n hn1
  refine ⟨f, zn, ?_, ?_, skewFrontierSliceElem_mem_frontier hn1, ?_⟩
  · refine isHilbertEpsSelection_iff.mpr ⟨hf_cont, fun x ↦ ⟨x, Tn x, ?_, ?_, ?_⟩⟩
    · exact F.mem_approxMap_iff.mpr ⟨_, by simp [skewShiftOp_def], rfl⟩
    · rw [sub_self, F.hilbertNorm_zero]; exact quarticEpsSeq_pos n
    · exact (hdiff_H x).trans_lt hr_lt
  · refine ⟨hf_cont, fun x ↦ ⟨x, Tn x,
      F.mem_approxMap_iff.mpr ⟨_, by simp [skewShiftOp_def], rfl⟩, ?_, ?_⟩⟩
    · rw [sub_self, norm_zero]; exact quarticEpsSeq_pos n
    · exact ((hembed_le_one (f x - Tn x)).trans (hdiff_H x)).trans_lt hr_lt
  · have hRn_eq : Rn zn = F.approxDual lpTwoQuarterDiagCLM n
        (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (skewShiftCLM (zn : ℓ^2(ℕ, ℝ))) +
          ε • NormedSpace.dualityMap ℝ (lpTwoQuarterDiagCLM (zn : ℓ^2(ℕ, ℝ)))) := by
      dsimp [Rn, Tn, Jn]
      rw [F.approxDuality_apply, map_add, map_smul]
    have hRn_le : F.hilbertNorm n (Rn zn) ≤ r := by
      rw [hRn_eq]
      exact hilbertNorm_regSkew_frontier_le hn2 hε
    have hmax : max r (F.hilbertNorm n (Rn zn)) = r := max_eq_left hRn_le
    rw [regApproxMap_apply]
    change (Tn zn - (r / max r (F.hilbertNorm n (Rn zn))) • Rn zn) + ε • Jn zn = 0
    rw [hmax, div_self hr_pos.ne', one_smul]
    dsimp [Rn]
    abel

end NonClosedRangeCounterexample

/-! ### Part 2: Hahn–Banach density necessity for bounded fibers in $X^*$ -/

section HahnBanachDensity

/-- **Hahn–Banach density theorem for $i$-maximal monotone maps**: if $T : Y \to 2^{X^*}$ is
maximal monotone along $i : Y \toL[\mathbb{R}] X$ and possesses at least one bounded fiber
$T(y_0) \subseteq X^*$, then `i` necessarily has dense range in `X` (because any nonzero continuous
linear functional vanishing on $i(Y)$ adds an unbounded line $f_0 + \mathbb{R}\psi$ to every fiber
of $T$). -/
theorem denseRange_of_isMaximalMonotoneAlong_of_isBounded_fiber
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T)
    {y₀ : Y} (hbdd : Bornology.IsBounded (T y₀)) :
    DenseRange i := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun x₀ ↦ ?_
  by_contra hx₀
  have hconv : Convex ℝ (closure (Set.range i)) := by
    have himg : Set.range i = i.toLinearMap '' Set.univ := Set.image_univ.symm
    rw [himg]
    exact (convex_univ.linear_image i.toLinearMap).closure
  obtain ⟨ψ, u, hψ_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point hconv isClosed_closure hx₀
  have h0_mem : (0 : X) ∈ closure (Set.range i) := subset_closure ⟨0, map_zero i⟩
  have hu_pos : 0 < u := by simpa only [map_zero] using hψ_lt 0 h0_mem
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at hu_lt
    exact lt_irrefl 0 (hu_pos.trans hu_lt)
  have hψ_norm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
  have hψ_ann : ∀ z : Y, ψ (i z) = 0 := by
    intro z
    by_contra hne
    let c : ℝ := u / ψ (i z)
    have hc_mem : c • i z ∈ closure (Set.range i) :=
      subset_closure ⟨c • z, map_smul i c z⟩
    have hlt := hψ_lt (c • i z) hc_mem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  obtain ⟨f₀, hf₀⟩ := (isMaximalMonotoneAlong_iff.mp hT).2 y₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let c : ℝ := (max C 0 + ‖f₀‖ + 1) / ‖ψ‖
  have hmem_c : f₀ + c • ψ ∈ T y₀ := by
    refine (isMaximalMonotoneAlong_iff.mp hT).1.2 fun {y f} hf ↦ ?_
    have hm := hT.isMonotoneAlong hf hf₀
    have hann := hψ_ann (y - y₀)
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hann, mul_zero, add_zero] at hm ⊢
    exact hm
  have hle_C : ‖f₀ + c • ψ‖ ≤ max C 0 := (hC _ hmem_c).trans (le_max_left C 0)
  have hc_pos : 0 < c := div_pos (by positivity) hψ_norm_pos
  have hc_norm : ‖c • ψ‖ = max C 0 + ‖f₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hψ_norm_pos.ne']
  have htri : ‖c • ψ‖ ≤ ‖f₀ + c • ψ‖ + ‖f₀‖ := by
    simpa [add_comm] using norm_sub_le (c • ψ + f₀) f₀
  linarith

/-- Any locally bounded $i$-maximal monotone operator $T : Y \to 2^{X^*}$ forces `DenseRange i`. -/
theorem denseRange_of_isMaximalMonotoneAlong_of_isLocallyBoundedMap
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) :
    DenseRange i :=
  denseRange_of_isMaximalMonotoneAlong_of_isBounded_fiber hT (hbdd.isBounded_apply 0)

/-- Along any non-dense embedding $i : Y \toL[\mathbb{R}] X$ (in particular any proper closed
subspace inclusion $Y \subsetneq X$), no $i$-maximal monotone operator $T : Y \to 2^{X^*}$ is
locally bounded in $X^*$. -/
theorem not_isLocallyBoundedMap_of_isMaximalMonotoneAlong_of_not_denseRange
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} (hnot_dense : ¬ DenseRange i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T) :
    ¬ IsLocallyBoundedMap T :=
  fun hbdd ↦ hnot_dense (denseRange_of_isMaximalMonotoneAlong_of_isLocallyBoundedMap hT hbdd)

/-- When `Y` is complete, combining `IsBoundedBelowCLM i`, `IsMaximalMonotoneAlong i T`, and
`IsLocallyBoundedMap T` forces `Function.Surjective i` (closed range plus dense range). -/
theorem surjective_of_isBoundedBelowCLM_of_isMaximalMonotoneAlong_of_isLocallyBoundedMap
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) :
    Function.Surjective i := by
  have hdense := denseRange_of_isMaximalMonotoneAlong_of_isLocallyBoundedMap hT hbdd
  obtain ⟨c, hc, hbound⟩ := isBoundedBelowCLM_iff.mp hi
  intro x
  obtain ⟨_, hseq_mem, hseq_lim⟩ :=
    mem_closure_iff_seq_limit.mp (denseRange_iff_closure_range.mp hdense ▸ Set.mem_univ x)
  choose u hu_eq using hseq_mem
  have himg_lim : Tendsto (fun n ↦ i (u n)) atTop (𝓝 x) := by
    simpa only [hu_eq] using hseq_lim
  have hcauchy_u : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp himg_lim.cauchySeq (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at hmn
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left ((hbound (u m - u n)).trans_lt hmn) hc.le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  exact ⟨y, tendsto_nhds_unique ((i.continuous.tendsto y).comp hy) himg_lim⟩

end HahnBanachDensity

/-! ### Part 3: Unbounded maximal monotone witness on $\ell^2(\mathbb{N}; \mathbb{R})$ -/

section UnboundedSectionThreeWitness

/-- Continuous monotone deadzone ramp $\psi(t) = \max(0, 2t - 1) + \min(0, 2t + 1)$, vanishing on
$[-1/2, 1/2]$ and satisfying $\psi(1) = 1$. -/
def deadzoneRamp (t : ℝ) : ℝ := max 0 (2 * t - 1) + min 0 (2 * t + 1)

theorem deadzoneRamp_def (t : ℝ) :
    deadzoneRamp t = max 0 (2 * t - 1) + min 0 (2 * t + 1) := by
  unfold deadzoneRamp; rfl

/-- Continuity of `deadzoneRamp`. -/
theorem continuous_deadzoneRamp : Continuous deadzoneRamp := by
  unfold deadzoneRamp
  exact (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)).add
    (continuous_const.min ((continuous_const.mul continuous_id).add continuous_const))

/-- Monotonicity of `deadzoneRamp`. -/
theorem monotone_deadzoneRamp : Monotone deadzoneRamp := fun s t hst ↦ by
  rw [deadzoneRamp_def, deadzoneRamp_def]
  exact add_le_add (max_le_max le_rfl (by linarith)) (min_le_min le_rfl (by linarith))

/-- `deadzoneRamp t = 0` whenever `|t| ≤ 1 / 2`. -/
theorem deadzoneRamp_eq_zero_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    deadzoneRamp t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [deadzoneRamp_def, max_eq_left (by linarith), min_eq_left (by linarith), add_zero]

@[simp] theorem deadzoneRamp_zero : deadzoneRamp 0 = 0 :=
  deadzoneRamp_eq_zero_of_abs_le_half (by norm_num)

@[simp] theorem deadzoneRamp_one : deadzoneRamp 1 = 1 := by
  rw [deadzoneRamp_def]; norm_num

private lemma eventually_abs_coord_lt (x : ℓ^2(ℕ, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, |x k| < δ := by
  have hs : Summable (fun k : ℕ ↦ (x k) ^ 2) := by
    simpa [RCLike.inner_apply, sq] using lp.summable_inner (𝕜 := ℝ) x x
  filter_upwards [hs.tendsto_atTop_zero.eventually (Iio_mem_nhds (sq_pos_of_pos hδ))] with k hk
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by simpa using hk) hδ.le)

private lemma memℓp_scaledDeadzone (x : ℓ^2(ℕ, ℝ)) :
    Memℓp (fun k : ℕ ↦ (k : ℝ) * deadzoneRamp (x k)) 2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_abs_coord_lt x (by norm_num : (0 : ℝ) < 1 / 2))
  refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_)
  have hkn : N ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
  have hz : deadzoneRamp (x k) = 0 := deadzoneRamp_eq_zero_of_abs_le_half (hN k hkn).le
  rw [hz, mul_zero, norm_zero, Real.zero_rpow (by norm_num)]

/-- Nonlinear continuous monotone operator $G : \ell^2(\mathbb{N}; \mathbb{R}) \to
\ell^2(\mathbb{N}; \mathbb{R})$ with coordinates $(G x)_k = x_k + k\,\psi(x_k)$. -/
noncomputable def unboundedSuperlinearVec (x : ℓ^2(ℕ, ℝ)) : ℓ^2(ℕ, ℝ) :=
  x + ⟨fun k : ℕ ↦ (k : ℝ) * deadzoneRamp (x k), memℓp_scaledDeadzone x⟩

@[simp, grind =] theorem unboundedSuperlinearVec_apply (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    unboundedSuperlinearVec x k = x k + (k : ℝ) * deadzoneRamp (x k) := by
  unfold unboundedSuperlinearVec; rfl

@[simp] theorem unboundedSuperlinearVec_zero : unboundedSuperlinearVec 0 = 0 := by
  ext k; simp

private lemma sum_range_single_apply (x : ℓ^2(ℕ, ℝ)) (d m : ℕ) :
    (∑ k ∈ Finset.range d,
      ((k : ℝ) * deadzoneRamp (x k)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) m =
    ∑ k ∈ Finset.range d,
      ((k : ℝ) * deadzoneRamp (x k)) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 m) := by
  induction d with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

private lemma unboundedSuperlinearVec_eq_finset_sum {x : ℓ^2(ℕ, ℝ)} {N : ℕ}
    (hN : ∀ k ≥ N, |x k| ≤ 1 / 2) :
    unboundedSuperlinearVec x =
      x + ∑ k ∈ Finset.range N,
        ((k : ℝ) * deadzoneRamp (x k)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 := by
  ext m
  simp only [unboundedSuperlinearVec_apply, lp.coeFn_add, Pi.add_apply]
  congr 1
  rw [sum_range_single_apply]
  by_cases hmn : m < N
  · rw [Finset.sum_eq_single m]
    · simp [lp.single_apply]
    · intro k _ hkm; simp [lp.single_apply, hkm.symm]
    · intro hm_not; exact False.elim (hm_not (Finset.mem_range.mpr hmn))
  · have hz : deadzoneRamp (x m) = 0 := deadzoneRamp_eq_zero_of_abs_le_half (hN m (by omega))
    rw [hz, mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmk : m ≠ k := by have := Finset.mem_range.mp hk; omega
    simp [lp.single_apply, hmk]

/-- Norm-to-norm continuity of `unboundedSuperlinearVec` on $\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem continuous_unboundedSuperlinearVec : Continuous unboundedSuperlinearVec := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_abs_coord_lt x₀ (by norm_num : (0 : ℝ) < 1 / 4))
  have hcoord_cont (k : ℕ) : Continuous (fun x : ℓ^2(ℕ, ℝ) ↦ x k) := by
    have heq : (fun x : ℓ^2(ℕ, ℝ) ↦ x k) =
        fun x ↦ inner ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) x := by
      ext x; simp [lp.inner_single_left]
    rw [heq]
    exact continuous_const.inner continuous_id
  have hsum_cont (s : Finset ℕ) : Continuous (fun x : ℓ^2(ℕ, ℝ) ↦
      ∑ k ∈ s, ((k : ℝ) * deadzoneRamp (x k)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_const.mul (continuous_deadzoneRamp.comp (hcoord_cont a))).smul
        continuous_const)).add ih
  let g : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ) := fun x ↦
    x + ∑ k ∈ Finset.range N,
      ((k : ℝ) * deadzoneRamp (x k)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1
  have hg_cont : Continuous g := continuous_id.add (hsum_cont (Finset.range N))
  refine (hg_cont.continuousAt (x := x₀)).congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  have hx_dist : ‖x - x₀‖ < 1 / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  refine (unboundedSuperlinearVec_eq_finset_sum fun k hk ↦ ?_).symm
  have hk_diff : |x k - x₀ k| ≤ ‖x - x₀‖ := by
    simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x - x₀) k
  have hk0 := hN k hk
  have htri : |x k| ≤ |x k - x₀ k| + |x₀ k| := by
    simpa using abs_add_le (x k - x₀ k) (x₀ k)
  linarith

/-- Dual-valued operator $A : \ell^2(\mathbb{N}; \mathbb{R}) \to (\ell^2(\mathbb{N}; \mathbb{R}))^*$
associated with `unboundedSuperlinearVec`. -/
noncomputable def unboundedSuperlinearDual (x : ℓ^2(ℕ, ℝ)) : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
  InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (unboundedSuperlinearVec x)

theorem unboundedSuperlinearDual_def (x : ℓ^2(ℕ, ℝ)) :
    unboundedSuperlinearDual x =
      InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (unboundedSuperlinearVec x) := by
  unfold unboundedSuperlinearDual; rfl

/-- Demicontinuity of `unboundedSuperlinearDual`. -/
theorem isDemicontinuous_unboundedSuperlinearDual :
    IsDemicontinuous unboundedSuperlinearDual := by
  rw [isDemicontinuous_iff]
  have hnorm_cont : Continuous unboundedSuperlinearDual := by
    unfold unboundedSuperlinearDual
    exact (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).continuous.comp continuous_unboundedSuperlinearVec
  have hw_cont : Continuous (fun x : ℓ^2(ℕ, ℝ) ↦
      StrongDual.toWeakDual (unboundedSuperlinearDual x)) :=
    WeakDual.continuous_of_continuous_eval fun y ↦
      (ContinuousLinearMap.apply ℝ ℝ y).continuous.comp hnorm_cont
  exact fun x x₀ hx ↦ (hw_cont.tendsto x₀).comp hx

/-- Monotonicity (`IsMonotoneOnSpace`) of `x ↦ {unboundedSuperlinearDual x}` on
$\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem isMonotoneOnSpace_unboundedSuperlinearDual :
    IsMonotoneOnSpace (fun x : ℓ^2(ℕ, ℝ) ↦ ({unboundedSuperlinearDual x} : Set _)) := by
  rw [isMonotoneOnSpace_def, isMonotoneAlong_iff]
  intro x fx hfx y fy hfy
  rw [Set.mem_singleton_iff] at hfx hfy
  subst hfx hfy
  obtain ⟨Nx, hNx⟩ := Filter.eventually_atTop.mp
    (eventually_abs_coord_lt x (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Ny, hNy⟩ := Filter.eventually_atTop.mp
    (eventually_abs_coord_lt y (by norm_num : (0 : ℝ) < 1 / 2))
  let N := max Nx Ny
  have hx_eq := unboundedSuperlinearVec_eq_finset_sum (N := N) fun k hk ↦
    (hNx k ((le_max_left Nx Ny).trans hk)).le
  have hy_eq := unboundedSuperlinearVec_eq_finset_sum (N := N) fun k hk ↦
    (hNy k ((le_max_right Nx Ny).trans hk)).le
  rw [ContinuousLinearMap.id_apply, unboundedSuperlinearDual_def, unboundedSuperlinearDual_def,
    ← map_sub, InnerProductSpace.toDual_apply_apply, hx_eq, hy_eq]
  have hsub : (x + ∑ k ∈ Finset.range N,
        ((k : ℝ) * deadzoneRamp (x k)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) -
      (y + ∑ k ∈ Finset.range N,
        ((k : ℝ) * deadzoneRamp (y k)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) =
      (x - y) + ∑ k ∈ Finset.range N,
        ((k : ℝ) * (deadzoneRamp (x k) - deadzoneRamp (y k))) •
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_smul, ← mul_sub]
  rw [hsub, inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [inner_smul_left, RCLike.conj_to_real, lp.inner_single_left, RCLike.inner_apply,
    conj_trivial, mul_one, lp.coeFn_sub, Pi.sub_apply, mul_assoc]
  refine mul_nonneg (Nat.cast_nonneg k) ?_
  rcases le_total (y k) (x k) with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr (monotone_deadzoneRamp hle)) (sub_nonneg.mpr hle)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (monotone_deadzoneRamp hle)) (sub_nonpos.mpr hle)

/-- Maximal monotonicity (`IsMaximalMonotoneOnSpace`) of `x ↦ {unboundedSuperlinearDual x}` on
$\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem isMaximalMonotoneOnSpace_unboundedSuperlinearDual :
    IsMaximalMonotoneOnSpace (fun x : ℓ^2(ℕ, ℝ) ↦ ({unboundedSuperlinearDual x} : Set _)) :=
  isMaximalMonotoneOnSpace_of_isDemicontinuous_monotone
    isDemicontinuous_unboundedSuperlinearDual isMonotoneOnSpace_unboundedSuperlinearDual

/-- Global norm coercivity `‖x‖ ≤ ‖unboundedSuperlinearDual x‖` on $\ell^2(\mathbb{N}; \mathbb{R})$.
-/
theorem norm_le_unboundedSuperlinearDual (x : ℓ^2(ℕ, ℝ)) :
    ‖x‖ ≤ ‖unboundedSuperlinearDual x‖ := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsq : ‖x‖ ^ 2 ≤ unboundedSuperlinearDual x x := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (eventually_abs_coord_lt x (by norm_num : (0 : ℝ) < 1 / 2))
    rw [unboundedSuperlinearDual_def, InnerProductSpace.toDual_apply_apply,
      unboundedSuperlinearVec_eq_finset_sum fun k hk ↦ (hN k hk).le,
      inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
    rw [inner_smul_left, RCLike.conj_to_real, lp.inner_single_left, RCLike.inner_apply,
      conj_trivial, mul_one, mul_assoc]
    refine mul_nonneg (Nat.cast_nonneg k) ?_
    rcases le_total 0 (x k) with h0 | h0
    · have hd : 0 ≤ deadzoneRamp (x k) := by
        simpa only [deadzoneRamp_zero] using monotone_deadzoneRamp h0
      exact mul_nonneg hd h0
    · have hd : deadzoneRamp (x k) ≤ 0 := by
        simpa only [deadzoneRamp_zero] using monotone_deadzoneRamp h0
      exact mul_nonneg_of_nonpos_of_nonpos hd h0
  have hupper : unboundedSuperlinearDual x x ≤ ‖unboundedSuperlinearDual x‖ * ‖x‖ :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using (unboundedSuperlinearDual x).le_opNorm x)
  have hmul : ‖x‖ * ‖x‖ ≤ ‖unboundedSuperlinearDual x‖ * ‖x‖ := by
    simpa only [sq] using hsq.trans hupper
  exact le_of_mul_le_mul_right hmul hx_pos

/-- `unboundedSuperlinearDual` is NOT bounded on bounded sets (`¬ IsBoundedMap`), since
$\|A(e_k)\| = k + 1 \to \infty$ on the closed unit ball $\overline{B}_1(0)$. -/
theorem not_isBoundedMap_unboundedSuperlinearDual :
    ¬ IsBoundedMap (fun x : ℓ^2(ℕ, ℝ) ↦ ({unboundedSuperlinearDual x} : Set _)) := by
  intro hbdd
  rw [isBoundedMap_iff] at hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hbdd (Metric.closedBall (0 : ℓ^2(ℕ, ℝ)) 1) Metric.isBounded_closedBall)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let ek : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1
  have hek_ball : ek ∈ Metric.closedBall (0 : ℓ^2(ℕ, ℝ)) 1 := by
    rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num), norm_one]
  have hmem : unboundedSuperlinearDual ek ∈
      setImage (fun x : ℓ^2(ℕ, ℝ) ↦ ({unboundedSuperlinearDual x} : Set _))
        (Metric.closedBall (0 : ℓ^2(ℕ, ℝ)) 1) :=
    mem_setImage_iff.mpr ⟨ek, hek_ball, Set.mem_singleton _⟩
  have hle := hC (unboundedSuperlinearDual ek) hmem
  rw [unboundedSuperlinearDual_def, LinearIsometryEquiv.norm_map] at hle
  have hk_coord : (k : ℝ) + 1 ≤ ‖unboundedSuperlinearVec ek‖ := by
    have hc := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (unboundedSuperlinearVec ek) k
    rw [unboundedSuperlinearVec_apply, lp.single_apply_self, deadzoneRamp_one, mul_one,
      Real.norm_of_nonneg (by positivity)] at hc
    linarith
  linarith

/-- Non-vacuous instantiation of the repaired Browder Surjectivity Theorem
(`surjective_of_demicontinuous_monotone_locallyBoundedPreimage`) on an infinite-dimensional Hilbert
space for an operator failing `IsBoundedMap`. -/
theorem surjective_unboundedSuperlinearDual :
    Function.Surjective unboundedSuperlinearDual := by
  refine surjective_of_demicontinuous_monotone_locallyBoundedPreimage
    isDemicontinuous_unboundedSuperlinearDual isMonotoneOnSpace_unboundedSuperlinearDual ?_
  intro y
  refine ⟨Metric.ball y 1, Metric.ball_mem_nhds y zero_lt_one, ?_⟩
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℓ^2(ℕ, ℝ))).mpr ⟨‖y‖ + 1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hd : ‖unboundedSuperlinearDual x - y‖ < 1 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have htri : ‖unboundedSuperlinearDual x‖ ≤ ‖unboundedSuperlinearDual x - y‖ + ‖y‖ := by
    simpa using norm_add_le (unboundedSuperlinearDual x - y) y
  linarith [norm_le_unboundedSuperlinearDual x]

/-- Non-vacuous instantiation of the repaired Rockafellar perturbation theorem
(`isMaximalMonotoneOnSpace_perturbDuality`) for an infinite-dimensional operator failing
`IsBoundedMap`. -/
theorem isMaximalMonotoneOnSpace_perturbDuality_unboundedSuperlinearDual
    {ε : ℝ} (hε : 0 < ε) :
    IsMaximalMonotoneOnSpace
      (perturbDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ))
        (fun x : ℓ^2(ℕ, ℝ) ↦ ({unboundedSuperlinearDual x} : Set _)) ε) :=
  isMaximalMonotoneOnSpace_perturbDuality isMaximalMonotoneOnSpace_unboundedSuperlinearDual hε

end UnboundedSectionThreeWitness

end Papers.arxiv_1805_07335

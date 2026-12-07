module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Nicole Gehring, Markus
   Schöberl, "On the Calculation of Differential Parametrizations for the Feedforward Control of
   an Euler-Bernoulli Beam", arXiv:1810.13276v1, https://arxiv.org/abs/1810.13276, DOI:
   https://doi.org/10.1007/978-3-030-79325-8_11. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_1810_13276.BeamAnsatz
public import Papers.arxiv_1810_13276.ConvolutionSequences

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Classification and Coefficient Recurrences of Even Formal Differential Parametrizations

This module formalizes the derivation and classification of even-order formal differential
parametrizations of the normalized Euler-Bernoulli beam:
- Explicit polynomial coefficient generators `coeffC`, `coeffD`, `coeffD0`, and input coefficient
  generator `coeffBetaEven` from a free design sequence `(c_{k,0})_{k \in \mathbb{N}}`.
- Single-step and closed-order coefficient recurrences for `c_{k,i}`, `d_{k,i}`, `c_{k,0}`, and
  `d_{k,0}`, together with the proof that `(alphaEvenOfC0 c0, coeffBetaEven c0)` is an even
  formal differential parametrization for every sequence `c0 : ℕ → ℝ`.
- Uniqueness of the discrete convolution representations for `(d_{k,0})_{k \in \mathbb{N}}` and
  `(\beta_{2k})_{k \in \mathbb{N}}` with kernels `beamEta` and `beamMu`.
- Uniqueness of an even formal differential parametrization from its quadratic Taylor coefficients
  `c_{k,0} = \frac{1}{2} \alpha_{2k}''(0)` and the resulting bijection `evenFormalDiffParamEquiv`
  between arbitrary real sequences `ℕ → ℝ` and even formal differential parametrizations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1810_13276

open Finset Filter Set Topology
open scoped BigOperators ContDiff Nat

/-! ### Private Combinatorial and Analytic Helpers -/

private lemma sum_triangular_swap (k : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - j + 1), f j i) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), f j i := by
  let S := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k
  have h1 : (∑ p ∈ S, f p.1 p.2) =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - j + 1), f j i := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : (Finset.range (k + 1)).filter (fun i ↦ j + i ≤ k) = Finset.range (k - j + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hsub]
  have h2 : (∑ p ∈ S, f p.1 p.2) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), f j i := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : (Finset.range (k + 1)).filter (fun j ↦ j + i ≤ k) = Finset.range (k - i + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hsub]
  exact h1.symm.trans h2

private lemma neg_one_pow_sub_mul_neg_one_pow {a b : ℕ} (hab : b ≤ a) :
    (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b = (-1 : ℝ) ^ a := by
  rw [← pow_add, Nat.sub_add_cancel hab]

private lemma choose_mod4_one_sub_zero_four_mul_succ (n : ℕ) :
    2 * ((∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j + 1) : ℝ)) -
          (∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j) : ℝ))) =
      (-1 : ℝ) ^ n * (4 : ℝ) ^ (n + 1) := by
  set N : ℕ := 4 * (n + 1)
  let S0 : ℂ := ∑ j ∈ Finset.range (n + 2), ((N.choose (4 * j) : ℂ))
  let S1 : ℂ := ∑ j ∈ Finset.range (n + 2), ((N.choose (4 * j + 1) : ℂ))
  let S2 : ℂ := ∑ j ∈ Finset.range (n + 2), ((N.choose (4 * j + 2) : ℂ))
  let S3 : ℂ := ∑ j ∈ Finset.range (n + 2), ((N.choose (4 * j + 3) : ℂ))
  have hsplit : ∀ z : ℂ, z ^ 4 = 1 →
      (1 + z) ^ N = S0 + z * S1 + z ^ 2 * S2 + z ^ 3 * S3 := by
    intro z hz4
    rw [add_comm (1 : ℂ) z, add_pow]
    simp only [one_pow, mul_one]
    have hpad : (∑ r ∈ Finset.range (N + 1), z ^ r * (N.choose r : ℂ)) =
        ∑ r ∈ Finset.range (4 * (n + 2)), z ^ r * (N.choose r : ℂ) := by
      refine Finset.sum_subset (Finset.range_mono (by dsimp only [N]; omega)) ?_
      intro r hr hnr
      simp only [Finset.mem_range, not_lt] at hr hnr
      have hgt : N < r := by dsimp only [N] at hnr ⊢; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    rw [hpad]
    have hrange : Finset.range (4 * (n + 2)) =
        (Finset.range (n + 2)).biUnion fun j ↦ {4 * j, 4 * j + 1, 4 * j + 2, 4 * j + 3} := by
      ext r
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        refine ⟨r / 4, by omega, ?_⟩
        omega
      · rintro ⟨j, hj, hmem⟩
        omega
    have hdisj : ((Finset.range (n + 2) : Set ℕ)).PairwiseDisjoint
        fun j ↦ ({4 * j, 4 * j + 1, 4 * j + 2, 4 * j + 3} : Finset ℕ) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
      omega
    rw [hrange, Finset.sum_biUnion hdisj]
    have hp0 : ∀ j : ℕ, z ^ (4 * j) = 1 := fun j ↦ by rw [pow_mul, hz4, one_pow]
    have hblock : ∀ j ∈ Finset.range (n + 2),
        (∑ r ∈ ({4 * j, 4 * j + 1, 4 * j + 2, 4 * j + 3} : Finset ℕ),
          z ^ r * (N.choose r : ℂ)) =
          (N.choose (4 * j) : ℂ) + z * (N.choose (4 * j + 1) : ℂ) +
            z ^ 2 * (N.choose (4 * j + 2) : ℂ) + z ^ 3 * (N.choose (4 * j + 3) : ℂ) := by
      intro j _
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
      have hp1 : z ^ (4 * j + 1) = z := by rw [pow_succ, hp0]; ring
      have hp2 : z ^ (4 * j + 2) = z ^ 2 := by
        rw [show 4 * j + 2 = (4 * j + 1) + 1 by omega, pow_succ, hp1]; ring
      have hp3 : z ^ (4 * j + 3) = z ^ 3 := by
        rw [show 4 * j + 3 = (4 * j + 2) + 1 by omega, pow_succ, hp2]; ring
      rw [hp0, hp1, hp2, hp3]
      ring
    rw [Finset.sum_congr rfl hblock]
    simp only [S0, S1, S2, S3, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (2 : ℂ) ^ N = S0 + S1 + S2 + S3 := by
    have h := hsplit 1 (by norm_num)
    norm_num at h
    exact h
  have hm1 : (0 : ℂ) = S0 - S1 + S2 - S3 := by
    have h := hsplit (-1) (by norm_num)
    have hN0 : N ≠ 0 := by omega
    simp only [add_neg_cancel, zero_pow hN0] at h
    linear_combination h
  have hI : (1 + Complex.I) ^ N = S0 + Complex.I * S1 - S2 - Complex.I * S3 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hI2]; norm_num
    have h := hsplit Complex.I hI4
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [hI2]; ring
    rw [hI2, hI3] at h
    linear_combination h
  have hIpow : (1 + Complex.I) ^ N = (-4 : ℂ) ^ (n + 1) := by
    have h4 : (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
      calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
        _ = (2 * Complex.I) ^ 2 := by
            congr 1
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = 4 * Complex.I ^ 2 := by ring
        _ = -4 := by rw [Complex.I_sq]; ring
    rw [show N = 4 * (n + 1) from rfl, pow_mul, h4]
  have hS0re : S0.re = ∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j) : ℝ) := by
    simp [S0, N]
  have hS1re : S1.re = ∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j + 1) : ℝ) := by
    simp [S1, N]
  have hS2re : S2.re = ∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j + 2) : ℝ) := by
    simp [S2, N]
  have hS3re : S3.re = ∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j + 3) : ℝ) := by
    simp [S3, N]
  have hS0im : S0.im = 0 := by simp [S0]
  have hS1im : S1.im = 0 := by simp [S1]
  have hS2im : S2.im = 0 := by simp [S2]
  have hS3im : S3.im = 0 := by simp [S3]
  have h1re := congrArg Complex.re h1
  have hm1re := congrArg Complex.re hm1
  have hIre := congrArg Complex.re (hI.symm.trans hIpow)
  have hIim := congrArg Complex.im (hI.symm.trans hIpow)
  have h4re : ((-4 : ℂ) ^ (n + 1)).re = (-4 : ℝ) ^ (n + 1) := by norm_cast
  have h4im : ((-4 : ℂ) ^ (n + 1)).im = 0 := by norm_cast
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, hS1im, hS3im, h4re, zero_mul, one_mul, sub_zero]
    at h1re hm1re hIre
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    hS0im, hS1im, hS2im, hS3im, h4im, zero_mul, one_mul, sub_zero] at hIim
  have hdiff : 2 * (S1.re - S0.re) = -(-4 : ℝ) ^ (n + 1) := by linarith
  rw [hS0re, hS1re] at hdiff
  calc 2 * ((∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j + 1) : ℝ)) -
        (∑ j ∈ Finset.range (n + 2), ((4 * (n + 1)).choose (4 * j) : ℝ)))
      = -(-4 : ℝ) ^ (n + 1) := hdiff
    _ = -((-1 : ℝ) * 4) ^ (n + 1) := by norm_num
    _ = -((-1 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1)) := by rw [mul_pow]
    _ = (-1 : ℝ) ^ n * (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma iteratedDeriv_eqOn_Icc_of_eqOn_Icc {f g : ℝ → ℝ}
    (hf : ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f z)
    (hg : ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g z)
    (hfg : ∀ z ∈ Set.Icc (0 : ℝ) 1, f z = g z) (m : ℕ) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv m f z = iteratedDeriv m g z := by
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv m f x = iteratedDeriv m g x := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun y hy ↦ hfg y (Ioo_subset_Icc_self hy)
    exact hev.iteratedDeriv_eq m
  have hcont_f : ContinuousOn (iteratedDeriv m f) (Set.Icc 0 1) := by
    intro z hz
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) z :=
      ContDiffAt.differentiableAt_iteratedFDeriv (hf z hz)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have h2 : ContinuousAt (iteratedDeriv m f) z :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ
        (fun _ : Fin m ↦ (1 : ℝ))).differentiableAt
          (x := iteratedFDeriv ℝ m f z)).continuousAt.comp h1.continuousAt
    exact h2.continuousWithinAt
  have hcont_g : ContinuousOn (iteratedDeriv m g) (Set.Icc 0 1) := by
    intro z hz
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) z :=
      ContDiffAt.differentiableAt_iteratedFDeriv (hg z hz)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have h2 : ContinuousAt (iteratedDeriv m g) z :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ
        (fun _ : Fin m ↦ (1 : ℝ))).differentiableAt
          (x := iteratedFDeriv ℝ m g z)).continuousAt.comp h1.continuousAt
    exact h2.continuousWithinAt
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · have hlim1 : Tendsto (iteratedDeriv m f) (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv m f 0)) :=
      ((hcont_f 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)).mono_left
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one))
    have hlim2 : Tendsto (iteratedDeriv m g) (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv m g 0)) :=
      ((hcont_g 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)).mono_left
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one))
    have hlim1' : Tendsto (iteratedDeriv m f) (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv m g 0)) :=
      hlim2.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun x hx ↦ (hIoo x hx).symm)
    exact tendsto_nhds_unique hlim1 hlim1'
  · rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · have hlim1 : Tendsto (iteratedDeriv m f) (𝓝[<] (1 : ℝ)) (𝓝 (iteratedDeriv m f 1)) :=
        ((hcont_f 1 ⟨zero_le_one, le_rfl⟩).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one))
      have hlim2 : Tendsto (iteratedDeriv m g) (𝓝[<] (1 : ℝ)) (𝓝 (iteratedDeriv m g 1)) :=
        ((hcont_g 1 ⟨zero_le_one, le_rfl⟩).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one))
      have hlim1' : Tendsto (iteratedDeriv m f) (𝓝[<] (1 : ℝ)) (𝓝 (iteratedDeriv m g 1)) :=
        hlim2.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          fun x hx ↦ (hIoo x hx).symm)
      exact tendsto_nhds_unique hlim1 hlim1'
    · exact hIoo z ⟨hz0, hz1⟩

/-! ### Coefficient Generators from the Free Design Sequence -/

/-- Discrete convolution generating the cubic coefficients `d_{k,0}` from the quadratic
coefficients `(c_{k,0})_{k \in \mathbb{N}}` via the kernel `beamEta`:
`coeffD0 c0 k = ∑_{i=0}^k η_{k-i} c_{i,0}`. -/
noncomputable def coeffD0 (c0 : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), beamEta (k - i) * c0 i

/-- Definitional unfolding for `coeffD0`. -/
theorem coeffD0_def (c0 : ℕ → ℝ) (k : ℕ) :
    coeffD0 c0 k = ∑ i ∈ Finset.range (k + 1), beamEta (k - i) * c0 i := by rfl

/-- Zeroth cubic coefficient `d_{0,0} = 0`. -/
@[simp, grind =]
theorem coeffD0_zero (c0 : ℕ → ℝ) : coeffD0 c0 0 = 0 := by
  simp [coeffD0, beamEta_zero]

/-- Discrete convolution generating the control-input coefficients `\beta_{2k}` from
`(c_{k,0})_{k \in \mathbb{N}}` via the kernel `beamMu`:
`coeffBetaEven c0 k = ∑_{i=0}^k μ_{k-i} c_{i,0}`. -/
noncomputable def coeffBetaEven (c0 : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), beamMu (k - i) * c0 i

/-- Definitional unfolding for `coeffBetaEven`. -/
theorem coeffBetaEven_def (c0 : ℕ → ℝ) (k : ℕ) :
    coeffBetaEven c0 k = ∑ i ∈ Finset.range (k + 1), beamMu (k - i) * c0 i := by rfl

/-- Zeroth control-input coefficient `\beta_0 = 2 c_{0,0}`. -/
@[simp, grind =]
theorem coeffBetaEven_zero (c0 : ℕ → ℝ) : coeffBetaEven c0 0 = 2 * c0 0 := by
  simp [coeffBetaEven, beamMu_zero]

/-- Explicit even-degree polynomial coefficient `c_{k,i} = (-1)^i \frac{2}{(4i+2)!} c_{k-i,0}`
generated from `(c_{k,0})_{k \in \mathbb{N}}`. -/
noncomputable def coeffC (c0 : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (2 / ((4 * i + 2).factorial : ℝ)) * c0 (k - i)

/-- Definitional unfolding for `coeffC`. -/
theorem coeffC_def (c0 : ℕ → ℝ) (k i : ℕ) :
    coeffC c0 k i = (-1 : ℝ) ^ i * (2 / ((4 * i + 2).factorial : ℝ)) * c0 (k - i) := by rfl

/-- Base index `i = 0` of `coeffC` recovers `c_{k,0}`. -/
@[simp, grind =]
theorem coeffC_zero (c0 : ℕ → ℝ) (k : ℕ) : coeffC c0 k 0 = c0 k := by
  norm_num [coeffC, Nat.factorial]

/-- Diagonal evaluation `c_{k,k} = (-1)^k \frac{2}{(4k+2)!} c_{0,0}`. -/
theorem coeffC_diag (c0 : ℕ → ℝ) (k : ℕ) :
    coeffC c0 k k = (-1 : ℝ) ^ k * (2 / ((4 * k + 2).factorial : ℝ)) * c0 0 := by
  simp [coeffC]

/-- Explicit odd-degree polynomial coefficient `d_{k,i} = (-1)^i \frac{6}{(4i+3)!} d_{k-i,0}`
generated from `(c_{k,0})_{k \in \mathbb{N}}`. -/
noncomputable def coeffD (c0 : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (6 / ((4 * i + 3).factorial : ℝ)) * coeffD0 c0 (k - i)

/-- Definitional unfolding for `coeffD`. -/
theorem coeffD_def (c0 : ℕ → ℝ) (k i : ℕ) :
    coeffD c0 k i =
      (-1 : ℝ) ^ i * (6 / ((4 * i + 3).factorial : ℝ)) * coeffD0 c0 (k - i) := by rfl

/-- Base index `i = 0` of `coeffD` recovers `d_{k,0}`. -/
@[simp, grind =]
theorem coeffD_zero (c0 : ℕ → ℝ) (k : ℕ) : coeffD c0 k 0 = coeffD0 c0 k := by
  norm_num [coeffD, Nat.factorial]

/-- Diagonal vanishing `d_{k,k} = 0` for all `k : ℕ`. -/
@[simp, grind =]
theorem coeffD_diag (c0 : ℕ → ℝ) (k : ℕ) : coeffD c0 k k = 0 := by
  simp [coeffD]

/-- Polynomial spatial profile family `\alpha_{2k}(z)` generated by a sequence
`c0 : ℕ → ℝ`. -/
noncomputable def alphaEvenOfC0 (c0 : ℕ → ℝ) : ℕ → ℝ → ℝ :=
  alphaEvenPoly (coeffC c0) (coeffD c0)

/-- Definitional unfolding for `alphaEvenOfC0`. -/
theorem alphaEvenOfC0_def (c0 : ℕ → ℝ) :
    alphaEvenOfC0 c0 = alphaEvenPoly (coeffC c0) (coeffD c0) := by rfl

/-! ### Coefficient Recurrences and Existence of Formal Parametrizations -/

/-- Single-step upward recurrence `c_{k+1, j+1} = -c_{k, j} \frac{(4j+2)!}{(4(j+1)+2)!}` for
even-degree polynomial coefficients. -/
theorem coeffC_recurrence_var1 (c0 : ℕ → ℝ) (k j : ℕ) :
    coeffC c0 (k + 1) (j + 1) =
      -coeffC c0 k j * (((4 * j + 2).factorial : ℝ) / ((4 * (j + 1) + 2).factorial : ℝ)) := by
  simp only [coeffC, Nat.add_sub_add_right, pow_succ]
  have h1 : ((4 * j + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((4 * (j + 1) + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

/-- Single-step upward recurrence `d_{k+1, j+1} = -d_{k, j} \frac{(4j+3)!}{(4(j+1)+3)!}` for
odd-degree polynomial coefficients. -/
theorem coeffD_recurrence_var1 (c0 : ℕ → ℝ) (k j : ℕ) :
    coeffD c0 (k + 1) (j + 1) =
      -coeffD c0 k j * (((4 * j + 3).factorial : ℝ) / ((4 * (j + 1) + 3).factorial : ℝ)) := by
  simp only [coeffD, Nat.add_sub_add_right, pow_succ]
  have h1 : ((4 * j + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((4 * (j + 1) + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

/-- Closed-order recurrence for `d_{k+1, 0}` in terms of `(c_{m,0})_{m \le k}` and
`(d_{m,0})_{m \le k}`. -/
theorem coeffD_zero_recurrence_var2 (c0 : ℕ → ℝ) (k : ℕ) :
    coeffD0 c0 (k + 1) =
      (1 / 6) * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i *
          (c0 (k - i) * (2 / ((4 * i + 3).factorial : ℝ)) +
            coeffD0 c0 (k - i) * (6 / ((4 * i + 4).factorial : ℝ))) := by
  rw [coeffD0_def, Finset.sum_range_succ, Nat.sub_self, beamEta_zero, zero_mul, add_zero]
  have hexp : ∀ j ∈ Finset.range (k + 1),
      beamEta (k + 1 - j) * c0 j =
        (-((-1 : ℝ) ^ (k + 1 - j)) / (3 * ((4 * (k + 1 - j) - 1).factorial : ℝ))) * c0 j -
          ∑ r ∈ Finset.Icc 1 (k + 1 - j),
            beamEta (k + 1 - j - r) * ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ)) * c0 j := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [beamEta_of_pos (by omega : 1 ≤ k + 1 - j), sub_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib]
  have hpart1 :
      (∑ j ∈ Finset.range (k + 1),
        (-((-1 : ℝ) ^ (k + 1 - j)) / (3 * ((4 * (k + 1 - j) - 1).factorial : ℝ))) * c0 j) =
      (1 / 6) * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (c0 (k - i) * (2 / ((4 * i + 3).factorial : ℝ))) := by
    rw [← Finset.sum_range_reflect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel]
    have hsub1 : k + 1 - (k - i) = i + 1 := by omega
    have hsub2 : 4 * (i + 1) - 1 = 4 * i + 3 := by omega
    rw [hsub1, hsub2, pow_succ]
    ring
  have hpart2 :
      -(∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.Icc 1 (k + 1 - j),
        beamEta (k + 1 - j - r) * ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ)) * c0 j) =
      (1 / 6) * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (coeffD0 c0 (k - i) * (6 / ((4 * i + 4).factorial : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    have hinner : ∀ j ∈ Finset.range (k + 1),
        -(∑ r ∈ Finset.Icc 1 (k + 1 - j),
          beamEta (k + 1 - j - r) * ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ)) * c0 j) =
        ∑ i ∈ Finset.range (k - j + 1),
          (-1 : ℝ) ^ i / ((4 * i + 4).factorial : ℝ) * (beamEta (k - i - j) * c0 j) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hIcc : Finset.Icc 1 (k + 1 - j) = (Finset.range (k - j + 1)).image (· + 1) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hr
          exact ⟨r - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩
          omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : k + 1 - j - (i + 1) = k - i - j := by omega
      have h4 : 4 * (i + 1) = 4 * i + 4 := by omega
      rw [hsub, h4, pow_succ]
      ring
    rw [Finset.sum_congr rfl hinner, sum_triangular_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeffD0_def, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [sub_eq_add_neg, hpart1, hpart2, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

private noncomputable def muKernel : ℕ → ℝ
  | 0 => 2
  | m + 1 =>
    (-1 : ℝ) ^ m * (2 * (4 * (m : ℝ) + 3) / ((4 * (m + 1)).factorial : ℝ)) +
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
          beamEta (m - i)

private lemma muKernel_conv_step (n : ℕ) :
    (∑ r ∈ Finset.range (n + 2),
      muKernel (n + 1 - r) * ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ))) =
    (4 : ℝ) ^ (n + 1) / ((4 * (n + 1)).factorial : ℝ) := by
  rw [Finset.sum_range_succ, Nat.sub_self]
  simp only [muKernel]
  have hsplit_sum :
      (∑ x ∈ Finset.range (n + 1),
        (match n + 1 - x with
          | 0 => (2 : ℝ)
          | m + 1 =>
            (-1 : ℝ) ^ m * (2 * (4 * (m : ℝ) + 3) / ((4 * (m + 1)).factorial : ℝ)) +
              ∑ i ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
                  beamEta (m - i)) *
          ((-1 : ℝ) ^ x / ((4 * x).factorial : ℝ))) =
      (∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - r) * (2 * (4 * ((n - r : ℕ) : ℝ) + 3) /
          ((4 * (n - r + 1)).factorial : ℝ)) *
          ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ))) +
      (∑ r ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1 - r),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            beamEta (n - r - i)) *
          ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    rw [hsub]
    dsimp only
    rw [add_mul]
  rw [hsplit_sum]
  have hsum_eta :
      (∑ r ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1 - r),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            beamEta (n - r - i)) *
          ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ))) =
      (-1 : ℝ) ^ (n + 1) * ∑ i ∈ Finset.range (n + 1),
        (2 * (4 * (i : ℝ) + 4) * (4 * ((n - i : ℕ) : ℝ))) /
          (((4 * i + 5).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ)) := by
    have hrew : ∀ r ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1 - r),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            beamEta (n - r - i)) *
          ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ)) =
        ∑ i ∈ Finset.range (n - r + 1),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            (beamEta (n - i - r) * ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ))) := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show n + 1 - r = n - r + 1 by omega, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show n - r - i = n - i - r by omega]
      ring
    rw [Finset.sum_congr rfl hrew, sum_triangular_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.mul_sum, sum_beamEta_mul_alt_inv_factorial (n - i)]
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) = -(-1 : ℝ) ^ (n + 1) := by
      rw [mul_comm, neg_one_pow_sub_mul_neg_one_pow hin, pow_succ]
      ring
    have hfac_ne : ((4 * (n - i)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac5_ne : ((4 * i + 5).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne, hfac5_ne]
    calc -((-1 : ℝ) ^ i * 6 * ((n - i : ℕ) : ℝ) * (-1 : ℝ) ^ (n - i))
        = -6 * ((n - i : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i)) := by ring
      _ = -6 * ((n - i : ℕ) : ℝ) * (-(-1 : ℝ) ^ (n + 1)) := by rw [hsign]
      _ = ((n - i : ℕ) : ℝ) * 3 * (-1 : ℝ) ^ (n + 1) * 2 := by ring
  rw [hsum_eta]
  set N : ℕ := 4 * (n + 1)
  have hN_fac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1_fac_ne : ((4 * n + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN_eq : N = (4 * n + 3) + 1 := by omega
  have hN_fac : (N.factorial : ℝ) = (N : ℝ) * ((4 * n + 3).factorial : ℝ) := by
    rw [hN_eq, Nat.factorial_succ, Nat.cast_mul]
  have hbin_S0 :
      (1 / (N.factorial : ℝ)) +
        (∑ r ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * (n + 1 - r)).factorial : ℝ) * ((4 * r).factorial : ℝ))) =
      (∑ j ∈ Finset.range (n + 2), (N.choose (4 * j) : ℝ)) / (N.factorial : ℝ) := by
    rw [Finset.sum_div,
      Finset.sum_range_succ' (fun j ↦ (N.choose (4 * j) : ℝ) / (N.factorial : ℝ)) (n + 1)]
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel]
    have hsub : n + 1 - (n - j) = j + 1 := by omega
    have hle : 4 * (j + 1) ≤ N := by omega
    have hNsub : N - 4 * (j + 1) = 4 * (n - j) := by omega
    rw [hsub]
    have hch : (N.choose (4 * (j + 1)) : ℝ) * ((4 * (j + 1)).factorial : ℝ) *
        ((4 * (n - j)).factorial : ℝ) = (N.factorial : ℝ) := by
      rw [← hNsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hf1 : ((4 * (j + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((4 * (n - j)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hN_fac_ne, hf1, hf2]
    linarith [hch]
  have hbin_S3 :
      (∑ i ∈ Finset.range (n + 1),
        (1 : ℝ) / (((4 * i + 3).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) =
      (∑ j ∈ Finset.range (n + 1), ((4 * n + 3).choose (4 * j + 3) : ℝ)) /
        ((4 * n + 3).factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle : 4 * i + 3 ≤ 4 * n + 3 := by omega
    have hsub : 4 * n + 3 - (4 * i + 3) = 4 * (n - i) := by omega
    have hch : ((4 * n + 3).choose (4 * i + 3) : ℝ) * ((4 * i + 3).factorial : ℝ) *
        ((4 * (n - i)).factorial : ℝ) = ((4 * n + 3).factorial : ℝ) := by
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hf1 : ((4 * i + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((4 * (n - i)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hN1_fac_ne, hf1, hf2]
    linarith [hch]
  have hbin_S0_prev :
      (∑ i ∈ Finset.range n,
        (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))) =
      (∑ j ∈ Finset.range n, ((4 * n + 3).choose (4 * (j + 1)) : ℝ)) /
        ((4 * n + 3).factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hle : 4 * (i + 1) ≤ 4 * n + 3 := by omega
    have hsub : 4 * n + 3 - 4 * (i + 1) = 4 * (n - 1 - i) + 3 := by omega
    have h4 : 4 * (i + 1) = 4 * i + 4 := by omega
    have hch : ((4 * n + 3).choose (4 * (i + 1)) : ℝ) * ((4 * i + 4).factorial : ℝ) *
        ((4 * (n - 1 - i) + 3).factorial : ℝ) = ((4 * n + 3).factorial : ℝ) := by
      rw [← hsub, ← h4]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hf1 : ((4 * i + 4).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((4 * (n - 1 - i) + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hN1_fac_ne, hf1, hf2]
    linarith [hch]
  have hbin_S1 :
      (∑ i ∈ Finset.range n,
        (1 : ℝ) / (((4 * i + 5).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))) =
      ((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) - (N : ℝ)) /
        (N.factorial : ℝ) := by
    have hsum1 :
        (∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) =
        (N : ℝ) + ∑ i ∈ Finset.range n, (N.choose (4 * i + 5) : ℝ) := by
      conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hch0 : (N.choose (4 * 0 + 1) : ℝ) = (N : ℝ) := by simp
      have hch_last : (N.choose (4 * (n + 1) + 1) : ℝ) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, hch_last, add_zero, add_comm]
      congr 1
    rw [hsum1, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hle : 4 * i + 5 ≤ N := by omega
    have hsub : N - (4 * i + 5) = 4 * (n - 1 - i) + 3 := by omega
    have hch : (N.choose (4 * i + 5) : ℝ) * ((4 * i + 5).factorial : ℝ) *
        ((4 * (n - 1 - i) + 3).factorial : ℝ) = (N.factorial : ℝ) := by
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hf1 : ((4 * i + 5).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((4 * (n - 1 - i) + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hN_fac_ne, hf1, hf2]
    linarith [hch]
  have hsymm_prev :
      (∑ j ∈ Finset.range (n + 1), ((4 * n + 3).choose (4 * j + 3) : ℝ)) =
      1 + ∑ j ∈ Finset.range n, ((4 * n + 3).choose (4 * (j + 1)) : ℝ) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.choose_self, Nat.cast_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hle : 4 * (n - (j + 1)) + 3 ≤ 4 * n + 3 := by omega
    have hsub : 4 * n + 3 - (4 * (n - (j + 1)) + 3) = 4 * (j + 1) := by omega
    rw [← Nat.choose_symm hle, hsub]
  have hfirst :
      (∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - r) * (2 * (4 * ((n - r : ℕ) : ℝ) + 3) /
          ((4 * (n - r + 1)).factorial : ℝ)) *
          ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ))) =
      (-1 : ℝ) ^ (n + 1) *
        (2 * (∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) -
         2 * (∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * i + 3).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ)))) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    have hrhs : (-1 : ℝ) ^ (n + 1) *
        (2 * (∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) -
         2 * (∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * i + 3).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ)))) =
        ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n + 1) *
          (2 * ((1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) -
           2 * ((1 : ℝ) / (((4 * i + 3).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ)))) := by
      conv_rhs =>
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel]
    have hsub : n - (n - i) = i := by omega
    rw [hsub]
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) = -(-1 : ℝ) ^ (n + 1) := by
      rw [mul_comm, neg_one_pow_sub_mul_neg_one_pow hin, pow_succ]
      ring
    have hfac4 : ((4 * (i + 1)).factorial : ℝ) =
        (4 * (i : ℝ) + 4) * ((4 * i + 3).factorial : ℝ) := by
      have h4 : 4 * (i + 1) = (4 * i + 3) + 1 := by omega
      rw [h4, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      push_cast
      ring
    have hf3 : ((4 * i + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf4 : ((4 * (i + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfr : ((4 * (n - i)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4i : 4 * (i + 1) = 4 * i + 4 := by omega
    rw [← h4i]
    field_simp [hf3, hf4, hfr]
    calc (-1 : ℝ) ^ i * (4 * (i : ℝ) + 3) * (-1 : ℝ) ^ (n - i) * ((4 * i + 3).factorial : ℝ)
        = (4 * (i : ℝ) + 3) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i)) *
            ((4 * i + 3).factorial : ℝ) := by ring
      _ = (4 * (i : ℝ) + 3) * (-(-1 : ℝ) ^ (n + 1)) * ((4 * i + 3).factorial : ℝ) := by
            rw [hsign]
      _ = (-1 : ℝ) ^ (n + 1) * (((4 * i + 3).factorial : ℝ) -
            ((4 * (i + 1)).factorial : ℝ)) := by
            rw [hfac4]
            ring
  have hsecond :
      (∑ i ∈ Finset.range (n + 1),
        (2 * (4 * (i : ℝ) + 4) * (4 * ((n - i : ℕ) : ℝ))) /
          (((4 * i + 5).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) =
      2 * (∑ i ∈ Finset.range n,
        (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))) -
      2 * (∑ i ∈ Finset.range n,
        (1 : ℝ) / (((4 * i + 5).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, mul_zero, zero_div, add_zero,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have h45 : 4 * i + 5 = (4 * i + 4) + 1 := by omega
    have hfac5 : ((4 * i + 5).factorial : ℝ) =
        (4 * (i : ℝ) + 5) * ((4 * i + 4).factorial : ℝ) := by
      rw [h45, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      push_cast
      ring
    have hsub : 4 * (n - i) = (4 * (n - 1 - i) + 3) + 1 := by omega
    have hfac_sub : ((4 * (n - i)).factorial : ℝ) =
        (4 * ((n - i : ℕ) : ℝ)) * ((4 * (n - 1 - i) + 3).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      exact_mod_cast hsub.symm
    have hf4 : ((4 * i + 4).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf5 : ((4 * i + 5).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfs : ((4 * (n - i)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfs3 : ((4 * (n - 1 - i) + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hni : ((n - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - i ≠ 0)
    rw [hfac5, hfac_sub]
    field_simp [hf4, hf5, hfs, hfs3, hni]
    ring
  rw [hfirst, hsecond]
  have hcomb :
      ((-1 : ℝ) ^ (n + 1) *
        (2 * (∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) -
         2 * (∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (((4 * i + 3).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ)))) +
       (-1 : ℝ) ^ (n + 1) *
        (2 * (∑ i ∈ Finset.range n,
          (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))) -
         2 * (∑ i ∈ Finset.range n,
          (1 : ℝ) / (((4 * i + 5).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))))) +
      2 * ((-1 : ℝ) ^ (n + 1) / (N.factorial : ℝ)) =
      (-1 : ℝ) ^ (n + 1) *
        (2 * ((1 / (N.factorial : ℝ)) +
              (∑ r ∈ Finset.range (n + 1),
                (1 : ℝ) / (((4 * (n + 1 - r)).factorial : ℝ) * ((4 * r).factorial : ℝ)))) -
         2 * (∑ i ∈ Finset.range (n + 1),
              (1 : ℝ) / (((4 * i + 3).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) +
         2 * (∑ i ∈ Finset.range n,
              (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ))) -
         2 * (∑ i ∈ Finset.range n,
            (1 : ℝ) / (((4 * i + 5).factorial : ℝ) * ((4 * (n - 1 - i) + 3).factorial : ℝ)))) := by
    have hidx : (∑ i ∈ Finset.range (n + 1),
        (1 : ℝ) / (((4 * i + 4).factorial : ℝ) * ((4 * (n - i)).factorial : ℝ))) =
      ∑ r ∈ Finset.range (n + 1),
        (1 : ℝ) / (((4 * (n + 1 - r)).factorial : ℝ) * ((4 * r).factorial : ℝ)) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Nat.add_sub_cancel]
      have hsub1 : n - (n - r) = r := by omega
      have hsub2 : n + 1 - r = (n - r) + 1 := by omega
      rw [hsub1, hsub2, show 4 * ((n - r) + 1) = 4 * (n - r) + 4 by omega, mul_comm]
    rw [hidx]
    ring
  rw [hcomb, hbin_S0, hbin_S3, hbin_S0_prev, hbin_S1, hsymm_prev, hN_fac]
  have hcancel :
      2 * ((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j) : ℝ)) /
            ((N : ℝ) * ((4 * n + 3).factorial : ℝ))) -
        2 * ((1 + ∑ j ∈ Finset.range n, ((4 * n + 3).choose (4 * (j + 1)) : ℝ)) /
              ((4 * n + 3).factorial : ℝ)) +
        2 * ((∑ j ∈ Finset.range n, ((4 * n + 3).choose (4 * (j + 1)) : ℝ)) /
              ((4 * n + 3).factorial : ℝ)) -
        2 * (((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) - (N : ℝ)) /
              ((N : ℝ) * ((4 * n + 3).factorial : ℝ))) =
      (-2 * ((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) -
             (∑ j ∈ Finset.range (n + 2), (N.choose (4 * j) : ℝ)))) /
        ((N : ℝ) * ((4 * n + 3).factorial : ℝ)) := by
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN_ne, hN1_fac_ne]
    ring
  rw [hcancel]
  have hcho : 2 * ((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) -
      (∑ j ∈ Finset.range (n + 2), (N.choose (4 * j) : ℝ))) =
      (-1 : ℝ) ^ n * (4 : ℝ) ^ (n + 1) := choose_mod4_one_sub_zero_four_mul_succ n
  rw [← hN_fac]
  have hneg1_sq : (-1 : ℝ) ^ (n + 1) * (-((-1 : ℝ) ^ n * (4 : ℝ) ^ (n + 1))) =
      (4 : ℝ) ^ (n + 1) := by
    rw [pow_succ (-1 : ℝ) n]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ n * (-1 : ℝ) * (-((-1 : ℝ) ^ n * (4 : ℝ) ^ (n + 1)))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (4 : ℝ) ^ (n + 1) := by ring
      _ = (4 : ℝ) ^ (n + 1) := by rw [hsq, one_mul]
  calc (-1 : ℝ) ^ (n + 1) *
        (-2 * ((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) -
               (∑ j ∈ Finset.range (n + 2), (N.choose (4 * j) : ℝ))) / (N.factorial : ℝ))
      = (-1 : ℝ) ^ (n + 1) *
          (-(2 * ((∑ j ∈ Finset.range (n + 2), (N.choose (4 * j + 1) : ℝ)) -
                  (∑ j ∈ Finset.range (n + 2), (N.choose (4 * j) : ℝ))))) / (N.factorial : ℝ) := by
            ring
    _ = (-1 : ℝ) ^ (n + 1) * (-((-1 : ℝ) ^ n * (4 : ℝ) ^ (n + 1))) / (N.factorial : ℝ) := by
          rw [hcho]
    _ = (4 : ℝ) ^ (n + 1) / (N.factorial : ℝ) := by rw [hneg1_sq]

private lemma muKernel_eq_beamMu (m : ℕ) : muKernel m = beamMu m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [muKernel, beamMu_zero]
    | succ n =>
      have hconv := muKernel_conv_step n
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one] at hconv
      have hsum_eq :
          (∑ i ∈ Finset.range (n + 1),
            muKernel (n + 1 - (i + 1)) * ((-1 : ℝ) ^ (i + 1) / ((4 * (i + 1)).factorial : ℝ))) =
          ∑ r ∈ Finset.Icc 1 (n + 1),
            beamMu (n + 1 - r) * ((-1 : ℝ) ^ r / ((4 * r).factorial : ℝ)) := by
        have hIcc : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hr
            exact ⟨r - 1, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩
            omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih (n + 1 - (i + 1)) (by omega)]
      rw [hsum_eq] at hconv
      rw [beamMu_succ]
      linarith

/-- Closed-order recurrence for `c_{k+1, 0}` in terms of `\beta_{2(k+1)}`,
`(c_{m,0})_{m \le k}`, and `(d_{m,0})_{m \le k}`. -/
theorem coeffC_zero_recurrence_var2 (c0 : ℕ → ℝ) (k : ℕ) :
    c0 (k + 1) =
      (1 / 2) * coeffBetaEven c0 (k + 1) -
        (1 / 2) * ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i *
            (c0 (k - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)) +
              coeffD0 c0 (k - i) * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ))) := by
  suffices h :
      coeffBetaEven c0 (k + 1) =
        2 * c0 (k + 1) + ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i *
            (c0 (k - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)) +
              coeffD0 c0 (k - i) * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ))) by
    linarith
  rw [coeffBetaEven_def, Finset.sum_range_succ, Nat.sub_self, beamMu_zero]
  have h1 :
      (∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (c0 (k - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)))) =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - j) * (2 * (4 * ((k - j : ℕ) : ℝ) + 3) /
          ((4 * (k + 1 - j)).factorial : ℝ))) * c0 j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel]
    have hsub1 : k - (k - j) = j := by omega
    have hsub2 : k + 1 - j = (k - j) + 1 := by omega
    rw [hsub1, hsub2, show 4 * ((k - j) + 1) = 4 * (k - j) + 4 by omega]
    ring
  have h2 :
      (∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (coeffD0 c0 (k - i) *
          (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)))) =
      ∑ j ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (k + 1 - j),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            beamEta (k - j - i)) * c0 j := by
    have hrew : ∀ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (coeffD0 c0 (k - i) *
          (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ))) =
        ∑ j ∈ Finset.range (k - i + 1),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            beamEta (k - j - i) * c0 j := by
      intro i _
      rw [coeffD0_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k - i - j = k - j - i by omega]
      ring
    rw [Finset.sum_congr rfl hrew, ← sum_triangular_swap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = k - j + 1 by omega, Finset.sum_mul]
  have hsplit_rhs :
      (∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i *
          (c0 (k - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)) +
            coeffD0 c0 (k - i) * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)))) =
      (∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (c0 (k - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)))) +
      (∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (coeffD0 c0 (k - i) *
          (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit_rhs, h1, h2, ← Finset.sum_add_distrib]
  have hker : ∀ j ∈ Finset.range (k + 1),
      beamMu (k + 1 - j) * c0 j =
        ((-1 : ℝ) ^ (k - j) * (2 * (4 * ((k - j : ℕ) : ℝ) + 3) /
          ((4 * (k + 1 - j)).factorial : ℝ)) +
         ∑ i ∈ Finset.range (k + 1 - j),
          (-1 : ℝ) ^ i * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)) *
            beamEta (k - j - i)) * c0 j := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - j = (k - j) + 1 := by omega
    rw [← muKernel_eq_beamMu (k + 1 - j), hsub, muKernel]
  rw [Finset.sum_congr rfl hker]
  simp only [add_comm, add_mul]

/-- Single-step recurrence for `d_{k+1, 0}` in terms of the row-`k` coefficients
`coeffC c0 k` and `coeffD c0 k`. -/
theorem coeffD_zero_recurrence_var1 (c0 : ℕ → ℝ) (k : ℕ) :
    coeffD0 c0 (k + 1) =
      (1 / 6) * ∑ i ∈ Finset.range (k + 1),
        (coeffC c0 k i * (1 / (4 * (i : ℝ) + 3)) +
          coeffD c0 k i * (1 / (4 * (i : ℝ) + 4))) := by
  rw [coeffD_zero_recurrence_var2]
  refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hf2 : ((4 * i + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((4 * i + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((4 * i + 3).factorial : ℝ) =
      (4 * (i : ℝ) + 3) * ((4 * i + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    ring
  have hfac4 : ((4 * i + 4).factorial : ℝ) =
      (4 * (i : ℝ) + 4) * ((4 * i + 3).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    ring
  have h43 : (4 * (i : ℝ) + 3) ≠ 0 := by positivity
  have h44 : (4 * (i : ℝ) + 4) ≠ 0 := by positivity
  rw [coeffC_def, coeffD_def, hfac4, hfac3]
  field_simp [hf2, hf3, h43, h44]

/-- Single-step recurrence for `c_{k+1, 0}` in terms of `\beta_{2(k+1)}` and the row-`k`
coefficients `coeffC c0 k` and `coeffD c0 k`. -/
theorem coeffC_zero_recurrence_var1 (c0 : ℕ → ℝ) (k : ℕ) :
    c0 (k + 1) =
      (1 / 2) * coeffBetaEven c0 (k + 1) -
        (1 / 2) * ∑ i ∈ Finset.range (k + 1),
          (coeffC c0 k i * (1 / (4 * (i : ℝ) + 4)) +
            coeffD c0 k i * (1 / (4 * (i : ℝ) + 5))) := by
  rw [coeffC_zero_recurrence_var2 c0]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf2 : ((4 * i + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((4 * i + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((4 * i + 3).factorial : ℝ) =
      (4 * (i : ℝ) + 3) * ((4 * i + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    ring
  have hfac4 : ((4 * i + 4).factorial : ℝ) =
      (4 * (i : ℝ) + 4) * ((4 * i + 3).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    ring
  have hfac5 : ((4 * i + 5).factorial : ℝ) =
      (4 * (i : ℝ) + 5) * ((4 * i + 4).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    ring
  have h44 : (4 * (i : ℝ) + 4) ≠ 0 := by positivity
  have h45 : (4 * (i : ℝ) + 5) ≠ 0 := by positivity
  rw [coeffC_def, coeffD_def, hfac5, hfac4, hfac3]
  field_simp [hf2, hf3, h44, h45]

private lemma factorial_four_add_two_succ (j : ℕ) :
    ((4 * (j + 1) + 2).factorial : ℝ) =
      (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) *
        (4 * (j : ℝ) + 3) * ((4 * j + 2).factorial : ℝ) := by
  have h6 : 4 * (j + 1) + 2 = (4 * j + 2) + 4 := by omega
  rw [h6, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

private lemma factorial_four_add_three_succ (j : ℕ) :
    ((4 * (j + 1) + 3).factorial : ℝ) =
      (4 * (j : ℝ) + 7) * (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) *
        (4 * (j : ℝ) + 4) * ((4 * j + 3).factorial : ℝ) := by
  have h7 : 4 * (j + 1) + 3 = (4 * j + 3) + 4 := by omega
  rw [h7, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

private lemma coeffC_recurrence_var1_mul (c0 : ℕ → ℝ) (k j : ℕ) :
    coeffC c0 (k + 1) (j + 1) *
      (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3) =
      -coeffC c0 k j := by
  rw [coeffC_recurrence_var1, factorial_four_add_two_succ]
  have hf2 : ((4 * j + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (4 * (j : ℝ) + 3) ≠ 0 := by positivity
  have h4 : (4 * (j : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (4 * (j : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (4 * (j : ℝ) + 6) ≠ 0 := by positivity
  field_simp [hf2, h3, h4, h5, h6]

private lemma coeffD_recurrence_var1_mul (c0 : ℕ → ℝ) (k j : ℕ) :
    coeffD c0 (k + 1) (j + 1) *
      (4 * (j : ℝ) + 7) * (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) =
      -coeffD c0 k j := by
  rw [coeffD_recurrence_var1, factorial_four_add_three_succ]
  have hf3 : ((4 * j + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 * (j : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (4 * (j : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (4 * (j : ℝ) + 6) ≠ 0 := by positivity
  have h7 : (4 * (j : ℝ) + 7) ≠ 0 := by positivity
  field_simp [hf3, h4, h5, h6, h7]

/-- Every sequence `c0 : ℕ → ℝ` generates a valid even-order formal differential
parametrization `(alphaEvenOfC0 c0, coeffBetaEven c0)`. -/
theorem isEvenFormalDiffParam_alphaEvenOfC0 (c0 : ℕ → ℝ) :
    IsEvenFormalDiffParam (alphaEvenOfC0 c0) (coeffBetaEven c0) := by
  rw [alphaEvenOfC0_def]
  refine isEvenFormalDiffParam_alphaEvenPoly ?_ ?_ ?_
  · intro k z _
    rw [iteratedDeriv_four_alphaEvenPoly, alphaEvenPoly_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc := congrArg (· * z ^ (4 * j + 2)) (coeffC_recurrence_var1_mul c0 k j)
    have hd := congrArg (· * z ^ (4 * j + 3)) (coeffD_recurrence_var1_mul c0 k j)
    linarith
  · intro k
    cases k with
    | zero =>
      rw [iteratedDeriv_two_alphaEvenPoly_one]
      simp [coeffC_zero, coeffD_diag, coeffBetaEven_zero]
      ring
    | succ m =>
      rw [iteratedDeriv_two_alphaEvenPoly_one, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_add, coeffC_zero, coeffD_zero]
      have htail :
          (∑ j ∈ Finset.range (m + 1),
            (coeffC c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
                (4 * ((j + 1 : ℕ) : ℝ) + 1) +
              coeffD c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) *
                (4 * ((j + 1 : ℕ) : ℝ) + 2))) =
          -∑ j ∈ Finset.range (m + 1),
            (coeffC c0 m j * (1 / ((4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3))) +
              coeffD c0 m j * (1 / ((4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4)))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc := coeffC_recurrence_var1_mul c0 m j
        have hd := coeffD_recurrence_var1_mul c0 m j
        have h43 : (4 * (j : ℝ) + 3) ≠ 0 := by positivity
        have h44 : (4 * (j : ℝ) + 4) ≠ 0 := by positivity
        have h45 : (4 * (j : ℝ) + 5) ≠ 0 := by positivity
        have hc' : coeffC c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
            (4 * ((j + 1 : ℕ) : ℝ) + 1) =
            -coeffC c0 m j * (1 / ((4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3))) := by
          push_cast
          apply mul_right_cancel₀ h44
          apply mul_right_cancel₀ h43
          calc coeffC c0 (m + 1) (j + 1) * (4 * ((j : ℝ) + 1) + 2) *
                  (4 * ((j : ℝ) + 1) + 1) * (4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3)
              = coeffC c0 (m + 1) (j + 1) * (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) *
                  (4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3) := by ring
            _ = -coeffC c0 m j := hc
            _ = -coeffC c0 m j * (1 / ((4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3))) *
                  (4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3) := by field_simp [h44, h43]
        have hd' : coeffD c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) *
            (4 * ((j + 1 : ℕ) : ℝ) + 2) =
            -coeffD c0 m j * (1 / ((4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4))) := by
          push_cast
          apply mul_right_cancel₀ h45
          apply mul_right_cancel₀ h44
          calc coeffD c0 (m + 1) (j + 1) * (4 * ((j : ℝ) + 1) + 3) *
                  (4 * ((j : ℝ) + 1) + 2) * (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4)
              = coeffD c0 (m + 1) (j + 1) * (4 * (j : ℝ) + 7) * (4 * (j : ℝ) + 6) *
                  (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) := by ring
            _ = -coeffD c0 m j := hd
            _ = -coeffD c0 m j * (1 / ((4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4))) *
                  (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) := by field_simp [h45, h44]
        linarith
      have hpf :
          (∑ j ∈ Finset.range (m + 1),
            (coeffC c0 m j * (1 / (4 * (j : ℝ) + 3)) +
              coeffD c0 m j * (1 / (4 * (j : ℝ) + 4)))) -
          (∑ j ∈ Finset.range (m + 1),
            (coeffC c0 m j * (1 / ((4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3))) +
              coeffD c0 m j * (1 / ((4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4))))) =
          ∑ j ∈ Finset.range (m + 1),
            (coeffC c0 m j * (1 / (4 * (j : ℝ) + 4)) +
              coeffD c0 m j * (1 / (4 * (j : ℝ) + 5))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h43 : (4 * (j : ℝ) + 3) ≠ 0 := by positivity
        have h44 : (4 * (j : ℝ) + 4) ≠ 0 := by positivity
        have h45 : (4 * (j : ℝ) + 5) ≠ 0 := by positivity
        field_simp [h43, h44, h45]
        ring
      rw [htail]
      have hd1 := coeffD_zero_recurrence_var1 c0 m
      have hc1 := coeffC_zero_recurrence_var1 c0 m
      linarith
  · intro k
    cases k with
    | zero =>
      rw [iteratedDeriv_three_alphaEvenPoly_one]
      simp [coeffD_diag]
    | succ m =>
      rw [iteratedDeriv_three_alphaEvenPoly_one, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_add, coeffD_zero]
      have htail :
          (∑ j ∈ Finset.range (m + 1),
            (coeffC c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
                (4 * ((j + 1 : ℕ) : ℝ) + 1) * (4 * ((j + 1 : ℕ) : ℝ)) +
              coeffD c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) *
                (4 * ((j + 1 : ℕ) : ℝ) + 2) * (4 * ((j + 1 : ℕ) : ℝ) + 1))) =
          -∑ j ∈ Finset.range (m + 1),
            (coeffC c0 m j * (1 / (4 * (j : ℝ) + 3)) +
              coeffD c0 m j * (1 / (4 * (j : ℝ) + 4))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc := coeffC_recurrence_var1_mul c0 m j
        have hd := coeffD_recurrence_var1_mul c0 m j
        have h43 : (4 * (j : ℝ) + 3) ≠ 0 := by positivity
        have h44 : (4 * (j : ℝ) + 4) ≠ 0 := by positivity
        have hc' : coeffC c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
            (4 * ((j + 1 : ℕ) : ℝ) + 1) * (4 * ((j + 1 : ℕ) : ℝ)) =
            -coeffC c0 m j * (1 / (4 * (j : ℝ) + 3)) := by
          push_cast
          apply mul_right_cancel₀ h43
          calc coeffC c0 (m + 1) (j + 1) * (4 * ((j : ℝ) + 1) + 2) *
                  (4 * ((j : ℝ) + 1) + 1) * (4 * ((j : ℝ) + 1)) * (4 * (j : ℝ) + 3)
              = coeffC c0 (m + 1) (j + 1) * (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) *
                  (4 * (j : ℝ) + 4) * (4 * (j : ℝ) + 3) := by ring
            _ = -coeffC c0 m j := hc
            _ = -coeffC c0 m j * (1 / (4 * (j : ℝ) + 3)) * (4 * (j : ℝ) + 3) := by
                  field_simp [h43]
        have hd' : coeffD c0 (m + 1) (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) *
            (4 * ((j + 1 : ℕ) : ℝ) + 2) * (4 * ((j + 1 : ℕ) : ℝ) + 1) =
            -coeffD c0 m j * (1 / (4 * (j : ℝ) + 4)) := by
          push_cast
          apply mul_right_cancel₀ h44
          calc coeffD c0 (m + 1) (j + 1) * (4 * ((j : ℝ) + 1) + 3) *
                  (4 * ((j : ℝ) + 1) + 2) * (4 * ((j : ℝ) + 1) + 1) * (4 * (j : ℝ) + 4)
              = coeffD c0 (m + 1) (j + 1) * (4 * (j : ℝ) + 7) * (4 * (j : ℝ) + 6) *
                  (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) := by ring
            _ = -coeffD c0 m j := hd
            _ = -coeffD c0 m j * (1 / (4 * (j : ℝ) + 4)) * (4 * (j : ℝ) + 4) := by
                  field_simp [h44]
        linarith
      rw [htail]
      have hd1 := coeffD_zero_recurrence_var1 c0 m
      linarith

/-! ### Discrete Convolution Representations for `d_{k,0}` and `\beta_{2k}` -/

/-- **Lemma 5** (Section 3, Equations (15)–(16), `ECC2019_Arxiv.tex:392-421`): any sequence
`d0 : ℕ → ℝ` starting at `d0 0 = 0` and satisfying the closed-order recurrence in terms of
`c0 : ℕ → ℝ` coincides with the `beamEta` discrete convolution `coeffD0 c0`. -/
theorem eq_coeffD0_of_recurrence {c0 d0 : ℕ → ℝ}
    (hd0_zero : d0 0 = 0)
    (hd0_rec : ∀ k : ℕ, d0 (k + 1) =
      (1 / 6) * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i *
          (c0 (k - i) * (2 / ((4 * i + 3).factorial : ℝ)) +
            d0 (k - i) * (6 / ((4 * i + 4).factorial : ℝ)))) (k : ℕ) :
    d0 k = coeffD0 c0 k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rw [hd0_zero, coeffD0_zero]
    | succ m =>
      rw [hd0_rec m, coeffD_zero_recurrence_var2]
      refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih (m - i) (by omega)]

/-- **Lemma 6** (Section 3, Equations (18)–(19), `ECC2019_Arxiv.tex:424-458`): any sequences
`d0, β2 : ℕ → ℝ` satisfying `d0 0 = 0`, `c0 0 = (1 / 2) * β2 0`, and the closed-order
recurrences in terms of `c0 : ℕ → ℝ` satisfy `β2 k = coeffBetaEven c0 k` for all `k : ℕ`. -/
theorem eq_coeffBetaEven_of_recurrence {c0 d0 β2 : ℕ → ℝ}
    (hd0_zero : d0 0 = 0)
    (hd0_rec : ∀ k : ℕ, d0 (k + 1) =
      (1 / 6) * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i *
          (c0 (k - i) * (2 / ((4 * i + 3).factorial : ℝ)) +
            d0 (k - i) * (6 / ((4 * i + 4).factorial : ℝ))))
    (hc0_zero : c0 0 = (1 / 2) * β2 0)
    (hc0_rec : ∀ k : ℕ, c0 (k + 1) =
      (1 / 2) * β2 (k + 1) -
        (1 / 2) * ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i *
            (c0 (k - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)) +
              d0 (k - i) * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)))) (k : ℕ) :
    β2 k = coeffBetaEven c0 k := by
  cases k with
  | zero =>
    rw [coeffBetaEven_zero]
    linarith
  | succ m =>
    have hrec1 := hc0_rec m
    have hrec2 := coeffC_zero_recurrence_var2 c0 m
    have hsum :
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i *
            (c0 (m - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)) +
              d0 (m - i) * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ)))) =
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i *
            (c0 (m - i) * (2 * (4 * (i : ℝ) + 3) / ((4 * i + 4).factorial : ℝ)) +
              coeffD0 c0 (m - i) * (6 * (4 * (i : ℝ) + 4) / ((4 * i + 5).factorial : ℝ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eq_coeffD0_of_recurrence hd0_zero hd0_rec (m - i)]
    rw [hsum] at hrec1
    linarith

/-! ### Uniqueness from the Free Sequence `(c_{k,0})_{k \in \mathbb{N}}` -/

private lemma iteratedDeriv_two_alphaEvenPoly_zero (c d : ℕ → ℕ → ℝ) (k : ℕ) :
    iteratedDeriv 2 (alphaEvenPoly c d k) 0 = 2 * c k 0 := by
  rw [iteratedDeriv_two_alphaEvenPoly, Finset.sum_range_succ']
  have htail :
      (∑ i ∈ Finset.range k,
        (c k (i + 1) * (4 * ((i + 1 : ℕ) : ℝ) + 2) * (4 * ((i + 1 : ℕ) : ℝ) + 1) *
            (0 : ℝ) ^ (4 * (i + 1)) +
          d k (i + 1) * (4 * ((i + 1 : ℕ) : ℝ) + 3) * (4 * ((i + 1 : ℕ) : ℝ) + 2) *
            (0 : ℝ) ^ (4 * (i + 1) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [zero_pow (by omega : 4 * (i + 1) ≠ 0), zero_pow (by omega : 4 * (i + 1) + 1 ≠ 0)]
  rw [htail]
  simp
  ring

/-- **Theorem 3** (Section 3, `ECC2019_Arxiv.tex:336-350`): uniqueness of even-order formal
differential parametrizations from the quadratic Taylor coefficients
`c0 k = (1 / 2) * iteratedDeriv 2 (αEven k) 0`; every spatial profile `αEven k` agrees on `[0, 1]`
with `alphaEvenOfC0 c0 k` and `βEven = coeffBetaEven c0`. -/
theorem formalDiffParam_unique_of_c0 {αEven : ℕ → ℝ → ℝ} {βEven : ℕ → ℝ}
    (hparam : IsEvenFormalDiffParam αEven βEven) :
    (∀ (k : ℕ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 →
      αEven k z = alphaEvenOfC0 (fun n ↦ (1 / 2) * iteratedDeriv 2 (αEven n) 0) k z) ∧
    βEven = coeffBetaEven (fun n ↦ (1 / 2) * iteratedDeriv 2 (αEven n) 0) := by
  generalize hc0_def : (fun n ↦ (1 / 2) * iteratedDeriv 2 (αEven n) 0) = c0
  have hc0_apply : ∀ n : ℕ, c0 n = (1 / 2) * iteratedDeriv 2 (αEven n) 0 := fun n ↦
    congrFun hc0_def.symm n
  have hgen := isEvenFormalDiffParam_iff.mp (isEvenFormalDiffParam_alphaEvenOfC0 c0)
  have ⟨hcd, _, hsucc, hbc⟩ := isEvenFormalDiffParam_iff.mp hparam
  have ⟨hcd_gen, _, hsucc_gen, hbc_gen⟩ := hgen
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hind : ∀ k : ℕ,
      (∀ z ∈ Set.Icc (0 : ℝ) 1, αEven k z = alphaEvenOfC0 c0 k z) ∧
        βEven k = coeffBetaEven c0 k := by
    intro k
    induction k with
    | zero =>
      have h0_eq : ∀ z ∈ Set.Icc (0 : ℝ) 1, αEven 0 z = (1 / 2) * βEven 0 * z ^ 2 :=
        fun z hz ↦ alphaEven_zero_eq hparam hz
      have hq_cd : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (1 / 2) * βEven 0 * ξ ^ 2) :=
        contDiff_const.mul (contDiff_id.pow 2)
      have hq2 : iteratedDeriv 2 (fun ξ : ℝ ↦ (1 / 2) * βEven 0 * ξ ^ 2) 0 = βEven 0 := by
        have hd1 : deriv (fun ξ : ℝ ↦ (1 / 2) * βEven 0 * ξ ^ 2) = fun ξ ↦ βEven 0 * ξ := by
          ext ξ
          have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * βEven 0 * s ^ 2) (βEven 0 * ξ) ξ := by
            convert ((hasDerivAt_pow 2 ξ).const_mul ((1 / 2) * βEven 0)) using 1
            ring
          exact h1.deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        simp
      have hd2_0 : iteratedDeriv 2 (αEven 0) 0 = βEven 0 := by
        rw [iteratedDeriv_eqOn_Icc_of_eqOn_Icc (hcd 0) (fun _ _ ↦ hq_cd.contDiffAt) h0_eq 2 0 hmem0,
          hq2]
      have hc0_0 : c0 0 = (1 / 2) * βEven 0 := by
        rw [hc0_apply 0, hd2_0]
      have hβ0 : βEven 0 = coeffBetaEven c0 0 := by
        rw [coeffBetaEven_zero, hc0_0]
        ring
      refine ⟨fun z hz ↦ ?_, hβ0⟩
      rw [h0_eq z hz, alphaEvenOfC0_def, alphaEvenPoly_def, Finset.sum_range_one]
      simp [coeffC_zero, coeffD_diag, hc0_0]
    | succ m ih =>
      obtain ⟨ih_α, _⟩ := ih
      let δ : ℝ := βEven (m + 1) - coeffBetaEven c0 (m + 1)
      let h : ℝ → ℝ := αEven (m + 1) - alphaEvenOfC0 c0 (m + 1)
      let q : ℝ → ℝ := fun ξ ↦ (1 / 2) * δ * ξ ^ 2
      let g : ℝ → ℝ := h - q
      have hquad_cd : ContDiff ℝ ∞ q :=
        contDiff_const.mul (contDiff_id.pow 2)
      have hquad1 : deriv q = fun ξ ↦ δ * ξ := by
        ext ξ
        have h1 : HasDerivAt q (δ * ξ) ξ := by
          convert ((hasDerivAt_pow 2 ξ).const_mul ((1 / 2) * δ)) using 1
          ring
        exact h1.deriv
      have hquad2 : iteratedDeriv 2 q = fun _ ↦ δ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hquad1]
        ext ξ
        simp
      have hquad3 : iteratedDeriv 3 q = fun _ ↦ 0 := by
        rw [iteratedDeriv_succ, hquad2]
        ext ξ
        exact deriv_const ξ _
      have hquad4 : iteratedDeriv 4 q = fun _ ↦ 0 := by
        rw [iteratedDeriv_succ, hquad3]
        ext ξ
        exact deriv_const ξ _
      have hh_cd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ h ξ :=
        fun ξ hξ ↦ (hcd (m + 1) ξ hξ).sub (hcd_gen (m + 1) ξ hξ)
      have hg_cd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g ξ :=
        fun ξ hξ ↦ (hh_cd ξ hξ).sub hquad_cd.contDiffAt
      have hg4 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 g ξ = 0 := by
        intro ξ hξ
        change iteratedDeriv 4 (h - q) ξ = 0
        rw [iteratedDeriv_sub
          ((hh_cd ξ hξ).of_le (WithTop.coe_le_coe.mpr le_top))
          (hquad_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        have hh4 : iteratedDeriv 4 h ξ = 0 := by
          change iteratedDeriv 4 (αEven (m + 1) - alphaEvenOfC0 c0 (m + 1)) ξ = 0
          rw [iteratedDeriv_sub
            ((hcd (m + 1) ξ hξ).of_le (WithTop.coe_le_coe.mpr le_top))
            ((hcd_gen (m + 1) ξ hξ).of_le (WithTop.coe_le_coe.mpr le_top)),
            hsucc m ξ hξ, hsucc_gen m ξ hξ, ih_α ξ hξ]
          ring
        rw [hh4, hquad4]
        ring
      have hg0 : g 0 = 0 := by
        simp [g, h, q, (hbc (m + 1)).1, (hbc_gen (m + 1)).1]
      have hg1 : deriv g 0 = 0 := by
        change deriv (h - q) 0 = 0
        rw [deriv_sub
          ((hh_cd 0 hmem0).differentiableAt (by simp))
          (hquad_cd.contDiffAt.differentiableAt (by simp))]
        have hh1 : deriv h 0 = 0 := by
          change deriv (αEven (m + 1) - alphaEvenOfC0 c0 (m + 1)) 0 = 0
          rw [deriv_sub
            ((hcd (m + 1) 0 hmem0).differentiableAt (by simp))
            ((hcd_gen (m + 1) 0 hmem0).differentiableAt (by simp)),
            (hbc (m + 1)).2.1, (hbc_gen (m + 1)).2.1]
          ring
        rw [hh1, hquad1]
        ring
      have hg2 : iteratedDeriv 2 g 1 = 0 := by
        change iteratedDeriv 2 (h - q) 1 = 0
        rw [iteratedDeriv_sub
          ((hh_cd 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
          (hquad_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        have hh2 : iteratedDeriv 2 h 1 = δ := by
          change iteratedDeriv 2 (αEven (m + 1) - alphaEvenOfC0 c0 (m + 1)) 1 = δ
          rw [iteratedDeriv_sub
            ((hcd (m + 1) 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
            ((hcd_gen (m + 1) 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top)),
            (hbc (m + 1)).2.2.1, (hbc_gen (m + 1)).2.2.1]
        rw [hh2, hquad2]
        ring
      have hg3 : iteratedDeriv 3 g 1 = 0 := by
        change iteratedDeriv 3 (h - q) 1 = 0
        rw [iteratedDeriv_sub
          ((hh_cd 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
          (hquad_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        have hh3 : iteratedDeriv 3 h 1 = 0 := by
          change iteratedDeriv 3 (αEven (m + 1) - alphaEvenOfC0 c0 (m + 1)) 1 = 0
          rw [iteratedDeriv_sub
            ((hcd (m + 1) 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
            ((hcd_gen (m + 1) 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top)),
            (hbc (m + 1)).2.2.2, (hbc_gen (m + 1)).2.2.2]
          ring
        rw [hh3, hquad3]
        ring
      have hg_zero : ∀ z ∈ Set.Icc (0 : ℝ) 1,
          αEven (m + 1) z = alphaEvenOfC0 c0 (m + 1) z + (1 / 2) * δ * z ^ 2 := by
        intro z hz
        have hgz := beam_bvp_fourth_order_unique hg_cd hg4 hg0 hg1 hg2 hg3 z hz
        dsimp only [g, h, q] at hgz
        simp only [Pi.sub_apply] at hgz
        linarith
      have hrhs_eq : (fun ξ ↦ alphaEvenOfC0 c0 (m + 1) ξ + (1 / 2) * δ * ξ ^ 2) =
          alphaEvenOfC0 c0 (m + 1) + fun s : ℝ ↦ (1 / 2) * δ * s ^ 2 := rfl
      have hd2_eq := iteratedDeriv_eqOn_Icc_of_eqOn_Icc (hcd (m + 1))
        (fun ξ hξ ↦ (hcd_gen (m + 1) ξ hξ).add hquad_cd.contDiffAt) hg_zero 2 0 hmem0
      rw [hrhs_eq, iteratedDeriv_add
        ((hcd_gen (m + 1) 0 hmem0).of_le (WithTop.coe_le_coe.mpr le_top))
        (hquad_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        alphaEvenOfC0_def, iteratedDeriv_two_alphaEvenPoly_zero, coeffC_zero, hquad2] at hd2_eq
      have hδ0 : δ = 0 := by
        have hc0_m1 : iteratedDeriv 2 (αEven (m + 1)) 0 = 2 * c0 (m + 1) := by
          rw [hc0_apply (m + 1)]
          ring
        linarith
      have hβ_m1 : βEven (m + 1) = coeffBetaEven c0 (m + 1) := sub_eq_zero.mp hδ0
      refine ⟨fun z hz ↦ ?_, hβ_m1⟩
      rw [hg_zero z hz, hδ0]
      ring
  exact ⟨fun k z hz ↦ (hind k).1 z hz, funext fun k ↦ (hind k).2⟩

/-! ### One-to-One Correspondence with Arbitrary Real Sequences -/

/-- Even-order formal differential parametrization of the normalized Euler-Bernoulli beam,
consisting of spatial profiles `α : ℕ → (Set.Icc (0 : ℝ) 1 → ℝ)` restricted to `[0, 1]` and
control-input coefficients `β : ℕ → ℝ` admitting a smooth extension on `[0, 1]` satisfying
`IsEvenFormalDiffParam`. -/
@[ext]
structure EvenFormalDiffParam where
  /-- Spatial profile functions `\alpha_{2k}` on `[0, 1]`. -/
  α : ℕ → (Set.Icc (0 : ℝ) 1 → ℝ)
  /-- Control-input series coefficients `\beta_{2k}`. -/
  β : ℕ → ℝ
  /-- Existence of a smooth ambient profile family satisfying `IsEvenFormalDiffParam`. -/
  exists_ext : ∃ αExt : ℕ → ℝ → ℝ,
    (∀ (k : ℕ) (z : Set.Icc (0 : ℝ) 1), αExt k z = α k z) ∧
      IsEvenFormalDiffParam αExt β

/-- Construct an `EvenFormalDiffParam` from a free design sequence `c0 : ℕ → ℝ`. -/
noncomputable def EvenFormalDiffParam.ofSeq (c0 : ℕ → ℝ) : EvenFormalDiffParam where
  α k z := alphaEvenOfC0 c0 k z
  β := coeffBetaEven c0
  exists_ext := ⟨alphaEvenOfC0 c0, fun _ _ ↦ rfl, isEvenFormalDiffParam_alphaEvenOfC0 c0⟩

/-- Spatial profile component of `EvenFormalDiffParam.ofSeq c0`. -/
@[simp, grind =]
theorem EvenFormalDiffParam.ofSeq_α (c0 : ℕ → ℝ) (k : ℕ) (z : Set.Icc (0 : ℝ) 1) :
    (EvenFormalDiffParam.ofSeq c0).α k z = alphaEvenOfC0 c0 k z := by rfl

/-- Control-input coefficient component of `EvenFormalDiffParam.ofSeq c0`. -/
@[simp, grind =]
theorem EvenFormalDiffParam.ofSeq_β (c0 : ℕ → ℝ) :
    (EvenFormalDiffParam.ofSeq c0).β = coeffBetaEven c0 := by rfl

/-- Extract the generating sequence `c_{k,0} = (1 / 2) * \alpha_{2k}''(0)` from an
`EvenFormalDiffParam`. -/
noncomputable def EvenFormalDiffParam.toSeq (P : EvenFormalDiffParam) (k : ℕ) : ℝ :=
  (1 / 2) * iteratedDeriv 2 (Classical.choose P.exists_ext k) 0

/-- `EvenFormalDiffParam.toSeq P k` is independent of the choice of ambient smooth extension
`αExt` representing `P`. -/
theorem EvenFormalDiffParam.toSeq_eq_of_ext (P : EvenFormalDiffParam)
    {αExt : ℕ → ℝ → ℝ} (hagree : ∀ (k : ℕ) (z : Set.Icc (0 : ℝ) 1), αExt k z = P.α k z)
    (hparam : IsEvenFormalDiffParam αExt P.β) (k : ℕ) :
    P.toSeq k = (1 / 2) * iteratedDeriv 2 (αExt k) 0 := by
  have hchoose := Classical.choose_spec P.exists_ext
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have heq_Icc : ∀ z ∈ Set.Icc (0 : ℝ) 1, Classical.choose P.exists_ext k z = αExt k z := by
    intro z hz
    rw [hchoose.1 k ⟨z, hz⟩, hagree k ⟨z, hz⟩]
  have hd2 := iteratedDeriv_eqOn_Icc_of_eqOn_Icc
    ((isEvenFormalDiffParam_iff.mp hchoose.2).1 k)
    ((isEvenFormalDiffParam_iff.mp hparam).1 k) heq_Icc 2 0 hmem0
  dsimp only [EvenFormalDiffParam.toSeq]
  rw [hd2]

/-- Left-inverse identity: extracting `toSeq` from `EvenFormalDiffParam.ofSeq c0` recovers `c0`. -/
@[simp, grind =]
theorem EvenFormalDiffParam.toSeq_ofSeq (c0 : ℕ → ℝ) :
    (EvenFormalDiffParam.ofSeq c0).toSeq = c0 := by
  ext k
  rw [(EvenFormalDiffParam.ofSeq c0).toSeq_eq_of_ext (αExt := alphaEvenOfC0 c0)
    (fun _ _ ↦ rfl) (isEvenFormalDiffParam_alphaEvenOfC0 c0) k,
    alphaEvenOfC0_def, iteratedDeriv_two_alphaEvenPoly_zero, coeffC_zero]
  ring

/-- Right-inverse identity: reconstructing `EvenFormalDiffParam.ofSeq P.toSeq` recovers `P`. -/
@[simp, grind =]
theorem EvenFormalDiffParam.ofSeq_toSeq (P : EvenFormalDiffParam) :
    EvenFormalDiffParam.ofSeq P.toSeq = P := by
  have hchoose := Classical.choose_spec P.exists_ext
  have huniq := formalDiffParam_unique_of_c0 hchoose.2
  ext k z
  · exact (huniq.1 k z z.2).symm.trans (hchoose.1 k z)
  · exact congrFun huniq.2.symm k

/-- **Corollary 4** (Section 3, `ECC2019_Arxiv.tex:353-366`): bijective correspondence between
arbitrary real sequences `(c_{k,0})_{k \in \mathbb{N}}` and even-order formal differential
parametrizations of the Euler-Bernoulli beam. -/
noncomputable def evenFormalDiffParamEquiv : (ℕ → ℝ) ≃ EvenFormalDiffParam where
  toFun := EvenFormalDiffParam.ofSeq
  invFun := EvenFormalDiffParam.toSeq
  left_inv := EvenFormalDiffParam.toSeq_ofSeq
  right_inv := EvenFormalDiffParam.ofSeq_toSeq

/-- Forward evaluation of `evenFormalDiffParamEquiv`. -/
@[simp, grind =]
theorem evenFormalDiffParamEquiv_apply (c0 : ℕ → ℝ) :
    evenFormalDiffParamEquiv c0 = EvenFormalDiffParam.ofSeq c0 := by rfl

/-- Inverse evaluation of `evenFormalDiffParamEquiv`. -/
@[simp, grind =]
theorem evenFormalDiffParamEquiv_symm_apply (P : EvenFormalDiffParam) :
    evenFormalDiffParamEquiv.symm P = P.toSeq := by rfl

end Papers.arxiv_1810_13276

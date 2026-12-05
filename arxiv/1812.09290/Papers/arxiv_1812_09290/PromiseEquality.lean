module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_09290.PromiseEqualityGroverCore

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Multi-Round Distributed Exact Grover Protocols and Promise Equality Separation

This module completes Section 3 and Appendix C of Briët, Buhrman, Leung, Piovesan, and Speelman,
*Round elimination in exact communication complexity* (`arXiv:1812.09290`):

## Main results

* `Papers.arxiv_1812_09290.rRoundQuantumCC_hammingDistGraph_lt_quarter`
  (`thm:exact-grover-general`): exact multi-round quantum protocol for `PEQ-(n, d)` with
  `0 < d < n / 4` using `O(1 / √(d / n))` rounds and `O(log n / √(d / n))` qubits.
* `Papers.arxiv_1812_09290.oneRoundQuantumCC_hammingDistGraph_near_half` (§3.3 Lemma):
  for even `n, d` with `d = n / 2 - ℓ`, `oneRoundQuantumCC ≤ 2 ℓ + ⌈log₂ (n - 2 ℓ)⌉`.
* `Papers.arxiv_1812_09290.theorem_promise_general` (`thm:promise-general`): exponential
  separation between one-round (`≥ c n`) and two-round (`≤ C log₂ n`) exact quantum communication
  complexity for a family of promise equality problems.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix Cslib.Quantum Real
open scoped ComplexOrder

section DistributedGroverGeneral

/-- Exact BHMT fractional-phase cancellation: for `0 < d < n / 4`, after
`m = ⌈π / (4 θ) - 1/2⌉ - 1 ≥ 1` standard Grover iterations, there exist unit-modulus phases
`eφ, ζ ∈ ℂ` such that `G_ζ V_z(φ) (G U_z)^m |s⟩` vanishes on every unmarked index `z_i = false`. -/
private theorem bhmt_final_zero {n d : ℕ} (hn : 0 < n) (hd1 : 1 ≤ d) (hd4 : 4 * d < n) :
    let k := Nat.clog 2 n
    let θ := Real.arcsin (Real.sqrt ((d : ℝ) / n))
    let ℓ := Nat.ceil (Real.pi / (4 * θ) - 1 / 2)
    2 ≤ ℓ ∧ ∃ eφ ζ : ℂ, ‖eφ‖ = 1 ∧ ‖ζ‖ = 1 ∧
      ∀ z : Fin n → Bool,
        (Finset.univ.filter fun j : Fin n ↦ z j = true).card = d →
        ∀ (i : Fin (2 ^ k)) (hi : i.val < n), z ⟨i.val, hi⟩ = false →
          (groverDiff n k ζ *ᵥ (phaseOracle n k eφ z *ᵥ
            (((stdGroverDiff n k * phaseOracle n k (-1) z) ^ (ℓ - 1)) *ᵥ
              (groverUniform n k).ofLp))) i = 0 := by
  classical
  intro k θ ℓ
  have hk : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdn : d < n := by omega
  have hndR : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hratio_lt : (d : ℝ) / n < (1 / 2) ^ 2 := by
    rw [div_lt_iff₀ hnR]
    have : (4 * d : ℝ) < n := by exact_mod_cast hd4
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / n) := Real.sqrt_pos.mpr (div_pos hdR hnR)
  have hsqrt_lt : Real.sqrt ((d : ℝ) / n) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact hratio_lt
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hsqrt_pos
  have hsinθ : Real.sin θ = Real.sqrt ((d : ℝ) / n) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hθ_lt : θ < Real.pi / 6 := by
    by_contra hge
    push Not at hge
    have hle := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], Real.arcsin_le_pi_div_two _⟩ hge
    rw [Real.sin_pi_div_six, hsinθ] at hle
    linarith
  have hcosθ : Real.cos θ = Real.sqrt (((n - d : ℕ) : ℝ) / n) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by positivity)]
    congr 1; rw [Nat.cast_sub hdn.le]; field_simp [hnR.ne']
  have hℓ_ge2 : 2 ≤ ℓ := by
    have hgt : (1 : ℝ) < Real.pi / (4 * θ) - 1 / 2 := by
      have h1 : (3 / 2 : ℝ) < Real.pi / (4 * θ) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    have hceil : (1 : ℝ) < (ℓ : ℝ) := hgt.trans_le (Nat.le_ceil _)
    have : 1 < ℓ := by exact_mod_cast hceil
    omega
  set m := ℓ - 1
  set β : ℝ := (2 * (m : ℝ) + 1) * θ
  have h2div : 2 * (Real.pi / (4 * θ)) = Real.pi / (2 * θ) := by ring
  have hβ_lo : Real.pi / 2 - 2 * θ ≤ β := by
    have hceil : Real.pi / (4 * θ) - 1 / 2 ≤ (ℓ : ℝ) := Nat.le_ceil _
    have hm_eq : (m : ℝ) = (ℓ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ℓ)
    have h3 : 2 * (m : ℝ) + 1 ≥ Real.pi / (2 * θ) - 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hθ_pos.le
    have h5 : (Real.pi / (2 * θ) - 2) * θ = Real.pi / 2 - 2 * θ := by field_simp [hθ_pos.ne']
    linarith
  have hβ_lt : β < Real.pi / 2 := by
    have hlt : (m : ℝ) < Real.pi / (4 * θ) - 1 / 2 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ Real.pi / (4 * θ) - 1 / 2 by
        have : (3 / 2 : ℝ) < Real.pi / (4 * θ) := by rw [lt_div_iff₀ (by positivity)]; linarith
        linarith)
      have hm_eq : (m : ℝ) = (ℓ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ℓ)
      linarith
    have h2 : 2 * (m : ℝ) + 1 < Real.pi / (2 * θ) := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hθ_pos
    have h4 : Real.pi / (2 * θ) * θ = Real.pi / 2 := by field_simp [hθ_pos.ne']
    linarith
  have hβ_pos : 0 < β := by linarith [Real.pi_pos]
  have hsin2θ_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos2θ_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsinβ_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
  have hcosβ_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt⟩
  let cval : ℝ := -(Real.cos (2 * θ) / Real.sin (2 * θ)) * (Real.cos β / Real.sin β)
  have hcval_ge : -1 ≤ cval := by
    dsimp [cval]
    have hle : (Real.cos (2 * θ) / Real.sin (2 * θ)) * (Real.cos β / Real.sin β) ≤ 1 := by
      rw [div_mul_div_comm, div_le_one (mul_pos hsin2θ_pos hsinβ_pos)]
      have h1 : Real.cos β ≤ Real.cos (Real.pi / 2 - 2 * θ) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨hβ_pos.le, by linarith⟩ hβ_lo
      have h2 : Real.sin (Real.pi / 2 - 2 * θ) ≤ Real.sin β :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], hβ_lt.le⟩ hβ_lo
      rw [Real.cos_pi_div_two_sub] at h1
      rw [Real.sin_pi_div_two_sub] at h2
      nlinarith
    linarith
  have hcval_le : cval ≤ 1 := by
    dsimp [cval]
    have hpos : 0 < (Real.cos (2 * θ) / Real.sin (2 * θ)) * (Real.cos β / Real.sin β) := by
      positivity
    linarith
  set φ : ℝ := Real.arccos cval
  have hcosφ : Real.cos φ = cval := Real.cos_arccos hcval_ge hcval_le
  let eφ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have heφ_norm : ‖eφ‖ = 1 := by simp [eφ]
  let w : ℂ := ((Real.cos θ ^ 2 : ℝ) : ℂ) +
    ((Real.sin θ * Real.cos θ * (Real.sin β / Real.cos β) : ℝ) : ℂ) * eφ
  have hw_re : w.re = 1 / 2 := by
    have heφ_re : eφ.re = Real.cos φ := by
      simpa [eφ, mul_comm] using Complex.exp_ofReal_mul_I_re φ
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, heφ_re, hcosφ, cval]
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    rw [hsin2, hcos2]
    have hsθ : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)).ne'
    have hcθ : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    field_simp [hsθ, hcθ, hsinβ_pos.ne', hcosβ_pos.ne']
    ring
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; norm_num at hw_re
  let ζ : ℂ := 1 - w⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 := by
      have h1 : ζ = (w - 1) / w := by dsimp [ζ]; field_simp [hw_ne]
      rw [h1, norm_div, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hw_re]
      ring
    nlinarith [norm_nonneg ζ]
  refine ⟨hℓ_ge2, eφ, ζ, heφ_norm, hζ_norm, ?_⟩
  intro z hz i hi hzi
  rw [grover_iter_pow hn hk hd1 hdn hz m]
  have hcardT : (Finset.univ.filter fun j : Fin (2 ^ k) ↦
      ∃ hj : j.val < n, z ⟨j.val, hj⟩ = true).card = d := by
    rw [← hz]
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2.choose⟩)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.choose_spec⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩,
        Fin.ext rfl⟩)
  have hcardF : (Finset.univ.filter fun j : Fin (2 ^ k) ↦
      ∃ hj : j.val < n, z ⟨j.val, hj⟩ = false).card = n - d := by
    have hF : (Finset.univ.filter fun j : Fin n ↦ z j = false).card = n - d := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun j ↦ z j = true)
      have heq : Finset.univ.filter (fun j : Fin n ↦ ¬ z j = true) =
          Finset.univ.filter (fun j : Fin n ↦ z j = false) := by ext j; cases z j <;> simp
      rw [heq, hz, Finset.card_univ, Fintype.card_fin] at htot; omega
    rw [← hF]
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2.choose⟩)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.choose_spec⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩,
        Fin.ext rfl⟩)
  let v_after : Fin (2 ^ k) → ℂ := phaseOracle n k eφ z *ᵥ fun j ↦
    if hj : j.val < n then
      if z ⟨j.val, hj⟩ then ((Real.sin β / Real.sqrt d : ℝ) : ℂ)
      else ((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ) : ℝ) : ℂ)
    else 0
  have hdot : ∑ j : Fin (2 ^ k), star ((groverUniform n k).ofLp j) * v_after j =
      eφ * ((Real.sin θ * Real.sin β : ℝ) : ℂ) + ((Real.cos θ * Real.cos β : ℝ) : ℂ) := by
    have hterm : ∀ j : Fin (2 ^ k), star ((groverUniform n k).ofLp j) * v_after j =
        (if ∃ hj : j.val < n, z ⟨j.val, hj⟩ = true then
          eφ * (((Real.sin β / Real.sqrt d) / Real.sqrt n : ℝ) : ℂ) else 0) +
        (if ∃ hj : j.val < n, z ⟨j.val, hj⟩ = false then
          (((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ)) / Real.sqrt n : ℝ) : ℂ) else 0) :=
      fun j ↦ by
        simp only [v_after, groverUniform_ofLp, phaseOracle_mulVec_apply]
        by_cases hj : j.val < n
        · cases hzj : z ⟨j.val, hj⟩
          · simp [hj, hzj, div_eq_mul_inv, mul_comm]
          · simp [hj, hzj, div_eq_mul_inv]; ring
        · simp [hj]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcardT, hcardF]
    have h1 : (d : ℂ) * (eφ * (((Real.sin β / Real.sqrt d) / Real.sqrt n : ℝ) : ℂ)) =
        eφ * ((Real.sin θ * Real.sin β : ℝ) : ℂ) := by
      rw [hsinθ, Real.sqrt_div hdR.le]
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdR).ne'
      have hcalc : (d : ℝ) * ((Real.sin β / Real.sqrt d) / Real.sqrt n) =
          Real.sqrt d / Real.sqrt n * Real.sin β := by
        field_simp [hsn, hsd]; rw [Real.sq_sqrt hdR.le]
      calc
        (d : ℂ) * (eφ * (((Real.sin β / Real.sqrt d) / Real.sqrt n : ℝ) : ℂ))
            = eφ * (((d : ℝ) * ((Real.sin β / Real.sqrt d) / Real.sqrt n) : ℝ) : ℂ) := by
              push_cast; ring
        _ = eφ * ((Real.sqrt d / Real.sqrt n * Real.sin β : ℝ) : ℂ) := by rw [hcalc]
    have h2 : ((n - d : ℕ) : ℂ) * (((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ)) /
        Real.sqrt n : ℝ) : ℂ) = ((Real.cos θ * Real.cos β : ℝ) : ℂ) := by
      rw [hcosθ, Real.sqrt_div hndR.le]
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      have hsnd : Real.sqrt ((n - d : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hndR).ne'
      have hcalc : ((n - d : ℕ) : ℝ) *
          ((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ)) / Real.sqrt n) =
          Real.sqrt ((n - d : ℕ) : ℝ) / Real.sqrt n * Real.cos β := by
        field_simp [hsn, hsnd]; rw [Real.sq_sqrt hndR.le]
      simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hcalc
    rw [h1, h2]
  change (groverDiff n k ζ *ᵥ v_after) i = 0
  rw [groverDiff_mulVec_apply]
  have hP : (pureState (groverUniform n k) *ᵥ v_after) i =
      (groverUniform n k).ofLp i * (eφ * ((Real.sin θ * Real.sin β : ℝ) : ℂ) +
        ((Real.cos θ * Real.cos β : ℝ) : ℂ)) := by
    rw [Matrix.mulVec, dotProduct, ← hdot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [pureState_apply]; ring
  rw [hP]
  have hv_i : v_after i = ((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp [v_after, phaseOracle_mulVec_apply, hi, hzi]
  have hs_i : (groverUniform n k).ofLp i = ((Real.sqrt n : ℝ)⁻¹ : ℂ) :=
    groverUniform_ofLp_of_lt hi
  rw [hv_i, hs_i]
  have hfactor : ((Real.sqrt n : ℝ)⁻¹ : ℂ) * (eφ * ((Real.sin θ * Real.sin β : ℝ) : ℂ) +
      ((Real.cos θ * Real.cos β : ℝ) : ℂ)) =
      ((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ) : ℝ) : ℂ) * w := by
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have hsnd : Real.sqrt ((n - d : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hndR).ne'
    have hcβ : Real.cos β ≠ 0 := hcosβ_pos.ne'
    have hrel : (Real.sqrt n)⁻¹ = Real.cos θ / Real.sqrt ((n - d : ℕ) : ℝ) := by
      rw [hcosθ, Real.sqrt_div hndR.le]; field_simp [hsn, hsnd]
    have hrelC : ((Real.sqrt n : ℝ)⁻¹ : ℂ) =
        (Real.cos θ : ℂ) / (Real.sqrt ((n - d : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, hrel, Complex.ofReal_div]
    simp only [w, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hrelC]
    have hcβC : (Real.cos β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcβ
    have hsndC : (Real.sqrt ((n - d : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsnd
    field_simp [hcβC, hsndC]
    ring
  have hkill : (1 : ℂ) + w * (ζ - 1) = 0 := by dsimp [ζ]; field_simp [hw_ne]; ring
  rw [hfactor]
  trans ((Real.cos β / Real.sqrt ((n - d : ℕ) : ℝ) : ℝ) : ℂ) * (1 + w * (ζ - 1))
  · ring
  · rw [hkill, mul_zero]

private def groverBitEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 :=
  (finCongr (pow_succ 2 k)).trans finProdFinEquiv.symm

private lemma groverBitEquiv_zero (k : ℕ) :
    groverBitEquiv k ⟨0, Nat.two_pow_pos (k + 1)⟩ = (⟨0, Nat.two_pow_pos k⟩, 0) := by
  ext <;> simp [groverBitEquiv, finProdFinEquiv]

private def groverFlipBit {n k : ℕ} (x : Fin n → Bool) (i : Fin (2 ^ k)) (b : Fin 2) : Fin 2 :=
  if hi : i.val < n then if x ⟨i.val, hi⟩ then ⟨1 - b.val, by omega⟩ else b else b

private lemma groverFlipBit_involutive {n k : ℕ} (x : Fin n → Bool) (i : Fin (2 ^ k)) (b : Fin 2) :
    groverFlipBit x i (groverFlipBit x i b) = b := by
  dsimp only [groverFlipBit]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    by_cases hx : x ⟨i.val, hi⟩ = true
    · simp only [hx, ↓reduceIte]; ext; dsimp; omega
    · have hxf : x ⟨i.val, hi⟩ = false := Bool.eq_false_iff.mpr hx
      simp [hxf]
  · simp only [hi, ↓reduceDIte]

private def groverQmat (n k : ℕ) (x : Fin n → Bool) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun r c ↦
    let (i, b) := groverBitEquiv k r
    if c = (groverBitEquiv k).symm (i, groverFlipBit x i b) then 1 else 0

private lemma groverQmat_mem_unitary {n k : ℕ} (x : Fin n → Bool) :
    groverQmat n k x ∈ Matrix.unitaryGroup (Fin (2 ^ (k + 1))) ℂ := by
  let σ : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun r ↦ (groverBitEquiv k).symm
        ((groverBitEquiv k r).1, groverFlipBit x (groverBitEquiv k r).1 (groverBitEquiv k r).2)
      invFun := fun r ↦ (groverBitEquiv k).symm
        ((groverBitEquiv k r).1, groverFlipBit x (groverBitEquiv k r).1 (groverBitEquiv k r).2)
      left_inv := fun r ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, groverFlipBit_involutive, Equiv.symm_apply_apply]
      right_inv := fun r ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, groverFlipBit_involutive, Equiv.symm_apply_apply] }
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, groverQmat, Matrix.of_apply]
  have hEq : ∀ r c,
      (if c = (groverBitEquiv k).symm
          ((groverBitEquiv k r).1, groverFlipBit x (groverBitEquiv k r).1 (groverBitEquiv k r).2)
        then (1 : ℂ) else 0) =
      if c = σ r then 1 else 0 := fun _ _ ↦ rfl
  simp_rw [hEq]
  rw [Finset.sum_eq_single (σ.symm p) (fun r _ hr ↦ by
    have hne : p ≠ σ r := fun h ↦ hr (σ.injective (by rw [Equiv.apply_symm_apply, h]))
    simp [hne]) (by simp)]
  simp [Equiv.apply_symm_apply, eq_comm]

private def groverRmat (n k : ℕ) (eφ : ℂ) (y : Fin n → Bool) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.diagonal fun r ↦
    let (i, b) := groverBitEquiv k r
    if hi : i.val < n then (if xor (b.val == 1) (y ⟨i.val, hi⟩) then eφ else 1) else 1

private lemma groverRmat_mem_unitary {n k : ℕ} {eφ : ℂ} (heφ : ‖eφ‖ = 1) (y : Fin n → Bool) :
    groverRmat n k eφ y ∈ Matrix.unitaryGroup (Fin (2 ^ (k + 1))) ℂ := by
  have hζc : (starRingEnd ℂ) eφ * eφ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, heφ]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [groverRmat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single p
    (fun r _ hr ↦ by simp [Matrix.diagonal_apply_ne _ hr]) (by simp)]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    split_ifs <;> simp [hζc]
  · simp [hpq]

private lemma groverQmat_mul_Rmat_mul_Qmat {n k : ℕ} (eφ : ℂ) (x y : Fin n → Bool)
    (v : Fin (2 ^ k) → ℂ) :
    (groverQmat n k x * groverRmat n k eφ y * groverQmat n k x) *ᵥ
        (fun r ↦ if (groverBitEquiv k r).2 = 0 then v (groverBitEquiv k r).1 else 0) =
      fun r ↦ if (groverBitEquiv k r).2 = 0 then
        (phaseOracle n k eφ (fun j ↦ xor (x j) (y j)) *ᵥ v) (groverBitEquiv k r).1 else 0 := by
  have hQmul : ∀ (w : Fin (2 ^ (k + 1)) → ℂ) (r : Fin (2 ^ (k + 1))),
      (groverQmat n k x *ᵥ w) r =
        w ((groverBitEquiv k).symm
          ((groverBitEquiv k r).1,
            groverFlipBit x (groverBitEquiv k r).1 (groverBitEquiv k r).2)) := fun w r ↦ by
    rw [Matrix.mulVec, dotProduct]
    simp only [groverQmat, Matrix.of_apply]
    rw [Finset.sum_eq_single
      ((groverBitEquiv k).symm
        ((groverBitEquiv k r).1,
          groverFlipBit x (groverBitEquiv k r).1 (groverBitEquiv k r).2))
      (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp
  ext r
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQmul]
  simp only [groverRmat, Matrix.mulVec_diagonal, hQmul, Equiv.apply_symm_apply]
  have hb : (groverBitEquiv k r).2 = 0 ∨ (groverBitEquiv k r).2 = ⟨1, by omega⟩ := by
    rcases Fin.eq_zero_or_eq_succ (groverBitEquiv k r).2 with h0 | ⟨j, hj⟩
    · exact Or.inl h0
    · exact Or.inr (by rw [hj, Subsingleton.elim j 0]; rfl)
  by_cases hi : (groverBitEquiv k r).1.val < n
  · cases hx : x ⟨(groverBitEquiv k r).1.val, hi⟩ <;>
      cases hy : y ⟨(groverBitEquiv k r).1.val, hi⟩ <;>
      rcases hb with hb | hb <;>
      simp [groverFlipBit, hi, hx, hy, hb, phaseOracle_mulVec_apply]
  · rcases hb with hb | hb <;>
      simp [groverFlipBit, hi, hb, phaseOracle_mulVec_apply]

private noncomputable def groverLiftG (n k : ℕ) (ζ : ℂ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun r c ↦
    if (groverBitEquiv k r).2 = (groverBitEquiv k c).2 then
      groverDiff n k ζ (groverBitEquiv k r).1 (groverBitEquiv k c).1
    else 0

private lemma groverLiftG_mem_unitary {n k : ℕ} {ζ : ℂ} (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (hζ : ‖ζ‖ = 1) :
    groverLiftG n k ζ ∈ Matrix.unitaryGroup (Fin (2 ^ (k + 1))) ℂ := by
  have hGG : (groverDiff n k ζ)ᴴ * groverDiff n k ζ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (groverDiff_mem_unitary hn hk hζ)
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, groverLiftG, Matrix.of_apply]
  rw [← Equiv.sum_comp (groverBitEquiv k).symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases hb : (groverBitEquiv k p).2 = (groverBitEquiv k q).2
  · rw [Finset.sum_comm, Finset.sum_eq_single (groverBitEquiv k p).2
      (fun b _ hbp ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hbp]) (by simp)]
    simp only [hb, ↓reduceIte]
    have hent := congrFun (congrFun hGG (groverBitEquiv k p).1) (groverBitEquiv k q).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hent
    rw [hent]
    by_cases hi : (groverBitEquiv k p).1 = (groverBitEquiv k q).1
    · have hpq : p = q := (groverBitEquiv k).injective (Prod.ext hi hb)
      simp [hpq]
    · have hpq : p ≠ q := fun h ↦ hi (congrArg (fun t ↦ (groverBitEquiv k t).1) h)
      simp [hi, hpq]
  · have hpq : p ≠ q := fun h ↦ hb (congrArg (fun t ↦ (groverBitEquiv k t).2) h)
    simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : b = (groverBitEquiv k p).2
    · subst h1; simp [hb]
    · simp [h1]

private def groverEmbedQ (n k : ℕ) {A₀ : Type} [DecidableEq A₀] (x : Fin n → Bool) :
    Matrix ((Fin (2 ^ k) × A₀) × Fin (2 ^ (k + 1)))
      ((Fin (2 ^ k) × A₀) × Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun p q ↦
    if p.1.2 = q.1.2 ∧ p.1.1 = (groverBitEquiv k q.2).1 then
      groverQmat n k x p.2 ((groverBitEquiv k).symm (q.1.1, (groverBitEquiv k q.2).2))
    else 0

private lemma groverEmbedQ_mem_unitary {n k : ℕ} {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
    (x : Fin n → Bool) :
    groverEmbedQ n k (A₀ := A₀) x ∈
      Matrix.unitaryGroup ((Fin (2 ^ k) × A₀) × Fin (2 ^ (k + 1))) ℂ := by
  have hQQ : (groverQmat n k x)ᴴ * groverQmat n k x = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (groverQmat_mem_unitary (k := k) x)
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨i₁, a₁⟩, m₁⟩ ⟨⟨i₂, a₂⟩, m₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, groverEmbedQ,
    Matrix.of_apply]
  by_cases ha : a₁ = a₂ ∧ (groverBitEquiv k m₁).1 = (groverBitEquiv k m₂).1
  · rcases ha with ⟨rfl, hm1⟩
    rw [Finset.sum_eq_single ((groverBitEquiv k m₁).1, a₁)
      (fun ⟨j, a⟩ _ hja ↦ Finset.sum_eq_zero fun r _ ↦ by
        have hne : ¬ (a = a₁ ∧ j = (groverBitEquiv k m₁).1) := fun ⟨h1, h2⟩ ↦ hja (Prod.ext h2 h1)
        simp only [hne, ↓reduceIte, star_zero, zero_mul]) (by simp)]
    simp only [hm1, and_self, ↓reduceIte]
    have hent := congrFun
      (congrFun hQQ ((groverBitEquiv k).symm (i₁, (groverBitEquiv k m₁).2)))
      ((groverBitEquiv k).symm (i₂, (groverBitEquiv k m₂).2))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hent
    rw [hent]
    by_cases h2 : (groverBitEquiv k).symm (i₁, (groverBitEquiv k m₁).2) =
        (groverBitEquiv k).symm (i₂, (groverBitEquiv k m₂).2)
    · have hpair := (groverBitEquiv k).symm.injective h2
      have hi : i₁ = i₂ := congrArg Prod.fst hpair
      have hb : (groverBitEquiv k m₁).2 = (groverBitEquiv k m₂).2 := (Prod.mk.inj hpair).2
      have hm : m₁ = m₂ := (groverBitEquiv k).injective (Prod.ext hm1 hb)
      simp [hi, hm]
    · have hne : ((i₁, a₁), m₁) ≠ ((i₂, a₁), m₂) := fun h ↦ by
        have hi : i₁ = i₂ := congrArg (fun t ↦ t.1.1) h
        have hm : m₁ = m₂ := congrArg Prod.snd h
        exact h2 (by rw [hi, hm])
      simp [h2, hne]
  · have hne : ((i₁, a₁), m₁) ≠ ((i₂, a₂), m₂) := fun h ↦
      ha ⟨congrArg (fun t ↦ t.1.2) h, congrArg (fun t ↦ (groverBitEquiv k t.2).1) h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨j, a⟩ _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : a = a₁ ∧ j = (groverBitEquiv k m₁).1
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, ha, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

private def groverCopyP' (n k : ℕ) {A₀ : Type} [DecidableEq A₀] (x : Fin n → Bool) :
    Matrix ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1)))
      ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun p q ↦
    if p.1.2 = q.1.2 ∧ (groverBitEquiv k p.1.1).2 = (groverBitEquiv k q.1.1).2 ∧
        ((groverBitEquiv k p.1.1).1, p.2) =
          copyBitEquiv n k x ((groverBitEquiv k q.1.1).1, q.2) then
      1
    else 0

private lemma groverCopyP'_mem_unitary {n k : ℕ} {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
    (x : Fin n → Bool) :
    groverCopyP' n k (A₀ := A₀) x ∈
      Matrix.unitaryGroup ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1))) ℂ := by
  let σ : ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1))) ≃
      ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1))) :=
    { toFun := fun ⟨⟨r, a⟩, m⟩ ↦
        let res := copyBitEquiv n k x ((groverBitEquiv k r).1, m)
        (((groverBitEquiv k).symm (res.1, (groverBitEquiv k r).2), a), res.2)
      invFun := fun ⟨⟨r, a⟩, m⟩ ↦
        let res := (copyBitEquiv n k x).symm ((groverBitEquiv k r).1, m)
        (((groverBitEquiv k).symm (res.1, (groverBitEquiv k r).2), a), res.2)
      left_inv := fun ⟨⟨r, a⟩, m⟩ ↦ by simp
      right_inv := fun ⟨⟨r, a⟩, m⟩ ↦ by simp }
  have hEq : groverCopyP' n k (A₀ := A₀) x =
      Matrix.of fun p q ↦ if p = σ q then (1 : ℂ) else 0 := by
    ext ⟨⟨r₁, a₁⟩, m₁⟩ ⟨⟨r₂, a₂⟩, m₂⟩
    simp only [groverCopyP', σ, Matrix.of_apply, Equiv.coe_fn_mk, Prod.mk.injEq]
    have hiff : (a₁ = a₂ ∧ (groverBitEquiv k r₁).2 = (groverBitEquiv k r₂).2 ∧
        ((groverBitEquiv k r₁).1, m₁) = copyBitEquiv n k x ((groverBitEquiv k r₂).1, m₂)) ↔
        (r₁ = (groverBitEquiv k).symm
          ((copyBitEquiv n k x ((groverBitEquiv k r₂).1, m₂)).1, (groverBitEquiv k r₂).2) ∧
          a₁ = a₂) ∧
        m₁ = (copyBitEquiv n k x ((groverBitEquiv k r₂).1, m₂)).2 := by
      constructor
      · rintro ⟨ha, hb, hp⟩
        have hp1 := congrArg Prod.fst hp
        have hp2 := congrArg Prod.snd hp
        refine ⟨⟨(groverBitEquiv k).injective
          (by rw [Equiv.apply_symm_apply]; exact Prod.ext hp1 hb), ha⟩, hp2⟩
      · rintro ⟨⟨hr, ha⟩, hm⟩
        refine ⟨ha, by rw [hr, Equiv.apply_symm_apply], Prod.ext ?_ hm⟩
        rw [hr, Equiv.apply_symm_apply]
    exact if_congr hiff rfl rfl
  rw [hEq, Matrix.mem_unitaryGroup_iff']
  ext p q; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ p)
    (fun r _ hr ↦ by simp only [hr, ↓reduceIte, star_zero, zero_mul]) (by simp)]
  simp only [↓reduceIte, star_one, one_mul, σ.injective.eq_iff]

private noncomputable def groverW3ext (n k : ℕ) {A₀ : Type} [DecidableEq A₀] (ζ : ℂ)
    (x : Fin n → Bool) :
    Matrix ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1)))
      ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun p q ↦
    if p.1.2 = q.1.2 ∧ p.2 = q.2 then (groverLiftG n k ζ * groverQmat n k x) p.1.1 q.1.1 else 0

private lemma groverW3ext_mem_unitary {n k : ℕ} {A₀ : Type} [Fintype A₀] [DecidableEq A₀] {ζ : ℂ}
    (hn : 0 < n) (hk : n ≤ 2 ^ k) (hζ : ‖ζ‖ = 1) (x : Fin n → Bool) :
    groverW3ext n k (A₀ := A₀) ζ x ∈
      Matrix.unitaryGroup ((Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) × Fin (2 ^ (k + 1))) ℂ := by
  let W3 := groverLiftG n k ζ * groverQmat n k x
  have hW3 : W3 ∈ Matrix.unitaryGroup (Fin (2 ^ (k + 1))) ℂ :=
    Submonoid.mul_mem _ (groverLiftG_mem_unitary hn hk hζ) (groverQmat_mem_unitary x)
  have hWW : W3ᴴ * W3 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW3
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨r₁, a₁⟩, m₁⟩ ⟨⟨r₂, a₂⟩, m₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, groverW3ext, Matrix.of_apply]
  by_cases ham : a₁ = a₂ ∧ m₁ = m₂
  · rcases ham with ⟨rfl, rfl⟩
    simp only [Prod.mk.injEq, and_true]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ r : Fin (2 ^ (k + 1)), (∑ a : Fin (2 ^ k) × A₀, ∑ m : Fin (2 ^ (k + 1)),
        star (if a = a₁ ∧ m = m₁ then W3 r r₁ else 0) *
        (if a = a₁ ∧ m = m₁ then W3 r r₂ else 0)) = star (W3 r r₁) * W3 r r₂ := fun r ↦ by
      rw [Finset.sum_eq_single a₁
        (fun a _ ha ↦ Finset.sum_eq_zero fun m _ ↦ by simp only [ha, false_and, ↓reduceIte,
          star_zero, zero_mul]) (by simp)]
      rw [Finset.sum_eq_single m₁
        (fun m _ hm ↦ by simp only [hm, and_false, ↓reduceIte, star_zero, zero_mul]) (by simp)]
      simp only [and_self, ↓reduceIte]
    trans ∑ r : Fin (2 ^ (k + 1)), star (W3 r r₁) * W3 r r₂
    · exact Finset.sum_congr rfl fun r _ ↦ h1 r
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hWW r₁) r₂
  · have hne : ((r₁, a₁), m₁) ≠ ((r₂, a₂), m₂) := fun h ↦
      ham ⟨congrArg (fun p ↦ p.1.2) h, congrArg Prod.snd h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨r, a⟩ _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases h1 : a = a₁ ∧ m = m₁
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, ham, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

private def groverTailIsEq (n k : ℕ) (y : Fin n → Bool) (m : Fin (2 ^ (k + 1))) : Bool :=
  let (i, b) := groverBitEquiv k m
  if hi : i.val < n then decide ((b.val == 1) = y ⟨i.val, hi⟩) else true

private def groverTailMeas (n k : ℕ) {B₀ : Type} [Fintype B₀] [DecidableEq B₀]
    (y : Fin n → Bool) : POVM Bool (Fin (2 ^ (k + 1)) × (Fin (2 ^ (k + 1)) × B₀)) where
  effect b := Matrix.diagonal fun p ↦ if groverTailIsEq n k y p.1 = b then 1 else 0
  posSemidef _ := Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by split_ifs <;> norm_num
  sum_effect := by
    rw [Fintype.sum_bool]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      cases h : groverTailIsEq n k y p.1 <;> simp [h]
    · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

private noncomputable def groverTailStep3 (n k : ℕ) {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀]
    [DecidableEq A₀] [DecidableEq B₀] {ζ : ℂ} (hn : 0 < n) (hk : n ≤ 2 ^ k) (hζ : ‖ζ‖ = 1) :
    QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool
      (Fin (2 ^ (k + 1)) × (Fin (2 ^ k) × A₀)) (Fin (2 ^ (k + 1)) × B₀) :=
  QuantumProtocol.alice (k + 1)
    (fun x ↦ groverCopyP' n k (A₀ := A₀) x * groverW3ext n k (A₀ := A₀) ζ x)
    (fun x ↦ Submonoid.mul_mem _ (groverCopyP'_mem_unitary x)
      (groverW3ext_mem_unitary hn hk hζ x))
    (.finish (groverTailMeas n k))

private noncomputable def groverTailProto (n k : ℕ) {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀]
    [DecidableEq A₀] [DecidableEq B₀] {eφ ζ : ℂ} (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (heφ : ‖eφ‖ = 1) (hζ : ‖ζ‖ = 1) :
    QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool (Fin (2 ^ k) × A₀) B₀ :=
  QuantumProtocol.alice (k + 1) (groverEmbedQ n k (A₀ := A₀))
    (fun x ↦ groverEmbedQ_mem_unitary x)
    (QuantumProtocol.bob (k + 1)
      (fun y ↦ transferUnitary (R := B₀) (k + 1) (groverRmat n k eφ y))
      (fun y ↦ transferUnitary_mem_unitary (k + 1) (groverRmat_mem_unitary heφ y))
      (groverTailStep3 n k hn hk hζ))

private theorem groverTailProto_correct {n k : ℕ} {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀]
    [DecidableEq A₀] [DecidableEq B₀] {eφ ζ : ℂ} (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (heφ : ‖eφ‖ = 1) (hζ : ‖ζ‖ = 1)
    (a₀ : A₀) (b₀ : B₀) (x y : Fin n → Bool) (ψ : Fin (2 ^ k) → ℂ)
    (hnorm : ‖aliceHold a₀ b₀ ψ‖ = 1)
    (hsupp_in : ∀ i : Fin (2 ^ k), ¬ (i.val < n) → ψ i = 0)
    (hzero_out : x ≠ y → ∀ (i : Fin (2 ^ k)) (hi : i.val < n), x ⟨i.val, hi⟩ = y ⟨i.val, hi⟩ →
      (groverDiff n k ζ *ᵥ (phaseOracle n k eφ (fun j ↦ xor (x j) (y j)) *ᵥ ψ)) i = 0) :
    (groverTailProto n k (A₀ := A₀) (B₀ := B₀) hn hk heφ hζ).outProb x y
      (aliceHold a₀ b₀ ψ) (promiseEqFun x y) = 1 := by
  let ψext : Fin (2 ^ (k + 1)) → ℂ := fun r ↦
    if (groverBitEquiv k r).2 = 0 then ψ (groverBitEquiv k r).1 else 0
  let i0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  let m0 : Fin (2 ^ (k + 1)) := ⟨0, Nat.two_pow_pos (k + 1)⟩
  have hstep1 : aliceStep (k + 1) (groverEmbedQ n k (A₀ := A₀) x) (aliceHold a₀ b₀ ψ) =
      bobHold (i0, a₀) b₀ (groverQmat n k x *ᵥ ψext) := by
    ext ⟨⟨i, a⟩, ⟨m, b⟩⟩
    rw [aliceStep_apply]
    simp only [groverEmbedQ, Matrix.of_apply, aliceHold_ofLp, bobHold_ofLp, Prod.mk.injEq,
      groverBitEquiv_zero, Fintype.sum_prod_type]
    dsimp only [i0]
    by_cases hcond : (i = ⟨0, Nat.two_pow_pos k⟩ ∧ a = a₀) ∧ b = b₀
    · rcases hcond with ⟨⟨hi0, ha0⟩, hb0⟩
      subst hi0; subst ha0; subst hb0
      simp only [and_self, ↓reduceIte, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (groverBitEquiv k).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha']) (by simp)]
      rw [Finset.sum_eq_single (0 : Fin 2) (fun b' _ hb' ↦ by simp [ψext, hb']) (by simp)]
      simp [ψext]
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
      by_cases h1 : a = a' ∧ i = ⟨0, Nat.two_pow_pos k⟩
      · by_cases h2 : a' = a₀ ∧ b = b₀
        · exfalso; exact hcond ⟨⟨h1.2, h1.1.trans h2.1⟩, h2.2⟩
        · simp [h2]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hstep2 : bobStep (k + 1)
      (transferUnitary (R := B₀) (k + 1) (groverRmat n k eφ y))
      (bobHold (i0, a₀) b₀ (groverQmat n k x *ᵥ ψext)) =
      aliceHold (i0, a₀) (m0, b₀) (groverRmat n k eφ y *ᵥ (groverQmat n k x *ᵥ ψext)) :=
    bobStep_transferUnitary (k + 1) (groverRmat n k eφ y) _ _ _
  let ψfin : Fin (2 ^ k) → ℂ :=
    groverDiff n k ζ *ᵥ (phaseOracle n k eφ (fun j ↦ xor (x j) (y j)) *ᵥ ψ)
  have hstep3_vec : (groverLiftG n k ζ * groverQmat n k x) *ᵥ
      (groverRmat n k eφ y *ᵥ (groverQmat n k x *ᵥ ψext)) =
      fun r ↦ if (groverBitEquiv k r).2 = 0 then ψfin (groverBitEquiv k r).1 else 0 := by
    have h1 : (groverLiftG n k ζ * groverQmat n k x) *ᵥ
        (groverRmat n k eφ y *ᵥ (groverQmat n k x *ᵥ ψext)) =
        groverLiftG n k ζ *ᵥ
          ((groverQmat n k x * groverRmat n k eφ y * groverQmat n k x) *ᵥ ψext) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, groverQmat_mul_Rmat_mul_Qmat eφ x y ψ]
    ext r
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (groverBitEquiv k).symm, Fintype.sum_prod_type]
    simp only [groverLiftG, Matrix.of_apply, Equiv.apply_symm_apply]
    by_cases hb : (groverBitEquiv k r).2 = 0
    · simp only [hb, ↓reduceIte]
      rw [Finset.sum_comm, Finset.sum_eq_single (0 : Fin 2)
        (fun b' _ hb' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hb']) (by simp)]
      simp only [↓reduceIte, ψfin, Matrix.mulVec, dotProduct]
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
      by_cases h1 : b' = 0
      · subst h1; simp [hb]
      · simp [h1]
  have hsupp_fin : ∀ i : Fin (2 ^ k), ¬ (i.val < n) → ψfin i = 0 := fun i hi ↦ by
    dsimp only [ψfin]
    rw [groverDiff_mulVec_apply]
    have hv0 : (phaseOracle n k eφ (fun j ↦ xor (x j) (y j)) *ᵥ ψ) i = 0 := by
      simp [phaseOracle_mulVec_apply, hi, hsupp_in i hi]
    have hg0 : (groverUniform n k).ofLp i = 0 := groverUniform_ofLp_of_not_lt hi
    have hP0 : (pureState (groverUniform n k) *ᵥ
        (phaseOracle n k eφ (fun j ↦ xor (x j) (y j)) *ᵥ ψ)) i = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [pureState_apply, hg0]
    rw [hv0, hP0]; ring
  dsimp only [groverTailProto]
  rw [QuantumProtocol.outProb_alice, QuantumProtocol.outProb_bob, hstep1, hstep2]
  let a₁ : Fin (2 ^ k) × A₀ := (i0, a₀)
  let b₁ : Fin (2 ^ (k + 1)) × B₀ := (m0, b₀)
  let v_in : Fin (2 ^ (k + 1)) → ℂ := groverRmat n k eφ y *ᵥ (groverQmat n k x *ᵥ ψext)
  have hnorm_in : ‖aliceHold a₁ b₁ v_in‖ = 1 := by
    rw [← hstep2, norm_bobStep (k + 1)
        (transferUnitary_mem_unitary (k + 1) (groverRmat_mem_unitary heφ y)),
      ← hstep1, norm_aliceStep (k + 1) (groverEmbedQ_mem_unitary x), hnorm]
  let msgOf (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
    (groverBitEquiv k).symm
      (i, if hi : i.val < n then (if x ⟨i.val, hi⟩ then ⟨1, by omega⟩ else 0) else 0)
  have hcopy0 : ∀ i : Fin (2 ^ k),
      copyBitEquiv n k x (i, ⟨0, Nat.two_pow_pos (k + 1)⟩) = (i, msgOf i) :=
    fun i ↦ copyBitEquiv_zero n k x i
  let step3 := groverTailStep3 n k (A₀ := A₀) (B₀ := B₀) hn hk hζ
  change step3.outProb x y (aliceHold a₁ b₁ v_in) (promiseEqFun x y) = 1
  have hsum := step3.sum_outProb x y (aliceHold a₁ b₁ v_in)
  rw [Fintype.sum_bool, hnorm_in, one_pow] at hsum
  have hprob_form : ∀ target : Bool,
      step3.outProb x y (aliceHold a₁ b₁ v_in) target =
      ∑ m : Fin (2 ^ (k + 1)), ∑ b : Fin (2 ^ (k + 1)) × B₀,
        if groverTailIsEq n k y m = target then
          ∑ r : Fin (2 ^ (k + 1)), ∑ a : Fin (2 ^ k) × A₀,
            if a = a₁ ∧ b = b₁ ∧ (groverBitEquiv k r).2 = 0 ∧
                m = msgOf (groverBitEquiv k r).1 then
              ‖ψfin (groverBitEquiv k r).1‖ ^ 2
            else 0
        else 0 := fun target ↦ by
    dsimp only [step3, groverTailStep3]
    rw [QuantumProtocol.outProb_alice, QuantumProtocol.outProb_finish]
    dsimp only [POVM.densityProb, groverTailMeas]
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (m, b)
      (fun q _ hq ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hq)]) (by simp)]
    rw [Matrix.diagonal_apply_eq]
    simp only [partialTraceLeft_apply, pureState_apply]
    rw [Fintype.sum_prod_type]
    change ((if groverTailIsEq n k y m = target then (1 : ℂ) else 0) * _).re = _
    by_cases hm : groverTailIsEq n k y m = target
    · simp only [hm, ↓reduceIte, one_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hent : (aliceStep (k + 1)
          (groverCopyP' n k (A₀ := A₀) x * groverW3ext n k (A₀ := A₀) ζ x)
          (aliceHold a₁ b₁ v_in)).ofLp ((r, a), (m, b)) =
          if a = a₁ ∧ b = b₁ ∧ (groverBitEquiv k r).2 = 0 ∧
              m = msgOf (groverBitEquiv k r).1 then
            ψfin (groverBitEquiv k r).1
          else 0 := by
        rw [aliceStep_apply, Fintype.sum_prod_type]
        have hU0 : ∀ (r' : Fin (2 ^ (k + 1))) (a' : Fin (2 ^ k) × A₀),
            (groverCopyP' n k (A₀ := A₀) x * groverW3ext n k (A₀ := A₀) ζ x)
              ((r, a), m) ((r', a'), ⟨0, Nat.two_pow_pos (k + 1)⟩) =
            if a = a' ∧ m = msgOf (groverBitEquiv k r).1 then
              (groverLiftG n k ζ * groverQmat n k x) r r'
            else 0 := fun r' a' ↦ by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single ((r, a'), ⟨0, Nat.two_pow_pos (k + 1)⟩)]
          · simp only [groverCopyP', groverW3ext, Matrix.of_apply, and_self, ↓reduceIte, hcopy0,
              Prod.mk.injEq, true_and]
            split_ifs <;> simp
          · rintro ⟨⟨r'', a''⟩, s⟩ _ hne
            simp only [groverCopyP', groverW3ext, Matrix.of_apply]
            by_cases h2 : a'' = a' ∧ s = ⟨0, Nat.two_pow_pos (k + 1)⟩
            · rcases h2 with ⟨rfl, rfl⟩
              have hrne : r'' ≠ r := fun hr ↦ hne (by subst hr; rfl)
              have hne' : ¬ (a = a'' ∧
                  (groverBitEquiv k r).2 = (groverBitEquiv k r'').2 ∧
                  ((groverBitEquiv k r).1, m) =
                    copyBitEquiv n k x
                      ((groverBitEquiv k r'').1, ⟨0, Nat.two_pow_pos (k + 1)⟩)) :=
                fun ⟨_, hb, hp⟩ ↦ by
                  rw [hcopy0] at hp
                  exact hrne ((groverBitEquiv k).injective
                    (Prod.ext (congrArg Prod.fst hp).symm hb.symm))
              simp only [hne', ↓reduceIte, zero_mul]
            · simp only [h2, ↓reduceIte, mul_zero]
          · simp
        trans ∑ r' : Fin (2 ^ (k + 1)), ∑ a' : Fin (2 ^ k) × A₀,
            (if a = a' ∧ m = msgOf (groverBitEquiv k r).1 then
              (groverLiftG n k ζ * groverQmat n k x) r r' else 0) *
            (if a' = a₁ ∧ b = b₁ then v_in r' else 0)
        · exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun a' _ ↦ by
            rw [hU0 r' a']; rfl
        have hsum_val : (∑ r' : Fin (2 ^ (k + 1)),
            (groverLiftG n k ζ * groverQmat n k x) r r' * v_in r') =
            if (groverBitEquiv k r).2 = 0 then ψfin (groverBitEquiv k r).1 else 0 := by
          simpa only [v_in, Matrix.mulVec, dotProduct] using congrFun hstep3_vec r
        by_cases hcond : a = a₁ ∧ b = b₁ ∧ m = msgOf (groverBitEquiv k r).1
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          have h1 : (∑ r' : Fin (2 ^ (k + 1)), ∑ a' : Fin (2 ^ k) × A₀,
              (if a₁ = a' ∧ msgOf (groverBitEquiv k r).1 = msgOf (groverBitEquiv k r).1 then
                (groverLiftG n k ζ * groverQmat n k x) r r' else 0) *
              (if a' = a₁ ∧ b₁ = b₁ then v_in r' else 0)) =
              ∑ r' : Fin (2 ^ (k + 1)),
                (groverLiftG n k ζ * groverQmat n k x) r r' * v_in r' := by
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.sum_eq_single a₁ (fun a' _ ha' ↦ by simp [ha']) (by simp)]
            simp
          rw [h1, hsum_val]
          by_cases hb0 : (groverBitEquiv k r).2 = 0 <;> simp [hb0]
        · have hneg : ¬ (a = a₁ ∧ b = b₁ ∧ (groverBitEquiv k r).2 = 0 ∧
              m = msgOf (groverBitEquiv k r).1) :=
            fun ⟨h1, h2, _, h3⟩ ↦ hcond ⟨h1, h2, h3⟩
          simp only [hneg, ↓reduceIte]
          refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
          by_cases h1 : a = a' ∧ m = msgOf (groverBitEquiv k r).1
          · by_cases h2 : a' = a₁ ∧ b = b₁
            · exfalso; exact hcond ⟨h1.1.trans h2.1, h2.2, h1.2⟩
            · simp [h2]
          · simp [h1]
      rw [hent]
      split_ifs
      · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · simp
    · simp [hm]
  by_cases hxy : x = y
  · subst hxy; simp only [promiseEqFun_apply, decide_true]
    have hf0 : step3.outProb x x (aliceHold a₁ b₁ v_in) false = 0 := by
      rw [hprob_form false]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hm
      · refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with hcond
        · rcases hcond with ⟨_, _, _, rfl⟩
          by_cases hi : (groverBitEquiv k r).1.val < n
          · exfalso
            have htrue : groverTailIsEq n k x (msgOf (groverBitEquiv k r).1) = true := by
              simp only [groverTailIsEq, msgOf, Equiv.apply_symm_apply, hi, ↓reduceDIte]
              cases x ⟨(groverBitEquiv k r).1.val, hi⟩ <;> rfl
            rw [htrue] at hm; exact Bool.false_ne_true hm.symm
          · rw [hsupp_fin _ hi, norm_zero, zero_pow two_ne_zero]
        · rfl
      · rfl
    linarith
  · simp only [promiseEqFun_apply, decide_eq_false hxy]
    have ht0 : step3.outProb x y (aliceHold a₁ b₁ v_in) true = 0 := by
      rw [hprob_form true]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hm
      · refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with hcond
        · rcases hcond with ⟨_, _, _, rfl⟩
          by_cases hi : (groverBitEquiv k r).1.val < n
          · have heq : x ⟨(groverBitEquiv k r).1.val, hi⟩ =
                y ⟨(groverBitEquiv k r).1.val, hi⟩ := by
              simp only [groverTailIsEq, msgOf, Equiv.apply_symm_apply, hi, ↓reduceDIte,
                decide_eq_true_eq] at hm
              cases hx : x ⟨(groverBitEquiv k r).1.val, hi⟩ <;> simp [hx] at hm <;> exact hm.symm
            dsimp only [ψfin]
            rw [hzero_out hxy _ hi heq, norm_zero, zero_pow two_ne_zero]
          · rw [hsupp_fin _ hi, norm_zero, zero_pow two_ne_zero]
        · rfl
      · rfl
    linarith

/-- Continuation-passing `r`-round distributed Grover front-end (`r ≥ 1`): mutually inductively
produces schemes prepending `r` rounds (`r * k` qubits) before any Alice- or Bob-receiving
continuation, delivering `U_y (G U_{x ⊕ y})^{r-1} |s⟩` to Alice or `U_x (G U_{x ⊕ y})^{r-1} |s⟩`
to Bob. -/
private theorem grover_cps_chain {n : ℕ} (hn : 0 < n) :
    let k := Nat.clog 2 n
    ∀ r : ℕ, 1 ≤ r →
      (∀ (R₀ Q₀ : ℕ)
         (contA : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B],
           QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool (Fin (2 ^ k) × A) B),
         (∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B],
           (contA (A := A) (B := B)).numRounds = R₀ ∧
           (contA (A := A) (B := B)).numQubits = Q₀) →
         ∃ (S : QuantumProtocol.Scheme (Fin n → Bool) (Fin n → Bool) Bool),
           S.numRounds = r + R₀ ∧ S.numQubits = r * k + Q₀ ∧
           ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
             (a₀ : A) (b₀ : B),
             ∀ x y b, S.prob x y b =
               (contA (A := A) (B := B)).outProb x y
                 (aliceHold a₀ b₀
                   ((phaseOracle n k (-1) y *
                     (stdGroverDiff n k *
                       phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (r - 1)) *ᵥ
                     (groverUniform n k).ofLp)) b) ∧
      (∀ (R₀ Q₀ : ℕ)
         (contB : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B],
           QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool A (Fin (2 ^ k) × B)),
         (∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B],
           (contB (A := A) (B := B)).numRounds = R₀ ∧
           (contB (A := A) (B := B)).numQubits = Q₀) →
         ∃ (S : QuantumProtocol.Scheme (Fin n → Bool) (Fin n → Bool) Bool),
           S.numRounds = r + R₀ ∧ S.numQubits = r * k + Q₀ ∧
           ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
             (a₀ : A) (b₀ : B),
             ∀ x y b, S.prob x y b =
               (contB (A := A) (B := B)).outProb x y
                 (bobHold a₀ b₀
                   ((phaseOracle n k (-1) x *
                     (stdGroverDiff n k *
                       phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (r - 1)) *ᵥ
                     (groverUniform n k).ofLp)) b) := by
  classical
  intro k
  have hk : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  have hprep_vec : ∀ z : Fin n → Bool, ∃ U : Matrix (Fin 1 × Fin (2 ^ k)) (Fin 1 × Fin (2 ^ k)) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 1 × Fin (2 ^ k)) ℂ ∧
      ∀ i : Fin (2 ^ k), U (0, i) (0, ⟨0, Nat.two_pow_pos k⟩) =
        (phaseOracle n k (-1) z *ᵥ (groverUniform n k).ofLp) i := fun z ↦ by
    let ψ : EuclideanSpace ℂ (Fin (2 ^ k)) :=
      WithLp.toLp 2 (phaseOracle n k (-1) z *ᵥ (groverUniform n k).ofLp)
    have hψ : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = ‖groverUniform n k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [ψ, phaseOracle_mulVec_apply]
        split_ifs <;> simp
      rw [norm_groverUniform hn hk, one_pow] at hsq
      nlinarith [norm_nonneg ψ]
    exact exists_prep_unitary_vec (Nat.two_pow_pos k) ψ hψ
  choose Uprep hUprep hUprep_col using hprep_vec
  intro r
  induction r with
  | zero => intro h0; omega
  | succ r ih =>
    intro _
    rcases r with _ | r'
    · constructor
      · intro R₀ Q₀ contA hRQ
        refine ⟨⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one,
          QuantumProtocol.bob k Uprep hUprep (contA (A := Fin 1) (B := Fin 1))⟩,
          by simp [QuantumProtocol.Scheme.numRounds_eq, QuantumProtocol.numRounds_bob, (hRQ).1],
          by simp [QuantumProtocol.Scheme.numQubits_eq, QuantumProtocol.numQubits_bob, (hRQ).2],
          Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, 0, 0,
          fun x y b ↦ ?_⟩
        simp only [QuantumProtocol.Scheme.prob_eq_outProb, QuantumProtocol.outProb_bob,
          Nat.sub_self, pow_zero, Matrix.mul_one]
        congr 1
        ext ⟨⟨i, a⟩, b'⟩
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b' = 0 := Subsingleton.elim b' 0
        subst ha; subst hb
        simp only [bobStep_apply, QuantumProtocol.Scheme.initState_eq_ket, ket_apply,
          aliceHold_ofLp, Fin.sum_univ_one, Prod.mk.injEq, Fin.zero_eta, and_self, ↓reduceIte,
          mul_one]
        exact hUprep_col y i
      · intro R₀ Q₀ contB hRQ
        refine ⟨⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one,
          QuantumProtocol.alice k Uprep hUprep (contB (A := Fin 1) (B := Fin 1))⟩,
          by simp [QuantumProtocol.Scheme.numRounds_eq, QuantumProtocol.numRounds_alice, (hRQ).1],
          by simp [QuantumProtocol.Scheme.numQubits_eq, QuantumProtocol.numQubits_alice, (hRQ).2],
          Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, 0, 0,
          fun x y b ↦ ?_⟩
        simp only [QuantumProtocol.Scheme.prob_eq_outProb, QuantumProtocol.outProb_alice,
          Nat.sub_self, pow_zero, Matrix.mul_one]
        congr 1
        ext ⟨a, ⟨i, b'⟩⟩
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b' = 0 := Subsingleton.elim b' 0
        subst ha; subst hb
        simp only [aliceStep_apply, QuantumProtocol.Scheme.initState_eq_ket, ket_apply,
          bobHold_ofLp, Fin.sum_univ_one, Prod.mk.injEq, Fin.zero_eta, and_self, ↓reduceIte,
          mul_one]
        exact hUprep_col x i
    · have ih' := ih (by omega)
      let Wstep (z : Fin n → Bool) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
        phaseOracle n k (-1) z * stdGroverDiff n k * phaseOracle n k (-1) z
      have hWstep (z : Fin n → Bool) : Wstep z ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ :=
        Submonoid.mul_mem _ (Submonoid.mul_mem _ (phaseOracle_mem_unitary (by simp) z)
          (stdGroverDiff_mem_unitary hn hk)) (phaseOracle_mem_unitary (by simp) z)
      constructor
      · intro R₀ Q₀ contA hRQ
        let contB {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
            QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool A (Fin (2 ^ k) × B) :=
          QuantumProtocol.bob k (fun y ↦ transferUnitary (R := B) k (Wstep y))
            (fun y ↦ transferUnitary_mem_unitary k (hWstep y))
            (contA (A := A) (B := Fin (2 ^ k) × B))
        obtain ⟨S, hSr, hSq, A, B, _, _, _, _, a₀, b₀, hSprob⟩ :=
          ih'.2 (1 + R₀) (k + Q₀) contB fun {A B _ _ _ _} ↦ by
            simp [contB, QuantumProtocol.numRounds_bob, QuantumProtocol.numQubits_bob, (hRQ).1,
              (hRQ).2]
        refine ⟨S, by omega, by rw [hSq]; ring, A, Fin (2 ^ k) × B, inferInstance, inferInstance,
          inferInstance, inferInstance, a₀, (⟨0, Nat.two_pow_pos k⟩, b₀), fun x y b ↦ ?_⟩
        rw [hSprob x y b]
        simp only [contB, QuantumProtocol.outProb_bob, bobStep_transferUnitary]
        congr 2
        rw [Matrix.mulVec_mulVec]
        congr 1
        have hsub1 : r' + 1 + 1 - 1 = (r' + 1 - 1) + 1 := by omega
        rw [hsub1, pow_succ']
        simp only [Wstep, Matrix.mul_assoc]
        have hcomm : phaseOracle n k (-1) y * phaseOracle n k (-1) x =
            phaseOracle n k (-1) (fun j ↦ xor (x j) (y j)) := by
          rw [phaseOracle_neg_one_mul]
          congr 1; funext j; cases x j <;> cases y j <;> rfl
        rw [show phaseOracle n k (-1) y * (stdGroverDiff n k * (phaseOracle n k (-1) y *
              (phaseOracle n k (-1) x * (stdGroverDiff n k *
                phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (r' + 1 - 1)))) =
            phaseOracle n k (-1) y * (stdGroverDiff n k * ((phaseOracle n k (-1) y *
              phaseOracle n k (-1) x) * (stdGroverDiff n k *
                phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (r' + 1 - 1))) by
          simp only [Matrix.mul_assoc], hcomm]
      · intro R₀ Q₀ contB hRQ
        let contA {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
            QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool (Fin (2 ^ k) × A) B :=
          QuantumProtocol.alice k (fun x ↦ transferUnitary (R := A) k (Wstep x))
            (fun x ↦ transferUnitary_mem_unitary k (hWstep x))
            (contB (A := Fin (2 ^ k) × A) (B := B))
        obtain ⟨S, hSr, hSq, A, B, _, _, _, _, a₀, b₀, hSprob⟩ :=
          ih'.1 (1 + R₀) (k + Q₀) contA fun {A B _ _ _ _} ↦ by
            simp [contA, QuantumProtocol.numRounds_alice, QuantumProtocol.numQubits_alice, (hRQ).1,
              (hRQ).2]
        refine ⟨S, by omega, by rw [hSq]; ring, Fin (2 ^ k) × A, B, inferInstance, inferInstance,
          inferInstance, inferInstance, (⟨0, Nat.two_pow_pos k⟩, a₀), b₀, fun x y b ↦ ?_⟩
        rw [hSprob x y b]
        simp only [contA, QuantumProtocol.outProb_alice, aliceStep_transferUnitary]
        congr 2
        rw [Matrix.mulVec_mulVec]
        congr 1
        have hsub1 : r' + 1 + 1 - 1 = (r' + 1 - 1) + 1 := by omega
        rw [hsub1, pow_succ']
        simp only [Wstep, Matrix.mul_assoc]
        rw [show phaseOracle n k (-1) x * (stdGroverDiff n k * (phaseOracle n k (-1) x *
              (phaseOracle n k (-1) y * (stdGroverDiff n k *
                phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (r' + 1 - 1)))) =
            phaseOracle n k (-1) x * (stdGroverDiff n k * ((phaseOracle n k (-1) x *
              phaseOracle n k (-1) y) * (stdGroverDiff n k *
                phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (r' + 1 - 1))) by
          simp only [Matrix.mul_assoc], phaseOracle_neg_one_mul]

private noncomputable def groverWpre (n k : ℕ) {A₀ : Type} [DecidableEq A₀]
    (x : Fin n → Bool) :
    Matrix ((Fin (2 ^ k) × A₀) × Fin (2 ^ (k + 1)))
      ((Fin (2 ^ k) × A₀) × Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun p q ↦
    if p.1.2 = q.1.2 ∧ p.2 = q.2 then
      (stdGroverDiff n k * phaseOracle n k (-1) x) p.1.1 q.1.1
    else 0

private lemma groverWpre_mem_unitary {n k : ℕ} {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
    (hn : 0 < n) (hk : n ≤ 2 ^ k) (x : Fin n → Bool) :
    groverWpre n k (A₀ := A₀) x ∈
      Matrix.unitaryGroup ((Fin (2 ^ k) × A₀) × Fin (2 ^ (k + 1))) ℂ := by
  let W0 := stdGroverDiff n k * phaseOracle n k (-1) x
  have hW0 : W0 ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ :=
    Submonoid.mul_mem _ (stdGroverDiff_mem_unitary hn hk) (phaseOracle_mem_unitary (by simp) x)
  have hWW : W0ᴴ * W0 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW0
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨i₁, a₁⟩, m₁⟩ ⟨⟨i₂, a₂⟩, m₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, groverWpre, Matrix.of_apply]
  by_cases ham : a₁ = a₂ ∧ m₁ = m₂
  · rcases ham with ⟨rfl, rfl⟩
    simp only [Prod.mk.injEq, and_true]; rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin (2 ^ k), (∑ a : A₀, ∑ m : Fin (2 ^ (k + 1)),
        star (if a = a₁ ∧ m = m₁ then W0 i i₁ else 0) *
        (if a = a₁ ∧ m = m₁ then W0 i i₂ else 0)) = star (W0 i i₁) * W0 i i₂ := fun i ↦ by
      rw [Finset.sum_eq_single a₁
        (fun a _ ha ↦ Finset.sum_eq_zero fun m _ ↦ by simp only [ha, false_and, ↓reduceIte,
          star_zero, zero_mul]) (by simp)]
      rw [Finset.sum_eq_single m₁
        (fun m _ hm ↦ by simp only [hm, and_false, ↓reduceIte, star_zero, zero_mul]) (by simp)]
      simp only [and_self, ↓reduceIte]
    trans ∑ i : Fin (2 ^ k), star (W0 i i₁) * W0 i i₂
    · exact Finset.sum_congr rfl fun i _ ↦ h1 i
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hWW i₁) i₂
  · have hne : ((i₁, a₁), m₁) ≠ ((i₂, a₂), m₂) := fun h ↦
      ham ⟨congrArg (fun p ↦ p.1.2) h, congrArg Prod.snd h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨i, a⟩ _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases h1 : a = a₁ ∧ m = m₁
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, ham, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

private noncomputable def groverTailWithPre (n k : ℕ) {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀]
    [DecidableEq A₀] [DecidableEq B₀] {eφ ζ : ℂ} (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (heφ : ‖eφ‖ = 1) (hζ : ‖ζ‖ = 1) :
    QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool (Fin (2 ^ k) × A₀) B₀ :=
  QuantumProtocol.alice (k + 1)
    (fun x ↦ groverEmbedQ n k (A₀ := A₀) x * groverWpre n k (A₀ := A₀) x)
    (fun x ↦ Submonoid.mul_mem _ (groverEmbedQ_mem_unitary x) (groverWpre_mem_unitary hn hk x))
    (QuantumProtocol.bob (k + 1)
      (fun y ↦ transferUnitary (R := B₀) (k + 1) (groverRmat n k eφ y))
      (fun y ↦ transferUnitary_mem_unitary (k + 1) (groverRmat_mem_unitary heφ y))
      (groverTailStep3 n k hn hk hζ))

private lemma groverTailWithPre_outProb {n k : ℕ} {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀]
    [DecidableEq A₀] [DecidableEq B₀] {eφ ζ : ℂ} (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (heφ : ‖eφ‖ = 1) (hζ : ‖ζ‖ = 1) (a₀ : A₀) (b₀ : B₀) (x y : Fin n → Bool)
    (ψ : Fin (2 ^ k) → ℂ) (b : Bool) :
    (groverTailWithPre n k (A₀ := A₀) (B₀ := B₀) hn hk heφ hζ).outProb x y
        (aliceHold a₀ b₀ ψ) b =
      (groverTailProto n k (A₀ := A₀) (B₀ := B₀) hn hk heφ hζ).outProb x y
        (aliceHold a₀ b₀ ((stdGroverDiff n k * phaseOracle n k (-1) x) *ᵥ ψ)) b := by
  dsimp only [groverTailWithPre, groverTailProto]
  rw [QuantumProtocol.outProb_alice, QuantumProtocol.outProb_alice]
  congr 1
  ext ⟨⟨i, a⟩, ⟨m', b'⟩⟩
  rw [aliceStep_apply, aliceStep_apply]
  simp only [Fintype.sum_prod_type, aliceHold_ofLp]
  have hmul : ∀ (i' : Fin (2 ^ k)) (a' : A₀),
      (groverEmbedQ n k (A₀ := A₀) x * groverWpre n k (A₀ := A₀) x)
        ((i, a), m') ((i', a'), ⟨0, Nat.two_pow_pos (k + 1)⟩) =
      ∑ j : Fin (2 ^ k),
        groverEmbedQ n k (A₀ := A₀) x ((i, a), m') ((j, a'), ⟨0, Nat.two_pow_pos (k + 1)⟩) *
        (stdGroverDiff n k * phaseOracle n k (-1) x) j i' := fun i' a' ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a' (fun a'' _ ha'' ↦ Finset.sum_eq_zero fun r _ ↦ by
      simp [groverWpre, Matrix.of_apply, ha'']) (by simp)]
    rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos (k + 1)⟩ : Fin (2 ^ (k + 1)))
      (fun r _ hr ↦ by simp only [groverWpre, Matrix.of_apply, hr, and_false, ↓reduceIte, mul_zero])
      (by simp)]
    simp [groverWpre, Matrix.of_apply]
  simp_rw [hmul, Finset.sum_mul]
  trans ∑ j : Fin (2 ^ k), ∑ a' : A₀,
      groverEmbedQ n k (A₀ := A₀) x ((i, a), m') ((j, a'), ⟨0, Nat.two_pow_pos (k + 1)⟩) *
      (if a' = a₀ ∧ b' = b₀ then ((stdGroverDiff n k * phaseOracle n k (-1) x) *ᵥ ψ) j else 0)
  · trans ∑ i' : Fin (2 ^ k), ∑ j : Fin (2 ^ k), ∑ a' : A₀,
        groverEmbedQ n k (A₀ := A₀) x ((i, a), m') ((j, a'), ⟨0, Nat.two_pow_pos (k + 1)⟩) *
        (stdGroverDiff n k * phaseOracle n k (-1) x) j i' *
        (if a' = a₀ ∧ b' = b₀ then ψ i' else 0)
    · exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    by_cases hab : a' = a₀ ∧ b' = b₀
    · simp only [hab, and_self, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring
    · simp [hab]
  · rfl

/-- Helper executing `m = ℓ - 1` Grover iterations `(G U_z)^m |s⟩` into Alice's register, followed
by the exact BHMT final fractional-phase query `G_ζ V_z(φ)` and `groverTailProto`. -/
private theorem exists_exact_grover_protocol {n d : ℕ} (hn : 0 < n) (hd1 : 1 ≤ d)
    (hd4 : 4 * d < n) :
    let k := Nat.clog 2 n
    let θ := Real.arcsin (Real.sqrt ((d : ℝ) / n))
    let ℓ := Nat.ceil (Real.pi / (4 * θ) - 1 / 2)
    ∃ S : QuantumProtocol.Scheme (Fin n → Bool) (Fin n → Bool) Bool,
      S.numRounds = ℓ + 2 ∧
      S.numQubits = (ℓ + 2) * k + 3 ∧
      S.SolvesExact (promiseEqDomain (hammingDistGraph n d)) promiseEqFun := by
  classical
  intro k θ ℓ
  have hk : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  obtain ⟨hℓ_ge2, eφ, ζ, heφ_norm, hζ_norm, hfinal_zero⟩ := bhmt_final_zero hn hd1 hd4
  change 2 ≤ ℓ at hℓ_ge2
  set m := ℓ - 1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨S, hSr, hSq, A, B, _, _, _, _, a₀, b₀, hSprob⟩ :=
    (grover_cps_chain hn m hm1).1 3 (3 * (k + 1))
      (fun {A B _ _ _ _} ↦ groverTailWithPre n k (A₀ := A) (B₀ := B) hn hk heφ_norm hζ_norm)
      fun {A B _ _ _ _} ↦ by
        dsimp only [groverTailWithPre, groverTailStep3]
        simp only [QuantumProtocol.numRounds_alice, QuantumProtocol.numRounds_bob,
          QuantumProtocol.numRounds_finish, QuantumProtocol.numQubits_alice,
          QuantumProtocol.numQubits_bob, QuantumProtocol.numQubits_finish]
        exact ⟨trivial, by ring⟩
  have hSr' : S.numRounds = ℓ + 2 := by rw [hSr]; dsimp only [m]; omega
  have hSq' : S.numQubits = (ℓ + 2) * k + 3 := by
    change S.numQubits = m * k + 3 * (k + 1) at hSq
    have hadd : m + 3 = ℓ + 2 := by dsimp only [m]; omega
    rw [hSq, show m * k + 3 * (k + 1) = (m + 3) * k + 3 by ring, hadd]
  refine ⟨S, hSr', hSq', ?_⟩
  intro x y hxy
  rw [hSprob x y (promiseEqFun x y), groverTailWithPre_outProb]
  have hvec_eq : (stdGroverDiff n k * phaseOracle n k (-1) x) *ᵥ
      ((phaseOracle n k (-1) y *
        (stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (m - 1)) *ᵥ
        (groverUniform n k).ofLp) =
      ((stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ m) *ᵥ
        (groverUniform n k).ofLp := by
    rw [Matrix.mulVec_mulVec]
    congr 1
    have hmeq : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hmeq, pow_succ']
    rw [show stdGroverDiff n k * phaseOracle n k (-1) x * (phaseOracle n k (-1) y *
          (stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (m - 1)) =
        stdGroverDiff n k * (phaseOracle n k (-1) x * phaseOracle n k (-1) y) *
          (stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ (m - 1) by
      simp only [Matrix.mul_assoc], phaseOracle_neg_one_mul]
  rw [hvec_eq]
  let ψm : Fin (2 ^ k) → ℂ :=
    ((stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ m) *ᵥ
      (groverUniform n k).ofLp
  have hnorm_m : ‖aliceHold a₀ b₀ ψm‖ = 1 := by
    have hU : (stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ m ∈
        Matrix.unitaryGroup (Fin (2 ^ k)) ℂ :=
      Submonoid.pow_mem _ (Submonoid.mul_mem _ (stdGroverDiff_mem_unitary hn hk)
        (phaseOracle_mem_unitary (by simp) _)) m
    have hUU : ((stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ m)ᴴ *
        (stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ m = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hsq : ‖aliceHold a₀ b₀ ψm‖ ^ 2 = ‖groverUniform n k‖ ^ 2 := by
      refine Complex.ofReal_injective ?_
      have hL : ((‖aliceHold a₀ b₀ ψm‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (aliceHold a₀ b₀ ψm) (aliceHold a₀ b₀ ψm) := by
        simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
      have hR : ((‖groverUniform n k‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (groverUniform n k) (groverUniform n k) := by
        simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
      rw [hL, hR, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hfilt : (∑ i : Fin (2 ^ k), ∑ a : A, ∑ b : B,
          (aliceHold a₀ b₀ ψm).ofLp ((i, a), b) * star ((aliceHold a₀ b₀ ψm).ofLp ((i, a), b))) =
          ∑ i : Fin (2 ^ k), ψm i * star (ψm i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single a₀
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [aliceHold_ofLp, ha]) (by simp)]
        rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [aliceHold_ofLp, hb]) (by simp)]
        simp [aliceHold_ofLp]
      simp only [Pi.star_apply]
      rw [hfilt]
      have hdot : (∑ i : Fin (2 ^ k), ψm i * star (ψm i)) =
          star (groverUniform n k).ofLp ⬝ᵥ (groverUniform n k).ofLp := by
        have h1 : (∑ i : Fin (2 ^ k), ψm i * star (ψm i)) = star ψm ⬝ᵥ ψm := by
          rw [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [h1]
        dsimp only [ψm]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
          Matrix.vecMul_one]
      rw [hdot, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [norm_groverUniform hn hk, one_pow] at hsq
    nlinarith [norm_nonneg (aliceHold a₀ b₀ ψm)]
  have hsupp_m : ∀ i : Fin (2 ^ k), ¬ (i.val < n) → ψm i = 0 := by
    have hind : ∀ r : ℕ, ∀ i : Fin (2 ^ k), ¬ (i.val < n) →
        (((stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ r) *ᵥ
          (groverUniform n k).ofLp) i = 0 := by
      intro r
      induction r with
      | zero => intro i hi; simp [groverUniform_ofLp_of_not_lt hi]
      | succ r ih =>
        intro i hi
        rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        set v := ((stdGroverDiff n k * phaseOracle n k (-1) (fun j ↦ xor (x j) (y j))) ^ r) *ᵥ
          (groverUniform n k).ofLp
        have h1 : stdGroverDiff n k = (2 : ℂ) • pureState (groverUniform n k) - 1 :=
          stdGroverDiff_eq_two_smul_sub_one n k
        rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        have hg0 : (groverUniform n k).ofLp i = 0 := groverUniform_ofLp_of_not_lt hi
        have hP0 : (pureState (groverUniform n k) *ᵥ
            (phaseOracle n k (-1) (fun j ↦ xor (x j) (y j)) *ᵥ v)) i = 0 := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [pureState_apply, hg0]
        have hp0 : (phaseOracle n k (-1) (fun j ↦ xor (x j) (y j)) *ᵥ v) i = 0 := by
          simp only [phaseOracle_mulVec_apply, hi, ↓reduceDIte, one_mul]
          exact ih i hi
        rw [hP0, hp0]; ring
    exact hind m
  refine groverTailProto_correct hn hk heφ_norm hζ_norm a₀ b₀ x y ψm hnorm_m hsupp_m
    fun hne i hi heq ↦ ?_
  change x = y ∨ (hammingDistGraph n d).Adj x y at hxy
  rcases hxy with rfl | hadj
  · exact absurd rfl hne
  have hzcard : (Finset.univ.filter fun j : Fin n ↦ xor (x j) (y j) = true).card = d := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ xor (x j) (y j) = true) =
        Finset.univ.filter fun j : Fin n ↦ x j ≠ y j := by
      ext j; cases x j <;> cases y j <;> simp
    rw [hfilt]; exact hadj.2
  have hxorf : xor (x ⟨i.val, hi⟩) (y ⟨i.val, hi⟩) = false := by
    rw [heq]; cases y ⟨i.val, hi⟩ <;> rfl
  exact hfinal_zero (fun j ↦ xor (x j) (y j)) hzcard i hi hxorf

/-- **Theorem (`thm:exact-grover-general`)**: for `d = α n` with `0 < d < n / 4` (`α ∈ (0, 1/4)`),
there is an exact quantum protocol for `PEQ-(n, d)` using at most
`⌈π / (4 √α)⌉ + 3` rounds (`O(1 / √α)`) and at most
`(⌈π / (4 √α)⌉ + 3) * ⌈log₂ n⌉ + 3` qubits (`O(log n / √α)`). -/
theorem rRoundQuantumCC_hammingDistGraph_lt_quarter {n d : ℕ} (hn : 0 < n) (hd1 : 1 ≤ d)
    (hd4 : 4 * d < n) :
    let R := Nat.ceil (Real.pi / (4 * Real.sqrt ((d : ℝ) / n))) + 3
    rRoundQuantumCC R (promiseEqDomain (hammingDistGraph n d)) promiseEqFun ≤
      (R * Nat.clog 2 n + 3 : ℕ) := by
  intro R
  obtain ⟨S, hSr, hSq, hsol⟩ := exists_exact_grover_protocol hn hd1 hd4
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / n) := Real.sqrt_pos.mpr (div_pos hdR hnR)
  have hsqrt_le : Real.sqrt ((d : ℝ) / n) ≤ Real.arcsin (Real.sqrt ((d : ℝ) / n)) := by
    have hlt : Real.sqrt ((d : ℝ) / n) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hnR]; exact_mod_cast (by omega : d < n)
    have hsin := Real.sin_le (Real.arcsin_pos.mpr hsqrt_pos).le
    rwa [Real.sin_arcsin (by linarith) hlt.le] at hsin
  have hℓ_le : Nat.ceil (Real.pi / (4 * Real.arcsin (Real.sqrt ((d : ℝ) / n))) - 1 / 2) ≤
      Nat.ceil (Real.pi / (4 * Real.sqrt ((d : ℝ) / n))) + 1 := by
    refine Nat.ceil_le.mpr ?_
    have hdiv : Real.pi / (4 * Real.arcsin (Real.sqrt ((d : ℝ) / n))) ≤
        Real.pi / (4 * Real.sqrt ((d : ℝ) / n)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hceil := Nat.le_ceil (Real.pi / (4 * Real.sqrt ((d : ℝ) / n)))
    push_cast; linarith
  have hSr_le : S.numRounds ≤ R := by rw [hSr]; dsimp [R]; omega
  have hSq_le : S.numQubits ≤ R * Nat.clog 2 n + 3 := by
    rw [hSq]
    have : Nat.ceil (Real.pi / (4 * Real.arcsin (Real.sqrt ((d : ℝ) / n))) - 1 / 2) + 2 ≤ R := by
      dsimp [R]; omega
    nlinarith
  exact (rRoundQuantumCC_le_of_scheme S hSr_le hsol).trans (by exact_mod_cast hSq_le)

end DistributedGroverGeneral

/-! ### 3. Distances Close to `n / 2` (§3.3 Lemma) and Headline Theorem `thm:promise-general` -/

section NearHalfAndHeadline

/-- **§3.3 Lemma (distances close to `n / 2`)**: for even `n` and `d = n / 2 - ℓ` with `2 * ℓ < n`,
`ξ(H(n, d)) ≤ 2 ^ (2 * ℓ) * (n - 2 * ℓ)`, hence
`oneRoundQuantumCC (promiseEqDomain (hammingDistGraph n d)) promiseEqFun ≤ 2 ℓ + ⌈log₂(n - 2 ℓ)⌉`.
-/
theorem oneRoundQuantumCC_hammingDistGraph_near_half {n ℓ : ℕ} (hn : Even n) (hℓ : 2 * ℓ < n) :
    orthogonalRank (hammingDistGraph n (n / 2 - ℓ)) ≤ 2 ^ (2 * ℓ) * (n - 2 * ℓ) ∧
    oneRoundQuantumCC (promiseEqDomain (hammingDistGraph n (n / 2 - ℓ))) promiseEqFun ≤
      (2 * ℓ + Nat.clog 2 (n - 2 * ℓ) : ℕ) := by
  classical
  set n' := n - 2 * ℓ
  have hn'_pos : 0 < n' := by omega
  have hn'R : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'_pos
  obtain ⟨m, rfl⟩ := hn
  have hhalf : (m + m) / 2 - ℓ = n' / 2 := by omega
  have hn'_even : 2 * (n' / 2) = n' := by omega
  let e : (Fin (2 * ℓ) → Bool) × Fin n' ≃ Fin (2 ^ (2 * ℓ) * n') :=
    (Equiv.prodCongr (Fintype.equivFinOfCardEq (by simp)).symm.symm (Equiv.refl _)).trans
      finProdFinEquiv
  let pref : (Fin (m + m) → Bool) → (Fin (2 * ℓ) → Bool) :=
    fun x i ↦ x ⟨i.val, by omega⟩
  let φ : (Fin (m + m) → Bool) → EuclideanSpace ℂ (Fin (2 ^ (2 * ℓ) * n')) := fun x ↦
    WithLp.toLp 2 fun idx ↦
      let (p, j) := e.symm idx
      if p = pref x then
        ((Real.sqrt n' : ℝ)⁻¹ : ℂ) * (if x ⟨2 * ℓ + j.val, by omega⟩ then -1 else 1)
      else 0
  have hrep : HasOrthogonalRep (hammingDistGraph (m + m) ((m + m) / 2 - ℓ))
      (2 ^ (2 * ℓ) * n') := by
    refine ⟨φ, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hsq : ‖φ x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [φ, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single (pref x) (fun p _ hp ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hp])
          (by simp)]
        have hterm : ∀ j : Fin n',
            ‖((Real.sqrt n' : ℝ)⁻¹ : ℂ) * (if x ⟨2 * ℓ + j.val, by omega⟩ then -1 else 1)‖ ^ 2 =
            (n' : ℝ)⁻¹ := fun j ↦ by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          cases x ⟨2 * ℓ + j.val, by omega⟩ <;>
            simp [inv_pow, Real.sq_sqrt hn'R.le]
        simp only [↓reduceIte, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_inv_cancel₀ hn'R.ne']
      nlinarith [norm_nonneg (φ x)]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp e,
        Fintype.sum_prod_type]
      simp only [φ, Equiv.symm_apply_apply]
      by_cases hp : pref x = pref y
      · rw [Finset.sum_eq_single (pref x) (fun p _ hpx ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [hpx]) (by simp)]
        simp only [hp, Equiv.symm_apply_apply, ↓reduceIte, Pi.star_apply]
        -- Since `pref x = pref y`, all `n' / 2` differences lie in the last `n'` coordinates.
        have htail_dist : (Finset.univ.filter fun j : Fin n' ↦
            x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩).card = n' / 2 := by
          have hbij : (Finset.univ.filter fun j : Fin n' ↦
              x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩).card =
              (Finset.univ.filter fun i : Fin (m + m) ↦ x i ≠ y i).card := by
            refine Finset.card_bij (fun j _ ↦ ⟨2 * ℓ + j.val, by omega⟩)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun i hi ↦ ?_)
            have hne := (Finset.mem_filter.mp hi).2
            have hge : 2 * ℓ ≤ i.val := by
              by_contra hlt
              have hEq := congrFun hp ⟨i.val, by omega⟩
              exact hne hEq
            exact ⟨⟨i.val - 2 * ℓ, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [show 2 * ℓ + (i.val - 2 * ℓ) = i.val by omega] using hne⟩,
              Fin.ext (by dsimp; omega)⟩
          rw [hbij]; exact hxy.2.trans hhalf
        have hsum_sign : (∑ j : Fin n',
            (if y ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) *
            star (if x ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1)) = 0 := by
          have hterm : ∀ j : Fin n',
              (if y ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) *
              star (if x ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) =
              if x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1 :=
            fun j ↦ by
              cases x ⟨2 * ℓ + j.val, by omega⟩ <;> cases y ⟨2 * ℓ + j.val, by omega⟩ <;> norm_num
          simp_rw [hterm]
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (fun j : Fin n' ↦ x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩)]
          have hneg : (∑ j ∈ Finset.univ.filter (fun j : Fin n' ↦
              x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩),
              if x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) =
              -((n' / 2 : ℕ) : ℂ) := by
            have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin n' ↦
                x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩),
                (if x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩ then
                  (-1 : ℂ) else 1) = -1 := fun j hj ↦ by
              simp [(Finset.mem_filter.mp hj).2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, htail_dist]; ring
          have hpos : (∑ j ∈ Finset.univ.filter (fun j : Fin n' ↦
              ¬ x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩),
              if x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) =
              ((n' / 2 : ℕ) : ℂ) := by
            have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin n' ↦
                ¬ x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩),
                (if x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩ then
                  (-1 : ℂ) else 1) = 1 := fun j hj ↦ by
              simp [(Finset.mem_filter.mp hj).2]
            have hcard_c : (Finset.univ.filter (fun j : Fin n' ↦
                ¬ x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩)).card = n' / 2 := by
              have htot := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin n')))
                (fun j : Fin n' ↦ x ⟨2 * ℓ + j.val, by omega⟩ ≠ y ⟨2 * ℓ + j.val, by omega⟩)
              rw [htail_dist, Finset.card_univ, Fintype.card_fin] at htot; omega
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard_c, mul_one]
          rw [hneg, hpos, neg_add_cancel]
        have hfactor : (∑ j : Fin n',
            ((Real.sqrt n' : ℝ)⁻¹ : ℂ) * (if y ⟨2 * ℓ + j.val, by omega⟩ then -1 else 1) *
            star (((Real.sqrt n' : ℝ)⁻¹ : ℂ) * (if x ⟨2 * ℓ + j.val, by omega⟩ then -1 else 1))) =
            (((Real.sqrt n' : ℝ)⁻¹ : ℂ) * star ((Real.sqrt n' : ℝ)⁻¹ : ℂ)) *
            ∑ j : Fin n', (if y ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) *
              star (if x ⟨2 * ℓ + j.val, by omega⟩ then (-1 : ℂ) else 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [star_mul']; ring
        rw [hfactor, hsum_sign, mul_zero]
      · refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : p = pref x
        · subst h1; simp [hp]
        · simp [h1]
  have hxi_le : orthogonalRank (hammingDistGraph (m + m) ((m + m) / 2 - ℓ)) ≤
      2 ^ (2 * ℓ) * n' :=
    orthogonalRank_le_of_hasOrthogonalRep hrep
  refine ⟨hxi_le, ?_⟩
  rw [oneRoundQuantumCC_promiseEq]
  have hclog : Nat.clog 2 (orthogonalRank (hammingDistGraph (m + m) ((m + m) / 2 - ℓ))) ≤
      2 * ℓ + Nat.clog 2 n' := by
    rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add]
    exact hxi_le.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) n'))
  exact_mod_cast hclog

/-- **Headline Theorem (`thm:promise-general`)**: there exist absolute constants `c, C > 0`, a
strictly increasing sequence of natural numbers `n_k = 8 * (k + 1)`, and a family of promise
equality problems `G_k = H(n_k, n_k / 4)` on `{0, 1}^{n_k}` such that:
* the exact one-round quantum communication complexity of `G_k` is at least `c * n_k`;
* the exact two-round quantum communication complexity of `G_k` is at most `C * log₂ n_k`. -/
theorem theorem_promise_general :
    ∃ (c C : ℝ) (nSeq : ℕ → ℕ) (GSeq : (k : ℕ) → SimpleGraph (Fin (nSeq k) → Bool)),
      0 < c ∧ 0 < C ∧ StrictMono nSeq ∧
      ∀ k : ℕ,
        (c * (nSeq k : ℝ) ≤
          ((oneRoundQuantumCC (promiseEqDomain (GSeq k)) promiseEqFun).toNat : ℝ)) ∧
        (rRoundQuantumCC 2 (promiseEqDomain (GSeq k)) promiseEqFun ≤
          (Nat.floor (C * Real.logb 2 (nSeq k : ℝ)) : ℕ)) := by
  obtain ⟨c, hc, hlin⟩ := oneRoundQuantumCC_hammingDistGraph_quarter_linear
  refine ⟨c, 4, fun k ↦ 8 * (k + 1), fun k ↦ hammingDistGraph (8 * (k + 1)) (8 * (k + 1) / 4),
    hc, by norm_num, fun a b hab ↦ by dsimp only; omega, fun k ↦ ?_⟩
  set n := 8 * (k + 1)
  have hn_pos : 0 < n := by omega
  have h8 : 8 ∣ n := ⟨k + 1, rfl⟩
  have h4 : 4 ∣ n := ⟨2 * (k + 1), by omega⟩
  constructor
  · rw [oneRoundQuantumCC_promiseEq, ENat.toNat_natCast]
    exact (hlin n hn_pos h8).2
  · have h2r := twoRoundQuantumCC_hammingDistGraph_quarter hn_pos h4
    refine h2r.trans ?_
    have hclog_le : 2 * Nat.clog 2 n + 1 ≤ Nat.floor (4 * Real.logb 2 (n : ℝ)) := by
      have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
      have hlog3 : (3 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        calc
          (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
          _ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      have hclog_bd : (Nat.clog 2 n : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
        have hpos : 0 < Nat.clog 2 n := by
          have : 1 < n := by omega
          exact Nat.clog_pos (by norm_num) this
        have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
          by_contra hge
          push Not at hge
          have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
          omega
        have hpowR : ((2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ)) < (n : ℝ) := by exact_mod_cast hpow_lt
        have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Nat.cast_sub hpos, Nat.cast_one] at hlog
        linarith
      refine Nat.le_floor ?_
      push_cast; linarith
    exact_mod_cast hclog_le

end NearHalfAndHeadline

end Papers.arxiv_1812_09290

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_01062.PhaseOneAlgorithm

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Phase 1 Convergence and Expanding Bases in $\mathbb{Z}[\beta]$ and $\mathbb{Z}[\omega]$

Necessary and sufficient expanding-base conditions for the Extending Window Method (EWM) in both
$\mathbb{Z}[\beta]$ and $\mathbb{Z}[\omega]$, together with the Gaussian-integer separation witness
showing that modulo-$(\beta - 1)$ congruence covering need not persist from $\mathbb{Z}[\beta]$ to
$\mathbb{Z}[\omega]$, from Jan Legerský and Milena Svobodová, *Construction of Algorithms for
Parallel Addition* (`arXiv:1801.01062v2`, Sections 5.1 and 6). Proved under standard Lean axioms.

## Main declarations

- **Necessary expanding-base condition**:
  `isExpanding_of_allowsParallelAdditionZeroAnticipation_adjoin`,
  `isExpanding_of_allowsParallelAdditionZeroAnticipation`, `isExpanding_of_weightFunction_adjoin`,
  `isExpanding_of_weightFunction`, `isExpanding_of_ewm_converges_of_subset_adjoin`,
  `isExpanding_of_ewm_converges_adjoin`, `isExpanding_of_ewm_converges`.
- **Sufficient expanding-base condition and Phase 1 convergence**:
  `betaNorm_le_inv_mul_betaNorm_mul_of_mem_adjoin`, `exists_finite_weightCoeffSet_adjoin`,
  `exists_finite_weightCoeffSet`, `phaseOneConverges_of_isExpanding_adjoin`,
  `phaseOneConverges_of_isExpanding`, `exists_isWeightCoeffSet_of_isPhaseOneSeq`,
  `phaseOneConverges_algorithmTwoSeq_adjoin`, `phaseOneConverges_algorithmTwoSeq`,
  `exists_isWeightCoeffSet_algorithmTwoSeq`, `phaseOneConverges_algorithmTwoAbsSeq`,
  `phaseOneConverges_algorithmTwoBetaNormSeq`.
- **Non-persistence of modulo-$(\beta - 1)$ covering in $\mathbb{Z}[\omega]$**:
  `not_coversMod_sub_one_in_gaussianInt`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 5.1 (Theorem 5.1, Eq. (10), Lemma 5.6, Theorem 5.7)**:
  `isExpanding_of_allowsParallelAdditionZeroAnticipation`, `isExpanding_of_weightFunction`,
  `isExpanding_of_ewm_converges`, `exists_finite_weightCoeffSet`,
  `phaseOneConverges_of_isExpanding`, `exists_isWeightCoeffSet_of_isPhaseOneSeq`,
  `phaseOneConverges_algorithmTwoSeq`, `exists_isWeightCoeffSet_algorithmTwoSeq`.
- **Section 6**:
  `isExpanding_of_allowsParallelAdditionZeroAnticipation_adjoin`,
  `isExpanding_of_weightFunction_adjoin`, `isExpanding_of_ewm_converges_of_subset_adjoin`,
  `isExpanding_of_ewm_converges_adjoin`, `betaNorm_le_inv_mul_betaNorm_mul_of_mem_adjoin`,
  `exists_finite_weightCoeffSet_adjoin`, `phaseOneConverges_of_isExpanding_adjoin`,
  `phaseOneConverges_algorithmTwoSeq_adjoin`, `phaseOneConverges_algorithmTwoAbsSeq`,
  `phaseOneConverges_algorithmTwoBetaNormSeq`, `not_coversMod_sub_one_in_gaussianInt`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Matrix Pointwise

section ExpandingBaseNecessity

private lemma isIntegral_of_mem_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβ : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) : IsIntegral ℤ β :=
  Algebra.adjoin_induction (fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ hω)
    (fun r ↦ ⟨X - C r, Polynomial.monic_X_sub_C r, by simp⟩)
    (fun _ _ _ _ ↦ IsIntegral.add) (fun _ _ _ _ ↦ IsIntegral.mul) hβ

private lemma adjoin_subset_intermediateField_adjoin (ω : ℂ) :
    (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ) ⊆
      (IntermediateField.adjoin ℚ ({ω} : Set ℂ) : Set ℂ) := fun _ hx ↦
  Algebra.adjoin_induction
    (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ IntermediateField.mem_adjoin_simple_self ℚ ω)
    (fun r ↦ (IntermediateField.adjoin ℚ ({ω} : Set ℂ)).intCast_mem r)
    (fun _ _ _ _ ↦ (IntermediateField.adjoin ℚ ({ω} : Set ℂ)).add_mem)
    (fun _ _ _ _ ↦ (IntermediateField.adjoin ℚ ({ω} : Set ℂ)).mul_mem) hx

private def adjoinToIntermediateField (ω : ℂ) :
    Algebra.adjoin ℤ ({ω} : Set ℂ) →+* IntermediateField.adjoin ℚ ({ω} : Set ℂ) :=
  { toFun := fun z ↦ ⟨z.1, adjoin_subset_intermediateField_adjoin ω z.2⟩
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private lemma evalSeq_eq_sum_range_of_support {β : ℂ} {u : ℤ → ℂ} {N : ℕ}
    (hsupp : ∀ j : ℤ, (j < 0 ∨ (N : ℤ) < j) → u j = 0) :
    (Function.support u).Finite ∧ evalSeq β u = ∑ i ∈ Finset.range (N + 1), u i * β ^ i := by
  have hs : Function.support u ⊆ (Finset.Icc (0 : ℤ) N : Set ℤ) := fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot; exact hj (hsupp j (by omega))
  refine ⟨(Finset.Icc (0 : ℤ) N).finite_toSet.subset hs, ?_⟩
  rw [evalSeq_eq_sum_of_finite_support hs]
  exact (Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ℤ))
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg i, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj.1⟩)
    (fun i _ ↦ by simp [zpow_natCast])).symm

private lemma succ_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by simp
  | m + 1 => by have := succ_le_two_pow m; rw [pow_succ]; omega

private lemma mul_succ_le_two_pow_succ : ∀ m : ℕ, m * (m + 1) ≤ 2 ^ (m + 1)
  | 0 | 1 => by simp
  | m + 2 => by
    have ih := mul_succ_le_two_pow_succ (m + 1); have h1 := succ_le_two_pow (m + 1)
    have hpow1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have hpow2 : 2 ^ (m + 3) = 2 ^ (m + 2) + 2 ^ (m + 2) := by ring
    nlinarith

private lemma isExpanding_of_two_pow_linear_rep {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβ : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) {D : Set ℂ} (h0D : (0 : ℂ) ∈ D) (hD_fin : D.Finite)
    (hD_sub : D ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ)) (L₀ r : ℕ)
    (hrep : ∀ m : ℕ, ∃ d : ℕ → ℂ, (∀ i, d i ∈ D) ∧
      (2 : ℂ) ^ m = ∑ i ∈ Finset.range (L₀ + m * r + 1), d i * β ^ i) : IsExpanding β := by
  refine ⟨isIntegral_of_mem_adjoin hω hβ, fun γ hγ ↦ ?_⟩
  by_contra hnot; have hγ_le : ‖γ‖ ≤ 1 := not_lt.mp hnot
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hω.tower_top
  let toKω := adjoinToIntermediateField ω
  let xβ : IntermediateField.adjoin ℚ ({ω} : Set ℂ) := toKω ⟨β, hβ⟩
  have hmin : minpoly ℚ xβ = minpoly ℚ β :=
    (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({ω} : Set ℂ)).val
      Subtype.val_injective xβ).symm
  rw [← hmin, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ xβ] at hγ
  obtain ⟨ψ, rfl⟩ := hγ
  let σ : Algebra.adjoin ℤ ({ω} : Set ℂ) →+* ℂ := ψ.toRingHom.comp toKω
  let S_norm : Set ℝ := (fun z : Algebra.adjoin ℤ ({ω} : Set ℂ) ↦ ‖σ z‖) ''
    {z : Algebra.adjoin ℤ ({ω} : Set ℂ) | (z : ℂ) ∈ D}
  have hS_fin : S_norm.Finite := (hD_fin.preimage Subtype.coe_injective.injOn).image _
  let M : ℝ := sSup S_norm
  have hM_nonneg : 0 ≤ M := le_csSup hS_fin.bddAbove ⟨0, h0D, by simp⟩
  have hσ_le : ∀ z : Algebra.adjoin ℤ ({ω} : Set ℂ), (z : ℂ) ∈ D → ‖σ z‖ ≤ M := fun z hz ↦
    le_csSup hS_fin.bddAbove ⟨z, hz, rfl⟩
  have hbound : ∀ m : ℕ, (2 : ℝ) ^ m ≤ ((L₀ + m * r + 1 : ℕ) : ℝ) * M := fun m ↦ by
    obtain ⟨d, hdD, hsumC⟩ := hrep m
    have hsumR : ((2 : Algebra.adjoin ℤ ({ω} : Set ℂ)) ^ m) =
        ∑ i ∈ Finset.range (L₀ + m * r + 1),
          (⟨d i, hD_sub (hdD i)⟩ : Algebra.adjoin ℤ ({ω} : Set ℂ)) *
            (⟨β, hβ⟩ : Algebra.adjoin ℤ ({ω} : Set ℂ)) ^ i := by
      apply Subtype.ext; push_cast; exact hsumC
    have hsumσ : (2 : ℂ) ^ m = ∑ i ∈ Finset.range (L₀ + m * r + 1),
        σ ⟨d i, hD_sub (hdD i)⟩ * (ψ xβ) ^ i := by
      have h := congrArg σ hsumR; simp only [map_pow, map_ofNat, map_sum, map_mul] at h; exact h
    calc (2 : ℝ) ^ m = ‖((2 : ℂ) ^ m)‖ := by simp
      _ = ‖∑ i ∈ Finset.range (L₀ + m * r + 1), σ ⟨d i, hD_sub (hdD i)⟩ * (ψ xβ) ^ i‖ := by
            rw [hsumσ]
      _ ≤ ∑ i ∈ Finset.range (L₀ + m * r + 1), ‖σ ⟨d i, hD_sub (hdD i)⟩‖ * ‖ψ xβ‖ ^ i :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ _i ∈ Finset.range (L₀ + m * r + 1), M * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hσ_le _ (hdD i)) (pow_le_one₀ (norm_nonneg _) hγ_le)
              (by positivity) hM_nonneg
      _ = ((L₀ + m * r + 1 : ℕ) : ℝ) * M := by simp
  have hlin : ∀ m : ℕ, (m : ℝ) ≤ ((L₀ + r + 1 : ℕ) : ℝ) * M := fun m ↦ by
    have hquad : (m : ℝ) * (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast mul_succ_le_two_pow_succ m
    have hcast_le : ((L₀ + (m + 1) * r + 1 : ℕ) : ℝ) ≤
        (m + 1 : ℝ) * ((L₀ + r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show L₀ + (m + 1) * r + 1 ≤ (m + 1) * (L₀ + r + 1) by nlinarith)
    have hmul : (m + 1 : ℝ) * (m : ℝ) ≤ (m + 1 : ℝ) * (((L₀ + r + 1 : ℕ) : ℝ) * M) := by
      calc (m + 1 : ℝ) * (m : ℝ) = (m : ℝ) * (m + 1 : ℝ) := mul_comm _ _
        _ ≤ (2 : ℝ) ^ (m + 1) := hquad
        _ ≤ ((L₀ + (m + 1) * r + 1 : ℕ) : ℝ) * M := hbound (m + 1)
        _ ≤ ((m + 1 : ℝ) * ((L₀ + r + 1 : ℕ) : ℝ)) * M :=
              mul_le_mul_of_nonneg_right hcast_le hM_nonneg
        _ = (m + 1 : ℝ) * (((L₀ + r + 1 : ℕ) : ℝ) * M) := mul_assoc _ _ _
    exact le_of_mul_le_mul_left hmul (by positivity)
  let Bnd : ℝ := ((L₀ + r + 1 : ℕ) : ℝ) * M
  let m₀ : ℕ := ⌈Bnd⌉₊ + 1
  have hm₀_gt : Bnd < (m₀ : ℝ) := by
    rw [show (m₀ : ℝ) = (⌈Bnd⌉₊ : ℝ) + 1 by simp [m₀]]; linarith [Nat.le_ceil Bnd]
  linarith [hlin m₀]

/-- If `ω` is an algebraic integer, `β ∈ ℤ[ω]`, `A ⊆ ℤ[ω]` is a finite digit alphabet with
`1 ∈ polyRepSet β A`, and `(β, A)` allows parallel addition with zero anticipation, then `β` is
expanding. -/
theorem isExpanding_of_allowsParallelAdditionZeroAnticipation_adjoin {ω β : ℂ}
    (hω : IsIntegral ℤ ω) (hβ : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) {A : Set ℂ}
    (hA_fin : A.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (h1 : (1 : ℂ) ∈ polyRepSet β A)
    (hpar : AllowsParallelAdditionZeroAnticipation β A) : IsExpanding β := by
  classical
  obtain ⟨φ, r, ⟨h0A, h0AA, hφ_mem, hφ_conv⟩, φ_loc, _, hloc_eq⟩ := hpar
  have hφ_loc0 : φ_loc (fun _ ↦ 0) = 0 :=
    (isLocalWith_zero_Window (r := r) (t := 0) (φ_loc := φ_loc) h0AA hloc_eq
      (hφ_conv 0 (fun _ ↦ h0AA) (by simp)).1).1
  obtain ⟨L₀, a₀, ha₀, h1_eq⟩ := h1
  let u₀ : ℤ → ℂ := fun j ↦ if 0 ≤ j ∧ j ≤ L₀ then a₀ j.toNat else 0
  let u : ℕ → ℤ → ℂ := Nat.rec u₀ (fun _ um ↦ φ (um + um))
  have hu_spec : ∀ m : ℕ, (∀ j, u m j ∈ A) ∧
      (∀ j : ℤ, (j < 0 ∨ ((L₀ + m * r : ℕ) : ℤ) < j) → u m j = 0) ∧
      evalSeq β (u m) = (2 : ℂ) ^ m := by
    intro m; induction m with
    | zero =>
      have hu₀_supp : ∀ j : ℤ, (j < 0 ∨ ((L₀ + 0 * r : ℕ) : ℤ) < j) → u₀ j = 0 := fun j hj ↦ by
        simp only [Nat.zero_mul, Nat.add_zero] at hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      refine ⟨fun j ↦ ?_, hu₀_supp, ?_⟩
      · change (if 0 ≤ j ∧ j ≤ L₀ then a₀ j.toNat else 0) ∈ A
        split_ifs with hj; exacts [ha₀ j.toNat (by omega), h0A]
      · change evalSeq β u₀ = 1
        rw [(evalSeq_eq_sum_range_of_support (N := L₀) (by simpa using hu₀_supp)).2, h1_eq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : (i : ℤ) ≤ L₀ := by have := Finset.mem_range.mp hi; omega
        simp [u₀, Int.natCast_nonneg i, hi']
    | succ m ih =>
      obtain ⟨humA, hum0, hum_eval⟩ := ih
      have hadd_mem : ∀ j, (u m + u m) j ∈ A + A := fun j ↦ Set.add_mem_add (humA j) (humA j)
      have hum_fin : (Function.support (u m)).Finite :=
        (evalSeq_eq_sum_range_of_support (β := β) hum0).1
      have hadd_fin : (Function.support (u m + u m)).Finite :=
        hum_fin.subset fun j hj h0 ↦ hj (by simp [h0])
      refine ⟨hφ_mem (u m + u m) hadd_mem, fun j hj ↦ ?_, ?_⟩
      · change φ (u m + u m) j = 0; rw [hloc_eq (u m + u m) hadd_mem j]
        have hwin0 : (fun i : Fin (r + 0 + 1) ↦ (u m + u m) (j + (0 : ℕ) - i.1)) = fun _ ↦ 0 :=
          funext fun i ↦ by
            have h0 : u m (j + (0 : ℕ) - i.1) = 0 :=
              hum0 _ (by rw [Nat.succ_mul] at hj; push_cast at hj ⊢; omega)
            exact (Pi.add_apply (u m) (u m) _).trans (by rw [h0, add_zero])
        rw [hwin0, hφ_loc0]
      · change evalSeq β (φ (u m + u m)) = (2 : ℂ) ^ (m + 1)
        rw [← (hφ_conv (u m + u m) hadd_mem hadd_fin).2, evalSeq_add hum_fin hum_fin, hum_eval,
          pow_succ]; ring
  refine isExpanding_of_two_pow_linear_rep hω hβ h0A hA_fin hA_sub L₀ r fun m ↦ ?_
  obtain ⟨humA, hum0, hum_eval⟩ := hu_spec m
  exact ⟨fun i ↦ u m i, fun i ↦ humA i,
    hum_eval.symm.trans (evalSeq_eq_sum_range_of_support hum0).2⟩

/-- Specialization of `isExpanding_of_allowsParallelAdditionZeroAnticipation_adjoin` to `ℤ[β]`. -/
theorem isExpanding_of_allowsParallelAdditionZeroAnticipation {β : ℂ} (hβ : IsIntegral ℤ β)
    {A : Set ℂ} (hA_fin : A.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (h1 : (1 : ℂ) ∈ polyRepSet β A) (hpar : AllowsParallelAdditionZeroAnticipation β A) :
    IsExpanding β :=
  isExpanding_of_allowsParallelAdditionZeroAnticipation_adjoin hβ
    (Algebra.self_mem_adjoin_singleton ℤ β) hA_fin hA_sub h1 hpar

private lemma beta_ne_zero_of_isWeightFunction {β : ℂ} {A Q : Set ℂ} (h0A : (0 : ℂ) ∈ A)
    (hA_fin : A.Finite) (h1 : (1 : ℂ) ∈ polyRepSet β A) {r : ℕ} {q : (Fin r → ℂ) → ℂ}
    (hq : IsWeightFunction β A (A + A) Q r q) : β ≠ 0 := by
  rintro rfl; obtain ⟨N, a, ha, h1_eq⟩ := h1
  have ha0 : (1 : ℂ) = a 0 := by
    rw [h1_eq, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [zero_pow hi0]
    · simp
  have h1A : (1 : ℂ) ∈ A := ha0 ▸ ha 0 (Nat.zero_le N)
  obtain ⟨z, hzA, hz_max⟩ := A.exists_min_image (fun y : ℂ ↦ -‖y‖) hA_fin ⟨1, h1A⟩
  have h1z : 1 ≤ ‖z‖ := by
    have := hz_max 1 h1A; simp only [norm_one, neg_le_neg_iff] at this; linarith
  let w : Fin (r + 1) → ℂ := Fin.cons (z + z) (fun _ ↦ 0)
  have hw_mem : ∀ i, w i ∈ A + A := fun i ↦ by
    refine Fin.cases (Set.add_mem_add hzA hzA) (fun _ ↦ ?_) i
    simp only [w, Fin.cons_succ]; rw [← add_zero (0 : ℂ)]; exact Set.add_mem_add h0A h0A
  have hzzA : z + z ∈ A := by
    have hmem := hq.2.2.2 w hw_mem
    have hsucc : (fun i : Fin r ↦ w i.succ) = fun _ ↦ 0 := rfl
    rw [hsucc, hq.2.2.1] at hmem; simpa [w] using hmem
  have hle : ‖z + z‖ ≤ ‖z‖ := neg_le_neg_iff.mp (hz_max (z + z) hzzA)
  have hnorm2 : ‖z + z‖ = 2 * ‖z‖ := by rw [← two_mul, norm_mul, Complex.norm_ofNat]
  linarith

/-- If `ω` is an algebraic integer, `β ∈ ℤ[ω]`, `A ⊆ ℤ[ω]` is a finite alphabet containing `0`
with `1 ∈ polyRepSet β A`, and `(β, A)` admits a weight function on `A + A`, then `β` is
expanding. -/
theorem isExpanding_of_weightFunction_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβ : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) {A Q : Set ℂ} (h0A : (0 : ℂ) ∈ A)
    (hA_fin : A.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (h1 : (1 : ℂ) ∈ polyRepSet β A) {r : ℕ} {q : (Fin r → ℂ) → ℂ}
    (hq : IsWeightFunction β A (A + A) Q r q) : IsExpanding β :=
  isExpanding_of_allowsParallelAdditionZeroAnticipation_adjoin hω hβ hA_fin hA_sub h1
    (allowsParallelAdditionZeroAnticipation_of_weightFunction
      (beta_ne_zero_of_isWeightFunction h0A hA_fin h1 hq) h0A hq)

/-- Specialization of `isExpanding_of_weightFunction_adjoin` to `ℤ[β]`. -/
theorem isExpanding_of_weightFunction {β : ℂ} (hβ : IsIntegral ℤ β) {A Q : Set ℂ}
    (h0A : (0 : ℂ) ∈ A) (hA_fin : A.Finite)
    (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ)) (h1 : (1 : ℂ) ∈ polyRepSet β A)
    {r : ℕ} {q : (Fin r → ℂ) → ℂ} (hq : IsWeightFunction β A (A + A) Q r q) : IsExpanding β :=
  isExpanding_of_weightFunction_adjoin hβ (Algebra.self_mem_adjoin_singleton ℤ β) h0A hA_fin
    hA_sub h1 hq

private lemma sum_range_sub_succ (c : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (c j - c (j + 1)) = c 0 - c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Necessity of an expanding base in `ℤ[ω]` for any input alphabet `B` containing `A + A`: if `ω`
is an algebraic integer, `β ∈ ℤ[ω]`, `A ⊆ ℤ[ω]` is a finite alphabet containing `0` with
`1 ∈ polyRepSet β A`, `A + A ⊆ B`, and a Phase 2 family `Qset` for `(β, A)` on `B` converges, then
`β` is expanding. -/
theorem isExpanding_of_ewm_converges_of_subset_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβ : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) {A B : Set ℂ} (h0A : (0 : ℂ) ∈ A)
    (hA_fin : A.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (h1 : (1 : ℂ) ∈ polyRepSet β A) (hAAB : A + A ⊆ B) {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hconv : PhaseTwoConverges B Qset) : IsExpanding β := by
  classical
  obtain ⟨k, hk⟩ := hconv
  let r : ℕ := k + 1
  let q : (Fin r → ℂ) → ℂ := phaseTwoWeightFunction Qset k
  have hloc : ∀ w : Fin (r + 1) → ℂ, (∀ i, w i ∈ B) →
      w 0 + q (fun i ↦ w i.succ) - β * q (fun i ↦ w i.castSucc) ∈ A :=
    (phaseTwoWeightFunction_sound hP hk).2.1
  have h0B : (0 : ℂ) ∈ B := by simpa using hAAB (Set.add_mem_add h0A h0A)
  let q0 : ℂ := q (fun _ ↦ 0)
  let dbl : (ℕ → ℂ) → (ℤ → ℂ) := fun u z ↦ if 0 ≤ z then u z.toNat + u z.toNat else 0
  let step : ℕ → (ℕ → ℂ) → (ℕ → ℂ) := fun L u j ↦
    if j ≤ L + r then
      dbl u j + q (fun i : Fin r ↦ dbl u ((j : ℤ) - 1 - i.1)) -
        β * q (fun i : Fin r ↦ dbl u ((j : ℤ) - i.1))
    else 0
  have hstep_spec : ∀ (L : ℕ) (u : ℕ → ℂ), (∀ j, u j ∈ A) → (∀ j, L < j → u j = 0) →
      (∀ j, step L u j ∈ A) ∧ (∀ j, L + r < j → step L u j = 0) ∧
      ∑ j ∈ Finset.range (L + r + 1), step L u j * β ^ j =
        2 * (∑ j ∈ Finset.range (L + 1), u j * β ^ j) + q0 - q0 * β ^ (L + r + 1) := by
    intro L u hu hsupp
    have hdbl_mem : ∀ z : ℤ, dbl u z ∈ B := fun z ↦ by
      dsimp only [dbl]; split_ifs with hz
      · exact hAAB (Set.add_mem_add (hu z.toNat) (hu z.toNat))
      · exact h0B
    have hdbl_out : ∀ z : ℤ, (z < 0 ∨ (L : ℤ) < z) → dbl u z = 0 := fun z hz ↦ by
      dsimp only [dbl]; split_ifs with h0
      · simp [hsupp z.toNat (by omega)]
      · rfl
    refine ⟨fun j ↦ ?_, fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr hj),
      ?_⟩
    · dsimp only [step]; split_ifs with hj
      · let w : Fin (r + 1) → ℂ := fun i ↦ dbl u ((j : ℤ) - i.1)
        have hw0 : w 0 = dbl u j := by simp [w]
        have hw_succ : (fun i : Fin r ↦ w i.succ) =
            fun i : Fin r ↦ dbl u ((j : ℤ) - 1 - i.1) := by
          ext i; dsimp only [w]; congr 1; rw [Fin.val_succ]; push_cast; ring
        have hw_cast : (fun i : Fin r ↦ w i.castSucc) =
            fun i : Fin r ↦ dbl u ((j : ℤ) - i.1) := by ext i; simp [w]
        simpa only [hw0, hw_succ, hw_cast] using hloc w fun _ ↦ hdbl_mem _
      · exact h0A
    · let c : ℕ → ℂ := fun m ↦ q (fun i : Fin r ↦ dbl u ((m : ℤ) - 1 - i.1)) * β ^ m
      have hterm : ∀ j ∈ Finset.range (L + r + 1),
          step L u j * β ^ j = 2 * (u j * β ^ j) + (c j - c (j + 1)) := fun j hj_mem ↦ by
        have hj : j ≤ L + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        have hstep_j : step L u j = dbl u j + q (fun i : Fin r ↦ dbl u ((j : ℤ) - 1 - i.1)) -
            β * q (fun i : Fin r ↦ dbl u ((j : ℤ) - i.1)) :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot
        have hdbl_j : dbl u j = 2 * u j := by simp [dbl, two_mul]
        have hc_j : c j = q (fun i : Fin r ↦ dbl u ((j : ℤ) - 1 - i.1)) * β ^ j := rfl
        have hc_succ : c (j + 1) = q (fun i : Fin r ↦ dbl u ((j : ℤ) - i.1)) * (β ^ j * β) := by
          dsimp only [c]
          have hfun : (fun i : Fin r ↦ dbl u (((j + 1 : ℕ) : ℤ) - 1 - i.1)) =
              fun i : Fin r ↦ dbl u ((j : ℤ) - i.1) := by ext i; congr 1; push_cast; ring
          rw [hfun, pow_succ]
        rw [hstep_j, hdbl_j, hc_j, hc_succ]; ring
      have hc0 : c 0 = q0 := by
        dsimp only [c, q0]
        rw [show (fun i : Fin r ↦ dbl u (((0 : ℕ) : ℤ) - 1 - i.1)) = fun _ ↦ 0 from
          funext fun _ ↦ hdbl_out _ (Or.inl (by omega)), pow_zero, mul_one]
      have hc_end : c (L + r + 1) = q0 * β ^ (L + r + 1) := by
        dsimp only [c, q0]
        rw [show (fun i : Fin r ↦ dbl u (((L + r + 1 : ℕ) : ℤ) - 1 - i.1)) = fun _ ↦ 0 from
          funext fun _ ↦ hdbl_out _ (Or.inr (by push_cast; omega))]
      have hsum_u : ∑ j ∈ Finset.range (L + r + 1), u j * β ^ j =
          ∑ j ∈ Finset.range (L + 1), u j * β ^ j := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_).symm
        rw [Finset.mem_range, not_lt] at hj_not; simp [hsupp j (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u,
        sum_range_sub_succ, hc0, hc_end]; ring
  obtain ⟨L₀, a₀, ha₀, h1_eq⟩ := h1
  let u₀ : ℕ → ℂ := fun j ↦ if j ≤ L₀ then a₀ j else 0
  let v₀ : ℕ → ℂ := fun _ ↦ 0
  let u : ℕ → ℕ → ℂ := Nat.rec u₀ fun m um ↦ step (L₀ + m * r) um
  let v : ℕ → ℕ → ℂ := Nat.rec v₀ fun m vm ↦ step (L₀ + m * r) vm
  have htwin : ∀ m : ℕ, (∀ j, u m j ∈ A) ∧ (∀ j, L₀ + m * r < j → u m j = 0) ∧
      (∀ j, v m j ∈ A) ∧ (∀ j, L₀ + m * r < j → v m j = 0) ∧
      (∑ j ∈ Finset.range (L₀ + m * r + 1), u m j * β ^ j) -
        (∑ j ∈ Finset.range (L₀ + m * r + 1), v m j * β ^ j) = (2 : ℂ) ^ m := by
    intro m; induction m with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      refine ⟨fun j ↦ ?_, fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr hj),
        fun _ ↦ h0A, fun _ _ ↦ rfl, ?_⟩
      · change (if j ≤ L₀ then a₀ j else 0) ∈ A; split_ifs with hj; exacts [ha₀ j hj, h0A]
      · have hsum_u₀ : ∑ j ∈ Finset.range (L₀ + 1), u₀ j * β ^ j = 1 := by
          rw [h1_eq]; exact Finset.sum_congr rfl fun j hj ↦ by
            simp [u₀, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
        change (∑ j ∈ Finset.range (L₀ + 1), u₀ j * β ^ j) -
          (∑ j ∈ Finset.range (L₀ + 1), v₀ j * β ^ j) = 1
        simp [hsum_u₀, v₀]
    | succ m ih =>
      obtain ⟨huA, hu0, hvA, hv0, hdiff⟩ := ih
      obtain ⟨huA', hu0', husum⟩ := hstep_spec (L₀ + m * r) (u m) huA hu0
      obtain ⟨hvA', hv0', hvsum⟩ := hstep_spec (L₀ + m * r) (v m) hvA hv0
      have hlen : L₀ + (m + 1) * r = L₀ + m * r + r := by ring
      refine ⟨huA', fun j hj ↦ hu0' j (hlen ▸ hj), hvA', fun j hj ↦ hv0' j (hlen ▸ hj), ?_⟩
      change (∑ j ∈ Finset.range (L₀ + (m + 1) * r + 1), step (L₀ + m * r) (u m) j * β ^ j) -
          (∑ j ∈ Finset.range (L₀ + (m + 1) * r + 1), step (L₀ + m * r) (v m) j * β ^ j) =
        (2 : ℂ) ^ (m + 1)
      rw [hlen, husum, hvsum, pow_succ]; linear_combination 2 * hdiff
  have h0AA_sub : (0 : ℂ) ∈ A - A := by simpa using Set.sub_mem_sub h0A h0A
  have hAA_sub : A - A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ) := fun _ ⟨a₁, ha₁, a₂, ha₂, h⟩ ↦
    h ▸ (Algebra.adjoin ℤ ({ω} : Set ℂ)).sub_mem (hA_sub ha₁) (hA_sub ha₂)
  refine isExpanding_of_two_pow_linear_rep hω hβ h0AA_sub (hA_fin.sub hA_fin) hAA_sub L₀ r
    fun m ↦ ?_
  obtain ⟨huA, _, hvA, _, hdiff⟩ := htwin m
  refine ⟨fun i ↦ u m i - v m i, fun i ↦ Set.sub_mem_sub (huA i) (hvA i), ?_⟩
  simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hdiff]

/-- End-to-end necessity of an expanding base in `ℤ[ω]`: if `ω` is an algebraic integer,
`β ∈ ℤ[ω]`, `A ⊆ ℤ[ω]` is a finite alphabet containing `0` with `1 ∈ polyRepSet β A`, and a
Phase 2 family `Qset` for `(β, A)` on `A + A` converges, then `β` is expanding. -/
theorem isExpanding_of_ewm_converges_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβ : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) {A : Set ℂ} (h0A : (0 : ℂ) ∈ A) (hA_fin : A.Finite)
    (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ)) (h1 : (1 : ℂ) ∈ polyRepSet β A)
    {Q₀ : Finset ℂ} {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A (A + A) Q₀ Qset)
    (hconv : PhaseTwoConverges (A + A) Qset) : IsExpanding β :=
  isExpanding_of_ewm_converges_of_subset_adjoin hω hβ h0A hA_fin hA_sub h1 Set.Subset.rfl hP hconv

/-- End-to-end necessity of an expanding base in `ℤ[β]`: if `β` is an algebraic integer,
`A ⊆ ℤ[β]` is a finite alphabet containing `0` with `1 ∈ polyRepSet β A`, and a Phase 2 family
`Qset` for `(β, A)` on `A + A` converges, then `β` is expanding. -/
theorem isExpanding_of_ewm_converges {β : ℂ} (hβ : IsIntegral ℤ β) {A : Set ℂ} (h0A : (0 : ℂ) ∈ A)
    (hA_fin : A.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (h1 : (1 : ℂ) ∈ polyRepSet β A) {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A (A + A) Q₀ Qset)
    (hconv : PhaseTwoConverges (A + A) Qset) : IsExpanding β :=
  isExpanding_of_ewm_converges_adjoin hβ (Algebra.self_mem_adjoin_singleton ℤ β) h0A hA_fin
    hA_sub h1 hP hconv

end ExpandingBaseNecessity

section PhaseOneSufficiency

/-- Contraction inequality for `betaNorm hω` on `ℤ[ω]` with respect to an expanding base
`β_sub ∈ ℤ[ω]`: `betaNorm hω q ≤ γ_min⁻¹ * betaNorm hω (β_sub * q)` for every `q ∈ ℤ[ω]`. -/
theorem betaNorm_le_inv_mul_betaNorm_mul_of_mem_adjoin {ω : ℂ} (hω : IsIntegral ℤ ω)
    {β_sub : Algebra.adjoin ℤ ({ω} : Set ℂ)} (hβ : IsExpanding (β_sub : ℂ))
    (q : Algebra.adjoin ℤ ({ω} : Set ℂ)) :
    betaNorm hω q ≤
      (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ (β_sub : ℂ)).rootSet ℂ))⁻¹ *
        betaNorm hω (β_sub * q) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hω.tower_top
  let toKω := adjoinToIntermediateField ω
  let xω : IntermediateField.adjoin ℚ ({ω} : Set ℂ) :=
    ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩
  have htoKω_sum : ∀ z : Algebra.adjoin ℤ ({ω} : Set ℂ),
      toKω z = ∑ j : Fin (minpoly ℤ ω).natDegree,
        (adjoinCoordEquiv hω z j : IntermediateField.adjoin ℚ ({ω} : Set ℂ)) * xω ^ j.1 := by
    intro z; apply Subtype.ext
    have hsymm := adjoinCoordEquiv_symm_apply hω (adjoinCoordEquiv hω z)
    rw [AddEquiv.symm_apply_apply] at hsymm; push_cast; exact hsymm
  let γ_min : ℝ := sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ (β_sub : ℂ)).rootSet ℂ)
  have hγ_pos : 0 < γ_min := zero_lt_one.trans hβ.one_lt_sInf_norm_rootSet
  have hfin_root : ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ (β_sub : ℂ)).rootSet ℂ).Finite :=
    ((minpoly ℚ (β_sub : ℂ)).rootSet_finite ℂ).image _
  let vq : Fin (minpoly ℤ ω).natDegree → ℂ :=
    vandermondeConjugates hω *ᵥ (fun j ↦ (adjoinCoordEquiv hω q j : ℂ))
  let vβq : Fin (minpoly ℤ ω).natDegree → ℂ :=
    vandermondeConjugates hω *ᵥ (fun j ↦ (adjoinCoordEquiv hω (β_sub * q) j : ℂ))
  have hcomp_le : ∀ i : Fin (minpoly ℤ ω).natDegree, (γ_min * ‖vq i‖) ^ 2 ≤ ‖vβq i‖ ^ 2 := by
    intro i
    have hmin_ω : minpoly ℚ xω = minpoly ℚ ω :=
      (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({ω} : Set ℂ)).val
        Subtype.val_injective xω).symm
    have hmem_i : conjugateEnum hω i ∈ (minpoly ℚ xω).rootSet ℂ :=
      hmin_ω.symm ▸ conjugateEnum_mem_rootSet hω i
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ xω] at hmem_i
    obtain ⟨ψ, hψ_xω⟩ := hmem_i; dsimp only at hψ_xω
    have hψ_eval : ∀ z : Algebra.adjoin ℤ ({ω} : Set ℂ),
        (vandermondeConjugates hω *ᵥ (fun j ↦ (adjoinCoordEquiv hω z j : ℂ))) i =
          ψ (toKω z) := fun z ↦ by
      rw [vandermondeConjugates_def, Matrix.mulVec, dotProduct, htoKω_sum z, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.vandermonde_apply, map_mul, map_intCast, map_pow, hψ_xω, mul_comm]
    have hψ_β : ψ (toKω β_sub) ∈ (minpoly ℚ (β_sub : ℂ)).rootSet ℂ := by
      have hmin_β : minpoly ℚ (toKω β_sub) = minpoly ℚ (β_sub : ℂ) :=
        (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({ω} : Set ℂ)).val
          Subtype.val_injective (toKω β_sub)).symm
      rw [← hmin_β, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ (toKω β_sub)]
      exact ⟨ψ, rfl⟩
    have hγ_le_ψ : γ_min ≤ ‖ψ (toKω β_sub)‖ :=
      csInf_le hfin_root.bddBelow ⟨ψ (toKω β_sub), hψ_β, rfl⟩
    have hv_mul : vβq i = ψ (toKω β_sub) * vq i := by
      dsimp only [vβq, vq]; rw [hψ_eval (β_sub * q), hψ_eval q, map_mul, map_mul]
    have hle_norm : γ_min * ‖vq i‖ ≤ ‖vβq i‖ := by
      rw [hv_mul, norm_mul]; exact mul_le_mul_of_nonneg_right hγ_le_ψ (norm_nonneg _)
    exact pow_le_pow_left₀ (mul_nonneg hγ_pos.le (norm_nonneg _)) hle_norm 2
  have hsq : (γ_min * betaNorm hω q) ^ 2 ≤ betaNorm hω (β_sub * q) ^ 2 := by
    calc (γ_min * betaNorm hω q) ^ 2
        = γ_min ^ 2 * ∑ i, ‖vq i‖ ^ 2 := by rw [mul_pow, betaNorm_def, vecNormOfMatrix_sq]
      _ = ∑ i, (γ_min * ‖vq i‖) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_pow _ _ 2).symm
      _ ≤ ∑ i, ‖vβq i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp_le i
      _ = betaNorm hω (β_sub * q) ^ 2 := by rw [betaNorm_def, vecNormOfMatrix_sq]
  have hmul_le : γ_min * betaNorm hω q ≤ betaNorm hω (β_sub * q) :=
    (sq_le_sq₀ (mul_nonneg hγ_pos.le (betaNorm_nonneg hω q))
      (betaNorm_nonneg hω (β_sub * q))).mp hsq
  exact (le_inv_mul_iff₀' hγ_pos).mpr (by simpa [mul_comm] using hmul_le)

private lemma exists_invariant_betaNorm_ball_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβω : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite)
    (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ)) :
    ∃ Q : Set ℂ, Q.Finite ∧ (0 : ℂ) ∈ Q ∧ Q ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ) ∧
      ∀ x ∈ B + Q,
        phaseOneCandSet β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A x ⊆ Q := by
  let β_sub : Algebra.adjoin ℤ ({ω} : Set ℂ) := ⟨β, hβω⟩
  let γ_min : ℝ := sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ)
  have hγ_gt : 1 < γ_min := hβ.one_lt_sInf_norm_rootSet
  have hγ_pos : 0 < γ_min := zero_lt_one.trans hγ_gt
  have hγ_sub_pos : 0 < γ_min - 1 := sub_pos.mpr hγ_gt
  let S_diff : Set ℝ := insert 0 ((fun z : Algebra.adjoin ℤ ({ω} : Set ℂ) ↦ betaNorm hω z) ''
    {z : Algebra.adjoin ℤ ({ω} : Set ℂ) | (z : ℂ) ∈ B - A})
  have hS_fin : S_diff.Finite :=
    (((hB_fin.sub hA_fin).preimage Subtype.coe_injective.injOn).image _).insert 0
  let C : ℝ := sSup S_diff
  have hC_nonneg : 0 ≤ C := le_csSup hS_fin.bddAbove (Set.mem_insert 0 _)
  have hdiff_le : ∀ z : Algebra.adjoin ℤ ({ω} : Set ℂ), (z : ℂ) ∈ B - A →
      betaNorm hω z ≤ C := fun z hz ↦
    le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)
  let R_rad : ℝ := C / (γ_min - 1)
  have hR_nonneg : 0 ≤ R_rad := div_nonneg hC_nonneg hγ_sub_pos.le
  let Q : Set ℂ := ((↑) : Algebra.adjoin ℤ ({ω} : Set ℂ) → ℂ) ''
    {q : Algebra.adjoin ℤ ({ω} : Set ℂ) | betaNorm hω q ≤ R_rad}
  refine ⟨Q, (finite_setOf_betaNorm_le hω R_rad).image Subtype.val,
    ⟨0, by simp [hR_nonneg], rfl⟩, fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.2, ?_⟩
  rintro _ ⟨b, hb, _, ⟨q, hq_le, rfl⟩, rfl⟩ q' ⟨hq'R, a, ha, hxeq⟩
  let q'_sub : Algebra.adjoin ℤ ({ω} : Set ℂ) := ⟨q', hq'R⟩
  let ba_sub : Algebra.adjoin ℤ ({ω} : Set ℂ) :=
    ⟨b - a, (Algebra.adjoin ℤ ({ω} : Set ℂ)).sub_mem (hB_sub hb) (hA_sub ha)⟩
  have hmul_eq : β_sub * q'_sub = ba_sub + q := by
    apply Subtype.ext; push_cast; change β * q' = b - a + (q : ℂ); linear_combination -hxeq
  have hq'_le : betaNorm hω q'_sub ≤ R_rad := by
    calc betaNorm hω q'_sub
        ≤ γ_min⁻¹ * betaNorm hω (β_sub * q'_sub) :=
          betaNorm_le_inv_mul_betaNorm_mul_of_mem_adjoin hω (β_sub := β_sub) hβ q'_sub
      _ = γ_min⁻¹ * betaNorm hω (ba_sub + q) := by rw [hmul_eq]
      _ ≤ γ_min⁻¹ * (betaNorm hω ba_sub + betaNorm hω q) :=
          mul_le_mul_of_nonneg_left (betaNorm_add_le hω ba_sub q) (inv_nonneg.mpr hγ_pos.le)
      _ ≤ γ_min⁻¹ * (C + R_rad) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hdiff_le ba_sub (Set.sub_mem_sub hb ha)) hq_le)
            (inv_nonneg.mpr hγ_pos.le)
      _ = R_rad := by
          dsimp [R_rad]; have := hγ_pos.ne'; have := hγ_sub_pos.ne'; field_simp; ring
  exact ⟨q'_sub, hq'_le, rfl⟩

/-- Existence of a finite weight-coefficient set in `ℤ[ω]` when `β ∈ ℤ[ω]` is expanding and `A`
covers all congruence classes modulo `β` in `ℤ[ω]`. -/
theorem exists_finite_weightCoeffSet_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβω : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A) :
    ∃ Q : Set ℂ, Q.Finite ∧ (0 : ℂ) ∈ Q ∧ Q ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ) ∧
      B + Q ⊆ A + (β • Q) := by
  obtain ⟨Q, hQ_fin, h0Q, hQ_sub, hQ_inv⟩ :=
    exists_invariant_betaNorm_ball_adjoin hω hβω hβ hA_fin hB_fin hA_sub hB_sub
  refine ⟨Q, hQ_fin, h0Q, hQ_sub, (subset_add_smul_iff_phaseOneCandSet_inter_nonempty
    (R := (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring) hQ_sub).mpr fun x hx ↦ ?_⟩
  obtain ⟨b, hb, q, hq, rfl⟩ := hx
  obtain ⟨q', hq'⟩ := phaseOneCandSet_nonempty hcov
    ((Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring.add_mem (hB_sub hb) (hQ_sub hq))
  exact ⟨q', hq', hQ_inv (b + q) (Set.add_mem_add hb hq) hq'⟩

/-- Existence of a finite weight-coefficient set in `ℤ[β]` for an expanding base `β`. -/
theorem exists_finite_weightCoeffSet {β : ℂ} (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A) :
    ∃ Q : Set ℂ, IsWeightCoeffSet β A B Q := by
  obtain ⟨Q, hQ_fin, h0Q, hQ_sub, hBQ⟩ := exists_finite_weightCoeffSet_adjoin hβ.isIntegral
    (Algebra.self_mem_adjoin_singleton ℤ β) hβ hA_fin hB_fin hA_sub hB_sub hcov
  exact ⟨Q, hQ_fin, h0Q, fun q hq ↦ hQ_sub hq, hBQ⟩

/-- Convergence of Phase 1 in `ℤ[ω]` for an expanding base `β ∈ ℤ[ω]` and finite `A, B ⊆ ℤ[ω]`. -/
theorem phaseOneConverges_of_isExpanding_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβω : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ)) {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A B Qseq) :
    PhaseOneConverges Qseq := by
  classical
  obtain ⟨Q_ball, hQ_fin, h0_ball, _, hQ_inv⟩ :=
    exists_invariant_betaNorm_ball_adjoin hω hβω hβ hA_fin hB_fin hA_sub hB_sub
  have hsub_ball : ∀ k, Qseq k ⊆ Q_ball := fun k ↦ by
    induction k with
    | zero => rw [hQ.zero_eq, Set.singleton_subset_iff]; exact h0_ball
    | succ k ih =>
      intro q hq; rcases hQ.2.2.2.1 k hq with hqk | ⟨_, ⟨x, rfl⟩, _, ⟨hx, rfl⟩, hqx⟩
      · exact ih hqk
      · exact hQ_inv x (Set.add_subset_add_left ih hx) hqx
  by_contra hnot; rw [phaseOneConverges_iff, not_exists] at hnot
  let T : Finset ℂ := hQ_fin.toFinset
  let Tk : ℕ → Finset ℂ := fun k ↦ (hQ.finite k).toFinset
  have hcard_lb : ∀ k : ℕ, k + 1 ≤ (Tk k).card := fun k ↦ by
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨0, (Set.Finite.mem_toFinset (hQ.finite 0)).mpr (hQ.zero_mem 0)⟩
    | succ k ih =>
      have hsub_fin : Tk k ⊆ Tk (k + 1) := fun z hz ↦
        (Set.Finite.mem_toFinset (hQ.finite (k + 1))).mpr
          (hQ.subset_succ k ((Set.Finite.mem_toFinset (hQ.finite k)).mp hz))
      have hne_fin : Tk k ≠ Tk (k + 1) := fun heq ↦ hnot k (by
        rw [phaseOneConvergesAt_iff, ← (hQ.finite (k + 1)).coe_toFinset,
          ← (hQ.finite k).coe_toFinset]
        exact congrArg ((↑) : Finset ℂ → Set ℂ) heq.symm)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_fin, hne_fin⟩); omega
  have hle_T : (Tk T.card).card ≤ T.card := Finset.card_le_card fun z hz ↦
    (Set.Finite.mem_toFinset hQ_fin).mpr
      (hsub_ball T.card ((Set.Finite.mem_toFinset (hQ.finite T.card)).mp hz))
  have := hcard_lb T.card; omega

/-- Convergence of Phase 1 in `ℤ[β]` for an expanding base `β` and finite `A, B ⊆ ℤ[β]`. -/
theorem phaseOneConverges_of_isExpanding {β : ℂ} (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ)) {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A B Qseq) :
    PhaseOneConverges Qseq :=
  phaseOneConverges_of_isExpanding_adjoin hβ.isIntegral (Algebra.self_mem_adjoin_singleton ℤ β)
    hβ hA_fin hB_fin hA_sub hB_sub hQ

/-- Combined Phase 1 convergence and soundness in `ℤ[β]`. -/
theorem exists_isWeightCoeffSet_of_isPhaseOneSeq {β : ℂ} (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ)) {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A B Qseq) :
    ∃ k : ℕ, PhaseOneConvergesAt Qseq k ∧ IsWeightCoeffSet β A B (Qseq k) :=
  let ⟨k, hk⟩ := phaseOneConverges_of_isExpanding hβ hA_fin hB_fin hA_sub hB_sub hQ
  ⟨k, hk, hQ.isWeightCoeffSet_of_convergesAt hk⟩

/-- Convergence of `algorithmTwoSeq` in `ℤ[ω]` for any scoring function `normFn : ℂ → ℝ`. -/
theorem phaseOneConverges_algorithmTwoSeq_adjoin {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβω : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A) (normFn : ℂ → ℝ) :
    PhaseOneConverges (algorithmTwoSeq β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A B normFn) :=
  phaseOneConverges_of_isExpanding_adjoin hω hβω hβ hA_fin hB_fin hA_sub hB_sub
    (isPhaseOneSeq_algorithmTwoSeq hβ.ne_zero hA_fin hB_fin hB_sub hcov normFn)

/-- Convergence of `algorithmTwoSeq` in `ℤ[β]` for any scoring function `normFn : ℂ → ℝ`. -/
theorem phaseOneConverges_algorithmTwoSeq {β : ℂ} (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A) (normFn : ℂ → ℝ) :
    PhaseOneConverges (algorithmTwoSeq β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A B normFn) :=
  phaseOneConverges_algorithmTwoSeq_adjoin hβ.isIntegral (Algebra.self_mem_adjoin_singleton ℤ β)
    hβ hA_fin hB_fin hA_sub hB_sub hcov normFn

/-- Explicit stabilization of `algorithmTwoSeq` in `ℤ[β]` to a valid `IsWeightCoeffSet β A B`. -/
theorem exists_isWeightCoeffSet_algorithmTwoSeq {β : ℂ} (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A) (normFn : ℂ → ℝ) :
    ∃ k : ℕ,
      PhaseOneConvergesAt
        (algorithmTwoSeq β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A B normFn) k ∧
      IsWeightCoeffSet β A B
        (algorithmTwoSeq β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A B normFn k) :=
  exists_isWeightCoeffSet_of_isPhaseOneSeq hβ hA_fin hB_fin hA_sub hB_sub
    (isPhaseOneSeq_algorithmTwoSeq hβ.ne_zero hA_fin hB_fin hB_sub hcov normFn)

/-- Convergence of the modulus-scored Phase 1 sequence `algorithmTwoAbsSeq` in `ℤ[ω]`. -/
theorem phaseOneConverges_algorithmTwoAbsSeq {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβω : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A) :
    PhaseOneConverges (algorithmTwoAbsSeq β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A B) :=
  phaseOneConverges_algorithmTwoSeq_adjoin hω hβω hβ hA_fin hB_fin hA_sub hB_sub hcov _

/-- Convergence of the `betaNorm`-scored Phase 1 sequence `algorithmTwoBetaNormSeq` in `ℤ[ω]`. -/
theorem phaseOneConverges_algorithmTwoBetaNormSeq {ω β : ℂ} (hω : IsIntegral ℤ ω)
    (hβω : β ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (hβ : IsExpanding β) {A B : Set ℂ}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA_sub : A ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A) :
    PhaseOneConverges (algorithmTwoBetaNormSeq hω β A B) :=
  phaseOneConverges_algorithmTwoSeq_adjoin hω hβω hβ hA_fin hB_fin hA_sub hB_sub hcov _

end PhaseOneSufficiency

section GaussianIntContrast

private lemma intCast_mem_polyRepSet_three : ∀ k : ℕ, ∀ n : ℤ, n.natAbs ≤ k →
    (n : ℂ) ∈ polyRepSet 3 (((↑) : ℤ → ℂ) '' Set.Icc (-1 : ℤ) 2)
  | 0, n, hk => by
    obtain rfl : n = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hk)
    exact ⟨0, fun _ ↦ 0, fun _ _ ↦ ⟨0, by simp, by simp⟩, by simp⟩
  | k + 1, n, hk => by
    by_cases hIcc : -1 ≤ n ∧ n ≤ 2
    · exact ⟨0, fun _ ↦ (n : ℂ), fun _ _ ↦ ⟨n, hIcc, rfl⟩, by simp⟩
    · let r : ℤ := (n + 1) % 3 - 1; let q : ℤ := (n + 1) / 3
      have hr_bounds : -1 ≤ r ∧ r ≤ 1 := by omega
      have hnq : n = r + 3 * q := by omega
      obtain ⟨N, a, ha, hq_eq⟩ := intCast_mem_polyRepSet_three k q (by omega)
      let b : ℕ → ℂ | 0 => (r : ℂ) | i + 1 => a i
      refine ⟨N + 1, b, fun i hi ↦ ?_, ?_⟩
      · cases i with
        | zero => exact ⟨r, ⟨hr_bounds.1, by omega⟩, rfl⟩
        | succ i => exact ha i (Nat.le_of_succ_le_succ hi)
      · rw [Finset.sum_range_succ']
        have htail : ∑ i ∈ Finset.range (N + 1), b (i + 1) * (3 : ℂ) ^ (i + 1) =
            3 * ∑ i ∈ Finset.range (N + 1), a i * (3 : ℂ) ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [b]; rw [pow_succ]; ring
        have hnqC : (n : ℂ) = (r : ℂ) + 3 * (q : ℂ) := by exact_mod_cast hnq
        rw [htail, ← hq_eq]; dsimp [b]; linear_combination hnqC

private lemma re_im_int_of_mem_adjoin_I {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ ({Complex.I} : Set ℂ)) :
    (∃ k : ℤ, z.re = k) ∧ (∃ m : ℤ, z.im = m) := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ rfl; exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · intro r; exact ⟨⟨r, by simp⟩, ⟨0, by simp⟩⟩
  · rintro x y _ _ ⟨⟨kx, hkx⟩, ⟨mx, hmx⟩⟩ ⟨⟨ky, hky⟩, ⟨my, hmy⟩⟩
    exact ⟨⟨kx + ky, by simp [hkx, hky]⟩, ⟨mx + my, by simp [hmx, hmy]⟩⟩
  · rintro x y _ _ ⟨⟨kx, hkx⟩, ⟨mx, hmx⟩⟩ ⟨⟨ky, hky⟩, ⟨my, hmy⟩⟩
    exact ⟨⟨kx * ky - mx * my, by simp [Complex.mul_re, hkx, hky, hmx, hmy]⟩,
      ⟨kx * my + mx * ky, by simp [Complex.mul_im, hkx, hky, hmx, hmy]⟩⟩

/-- Concrete separation between `ℤ[β]` and `ℤ[ω]` (`ω = i`, `β = 3`, `A = {-1, 0, 1, 2}`): `i` is
an algebraic integer, `3 ∈ ℤ[i]`, `A ⊆ ℤ[i]`, and `A[3] = ℤ[3]`, yet `A` does not cover all
congruence classes modulo `3 - 1 = 2` in `ℤ[i]`. -/
theorem not_coversMod_sub_one_in_gaussianInt :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-1 : ℤ) 2
    IsIntegral ℤ Complex.I ∧ (3 : ℂ) ∈ Algebra.adjoin ℤ ({Complex.I} : Set ℂ) ∧
    A ⊆ (Algebra.adjoin ℤ ({Complex.I} : Set ℂ) : Set ℂ) ∧
    polyRepSet 3 A = (Algebra.adjoin ℤ ({(3 : ℂ)} : Set ℂ) : Set ℂ) ∧
    ¬ CoversMod ((3 : ℂ) - 1) (Algebra.adjoin ℤ ({Complex.I} : Set ℂ)).toSubring A := by
  intro A
  refine ⟨⟨X ^ 2 + C 1, Polynomial.monic_X_pow_add_C 1 (by decide : 2 ≠ 0), by simp⟩, by simp,
    fun _ ⟨n, _, hn⟩ ↦ hn ▸ Subalgebra.intCast_mem _ n, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rw [← polyRepSet_int_eq_adjoin 3]
    rintro x ⟨N, a, ha, rfl⟩; refine ⟨N, a, fun i hi ↦ ?_, rfl⟩
    obtain ⟨m, _, hm⟩ := ha i hi; exact ⟨m, hm⟩
  · intro x hx
    have hx_int : ∃ n : ℤ, x = (n : ℂ) := Algebra.adjoin_induction
      (fun _ h ↦ ⟨3, by simp [Set.mem_singleton_iff.mp h]⟩) (fun r ↦ ⟨r, by simp⟩)
      (fun _ _ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨n₁ + n₂, by push_cast; rw [h₁, h₂]⟩)
      (fun _ _ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨n₁ * n₂, by push_cast; rw [h₁, h₂]⟩) hx
    obtain ⟨n, rfl⟩ := hx_int; exact intCast_mem_polyRepSet_three n.natAbs n le_rfl
  · intro hcov
    obtain ⟨_, ⟨n, _, rfl⟩, q, hq, heq⟩ :=
      hcov Complex.I (Algebra.self_mem_adjoin_singleton ℤ Complex.I)
    obtain ⟨_, m, hm⟩ := re_im_int_of_mem_adjoin_I hq
    have h := congrArg Complex.im heq
    have hmul : (((3 : ℂ) - 1) * q).im = 2 * q.im := by
      rw [show (3 : ℂ) - 1 = 2 by norm_num]; simp [Complex.mul_im]
    simp only [Complex.I_im, Complex.add_im, Complex.intCast_im, zero_add, hmul, hm] at h
    have : (1 : ℤ) = 2 * m := by exact_mod_cast h
    omega

end GaussianIntContrast

end Papers.arxiv_1801_01062

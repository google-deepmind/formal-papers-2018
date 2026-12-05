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

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1801_01062.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_1801_01062.CompanionNorm
import Papers.arxiv_1801_01062.CongruenceBounds

/-!
# Expanding-Base Necessity and Minimal Alphabet Size Bounds for Parallel Addition

Expanding-base necessity, unit-circle Galois-conjugate exclusion, and sharp minimal-alphabet-size
bounds in terms of `|(minpoly ℤ β).eval 0|` and `|(minpoly ℤ β).eval 1|` for complex numeration
systems $(\beta, \mathcal{A})$ allowing parallel addition — both for general finite alphabets with
$\mathcal{A}[\beta] = \mathbb{Z}[\beta]$ and for alphabets of consecutive integers containing $0$
and $1$ — from Jan Legerský and Milena Svobodová, *Construction of Algorithms for Parallel
Addition* (`arXiv:1801.01062v2`, Section 2.4), proved under standard Lean axioms.

## Main declarations

- **Expanding-base necessity and minimal alphabet size for
  $\mathcal{A}[\beta] = \mathbb{Z}[\beta]$**:
  `isExpanding_and_natCard_ge_of_allowsParallelAddition`,
  `natCard_ge_add_two_of_allowsParallelAddition_of_posRealConjugate`.
- **Minimal alphabet size for consecutive integer alphabets**:
  `natCard_intIcc_ge_of_allowsParallelAddition`,
  `natCard_intIcc_ge_add_two_of_allowsParallelAddition_of_posRealConjugate`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 2.4 (Theorem 2.5)**:
  `isExpanding_and_natCard_ge_of_allowsParallelAddition`,
  `natCard_ge_add_two_of_allowsParallelAddition_of_posRealConjugate`.
- **Section 2.4 (Theorem 2.6)**:
  `natCard_intIcc_ge_of_allowsParallelAddition`,
  `natCard_intIcc_ge_add_two_of_allowsParallelAddition_of_posRealConjugate`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

public section

namespace Papers.arxiv_1801_01062

open scoped Pointwise

section ExtremalAndUnitCircleExclusion

private lemma le_of_eval_const_eq_max {A : Set ℂ} {r t : ℕ} {f : ℂ → ℂ}
    {c_mid : ℂ → ℂ → ℕ → ℂ} (hf_mem : ∀ b ∈ A + A, f b ∈ A)
    (hcmid_mem : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A, ∀ s, c_mid b₁ b₂ s ∈ A)
    {v : ℂ → ℝ} {γ Mmax : ℝ} (hγ_pos : 0 < γ) (hγ_ne : γ ≠ 1)
    (hv_splice : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
      (v b₂ - v b₁) * γ ^ t = v (f b₂) - v (f b₁) * γ ^ (r + t) +
        (γ - 1) * ∑ s ∈ Finset.range (r + t), v (c_mid b₁ b₂ s) * γ ^ s)
    (hmax : ∀ a ∈ A, v a ≤ Mmax) {b b' : ℂ} (hb : b ∈ A + A) (hb' : b' ∈ A + A)
    (hfb : v (f b) = Mmax) : v b' ≤ v b := by
  have hgeom := geom_sum_mul γ (r + t)
  have hpow_pos : 0 < γ ^ t := pow_pos hγ_pos t
  have hpowL_pos : 0 < γ ^ (r + t) := pow_pos hγ_pos (r + t)
  have hsum_le : ∀ x ∈ A + A, ∀ y ∈ A + A,
      ∑ s ∈ Finset.range (r + t), v (c_mid x y s) * γ ^ s ≤
        Mmax * ∑ s ∈ Finset.range (r + t), γ ^ s := fun x hx y hy ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_right (hmax _ (hcmid_mem x hx y hy s)) (pow_nonneg hγ_pos.le s)
  have hfb' : v (f b') ≤ Mmax := hmax _ (hf_mem b' hb')
  rcases lt_or_gt_of_ne hγ_ne with hγ_lt | hγ_gt
  · have hid := hv_splice b' hb' b hb
    have hmul_ge : Mmax * (γ ^ (r + t) - 1) ≤
        (γ - 1) * ∑ s ∈ Finset.range (r + t), v (c_mid b' b s) * γ ^ s :=
      (by linear_combination -Mmax * hgeom : Mmax * (γ ^ (r + t) - 1) = _).trans_le
        (mul_le_mul_of_nonpos_left (hsum_le b' hb' b hb) (by linarith))
    have hprod : 0 ≤ (v b - v b') * γ ^ t := by rw [hid, hfb]; nlinarith
    linarith [nonneg_of_mul_nonneg_left hprod hpow_pos]
  · have hid := hv_splice b hb b' hb'
    have hmul_le : (γ - 1) * ∑ s ∈ Finset.range (r + t), v (c_mid b b' s) * γ ^ s ≤
        Mmax * (γ ^ (r + t) - 1) :=
      (mul_le_mul_of_nonneg_left (hsum_le b hb b' hb') (by linarith)).trans_eq
        (by linear_combination Mmax * hgeom)
    have hprod : 0 ≤ (v b - v b') * γ ^ t := by
      have : (v b' - v b) * γ ^ t ≤ 0 := by rw [hid, hfb]; linarith
      linarith
    linarith [nonneg_of_mul_nonneg_left hprod hpow_pos]

private lemma ge_of_eval_const_eq_min {A : Set ℂ} {r t : ℕ} {f : ℂ → ℂ}
    {c_mid : ℂ → ℂ → ℕ → ℂ} (hf_mem : ∀ b ∈ A + A, f b ∈ A)
    (hcmid_mem : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A, ∀ s, c_mid b₁ b₂ s ∈ A)
    {v : ℂ → ℝ} {γ Mmin : ℝ} (hγ_pos : 0 < γ) (hγ_ne : γ ≠ 1)
    (hv_splice : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
      (v b₂ - v b₁) * γ ^ t = v (f b₂) - v (f b₁) * γ ^ (r + t) +
        (γ - 1) * ∑ s ∈ Finset.range (r + t), v (c_mid b₁ b₂ s) * γ ^ s)
    (hmin : ∀ a ∈ A, Mmin ≤ v a) {b b' : ℂ} (hb : b ∈ A + A) (hb' : b' ∈ A + A)
    (hfb : v (f b) = Mmin) : v b ≤ v b' := by
  have hneg := le_of_eval_const_eq_max (r := r) (t := t) hf_mem hcmid_mem (v := fun x ↦ -v x)
    (Mmax := -Mmin) hγ_pos hγ_ne (fun b₁ hb₁ b₂ hb₂ ↦ by
      have h := hv_splice b₁ hb₁ b₂ hb₂
      simp only [neg_mul, Finset.sum_neg_distrib]; linear_combination -h)
    (fun a ha ↦ neg_le_neg (hmin a ha)) hb hb' (neg_inj.mpr hfb)
  linarith

private lemma succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ]; omega

private lemma mul_succ_le_two_pow_succ (m : ℕ) : m * (m + 1) ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := succ_le_two_pow m
    have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
    have hexp : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

private lemma norm_ne_one_of_mem_rootSet_of_allowsParallelAddition {β : ℂ} (hβ0 : β ≠ 0)
    (hβ_int : IsIntegral ℤ β) {A : Set ℂ} (hA_fin : A.Finite)
    (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (h1 : (1 : ℂ) ∈ polyRepSet β A) (hpar : AllowsParallelAddition β A)
    {γ : ℂ} (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) : ‖γ‖ ≠ 1 := by
  classical
  intro hγ1
  obtain ⟨φ, ⟨h0A, h0AA, hφ_mem, hφ_conv⟩, _, r, t, _, φ_loc, _, hloc_eq⟩ := hpar
  have hloc_zero : φ_loc (fun _ ↦ 0) = 0 :=
    (isLocalWith_zero_Window h0AA hloc_eq (hφ_conv 0 (fun _ ↦ h0AA) (by simp)).1).1
  obtain ⟨L₀, a₀, ha₀, h1_eq⟩ := h1
  let u₀ : ℤ → ℂ := fun j ↦ if 0 ≤ j ∧ j ≤ L₀ then a₀ j.toNat else 0
  let u : ℕ → ℤ → ℂ := Nat.rec u₀ fun _ um ↦ φ (um + um)
  have hu_spec : ∀ m : ℕ, (∀ j, u m j ∈ A) ∧
      (∀ j : ℤ, (j < -((m * t : ℕ) : ℤ) ∨ ((L₀ + m * r : ℕ) : ℤ) < j) → u m j = 0) ∧
      evalSeq β (u m) = (2 : ℂ) ^ m := by
    intro m; induction m with
    | zero =>
      have hsupp0 : ∀ j : ℤ,
          (j < -((0 * t : ℕ) : ℤ) ∨ ((L₀ + 0 * r : ℕ) : ℤ) < j) → u₀ j = 0 := fun j hj ↦ by
        simp only [Nat.zero_mul, Nat.cast_zero, neg_zero, Nat.add_zero] at hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      refine ⟨fun j ↦ ?_, hsupp0, ?_⟩
      · change u₀ j ∈ A; dsimp only [u₀]; split_ifs with hj; exacts [ha₀ _ (by omega), h0A]
      · obtain ⟨_, hsum⟩ := evalSeq_eq_sum_range_of_support_lt (M := L₀ + 1) fun j hj ↦
          hsupp0 j (by simp; omega)
        change evalSeq β u₀ = 1; rw [hsum, h1_eq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hu : u₀ i = a₀ i := by
          dsimp only [u₀]; rw [Int.toNat_natCast]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨Int.natCast_nonneg i, by omega⟩ h
        rw [hu]
    | succ m ih =>
      obtain ⟨humA, hum0, hum_eval⟩ := ih
      have hadd_mem : ∀ j, (u m + u m) j ∈ A + A := fun j ↦ Set.add_mem_add (humA j) (humA j)
      have hs : Function.support (u m) ⊆
          (Finset.Icc (-((m * t : ℕ) : ℤ)) ((L₀ + m * r : ℕ) : ℤ) : Set ℤ) := fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot; exact hj (hum0 j (by omega))
      have hum_fin : (Function.support (u m)).Finite := (Finset.Icc _ _).finite_toSet.subset hs
      have hadd_fin : (Function.support (u m + u m)).Finite :=
        hum_fin.subset fun j hj h0 ↦ hj (by simp [h0])
      refine ⟨hφ_mem (u m + u m) hadd_mem, fun j hj ↦ ?_, ?_⟩
      · change φ (u m + u m) j = 0; rw [hloc_eq (u m + u m) hadd_mem j]
        have hwin : (fun i : Fin (r + t + 1) ↦ (u m + u m) (j + t - i.1)) = fun _ ↦ 0 := by
          ext i
          have hout : j + t - i.1 < -((m * t : ℕ) : ℤ) ∨
              ((L₀ + m * r : ℕ) : ℤ) < j + t - i.1 := by
            have := i.2; rw [Nat.succ_mul, Nat.succ_mul] at hj; push_cast at hj ⊢; omega
          simp [hum0 _ hout]
        rw [hwin, hloc_zero]
      · change evalSeq β (φ (u m + u m)) = (2 : ℂ) ^ (m + 1)
        rw [← (hφ_conv (u m + u m) hadd_mem hadd_fin).2, evalSeq_add hum_fin hum_fin, hum_eval,
          pow_succ]; ring
  obtain ⟨σ, hσ_int, _, hσ_poly, _⟩ := exists_conjEval_of_mem_rootSet hβ_int hγ
  let M : ℝ := sSup ((fun a : ℂ ↦ ‖σ a‖) '' A)
  have hS_bdd : BddAbove ((fun a : ℂ ↦ ‖σ a‖) '' A) := (hA_fin.image _).bddAbove
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (le_csSup hS_bdd ⟨0, h0A, rfl⟩)
  have hσ_le : ∀ a ∈ A, ‖σ a‖ ≤ M := fun a ha ↦ le_csSup hS_bdd ⟨a, ha, rfl⟩
  have hbound : ∀ m : ℕ, (2 : ℝ) ^ m ≤ ((L₀ + m * (r + t) + 1 : ℕ) : ℝ) * M := fun m ↦ by
    obtain ⟨humA, hum0, hum_eval⟩ := hu_spec m
    have hmrt : m * (r + t) = m * r + m * t := Nat.mul_add m r t
    have hs : Function.support (u m) ⊆
        (Finset.Icc (-((m * t : ℕ) : ℤ)) ((L₀ + m * r : ℕ) : ℤ) : Set ℤ) := fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot; exact hj (hum0 j (by omega))
    have hshift : ∑ k ∈ Finset.range (L₀ + m * (r + t) + 1),
        u m ((k : ℤ) - (m * t : ℕ)) * β ^ k = ∑ k ∈ Finset.range (m * t + 1),
          (if k = m * t then ((2 ^ m : ℤ) : ℂ) else 0) * β ^ k := by
      rw [Finset.sum_eq_single (m * t) (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd
        (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
      simp only [↓reduceIte, Int.cast_pow, Int.cast_ofNat]
      rw [← hum_eval, evalSeq_eq_sum_of_finite_support hs, Finset.sum_mul]
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ) - (m * t : ℕ))
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hk; rw [hmrt] at this; push_cast; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          refine ⟨(j + (m * t : ℕ)).toNat, Finset.mem_range.mpr (by rw [hmrt]; omega), ?_⟩
          rw [Int.toNat_of_nonneg (by omega)]; ring)
        (fun k _ ↦ by
          rw [mul_assoc, ← zpow_natCast β (m * t), ← zpow_add₀ hβ0, sub_add_cancel, zpow_natCast])
    have hsumσ : (2 : ℂ) ^ m * γ ^ (m * t) = ∑ k ∈ Finset.range (L₀ + m * (r + t) + 1),
        σ (u m ((k : ℤ) - (m * t : ℕ))) * γ ^ k := by
      have h1 := hσ_poly (L₀ + m * (r + t)) (fun k ↦ u m ((k : ℤ) - (m * t : ℕ)))
        fun k _ ↦ hA_sub (humA _)
      have h2 := hσ_poly (m * t) (fun k ↦ if k = m * t then ((2 ^ m : ℤ) : ℂ) else 0)
        fun k _ ↦ by split_ifs; exacts [(Algebra.adjoin ℤ ({β} : Set ℂ)).intCast_mem _,
          (Algebra.adjoin ℤ ({β} : Set ℂ)).zero_mem]
      have hσ0 : σ 0 = 0 := by simpa using hσ_int 0
      rw [hshift, h2, Finset.sum_eq_single (m * t) (fun k _ hne ↦ by simp [hne, hσ0])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)] at h1
      simp only [↓reduceIte] at h1
      rw [hσ_int (2 ^ m), Int.cast_pow, Int.cast_two] at h1; exact h1
    calc (2 : ℝ) ^ m = ‖(2 : ℂ) ^ m * γ ^ (m * t)‖ := by simp [norm_pow, hγ1]
      _ = ‖∑ k ∈ Finset.range (L₀ + m * (r + t) + 1),
            σ (u m ((k : ℤ) - (m * t : ℕ))) * γ ^ k‖ := by rw [hsumσ]
      _ ≤ ∑ k ∈ Finset.range (L₀ + m * (r + t) + 1),
            ‖σ (u m ((k : ℤ) - (m * t : ℕ)))‖ * ‖γ‖ ^ k :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ _k ∈ Finset.range (L₀ + m * (r + t) + 1), M * 1 := Finset.sum_le_sum fun _ _ ↦ by
          rw [hγ1, one_pow]; exact mul_le_mul_of_nonneg_right (hσ_le _ (humA _)) zero_le_one
      _ = ((L₀ + m * (r + t) + 1 : ℕ) : ℝ) * M := by simp
  have hlin : ∀ m : ℕ, (m : ℝ) ≤ ((L₀ + (r + t) + 1 : ℕ) : ℝ) * M := fun m ↦ by
    have hquad : (m : ℝ) * (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast mul_succ_le_two_pow_succ m
    have hcast_le : ((L₀ + (m + 1) * (r + t) + 1 : ℕ) : ℝ) ≤
        (m + 1 : ℝ) * ((L₀ + (r + t) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : L₀ + (m + 1) * (r + t) + 1 ≤ (m + 1) * (L₀ + (r + t) + 1))
    have hmul : (m + 1 : ℝ) * (m : ℝ) ≤ (m + 1 : ℝ) * (((L₀ + (r + t) + 1 : ℕ) : ℝ) * M) := by
      calc (m + 1 : ℝ) * (m : ℝ) = (m : ℝ) * (m + 1 : ℝ) := mul_comm _ _
        _ ≤ (2 : ℝ) ^ (m + 1) := hquad
        _ ≤ ((L₀ + (m + 1) * (r + t) + 1 : ℕ) : ℝ) * M := hbound (m + 1)
        _ ≤ ((m + 1 : ℝ) * ((L₀ + (r + t) + 1 : ℕ) : ℝ)) * M :=
              mul_le_mul_of_nonneg_right hcast_le hM_nonneg
        _ = (m + 1 : ℝ) * (((L₀ + (r + t) + 1 : ℕ) : ℝ) * M) := mul_assoc ..
    exact le_of_mul_le_mul_left hmul (by positivity)
  let C : ℝ := ((L₀ + (r + t) + 1 : ℕ) : ℝ) * M
  have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hm₀ : ((⌈C⌉₊ + 1 : ℕ) : ℝ) ≤ C := hlin (⌈C⌉₊ + 1)
  rw [Nat.cast_add, Nat.cast_one] at hm₀; linarith

end ExtremalAndUnitCircleExclusion

section MinimalAlphabetSize

private lemma natCard_quotient_le_of_coversMod {β : ℂ} {A : Set ℂ} (hA_fin : A.Finite)
    (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (α : Algebra.adjoin ℤ ({β} : Set ℂ))
    (hcov : CoversMod (α : ℂ) (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A) :
    Nat.card (Algebra.adjoin ℤ ({β} : Set ℂ) ⧸ Ideal.span {α}) ≤ Nat.card A := by
  have : Finite A := hA_fin
  refine Nat.card_le_card_of_surjective
    (fun a : A ↦ Ideal.Quotient.mk (Ideal.span {α}) ⟨a.1, hA_sub a.2⟩) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, haA, y, hyR, hxy⟩ := hcov x.1 x.2
  refine ⟨⟨a, haA⟩, Ideal.Quotient.eq.mpr ?_⟩
  rw [Ideal.mem_span_singleton]
  exact ⟨-⟨y, hyR⟩, Subtype.ext (by push_cast; linear_combination -hxy)⟩

/-- If `β : ℂ` is an algebraic integer with `1 < ‖β‖`, `A` is a finite digit alphabet with
`A[β] = ℤ[β]`, and `(β, A)` allows parallel addition, then `β` is expanding and
`max |(minpoly ℤ β).eval 0| |(minpoly ℤ β).eval 1| ≤ Nat.card A`. -/
theorem isExpanding_and_natCard_ge_of_allowsParallelAddition {β : ℂ} (hβ_norm : 1 < ‖β‖)
    (hβ_int : IsIntegral ℤ β) {A : Set ℂ} (hA_fin : A.Finite)
    (hspan : polyRepSet β A = (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hpar : AllowsParallelAddition β A) :
    IsExpanding β ∧
      max ((minpoly ℤ β).eval 0).natAbs ((minpoly ℤ β).eval 1).natAbs ≤ Nat.card A := by
  classical
  have hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) :=
    fun a ha ↦ hspan ▸ ⟨0, fun _ ↦ a, fun _ _ ↦ ha, by simp⟩
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  let βs : Rℤ := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ_norm; linarith
  have hβ1 : β ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hβ_norm; linarith
  obtain ⟨_, _, _, _, h0A, _, _, _, _⟩ := exists_constMap_and_splice hpar
  have h1_poly : (1 : ℂ) ∈ polyRepSet β A := hspan ▸ Rℤ.one_mem
  have hexp : IsExpanding β := by
    refine ⟨hβ_int, fun γ hγ ↦ ?_⟩
    have hne1 := norm_ne_one_of_mem_rootSet_of_allowsParallelAddition hβ0 hβ_int hA_fin hA_sub
      h1_poly hpar hγ
    by_contra hnot
    have hlt1 : ‖γ‖ < 1 := lt_of_le_of_ne (not_lt.mp hnot) hne1
    obtain ⟨σ, hσ_int, _, hσ_poly, _⟩ := exists_conjEval_of_mem_rootSet hβ_int hγ
    let M : ℝ := sSup ((fun a : ℂ ↦ ‖σ a‖) '' A)
    have hS_bdd : BddAbove ((fun a : ℂ ↦ ‖σ a‖) '' A) := (hA_fin.image _).bddAbove
    have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (le_csSup hS_bdd ⟨0, h0A, rfl⟩)
    have hσ_le : ∀ a ∈ A, ‖σ a‖ ≤ M := fun a ha ↦ le_csSup hS_bdd ⟨a, ha, rfl⟩
    have h1_sub : 0 < 1 - ‖γ‖ := by linarith
    let n : ℕ := ⌈M / (1 - ‖γ‖)⌉₊ + 1
    have hn_gt : M < (n : ℝ) * (1 - ‖γ‖) := (div_lt_iff₀ h1_sub).mp
      (by dsimp [n]; push_cast; linarith [Nat.le_ceil (M / (1 - ‖γ‖))])
    obtain ⟨N, a, ha, hn_eq⟩ := (hspan ▸ Rℤ.natCast_mem n : (n : ℂ) ∈ polyRepSet β A)
    have hnσ : (n : ℂ) = ∑ i ∈ Finset.range (N + 1), σ (a i) * γ ^ i := by
      have h := hσ_poly N a fun i hi ↦ hA_sub (ha i hi)
      rwa [← hn_eq, show (n : ℂ) = ((n : ℤ) : ℂ) by simp, hσ_int n, Int.cast_natCast] at h
    have hn_le : (n : ℝ) ≤ M * ∑ i ∈ Finset.range (N + 1), ‖γ‖ ^ i := by
      calc (n : ℝ) = ‖(n : ℂ)‖ := by simp
        _ = ‖∑ i ∈ Finset.range (N + 1), σ (a i) * γ ^ i‖ := by rw [hnσ]
        _ ≤ ∑ i ∈ Finset.range (N + 1), ‖σ (a i)‖ * ‖γ‖ ^ i :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ i ∈ Finset.range (N + 1), M * ‖γ‖ ^ i := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right
              (hσ_le _ (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (by positivity)
        _ = M * ∑ i ∈ Finset.range (N + 1), ‖γ‖ ^ i := (Finset.mul_sum ..).symm
    have hsum_mul : (∑ i ∈ Finset.range (N + 1), ‖γ‖ ^ i) * (1 - ‖γ‖) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [pow_nonneg (norm_nonneg γ) (N + 1)]
    have hM_ge : (n : ℝ) * (1 - ‖γ‖) ≤ M :=
      (mul_le_mul_of_nonneg_right hn_le h1_sub.le).trans
        ((mul_assoc ..).trans_le ((mul_le_mul_of_nonneg_left hsum_mul hM_nonneg).trans_eq
          (mul_one M)))
    linarith
  obtain ⟨hcov0, hcov1⟩ := coversMod_beta_and_sub_one_of_allowsParallelAddition hspan hpar
  refine ⟨hexp, max_le ?_ ?_⟩
  · rw [← natCard_quotient_span_beta_eq hβ_int hβ0]
    exact natCard_quotient_le_of_coversMod hA_fin hA_sub βs hcov0
  · rw [← natCard_quotient_span_beta_sub_one_eq hβ_int hβ1]
    exact natCard_quotient_le_of_coversMod hA_fin hA_sub (βs - 1) (by simpa [βs] using hcov1)

/-- Strengthened minimal alphabet size bound under a positive real conjugate: if `β : ℂ` is an
algebraic integer with `1 < ‖β‖` having a positive real Galois conjugate, `A` is a finite digit
alphabet with `A[β] = ℤ[β]`, and `(β, A)` allows parallel addition, then
`max |(minpoly ℤ β).eval 0| (|(minpoly ℤ β).eval 1| + 2) ≤ Nat.card A`. -/
theorem natCard_ge_add_two_of_allowsParallelAddition_of_posRealConjugate {β : ℂ}
    (hβ_norm : 1 < ‖β‖) (hβ_int : IsIntegral ℤ β) {A : Set ℂ} (hA_fin : A.Finite)
    (hspan : polyRepSet β A = (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hpar : AllowsParallelAddition β A)
    (hpos : ∃ γ : ℝ, 0 < γ ∧ (γ : ℂ) ∈ (minpoly ℚ β).rootSet ℂ) :
    max ((minpoly ℤ β).eval 0).natAbs (((minpoly ℤ β).eval 1).natAbs + 2) ≤ Nat.card A := by
  classical
  have hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) :=
    fun a ha ↦ hspan ▸ ⟨0, fun _ ↦ a, fun _ _ ↦ ha, by simp⟩
  obtain ⟨hexp, hmax0⟩ :=
    isExpanding_and_natCard_ge_of_allowsParallelAddition hβ_norm hβ_int hA_fin hspan hpar
  refine max_le ((le_max_left _ _).trans hmax0) ?_
  have hβ0 : β ≠ 0 := hexp.ne_zero
  have hβ1 : β ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hβ_norm; linarith
  obtain ⟨γ, hγ_pos, hγ_root⟩ := hpos
  have hγ_gt1 : 1 < γ := by
    have hnorm := hexp.one_lt_norm hγ_root
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ_pos] at hnorm
  obtain ⟨σ, hσ_int, hσ_add, hσ_poly, hσ_splice⟩ := exists_conjEval_of_mem_rootSet hβ_int hγ_root
  let v : ℂ → ℝ := fun x ↦ (σ x).re
  obtain ⟨r, t, f, c_mid, h0A, hf_mem, hcmid_mem, hmod1, hsplice0⟩ :=
    exists_constMap_and_splice hpar
  have hv_splice := real_splice_of_conjEval (hσ_splice hA_sub hf_mem hcmid_mem (hsplice0 hβ0))
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  let βs : Rℤ := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let A_fin : Finset ℂ := hA_fin.toFinset
  have hmem_Afin : ∀ x, x ∈ A_fin ↔ x ∈ A := fun x ↦ Set.Finite.mem_toFinset hA_fin
  obtain ⟨amax, hamax_fin, hamax_le⟩ := Finset.exists_max_image A_fin v ⟨0, (hmem_Afin 0).mpr h0A⟩
  obtain ⟨amin, hamin_fin, hamin_ge⟩ := Finset.exists_min_image A_fin v ⟨0, (hmem_Afin 0).mpr h0A⟩
  have hamaxA : amax ∈ A := (hmem_Afin amax).mp hamax_fin
  have haminA : amin ∈ A := (hmem_Afin amin).mp hamin_fin
  have hle_max : ∀ a ∈ A, v a ≤ v amax := fun a ha ↦ hamax_le a ((hmem_Afin a).mpr ha)
  have hge_min : ∀ a ∈ A, v amin ≤ v a := fun a ha ↦ hamin_ge a ((hmem_Afin a).mpr ha)
  have hv_poly : ∀ (k : ℤ) (N : ℕ) (a : ℕ → ℂ), (∀ i ≤ N, a i ∈ A) →
      (k : ℂ) = ∑ i ∈ Finset.range (N + 1), a i * β ^ i →
      (k : ℝ) = ∑ i ∈ Finset.range (N + 1), v (a i) * γ ^ i := fun k N a ha hk ↦ by
    have h := congrArg Complex.re (hσ_poly N a fun i hi ↦ hA_sub (ha i hi))
    rw [← hk, hσ_int k] at h
    dsimp only [v]
    simpa only [← Complex.ofReal_pow, Complex.intCast_re, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h
  have hMmax_pos : 0 < v amax := by
    have h1_mem : (1 : ℂ) ∈ polyRepSet β A := by rw [hspan]; exact Rℤ.one_mem
    obtain ⟨N, a, ha, h1_eq⟩ := h1_mem
    have h1v := hv_poly 1 N a ha (by simpa using h1_eq)
    have h1_le : (1 : ℝ) ≤ v amax * ∑ i ∈ Finset.range (N + 1), γ ^ i := by
      rw [Int.cast_one] at h1v; rw [h1v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (hle_max _ (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (pow_nonneg hγ_pos.le i)
    have hsum_pos : 0 < ∑ i ∈ Finset.range (N + 1), γ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hγ_pos i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    by_contra hnot; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnot) hsum_pos.le]
  have hMmin_neg : v amin < 0 := by
    have hm1_mem : (-1 : ℂ) ∈ polyRepSet β A := by rw [hspan]; exact Rℤ.neg_mem Rℤ.one_mem
    obtain ⟨N, a, ha, hm1_eq⟩ := hm1_mem
    have hm1v := hv_poly (-1) N a ha (by simpa using hm1_eq)
    have hm1_ge : v amin * ∑ i ∈ Finset.range (N + 1), γ ^ i ≤ (-1 : ℝ) := by
      rw [Int.cast_neg, Int.cast_one] at hm1v; rw [hm1v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (hge_min _ (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (pow_nonneg hγ_pos.le i)
    have hsum_pos : 0 < ∑ i ∈ Finset.range (N + 1), γ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hγ_pos i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    by_contra hnot; linarith [mul_nonneg (not_lt.mp hnot) hsum_pos.le]
  have hamax_AA : amax ∈ A + A := by simpa using Set.add_mem_add hamaxA h0A
  have hamin_AA : amin ∈ A + A := by simpa using Set.add_mem_add haminA h0A
  have h2max_AA : amax + amax ∈ A + A := Set.add_mem_add hamaxA hamaxA
  have h2min_AA : amin + amin ∈ A + A := Set.add_mem_add haminA haminA
  have hv_2max : v (amax + amax) = v amax + v amax :=
    by dsimp [v]; rw [hσ_add _ (hA_sub hamaxA) _ (hA_sub hamaxA), Complex.add_re]
  have hv_2min : v (amin + amin) = v amin + v amin :=
    by dsimp [v]; rw [hσ_add _ (hA_sub haminA) _ (hA_sub haminA), Complex.add_re]
  have hfamax_lt : v (f amax) < v amax := lt_of_le_of_ne (hle_max _ (hf_mem amax hamax_AA))
    fun heq ↦ by
      have hbnd := le_of_eval_const_eq_max (v := v) hf_mem hcmid_mem hγ_pos hγ_gt1.ne' hv_splice
        hle_max hamax_AA h2max_AA heq
      linarith
  have hfamax_gt : v amin < v (f amax) := lt_of_le_of_ne (hge_min _ (hf_mem amax hamax_AA))
    fun heq ↦ by
      have hbnd := ge_of_eval_const_eq_min (v := v) hf_mem hcmid_mem hγ_pos hγ_gt1.ne' hv_splice
        hge_min hamax_AA h2min_AA heq.symm
      linarith
  have hfamin_lt : v (f amin) < v amax := lt_of_le_of_ne (hle_max _ (hf_mem amin hamin_AA))
    fun heq ↦ by
      have hbnd := le_of_eval_const_eq_max (v := v) hf_mem hcmid_mem hγ_pos hγ_gt1.ne' hv_splice
        hle_max hamin_AA h2max_AA heq
      linarith
  have hfamin_gt : v amin < v (f amin) := lt_of_le_of_ne (hge_min _ (hf_mem amin hamin_AA))
    fun heq ↦ by
      have hbnd := ge_of_eval_const_eq_min (v := v) hf_mem hcmid_mem hγ_pos hγ_gt1.ne' hv_splice
        hge_min hamin_AA h2min_AA heq.symm
      linarith
  let Q₁ := Rℤ ⧸ Ideal.span {βs - 1}
  have : Finite Q₁ := finite_quotient_span_beta_sub_one hβ_int hβ1
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  let π := Ideal.Quotient.mk (Ideal.span {βs - 1})
  let g : ℂ → Q₁ := fun x ↦ if hx : x ∈ Rℤ then π ⟨x, hx⟩ else 0
  have hg_eq : ∀ x (hx : x ∈ Rℤ), g x = π ⟨x, hx⟩ := fun x hx ↦ by dsimp only [g]; split_ifs; rfl
  have hg_mod : ∀ x y (hx : x ∈ Rℤ) (hy : y ∈ Rℤ) (q : ℂ) (hq : q ∈ Rℤ),
      x = y + (β - 1) * q → g x = g y := fun x y hx hy q hq hxy ↦ by
    rw [hg_eq x hx, hg_eq y hy]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨⟨q, hq⟩, Subtype.ext (by push_cast [βs]; linear_combination hxy)⟩)
  obtain ⟨_, hcov1⟩ := coversMod_beta_and_sub_one_of_allowsParallelAddition hspan hpar
  have hg_surj : ∀ q : Q₁, ∃ a ∈ A_fin, g a = q := fun q ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, haA, y, hyR, hxy⟩ := hcov1 x.1 x.2
    exact ⟨a, (hmem_Afin a).mpr haA,
      (hg_mod x.1 a x.2 (hA_sub haA) y hyR hxy).symm.trans (hg_eq x.1 x.2)⟩
  have hπ_max : g amax = g (f amax) := by
    obtain ⟨q, hqR, hq⟩ := hmod1 hA_sub amax hamax_AA
    exact hg_mod amax (f amax) (hA_sub hamaxA) (hA_sub (hf_mem amax hamax_AA)) q hqR hq
  have hπ_min : g amin = g (f amin) := by
    obtain ⟨q, hqR, hq⟩ := hmod1 hA_sub amin hamin_AA
    exact hg_mod amin (f amin) (hA_sub haminA) (hA_sub (hf_mem amin hamin_AA)) q hqR hq
  have herase : ∀ u w, u ∈ A_fin → w ∈ A_fin → w ≠ u →
      (∀ a ∈ ({u, w} : Set ℂ), ∃ b ∈ A_fin, b ≠ u ∧ b ≠ w ∧ g b = g a) →
      Fintype.card Q₁ + 2 ≤ A_fin.card := fun u w hu hw hwu hrep ↦ by
    let S' := (A_fin.erase u).erase w
    have hcardS' : S'.card + 2 = A_fin.card := by
      have h1 := Finset.card_erase_add_one hu
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hwu, hw⟩)
      dsimp [S'] at h2 ⊢; omega
    have hsub : (Finset.univ : Finset Q₁) ⊆ S'.image g := fun q _ ↦ by
      obtain ⟨a, ha_in, rfl⟩ := hg_surj q
      by_cases ha1 : a = u
      · obtain ⟨b, hb_in, hbu, hbw, hbg⟩ := hrep a (by simp [ha1])
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbw,
          Finset.mem_erase.mpr ⟨hbu, hb_in⟩⟩, hbg⟩
      · by_cases ha2 : a = w
        · obtain ⟨b, hb_in, hbu, hbw, hbg⟩ := hrep a (by simp [ha2])
          exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbw,
            Finset.mem_erase.mpr ⟨hbu, hb_in⟩⟩, hbg⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha2,
            Finset.mem_erase.mpr ⟨ha1, ha_in⟩⟩, rfl⟩
    have hle : Fintype.card Q₁ ≤ S'.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  rw [← Nat.card_eq_fintype_card.symm.trans (natCard_quotient_span_beta_sub_one_eq hβ_int hβ1),
    (Nat.card_coe_set_eq A).trans (Set.ncard_eq_toFinset_card A hA_fin)]
  by_cases hsame : g amax = g amin
  · refine herase amax (f amax) hamax_fin ((hmem_Afin _).mpr (hf_mem amax hamax_AA))
      (fun h ↦ hfamax_lt.ne (congrArg v h)) fun a ha ↦ ⟨amin, hamin_fin,
        fun h ↦ (hMmin_neg.trans hMmax_pos).ne (congrArg v h),
        fun h ↦ hfamax_gt.ne (congrArg v h), ?_⟩
    rcases ha with rfl | rfl <;> simp [hsame, ← hπ_max]
  · refine herase (f amax) (f amin) ((hmem_Afin _).mpr (hf_mem amax hamax_AA))
      ((hmem_Afin _).mpr (hf_mem amin hamin_AA))
      (fun h ↦ hsame (by rw [hπ_max, hπ_min, h])) fun a ha ↦ ?_
    rcases ha with rfl | rfl
    · exact ⟨amax, hamax_fin, fun h ↦ hfamax_lt.ne (congrArg v h.symm),
        fun h ↦ hfamin_lt.ne (congrArg v h.symm), hπ_max⟩
    · exact ⟨amin, hamin_fin, fun h ↦ hfamax_gt.ne (congrArg v h),
        fun h ↦ hfamin_gt.ne (congrArg v h), hπ_min⟩

end MinimalAlphabetSize

section ConsecutiveIntAlphabets

private lemma dvd_of_sub_eq_beta_sub_one_mul {β : ℂ} (hβ_int : IsIntegral ℤ β) (hβ1 : β ≠ 1)
    {z : ℤ} {q : ℂ} (hqR : q ∈ Algebra.adjoin ℤ ({β} : Set ℂ))
    (hz : (z : ℂ) = (β - 1) * q) : (((minpoly ℤ β).eval 1).natAbs : ℤ) ∣ z := by
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  let βs : Rℤ := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let Q₁ := Rℤ ⧸ Ideal.span {βs - 1}
  let π := Ideal.Quotient.mk (Ideal.span {βs - 1})
  have hπβ : π βs = 1 := by
    have h0 : π (βs - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rwa [map_sub, map_one, sub_eq_zero] at h0
  have hsurj : Function.Surjective (Int.castRingHom Q₁) := fun u ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval ℤ β x.2
    have hx : x = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : Rℤ) * βs ^ i := by
      apply Subtype.ext; rw [← hp, Polynomial.aeval_eq_sum_range]; push_cast [βs]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, ?_⟩
    change ((∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i : ℤ) : Q₁) = π x
    rw [hx, map_sum]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_mul, map_intCast, map_pow, hπβ, one_pow, mul_one]
  have : Finite Q₁ := finite_quotient_span_beta_sub_one hβ_int hβ1
  let p := ringChar Q₁
  let ϕ : ZMod p →+* Q₁ := ZMod.castHom (dvd_rfl : p ∣ ringChar Q₁) Q₁
  have hbij : Function.Bijective ϕ := by
    refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x - y)
      have hkQ : (k : Q₁) = 0 := by
        have := congrArg ϕ hk; rwa [map_intCast, map_sub, hxy, sub_self] at this
      have hkZ : (k : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr ((CharP.intCast_eq_zero_iff Q₁ p k).mp hkQ)
      exact sub_eq_zero.mp (hk.symm.trans hkZ)
    · obtain ⟨k, rfl⟩ := hsurj u; exact ⟨(k : ZMod p), by simp [ϕ]⟩
  have hp_eq : p = ((minpoly ℤ β).eval 1).natAbs :=
    (Nat.card_zmod p).symm.trans ((Nat.card_congr (Equiv.ofBijective ϕ hbij)).trans
      (natCard_quotient_span_beta_sub_one_eq hβ_int hβ1))
  have hzQ : (z : Q₁) = 0 := by
    have hzR : (z : Rℤ) = (βs - 1) * ⟨q, hqR⟩ := Subtype.ext (by push_cast [βs]; exact hz)
    change π (z : Rℤ) = 0; rw [hzR, map_mul, map_sub, map_one, hπβ, sub_self, zero_mul]
  rw [← hp_eq]; exact (CharP.intCast_eq_zero_iff Q₁ p z).mp hzQ

private lemma natCard_intIcc_image (m M : ℤ) :
    Nat.card (((↑) : ℤ → ℂ) '' Set.Icc m M) = (M + 1 - m).toNat := by
  classical
  let S : Finset ℂ := (Finset.Icc m M).image ((↑) : ℤ → ℂ)
  have hS : (((↑) : ℤ → ℂ) '' Set.Icc m M) = (S : Set ℂ) := by ext x; simp [S]
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact (Finset.card_image_of_injective _ Int.cast_injective).trans (Int.card_Icc m M)

/-- If `β : ℂ` is an algebraic integer with `1 < ‖β‖`, `A = {m, ..., M}` is an alphabet of
consecutive integers containing `0` and `1`, and `(β, A)` allows parallel addition, then
`|(minpoly ℤ β).eval 1| ≤ Nat.card A`. -/
theorem natCard_intIcc_ge_of_allowsParallelAddition {β : ℂ} (hβ_norm : 1 < ‖β‖)
    (hβ_int : IsIntegral ℤ β) {m M : ℤ}
    (h0 : (0 : ℂ) ∈ ((↑) : ℤ → ℂ) '' Set.Icc m M)
    (h1 : (1 : ℂ) ∈ ((↑) : ℤ → ℂ) '' Set.Icc m M)
    (hpar : AllowsParallelAddition β (((↑) : ℤ → ℂ) '' Set.Icc m M)) :
    ((minpoly ℤ β).eval 1).natAbs ≤ Nat.card (((↑) : ℤ → ℂ) '' Set.Icc m M) := by
  let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc m M
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  have hβ1 : β ≠ 1 := fun h ↦ by rw [h, norm_one] at hβ_norm; linarith
  have ⟨z0, hz0_mem, hz0_eq⟩ := h0; have ⟨z1, hz1_mem, hz1_eq⟩ := h1
  rw [Int.cast_eq_zero.mp hz0_eq, Set.mem_Icc] at hz0_mem
  rw [Int.cast_eq_one.mp hz1_eq, Set.mem_Icc] at hz1_mem
  have hA_sub : A ⊆ (Rℤ : Set ℂ) := by rintro _ ⟨k, _, rfl⟩; exact Rℤ.intCast_mem k
  obtain ⟨_, _, f, _, _, hf_mem, _, hmod1, _⟩ := exists_constMap_and_splice hpar
  have hMA : (M : ℂ) ∈ A := ⟨M, Set.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hb_AA : ((M + 1 : ℤ) : ℂ) ∈ A + A := ⟨(M : ℂ), hMA, (1 : ℂ), h1, by push_cast; ring⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := hf_mem _ hb_AA; rw [Set.mem_Icc] at ha_mem
  obtain ⟨q, hqR, hq⟩ := hmod1 hA_sub _ hb_AA
  have hdvd := dvd_of_sub_eq_beta_sub_one_mul hβ_int hβ1 (z := M + 1 - a) hqR
    (by rw [Int.cast_sub]; linear_combination hq - ha_eq)
  have hle_int : (((minpoly ℤ β).eval 1).natAbs : ℤ) ≤ M + 1 - a := Int.le_of_dvd (by omega) hdvd
  rw [natCard_intIcc_image]; omega

/-- Strengthened lower bound for consecutive integer alphabets under a positive real conjugate: if
`β : ℂ` is an algebraic integer with `1 < ‖β‖` having a positive real Galois conjugate,
`A = {m, ..., M}` contains `0` and `1`, and `(β, A)` allows parallel addition, then
`|(minpoly ℤ β).eval 1| + 2 ≤ Nat.card A`. -/
theorem natCard_intIcc_ge_add_two_of_allowsParallelAddition_of_posRealConjugate {β : ℂ}
    (hβ_norm : 1 < ‖β‖) (hβ_int : IsIntegral ℤ β) {m M : ℤ}
    (h0 : (0 : ℂ) ∈ ((↑) : ℤ → ℂ) '' Set.Icc m M)
    (h1 : (1 : ℂ) ∈ ((↑) : ℤ → ℂ) '' Set.Icc m M)
    (hpar : AllowsParallelAddition β (((↑) : ℤ → ℂ) '' Set.Icc m M))
    (hpos : ∃ γ : ℝ, 0 < γ ∧ (γ : ℂ) ∈ (minpoly ℚ β).rootSet ℂ) :
    ((minpoly ℤ β).eval 1).natAbs + 2 ≤ Nat.card (((↑) : ℤ → ℂ) '' Set.Icc m M) := by
  let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc m M
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  have hβ0 : β ≠ 0 := fun h ↦ by rw [h, norm_zero] at hβ_norm; linarith
  have hβ1 : β ≠ 1 := fun h ↦ by rw [h, norm_one] at hβ_norm; linarith
  have ⟨z0, hz0_mem, hz0_eq⟩ := h0; have ⟨z1, hz1_mem, hz1_eq⟩ := h1
  rw [Int.cast_eq_zero.mp hz0_eq, Set.mem_Icc] at hz0_mem
  rw [Int.cast_eq_one.mp hz1_eq, Set.mem_Icc] at hz1_mem
  have hA_fin : A.Finite := (Set.finite_Icc m M).image _
  have hA_sub : A ⊆ (Rℤ : Set ℂ) := by rintro _ ⟨k, _, rfl⟩; exact Rℤ.intCast_mem k
  have h1_poly : (1 : ℂ) ∈ polyRepSet β A := ⟨0, fun _ ↦ 1, fun _ _ ↦ h1, by simp⟩
  obtain ⟨γ, hγ_pos, hγ_root⟩ := hpos
  have hγ_ne1 : γ ≠ 1 := fun h ↦
    norm_ne_one_of_mem_rootSet_of_allowsParallelAddition hβ0 hβ_int hA_fin hA_sub h1_poly
      hpar hγ_root (by simp [h])
  obtain ⟨σ, hσ_int, _, _, hσ_splice⟩ := exists_conjEval_of_mem_rootSet hβ_int hγ_root
  let v : ℂ → ℝ := fun x ↦ (σ x).re
  have hv_int : ∀ k : ℤ, v (k : ℂ) = (k : ℝ) := fun k ↦ by
    dsimp [v]; rw [hσ_int k, Complex.intCast_re]
  obtain ⟨r, t, f, c_mid, _, hf_mem, hcmid_mem, hmod1, hsplice0⟩ :=
    exists_constMap_and_splice hpar
  have hv_splice := real_splice_of_conjEval (hσ_splice hA_sub hf_mem hcmid_mem (hsplice0 hβ0))
  have hle_max : ∀ x ∈ A, v x ≤ (M : ℝ) := by
    rintro _ ⟨k, hk, rfl⟩; rw [Set.mem_Icc] at hk; rw [hv_int k]; exact_mod_cast hk.2
  have hge_min : ∀ x ∈ A, (m : ℝ) ≤ v x := by
    rintro _ ⟨k, hk, rfl⟩; rw [Set.mem_Icc] at hk; rw [hv_int k]; exact_mod_cast hk.1
  have hMA : (M : ℂ) ∈ A := ⟨M, Set.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hmA : (m : ℂ) ∈ A := ⟨m, Set.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hb_AA : (M : ℂ) ∈ A + A := by simpa using Set.add_mem_add hMA h0
  have h2M_AA : ((2 * M : ℤ) : ℂ) ∈ A + A := ⟨(M : ℂ), hMA, (M : ℂ), hMA, by push_cast; ring⟩
  have h2m_AA : ((2 * m : ℤ) : ℂ) ∈ A + A := ⟨(m : ℂ), hmA, (m : ℂ), hmA, by push_cast; ring⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := hf_mem (M : ℂ) hb_AA; rw [Set.mem_Icc] at ha_mem
  have ha_ne_M : a ≠ M := fun h ↦ by
    have hle := le_of_eval_const_eq_max (v := v) hf_mem hcmid_mem hγ_pos hγ_ne1 hv_splice hle_max
      hb_AA h2M_AA (by rw [← ha_eq, h, hv_int M])
    rw [hv_int (2 * M), hv_int M] at hle
    have : 2 * M ≤ M := by exact_mod_cast hle
    omega
  have ha_ne_m : a ≠ m := fun h ↦ by
    have hge := ge_of_eval_const_eq_min (v := v) hf_mem hcmid_mem hγ_pos hγ_ne1 hv_splice hge_min
      hb_AA h2m_AA (by rw [← ha_eq, h, hv_int m])
    rw [hv_int (2 * m), hv_int M] at hge
    have : M ≤ 2 * m := by exact_mod_cast hge
    omega
  obtain ⟨q, hqR, hq⟩ := hmod1 hA_sub (M : ℂ) hb_AA
  have hdvd := dvd_of_sub_eq_beta_sub_one_mul hβ_int hβ1 (z := M - a) hqR
    (by rw [Int.cast_sub]; linear_combination hq - ha_eq)
  have hle_int : (((minpoly ℤ β).eval 1).natAbs : ℤ) ≤ M - a := Int.le_of_dvd (by omega) hdvd
  rw [natCard_intIcc_image]; omega

end ConsecutiveIntAlphabets

end Papers.arxiv_1801_01062

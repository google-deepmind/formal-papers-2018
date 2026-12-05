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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Field

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.NormalizedTrace

/-!
# Numeration Systems, Local Conversions, and Weight Functions for Parallel Addition

Foundational definitions and structural bridges on complex numeration systems
$(\beta, \mathcal{A})$, $k$-block alphabets, expanding bases, congruence covering, $p$-local
functions, digit conversions, step conversions, weight coefficients sets, and weight functions from
Jan Legerský and Milena Svobodová, *Construction of Algorithms for Parallel Addition*
(`arXiv:1801.01062v2`, Sections 2–4).

## Main declarations

- **Numeration sets, $k$-blocks, expanding bases, and covering**: `finRepSet`, `polyRepSet`,
  `polyRepSet_int_eq_adjoin`, `polyRepSet_subset_finRepSet`, `kBlockAlphabet`, `kBlockAlphabet_one`,
  `kBlockAlphabet_finite`, `finRepSet_kBlockAlphabet_eq`, `IsExpanding`, `IsExpanding.pow`,
  `CoversMod`.
- **Local functions, digit conversions, and step conversions**: `IsLocalWith`, `IsPLocal`,
  `evalSeq`, `IsDigitSetConversion`, `isLocalWith_zero_Window`, `IsParallelConversion`,
  `AllowsParallelAddition`, `AllowsParallelAdditionZeroAnticipation`,
  `AllowsKBlockParallelAddition`, `allowsKBlockParallelAddition_one_iff`,
  `allowsParallelAddition_of_step_conversion`,
  `allowsParallelAdditionZeroAnticipation_of_step_conversion`, `allowsParallelAddition_intIcc`,
  `allowsParallelAddition_natIic`.
- **Weight coefficients sets and weight functions**: `IsWeightCoeffSet`, `IsWeightFunction`,
  `localConversionOfWeight`, `isLocalWith_localConversionOfWeight`,
  `isDigitSetConversion_localConversionOfWeight`, `isParallelConversion_localConversionOfWeight`,
  `allowsParallelAdditionZeroAnticipation_of_weightFunction`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 2.1 (Definitions 2.1–2.2)**: `IsLocalWith`, `IsPLocal`, `evalSeq`,
  `IsDigitSetConversion`, `isLocalWith_zero_Window`, `IsParallelConversion`,
  `AllowsParallelAddition`, `AllowsParallelAdditionZeroAnticipation`.
- **Section 2.3**: `kBlockAlphabet`, `finRepSet_kBlockAlphabet_eq`,
  `AllowsKBlockParallelAddition`, `allowsKBlockParallelAddition_one_iff`.
- **Section 2.4**: `finRepSet`, `polyRepSet`, `polyRepSet_int_eq_adjoin`, `IsExpanding`,
  `CoversMod`.
- **Section 3 (Remark 3.1)**: `allowsParallelAddition_of_step_conversion`,
  `allowsParallelAdditionZeroAnticipation_of_step_conversion`, `allowsParallelAddition_intIcc`,
  `allowsParallelAddition_natIic`.
- **Section 4 (Definitions 4.1–4.2, Eqs. (4) and (9))**: `IsWeightCoeffSet`, `IsWeightFunction`,
  `localConversionOfWeight`, `isLocalWith_localConversionOfWeight`,
  `isDigitSetConversion_localConversionOfWeight`, `isParallelConversion_localConversionOfWeight`,
  `allowsParallelAdditionZeroAnticipation_of_weightFunction`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open scoped Pointwise

/-- Complex numbers admitting a finite representation in base `β` with digits in `A`. -/
def finRepSet (β : ℂ) (A : Set ℂ) : Set ℂ :=
  {x | ∃ (R L : ℤ) (w : ℤ → ℂ),
    (∀ j ∈ Finset.Icc R L, w j ∈ A) ∧ x = ∑ j ∈ Finset.Icc R L, w j * β ^ j}
theorem finRepSet_def (β : ℂ) (A : Set ℂ) : finRepSet β A = {x | ∃ (R L : ℤ) (w : ℤ → ℂ),
    (∀ j ∈ Finset.Icc R L, w j ∈ A) ∧ x = ∑ j ∈ Finset.Icc R L, w j * β ^ j} := rfl
@[simp, grind =] theorem mem_finRepSet_iff {β : ℂ} {A : Set ℂ} {x : ℂ} :
    x ∈ finRepSet β A ↔ ∃ (R L : ℤ) (w : ℤ → ℂ),
      (∀ j ∈ Finset.Icc R L, w j ∈ A) ∧ x = ∑ j ∈ Finset.Icc R L, w j * β ^ j := Iff.rfl
/-- Zero always belongs to `finRepSet β A` via an empty index interval. -/
theorem zero_mem_finRepSet (β : ℂ) (A : Set ℂ) : (0 : ℂ) ∈ finRepSet β A :=
  ⟨1, 0, fun _ ↦ 0, fun _ hj ↦ by simp at hj, by simp⟩
/-- Every digit in `A` belongs to `finRepSet β A` at index `0`. -/
theorem subset_finRepSet (β : ℂ) (A : Set ℂ) : A ⊆ finRepSet β A :=
  fun a ha ↦ ⟨0, 0, fun _ ↦ a, fun _ _ ↦ ha, by simp⟩
/-- For `0 ∈ A`, `finRepSet β A` coincides with finitely supported `A`-valued sequences via `∑'`. -/
theorem mem_finRepSet_iff_exists_finite_support {β : ℂ} {A : Set ℂ} (h0 : (0 : ℂ) ∈ A) {x : ℂ} :
    x ∈ finRepSet β A ↔
      ∃ w : ℤ → ℂ, (∀ j, w j ∈ A) ∧ (Function.support w).Finite ∧ x = ∑' j : ℤ, w j * β ^ j := by
  classical
  constructor
  · rintro ⟨R, L, w, hw, rfl⟩
    let w' : ℤ → ℂ := fun j ↦ if j ∈ Finset.Icc R L then w j else 0
    refine ⟨w', fun j ↦ by dsimp only [w']; split_ifs with hj; exacts [hw j hj, h0],
      (Finset.Icc R L).finite_toSet.subset fun j hj ↦ ?_, ?_⟩
    · simp only [Function.mem_support, ne_eq, w'] at hj
      split_ifs at hj with h; exacts [h, (hj rfl).elim]
    · rw [tsum_eq_sum (s := Finset.Icc R L) fun j hj ↦ by dsimp only [w']; split_ifs; simp]
      exact Finset.sum_congr rfl fun j hj ↦ by dsimp only [w']; split_ifs; rfl
  · rintro ⟨w, hw, hsupp, rfl⟩
    let s := hsupp.toFinset
    by_cases hs : s.Nonempty
    · refine ⟨s.min' hs, s.max' hs, w, fun j _ ↦ hw j, tsum_eq_sum fun j hj ↦ ?_⟩
      have hjw : w j = 0 := by
        by_contra hne
        have hjs : j ∈ s := (Set.Finite.mem_toFinset hsupp).mpr hne
        exact hj (Finset.mem_Icc.mpr ⟨s.min'_le j hjs, s.le_max' j hjs⟩)
      simp [hjw]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨1, 0, w, fun _ hj ↦ by simp at hj, ?_⟩
      have hw0 : ∀ j : ℤ, w j = 0 := fun j ↦ by
        by_contra hne
        have hjs : j ∈ s := (Set.Finite.mem_toFinset hsupp).mpr hne
        simp [hs] at hjs
      simp [hw0]

/-- Nonnegative-degree polynomial combinations `A[β]` in base `β` with digits in `A`. -/
def polyRepSet (β : ℂ) (A : Set ℂ) : Set ℂ :=
  {x | ∃ (N : ℕ) (a : ℕ → ℂ), (∀ i ≤ N, a i ∈ A) ∧ x = ∑ i ∈ Finset.range (N + 1), a i * β ^ i}
theorem polyRepSet_def (β : ℂ) (A : Set ℂ) : polyRepSet β A = {x | ∃ (N : ℕ) (a : ℕ → ℂ),
    (∀ i ≤ N, a i ∈ A) ∧ x = ∑ i ∈ Finset.range (N + 1), a i * β ^ i} := rfl
@[simp, grind =] theorem mem_polyRepSet_iff {β : ℂ} {A : Set ℂ} {x : ℂ} :
    x ∈ polyRepSet β A ↔ ∃ (N : ℕ) (a : ℕ → ℂ),
      (∀ i ≤ N, a i ∈ A) ∧ x = ∑ i ∈ Finset.range (N + 1), a i * β ^ i := Iff.rfl
/-- `ℤ[β]` realized via `polyRepSet` coincides with the subring `Algebra.adjoin ℤ {β}` in `ℂ`. -/
theorem polyRepSet_int_eq_adjoin (β : ℂ) :
    polyRepSet β (Set.range ((↑) : ℤ → ℂ)) = (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) := by
  ext x; constructor
  · rintro ⟨N, a, ha, rfl⟩
    refine Subalgebra.sum_mem _ fun i hi ↦ Subalgebra.mul_mem _ ?_
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) i)
    obtain ⟨z, hz⟩ := ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [← hz]; exact Subalgebra.intCast_mem _ z
  · intro hx
    obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval ℤ β hx
    refine ⟨p.natDegree, fun i ↦ (p.coeff i : ℂ), fun i _ ↦ ⟨p.coeff i, rfl⟩, ?_⟩
    rw [Polynomial.aeval_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Every polynomial combination in `polyRepSet β A` lies in `finRepSet β A`. -/
theorem polyRepSet_subset_finRepSet (β : ℂ) (A : Set ℂ) : polyRepSet β A ⊆ finRepSet β A := by
  classical
  rintro x ⟨N, a, ha, rfl⟩
  refine ⟨0, N, fun j ↦ if 0 ≤ j then a j.toNat else 0,
    fun j hj ↦ by rw [Finset.mem_Icc] at hj; simpa [hj.1] using ha j.toNat (by omega),
    Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ℤ))
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg i, by
        have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact
        ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj.1⟩)
      (fun i _ ↦ by simp [zpow_natCast])⟩

/-- The `k`-block alphabet of length-`k` digit combinations `∑_{j=0}^{k-1} a_j β^j` (`a_j ∈ A`). -/
def kBlockAlphabet (β : ℂ) (A : Set ℂ) (k : ℕ) : Set ℂ :=
  {x | ∃ a : ℕ → ℂ, (∀ j < k, a j ∈ A) ∧ x = ∑ j ∈ Finset.range k, a j * β ^ j}
theorem kBlockAlphabet_def (β : ℂ) (A : Set ℂ) (k : ℕ) : kBlockAlphabet β A k =
    {x | ∃ a : ℕ → ℂ, (∀ j < k, a j ∈ A) ∧ x = ∑ j ∈ Finset.range k, a j * β ^ j} := rfl
@[simp, grind =] theorem mem_kBlockAlphabet_iff {β : ℂ} {A : Set ℂ} {k : ℕ} {x : ℂ} :
    x ∈ kBlockAlphabet β A k ↔
      ∃ a : ℕ → ℂ, (∀ j < k, a j ∈ A) ∧ x = ∑ j ∈ Finset.range k, a j * β ^ j := Iff.rfl
/-- If `0 ∈ A`, then `0` belongs to the `k`-block alphabet for every `k`. -/
theorem zero_mem_kBlockAlphabet {β : ℂ} {A : Set ℂ} (h0 : (0 : ℂ) ∈ A) (k : ℕ) :
    (0 : ℂ) ∈ kBlockAlphabet β A k := ⟨fun _ ↦ 0, fun _ _ ↦ h0, by simp⟩
/-- The `1`-block alphabet coincides with the original alphabet `A`. -/
theorem kBlockAlphabet_one (β : ℂ) (A : Set ℂ) : kBlockAlphabet β A 1 = A := by
  ext x
  exact ⟨fun ⟨a, ha, hx⟩ ↦ by simpa [hx] using ha 0 Nat.zero_lt_one,
    fun hx ↦ ⟨fun _ ↦ x, fun _ _ ↦ hx, by simp⟩⟩
/-- If `A` is finite, then the `k`-block alphabet `kBlockAlphabet β A k` is finite. -/
theorem kBlockAlphabet_finite {A : Set ℂ} (hA : A.Finite) (β : ℂ) (k : ℕ) :
    (kBlockAlphabet β A k).Finite := by
  classical
  refine ((Set.Finite.pi fun _ : Fin k ↦ hA).image
    fun f : Fin k → ℂ ↦ ∑ j : Fin k, f j * β ^ j.1).subset fun x ⟨a, ha, hx⟩ ↦
      ⟨fun j ↦ a j.1, fun j _ ↦ ha j.1 j.2,
        (Fin.sum_univ_eq_sum_range (fun j ↦ a j * β ^ j) k).trans hx.symm⟩

private lemma tsum_zpow_eq_sum {β : ℂ} {w : ℤ → ℂ} {s : Finset ℤ}
    (hs : Function.support w ⊆ (s : Set ℤ)) : (∑' j : ℤ, w j * β ^ j) = ∑ j ∈ s, w j * β ^ j :=
  tsum_eq_sum fun j hj ↦ by
    have hjw : w j = 0 := by by_contra hne; exact hj (hs (Function.mem_support.mpr hne))
    simp [hjw]

/-- For `β ≠ 0`, `0 ∈ A`, and `0 < k`, finite representations in `(β ^ k, kBlockAlphabet β A k)`
coincide with finite representations in `(β, A)`. -/
theorem finRepSet_kBlockAlphabet_eq {β : ℂ} (hβ : β ≠ 0) {A : Set ℂ} (h0 : (0 : ℂ) ∈ A)
    {k : ℕ} (hk : 0 < k) : finRepSet (β ^ k) (kBlockAlphabet β A k) = finRepSet β A := by
  classical
  have hkZ : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have hk0 : (k : ℤ) ≠ 0 := hkZ.ne'
  let emb : ℤ × Fin k → ℤ := fun p ↦ p.1 * (k : ℤ) + p.2.1
  have hemb_div : ∀ (q : ℤ) (r : Fin k), emb (q, r) / (k : ℤ) = q := fun q r ↦ by
    have hr0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg r.1) (Nat.cast_lt.mpr r.2)
    simpa [emb, add_comm, hr0] using Int.add_mul_ediv_right (r.1 : ℤ) q hk0
  have hemb_mod : ∀ (q : ℤ) (r : Fin k), (emb (q, r) % (k : ℤ)).toNat = r.1 := fun q r ↦ by
    rw [show emb (q, r) = (r.1 : ℤ) + q * k by simp [emb, add_comm], Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Nat.cast_nonneg r.1) (Nat.cast_lt.mpr r.2), Int.toNat_natCast]
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦
    Prod.ext (by rw [← hemb_div p₁.1 p₁.2, h, hemb_div p₂.1 p₂.2])
      (Fin.ext (by rw [← hemb_mod p₁.1 p₁.2, h, hemb_mod p₂.1 p₂.2]))
  have hemb_surj : ∀ j : ℤ, ∃ r : Fin k, emb (j / (k : ℤ), r) = j := fun j ↦ by
    have h0m : 0 ≤ j % (k : ℤ) := Int.emod_nonneg j hk0
    refine ⟨⟨(j % (k : ℤ)).toNat, ?_⟩, ?_⟩
    · rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0m]; exact Int.emod_lt_of_pos j hkZ
    · simp only [emb, Int.toNat_of_nonneg h0m]; exact Int.ediv_mul_add_emod j k
  have hblock_sum : ∀ (w : ℤ → ℂ) (S : Finset ℤ),
      ∑ j ∈ (S ×ˢ (Finset.univ : Finset (Fin k))).image emb, w j * β ^ j =
        ∑ q ∈ S, (∑ r ∈ Finset.range k, w (q * (k : ℤ) + r) * β ^ r) * (β ^ k) ^ q := fun w S ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [emb]
    rw [zpow_add₀ hβ, mul_comm q (k : ℤ), zpow_mul, zpow_natCast, zpow_natCast]; ring
  ext x
  rw [mem_finRepSet_iff_exists_finite_support (zero_mem_kBlockAlphabet h0 k),
    mem_finRepSet_iff_exists_finite_support h0]
  constructor
  · rintro ⟨W, hW, hW_supp, rfl⟩
    let a : ℤ → ℕ → ℂ := fun q ↦ if W q = 0 then 0 else Classical.choose (hW q)
    have ha_mem : ∀ q, ∀ r < k, a q r ∈ A := fun q r hr ↦ by
      by_cases hq : W q = 0; · simp [a, hq, h0]
      · simpa [a, hq] using (Classical.choose_spec (hW q)).1 r hr
    have ha_sum : ∀ q, ∑ r ∈ Finset.range k, a q r * β ^ r = W q := fun q ↦ by
      by_cases hq : W q = 0; · simp [a, hq]
      · simpa [a, hq] using (Classical.choose_spec (hW q)).2.symm
    let w : ℤ → ℂ := fun j ↦ a (j / (k : ℤ)) (j % (k : ℤ)).toNat
    let S := hW_supp.toFinset
    let T := (S ×ˢ (Finset.univ : Finset (Fin k))).image emb
    have hwT : Function.support w ⊆ (T : Set ℤ) := fun j hj ↦ by
      by_contra hnot
      have hqS : j / (k : ℤ) ∉ S := fun hmem ↦ by
        obtain ⟨r, hr⟩ := hemb_surj j
        exact hnot (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(j / k, r), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ r⟩, hr⟩))
      have hWq : W (j / (k : ℤ)) = 0 := by
        by_contra hne; exact hqS ((Set.Finite.mem_toFinset hW_supp).mpr hne)
      exact hj (by simp [w, a, hWq])
    refine ⟨w, fun j ↦ ha_mem _ _ ?_, T.finite_toSet.subset hwT, ?_⟩
    · rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg j hk0)]
      exact Int.emod_lt_of_pos j hkZ
    · rw [tsum_zpow_eq_sum (fun _ hq ↦ (Set.Finite.mem_toFinset hW_supp).mpr hq),
        tsum_zpow_eq_sum hwT, hblock_sum w S]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hrow : ∀ r ∈ Finset.range k, w (q * (k : ℤ) + r) * β ^ r = a q r * β ^ r := fun r hr ↦ by
        have hr' := Finset.mem_range.mp hr
        change a (emb (q, ⟨r, hr'⟩) / k) (emb (q, ⟨r, hr'⟩) % k).toNat * β ^ r = _
        rw [hemb_div, hemb_mod]
      rw [Finset.sum_congr rfl hrow, ha_sum q]
  · rintro ⟨w, hw, hw_supp, rfl⟩
    let W : ℤ → ℂ := fun q ↦ ∑ r ∈ Finset.range k, w (q * (k : ℤ) + r) * β ^ r
    let S : Finset ℤ := hw_supp.toFinset.image (· / (k : ℤ))
    let T := (S ×ˢ (Finset.univ : Finset (Fin k))).image emb
    have hwT : Function.support w ⊆ (T : Set ℤ) := fun j hj ↦ by
      obtain ⟨r, hr⟩ := hemb_surj j
      have hqS : j / (k : ℤ) ∈ S :=
        Finset.mem_image.mpr ⟨j, (Set.Finite.mem_toFinset hw_supp).mpr hj, rfl⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(j / k, r), Finset.mem_product.mpr ⟨hqS, Finset.mem_univ r⟩, hr⟩)
    have hWS : Function.support W ⊆ (S : Set ℤ) := fun q hq ↦ by
      by_contra hnot
      refine hq (Finset.sum_eq_zero fun r hr ↦ ?_)
      have hw0 : w (q * (k : ℤ) + r) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_,
          (Set.Finite.mem_toFinset hw_supp).mpr hne, hemb_div q ⟨r, Finset.mem_range.mp hr⟩⟩))
      simp [hw0]
    refine ⟨W, fun q ↦ ⟨fun r ↦ w (q * k + r), fun r _ ↦ hw _, rfl⟩, S.finite_toSet.subset hWS, ?_⟩
    rw [tsum_zpow_eq_sum hwT, tsum_zpow_eq_sum hWS, hblock_sum w S]

/-- A complex base `β` is *expanding* if it is an algebraic integer whose complex conjugates all
have modulus strictly greater than `1`. -/
def IsExpanding (β : ℂ) : Prop := IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, 1 < ‖γ‖
theorem isExpanding_def (β : ℂ) :
    IsExpanding β = (IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, 1 < ‖γ‖) := rfl
@[simp, grind =] theorem isExpanding_iff {β : ℂ} :
    IsExpanding β ↔ IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, 1 < ‖γ‖ := Iff.rfl
/-- An expanding base is an algebraic integer. -/
theorem IsExpanding.isIntegral {β : ℂ} (hβ : IsExpanding β) : IsIntegral ℤ β := hβ.1
/-- Every complex conjugate of an expanding base has modulus strictly greater than `1`. -/
theorem IsExpanding.one_lt_norm {β : ℂ} (hβ : IsExpanding β)
    {γ : ℂ} (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) : 1 < ‖γ‖ := hβ.2 γ hγ
/-- An expanding base itself has modulus strictly greater than `1`. -/
theorem IsExpanding.one_lt_norm_self {β : ℂ} (hβ : IsExpanding β) : 1 < ‖β‖ :=
  hβ.one_lt_norm (Polynomial.mem_rootSet.mpr
    ⟨minpoly.ne_zero hβ.isIntegral.tower_top, minpoly.aeval ℚ β⟩)
/-- An expanding base is nonzero. -/
theorem IsExpanding.ne_zero {β : ℂ} (hβ : IsExpanding β) : β ≠ 0 := fun h0 ↦ by
  have h1 := hβ.one_lt_norm_self; rw [h0, norm_zero] at h1; linarith
/-- Any positive natural power of an expanding base is expanding. -/
theorem IsExpanding.pow {β : ℂ} {k : ℕ} (hk : 0 < k) (hβ : IsExpanding β) :
    IsExpanding (β ^ k) := by
  refine ⟨hβ.isIntegral.pow k, fun γ hγ ↦ ?_⟩
  have hintQ : IsIntegral ℚ β := hβ.isIntegral.tower_top
  let K := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hintQ
  let x : K := ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩
  have hmin_pow : minpoly ℚ (x ^ k) = minpoly ℚ (β ^ k) :=
    (minpoly.algHom_eq K.val Subtype.val_injective (x ^ k)).symm
  have hmin_x : minpoly ℚ x = minpoly ℚ β :=
    (minpoly.algHom_eq K.val Subtype.val_injective x).symm
  rw [← hmin_pow, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ (x ^ k)] at hγ
  obtain ⟨ψ, rfl⟩ := hγ
  have hψx : ψ x ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [← hmin_x, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ x]; exact ⟨ψ, rfl⟩
  dsimp only; rw [map_pow, norm_pow]; exact one_lt_pow₀ (hβ.one_lt_norm hψx) hk.ne'

/-- `CoversMod β R A` states that every `x ∈ R` decomposes as `a + β * q` with `a ∈ A`, `q ∈ R`. -/
def CoversMod (β : ℂ) (R : Subring ℂ) (A : Set ℂ) : Prop :=
  ∀ x ∈ R, ∃ a ∈ A, ∃ q ∈ R, x = a + β * q
theorem coversMod_def (β : ℂ) (R : Subring ℂ) (A : Set ℂ) :
    CoversMod β R A = ∀ x ∈ R, ∃ a ∈ A, ∃ q ∈ R, x = a + β * q := rfl
@[simp, grind =] theorem coversMod_iff {β : ℂ} {R : Subring ℂ} {A : Set ℂ} :
    CoversMod β R A ↔ ∀ x ∈ R, ∃ a ∈ A, ∃ q ∈ R, x = a + β * q := Iff.rfl

/-- Locality of `φ : (ℤ → α) → (ℤ → α)` from `B` to `A` with memory `r` and anticipation `t` via a
window `φ_loc : (Fin (r + t + 1) → α) → α` satisfying `φ w j = φ_loc (w_{j+t}, ..., w_{j-r})`. -/
def IsLocalWith {α : Type*} (r t : ℕ) (B A : Set α) (φ : (ℤ → α) → (ℤ → α)) : Prop :=
  ∃ φ_loc : (Fin (r + t + 1) → α) → α,
    (∀ u, (∀ i, u i ∈ B) → φ_loc u ∈ A) ∧ ∀ w : ℤ → α, (∀ j, w j ∈ B) → ∀ j : ℤ,
      φ w j = φ_loc (fun i : Fin (r + t + 1) ↦ w (j + t - i.1))
theorem isLocalWith_def {α : Type*} (r t : ℕ) (B A : Set α) (φ : (ℤ → α) → (ℤ → α)) :
    IsLocalWith r t B A φ = ∃ φ_loc : (Fin (r + t + 1) → α) → α,
      (∀ u, (∀ i, u i ∈ B) → φ_loc u ∈ A) ∧ ∀ w : ℤ → α, (∀ j, w j ∈ B) → ∀ j : ℤ,
        φ w j = φ_loc (fun i : Fin (r + t + 1) ↦ w (j + t - i.1)) := rfl
@[simp, grind =] theorem isLocalWith_iff {α : Type*} {r t : ℕ} {B A : Set α}
    {φ : (ℤ → α) → (ℤ → α)} : IsLocalWith r t B A φ ↔ ∃ φ_loc : (Fin (r + t + 1) → α) → α,
      (∀ u, (∀ i, u i ∈ B) → φ_loc u ∈ A) ∧ ∀ w : ℤ → α, (∀ j, w j ∈ B) → ∀ j : ℤ,
        φ w j = φ_loc (fun i : Fin (r + t + 1) ↦ w (j + t - i.1)) := Iff.rfl
/-- Restricting the input alphabet preserves `IsLocalWith`. -/
theorem IsLocalWith.of_subset {α : Type*} {r t : ℕ} {B B' A : Set α} {φ : (ℤ → α) → (ℤ → α)}
    (hφ : IsLocalWith r t B A φ) (hB' : B' ⊆ B) : IsLocalWith r t B' A φ :=
  let ⟨φ_loc, hmem, heq⟩ := hφ
  ⟨φ_loc, fun u hu ↦ hmem u fun i ↦ hB' (hu i), fun w hw j ↦ heq w (fun k ↦ hB' (hw k)) j⟩
/-- Composition of `(r₁, t₁)`-local and `(r₂, t₂)`-local maps is `(r₁ + r₂, t₁ + t₂)`-local. -/
theorem IsLocalWith.comp {α : Type*} {r₁ t₁ r₂ t₂ : ℕ} {A B C : Set α} {φ ψ : (ℤ → α) → (ℤ → α)}
    (hφ : IsLocalWith r₁ t₁ B A φ) (hψ : IsLocalWith r₂ t₂ C B ψ) :
    IsLocalWith (r₁ + r₂) (t₁ + t₂) C A (φ ∘ ψ) := by
  obtain ⟨φ_loc, hφ_mem, hφ_eq⟩ := hφ; obtain ⟨ψ_loc, hψ_mem, hψ_eq⟩ := hψ
  refine ⟨fun u ↦ φ_loc (fun i₁ : Fin (r₁ + t₁ + 1) ↦
      ψ_loc (fun i₂ : Fin (r₂ + t₂ + 1) ↦ u ⟨i₁.1 + i₂.1, by omega⟩)),
    fun u hu ↦ hφ_mem _ fun i₁ ↦ hψ_mem _ fun i₂ ↦ hu ⟨i₁.1 + i₂.1, by omega⟩, fun w hw j ↦ ?_⟩
  have hψB : ∀ k, ψ w k ∈ B := fun k ↦ hψ_eq w hw k ▸ hψ_mem _ fun _ ↦ hw _
  change φ (ψ w) j = _; rw [hφ_eq (ψ w) hψB j]
  congr 1; ext i₁; rw [hψ_eq w hw (j + t₁ - i₁.1)]; congr 1; ext i₂; congr 1; push_cast; ring

/-- A map `φ` is `p`-local from `B` to `A` if `IsLocalWith r t B A φ` holds with `p = r + t + 1`. -/
def IsPLocal {α : Type*} (p : ℕ) (B A : Set α) (φ : (ℤ → α) → (ℤ → α)) : Prop :=
  ∃ r t : ℕ, p = r + t + 1 ∧ IsLocalWith r t B A φ
theorem isPLocal_def {α : Type*} (p : ℕ) (B A : Set α) (φ : (ℤ → α) → (ℤ → α)) :
    IsPLocal p B A φ = ∃ r t : ℕ, p = r + t + 1 ∧ IsLocalWith r t B A φ := rfl
@[simp, grind =] theorem isPLocal_iff {α : Type*} {p : ℕ} {B A : Set α} {φ : (ℤ → α) → (ℤ → α)} :
    IsPLocal p B A φ ↔ ∃ r t : ℕ, p = r + t + 1 ∧ IsLocalWith r t B A φ := Iff.rfl
/-- Restricting the input alphabet preserves `IsPLocal`. -/
theorem IsPLocal.of_subset {α : Type*} {p : ℕ} {B B' A : Set α}
    {φ : (ℤ → α) → (ℤ → α)} (hφ : IsPLocal p B A φ) (hB' : B' ⊆ B) : IsPLocal p B' A φ :=
  let ⟨r, t, hp, hloc⟩ := hφ; ⟨r, t, hp, hloc.of_subset hB'⟩
/-- Composition of a `p₁`-local map and a `p₂`-local map is `(p₁ + p₂ - 1)`-local. -/
theorem IsPLocal.comp {α : Type*} {p₁ p₂ : ℕ} {A B C : Set α} {φ ψ : (ℤ → α) → (ℤ → α)}
    (hφ : IsPLocal p₁ B A φ) (hψ : IsPLocal p₂ C B ψ) : IsPLocal (p₁ + p₂ - 1) C A (φ ∘ ψ) := by
  obtain ⟨r₁, t₁, hp₁, hloc₁⟩ := hφ; obtain ⟨r₂, t₂, hp₂, hloc₂⟩ := hψ
  exact ⟨r₁ + r₂, t₁ + t₂, by omega, hloc₁.comp hloc₂⟩

/-- Value of a bi-infinite digit sequence `w : ℤ → ℂ` in base `β`. -/
noncomputable def evalSeq (β : ℂ) (w : ℤ → ℂ) : ℂ := ∑' j : ℤ, w j * β ^ j
theorem evalSeq_def (β : ℂ) (w : ℤ → ℂ) : evalSeq β w = ∑' j : ℤ, w j * β ^ j := rfl
/-- Evaluating the zero sequence gives `0`. -/
@[simp] theorem evalSeq_zero (β : ℂ) : evalSeq β 0 = 0 := by simp [evalSeq]
/-- When `Function.support w ⊆ s`, `evalSeq β w` equals the finite sum over `s`. -/
theorem evalSeq_eq_sum_of_finite_support {β : ℂ} {w : ℤ → ℂ} {s : Finset ℤ}
    (hs : Function.support w ⊆ (s : Set ℤ)) : evalSeq β w = ∑ j ∈ s, w j * β ^ j :=
  tsum_zpow_eq_sum hs
/-- When `(Function.support w).Finite`, `evalSeq β w` equals the finite sum over `hw.toFinset`. -/
theorem evalSeq_eq_sum_toFinset {β : ℂ} {w : ℤ → ℂ} (hw : (Function.support w).Finite) :
    evalSeq β w = ∑ j ∈ hw.toFinset, w j * β ^ j :=
  evalSeq_eq_sum_of_finite_support fun _ hj ↦ (Set.Finite.mem_toFinset hw).mpr hj
/-- `evalSeq` is additive on sequences of finite support. -/
theorem evalSeq_add {β : ℂ} {w₁ w₂ : ℤ → ℂ}
    (hw₁ : (Function.support w₁).Finite) (hw₂ : (Function.support w₂).Finite) :
    evalSeq β (w₁ + w₂) = evalSeq β w₁ + evalSeq β w₂ := by
  classical
  let s : Finset ℤ := hw₁.toFinset ∪ hw₂.toFinset
  have hs₁ : Function.support w₁ ⊆ (s : Set ℤ) := fun _ hj ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset hw₁).mpr hj))
  have hs₂ : Function.support w₂ ⊆ (s : Set ℤ) := fun _ hj ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hw₂).mpr hj))
  have hs₁₂ : Function.support (w₁ + w₂) ⊆ (s : Set ℤ) := fun j hj ↦ by
    by_contra hnot
    have h1 : w₁ j = 0 := by by_contra hne; exact hnot (hs₁ (Function.mem_support.mpr hne))
    have h2 : w₂ j = 0 := by by_contra hne; exact hnot (hs₂ (Function.mem_support.mpr hne))
    exact hj (by simp [h1, h2])
  rw [evalSeq_eq_sum_of_finite_support hs₁₂, evalSeq_eq_sum_of_finite_support hs₁,
    evalSeq_eq_sum_of_finite_support hs₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]

/-- Digit set conversion in base `β` from `B` to `A` (`0 ∈ A`, `0 ∈ B`), preserving finite support
and `evalSeq β` on finitely supported `B`-sequences. -/
def IsDigitSetConversion (β : ℂ) (B A : Set ℂ) (φ : (ℤ → ℂ) → (ℤ → ℂ)) : Prop :=
  (0 : ℂ) ∈ A ∧ (0 : ℂ) ∈ B ∧ (∀ w, (∀ j, w j ∈ B) → ∀ j, φ w j ∈ A) ∧
    ∀ w, (∀ j, w j ∈ B) → (Function.support w).Finite →
      (Function.support (φ w)).Finite ∧ evalSeq β w = evalSeq β (φ w)
theorem isDigitSetConversion_def (β : ℂ) (B A : Set ℂ) (φ : (ℤ → ℂ) → (ℤ → ℂ)) :
    IsDigitSetConversion β B A φ = ((0 : ℂ) ∈ A ∧ (0 : ℂ) ∈ B ∧
      (∀ w, (∀ j, w j ∈ B) → ∀ j, φ w j ∈ A) ∧ ∀ w, (∀ j, w j ∈ B) → (Function.support w).Finite →
        (Function.support (φ w)).Finite ∧ evalSeq β w = evalSeq β (φ w)) := rfl
@[simp, grind =] theorem isDigitSetConversion_iff {β : ℂ} {B A : Set ℂ} {φ : (ℤ → ℂ) → (ℤ → ℂ)} :
    IsDigitSetConversion β B A φ ↔ (0 : ℂ) ∈ A ∧ (0 : ℂ) ∈ B ∧
      (∀ w, (∀ j, w j ∈ B) → ∀ j, φ w j ∈ A) ∧ ∀ w, (∀ j, w j ∈ B) → (Function.support w).Finite →
        (Function.support (φ w)).Finite ∧ evalSeq β w = evalSeq β (φ w) := Iff.rfl
/-- Restricting `B` to `B' ⊆ B` containing `0` preserves `IsDigitSetConversion`. -/
theorem IsDigitSetConversion.of_subset {β : ℂ} {B B' A : Set ℂ} {φ : (ℤ → ℂ) → (ℤ → ℂ)}
    (hφ : IsDigitSetConversion β B A φ) (hB' : B' ⊆ B) (h0 : (0 : ℂ) ∈ B') :
    IsDigitSetConversion β B' A φ :=
  ⟨hφ.1, h0, fun w hw ↦ hφ.2.2.1 w fun j ↦ hB' (hw j),
    fun w hw hsupp ↦ hφ.2.2.2 w (fun j ↦ hB' (hw j)) hsupp⟩
/-- Composition of digit set conversions `B → A` and `C → B` is a digit set conversion `C → A`. -/
theorem IsDigitSetConversion.comp {β : ℂ} {A B C : Set ℂ} {φ ψ : (ℤ → ℂ) → (ℤ → ℂ)}
    (hφ : IsDigitSetConversion β B A φ) (hψ : IsDigitSetConversion β C B ψ) :
    IsDigitSetConversion β C A (φ ∘ ψ) := by
  obtain ⟨h0A, _, hφ_mem, hφ_conv⟩ := hφ; obtain ⟨_, h0C, hψ_mem, hψ_conv⟩ := hψ
  refine ⟨h0A, h0C, fun w hw j ↦ hφ_mem (ψ w) (hψ_mem w hw) j, fun w hw hsupp ↦ ?_⟩
  obtain ⟨hsupp_ψ, heval_ψ⟩ := hψ_conv w hw hsupp
  obtain ⟨hsupp_φ, heval_φ⟩ := hφ_conv (ψ w) (hψ_mem w hw) hsupp_ψ
  exact ⟨hsupp_φ, heval_ψ.trans heval_φ⟩

/-- If `φ_loc` is a local window for `φ` on an alphabet `B` containing `0` and `φ 0` has finite
support, then `φ_loc` sends the zero window to `0` and `φ 0 = 0`. -/
theorem isLocalWith_zero_Window {r t : ℕ} {B : Set ℂ} {φ : (ℤ → ℂ) → (ℤ → ℂ)}
    {φ_loc : (Fin (r + t + 1) → ℂ) → ℂ} (h0B : (0 : ℂ) ∈ B)
    (hφ_eq : ∀ w : ℤ → ℂ, (∀ j, w j ∈ B) → ∀ j : ℤ,
      φ w j = φ_loc (fun i : Fin (r + t + 1) ↦ w (j + t - i.1)))
    (hsupp : (Function.support (φ 0)).Finite) : φ_loc (fun _ ↦ 0) = 0 ∧ φ 0 = 0 := by
  have hconst : ∀ j : ℤ, φ 0 j = φ_loc (fun _ ↦ 0) := fun j ↦ hφ_eq 0 (fun _ ↦ h0B) j
  have h0 : φ_loc (fun _ ↦ 0) = 0 := by
    by_contra hne
    have huniv : Function.support (φ 0) = Set.univ :=
      Set.eq_univ_of_forall fun j ↦ by simp [hconst j, hne]
    exact Set.infinite_univ (huniv ▸ hsupp)
  exact ⟨h0, funext fun j ↦ (hconst j).trans h0⟩

/-- A *parallel conversion* from `B` to `A` in base `β` is a `p`-local digit set conversion. -/
def IsParallelConversion (β : ℂ) (B A : Set ℂ) (φ : (ℤ → ℂ) → (ℤ → ℂ)) : Prop :=
  IsDigitSetConversion β B A φ ∧ ∃ p : ℕ, IsPLocal p B A φ
theorem isParallelConversion_def (β : ℂ) (B A : Set ℂ) (φ : (ℤ → ℂ) → (ℤ → ℂ)) :
    IsParallelConversion β B A φ = (IsDigitSetConversion β B A φ ∧ ∃ p : ℕ, IsPLocal p B A φ) := rfl
@[simp, grind =] theorem isParallelConversion_iff {β : ℂ} {B A : Set ℂ} {φ : (ℤ → ℂ) → (ℤ → ℂ)} :
    IsParallelConversion β B A φ ↔ IsDigitSetConversion β B A φ ∧ ∃ p : ℕ, IsPLocal p B A φ :=
  Iff.rfl
/-- Restricting `B` to `B' ⊆ B` containing `0` preserves `IsParallelConversion`. -/
theorem IsParallelConversion.of_subset {β : ℂ} {B B' A : Set ℂ} {φ : (ℤ → ℂ) → (ℤ → ℂ)}
    (hφ : IsParallelConversion β B A φ) (hB' : B' ⊆ B) (h0 : (0 : ℂ) ∈ B') :
    IsParallelConversion β B' A φ :=
  ⟨hφ.1.of_subset hB' h0, let ⟨p, hp⟩ := hφ.2; ⟨p, hp.of_subset hB'⟩⟩
/-- Composition of parallel conversions `B → A` and `C → B` is a parallel conversion `C → A`. -/
theorem IsParallelConversion.comp {β : ℂ} {A B C : Set ℂ} {φ ψ : (ℤ → ℂ) → (ℤ → ℂ)}
    (hφ : IsParallelConversion β B A φ) (hψ : IsParallelConversion β C B ψ) :
    IsParallelConversion β C A (φ ∘ ψ) :=
  ⟨hφ.1.comp hψ.1, let ⟨p₁, hp₁⟩ := hφ.2; let ⟨p₂, hp₂⟩ := hψ.2; ⟨p₁ + p₂ - 1, hp₁.comp hp₂⟩⟩

/-- `(β, A)` *allows parallel addition* if a parallel conversion from `A + A` to `A` exists. -/
def AllowsParallelAddition (β : ℂ) (A : Set ℂ) : Prop := ∃ φ, IsParallelConversion β (A + A) A φ
theorem allowsParallelAddition_def (β : ℂ) (A : Set ℂ) :
    AllowsParallelAddition β A = ∃ φ, IsParallelConversion β (A + A) A φ := rfl
@[simp, grind =] theorem allowsParallelAddition_iff {β : ℂ} {A : Set ℂ} :
    AllowsParallelAddition β A ↔ ∃ φ, IsParallelConversion β (A + A) A φ := Iff.rfl

/-- `(β, A)` *allows parallel addition with zero anticipation* if an `(r, 0)`-local digit set
conversion from `A + A` to `A` exists. -/
def AllowsParallelAdditionZeroAnticipation (β : ℂ) (A : Set ℂ) : Prop :=
  ∃ φ r, IsDigitSetConversion β (A + A) A φ ∧ IsLocalWith r 0 (A + A) A φ
theorem allowsParallelAdditionZeroAnticipation_def (β : ℂ) (A : Set ℂ) :
    AllowsParallelAdditionZeroAnticipation β A =
      ∃ φ r, IsDigitSetConversion β (A + A) A φ ∧ IsLocalWith r 0 (A + A) A φ := rfl
@[simp, grind =] theorem allowsParallelAdditionZeroAnticipation_iff {β : ℂ} {A : Set ℂ} :
    AllowsParallelAdditionZeroAnticipation β A ↔
      ∃ φ r, IsDigitSetConversion β (A + A) A φ ∧ IsLocalWith r 0 (A + A) A φ := Iff.rfl
/-- Parallel addition with zero anticipation implies parallel addition. -/
theorem AllowsParallelAdditionZeroAnticipation.allowsParallelAddition {β : ℂ} {A : Set ℂ}
    (h : AllowsParallelAdditionZeroAnticipation β A) : AllowsParallelAddition β A :=
  let ⟨φ, r, hconv, hloc⟩ := h; ⟨φ, hconv, r + 0 + 1, r, 0, rfl, hloc⟩

/-- `(β, A)` *allows `k`-block parallel addition* if `0 < k` and `(β ^ k, kBlockAlphabet β A k)`
allows parallel addition. -/
def AllowsKBlockParallelAddition (β : ℂ) (A : Set ℂ) (k : ℕ) : Prop :=
  0 < k ∧ AllowsParallelAddition (β ^ k) (kBlockAlphabet β A k)
theorem allowsKBlockParallelAddition_def (β : ℂ) (A : Set ℂ) (k : ℕ) :
    AllowsKBlockParallelAddition β A k =
      (0 < k ∧ AllowsParallelAddition (β ^ k) (kBlockAlphabet β A k)) := rfl
@[simp, grind =] theorem allowsKBlockParallelAddition_iff {β : ℂ} {A : Set ℂ} {k : ℕ} :
    AllowsKBlockParallelAddition β A k ↔
      0 < k ∧ AllowsParallelAddition (β ^ k) (kBlockAlphabet β A k) := Iff.rfl
/-- `1`-block parallel addition is equivalent to ordinary parallel addition. -/
theorem allowsKBlockParallelAddition_one_iff {β : ℂ} {A : Set ℂ} :
    AllowsKBlockParallelAddition β A 1 ↔ AllowsParallelAddition β A := by
  simp [AllowsKBlockParallelAddition, kBlockAlphabet_one]

private theorem exists_step_conversion_of_isLocalWith {β : ℂ} {A B D : Set ℂ}
    (h0D : (0 : ℂ) ∈ D) (hADB : A + D ⊆ B) {l r t : ℕ}
    (hdecomp : ∀ x ∈ A, ∃ d : Fin l → ℂ, (∀ k, d k ∈ D) ∧ x = ∑ k, d k)
    {φ : (ℤ → ℂ) → (ℤ → ℂ)} (hconv : IsDigitSetConversion β B A φ)
    (hloc : IsLocalWith r t B A φ) :
    ∃ ψ, IsDigitSetConversion β (A + A) A ψ ∧ IsLocalWith (l * r) (l * t) (A + A) A ψ := by
  classical
  obtain ⟨h0A, _, hφ_mem, hφ_conv⟩ := hconv
  have hex : ∀ u ∈ A + A, ∃ p : ℂ × (Fin l → ℂ),
      p.1 ∈ A ∧ (∀ k, p.2 k ∈ D) ∧ p.1 + ∑ k, p.2 k = u := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨f, hfD, rfl⟩ := hdecomp x hx; exact ⟨(y, f), hy, hfD, add_comm _ _⟩
  let split : ℂ → ℂ × (Fin l → ℂ) := fun u ↦
    if hu0 : u = 0 then (0, 0) else if hu : u ∈ A + A then Classical.choose (hex u hu) else (0, 0)
  let y₀ : ℂ → ℂ := fun u ↦ (split u).1
  let d : ℕ → ℂ → ℂ := fun k u ↦ if hk : k < l then (split u).2 ⟨k, hk⟩ else 0
  have hy₀_zero : y₀ 0 = 0 := by simp [y₀, split]
  have hd_zero : ∀ k, d k 0 = 0 := fun k ↦ by by_cases hk : k < l <;> simp [d, split, hk]
  have hy₀_mem : ∀ u ∈ A + A, y₀ u ∈ A := fun u hu ↦ by
    by_cases hu0 : u = 0; · simp [y₀, split, hu0, h0A]
    · simpa [y₀, split, hu0, hu] using (Classical.choose_spec (hex u hu)).1
  have hd_mem : ∀ k < l, ∀ u ∈ A + A, d k u ∈ D := fun k hk u hu ↦ by
    by_cases hu0 : u = 0; · simp [d, split, hk, hu0, h0D]
    · simpa [d, split, hk, hu0, hu] using (Classical.choose_spec (hex u hu)).2.1 ⟨k, hk⟩
  have hsum_d : ∀ u ∈ A + A, y₀ u + ∑ k ∈ Finset.range l, d k u = u := fun u hu ↦ by
    have hfin : ∑ k ∈ Finset.range l, d k u = ∑ k : Fin l, (split u).2 k := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [d, k.isLt]
    rw [hfin]; by_cases hu0 : u = 0; · simp [y₀, split, hu0]
    · simpa [y₀, split, hu0, hu] using (Classical.choose_spec (hex u hu)).2.2
  let iter : ℕ → (ℤ → ℂ) → (ℤ → ℂ) :=
    Nat.rec (fun w j ↦ y₀ (w j)) fun k rec w ↦ φ (fun j ↦ rec w j + d k (w j))
  have hiter_mem : ∀ k ≤ l, ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) → ∀ j, iter k w j ∈ A := by
    intro k hk w hw j; induction k generalizing j with
    | zero => exact hy₀_mem (w j) (hw j)
    | succ k ih =>
      exact hφ_mem (fun m ↦ iter k w m + d k (w m))
        (fun m ↦ hADB (Set.add_mem_add (ih (Nat.le_of_succ_le hk) m) (hd_mem k hk (w m) (hw m)))) j
  have hiter_conv : ∀ k ≤ l, ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) →
      (Function.support w).Finite → (Function.support (iter k w)).Finite ∧ evalSeq β (iter k w) =
        evalSeq β (fun j ↦ y₀ (w j)) + ∑ i ∈ Finset.range k, evalSeq β (fun j ↦ d i (w j)) := by
    intro k hk w hw hsupp; induction k with
    | zero =>
      exact ⟨hsupp.subset fun j hj hw0 ↦ hj (by simp [iter, hw0, hy₀_zero]), by simp [iter]⟩
    | succ k ih =>
      obtain ⟨hsupp_k, heval_k⟩ := ih (Nat.le_of_succ_le hk)
      have hsupp_dk : (Function.support (fun j ↦ d k (w j))).Finite :=
        hsupp.subset fun j hj hw0 ↦ hj (by simp [hw0, hd_zero k])
      let u : ℤ → ℂ := fun j ↦ iter k w j + d k (w j)
      have hsupp_u : (Function.support u).Finite := (hsupp_k.union hsupp_dk).subset fun j hj ↦ by
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
        exact hj (by simp [u, hnot.1, hnot.2])
      have huB : ∀ j, u j ∈ B := fun j ↦ hADB (Set.add_mem_add
        (hiter_mem k (Nat.le_of_succ_le hk) w hw j) (hd_mem k hk (w j) (hw j)))
      obtain ⟨hsupp_succ, heval_succ⟩ := hφ_conv u huB hsupp_u
      refine ⟨hsupp_succ, ?_⟩
      change evalSeq β (φ u) = _; rw [← heval_succ]
      change evalSeq β (iter k w + fun j ↦ d k (w j)) = _
      rw [evalSeq_add hsupp_k hsupp_dk, heval_k, Finset.sum_range_succ]; ring
  have hiter_local : ∀ k ≤ l, IsLocalWith (k * r) (k * t) (A + A) A (iter k) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨fun u ↦ y₀ (u 0), fun u hu ↦ hy₀_mem (u 0) (hu 0), fun _ _ _ ↦ by simp [iter]⟩
    | succ k ih =>
      obtain ⟨loc_k, hloc_k_mem, hloc_k_eq⟩ := ih (Nat.le_of_succ_le hk)
      let u : (ℤ → ℂ) → (ℤ → ℂ) := fun w j ↦ iter k w j + d k (w j)
      have hu_loc : IsLocalWith (k * r) (k * t) (A + A) B u :=
        ⟨fun v ↦ loc_k v + d k (v ⟨k * t, by omega⟩), fun v hv ↦
          hADB (Set.add_mem_add (hloc_k_mem v hv) (hd_mem k hk _ (hv ⟨k * t, by omega⟩))),
          fun w hw j ↦ by simp only [u, hloc_k_eq w hw j]; simp⟩
      simpa [Nat.succ_mul, Nat.add_comm, iter, Function.comp_def, u] using hloc.comp hu_loc
  refine ⟨iter l, ⟨h0A, by simpa using Set.add_mem_add h0A h0A, hiter_mem l le_rfl, ?_⟩,
    hiter_local l le_rfl⟩
  intro w hw hsupp; obtain ⟨hsupp_l, heval_l⟩ := hiter_conv l le_rfl w hw hsupp
  refine ⟨hsupp_l, ?_⟩
  let s := hsupp.toFinset
  have hsupp_map : ∀ g : ℂ → ℂ, g 0 = 0 → Function.support (fun j ↦ g (w j)) ⊆ (s : Set ℤ) :=
    fun g hg j hj ↦ (Set.Finite.mem_toFinset hsupp).mpr fun hw0 ↦ hj (by simp [hw0, hg])
  rw [heval_l, evalSeq_eq_sum_of_finite_support (hsupp_map y₀ hy₀_zero),
    Finset.sum_congr rfl fun i _ ↦ evalSeq_eq_sum_of_finite_support (hsupp_map (d i) (hd_zero i)),
    Finset.sum_comm, ← Finset.sum_add_distrib, evalSeq_eq_sum_toFinset hsupp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← add_mul, hsum_d (w j) (hw j)]

/-- If `0 ∈ D`, `A + D ⊆ B`, every element of `A` decomposes as a sum of `l` elements of `D`, and
a parallel conversion from `B` to `A` exists, then `(β, A)` allows parallel addition. -/
theorem allowsParallelAddition_of_step_conversion {β : ℂ} {A B D : Set ℂ}
    (h0D : (0 : ℂ) ∈ D) (hADB : A + D ⊆ B) {l : ℕ}
    (hdecomp : ∀ x ∈ A, ∃ d : Fin l → ℂ, (∀ k, d k ∈ D) ∧ x = ∑ k, d k)
    (hconv : ∃ φ, IsParallelConversion β B A φ) : AllowsParallelAddition β A := by
  obtain ⟨φ, hconv_φ, _, r, t, _, hloc_φ⟩ := hconv
  obtain ⟨ψ, hconv_ψ, hloc_ψ⟩ :=
    exists_step_conversion_of_isLocalWith h0D hADB hdecomp hconv_φ hloc_φ
  exact ⟨ψ, hconv_ψ, l * r + l * t + 1, l * r, l * t, rfl, hloc_ψ⟩

/-- Zero-anticipation refinement of `allowsParallelAddition_of_step_conversion`: a zero-anticipation
step conversion from `B` to `A` yields zero-anticipation parallel addition on `(β, A)`. -/
theorem allowsParallelAdditionZeroAnticipation_of_step_conversion {β : ℂ} {A B D : Set ℂ}
    (h0D : (0 : ℂ) ∈ D) (hADB : A + D ⊆ B) {l : ℕ}
    (hdecomp : ∀ x ∈ A, ∃ d : Fin l → ℂ, (∀ k, d k ∈ D) ∧ x = ∑ k, d k)
    (hconv : ∃ φ r, IsDigitSetConversion β B A φ ∧ IsLocalWith r 0 B A φ) :
    AllowsParallelAdditionZeroAnticipation β A := by
  obtain ⟨φ, r, hconv_φ, hloc_φ⟩ := hconv
  obtain ⟨ψ, hconv_ψ, hloc_ψ⟩ :=
    exists_step_conversion_of_isLocalWith h0D hADB hdecomp hconv_φ hloc_φ
  rw [Nat.mul_zero] at hloc_ψ; exact ⟨ψ, l * r, hconv_ψ, hloc_ψ⟩

private lemma sum_fin_ite_lt {l n : ℕ} (hn : n ≤ l) (c : ℂ) :
    (∑ i : Fin l, if i.1 < n then c else 0) = (n : ℂ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < n then c else 0) l, ← Finset.sum_filter,
    show (Finset.range l).filter (· < n) = Finset.range n by ext; simp; omega,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- For consecutive integer alphabets `{m, ..., M}`, a parallel conversion from
`{m - 1, ..., M + 1}` to `{m, ..., M}` in base `β` yields parallel addition on `{m, ..., M}`. -/
theorem allowsParallelAddition_intIcc {β : ℂ} {m M : ℤ}
    (hconv : ∃ φ, IsParallelConversion β (((↑) : ℤ → ℂ) '' Set.Icc (m - 1) (M + 1))
      (((↑) : ℤ → ℂ) '' Set.Icc m M) φ) :
    AllowsParallelAddition β (((↑) : ℤ → ℂ) '' Set.Icc m M) := by
  let D : Set ℂ := {(-1 : ℂ), 0, 1}; let l : ℕ := max (-m).toNat M.toNat
  refine allowsParallelAddition_of_step_conversion (D := D) (l := l) (by simp [D]) ?_ ?_ hconv
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, δ, hδ, rfl⟩
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ; rw [Set.mem_Icc] at hk
    rcases hδ with rfl | rfl | rfl
    · exact ⟨k - 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
    · exact ⟨k, Set.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
    · exact ⟨k + 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
  · rintro _ ⟨k, hk, rfl⟩; rw [Set.mem_Icc] at hk
    by_cases hk0 : 0 ≤ k
    · refine ⟨fun i : Fin l ↦ if i.1 < k.toNat then (1 : ℂ) else 0,
        fun i ↦ by by_cases hi : i.1 < k.toNat <;> simp [D, hi], ?_⟩
      rw [sum_fin_ite_lt ((Int.toNat_le_toNat hk.2).trans (le_max_right _ _)) 1, mul_one]
      exact congrArg Int.cast (Int.toNat_of_nonneg hk0).symm
    · refine ⟨fun i : Fin l ↦ if i.1 < (-k).toNat then (-1 : ℂ) else 0,
        fun i ↦ by by_cases hi : i.1 < (-k).toNat <;> simp [D, hi], ?_⟩
      rw [sum_fin_ite_lt ((Int.toNat_le_toNat (by omega)).trans (le_max_left _ _)) (-1),
        mul_neg_one]
      have hnat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast (by linarith : k = -((-k).toNat : ℤ))

/-- For nonnegative consecutive integer alphabets `{0, ..., M}`, a parallel conversion from
`{0, ..., M + 1}` to `{0, ..., M}` in base `β` yields parallel addition on `{0, ..., M}`. -/
theorem allowsParallelAddition_natIic {β : ℂ} {M : ℕ}
    (hconv : ∃ φ, IsParallelConversion β (((↑) : ℕ → ℂ) '' Set.Iic (M + 1))
      (((↑) : ℕ → ℂ) '' Set.Iic M) φ) :
    AllowsParallelAddition β (((↑) : ℕ → ℂ) '' Set.Iic M) := by
  let D : Set ℂ := {(0 : ℂ), 1}
  refine allowsParallelAddition_of_step_conversion (D := D) (l := M) (by simp [D]) ?_ ?_ hconv
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, δ, hδ, rfl⟩
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ; rw [Set.mem_Iic] at hk
    rcases hδ with rfl | rfl
    · exact ⟨k, Set.mem_Iic.mpr (Nat.le_succ_of_le hk), by simp⟩
    · exact ⟨k + 1, Set.mem_Iic.mpr (Nat.succ_le_succ hk), by push_cast; ring⟩
  · rintro _ ⟨k, hk, rfl⟩; rw [Set.mem_Iic] at hk
    exact ⟨fun i : Fin M ↦ if i.1 < k then (1 : ℂ) else 0,
      fun i ↦ by by_cases hi : i.1 < k <;> simp [D, hi], by rw [sum_fin_ite_lt hk 1, mul_one]⟩

/-- A finite subset `Q ⊂ ℤ[β]` containing `0` is a *weight coefficients set* for `(β, A)` and input
digit set `B` if `B + Q ⊆ A + β • Q`. -/
def IsWeightCoeffSet (β : ℂ) (A B Q : Set ℂ) : Prop :=
  Q.Finite ∧ (0 : ℂ) ∈ Q ∧ (∀ q ∈ Q, q ∈ Algebra.adjoin ℤ ({β} : Set ℂ)) ∧ B + Q ⊆ A + (β • Q)
theorem isWeightCoeffSet_def (β : ℂ) (A B Q : Set ℂ) : IsWeightCoeffSet β A B Q =
    (Q.Finite ∧ (0 : ℂ) ∈ Q ∧
      (∀ q ∈ Q, q ∈ Algebra.adjoin ℤ ({β} : Set ℂ)) ∧ B + Q ⊆ A + (β • Q)) := rfl
@[simp, grind =] theorem isWeightCoeffSet_iff {β : ℂ} {A B Q : Set ℂ} : IsWeightCoeffSet β A B Q ↔
    Q.Finite ∧ (0 : ℂ) ∈ Q ∧
      (∀ q ∈ Q, q ∈ Algebra.adjoin ℤ ({β} : Set ℂ)) ∧ B + Q ⊆ A + (β • Q) := Iff.rfl

/-- A *weight function* `q : (Fin r → ℂ) → ℂ` of length `r > 0` for `(β, A)` and input alphabet `B`
into `Q` satisfies `q(B^r) ⊆ Q`, `q 0 = 0`, and `w 0 + q (w ∘ succ) - β * q (w ∘ castSucc) ∈ A`. -/
def IsWeightFunction (β : ℂ) (A B Q : Set ℂ) (r : ℕ) (q : (Fin r → ℂ) → ℂ) : Prop :=
  0 < r ∧ (∀ u, (∀ i, u i ∈ B) → q u ∈ Q) ∧ q (fun _ ↦ 0) = 0 ∧ ∀ w : Fin (r + 1) → ℂ,
    (∀ i, w i ∈ B) → w 0 + q (fun i : Fin r ↦ w i.succ) - β * q (fun i : Fin r ↦ w i.castSucc) ∈ A
theorem isWeightFunction_def (β : ℂ) (A B Q : Set ℂ) (r : ℕ) (q : (Fin r → ℂ) → ℂ) :
    IsWeightFunction β A B Q r q = (0 < r ∧ (∀ u, (∀ i, u i ∈ B) → q u ∈ Q) ∧ q (fun _ ↦ 0) = 0 ∧
      ∀ w : Fin (r + 1) → ℂ, (∀ i, w i ∈ B) →
        w 0 + q (fun i : Fin r ↦ w i.succ) - β * q (fun i : Fin r ↦ w i.castSucc) ∈ A) := rfl
@[simp, grind =] theorem isWeightFunction_iff {β : ℂ} {A B Q : Set ℂ} {r : ℕ}
    {q : (Fin r → ℂ) → ℂ} : IsWeightFunction β A B Q r q ↔
      0 < r ∧ (∀ u, (∀ i, u i ∈ B) → q u ∈ Q) ∧ q (fun _ ↦ 0) = 0 ∧ ∀ w : Fin (r + 1) → ℂ,
        (∀ i, w i ∈ B) →
          w 0 + q (fun i : Fin r ↦ w i.succ) - β * q (fun i : Fin r ↦ w i.castSucc) ∈ A := Iff.rfl

/-- Local digit conversion induced by a weight function `q` of length `r` in base `β`. -/
def localConversionOfWeight (β : ℂ) (r : ℕ) (q : (Fin r → ℂ) → ℂ) (w : ℤ → ℂ) (j : ℤ) : ℂ :=
  w j + q (fun i : Fin r ↦ w (j - 1 - i.1)) - β * q (fun i : Fin r ↦ w (j - i.1))
theorem localConversionOfWeight_def (β : ℂ) (r : ℕ) (q : (Fin r → ℂ) → ℂ) (w : ℤ → ℂ) (j : ℤ) :
    localConversionOfWeight β r q w j =
      w j + q (fun i : Fin r ↦ w (j - 1 - i.1)) - β * q (fun i : Fin r ↦ w (j - i.1)) := rfl
@[simp, grind =] theorem localConversionOfWeight_apply (β : ℂ) (r : ℕ) (q : (Fin r → ℂ) → ℂ)
    (w : ℤ → ℂ) (j : ℤ) : localConversionOfWeight β r q w j =
      w j + q (fun i : Fin r ↦ w (j - 1 - i.1)) - β * q (fun i : Fin r ↦ w (j - i.1)) := rfl
/-- A weight function of length `r` induces an `(r, 0)`-local conversion map. -/
theorem isLocalWith_localConversionOfWeight {β : ℂ} {A B Q : Set ℂ} {r : ℕ}
    {q : (Fin r → ℂ) → ℂ} (hq : IsWeightFunction β A B Q r q) :
    IsLocalWith r 0 B A (localConversionOfWeight β r q) := by
  refine ⟨fun u ↦
      u 0 + q (fun i : Fin r ↦ u ⟨i.1 + 1, by omega⟩) - β * q (fun i : Fin r ↦ u ⟨i.1, by omega⟩),
    fun u hu ↦ by
      simpa using hq.2.2.2 (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩) (fun i ↦ hu ⟨i.1, by omega⟩),
    fun w _ j ↦ ?_⟩
  simp only [localConversionOfWeight, Nat.cast_zero, add_zero, Fin.val_zero, sub_zero]
  congr 2; congr 1; ext i; congr 1; push_cast; ring

/-- For `β ≠ 0`, `0 ∈ A`, and `0 ∈ B`, a weight function induces a digit set conversion `B → A`. -/
theorem isDigitSetConversion_localConversionOfWeight {β : ℂ} (hβ : β ≠ 0)
    {A B Q : Set ℂ} (h0A : (0 : ℂ) ∈ A) (h0B : (0 : ℂ) ∈ B) {r : ℕ}
    {q : (Fin r → ℂ) → ℂ} (hq : IsWeightFunction β A B Q r q) :
    IsDigitSetConversion β B A (localConversionOfWeight β r q) := by
  classical
  refine ⟨h0A, h0B, fun w hw j ↦ ?_, fun w _ hsupp ↦ ?_⟩
  · let w' : Fin (r + 1) → ℂ := fun i ↦ w (j - i.1)
    have hmem := hq.2.2.2 w' fun _ ↦ hw _
    have h0 : w' 0 = w j := by simp [w']
    have hsucc : (fun i : Fin r ↦ w' i.succ) = fun i : Fin r ↦ w (j - 1 - i.1) := by
      ext i; simp only [w', Fin.val_succ]; congr 1; push_cast; ring
    have hcast : (fun i : Fin r ↦ w' i.castSucc) = fun i : Fin r ↦ w (j - i.1) := by
      ext i; simp [w', Fin.val_castSucc]
    rwa [h0, hsucc, hcast] at hmem
  · let s := hsupp.toFinset
    let S' : Finset ℤ := s.biUnion fun k ↦ Finset.Icc k (k + r)
    let T : Finset ℤ := S' ∪ S'.image (· + 1)
    let c : ℤ → ℂ := fun j ↦ q (fun i : Fin r ↦ w (j - i.1))
    have hc_supp : Function.support c ⊆ (S' : Set ℤ) := fun j hj ↦ by
      by_contra hjS
      have hw0 : (fun i : Fin r ↦ w (j - i.1)) = fun _ ↦ 0 := funext fun i ↦ by
        by_contra hne
        have hmem := (Set.Finite.mem_toFinset hsupp).mpr hne
        exact hjS (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨j - i.1, hmem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
      exact hj (by simp [c, hw0, hq.2.2.1])
    have hsT : Function.support w ⊆ (T : Set ℤ) := fun j hj ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, (Set.Finite.mem_toFinset hsupp).mpr hj, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩))
    have hzT : Function.support (localConversionOfWeight β r q w) ⊆ (T : Set ℤ) := fun j hj ↦ by
      by_contra hjT
      have hwj : w j = 0 := by by_contra hne; exact hjT (hsT (Function.mem_support.mpr hne))
      have hcj : c j = 0 := by
        by_contra hne; exact hjT (Finset.mem_coe.mpr (Finset.mem_union_left _ (hc_supp hne)))
      have hcj1 : c (j - 1) = 0 := by
        by_contra hne
        exact hjT (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j - 1, hc_supp hne, sub_add_cancel j 1⟩)))
      exact hj (by change w j + c (j - 1) - β * c j = 0; rw [hwj, hcj1, hcj]; ring)
    refine ⟨T.finite_toSet.subset hzT, ?_⟩
    rw [evalSeq_eq_sum_of_finite_support hsT, evalSeq_eq_sum_of_finite_support hzT]
    have hsplit : (∑ j ∈ T, localConversionOfWeight β r q w j * β ^ j) =
        (∑ j ∈ T, w j * β ^ j) + ((∑ j ∈ T, c (j - 1) * β ^ j) - ∑ j ∈ T, c j * β ^ (j + 1)) := by
      have hterm : ∀ j ∈ T, localConversionOfWeight β r q w j * β ^ j =
          w j * β ^ j + (c (j - 1) * β ^ j - c j * β ^ (j + 1)) := fun j _ ↦ by
        change (w j + c (j - 1) - β * c j) * β ^ j = _; rw [zpow_add_one₀ hβ j]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hshift1 : ∑ j ∈ T, c (j - 1) * β ^ j = ∑ j ∈ S'.image (· + 1), c (j - 1) * β ^ j :=
      (Finset.sum_subset Finset.subset_union_right fun j _ hj_not ↦ by
        have hcj : c (j - 1) = 0 := by
          by_contra hne
          exact hj_not (Finset.mem_image.mpr ⟨j - 1, hc_supp hne, sub_add_cancel j 1⟩)
        simp [hcj]).symm
    have hshift2 : ∑ j ∈ T, c j * β ^ (j + 1) = ∑ j ∈ S', c j * β ^ (j + 1) :=
      (Finset.sum_subset Finset.subset_union_left fun j _ hj_not ↦ by
        have hcj : c j = 0 := by by_contra hne; exact hj_not (hc_supp hne)
        simp [hcj]).symm
    have hshift_eq : ∑ j ∈ T, c (j - 1) * β ^ j = ∑ j ∈ T, c j * β ^ (j + 1) := by
      rw [hshift1, hshift2, Finset.sum_image fun a _ b _ hab ↦ add_right_cancel hab]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsplit, hshift_eq, sub_self, add_zero]

/-- For `β ≠ 0`, `0 ∈ A`, and `0 ∈ B`, a weight function induces a parallel conversion `B → A`. -/
theorem isParallelConversion_localConversionOfWeight {β : ℂ} (hβ : β ≠ 0)
    {A B Q : Set ℂ} (h0A : (0 : ℂ) ∈ A) (h0B : (0 : ℂ) ∈ B) {r : ℕ}
    {q : (Fin r → ℂ) → ℂ} (hq : IsWeightFunction β A B Q r q) :
    IsParallelConversion β B A (localConversionOfWeight β r q) :=
  ⟨isDigitSetConversion_localConversionOfWeight hβ h0A h0B hq,
    r + 1, r, 0, rfl, isLocalWith_localConversionOfWeight hq⟩

/-- For `β ≠ 0` and `0 ∈ A`, any weight function for `(β, A)` on `A + A` yields parallel addition
with zero anticipation. -/
theorem allowsParallelAdditionZeroAnticipation_of_weightFunction {β : ℂ} (hβ : β ≠ 0)
    {A Q : Set ℂ} (h0A : (0 : ℂ) ∈ A) {r : ℕ} {q : (Fin r → ℂ) → ℂ}
    (hq : IsWeightFunction β A (A + A) Q r q) :
    AllowsParallelAdditionZeroAnticipation β A :=
  ⟨localConversionOfWeight β r q, r,
    isDigitSetConversion_localConversionOfWeight hβ h0A (by simpa using Set.add_mem_add h0A h0A) hq,
    isLocalWith_localConversionOfWeight hq⟩

end Papers.arxiv_1801_01062

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Dragomir Z. Djokovic, Ilias
   Kotsireas, Vijay Ganesh, "A SAT+CAS Approach to Finding Good Matrices: New Examples and
   Counterexamples", arXiv:1811.05094v1 (2018-11-13), https://arxiv.org/abs/1811.05094v1, DOI:
   https://doi.org/10.1609/aaai.v33i01.33011435. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_05094.Equivalence
public import Papers.arxiv_1811_05094.ProductTheorem
public import Papers.arxiv_1811_05094.SatEncoding

/-!
# Concrete Witnesses, Equivalence-Class Counts, Order-69 Sums, and Discrepancy Counterexamples

Concrete good-matrix witnesses, equivalence-class counts `#G_n`, the order-`69` three-squares
classification, and concrete counterexamples to the statement discrepancies documented in
`README.md` (`## Formalization Notes`) from Bright, Đoković, Kotsireas, and Ganesh
(`arXiv:1811.05094v1`).

## Main declarations

- **Class counts (`#G_n`, Table 1)**: `goodEquivSetoid`, `goodMatrixClassCount`,
  `one_le_goodMatrixClassCount_of_exists`.
- **Orders `1`, `3`, `27`, `57`**: `good1Quad`, `good3Quad` (`#G_1 = #G_3 = 1`, unreversed
  non-good `not_isGoodQuadruple_rowCirculant_good3Quad`, `12 × 12` skew Hadamard), `pmSeq`,
  `good27Quad` (`108 × 108` skew Hadamard), `good57Quad` (`228 × 228` skew Hadamard).
- **Order `69` Step 1**: `sum_three_sq_eq_275_nonneg_iff`, `step1_n69_classification`,
  `IsGoodDefiningRows.n69_rowSum_classification`.
- **Discrepancy counterexamples**: `erratum1_counterexample_n3`, `erratum1_counterexample_n27`,
  `not_forall_cor_parity_third`, `not_forall_line756_even_true`, `erratum2_counterexample_n27`,
  `not_forall_parity5ClausesEvenNeg_off_third`, `erratum3_counterexample_n3`,
  `erratum3_counterexample_n27`, `not_forall_compressed_paf_zero_lt_n`.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`):
  - Section 2 (lines 236–240, circulant vs. unreversed good matrices): `isCirculantGood_good3Quad`,
    `not_isGoodQuadruple_rowCirculant_good3Quad`, `isSkewHadamard_williamsonMatrix_good3Quad`.
  - Section 5 Table 1 (`#G_n`, lines 883–905): `goodEquivSetoid`, `goodMatrixClassCount`,
    `goodMatrixClassCount_one`, `goodMatrixClassCount_three`.
  - Section 2 / Section 4 Step 1 (`n = 69`, lines 325–339, 646–649):
    `sum_three_sq_eq_275_nonneg_iff`, `step1_n69_classification`,
    `IsGoodDefiningRows.n69_rowSum_classification`.
  - Section 5 Figure 1 (lines 912–923, orders `27` and `57`): `good27Quad`, `good57Quad` and their
    goodness, row-sum, normalization, skew-Hadamard, and class-count theorems.

## Formalization notes

See `README.md` (`## Formalization Notes`, Notes 1–3) for full details on the three statement
discrepancies witnessed here:
- Note 1 (Corollary 8 `n = 3m` clause and line 756 prose, `good.tex` lines 400, 756, 1079–1087):
  `erratum1_counterexample_n3`, `erratum1_counterexample_n27`, `not_forall_cor_parity_third`,
  `not_forall_line756_even_true`.
- Note 2 (Section 4 Step 4 length-5 parity CNF off the third index, `good.tex` lines 768–769):
  `erratum2_counterexample_n27`, `not_forall_parity5ClausesEvenNeg_off_third`.
- Note 3 (Section 4 Optimizations compressed PAF lag range, `good.tex` lines 836–838):
  `erratum3_counterexample_n3`, `erratum3_counterexample_n27`,
  `not_forall_compressed_paf_zero_lt_n`.
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix
open scoped BigOperators

/-! ### Equivalence Classes and `#G_n` -/

section ClassCount

/-- Equivalence setoid induced by `GoodEquiv` on good defining-row quadruples of order `n`. -/
def goodEquivSetoid (n : ℕ) [NeZero n] :
    Setoid { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 } where
  r q₁ q₂ := GoodEquiv q₁.1 q₂.1
  iseqv := ⟨fun q ↦ GoodEquiv.refl q.1, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

theorem goodEquivSetoid_def (n : ℕ) [NeZero n]
    (q₁ q₂ : { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 }) :
    (goodEquivSetoid n).r q₁ q₂ = GoodEquiv q₁.1 q₂.1 := by rfl

@[simp, grind =]
theorem goodEquivSetoid_r_iff (n : ℕ) [NeZero n]
    (q₁ q₂ : { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 }) :
    (goodEquivSetoid n).r q₁ q₂ ↔ GoodEquiv q₁.1 q₂.1 := by rfl

/-- Number of `GoodEquiv` classes `#G_n` of good defining-row quadruples of order `n`. -/
noncomputable def goodMatrixClassCount (n : ℕ) [NeZero n] : ℕ :=
  Nat.card (Quotient (goodEquivSetoid n))

theorem goodMatrixClassCount_def (n : ℕ) [NeZero n] :
    goodMatrixClassCount n = Nat.card (Quotient (goodEquivSetoid n)) := by rfl

private lemma finite_goodDefiningRows (n : ℕ) :
    Finite { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 } := by
  let f : { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 } → (Fin 4 → Fin n → Bool) :=
    fun q r j ↦ decide (![q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2] r j = 1)
  refine Finite.of_injective f ?_
  intro ⟨⟨a₁, b₁, c₁, d₁⟩, h₁⟩ ⟨⟨a₂, b₂, c₂, d₂⟩, h₂⟩ heq
  have hentry : ∀ {x y : Fin n → ℤ}, IsPmOneSeq x → IsPmOneSeq y →
      (∀ j : Fin n, decide (x j = 1) = decide (y j = 1)) → x = y := by
    intro x y hx hy hdec; rw [isPmOneSeq_iff] at hx hy; ext j
    have hdj := hdec j; rcases hx j with h1 | h1 <;> rcases hy j with h2 | h2 <;> simp_all
  have ha := hentry h₁.isPmOneSeq_first h₂.isPmOneSeq_first fun j ↦ congrFun (congrFun heq 0) j
  have hb := hentry h₁.isPmOneSeq_second h₂.isPmOneSeq_second fun j ↦ congrFun (congrFun heq 1) j
  have hc := hentry h₁.isPmOneSeq_third h₂.isPmOneSeq_third fun j ↦ congrFun (congrFun heq 2) j
  have hd := hentry h₁.isPmOneSeq_fourth h₂.isPmOneSeq_fourth fun j ↦ congrFun (congrFun heq 3) j
  subst ha hb hc hd; rfl

/-- Any witness of good defining rows of order `n` yields `1 ≤ goodMatrixClassCount n`. -/
theorem one_le_goodMatrixClassCount_of_exists {n : ℕ} [NeZero n]
    (h : ∃ a b c d : Fin n → ℤ, IsGoodDefiningRows a b c d) :
    1 ≤ goodMatrixClassCount n := by
  rcases h with ⟨a, b, c, d, hgood⟩
  have : Finite { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 } := finite_goodDefiningRows n
  have : Finite (Quotient (goodEquivSetoid n)) := Finite.of_surjective _ Quotient.mk_surjective
  have : Nonempty (Quotient (goodEquivSetoid n)) :=
    ⟨Quotient.mk (goodEquivSetoid n) ⟨(a, b, c, d), hgood⟩⟩
  rw [goodMatrixClassCount_def]; exact Nat.card_pos

end ClassCount

/-! ### Fast Kernel Checker for Boolean-Encoded `{±1}`-Sequences -/

section FastBoolChecker

/-- Convert a list of booleans (`true ↔ 1`, `false ↔ -1`) into a sequence `Fin n → ℤ`. -/
def pmSeq (L : List Bool) (n : ℕ) : Fin n → ℤ :=
  fun j ↦ if L.getD j.val true then 1 else -1

theorem pmSeq_def (L : List Bool) (n : ℕ) :
    pmSeq L n = fun j ↦ if L.getD j.val true then 1 else -1 := by rfl

@[simp, grind =]
theorem pmSeq_apply (L : List Bool) (n : ℕ) (j : Fin n) :
    pmSeq L n j = if L.getD j.val true then 1 else -1 := by rfl

private lemma pmSeq_isPmOneSeq (L : List Bool) (n : ℕ) : IsPmOneSeq (pmSeq L n) := by
  rw [isPmOneSeq_iff]; intro j; rw [pmSeq_apply]; split_ifs <;> simp

private lemma bool_pm_eq_iff (b₁ b₂ : Bool) :
    ((if b₁ then (1 : ℤ) else -1) = (if b₂ then 1 else -1)) ↔ (b₁ == b₂) = true := by
  cases b₁ <;> cases b₂ <;> decide

private lemma bool_pm_neg_eq_iff (b₁ b₂ : Bool) :
    ((if b₁ then (1 : ℤ) else -1) = -(if b₂ then 1 else -1)) ↔ (b₁ != b₂) = true := by
  cases b₁ <;> cases b₂ <;> decide

private lemma fin_foldl_and_eq_true (m : ℕ) (p : Fin m → Bool) :
    ∀ init : Bool, Fin.foldl m (fun acc i ↦ acc && p i) init = true ↔
      init = true ∧ ∀ i : Fin m, p i = true := by
  induction m with
  | zero => intro init; simp [Fin.foldl_zero]
  | succ m ih =>
    intro init
    rw [Fin.foldl_succ, ih (fun i ↦ p i.succ) (init && p 0), Bool.and_eq_true, Fin.forall_fin_succ]
    tauto

private lemma fin_foldl_add_nat_eq_sum (m : ℕ) (f : Fin m → ℕ) :
    ∀ init : ℕ, Fin.foldl m (fun acc i ↦ acc + f i) init = init + ∑ i : Fin m, f i := by
  induction m with
  | zero => intro init; simp [Fin.foldl_zero]
  | succ m ih =>
    intro init
    rw [Fin.foldl_succ, ih (fun i ↦ f i.succ) (init + f 0), Fin.sum_univ_succ]; omega

private def checkSkewBool (La : List Bool) (n : ℕ) : Bool :=
  La.getD 0 true &&
    Fin.foldl (n / 2)
      (fun acc i ↦ acc && (La.getD (i.val + 1) true != La.getD (n - (i.val + 1)) true)) true

private def checkSymmBool (L : List Bool) (n : ℕ) : Bool :=
  Fin.foldl (n / 2)
    (fun acc i ↦ acc && (L.getD (i.val + 1) true == L.getD (n - (i.val + 1)) true)) true

private def matchCountBool (L : List Bool) (n k : ℕ) : ℕ :=
  Fin.foldl n
    (fun acc j ↦ acc + if L.getD j.val true == L.getD ((j.val + k) % n) true then 1 else 0) 0

private def checkPafHalfBool (La Lb Lc Ld : List Bool) (n : ℕ) : Bool :=
  Fin.foldl (n / 2)
    (fun acc i ↦ acc && (matchCountBool La n (i.val + 1) + matchCountBool Lb n (i.val + 1) +
      matchCountBool Lc n (i.val + 1) + matchCountBool Ld n (i.val + 1) == 2 * n)) true

private def checkGoodBool (La Lb Lc Ld : List Bool) (n : ℕ) : Bool :=
  checkSkewBool La n && checkSymmBool Lb n && checkSymmBool Lc n && checkSymmBool Ld n &&
    checkPafHalfBool La Lb Lc Ld n

private lemma isSymmSeq_pmSeq_of_checkSymmBool {n : ℕ} (hn : Odd n) {L : List Bool}
    (h : checkSymmBool L n = true) : IsSymmSeq (pmSeq L n) := by
  rw [checkSymmBool, fin_foldl_and_eq_true] at h
  refine (isSymmSeq_iff_half hn).mpr fun i _ hi1 h2i ↦ ?_
  have hi_lt : i - 1 < n / 2 := by obtain ⟨m, rfl⟩ := hn; omega
  have heq := h.2 ⟨i - 1, hi_lt⟩
  have hidx : (⟨i - 1, hi_lt⟩ : Fin (n / 2)).val + 1 = i := by dsimp; omega
  rw [hidx] at heq; simpa only [pmSeq_apply, bool_pm_eq_iff] using heq

private lemma seqPAF_pmSeq_eq {n : ℕ} [NeZero n] (L : List Bool) (k : ℕ) :
    seqPAF (pmSeq L n) (k : ℤ) = 2 * (matchCountBool L n k : ℤ) - (n : ℤ) := by
  rw [seqPAF_natCast, matchCountBool, fin_foldl_add_nat_eq_sum, zero_add, Nat.cast_sum]
  have hn_sum : (n : ℤ) = ∑ _j : Fin n, (1 : ℤ) := by simp
  rw [Finset.mul_sum, hn_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pmSeq_apply]
  cases L.getD j.val true <;> cases L.getD ((j.val + k) % n) true <;> decide

private lemma seqRowSum_pmSeq_eq {n : ℕ} (L : List Bool) :
    seqRowSum (pmSeq L n) = 2 * ((Fin.foldl n
      (fun acc j ↦ acc + if L.getD j.val true then (1 : ℕ) else 0) 0 : ℕ) : ℤ) - n := by
  rw [seqRowSum_def, fin_foldl_add_nat_eq_sum, zero_add, Nat.cast_sum]
  have hn_sum : (n : ℤ) = ∑ _j : Fin n, (1 : ℤ) := by simp
  rw [Finset.mul_sum, hn_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pmSeq_apply]; cases L.getD j.val true <;> decide

private lemma seqPAF_sub_self_nat {n : ℕ} [NeZero n] (x : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    seqPAF x ((n - k : ℕ) : ℤ) = seqPAF x (k : ℤ) := by
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
  have hmod : (((n : ℤ) - (k : ℤ)) % (n : ℤ)) = (-(k : ℤ)) % (n : ℤ) := by
    rw [sub_eq_add_neg, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
  rw [hcast, ← seqPAF_emod, hmod, seqPAF_emod, seqPAF_neg]

private lemma isGoodDefiningRows_pmSeq_of_checkGoodBool {n : ℕ} (hn : Odd n)
    {La Lb Lc Ld : List Bool} (h : checkGoodBool La Lb Lc Ld n = true) :
    IsGoodDefiningRows (pmSeq La n) (pmSeq Lb n) (pmSeq Lc n) (pmSeq Ld n) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  simp only [checkGoodBool, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hsk, hsyb⟩, hsyc⟩, hsyd⟩, hpaf⟩
  rw [isGoodDefiningRows_iff_seqPAF]
  refine ⟨pmSeq_isPmOneSeq La n, pmSeq_isPmOneSeq Lb n, pmSeq_isPmOneSeq Lc n,
    pmSeq_isPmOneSeq Ld n, ?_, isSymmSeq_pmSeq_of_checkSymmBool hn hsyb,
    isSymmSeq_pmSeq_of_checkSymmBool hn hsyc, isSymmSeq_pmSeq_of_checkSymmBool hn hsyd, ?_⟩
  · rw [checkSkewBool, Bool.and_eq_true, fin_foldl_and_eq_true] at hsk
    refine (isSkewSeq_iff_half hn).mpr ⟨by rw [pmSeq_apply, hsk.1]; rfl, fun i _ hi1 h2i ↦ ?_⟩
    have hi_lt : i - 1 < n / 2 := by obtain ⟨m, rfl⟩ := hn; omega
    have hne := hsk.2.2 ⟨i - 1, hi_lt⟩
    have hidx : (⟨i - 1, hi_lt⟩ : Fin (n / 2)).val + 1 = i := by dsimp; omega
    rw [hidx] at hne; simpa only [pmSeq_apply, bool_pm_neg_eq_iff] using hne
  · rw [checkPafHalfBool, fin_foldl_and_eq_true] at hpaf
    intro k
    by_cases hk0 : k.val = 0
    · simp only [hk0, Nat.cast_zero, ↓reduceIte]
      rw [(pmSeq_isPmOneSeq La n).seqPAF_zero, (pmSeq_isPmOneSeq Lb n).seqPAF_zero,
        (pmSeq_isPmOneSeq Lc n).seqPAF_zero, (pmSeq_isPmOneSeq Ld n).seqPAF_zero]; ring
    · simp only [hk0, ↓reduceIte]
      have hk_ne2 : 2 * k.val ≠ n := by obtain ⟨m, rfl⟩ := hn; omega
      let k' : ℕ := if 2 * k.val < n then k.val else n - k.val
      have hk'_lt : k' - 1 < n / 2 := by obtain ⟨m, rfl⟩ := hn; dsimp [k']; split_ifs <;> omega
      have hidx : (⟨k' - 1, hk'_lt⟩ : Fin (n / 2)).val + 1 = k' := by
        dsimp [k']; split_ifs <;> omega
      have hcnt : matchCountBool La n k' + matchCountBool Lb n k' +
          matchCountBool Lc n k' + matchCountBool Ld n k' = 2 * n := by
        have hp := hpaf.2 ⟨k' - 1, hk'_lt⟩; rwa [hidx, beq_iff_eq] at hp
      have hpaf_k' : ∀ L : List Bool, seqPAF (pmSeq L n) (k.val : ℤ) =
          seqPAF (pmSeq L n) (k' : ℤ) := fun L ↦ by
        dsimp [k']; split_ifs; exacts [rfl, (seqPAF_sub_self_nat (pmSeq L n) k.isLt.le).symm]
      rw [hpaf_k' La, hpaf_k' Lb, hpaf_k' Lc, hpaf_k' Ld, seqPAF_pmSeq_eq, seqPAF_pmSeq_eq,
        seqPAF_pmSeq_eq, seqPAF_pmSeq_eq]
      have hcntZ : (matchCountBool La n k' : ℤ) + (matchCountBool Lb n k' : ℤ) +
          (matchCountBool Lc n k' : ℤ) + (matchCountBool Ld n k' : ℤ) = 2 * (n : ℤ) := by
        exact_mod_cast hcnt
      linarith

end FastBoolChecker

/-! ### Order `n = 1` and Order `n = 3` (`#G_1 = 1`, `#G_3 = 1`, and Non-Good Unreversed) -/

section OrderOneAndThree

/-- Canonical quadruple of good defining rows of order `1`. -/
def good1Quad : (Fin 1 → ℤ) × (Fin 1 → ℤ) × (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
  (![1], ![1], ![1], ![1])

theorem good1Quad_def :
    good1Quad = ((![1], ![1], ![1], ![1]) :
      (Fin 1 → ℤ) × (Fin 1 → ℤ) × (Fin 1 → ℤ) × (Fin 1 → ℤ)) := by rfl

/-- `good1Quad` satisfies `IsGoodDefiningRows`. -/
theorem isGoodDefiningRows_good1Quad :
    IsGoodDefiningRows good1Quad.1 good1Quad.2.1 good1Quad.2.2.1 good1Quad.2.2.2 := by
  rw [good1Quad_def, isGoodDefiningRows_iff_seqPAF]; simp only [isPmOneSeq_iff]
  refine ⟨fun j ↦ by fin_cases j; exact Or.inl rfl, fun j ↦ by fin_cases j; exact Or.inl rfl,
    fun j ↦ by fin_cases j; exact Or.inl rfl, fun j ↦ by fin_cases j; exact Or.inl rfl,
    isSkewSeq_iff.mpr ⟨rfl, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩,
    isSymmSeq_iff.mpr fun j ↦ by simp [Subsingleton.elim j 0],
    isSymmSeq_iff.mpr fun j ↦ by simp [Subsingleton.elim j 0],
    isSymmSeq_iff.mpr fun j ↦ by simp [Subsingleton.elim j 0], fun k ↦ by fin_cases k; decide⟩

/-- The unreversed row-circulant quadruple of `good1Quad` satisfies `IsGoodQuadruple`. -/
theorem isGoodQuadruple_good1Quad :
    IsGoodQuadruple (rowCirculant good1Quad.1) (rowCirculant good1Quad.2.1)
      (rowCirculant good1Quad.2.2.1) (rowCirculant good1Quad.2.2.2) := by
  have hrev : ∀ x : Fin 1 → ℤ, reverseRows (rowCirculant x) = rowCirculant x := fun x ↦ by
    ext i j; simp [reverseRows_apply, Subsingleton.elim (Fin.rev i) i]
  simpa only [hrev] using isGoodDefiningRows_good1Quad.isCirculantGood.isGoodQuadruple_reverseRows

/-- `williamsonMatrix` on the unreversed `good1Quad` matrices gives a `4 × 4` skew Hadamard. -/
theorem isSkewHadamard_williamsonMatrix_good1Quad :
    (williamsonMatrix (rowCirculant good1Quad.1) (rowCirculant good1Quad.2.1)
      (rowCirculant good1Quad.2.2.1) (rowCirculant good1Quad.2.2.2)).IsSkewHadamard :=
  isGoodQuadruple_good1Quad.isSkewHadamard_williamsonMatrix

/-- Every quadruple of good defining rows of order `1` is `GoodEquiv` to `good1Quad`. -/
theorem goodEquiv_good1Quad_of_isGoodDefiningRows {a b c d : Fin 1 → ℤ}
    (h : IsGoodDefiningRows a b c d) : GoodEquiv (a, b, c, d) good1Quad := by
  obtain ⟨b', c', d', heq, hnorm, hgood'⟩ :=
    GoodEquiv.isNormalizedSearchQuadruple_exists (by decide : Odd 1) h
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  have heq1 : ∀ {x : Fin 1 → ℤ}, x 0 = 1 → x = ![1] := fun hx ↦ by ext j; fin_cases j; exact hx
  have h0eq : (⟨0, (by decide : Odd 1).pos⟩ : Fin 1) = 0 := rfl
  have hq : (a, b', c', d') = good1Quad := by
    rw [good1Quad_def]
    exact Prod.ext (heq1 (isSkewSeq_iff.mp hgood'.isSkewSeq_first).1)
      (Prod.ext (heq1 (h0eq ▸ hnorm.2.2.2.2.2.2.2.2.1))
        (Prod.ext (heq1 (h0eq ▸ hnorm.2.2.2.2.2.2.2.2.2.1))
          (heq1 (h0eq ▸ hnorm.2.2.2.2.2.2.2.2.2.2))))
  rwa [hq] at heq

/-- `#G_1 = 1`: there is a unique `GoodEquiv` class of good defining rows of order `1`. -/
theorem goodMatrixClassCount_one : goodMatrixClassCount 1 = 1 := by
  rw [goodMatrixClassCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q₁ q₂ ↦ ?_⟩,
    ⟨Quotient.mk (goodEquivSetoid 1) ⟨good1Quad, isGoodDefiningRows_good1Quad⟩⟩⟩
  induction q₁ using Quotient.inductionOn with
  | h q₁ => induction q₂ using Quotient.inductionOn with
    | h q₂ => exact Quotient.sound ((goodEquiv_good1Quad_of_isGoodDefiningRows q₁.2).trans
        (goodEquiv_good1Quad_of_isGoodDefiningRows q₂.2).symm)

/-- Canonical quadruple of good defining rows of order `3` (`good.tex` Table 1). -/
def good3Quad : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
  (![1, 1, -1], ![1, 1, 1], ![1, -1, -1], ![1, -1, -1])

theorem good3Quad_def :
    good3Quad = ((![1, 1, -1], ![1, 1, 1], ![1, -1, -1], ![1, -1, -1]) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ)) := by rfl

/-- `good3Quad` satisfies `IsGoodDefiningRows`. -/
theorem isGoodDefiningRows_good3Quad :
    IsGoodDefiningRows good3Quad.1 good3Quad.2.1 good3Quad.2.2.1 good3Quad.2.2.2 := by
  rw [good3Quad_def, isGoodDefiningRows_iff_seqPAF]; simp only [isPmOneSeq_iff]
  refine ⟨fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide,
    isSkewSeq_iff.mpr ⟨rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩,
    isSymmSeq_iff.mpr (by decide), isSymmSeq_iff.mpr (by decide),
    isSymmSeq_iff.mpr (by decide), fun k ↦ by fin_cases k <;> decide⟩

/-- The row-circulant matrices generated by `good3Quad` satisfy `IsCirculantGood`. -/
theorem isCirculantGood_good3Quad :
    IsCirculantGood (rowCirculant good3Quad.1) (rowCirculant good3Quad.2.1)
      (rowCirculant good3Quad.2.2.1) (rowCirculant good3Quad.2.2.2) :=
  isGoodDefiningRows_good3Quad.isCirculantGood

/-- `williamsonMatrix` on `good3Quad` (with `reverseRows` on `B, C, D`) yields a `12 × 12` skew
Hadamard matrix. -/
theorem isSkewHadamard_williamsonMatrix_good3Quad :
    (williamsonMatrix (rowCirculant good3Quad.1) (reverseRows (rowCirculant good3Quad.2.1))
      (reverseRows (rowCirculant good3Quad.2.2.1))
      (reverseRows (rowCirculant good3Quad.2.2.2))).IsSkewHadamard :=
  isGoodDefiningRows_good3Quad.isSkewHadamard_williamsonMatrix

/-- Counterexample to unreversed circulant good matrices (`good.tex` lines 236–240): the unreversed
row-circulant quadruple of `good3Quad` satisfies `IsCirculantGood` but fails `IsGoodQuadruple`
because `A` and `C` are not amicable. -/
theorem not_isGoodQuadruple_rowCirculant_good3Quad :
    ¬ IsGoodQuadruple (rowCirculant good3Quad.1) (rowCirculant good3Quad.2.1)
      (rowCirculant good3Quad.2.2.1) (rowCirculant good3Quad.2.2.2) := by
  intro h
  have hac := h.areAmicable_ac; rw [Matrix.areAmicable_iff] at hac
  have h01 := congrFun (congrFun hac 0) 1; revert h01; decide

/-- Every quadruple of good defining rows of order `3` is `GoodEquiv` to `good3Quad`. -/
theorem goodEquiv_good3Quad_of_isGoodDefiningRows {a b c d : Fin 3 → ℤ}
    (h : IsGoodDefiningRows a b c d) : GoodEquiv (a, b, c, d) good3Quad := by
  obtain ⟨b', c', d', heq₁, hnorm, hgood₁⟩ :=
    GoodEquiv.isNormalizedSearchQuadruple_exists (by decide : Odd 3) h
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  have ha_sk := isSkewSeq_iff.mp hgood₁.isSkewSeq_first
  have ha0 : a 0 = 1 := ha_sk.1
  have ha2 : a 2 = -a 1 := by
    simpa [show -(2 : Fin 3) = 1 by decide] using ha_sk.2 2 (by decide)
  let σ0 : AddAut (ZMod 3) := AddAut.mulLeft (-1 : (ZMod 3)ˣ)
  let σ : AddAut (ZMod 3) := if a 1 = 1 then 0 else σ0
  let q₂ := autQuad σ (a, b', c', d')
  have heq₂ : GoodEquiv (a, b', c', d') q₂ :=
    goodEquiv_iff.mpr ⟨1, fun _ ↦ false, σ, by rw [negMaskQuad_false, reorderQuad_one]⟩
  have hgood₂ : IsGoodDefiningRows q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 := heq₂.isGoodDefiningRows hgood₁
  have hq₂_a : q₂.1 = ![1, 1, -1] := by
    have hz1 : Matrix.zmodAddAutEquivFin 3 σ0 1 = 2 := by decide
    have hz2 : Matrix.zmodAddAutEquivFin 3 σ0 2 = 1 := by decide
    ext j; rcases isPmOneSeq_iff.mp hgood₁.isPmOneSeq_first 1 with h1 | h1
    · fin_cases j <;> simp [q₂, σ, h1, autQuad_apply, ha0, ha2]
    · fin_cases j <;> simp [q₂, σ, h1, autQuad_apply, autSeq_apply, ha0, ha2, hz1, hz2]
  have h0eq : (⟨0, (by decide : Odd 3).pos⟩ : Fin 3) = 0 := rfl
  have hsym3 : ∀ {x : Fin 3 → ℤ}, IsPmOneSeq x → IsSymmSeq x → x 0 = 1 →
      (x 1 = 1 ∧ x = ![1, 1, 1] ∧ seqRowSum x = 3) ∨
        (x 1 = -1 ∧ x = ![1, -1, -1] ∧ seqRowSum x = -1) := by
    intro x hpm hsy hx0
    have hx2 : x 2 = x 1 := by
      simpa [show -(1 : Fin 3) = 2 by decide] using (isSymmSeq_iff.mp hsy) 1
    rcases isPmOneSeq_iff.mp hpm 1 with h1 | h1
    · left; exact ⟨h1, by ext j; fin_cases j <;> simp [hx0, hx2, h1],
        by simp [seqRowSum_def, Fin.sum_univ_three, hx0, hx2, h1]⟩
    · right; exact ⟨h1, by ext j; fin_cases j <;> simp [hx0, hx2, h1],
        by simp [seqRowSum_def, Fin.sum_univ_three, hx0, hx2, h1]⟩
  have hb0 : q₂.2.1 0 = 1 := by
    simpa [q₂, autQuad_apply, autSeq_zero_index] using h0eq ▸ hnorm.2.2.2.2.2.2.2.2.1
  have hc0 : q₂.2.2.1 0 = 1 := by
    simpa [q₂, autQuad_apply, autSeq_zero_index] using h0eq ▸ hnorm.2.2.2.2.2.2.2.2.2.1
  have hd0 : q₂.2.2.2 0 = 1 := by
    simpa [q₂, autQuad_apply, autSeq_zero_index] using h0eq ▸ hnorm.2.2.2.2.2.2.2.2.2.2
  have liftπ : ∀ π : Equiv.Perm (Fin 3), reorderTriple π q₂.2 = good3Quad.2 →
      GoodEquiv (a, b, c, d) good3Quad := fun π hπ ↦
    (heq₁.trans heq₂).trans (goodEquiv_iff.mpr ⟨π, fun _ ↦ false, 0, by
      rw [negMaskQuad_false, autQuad_zero, reorderQuad_apply]; exact Prod.ext hq₂_a hπ⟩)
  have hsum := hgood₂.sum_seqRowSum_sq_eq (by decide : Odd 3)
  rcases hsym3 hgood₂.isPmOneSeq_second hgood₂.isSymmSeq_second hb0 with
    ⟨_, hbeq, hbs⟩ | ⟨_, hbeq, hbs⟩ <;>
  rcases hsym3 hgood₂.isPmOneSeq_third hgood₂.isSymmSeq_third hc0 with
    ⟨_, hceq, hcs⟩ | ⟨_, hceq, hcs⟩ <;>
  rcases hsym3 hgood₂.isPmOneSeq_fourth hgood₂.isSymmSeq_fourth hd0 with
    ⟨_, hdeq, hds⟩ | ⟨_, hdeq, hds⟩ <;>
  rw [hbs, hcs, hds] at hsum <;> norm_num at hsum
  · exact liftπ 1 (by rw [reorderTriple_one]; exact Prod.ext hbeq (Prod.ext hceq hdeq))
  · exact liftπ (Equiv.swap 0 1) (by
      simp [reorderTriple_apply, hbeq, hceq, hdeq, good3Quad_def, Equiv.swap_apply_def])
  · exact liftπ (Equiv.swap 0 2) (by
      simp [reorderTriple_apply, hbeq, hceq, hdeq, good3Quad_def, Equiv.swap_apply_def])

/-- `#G_3 = 1` (`good.tex` Table 1): there is a unique `GoodEquiv` class of order `3`. -/
theorem goodMatrixClassCount_three : goodMatrixClassCount 3 = 1 := by
  rw [goodMatrixClassCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q₁ q₂ ↦ ?_⟩,
    ⟨Quotient.mk (goodEquivSetoid 3) ⟨good3Quad, isGoodDefiningRows_good3Quad⟩⟩⟩
  induction q₁ using Quotient.inductionOn with
  | h q₁ => induction q₂ using Quotient.inductionOn with
    | h q₂ => exact Quotient.sound ((goodEquiv_good3Quad_of_isGoodDefiningRows q₁.2).trans
        (goodEquiv_good3Quad_of_isGoodDefiningRows q₂.2).symm)

end OrderOneAndThree

/-! ### Figure 1 New Good Matrices (`n = 27` and `n = 57`) -/

section FigureOneWitnesses

private def good27ListA : List Bool :=
  [true, true, true, true, true, true, true, false, false, true, true, true, false, true, false,
   true, false, false, false, true, true, false, false, false, false, false, false]

private def good27ListB : List Bool :=
  [true, false, true, true, false, true, false, false, false, true, false, false, true, true, true,
   true, false, false, true, false, false, false, true, false, true, true, false]

private def good27ListC : List Bool :=
  [true, false, true, true, true, false, false, false, true, false, false, true, false, false,
   false, false, true, false, false, true, false, false, false, true, true, true, false]

private def good27ListD : List Bool :=
  [true, false, false, false, false, true, true, false, true, false, false, false, true, false,
   false, true, false, false, false, true, false, true, true, false, false, false, false]

/-- New quadruple of good defining rows of order `27` (`good.tex` Figure 1, left; rowsums
`[1, -1, -5, -9]`). -/
def good27Quad : (Fin 27 → ℤ) × (Fin 27 → ℤ) × (Fin 27 → ℤ) × (Fin 27 → ℤ) :=
  (pmSeq good27ListA 27, pmSeq good27ListB 27, pmSeq good27ListC 27, pmSeq good27ListD 27)

private lemma checkGoodBool_good27 :
    checkGoodBool good27ListA good27ListB good27ListC good27ListD 27 = true := by decide

/-- `good27Quad` satisfies `IsGoodDefiningRows`. -/
theorem isGoodDefiningRows_good27Quad :
    IsGoodDefiningRows good27Quad.1 good27Quad.2.1 good27Quad.2.2.1 good27Quad.2.2.2 :=
  isGoodDefiningRows_pmSeq_of_checkGoodBool (by decide : Odd 27) checkGoodBool_good27

/-- `good27Quad` lies in the normalized search space (`b 0 = c 0 = d 0 = 1`). -/
theorem isNormalizedSearchQuadruple_good27Quad :
    IsNormalizedSearchQuadruple (by decide : Odd 27)
      good27Quad.1 good27Quad.2.1 good27Quad.2.2.1 good27Quad.2.2.2 := by
  have h := isGoodDefiningRows_good27Quad
  rw [isNormalizedSearchQuadruple_iff]
  exact ⟨h.isPmOneSeq_first, h.isPmOneSeq_second, h.isPmOneSeq_third, h.isPmOneSeq_fourth,
    h.isSkewSeq_first, h.isSymmSeq_second, h.isSymmSeq_third, h.isSymmSeq_fourth,
    by decide, by decide, by decide⟩

/-- `williamsonMatrix` on `good27Quad` produces a `108 × 108` skew Hadamard matrix. -/
theorem isSkewHadamard_williamsonMatrix_good27Quad :
    (williamsonMatrix (rowCirculant good27Quad.1) (reverseRows (rowCirculant good27Quad.2.1))
      (reverseRows (rowCirculant good27Quad.2.2.1))
      (reverseRows (rowCirculant good27Quad.2.2.2))).IsSkewHadamard :=
  isGoodDefiningRows_good27Quad.isSkewHadamard_williamsonMatrix

/-- `1 ≤ goodMatrixClassCount 27`. -/
theorem one_le_goodMatrixClassCount_27 : 1 ≤ goodMatrixClassCount 27 :=
  one_le_goodMatrixClassCount_of_exists ⟨_, _, _, _, isGoodDefiningRows_good27Quad⟩

/-- The defining rows of `good27Quad` have row sums `[1, -1, -5, -9]`. -/
theorem good27Quad_rowSums :
    seqRowSum good27Quad.1 = 1 ∧ seqRowSum good27Quad.2.1 = -1 ∧
      seqRowSum good27Quad.2.2.1 = -5 ∧ seqRowSum good27Quad.2.2.2 = -9 := by
  change seqRowSum (pmSeq good27ListA 27) = 1 ∧ seqRowSum (pmSeq good27ListB 27) = -1 ∧
    seqRowSum (pmSeq good27ListC 27) = -5 ∧ seqRowSum (pmSeq good27ListD 27) = -9
  simp only [seqRowSum_pmSeq_eq]; decide

private def good57ListA : List Bool :=
  [true, false, true, false, false, false, true, true, false, false, true, false, false, true,
   false, true, false, true, true, true, false, false, false, false, false, false, false, true,
   true, false, false, true, true, true, true, true, true, true, false, false, false, true, false,
   true, false, true, true, false, true, true, false, false, true, true, true, false, true]

private def good57ListB : List Bool :=
  [true, true, true, false, true, false, false, true, true, false, false, false, true, false,
   false, false, true, false, false, true, false, true, false, true, true, true, true, false,
   false, false, false, true, true, true, true, false, true, false, true, false, false, true,
   false, false, false, true, false, false, false, true, true, false, false, true, false, true,
   true]

private def good57ListC : List Bool :=
  [true, true, true, true, false, false, false, true, false, false, true, false, false, true,
   false, false, true, false, true, false, true, false, false, false, false, true, true, true,
   false, false, true, true, true, false, false, false, false, true, false, true, false, true,
   false, false, true, false, false, true, false, false, true, false, false, false, true, true,
   true]

private def good57ListD : List Bool :=
  [true, true, true, false, true, true, true, true, true, true, false, false, true, false, true,
   true, true, false, true, false, true, true, false, false, false, false, true, true, false,
   false, true, true, false, false, false, false, true, true, false, true, false, true, true, true,
   false, true, false, false, true, true, true, true, true, true, false, true, true]

/-- New quadruple of good defining rows of order `57` (`good.tex` Figure 1, right; rowsums
`[1, -3, -7, 13]`). -/
def good57Quad : (Fin 57 → ℤ) × (Fin 57 → ℤ) × (Fin 57 → ℤ) × (Fin 57 → ℤ) :=
  (pmSeq good57ListA 57, pmSeq good57ListB 57, pmSeq good57ListC 57, pmSeq good57ListD 57)

private lemma checkGoodBool_good57 :
    checkGoodBool good57ListA good57ListB good57ListC good57ListD 57 = true := by decide

/-- `good57Quad` satisfies `IsGoodDefiningRows`. -/
theorem isGoodDefiningRows_good57Quad :
    IsGoodDefiningRows good57Quad.1 good57Quad.2.1 good57Quad.2.2.1 good57Quad.2.2.2 :=
  isGoodDefiningRows_pmSeq_of_checkGoodBool (by decide : Odd 57) checkGoodBool_good57

/-- `good57Quad` lies in the normalized search space (`b 0 = c 0 = d 0 = 1`). -/
theorem isNormalizedSearchQuadruple_good57Quad :
    IsNormalizedSearchQuadruple (by decide : Odd 57)
      good57Quad.1 good57Quad.2.1 good57Quad.2.2.1 good57Quad.2.2.2 := by
  have h := isGoodDefiningRows_good57Quad
  rw [isNormalizedSearchQuadruple_iff]
  exact ⟨h.isPmOneSeq_first, h.isPmOneSeq_second, h.isPmOneSeq_third, h.isPmOneSeq_fourth,
    h.isSkewSeq_first, h.isSymmSeq_second, h.isSymmSeq_third, h.isSymmSeq_fourth,
    by decide, by decide, by decide⟩

/-- `williamsonMatrix` on `good57Quad` produces a `228 × 228` skew Hadamard matrix. -/
theorem isSkewHadamard_williamsonMatrix_good57Quad :
    (williamsonMatrix (rowCirculant good57Quad.1) (reverseRows (rowCirculant good57Quad.2.1))
      (reverseRows (rowCirculant good57Quad.2.2.1))
      (reverseRows (rowCirculant good57Quad.2.2.2))).IsSkewHadamard :=
  isGoodDefiningRows_good57Quad.isSkewHadamard_williamsonMatrix

/-- `1 ≤ goodMatrixClassCount 57`. -/
theorem one_le_goodMatrixClassCount_57 : 1 ≤ goodMatrixClassCount 57 :=
  one_le_goodMatrixClassCount_of_exists ⟨_, _, _, _, isGoodDefiningRows_good57Quad⟩

/-- The defining rows of `good57Quad` have row sums `[1, -3, -7, 13]`. -/
theorem good57Quad_rowSums :
    seqRowSum good57Quad.1 = 1 ∧ seqRowSum good57Quad.2.1 = -3 ∧
      seqRowSum good57Quad.2.2.1 = -7 ∧ seqRowSum good57Quad.2.2.2 = 13 := by
  change seqRowSum (pmSeq good57ListA 57) = 1 ∧ seqRowSum (pmSeq good57ListB 57) = -3 ∧
    seqRowSum (pmSeq good57ListC 57) = -7 ∧ seqRowSum (pmSeq good57ListD 57) = 13
  simp only [seqRowSum_pmSeq_eq]; decide

end FigureOneWitnesses

/-! ### Order `n = 69` Three-Squares Classification (`good.tex` lines 325–328) -/

section Order69Classification

private lemma sq_mod_four_eq (u : ℕ) : u ^ 2 % 4 = u % 2 := by
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu
  · obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q := ⟨u / 2, by omega⟩
    have hq : (2 * q) ^ 2 = 4 * (q ^ 2) := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
    have hq : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
    omega

private lemma check_three_sq_275_odd :
    ∀ i : Fin 5, ∀ j : Fin 6, ∀ k : Fin 8,
      2 * i.val + 1 ≤ 2 * j.val + 1 → 2 * j.val + 1 ≤ 2 * k.val + 1 →
      (2 * i.val + 1) ^ 2 + (2 * j.val + 1) ^ 2 + (2 * k.val + 1) ^ 2 = 275 →
      (2 * i.val + 1 = 1 ∧ 2 * j.val + 1 = 7 ∧ 2 * k.val + 1 = 15) ∨
        (2 * i.val + 1 = 5 ∧ 2 * j.val + 1 = 5 ∧ 2 * k.val + 1 = 15) ∨
        (2 * i.val + 1 = 5 ∧ 2 * j.val + 1 = 9 ∧ 2 * k.val + 1 = 13) := by
  decide

/-- Nonnegative ordered three-squares classification for `4 * 69 - 1 = 275` (`good.tex` lines
325–328). -/
theorem sum_three_sq_eq_275_nonneg_iff {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    x ^ 2 + y ^ 2 + z ^ 2 = 4 * 69 - 1 ↔
      (x, y, z) ∈ ({(1, 7, 15), (5, 5, 15), (5, 9, 13)} : Set (ℕ × ℕ × ℕ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hsum
    have h275 : x ^ 2 + y ^ 2 + z ^ 2 = 275 := by omega
    have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 3 := by rw [h275]
    rw [Nat.add_mod, Nat.add_mod (x ^ 2), sq_mod_four_eq x, sq_mod_four_eq y,
      sq_mod_four_eq z] at hmod
    have hx_odd : x % 2 = 1 := by omega
    have hy_odd : y % 2 = 1 := by omega
    have hz_odd : z % 2 = 1 := by omega
    have hx10 : x < 10 := by nlinarith
    have hy12 : y < 12 := by nlinarith
    have hz17 : z < 17 := by nlinarith
    have hres := check_three_sq_275_odd ⟨x / 2, by omega⟩ ⟨y / 2, by omega⟩ ⟨z / 2, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
      (by dsimp; rw [show 2 * (x / 2) + 1 = x by omega, show 2 * (y / 2) + 1 = y by omega,
        show 2 * (z / 2) + 1 = z by omega]; exact h275)
    simpa [show 2 * (x / 2) + 1 = x by omega, show 2 * (y / 2) + 1 = y by omega,
      show 2 * (z / 2) + 1 = z by omega] using hres
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- Step 1 classification for `n = 69` (`good.tex` lines 325–339, 646–649): under Lemma 5
(`x ≡ y ≡ z ≡ 69 [ZMOD 4]`) and `|x| ≤ |y| ≤ |z|`, the solutions to `x^2 + y^2 + z^2 = 4 * 69 - 1`
are exactly `(1, -7, -15)`, `(5, 5, -15)`, and `(5, 9, 13)`. -/
theorem step1_n69_classification {x y z : ℤ}
    (hx : x ≡ (69 : ℤ) [ZMOD 4]) (hy : y ≡ (69 : ℤ) [ZMOD 4]) (hz : z ≡ (69 : ℤ) [ZMOD 4])
    (hxy : x.natAbs ≤ y.natAbs) (hyz : y.natAbs ≤ z.natAbs) :
    x ^ 2 + y ^ 2 + z ^ 2 = 4 * 69 - 1 ↔
      (x, y, z) ∈ ({(1, -7, -15), (5, 5, -15), (5, 9, 13)} : Set (ℤ × ℤ × ℤ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hsum
    have hnat : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = 4 * 69 - 1 := by
      zify; simp only [sq_abs]; exact hsum
    have hmem := (sum_three_sq_eq_275_nonneg_iff hxy hyz).mp hnat
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    have hsign : ∀ {u : ℤ} {k : ℕ}, u.natAbs = k →
        (u = (k : ℤ) ∨ u = -(k : ℤ)) := fun {u k} h ↦ Int.natAbs_eq_iff.mp h
    change x % 4 = (69 : ℤ) % 4 at hx
    change y % 4 = (69 : ℤ) % 4 at hy
    change z % 4 = (69 : ℤ) % 4 at hz
    rcases hmem with ⟨hx1, hy1, hz1⟩ | ⟨hx1, hy1, hz1⟩ | ⟨hx1, hy1, hz1⟩ <;>
      rcases hsign hx1 with hxv | hxv <;> rcases hsign hy1 with hyv | hyv <;>
      rcases hsign hz1 with hzv | hzv <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- Any normalized good defining-row quadruple of order `69` with ordered row-sum magnitudes has
row sums `(seqRowSum b, seqRowSum c, seqRowSum d)` in `{(1, -7, -15), (5, 5, -15), (5, 9, 13)}`. -/
theorem IsGoodDefiningRows.n69_rowSum_classification {a b c d : Fin 69 → ℤ}
    (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, by decide⟩ = 1) (hc0 : c ⟨0, by decide⟩ = 1) (hd0 : d ⟨0, by decide⟩ = 1)
    (hbc : (seqRowSum b).natAbs ≤ (seqRowSum c).natAbs)
    (hcd : (seqRowSum c).natAbs ≤ (seqRowSum d).natAbs) :
    (seqRowSum b, seqRowSum c, seqRowSum d) ∈
      ({(1, -7, -15), (5, 5, -15), (5, 9, 13)} : Set (ℤ × ℤ × ℤ)) := by
  have hn : Odd 69 := by decide
  have hdio := h.sum_seqRowSum_sq_eq hn
  have ⟨hmodb, hmodc, hmodd⟩ := h.seqRowSum_modEq_four hn hb0 hc0 hd0
  exact (step1_n69_classification hmodb hmodc hmodd hbc hcd).mp (by simpa using hdio)

end Order69Classification

/-! ### Concrete Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Concrete Formalization Note 1 witness at `n = 3, m = 1` (`good3Quad`): instantiates `Odd 3`,
`3 = 3 * 1`, `IsGoodDefiningRows`, and `b 0 = c 0 = d 0 = 1`, with `barZMod2 b_1 + barZMod2 c_1 +
barZMod2 d_1 = 0 ≠ 1` and odd `1`-count (`= 1`) in `[b_1, c_1, d_1]`, refuting `good.tex` lines
400, 756, and 1079–1087. -/
theorem erratum1_counterexample_n3 :
    Odd 3 ∧ 3 = 3 * 1 ∧
      IsGoodDefiningRows good3Quad.1 good3Quad.2.1 good3Quad.2.2.1 good3Quad.2.2.2 ∧
      good3Quad.2.1 ⟨0, by decide⟩ = 1 ∧ good3Quad.2.2.1 ⟨0, by decide⟩ = 1 ∧
      good3Quad.2.2.2 ⟨0, by decide⟩ = 1 ∧
      barZMod2 (good3Quad.2.1 ⟨1, by decide⟩) + barZMod2 (good3Quad.2.2.1 ⟨1, by decide⟩) +
        barZMod2 (good3Quad.2.2.2 ⟨1, by decide⟩) = 0 ∧
      barZMod2 (good3Quad.2.1 ⟨1, by decide⟩) + barZMod2 (good3Quad.2.2.1 ⟨1, by decide⟩) +
        barZMod2 (good3Quad.2.2.2 ⟨1, by decide⟩) ≠ 1 ∧
      Odd ([good3Quad.2.1 ⟨1, by decide⟩, good3Quad.2.2.1 ⟨1, by decide⟩,
        good3Quad.2.2.2 ⟨1, by decide⟩].count 1) := by
  refine ⟨by decide, rfl, isGoodDefiningRows_good3Quad, rfl, rfl, rfl, by decide, by decide, ?_⟩
  decide

/-- Concrete Formalization Note 1 witness at `n = 27, m = 9` (`good27Quad`): instantiates `Odd 27`,
`27 = 3 * 9`, `IsGoodDefiningRows`, and `b 0 = c 0 = d 0 = 1`, with `barZMod2 b_9 + barZMod2 c_9 +
barZMod2 d_9 = 0 ≠ 1` and odd `1`-count (`= 1`) in `[b_9, c_9, d_9]`. -/
theorem erratum1_counterexample_n27 :
    Odd 27 ∧ 27 = 3 * 9 ∧
      IsGoodDefiningRows good27Quad.1 good27Quad.2.1 good27Quad.2.2.1 good27Quad.2.2.2 ∧
      good27Quad.2.1 ⟨0, by decide⟩ = 1 ∧ good27Quad.2.2.1 ⟨0, by decide⟩ = 1 ∧
      good27Quad.2.2.2 ⟨0, by decide⟩ = 1 ∧
      barZMod2 (good27Quad.2.1 ⟨9, by decide⟩) + barZMod2 (good27Quad.2.2.1 ⟨9, by decide⟩) +
        barZMod2 (good27Quad.2.2.2 ⟨9, by decide⟩) = 0 ∧
      barZMod2 (good27Quad.2.1 ⟨9, by decide⟩) + barZMod2 (good27Quad.2.2.1 ⟨9, by decide⟩) +
        barZMod2 (good27Quad.2.2.2 ⟨9, by decide⟩) ≠ 1 ∧
      Odd ([good27Quad.2.1 ⟨9, by decide⟩, good27Quad.2.2.1 ⟨9, by decide⟩,
        good27Quad.2.2.2 ⟨9, by decide⟩].count 1) := by
  refine ⟨by decide, rfl, isGoodDefiningRows_good27Quad, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  decide

/-- Literal refutation of the `n = 3m` clause of Corollary 8 (`good.tex` lines 400, 1079–1087). -/
theorem not_forall_cor_parity_third :
    ¬ ∀ {n m : ℕ} (hn : Odd n) (_ : n = 3 * m) {a b c d : Fin n → ℤ},
      IsGoodDefiningRows a b c d →
      b ⟨0, hn.pos⟩ = 1 → c ⟨0, hn.pos⟩ = 1 → d ⟨0, hn.pos⟩ = 1 →
      barZMod2 (b ⟨m, by have := hn.pos; omega⟩) +
        barZMod2 (c ⟨m, by have := hn.pos; omega⟩) +
        barZMod2 (d ⟨m, by have := hn.pos; omega⟩) = 1 := by
  intro h
  rcases erratum1_counterexample_n3 with ⟨hn, hnm, hgood, hb0, hc0, hd0, _, hne, _⟩
  exact hne (h hn hnm hgood hb0 hc0 hd0)

/-- Literal refutation of `good.tex` line 756 prose claiming an even number of `{b_m, c_m, d_m}`
are `true` (`1`). -/
theorem not_forall_line756_even_true :
    ¬ ∀ {n m : ℕ} (hn : Odd n) (_ : n = 3 * m) {a b c d : Fin n → ℤ},
      IsGoodDefiningRows a b c d →
      b ⟨0, hn.pos⟩ = 1 → c ⟨0, hn.pos⟩ = 1 → d ⟨0, hn.pos⟩ = 1 →
      Even ([b ⟨m, by have := hn.pos; omega⟩, c ⟨m, by have := hn.pos; omega⟩,
        d ⟨m, by have := hn.pos; omega⟩].count 1) := by
  intro h
  rcases erratum1_counterexample_n3 with ⟨hn, hnm, hgood, hb0, hc0, hd0, _, _, hodd⟩
  exact Nat.not_even_iff_odd.mpr hodd (h hn hnm hgood hb0 hc0 hd0)

/-- Concrete Formalization Note 2 witness at `n = 27, k = 1` (`good27Quad`, off the third index
`k ≠ 9`): `encodeQuad good27Quad` decodes to `good27Quad`, satisfies the repaired odd-negated
length-5 parity CNF at `k = 1`, and falsifies an even-negated clause (`good.tex` lines 768–769). -/
theorem erratum2_counterexample_n27 :
    ∃ z : Fin (4 * 27) → Bool,
      decodeQuad z = good27Quad ∧
      IsGoodDefiningRows (decodeQuad z).1 (decodeQuad z).2.1
        (decodeQuad z).2.2.1 (decodeQuad z).2.2.2 ∧
      IsNormalizedSearchQuadruple (by decide : Odd 27) (decodeQuad z).1 (decodeQuad z).2.1
        (decodeQuad z).2.2.1 (decodeQuad z).2.2.2 ∧
      (∀ C ∈ parity5ClausesOddNeg (parity5Vars (n := 27) 1 (by decide)),
        BooleanFunction.evalClause C z = true) ∧
      (∃ C ∈ parity5ClausesEvenNeg (parity5Vars (n := 27) 1 (by decide)),
        BooleanFunction.evalClause C z = false) := by
  let z : Fin (4 * 27) → Bool := encodeQuad good27Quad
  have hgood := isGoodDefiningRows_good27Quad
  have hdec : decodeQuad z = good27Quad :=
    decodeQuad_encodeQuad hgood.isPmOneSeq_first hgood.isPmOneSeq_second
      hgood.isPmOneSeq_third hgood.isPmOneSeq_fourth
  have hnorm := isNormalizedSearchQuadruple_good27Quad
  have hnorm' := hnorm
  rw [isNormalizedSearchQuadruple_iff] at hnorm'
  have hb0 := hnorm'.2.2.2.2.2.2.2.2.1
  have hc0 := hnorm'.2.2.2.2.2.2.2.2.2.1
  have hd0 := hnorm'.2.2.2.2.2.2.2.2.2.2
  have he5 := hgood.not_satisfies_parity5ClausesEvenNeg (by decide : Odd 27)
    hb0 hc0 hd0 (by decide : 1 ≤ 1) (by decide : 2 * 1 < 27) hdec
  push Not at he5
  obtain ⟨C, hC, hne⟩ := he5
  exact ⟨z, hdec, by rw [hdec]; exact hgood, by rw [hdec]; exact hnorm,
    hgood.satisfies_parity5ClausesOddNeg (by decide : Odd 27) hb0 hc0 hd0
      (by decide : 1 ≤ 1) (by decide : 2 * 1 < 27) hdec,
    ⟨C, hC, Bool.eq_false_iff.mpr hne⟩⟩

/-- Literal refutation of `good.tex` lines 768–769 off the third index (`k ≠ n / 3`): even
excluding `k = n / 3`, not every Boolean encoding of normalized good defining rows satisfies
the 16 even-negated length-5 clauses `parity5ClausesEvenNeg` for `1 ≤ k`, `2 * k < n`. -/
theorem not_forall_parity5ClausesEvenNeg_off_third :
    ¬ ∀ {n k : ℕ} (hn : Odd n) {a b c d : Fin n → ℤ},
      IsGoodDefiningRows a b c d →
      b ⟨0, hn.pos⟩ = 1 → c ⟨0, hn.pos⟩ = 1 → d ⟨0, hn.pos⟩ = 1 →
      1 ≤ k → (hk2 : 2 * k < n) → k ≠ n / 3 →
      ∀ z : Fin (4 * n) → Bool, decodeQuad z = (a, b, c, d) →
        ∀ C ∈ parity5ClausesEvenNeg (parity5Vars k hk2),
          BooleanFunction.evalClause C z = true := by
  intro h
  rcases erratum2_counterexample_n27 with ⟨z, _, hgood, hnorm, _, ⟨C, hC, hfalse⟩⟩
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  have htrue := h (by decide : Odd 27) hgood hnorm.2.2.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.2.2.1
    hnorm.2.2.2.2.2.2.2.2.2.2 (by decide : 1 ≤ 1) (by decide : 2 * 1 < 27) (by decide : 1 ≠ 27 / 3)
    z rfl C hC
  simp [hfalse] at htrue

/-- Concrete Formalization Note 3 witness at `n = 3, k = 1` (`good3Quad`): `0 < 1 < 3`, yet the
`3`-compressed PAF sum at lag `1` equals `12 ≠ 0`, refuting `good.tex` lines 836–838. -/
theorem erratum3_counterexample_n3 :
    0 < (1 : ℕ) ∧ (1 : ℕ) < 3 ∧
      IsGoodDefiningRows good3Quad.1 good3Quad.2.1 good3Quad.2.2.1 good3Quad.2.2.2 ∧
      seqPAF (threeCompress good3Quad.1) 1 + seqPAF (threeCompress good3Quad.2.1) 1 +
        seqPAF (threeCompress good3Quad.2.2.1) 1 +
        seqPAF (threeCompress good3Quad.2.2.2) 1 = 12 ∧
      seqPAF (threeCompress good3Quad.1) 1 + seqPAF (threeCompress good3Quad.2.1) 1 +
        seqPAF (threeCompress good3Quad.2.2.1) 1 +
        seqPAF (threeCompress good3Quad.2.2.2) 1 ≠ 0 := by
  have hpaf := isGoodDefiningRows_good3Quad.sum_seqPAF_threeCompress_mul_eq (by decide : 3 ∣ 3) 1
  simp only [show (3 / 3 : ℕ) = 1 from rfl, one_mul, Nat.cast_one, Nat.cast_ofNat] at hpaf
  refine ⟨by decide, by decide, isGoodDefiningRows_good3Quad, ?_, ?_⟩ <;> omega

/-- Concrete Formalization Note 3 witness at `n = 27`, `k = 9` and `k = 18` (`good27Quad`): both
satisfy `0 < k < 27`, yet the `3`-compressed PAF sum at both lags equals `108 ≠ 0`. -/
theorem erratum3_counterexample_n27 :
    0 < (9 : ℕ) ∧ (9 : ℕ) < 27 ∧ 0 < (18 : ℕ) ∧ (18 : ℕ) < 27 ∧
      IsGoodDefiningRows good27Quad.1 good27Quad.2.1 good27Quad.2.2.1 good27Quad.2.2.2 ∧
      seqPAF (threeCompress good27Quad.1) 9 + seqPAF (threeCompress good27Quad.2.1) 9 +
        seqPAF (threeCompress good27Quad.2.2.1) 9 +
        seqPAF (threeCompress good27Quad.2.2.2) 9 = 108 ∧
      seqPAF (threeCompress good27Quad.1) 9 + seqPAF (threeCompress good27Quad.2.1) 9 +
        seqPAF (threeCompress good27Quad.2.2.1) 9 +
        seqPAF (threeCompress good27Quad.2.2.2) 9 ≠ 0 ∧
      seqPAF (threeCompress good27Quad.1) 18 + seqPAF (threeCompress good27Quad.2.1) 18 +
        seqPAF (threeCompress good27Quad.2.2.1) 18 +
        seqPAF (threeCompress good27Quad.2.2.2) 18 = 108 ∧
      seqPAF (threeCompress good27Quad.1) 18 + seqPAF (threeCompress good27Quad.2.1) 18 +
        seqPAF (threeCompress good27Quad.2.2.1) 18 +
        seqPAF (threeCompress good27Quad.2.2.2) 18 ≠ 0 := by
  have hpaf1 := isGoodDefiningRows_good27Quad.sum_seqPAF_threeCompress_mul_eq (by decide : 3 ∣ 27) 1
  have hpaf2 := isGoodDefiningRows_good27Quad.sum_seqPAF_threeCompress_mul_eq (by decide : 3 ∣ 27) 2
  simp only [show (27 / 3 : ℕ) = 9 from rfl, one_mul, show 2 * 9 = 18 from rfl,
    Nat.cast_ofNat] at hpaf1 hpaf2
  refine ⟨by decide, by decide, by decide, by decide, isGoodDefiningRows_good27Quad,
    ?_, ?_, ?_, ?_⟩ <;> omega

/-- Literal refutation of `good.tex` lines 836–838 claiming the `3`-compressed PAF sum vanishes for
all `0 < k < n` (even for normalized good quadruples of order `n > 3`). -/
theorem not_forall_compressed_paf_zero_lt_n :
    ¬ ∀ {n : ℕ} (hn : Odd n) (_ : 3 ∣ n) [NeZero (n / 3)] {a b c d : Fin n → ℤ},
      IsGoodDefiningRows a b c d →
      b ⟨0, hn.pos⟩ = 1 → c ⟨0, hn.pos⟩ = 1 → d ⟨0, hn.pos⟩ = 1 →
      ∀ k : ℕ, 0 < k → k < n →
        seqPAF (threeCompress a) k + seqPAF (threeCompress b) k +
          seqPAF (threeCompress c) k + seqPAF (threeCompress d) k = 0 := by
  intro h
  rcases erratum3_counterexample_n27 with ⟨hk9, hk27, _, _, hgood, _, hne, _, _⟩
  have hnorm := isNormalizedSearchQuadruple_good27Quad
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  exact hne (h (by decide : Odd 27) (by decide : 3 ∣ 27) hgood
    hnorm.2.2.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.2.2.2 9 hk9 hk27)

end ErrataCounterexamples

end Papers.arxiv_1811_05094

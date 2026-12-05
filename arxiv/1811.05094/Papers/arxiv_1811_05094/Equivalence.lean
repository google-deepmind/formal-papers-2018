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

public import Papers.arxiv_1811_05094.Compression
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.Aut
public import Mathlib.Data.ZMod.Units
public import Mathlib.Order.PiLex

/-!
# Equivalence Operations, Canonical Representative, and Compression Commutation

Formalization of the three equivalence operations on good defining rows (`reorderQuad`,
`negMaskQuad`, `autQuad`), the induced relations `GoodEquiv₁₂` and `GoodEquiv`, the canonical
representative `M_{A,B,C,D}` (`normalizeAndSortQuad`) and `canonicalGoodRep` under `Pi.Lex` with
`1 < -1` (`OrderDual ℤ`, matching `barZMod2 : 1 ↦ 0, -1 ↦ 1`), and Section 4.6 compression
commutation and lifting via `ZMod.unitsMap_surjective` (`arXiv:1811.05094v1`).

## Main declarations

- **Operations 1–3**: `reorderTriple`, `reorderQuad`, `negMaskTriple`, `negMaskQuad`, `autSeq`,
  `autQuad`, commutation (`autQuad_reorderQuad`, `autQuad_negMaskQuad`, `reorderQuad_negMaskQuad`),
  and invariance of `IsGoodDefiningRows`, `seqPAF`, `seqPSD`, `IsCirculantGood`, `IsGoodQuadruple`.
- **Equivalence & normalization**: `GoodEquiv₁₂`, `GoodEquiv`, `equivalence_goodEquiv₁₂`,
  `equivalence_goodEquiv`, `GoodEquiv.isNormalizedSearchQuadruple_exists`.
- **Canonical representative**: `posFirstSeq`, `toSeqDualLex`, `ofSeqDualLex`, `toQuadDualLex`,
  `ofQuadDualLex`, `sortTriple`, `normalizeAndSortQuad`, `orbitNormFinset`, `canonicalGoodRep`,
  `canonicalGoodRep_equiv`, `canonicalGoodRep_isMin`, `canonicalGoodRep_eq_iff`.
- **§4.6 compression**: `threeCompressQuad`, `addAutDivMap`, `addAutDivMap_surjective`,
  `compressSeq_comp_addAut`, `threeCompress_comp_addAut`, `threeCompressQuad_autQuad`,
  `ReorderAutEquiv`, `GoodEquiv.threeCompressQuad`, `ReorderAutEquiv.threeCompressQuad`,
  `ReorderAutEquiv.exists_lift_threeCompressQuad`,
  `ReorderAutEquiv.exists_lift_isNormalizedSearchQuadruple`.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Section 2 (lines 254–270) and Section 4 (lines 771–806 and
  843–850).

## Formalization notes

No statement discrepancies in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix ZMod PaperLib
open scoped BigOperators

private lemma fin3_vec_map {α β : Type*} (f : α → β) (t : α × α × α) (i : Fin 3) :
    ![f t.1, f t.2.1, f t.2.2] i = f (![t.1, t.2.1, t.2.2] i) := by fin_cases i <;> rfl

/-! ### Operation 1: Reordering `(b, c, d)` -/

section Op1Reorder

/-- Reorder a triple `(b, c, d)` by `π : Equiv.Perm (Fin 3)`, placing entry `π⁻¹ i` at `i`. -/
def reorderTriple {α : Type*} (π : Equiv.Perm (Fin 3)) (t : α × α × α) : α × α × α :=
  (![t.1, t.2.1, t.2.2] (π⁻¹ 0), ![t.1, t.2.1, t.2.2] (π⁻¹ 1), ![t.1, t.2.1, t.2.2] (π⁻¹ 2))

theorem reorderTriple_def {α : Type*} (π : Equiv.Perm (Fin 3)) :
    reorderTriple π = fun t : α × α × α ↦ (![t.1, t.2.1, t.2.2] (π⁻¹ 0),
      ![t.1, t.2.1, t.2.2] (π⁻¹ 1), ![t.1, t.2.1, t.2.2] (π⁻¹ 2)) := by rfl

theorem reorderTriple_apply {α : Type*} (π : Equiv.Perm (Fin 3)) (t : α × α × α) :
    reorderTriple π t = (![t.1, t.2.1, t.2.2] (π⁻¹ 0),
      ![t.1, t.2.1, t.2.2] (π⁻¹ 1), ![t.1, t.2.1, t.2.2] (π⁻¹ 2)) := by rfl

private lemma vec_reorderTriple {α : Type*} (π : Equiv.Perm (Fin 3)) (t : α × α × α)
    (i : Fin 3) :
    ![(reorderTriple π t).1, (reorderTriple π t).2.1, (reorderTriple π t).2.2] i =
      ![t.1, t.2.1, t.2.2] (π⁻¹ i) := by rw [reorderTriple_apply]; fin_cases i <;> rfl

@[simp] theorem reorderTriple_one {α : Type*} (t : α × α × α) : reorderTriple 1 t = t := by
  rcases t with ⟨b, c, d⟩; rfl

theorem reorderTriple_mul {α : Type*} (π₁ π₂ : Equiv.Perm (Fin 3)) (t : α × α × α) :
    reorderTriple (π₁ * π₂) t = reorderTriple π₁ (reorderTriple π₂ t) := by
  have h : ∀ i : Fin 3, ![t.1, t.2.1, t.2.2] ((π₁ * π₂)⁻¹ i) =
      ![(reorderTriple π₂ t).1, (reorderTriple π₂ t).2.1,
        (reorderTriple π₂ t).2.2] (π₁⁻¹ i) := fun i ↦ by
    rw [vec_reorderTriple, _root_.mul_inv_rev, Equiv.Perm.mul_apply]
  simp only [reorderTriple_apply, h 0, h 1, h 2]

/-- Operation 1: reorder `(b, c, d)` in `(a, b, c, d)` via `π : Equiv.Perm (Fin 3)`. -/
def reorderQuad {α : Type*} (π : Equiv.Perm (Fin 3)) (q : α × α × α × α) : α × α × α × α :=
  (q.1, reorderTriple π q.2)

theorem reorderQuad_def {α : Type*} (π : Equiv.Perm (Fin 3)) :
    reorderQuad π = fun q : α × α × α × α ↦ (q.1, reorderTriple π q.2) := by rfl

theorem reorderQuad_apply {α : Type*} (π : Equiv.Perm (Fin 3)) (q : α × α × α × α) :
    reorderQuad π q = (q.1, reorderTriple π q.2) := by rfl

@[simp] theorem reorderQuad_one {α : Type*} (q : α × α × α × α) : reorderQuad 1 q = q := by
  rcases q with ⟨a, b, c, d⟩; simp [reorderQuad_apply]

theorem reorderQuad_mul {α : Type*} (π₁ π₂ : Equiv.Perm (Fin 3)) (q : α × α × α × α) :
    reorderQuad (π₁ * π₂) q = reorderQuad π₁ (reorderQuad π₂ q) := by
  simp only [reorderQuad_apply, reorderTriple_mul]

private lemma reorderTriple_all {α : Type*} (π : Equiv.Perm (Fin 3)) (t : α × α × α)
    {P : α → Prop} (h : P t.1 ∧ P t.2.1 ∧ P t.2.2) :
    P (reorderTriple π t).1 ∧ P (reorderTriple π t).2.1 ∧ P (reorderTriple π t).2.2 := by
  have hall : ∀ i : Fin 3, P (![t.1, t.2.1, t.2.2] i) := fun i ↦ by fin_cases i <;> tauto
  rw [reorderTriple_apply]; exact ⟨hall (π⁻¹ 0), hall (π⁻¹ 1), hall (π⁻¹ 2)⟩

private lemma reorderTriple_sum {α M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin 3))
    (t : α × α × α) (f : α → M) :
    f (reorderTriple π t).1 + f (reorderTriple π t).2.1 + f (reorderTriple π t).2.2 =
      f t.1 + f t.2.1 + f t.2.2 := by
  have hs := Fintype.sum_equiv π⁻¹ (fun i ↦ f (![t.1, t.2.1, t.2.2] (π⁻¹ i)))
    (fun i ↦ f (![t.1, t.2.1, t.2.2] i)) fun _ ↦ rfl
  simpa [reorderTriple_apply, Fin.sum_univ_three, add_assoc] using hs

private lemma reorderTriple_sq_sum {R : Type*} [Ring R] (π : Equiv.Perm (Fin 3)) (t : R × R × R)
    (A₀ rhs : R) (h : A₀ + t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = rhs) :
    A₀ + (reorderTriple π t).1 ^ 2 + (reorderTriple π t).2.1 ^ 2 +
      (reorderTriple π t).2.2 ^ 2 = rhs := by
  have hs := reorderTriple_sum π t (fun x ↦ x ^ 2)
  calc A₀ + (reorderTriple π t).1 ^ 2 + (reorderTriple π t).2.1 ^ 2 +
        (reorderTriple π t).2.2 ^ 2
      = A₀ + (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) := by rw [← hs]; abel
    _ = rhs := by simpa only [add_assoc] using h

/-- Operation 1 preserves `IsGoodDefiningRows`. -/
theorem IsGoodDefiningRows.reorderQuad {n : ℕ} (π : Equiv.Perm (Fin 3))
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2) :
    IsGoodDefiningRows (reorderQuad π q).1 (reorderQuad π q).2.1
      (reorderQuad π q).2.2.1 (reorderQuad π q).2.2.2 := by
  rw [isGoodDefiningRows_iff] at h ⊢
  obtain ⟨hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  obtain ⟨hb1, hc1, hd1⟩ := reorderTriple_all π q.2 ⟨hbp, hcp, hdp⟩
  obtain ⟨hb2, hc2, hd2⟩ := reorderTriple_all π q.2 ⟨hbs, hcs, hds⟩
  rw [reorderQuad_apply]; dsimp only
  refine ⟨hap, hb1, hc1, hd1, hask, hb2, hc2, hd2, ?_⟩
  have hs := reorderTriple_sum π q.2 (fun x ↦ rowCirculant x ^ 2)
  calc rowCirculant q.1 * (rowCirculant q.1)ᵀ + rowCirculant (reorderTriple π q.2).1 ^ 2 +
        rowCirculant (reorderTriple π q.2).2.1 ^ 2 + rowCirculant (reorderTriple π q.2).2.2 ^ 2
      = rowCirculant q.1 * (rowCirculant q.1)ᵀ + (rowCirculant q.2.1 ^ 2 +
          rowCirculant q.2.2.1 ^ 2 + rowCirculant q.2.2.2 ^ 2) := by rw [← hs]; abel
    _ = _ := by simpa only [add_assoc] using hsum

theorem isGoodDefiningRows_reorderQuad_iff {n : ℕ} (π : Equiv.Perm (Fin 3))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    IsGoodDefiningRows (reorderQuad π q).1 (reorderQuad π q).2.1
        (reorderQuad π q).2.2.1 (reorderQuad π q).2.2.2 ↔
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ⟨fun h ↦ by have h' := h.reorderQuad π⁻¹; rwa [← reorderQuad_mul, inv_mul_cancel,
    reorderQuad_one] at h', fun h ↦ h.reorderQuad π⟩

theorem seqPAF_sum_reorderQuad {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin 3))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) (k : ℤ) :
    seqPAF (reorderQuad π q).1 k + seqPAF (reorderQuad π q).2.1 k +
        seqPAF (reorderQuad π q).2.2.1 k + seqPAF (reorderQuad π q).2.2.2 k =
      seqPAF q.1 k + seqPAF q.2.1 k + seqPAF q.2.2.1 k + seqPAF q.2.2.2 k := by
  have hs := reorderTriple_sum π q.2 (fun x ↦ seqPAF x k)
  rw [reorderQuad_apply]; dsimp only; linarith

theorem seqPSD_sum_reorderQuad {n : ℕ} (π : Equiv.Perm (Fin 3))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) (k : ℤ) :
    seqPSD (reorderQuad π q).1 k + seqPSD (reorderQuad π q).2.1 k +
        seqPSD (reorderQuad π q).2.2.1 k + seqPSD (reorderQuad π q).2.2.2 k =
      seqPSD q.1 k + seqPSD q.2.1 k + seqPSD q.2.2.1 k + seqPSD q.2.2.2 k := by
  have hs := reorderTriple_sum π q.2 (fun x ↦ seqPSD x k)
  rw [reorderQuad_apply]; dsimp only; linarith

/-- Matrix-level Operation 1 preserves `IsCirculantGood`. -/
theorem IsCirculantGood.reorderQuad {n : ℕ} (π : Equiv.Perm (Fin 3))
    {Q : Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ ×
      Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ}
    (h : IsCirculantGood Q.1 Q.2.1 Q.2.2.1 Q.2.2.2) :
    IsCirculantGood (reorderQuad π Q).1 (reorderQuad π Q).2.1
      (reorderQuad π Q).2.2.1 (reorderQuad π Q).2.2.2 := by
  rw [isCirculantGood_iff] at h ⊢
  obtain ⟨hac, hbc, hcc, hdc, hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  obtain ⟨hb0, hc0, hd0⟩ := reorderTriple_all π Q.2 ⟨hbc, hcc, hdc⟩
  obtain ⟨hb1, hc1, hd1⟩ := reorderTriple_all π Q.2 ⟨hbp, hcp, hdp⟩
  obtain ⟨hb2, hc2, hd2⟩ := reorderTriple_all π Q.2 ⟨hbs, hcs, hds⟩
  rw [reorderQuad_apply]; dsimp only
  exact ⟨hac, hb0, hc0, hd0, hap, hb1, hc1, hd1, hask, hb2, hc2, hd2,
    reorderTriple_sq_sum π Q.2 _ _ hsum⟩

/-- Matrix-level Operation 1 preserves `IsGoodQuadruple`. -/
theorem IsGoodQuadruple.reorderQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm (Fin 3)) {Q : Matrix ι ι ℤ × Matrix ι ι ℤ × Matrix ι ι ℤ × Matrix ι ι ℤ}
    (h : IsGoodQuadruple Q.1 Q.2.1 Q.2.2.1 Q.2.2.2) :
    IsGoodQuadruple (reorderQuad π Q).1 (reorderQuad π Q).2.1
      (reorderQuad π Q).2.2.1 (reorderQuad π Q).2.2.2 := by
  rw [isGoodQuadruple_iff] at h ⊢
  obtain ⟨ham, hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  obtain ⟨hb1, hc1, hd1⟩ := reorderTriple_all π Q.2 ⟨hbp, hcp, hdp⟩
  obtain ⟨hb2, hc2, hd2⟩ := reorderTriple_all π Q.2 ⟨hbs, hcs, hds⟩
  rw [reorderQuad_apply]; dsimp only
  let ιMap : Fin 4 → Fin 4 := Fin.cons 0 fun i ↦ (π⁻¹ i).succ
  have hvec : ∀ r : Fin 4,
      ![Q.1, (reorderTriple π Q.2).1, (reorderTriple π Q.2).2.1, (reorderTriple π Q.2).2.2] r =
        ![Q.1, Q.2.1, Q.2.2.1, Q.2.2.2] (ιMap r) := fun r ↦ by
    have hsucc : ∀ j : Fin 3,
        ![Q.1, Q.2.1, Q.2.2.1, Q.2.2.2] j.succ = ![Q.2.1, Q.2.2.1, Q.2.2.2] j := fun j ↦ by
      fin_cases j <;> rfl
    fin_cases r
    · rfl
    · rw [reorderTriple_apply]; exact (hsucc _).symm
    · rw [reorderTriple_apply]; exact (hsucc _).symm
    · rw [reorderTriple_apply]; exact (hsucc _).symm
  exact ⟨fun r s ↦ by rw [hvec r, hvec s]; exact ham _ _,
    hap, hb1, hc1, hd1, hask, hb2, hc2, hd2, reorderTriple_sq_sum π Q.2 _ _ hsum⟩

end Op1Reorder

/-! ### Operation 2: Negating any subset of `(b, c, d)` -/

section Op2Negate

/-- Negate entries of a triple `(b, c, d)` according to `ε : Fin 3 → Bool` (`true` negates). -/
def negMaskTriple {α : Type*} [Neg α] (ε : Fin 3 → Bool) (t : α × α × α) : α × α × α :=
  (if ε 0 then -t.1 else t.1, if ε 1 then -t.2.1 else t.2.1, if ε 2 then -t.2.2 else t.2.2)

theorem negMaskTriple_def {α : Type*} [Neg α] (ε : Fin 3 → Bool) :
    negMaskTriple ε = fun t : α × α × α ↦ (if ε 0 then -t.1 else t.1,
      if ε 1 then -t.2.1 else t.2.1, if ε 2 then -t.2.2 else t.2.2) := by rfl

theorem negMaskTriple_apply {α : Type*} [Neg α] (ε : Fin 3 → Bool) (t : α × α × α) :
    negMaskTriple ε t = (if ε 0 then -t.1 else t.1,
      if ε 1 then -t.2.1 else t.2.1, if ε 2 then -t.2.2 else t.2.2) := by rfl

@[simp] theorem negMaskTriple_false {α : Type*} [Neg α] (t : α × α × α) :
    negMaskTriple (fun _ ↦ false) t = t := by rcases t with ⟨b, c, d⟩; rfl

theorem negMaskTriple_xor {α : Type*} [InvolutiveNeg α] (ε₁ ε₂ : Fin 3 → Bool)
    (t : α × α × α) :
    negMaskTriple ε₁ (negMaskTriple ε₂ t) = negMaskTriple (fun i ↦ xor (ε₁ i) (ε₂ i)) t := by
  have h1 : ∀ a b : Bool, ∀ x : α,
      (if a then -(if b then -x else x) else (if b then -x else x)) =
        if xor a b then -x else x := fun a b x ↦ by cases a <;> cases b <;> simp
  simp [negMaskTriple_apply, h1]

/-- Operation 2: negate any subset of `(b, c, d)` in `(a, b, c, d)` according to `ε`. -/
def negMaskQuad {α : Type*} [Neg α] (ε : Fin 3 → Bool) (q : α × α × α × α) : α × α × α × α :=
  (q.1, negMaskTriple ε q.2)

theorem negMaskQuad_def {α : Type*} [Neg α] (ε : Fin 3 → Bool) :
    negMaskQuad ε = fun q : α × α × α × α ↦ (q.1, negMaskTriple ε q.2) := by rfl

theorem negMaskQuad_apply {α : Type*} [Neg α] (ε : Fin 3 → Bool) (q : α × α × α × α) :
    negMaskQuad ε q = (q.1, negMaskTriple ε q.2) := by rfl

@[simp] theorem negMaskQuad_false {α : Type*} [Neg α] (q : α × α × α × α) :
    negMaskQuad (fun _ ↦ false) q = q := by rcases q with ⟨a, b, c, d⟩; simp [negMaskQuad_apply]

theorem negMaskQuad_xor {α : Type*} [InvolutiveNeg α] (ε₁ ε₂ : Fin 3 → Bool)
    (q : α × α × α × α) :
    negMaskQuad ε₁ (negMaskQuad ε₂ q) = negMaskQuad (fun i ↦ xor (ε₁ i) (ε₂ i)) q := by
  simp only [negMaskQuad_apply, negMaskTriple_xor]

@[simp] theorem negMaskQuad_idem {α : Type*} [InvolutiveNeg α] (ε : Fin 3 → Bool)
    (q : α × α × α × α) : negMaskQuad ε (negMaskQuad ε q) = q := by
  rw [negMaskQuad_xor]; simp

/-- Semidirect product interaction between Operation 1 and Operation 2. -/
theorem reorderQuad_negMaskQuad {α : Type*} [Neg α] (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool)
    (q : α × α × α × α) :
    reorderQuad π (negMaskQuad ε q) = negMaskQuad (fun i ↦ ε (π⁻¹ i)) (reorderQuad π q) := by
  have hcomp : ∀ i : Fin 3,
      ![if ε 0 then -q.2.1 else q.2.1, if ε 1 then -q.2.2.1 else q.2.2.1,
          if ε 2 then -q.2.2.2 else q.2.2.2] i =
        if ε i then -(![q.2.1, q.2.2.1, q.2.2.2] i) else ![q.2.1, q.2.2.1, q.2.2.2] i :=
    fun i ↦ by fin_cases i <;> rfl
  simp only [reorderQuad_apply, negMaskQuad_apply, reorderTriple_apply, negMaskTriple_apply, hcomp]

/-- Operation 2 preserves `IsGoodDefiningRows`. -/
theorem IsGoodDefiningRows.negMaskQuad {n : ℕ} (ε : Fin 3 → Bool)
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2) :
    IsGoodDefiningRows (negMaskQuad ε q).1 (negMaskQuad ε q).2.1
      (negMaskQuad ε q).2.2.1 (negMaskQuad ε q).2.2.2 := by
  rcases q with ⟨a, b, c, d⟩
  rw [negMaskQuad_apply, negMaskTriple_apply]
  have h1 : IsGoodDefiningRows a (if ε 0 then -b else b) c d := by
    cases ε 0; exacts [h, h.neg_second]
  have h2 : IsGoodDefiningRows a (if ε 0 then -b else b) (if ε 1 then -c else c) d := by
    cases ε 1; exacts [h1, h1.neg_third]
  cases ε 2; exacts [h2, h2.neg_fourth]

theorem isGoodDefiningRows_negMaskQuad_iff {n : ℕ} (ε : Fin 3 → Bool)
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    IsGoodDefiningRows (negMaskQuad ε q).1 (negMaskQuad ε q).2.1
        (negMaskQuad ε q).2.2.1 (negMaskQuad ε q).2.2.2 ↔
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ⟨fun h ↦ by have h' := h.negMaskQuad ε; rwa [negMaskQuad_idem] at h', fun h ↦ h.negMaskQuad ε⟩

theorem seqPAF_sum_negMaskQuad {n : ℕ} [NeZero n] (ε : Fin 3 → Bool)
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) (k : ℤ) :
    seqPAF (negMaskQuad ε q).1 k + seqPAF (negMaskQuad ε q).2.1 k +
        seqPAF (negMaskQuad ε q).2.2.1 k + seqPAF (negMaskQuad ε q).2.2.2 k =
      seqPAF q.1 k + seqPAF q.2.1 k + seqPAF q.2.2.1 k + seqPAF q.2.2.2 k := by
  simp only [negMaskQuad_apply, negMaskTriple_apply]
  cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp

theorem seqPSD_sum_negMaskQuad {n : ℕ} (ε : Fin 3 → Bool)
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) (k : ℤ) :
    seqPSD (negMaskQuad ε q).1 k + seqPSD (negMaskQuad ε q).2.1 k +
        seqPSD (negMaskQuad ε q).2.2.1 k + seqPSD (negMaskQuad ε q).2.2.2 k =
      seqPSD q.1 k + seqPSD q.2.1 k + seqPSD q.2.2.1 k + seqPSD q.2.2.2 k := by
  simp only [negMaskQuad_apply, negMaskTriple_apply]
  cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp

private lemma ite_neg_isPmOne {ι : Type*} (f : Bool) {X : Matrix ι ι ℤ} (hx : X.IsPmOne) :
    (if f then -X else X).IsPmOne := by
  cases f
  · exact hx
  · exact fun i j ↦ by rcases hx i j with h1 | h1 <;> simp [h1]

private lemma ite_neg_isSymm {ι : Type*} (f : Bool) {X : Matrix ι ι ℤ} (hx : X.IsSymm) :
    (if f then -X else X).IsSymm := by
  cases f <;> simp [IsSymm, hx.eq]

private lemma ite_neg_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Bool) (X : Matrix ι ι ℤ) :
    (if f then -X else X) ^ 2 = X ^ 2 := by cases f <;> simp

/-- Matrix-level Operation 2 preserves `IsCirculantGood`. -/
theorem IsCirculantGood.negMaskQuad {n : ℕ} (ε : Fin 3 → Bool)
    {Q : Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ ×
      Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ}
    (h : IsCirculantGood Q.1 Q.2.1 Q.2.2.1 Q.2.2.2) :
    IsCirculantGood (negMaskQuad ε Q).1 (negMaskQuad ε Q).2.1
      (negMaskQuad ε Q).2.2.1 (negMaskQuad ε Q).2.2.2 := by
  rw [isCirculantGood_iff] at h ⊢
  obtain ⟨hac, hbc, hcc, hdc, hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  have hcirc : ∀ (f : Bool) {X : Matrix (Fin n) (Fin n) ℤ},
      IsRowCirculant X → IsRowCirculant (if f then -X else X) := fun f {X} hx ↦ by
    cases f; exacts [hx, hx.neg]
  rw [negMaskQuad_apply, negMaskTriple_apply]
  exact ⟨hac, hcirc _ hbc, hcirc _ hcc, hcirc _ hdc, hap, ite_neg_isPmOne _ hbp,
    ite_neg_isPmOne _ hcp, ite_neg_isPmOne _ hdp, hask, ite_neg_isSymm _ hbs,
    ite_neg_isSymm _ hcs, ite_neg_isSymm _ hds, by simpa [ite_neg_sq] using hsum⟩

/-- Matrix-level Operation 2 preserves `IsGoodQuadruple`. -/
theorem IsGoodQuadruple.negMaskQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : Fin 3 → Bool) {Q : Matrix ι ι ℤ × Matrix ι ι ℤ × Matrix ι ι ℤ × Matrix ι ι ℤ}
    (h : IsGoodQuadruple Q.1 Q.2.1 Q.2.2.1 Q.2.2.2) :
    IsGoodQuadruple (negMaskQuad ε Q).1 (negMaskQuad ε Q).2.1
      (negMaskQuad ε Q).2.2.1 (negMaskQuad ε Q).2.2.2 := by
  rw [isGoodQuadruple_iff] at h ⊢
  obtain ⟨ham, hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  let s : Fin 4 → Bool := ![false, ε 0, ε 1, ε 2]
  rw [negMaskQuad_apply, negMaskTriple_apply]
  refine ⟨fun r s' ↦ ?_, hap, ite_neg_isPmOne _ hbp, ite_neg_isPmOne _ hcp,
    ite_neg_isPmOne _ hdp, hask, ite_neg_isSymm _ hbs, ite_neg_isSymm _ hcs,
    ite_neg_isSymm _ hds, by simpa [ite_neg_sq] using hsum⟩
  have hvec : ∀ t : Fin 4,
      ![Q.1, if ε 0 then -Q.2.1 else Q.2.1, if ε 1 then -Q.2.2.1 else Q.2.2.1,
          if ε 2 then -Q.2.2.2 else Q.2.2.2] t =
        if s t then -(![Q.1, Q.2.1, Q.2.2.1, Q.2.2.2] t) else
          ![Q.1, Q.2.1, Q.2.2.1, Q.2.2.2] t := fun t ↦ by fin_cases t <;> rfl
  rw [hvec r, hvec s']
  cases s r <;> cases s s' <;> simpa [Matrix.areAmicable_iff] using ham r s'

end Op2Negate

/-! ### Operation 3: Index automorphisms `AddAut (ZMod n)` and commutation -/

section Op3Aut

/-- Apply an additive automorphism `σ : AddAut (ZMod n)` to the indices of `x : Fin n → ℤ` via
`Matrix.zmodAddAutEquivFin`. -/
def autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) : Fin n → ℤ :=
  x ∘ Matrix.zmodAddAutEquivFin n σ

theorem autSeq_def {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    autSeq σ x = x ∘ Matrix.zmodAddAutEquivFin n σ := by rfl

@[simp, grind =]
theorem autSeq_apply {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) (j : Fin n) :
    autSeq σ x j = x (Matrix.zmodAddAutEquivFin n σ j) := by rfl

theorem autSeq_zero_index {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    autSeq σ x 0 = x 0 := by simp [map_zero]

@[simp] theorem autSeq_zero {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    autSeq (0 : AddAut (ZMod n)) x = x := by ext j; simp

theorem autSeq_add {n : ℕ} [NeZero n] (σ₁ σ₂ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    autSeq (σ₁ + σ₂) x = autSeq σ₂ (autSeq σ₁ x) := by ext j; simp [map_add]

@[simp] theorem autSeq_neg {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    autSeq (-σ) (autSeq σ x) = x := by rw [← autSeq_add, add_neg_cancel, autSeq_zero]

@[simp] theorem autSeq_neg_cancel {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    autSeq σ (autSeq (-σ) x) = x := by rw [← autSeq_add, neg_add_cancel, autSeq_zero]

@[simp] theorem autSeq_neg_seq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    autSeq σ (-x) = -autSeq σ x := by rfl

/-- Operation 3: apply `σ : AddAut (ZMod n)` to the indices of all four defining rows. -/
def autQuad {n : ℕ} [NeZero n] (σ : AddAut (ZMod n))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) :=
  (autSeq σ q.1, autSeq σ q.2.1, autSeq σ q.2.2.1, autSeq σ q.2.2.2)

theorem autQuad_def {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) :
    autQuad σ = fun q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) ↦
      (autSeq σ q.1, autSeq σ q.2.1, autSeq σ q.2.2.1, autSeq σ q.2.2.2) := by rfl

theorem autQuad_apply {n : ℕ} [NeZero n] (σ : AddAut (ZMod n))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    autQuad σ q = (autSeq σ q.1, autSeq σ q.2.1, autSeq σ q.2.2.1, autSeq σ q.2.2.2) := by rfl

@[simp] theorem autQuad_zero {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    autQuad (0 : AddAut (ZMod n)) q = q := by rcases q with ⟨a, b, c, d⟩; simp [autQuad_apply]

theorem autQuad_add {n : ℕ} [NeZero n] (σ₁ σ₂ : AddAut (ZMod n))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    autQuad (σ₁ + σ₂) q = autQuad σ₂ (autQuad σ₁ q) := by simp only [autQuad_apply, autSeq_add]

/-- Operation 3 commutes with Operation 1 (`reorderQuad`). -/
theorem autQuad_reorderQuad {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (π : Equiv.Perm (Fin 3))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    autQuad σ (reorderQuad π q) = reorderQuad π (autQuad σ q) := by
  simp only [autQuad_apply, reorderQuad_apply, reorderTriple_apply, fin3_vec_map (autSeq σ) q.2]

/-- Operation 3 commutes with Operation 2 (`negMaskQuad`). -/
theorem autQuad_negMaskQuad {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (ε : Fin 3 → Bool)
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    autQuad σ (negMaskQuad ε q) = negMaskQuad ε (autQuad σ q) := by
  simp only [autQuad_apply, negMaskQuad_apply, negMaskTriple_apply]
  cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp

theorem IsPmOneSeq.autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) {x : Fin n → ℤ}
    (hx : IsPmOneSeq x) : IsPmOneSeq (autSeq σ x) := by rw [autSeq_def]; exact hx.comp _

theorem IsSkewSeq.autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) {a : Fin n → ℤ}
    (ha : IsSkewSeq a) : IsSkewSeq (autSeq σ a) := by
  rw [isSkewSeq_iff] at ha ⊢
  refine ⟨by simp [ha.1, map_zero], fun j hj ↦ ?_⟩
  have hj' : Matrix.zmodAddAutEquivFin n σ j ≠ 0 := fun h0 ↦
    hj ((Matrix.zmodAddAutEquivFin n σ).injective (h0.trans (map_zero _).symm))
  simpa [autSeq_apply, map_neg] using ha.2 _ hj'

theorem IsSymmSeq.autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) {b : Fin n → ℤ}
    (hb : IsSymmSeq b) : IsSymmSeq (autSeq σ b) := by
  rw [isSymmSeq_iff] at hb ⊢; intro j; simp [map_neg, hb]

theorem seqRowSum_autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    seqRowSum (autSeq σ x) = seqRowSum x := by
  rw [seqRowSum_def, seqRowSum_def]
  exact Fintype.sum_equiv (Matrix.zmodAddAutEquivFin n σ).toEquiv _ _ fun _ ↦ rfl

private lemma zmod_finEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    ZMod.finEquiv n j = (j.val : ZMod n) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  exact Fin.ext (ZMod.val_cast_of_lt j.isLt).symm

private lemma zmod_finEquiv_symm_apply {n : ℕ} [NeZero n] (z : ZMod n) :
    (ZMod.finEquiv n).symm z = ⟨z.val, ZMod.val_lt z⟩ := by
  apply (ZMod.finEquiv n).injective
  rw [RingEquiv.apply_symm_apply, zmod_finEquiv_apply, ZMod.natCast_zmod_val]

private lemma toZModInt_autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ)
    (m : ZMod n) :
    toZModInt (autSeq σ x) m = toZModInt x ((ZMod.AddAutEquivUnits n σ).toMul.val * m) := by
  have hσ : σ = AddAut.mulLeft (ZMod.AddAutEquivUnits n σ).toMul := by
    change σ = (ZMod.AddAutEquivUnits n).symm (ZMod.AddAutEquivUnits n σ)
    rw [(ZMod.AddAutEquivUnits n).symm_apply_apply]
  rw [toZModInt_apply, autSeq_apply, Matrix.zmodAddAutEquivFin_apply, zmod_finEquiv_apply]
  change x ((ZMod.finEquiv n).symm (σ (m.val : ZMod n))) = _
  rw [ZMod.natCast_zmod_val]; conv_lhs => rw [hσ]
  change x ((ZMod.finEquiv n).symm ((ZMod.AddAutEquivUnits n σ).toMul • m)) = _
  rw [Units.smul_def, smul_eq_mul, zmod_finEquiv_symm_apply, toZModInt_apply]

theorem seqPAF_autSeq_fin_val {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ)
    (k : Fin n) :
    seqPAF (autSeq σ x) (k.val : ℤ) =
      seqPAF x ((Matrix.zmodAddAutEquivFin n σ k).val : ℤ) := by
  rw [seqPAF_fin_val, seqPAF_fin_val]
  exact Fintype.sum_equiv (Matrix.zmodAddAutEquivFin n σ).toEquiv _ _ fun j ↦ by simp [map_add]

theorem seqPAF_autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) (k : ℤ) :
    seqPAF (autSeq σ x) k =
      seqPAF x ((((ZMod.AddAutEquivUnits n σ).toMul : (ZMod n)ˣ).val.val : ℤ) * k) := by
  let u : (ZMod n)ˣ := (ZMod.AddAutEquivUnits n σ).toMul
  have hfun : toZModInt (autSeq σ x) = fun m ↦ toZModInt x (u.val * m) :=
    funext (toZModInt_autSeq σ x)
  rw [seqPAF_eq_zmod_paf, seqPAF_eq_zmod_paf, hfun, ZMod.paf_def, ZMod.paf_def]
  refine Fintype.sum_equiv u.mulLeft _ _ fun m ↦ ?_
  simp only [u.mulLeft_apply, mul_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

theorem seqPSD_autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) (k : ℤ) :
    seqPSD (autSeq σ x) k =
      seqPSD x ((((ZMod.AddAutEquivUnits n σ).toMul⁻¹ : (ZMod n)ˣ).val.val : ℤ) * k) := by
  let u : (ZMod n)ˣ := (ZMod.AddAutEquivUnits n σ).toMul
  have hfun : (fun m : ZMod n ↦ (toZModInt (autSeq σ x) m : ℂ)) =
      fun m : ZMod n ↦ (toZModInt x (u.val * m) : ℂ) := by ext m; rw [toZModInt_autSeq σ x]
  rw [seqPSD_eq_norm_sq_dft, seqPSD_eq_norm_sq_dft, hfun,
    ZMod.dft_comp_unitMul (fun m ↦ (toZModInt x m : ℂ)) u (k : ZMod n)]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, u]

theorem rowCirculant_autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    rowCirculant (autSeq σ x) =
      Matrix.addAutSubmatrix (Matrix.zmodAddAutEquivFin n σ) (rowCirculant x) := by
  rw [autSeq_def, Matrix.addAutSubmatrix_rowCirculant]

private lemma addAutSubmatrix_goodSum {n : ℕ} (τ : AddAut (Fin n))
    {A B C D : Matrix (Fin n) (Fin n) ℤ}
    (hsum : A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    Matrix.addAutSubmatrix τ A * (Matrix.addAutSubmatrix τ A)ᵀ +
      Matrix.addAutSubmatrix τ B ^ 2 + Matrix.addAutSubmatrix τ C ^ 2 +
      Matrix.addAutSubmatrix τ D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hcalc : Matrix.addAutSubmatrix τ A * (Matrix.addAutSubmatrix τ A)ᵀ +
      Matrix.addAutSubmatrix τ B ^ 2 + Matrix.addAutSubmatrix τ C ^ 2 +
      Matrix.addAutSubmatrix τ D ^ 2 =
    Matrix.addAutSubmatrix τ (A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2) := by
    simp only [sq, ← Matrix.addAutSubmatrix_transpose, ← Matrix.addAutSubmatrix_mul,
      ← Matrix.addAutSubmatrix_add]
  rw [hcalc, hsum, Matrix.addAutSubmatrix_smul, Matrix.addAutSubmatrix_one]

/-- Operation 3 preserves `IsGoodDefiningRows`. -/
theorem IsGoodDefiningRows.autQuad {n : ℕ} [NeZero n] (σ : AddAut (ZMod n))
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2) :
    IsGoodDefiningRows (autQuad σ q).1 (autQuad σ q).2.1
      (autQuad σ q).2.2.1 (autQuad σ q).2.2.2 := by
  rw [isGoodDefiningRows_iff] at h ⊢
  obtain ⟨hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  refine ⟨hap.autSeq σ, hbp.autSeq σ, hcp.autSeq σ, hdp.autSeq σ,
    hask.autSeq σ, hbs.autSeq σ, hcs.autSeq σ, hds.autSeq σ, ?_⟩
  simp only [autQuad_apply, rowCirculant_autSeq]
  exact addAutSubmatrix_goodSum (Matrix.zmodAddAutEquivFin n σ) hsum

theorem isGoodDefiningRows_autQuad_iff {n : ℕ} [NeZero n] (σ : AddAut (ZMod n))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    IsGoodDefiningRows (autQuad σ q).1 (autQuad σ q).2.1
        (autQuad σ q).2.2.1 (autQuad σ q).2.2.2 ↔
      IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ⟨fun h ↦ by have h' := h.autQuad (-σ); rwa [← autQuad_add, add_neg_cancel, autQuad_zero] at h',
    fun h ↦ h.autQuad σ⟩

/-- Simultaneous `AddAut (Fin n)` reindexing (`Matrix.addAutSubmatrix`) preserves
`IsCirculantGood`. -/
theorem IsCirculantGood.addAutSubmatrix {n : ℕ} (τ : AddAut (Fin n))
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsCirculantGood A B C D) :
    IsCirculantGood (Matrix.addAutSubmatrix τ A) (Matrix.addAutSubmatrix τ B)
      (Matrix.addAutSubmatrix τ C) (Matrix.addAutSubmatrix τ D) := by
  rw [isCirculantGood_iff] at h ⊢
  obtain ⟨hac, hbc, hcc, hdc, hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  have hask' := isSkewType_iff.mp hask
  exact ⟨hac.addAutSubmatrix τ, hbc.addAutSubmatrix τ, hcc.addAutSubmatrix τ,
    hdc.addAutSubmatrix τ, fun i j ↦ hap (τ i) (τ j), fun i j ↦ hbp (τ i) (τ j),
    fun i j ↦ hcp (τ i) (τ j), fun i j ↦ hdp (τ i) (τ j),
    isSkewType_iff.mpr ⟨fun i ↦ hask'.1 (τ i),
      fun i j hij ↦ hask'.2 (τ i) (τ j) (τ.injective.ne hij)⟩,
    (Matrix.addAutSubmatrix_isSymm_iff τ).mpr hbs,
    (Matrix.addAutSubmatrix_isSymm_iff τ).mpr hcs,
    (Matrix.addAutSubmatrix_isSymm_iff τ).mpr hds, addAutSubmatrix_goodSum τ hsum⟩

/-- Simultaneous `AddAut (Fin n)` reindexing (`Matrix.addAutSubmatrix`) preserves
`IsGoodQuadruple`. -/
theorem IsGoodQuadruple.addAutSubmatrix {n : ℕ} (τ : AddAut (Fin n))
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsGoodQuadruple A B C D) :
    IsGoodQuadruple (Matrix.addAutSubmatrix τ A) (Matrix.addAutSubmatrix τ B)
      (Matrix.addAutSubmatrix τ C) (Matrix.addAutSubmatrix τ D) := by
  rw [isGoodQuadruple_iff] at h ⊢
  obtain ⟨ham, hap, hbp, hcp, hdp, hask, hbs, hcs, hds, hsum⟩ := h
  have hask' := isSkewType_iff.mp hask
  refine ⟨fun r s ↦ ?_, fun i j ↦ hap (τ i) (τ j), fun i j ↦ hbp (τ i) (τ j),
    fun i j ↦ hcp (τ i) (τ j), fun i j ↦ hdp (τ i) (τ j),
    isSkewType_iff.mpr ⟨fun i ↦ hask'.1 (τ i),
      fun i j hij ↦ hask'.2 (τ i) (τ j) (τ.injective.ne hij)⟩,
    (Matrix.addAutSubmatrix_isSymm_iff τ).mpr hbs,
    (Matrix.addAutSubmatrix_isSymm_iff τ).mpr hcs,
    (Matrix.addAutSubmatrix_isSymm_iff τ).mpr hds,
    by simpa using addAutSubmatrix_goodSum τ (by simpa using hsum)⟩
  have hvec : ∀ t : Fin 4, ![Matrix.addAutSubmatrix τ A, Matrix.addAutSubmatrix τ B,
      Matrix.addAutSubmatrix τ C, Matrix.addAutSubmatrix τ D] t =
      Matrix.addAutSubmatrix τ (![A, B, C, D] t) := fun t ↦ by fin_cases t <;> rfl
  rw [hvec r, hvec s, Matrix.areAmicable_iff, ← Matrix.addAutSubmatrix_transpose,
    ← Matrix.addAutSubmatrix_mul, ← Matrix.addAutSubmatrix_transpose,
    ← Matrix.addAutSubmatrix_mul, ham r s]

end Op3Aut

/-! ### Equivalence relations `GoodEquiv₁₂` and `GoodEquiv` -/

section EquivRelations

/-- Equivalence under Operations 1 and 2 (reordering and negating `(b, c, d)`). -/
def GoodEquiv₁₂ {n : ℕ}
    (q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) : Prop :=
  ∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool), reorderQuad π (negMaskQuad ε q₁) = q₂

theorem goodEquiv₁₂_def {n : ℕ} (q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    GoodEquiv₁₂ q₁ q₂ = (∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool),
      reorderQuad π (negMaskQuad ε q₁) = q₂) := by rfl

theorem goodEquiv₁₂_iff {n : ℕ} {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)} :
    GoodEquiv₁₂ q₁ q₂ ↔ ∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool),
      reorderQuad π (negMaskQuad ε q₁) = q₂ := by rfl

theorem GoodEquiv₁₂.refl {n : ℕ} (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    GoodEquiv₁₂ q q := ⟨1, fun _ ↦ false, by rw [negMaskQuad_false, reorderQuad_one]⟩

theorem GoodEquiv₁₂.symm {n : ℕ} {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : GoodEquiv₁₂ q₁ q₂) : GoodEquiv₁₂ q₂ q₁ := by
  obtain ⟨π, ε, rfl⟩ := h
  refine ⟨π⁻¹, fun i ↦ ε (π⁻¹ i), ?_⟩
  rw [reorderQuad_negMaskQuad, show (fun i ↦ ε (π⁻¹ ((π⁻¹)⁻¹ i))) = ε by ext i; simp,
    ← reorderQuad_mul, inv_mul_cancel, reorderQuad_one, negMaskQuad_idem]

theorem GoodEquiv₁₂.trans {n : ℕ}
    {q₁ q₂ q₃ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h₁₂ : GoodEquiv₁₂ q₁ q₂) (h₂₃ : GoodEquiv₁₂ q₂ q₃) : GoodEquiv₁₂ q₁ q₃ := by
  obtain ⟨π₁, ε₁, rfl⟩ := h₁₂
  obtain ⟨π₂, ε₂, rfl⟩ := h₂₃
  refine ⟨π₂ * π₁, fun i ↦ xor (ε₂ (π₁ i)) (ε₁ i), ?_⟩
  rw [reorderQuad_mul, ← negMaskQuad_xor, reorderQuad_negMaskQuad,
    show (fun i ↦ ε₂ (π₁ (π₁⁻¹ i))) = ε₂ by ext i; simp]

theorem equivalence_goodEquiv₁₂ {n : ℕ} : Equivalence (GoodEquiv₁₂ (n := n)) :=
  ⟨GoodEquiv₁₂.refl, GoodEquiv₁₂.symm, GoodEquiv₁₂.trans⟩

theorem GoodEquiv₁₂.isGoodDefiningRows {n : ℕ}
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (heq : GoodEquiv₁₂ q₁ q₂) (h : IsGoodDefiningRows q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2) :
    IsGoodDefiningRows q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 := by
  obtain ⟨π, ε, rfl⟩ := heq; exact (h.negMaskQuad ε).reorderQuad π

/-- Full equivalence relation under Operations 1, 2, and 3 on defining-row quadruples. -/
def GoodEquiv {n : ℕ} [NeZero n]
    (q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) : Prop :=
  ∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (σ : AddAut (ZMod n)),
    autQuad σ (reorderQuad π (negMaskQuad ε q₁)) = q₂

theorem goodEquiv_def {n : ℕ} [NeZero n]
    (q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    GoodEquiv q₁ q₂ = (∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (σ : AddAut (ZMod n)),
      autQuad σ (reorderQuad π (negMaskQuad ε q₁)) = q₂) := by rfl

theorem goodEquiv_iff {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)} :
    GoodEquiv q₁ q₂ ↔ ∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (σ : AddAut (ZMod n)),
      autQuad σ (reorderQuad π (negMaskQuad ε q₁)) = q₂ := by rfl

theorem GoodEquiv₁₂.to_goodEquiv {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : GoodEquiv₁₂ q₁ q₂) : GoodEquiv q₁ q₂ := by
  obtain ⟨π, ε, rfl⟩ := h; exact ⟨π, ε, 0, autQuad_zero _⟩

theorem GoodEquiv.refl {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) : GoodEquiv q q :=
  (GoodEquiv₁₂.refl q).to_goodEquiv

theorem GoodEquiv.symm {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : GoodEquiv q₁ q₂) : GoodEquiv q₂ q₁ := by
  obtain ⟨π, ε, σ, rfl⟩ := h
  obtain ⟨π', ε', hπ'⟩ := GoodEquiv₁₂.symm ⟨π, ε, rfl⟩
  refine ⟨π', ε', -σ, ?_⟩
  rw [← autQuad_negMaskQuad, ← autQuad_reorderQuad, hπ', ← autQuad_add, add_neg_cancel,
    autQuad_zero]

theorem GoodEquiv.trans {n : ℕ} [NeZero n]
    {q₁ q₂ q₃ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h₁₂ : GoodEquiv q₁ q₂) (h₂₃ : GoodEquiv q₂ q₃) : GoodEquiv q₁ q₃ := by
  obtain ⟨π₁, ε₁, σ₁, rfl⟩ := h₁₂
  obtain ⟨π₂, ε₂, σ₂, rfl⟩ := h₂₃
  obtain ⟨π', ε', hπ'⟩ := GoodEquiv₁₂.trans ⟨π₁, ε₁, rfl⟩ ⟨π₂, ε₂, rfl⟩
  exact ⟨π', ε', σ₁ + σ₂, by rw [autQuad_add, ← autQuad_negMaskQuad, ← autQuad_reorderQuad, hπ']⟩

theorem equivalence_goodEquiv {n : ℕ} [NeZero n] : Equivalence (GoodEquiv (n := n)) :=
  ⟨GoodEquiv.refl, GoodEquiv.symm, GoodEquiv.trans⟩

theorem GoodEquiv.isGoodDefiningRows {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (heq : GoodEquiv q₁ q₂) (h : IsGoodDefiningRows q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2) :
    IsGoodDefiningRows q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 := by
  obtain ⟨π, ε, σ, rfl⟩ := heq; exact ((h.negMaskQuad ε).reorderQuad π).autQuad σ

/-- Every good defining-row quadruple of odd order `n` is equivalent to a normalized search
quadruple satisfying `b' 0 = c' 0 = d' 0 = 1`. -/
theorem GoodEquiv.isNormalizedSearchQuadruple_exists {n : ℕ} [NeZero n] (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) :
    ∃ b' c' d' : Fin n → ℤ, GoodEquiv (a, b, c, d) (a, b', c', d') ∧
      IsNormalizedSearchQuadruple hn a b' c' d' ∧ IsGoodDefiningRows a b' c' d' := by
  let ε : Fin 3 → Bool := fun i ↦ !decide (![b, c, d] i 0 = 1)
  let q' := negMaskQuad ε (a, b, c, d)
  have heq : GoodEquiv (a, b, c, d) q' := ⟨1, ε, 0, by rw [reorderQuad_one, autQuad_zero]⟩
  have hgood := heq.isGoodDefiningRows h
  have hpos : ∀ {x : Fin n → ℤ}, IsPmOneSeq x →
      (if !decide (x 0 = 1) then -x else x) ⟨0, hn.pos⟩ = 1 := fun {x} hx ↦ by
    have h0 : (⟨0, hn.pos⟩ : Fin n) = 0 := rfl
    rcases isPmOneSeq_iff.mp hx 0 with h1 | h1 <;> simp [h0, h1]
  refine ⟨q'.2.1, q'.2.2.1, q'.2.2.2, heq, ?_, hgood⟩
  rw [isNormalizedSearchQuadruple_iff]
  refine ⟨hgood.isPmOneSeq_first, hgood.isPmOneSeq_second, hgood.isPmOneSeq_third,
    hgood.isPmOneSeq_fourth, hgood.isSkewSeq_first, hgood.isSymmSeq_second,
    hgood.isSymmSeq_third, hgood.isSymmSeq_fourth, ?_, ?_, ?_⟩ <;>
  · simp only [q', negMaskQuad_apply, negMaskTriple_apply, ε]
    exact hpos (by first | exact h.isPmOneSeq_second | exact h.isPmOneSeq_third |
      exact h.isPmOneSeq_fourth)

end EquivRelations

/-! ### Canonical Representative `M_{A,B,C,D}` and `canonicalGoodRep` (`Pi.Lex` with `1 < -1`) -/

section CanonicalRepresentative

/-- Normalize a sequence of positive length to have first entry `+1` (when its `0`-th entry is
`±1`) by negating if `x 0 ≠ 1`. -/
def posFirstSeq {n : ℕ} [NeZero n] (x : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ if x 0 = 1 then x j else -x j

theorem posFirstSeq_def {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    posFirstSeq x = fun j ↦ if x 0 = 1 then x j else -x j := by rfl

@[simp, grind =]
theorem posFirstSeq_apply {n : ℕ} [NeZero n] (x : Fin n → ℤ) (j : Fin n) :
    posFirstSeq x j = if x 0 = 1 then x j else -x j := by rfl

theorem posFirstSeq_zero_eq_one {n : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hx0 : x 0 = 1 ∨ x 0 = -1) : posFirstSeq x 0 = 1 := by rcases hx0 with h | h <;> simp [h]

theorem posFirstSeq_neg {n : ℕ} [NeZero n] {x : Fin n → ℤ} (hx0 : x 0 = 1 ∨ x 0 = -1) :
    posFirstSeq (-x) = posFirstSeq x := by ext j; rcases hx0 with h | h <;> simp [h]

theorem posFirstSeq_autSeq {n : ℕ} [NeZero n] (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    posFirstSeq (autSeq σ x) = autSeq σ (posFirstSeq x) := by ext j; simp

/-- Embed `Fin n → ℤ` into `Lex (Fin n → ℤᵒᵈ)`, ordering entries so `1 < -1` (matching
`barZMod2 : 1 ↦ 0, -1 ↦ 1`). -/
def toSeqDualLex {n : ℕ} (x : Fin n → ℤ) : Lex (Fin n → ℤᵒᵈ) :=
  toLex (fun j ↦ OrderDual.toDual (x j))

theorem toSeqDualLex_def {n : ℕ} (x : Fin n → ℤ) :
    toSeqDualLex x = toLex (fun j ↦ OrderDual.toDual (x j)) := by rfl

@[simp, grind =]
theorem toSeqDualLex_apply {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    toSeqDualLex x j = OrderDual.toDual (x j) := by rfl

theorem toSeqDualLex_injective {n : ℕ} : Function.Injective (toSeqDualLex (n := n)) := by
  intro x y h; ext j; simpa using congrFun (congrArg ofLex h) j

theorem toSeqDualLex_lt_iff_piLex {n : ℕ} (x y : Fin n → ℤ) :
    toSeqDualLex x < toSeqDualLex y ↔ Pi.Lex (· < ·) (fun a b : ℤ ↦ b < a) x y := by rfl

/-- Inverse of `toSeqDualLex`. -/
def ofSeqDualLex {n : ℕ} (x : Lex (Fin n → ℤᵒᵈ)) : Fin n → ℤ :=
  fun j ↦ OrderDual.ofDual (x j)

theorem ofSeqDualLex_def {n : ℕ} (x : Lex (Fin n → ℤᵒᵈ)) :
    ofSeqDualLex x = fun j ↦ OrderDual.ofDual (x j) := by rfl

@[simp, grind =]
theorem ofSeqDualLex_apply {n : ℕ} (x : Lex (Fin n → ℤᵒᵈ)) (j : Fin n) :
    ofSeqDualLex x j = OrderDual.ofDual (x j) := by rfl

@[simp] theorem ofSeqDualLex_toSeqDualLex {n : ℕ} (x : Fin n → ℤ) :
    ofSeqDualLex (toSeqDualLex x) = x := by rfl

@[simp] theorem toSeqDualLex_ofSeqDualLex {n : ℕ} (x : Lex (Fin n → ℤᵒᵈ)) :
    toSeqDualLex (ofSeqDualLex x) = x := by rfl

/-- Embed a quadruple `(a, b, c, d)` into `Lex (Fin 4 → Lex (Fin n → ℤᵒᵈ))`. -/
def toQuadDualLex {n : ℕ} (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    Lex (Fin 4 → Lex (Fin n → ℤᵒᵈ)) :=
  toLex ![toSeqDualLex q.1, toSeqDualLex q.2.1, toSeqDualLex q.2.2.1, toSeqDualLex q.2.2.2]

theorem toQuadDualLex_def {n : ℕ} (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    toQuadDualLex q = toLex ![toSeqDualLex q.1, toSeqDualLex q.2.1,
      toSeqDualLex q.2.2.1, toSeqDualLex q.2.2.2] := by rfl

theorem toQuadDualLex_injective {n : ℕ} : Function.Injective (toQuadDualLex (n := n)) := by
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  have hf := congrArg ofLex h
  rw [toQuadDualLex_def, toQuadDualLex_def] at hf
  have h0 := toSeqDualLex_injective (by simpa using congrFun hf 0)
  have h1 := toSeqDualLex_injective (by simpa using congrFun hf 1)
  have h2 := toSeqDualLex_injective (by simpa using congrFun hf 2)
  have h3 := toSeqDualLex_injective (by simpa using congrFun hf 3)
  simp [h0, h1, h2, h3]

/-- Inverse of `toQuadDualLex`. -/
def ofQuadDualLex {n : ℕ} (x : Lex (Fin 4 → Lex (Fin n → ℤᵒᵈ))) :
    (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) :=
  (ofSeqDualLex (x 0), ofSeqDualLex (x 1), ofSeqDualLex (x 2), ofSeqDualLex (x 3))

@[simp] theorem ofQuadDualLex_toQuadDualLex {n : ℕ}
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    ofQuadDualLex (toQuadDualLex q) = q := by rcases q with ⟨a, b, c, d⟩; rfl

@[simp] theorem toQuadDualLex_ofQuadDualLex {n : ℕ} (x : Lex (Fin 4 → Lex (Fin n → ℤᵒᵈ))) :
    toQuadDualLex (ofQuadDualLex x) = x := by
  apply ofLex_inj.mp; funext i; fin_cases i <;> rfl

private lemma toLex_le_comp_perm_of_monotone {m : ℕ} {α : Type*} [LinearOrder α]
    {g : Fin m → α} (hg : Monotone g) (ρ : Equiv.Perm (Fin m)) : toLex g ≤ toLex (g ∘ ρ) := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨i, hpre, hi⟩ := hlt
  dsimp only [Pi.toLex_apply, Function.comp_apply] at hpre hi
  let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ g k ≤ g (ρ i)
  have hA_lt : ∀ k ∈ A, k < i := fun k hk ↦ by
    rw [Finset.mem_filter] at hk; by_contra hik
    exact absurd (hk.2.trans_lt hi) (not_lt.mpr (hg (not_lt.mp hik)))
  have hA_map : A.image ρ ⊆ A := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by simpa [hpre k (hA_lt k (Finset.mem_filter.mpr hk))] using hk.2⟩
  have hA_eq := Finset.eq_of_subset_of_card_le hA_map
    (by rw [Finset.card_image_of_injective _ ρ.injective])
  have hρi : ρ i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [← hA_eq, Finset.mem_image] at hρi
  obtain ⟨k, hkA, hki⟩ := hρi
  have := hA_lt k hkA; have := ρ.injective hki; omega

/-- Sort three sequences `(b, c, d)` into increasing `toSeqDualLex` (`1 < -1`) order via
`Tuple.sort`. -/
noncomputable def sortTriple {n : ℕ} (b c d : Fin n → ℤ) :
    (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) :=
  let t : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d]
  let s := t ∘ Tuple.sort t
  (ofSeqDualLex (s 0), ofSeqDualLex (s 1), ofSeqDualLex (s 2))

theorem sortTriple_def {n : ℕ} (b c d : Fin n → ℤ) :
    sortTriple b c d =
      let t : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d]
      let s := t ∘ Tuple.sort t
      (ofSeqDualLex (s 0), ofSeqDualLex (s 1), ofSeqDualLex (s 2)) := by rfl

theorem sortTriple_sorted {n : ℕ} (b c d : Fin n → ℤ) :
    toSeqDualLex (sortTriple b c d).1 ≤ toSeqDualLex (sortTriple b c d).2.1 ∧
      toSeqDualLex (sortTriple b c d).2.1 ≤ toSeqDualLex (sortTriple b c d).2.2 := by
  let t : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d]
  have hm := Tuple.monotone_sort t; rw [sortTriple_def]
  exact ⟨by simpa using hm (show (0 : Fin 3) ≤ 1 by decide),
    by simpa using hm (show (1 : Fin 3) ≤ 2 by decide)⟩

theorem sortTriple_exists_perm {n : ℕ} (b c d : Fin n → ℤ) :
    ∃ π : Equiv.Perm (Fin 3), reorderTriple π (b, c, d) = sortTriple b c d := by
  let t : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d]
  refine ⟨(Tuple.sort t)⁻¹, ?_⟩
  have hcomp : ∀ i : Fin 3, ![b, c, d] i = ofSeqDualLex (t i) := fun i ↦ by fin_cases i <;> rfl
  rw [reorderTriple_apply, inv_inv, sortTriple_def]; simp only [Function.comp_apply, hcomp]; rfl

theorem sortTriple_reorderTriple {n : ℕ} (π : Equiv.Perm (Fin 3)) (b c d : Fin n → ℤ) :
    sortTriple (reorderTriple π (b, c, d)).1 (reorderTriple π (b, c, d)).2.1
        (reorderTriple π (b, c, d)).2.2 = sortTriple b c d := by
  let t : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d]
  let t' : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex (reorderTriple π (b, c, d)).1,
    toSeqDualLex (reorderTriple π (b, c, d)).2.1, toSeqDualLex (reorderTriple π (b, c, d)).2.2]
  have ht' : t' = t ∘ ⇑π⁻¹ := by
    funext i
    rw [show t' i = toSeqDualLex (![(reorderTriple π (b, c, d)).1,
      (reorderTriple π (b, c, d)).2.1, (reorderTriple π (b, c, d)).2.2] i) from
        fin3_vec_map toSeqDualLex _ i, vec_reorderTriple, ← fin3_vec_map toSeqDualLex (b, c, d)]
    rfl
  have hs : t' ∘ Tuple.sort t' = t ∘ Tuple.sort t := by
    rw [ht']; exact Tuple.comp_perm_comp_sort_eq_comp_sort
  simp only [sortTriple_def, show ![toSeqDualLex (reorderTriple π (b, c, d)).1,
    toSeqDualLex (reorderTriple π (b, c, d)).2.1,
    toSeqDualLex (reorderTriple π (b, c, d)).2.2] = t' from rfl,
    show ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d] = t from rfl, hs]

theorem sortTriple_isMin {n : ℕ} (π : Equiv.Perm (Fin 3)) (b c d : Fin n → ℤ) :
    toLex ![toSeqDualLex (sortTriple b c d).1, toSeqDualLex (sortTriple b c d).2.1,
        toSeqDualLex (sortTriple b c d).2.2] ≤
      toLex ![toSeqDualLex (reorderTriple π (b, c, d)).1,
        toSeqDualLex (reorderTriple π (b, c, d)).2.1,
        toSeqDualLex (reorderTriple π (b, c, d)).2.2] := by
  let t : Fin 3 → Lex (Fin n → ℤᵒᵈ) := ![toSeqDualLex b, toSeqDualLex c, toSeqDualLex d]
  have h1 : ![toSeqDualLex (sortTriple b c d).1, toSeqDualLex (sortTriple b c d).2.1,
      toSeqDualLex (sortTriple b c d).2.2] = t ∘ Tuple.sort t := by funext i; fin_cases i <;> rfl
  have h2 : ![toSeqDualLex (reorderTriple π (b, c, d)).1,
      toSeqDualLex (reorderTriple π (b, c, d)).2.1,
      toSeqDualLex (reorderTriple π (b, c, d)).2.2] =
      (t ∘ Tuple.sort t) ∘ ⇑((Tuple.sort t)⁻¹ * π⁻¹) := by
    funext i
    rw [fin3_vec_map toSeqDualLex, vec_reorderTriple, ← fin3_vec_map toSeqDualLex (b, c, d)]
    simp [t]
  rw [h1, h2]
  exact toLex_le_comp_perm_of_monotone (Tuple.monotone_sort t) ((Tuple.sort t)⁻¹ * π⁻¹)

/-- Canonical representative `M_{A,B,C,D}` (`good.tex` lines 788–796) of the `{Op1, Op2}` class:
normalize the first entries via `posFirstSeq`, then sort `(b, c, d)` in `1 < -1` lex order. -/
noncomputable def normalizeAndSortQuad {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) :=
  (q.1, sortTriple (posFirstSeq q.2.1) (posFirstSeq q.2.2.1) (posFirstSeq q.2.2.2))

theorem normalizeAndSortQuad_def {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    normalizeAndSortQuad q =
      (q.1, sortTriple (posFirstSeq q.2.1) (posFirstSeq q.2.2.1) (posFirstSeq q.2.2.2)) := by rfl

theorem normalizeAndSortQuad_equiv₁₂ {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    GoodEquiv₁₂ q (normalizeAndSortQuad q) := by
  let ε : Fin 3 → Bool := fun i ↦ !decide (![q.2.1, q.2.2.1, q.2.2.2] i 0 = 1)
  have hpf : ∀ x : Fin n → ℤ, (if !decide (x 0 = 1) then -x else x) = posFirstSeq x := fun x ↦ by
    ext j; by_cases h : x 0 = 1 <;> simp [h]
  have hneg : negMaskQuad ε q =
      (q.1, posFirstSeq q.2.1, posFirstSeq q.2.2.1, posFirstSeq q.2.2.2) := by
    simp only [negMaskQuad_apply, negMaskTriple_apply, ε]
    exact Prod.ext rfl (Prod.ext (hpf _) (Prod.ext (hpf _) (hpf _)))
  obtain ⟨π, hπ⟩ := sortTriple_exists_perm (posFirstSeq q.2.1) (posFirstSeq q.2.2.1)
    (posFirstSeq q.2.2.2)
  exact ⟨π, ε, by rw [hneg, reorderQuad_apply, hπ, normalizeAndSortQuad_def]⟩

theorem normalizeAndSortQuad_eq_of_goodEquiv₁₂ {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (hb : q₁.2.1 0 = 1 ∨ q₁.2.1 0 = -1) (hc : q₁.2.2.1 0 = 1 ∨ q₁.2.2.1 0 = -1)
    (hd : q₁.2.2.2 0 = 1 ∨ q₁.2.2.2 0 = -1) (heq : GoodEquiv₁₂ q₁ q₂) :
    normalizeAndSortQuad q₁ = normalizeAndSortQuad q₂ := by
  obtain ⟨π, ε, rfl⟩ := heq
  have hp : ∀ {x : Fin n → ℤ} (f : Bool), (x 0 = 1 ∨ x 0 = -1) →
      posFirstSeq (if f then -x else x) = posFirstSeq x := fun f hx ↦ by
    cases f; exacts [rfl, posFirstSeq_neg hx]
  have hvi : ∀ i : Fin 3, posFirstSeq (![if ε 0 then -q₁.2.1 else q₁.2.1,
      if ε 1 then -q₁.2.2.1 else q₁.2.2.1, if ε 2 then -q₁.2.2.2 else q₁.2.2.2] i) =
      ![posFirstSeq q₁.2.1, posFirstSeq q₁.2.2.1, posFirstSeq q₁.2.2.2] i := fun i ↦ by
    fin_cases i; exacts [hp (ε 0) hb, hp (ε 1) hc, hp (ε 2) hd]
  rw [normalizeAndSortQuad_def, normalizeAndSortQuad_def, reorderQuad_apply, negMaskQuad_apply,
    negMaskTriple_apply]
  dsimp only
  rw [reorderTriple_apply, hvi (π⁻¹ 0), hvi (π⁻¹ 1), hvi (π⁻¹ 2),
    ← sortTriple_reorderTriple π (posFirstSeq q₁.2.1) (posFirstSeq q₁.2.2.1)
      (posFirstSeq q₁.2.2.2)]
  simp only [reorderTriple_apply]

theorem normalizeAndSortQuad_eq_iff {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (hb : q₁.2.1 0 = 1 ∨ q₁.2.1 0 = -1) (hc : q₁.2.2.1 0 = 1 ∨ q₁.2.2.1 0 = -1)
    (hd : q₁.2.2.2 0 = 1 ∨ q₁.2.2.2 0 = -1) :
    normalizeAndSortQuad q₁ = normalizeAndSortQuad q₂ ↔ GoodEquiv₁₂ q₁ q₂ :=
  ⟨fun h ↦ (normalizeAndSortQuad_equiv₁₂ q₁).trans (h ▸ (normalizeAndSortQuad_equiv₁₂ q₂).symm),
    normalizeAndSortQuad_eq_of_goodEquiv₁₂ hb hc hd⟩

private lemma toSeqDualLex_posFirstSeq_le {n : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hx0 : x 0 = 1 ∨ x 0 = -1) (f : Bool) :
    toSeqDualLex (posFirstSeq x) ≤ toSeqDualLex (if f then -x else x) := by
  by_cases hy : (if f then -x else x) 0 = 1
  · have heq : (if f then -x else x) = posFirstSeq x := by
      ext j; cases f <;> rcases hx0 with h | h <;> simp_all
    rw [heq]
  · refine le_of_lt ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, ?_⟩
    have hy_neg : (if f then -x else x) 0 = -1 := by
      cases f <;> rcases hx0 with h | h <;> simp_all
    dsimp only
    rw [toSeqDualLex_apply, toSeqDualLex_apply, OrderDual.toDual_lt_toDual,
      posFirstSeq_zero_eq_one hx0, hy_neg]
    norm_num

private lemma toQuadDualLex_le_iff_triple {n : ℕ} {a : Fin n → ℤ} {u₁ u₂ u₃ v₁ v₂ v₃ : Fin n → ℤ} :
    toQuadDualLex (a, u₁, u₂, u₃) ≤ toQuadDualLex (a, v₁, v₂, v₃) ↔
      toLex ![toSeqDualLex u₁, toSeqDualLex u₂, toSeqDualLex u₃] ≤
        toLex ![toSeqDualLex v₁, toSeqDualLex v₂, toSeqDualLex v₃] := by
  simp only [le_iff_lt_or_eq, toQuadDualLex_def]
  refine or_congr ?_ (by simp only [toLex_inj, funext_iff, Fin.forall_fin_succ]; simp)
  constructor
  · rintro ⟨i, hp, hi⟩
    fin_cases i
    · exact (lt_irrefl _ hi).elim
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, hi⟩
    · exact ⟨1, fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | exact hp 1 (by decide), hi⟩
    · exact ⟨2, fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | exact hp 1 (by decide) |
          exact hp 2 (by decide), hi⟩
  · rintro ⟨k, hp, hi⟩
    fin_cases k
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> first | exact absurd hj (by decide) | rfl, hi⟩
    · exact ⟨2, fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | rfl | exact hp 0 (by decide), hi⟩
    · exact ⟨3, fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | rfl | exact hp 0 (by decide) |
          exact hp 1 (by decide), hi⟩

theorem normalizeAndSortQuad_isMin {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (hb : q₁.2.1 0 = 1 ∨ q₁.2.1 0 = -1) (hc : q₁.2.2.1 0 = 1 ∨ q₁.2.2.1 0 = -1)
    (hd : q₁.2.2.2 0 = 1 ∨ q₁.2.2.2 0 = -1) (heq : GoodEquiv₁₂ q₁ q₂) :
    toQuadDualLex (normalizeAndSortQuad q₁) ≤ toQuadDualLex q₂ := by
  obtain ⟨π, ε, rfl⟩ := heq
  rw [normalizeAndSortQuad_def, reorderQuad_apply, negMaskQuad_apply]; dsimp only
  rw [toQuadDualLex_le_iff_triple]
  refine (sortTriple_isMin π (posFirstSeq q₁.2.1) (posFirstSeq q₁.2.2.1)
    (posFirstSeq q₁.2.2.2)).trans (Pi.toLex_monotone fun i ↦ ?_)
  have hk : ∀ j : Fin 3,
      toSeqDualLex (![(posFirstSeq q₁.2.1, posFirstSeq q₁.2.2.1, posFirstSeq q₁.2.2.2).1,
        (posFirstSeq q₁.2.1, posFirstSeq q₁.2.2.1, posFirstSeq q₁.2.2.2).2.1,
        (posFirstSeq q₁.2.1, posFirstSeq q₁.2.2.1, posFirstSeq q₁.2.2.2).2.2] j) ≤
      toSeqDualLex (![(negMaskTriple ε q₁.2).1, (negMaskTriple ε q₁.2).2.1,
        (negMaskTriple ε q₁.2).2.2] j) := fun j ↦ by
    fin_cases j
    · exact toSeqDualLex_posFirstSeq_le hb (ε 0)
    · exact toSeqDualLex_posFirstSeq_le hc (ε 1)
    · exact toSeqDualLex_posFirstSeq_le hd (ε 2)
  rw [fin3_vec_map toSeqDualLex, fin3_vec_map toSeqDualLex, vec_reorderTriple, vec_reorderTriple]
  exact hk (π⁻¹ i)

theorem normalizeAndSortQuad_pos_first {n : ℕ} [NeZero n]
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (hb : q.2.1 0 = 1 ∨ q.2.1 0 = -1) (hc : q.2.2.1 0 = 1 ∨ q.2.2.1 0 = -1)
    (hd : q.2.2.2 0 = 1 ∨ q.2.2.2 0 = -1) :
    (normalizeAndSortQuad q).2.1 0 = 1 ∧ (normalizeAndSortQuad q).2.2.1 0 = 1 ∧
      (normalizeAndSortQuad q).2.2.2 0 = 1 := by
  obtain ⟨π, hπ⟩ := sortTriple_exists_perm (posFirstSeq q.2.1) (posFirstSeq q.2.2.1)
    (posFirstSeq q.2.2.2)
  rw [normalizeAndSortQuad_def, ← hπ]
  exact reorderTriple_all (P := fun x : Fin n → ℤ ↦ x 0 = 1) π _
    ⟨posFirstSeq_zero_eq_one hb, posFirstSeq_zero_eq_one hc, posFirstSeq_zero_eq_one hd⟩

/-- Finite orbit `{ M_{σ(A,B,C,D)} | σ ∈ Aut(ℤ_n) }` (`good.tex` line 802), embedded in
`Lex (Fin 4 → Lex (Fin n → ℤᵒᵈ))`. -/
noncomputable def orbitNormFinset {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    Finset (Lex (Fin 4 → Lex (Fin n → ℤᵒᵈ))) :=
  @Finset.image _ _ (Classical.decEq _)
    (fun u : (ZMod n)ˣ ↦ toQuadDualLex (normalizeAndSortQuad
      (autQuad ((ZMod.AddAutEquivUnits n).symm (Additive.ofMul u)) q)))
    (Finset.univ : Finset (ZMod n)ˣ)

theorem orbitNormFinset_def {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    orbitNormFinset q = @Finset.image _ _ (Classical.decEq _)
      (fun u : (ZMod n)ˣ ↦ toQuadDualLex (normalizeAndSortQuad
        (autQuad ((ZMod.AddAutEquivUnits n).symm (Additive.ofMul u)) q)))
      (Finset.univ : Finset (ZMod n)ˣ) := by rfl

theorem orbitNormFinset_nonempty {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    (orbitNormFinset q).Nonempty :=
  ⟨_, (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨1, Finset.mem_univ _, rfl⟩⟩

/-- Canonical representative of the full `GoodEquiv` class (`good.tex` §4.5, lines 797–805):
the `Pi.Lex`-minimum (`1 < -1`) of `{ M_{σ(q)} | σ ∈ AddAut (ZMod n) }`. -/
noncomputable def canonicalGoodRep {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) :=
  ofQuadDualLex ((orbitNormFinset q).min' (orbitNormFinset_nonempty q))

theorem canonicalGoodRep_def {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    canonicalGoodRep q =
      ofQuadDualLex ((orbitNormFinset q).min' (orbitNormFinset_nonempty q)) := by rfl

private lemma canonicalGoodRep_eq_normalizeAndSort_aut {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    ∃ σ : AddAut (ZMod n), canonicalGoodRep q = normalizeAndSortQuad (autQuad σ q) := by
  have hmem : (orbitNormFinset q).min' (orbitNormFinset_nonempty q) ∈
      @Finset.image _ _ (Classical.decEq _)
        (fun u : (ZMod n)ˣ ↦ toQuadDualLex (normalizeAndSortQuad
          (autQuad ((ZMod.AddAutEquivUnits n).symm (Additive.ofMul u)) q)))
        (Finset.univ : Finset (ZMod n)ˣ) :=
    (orbitNormFinset q).min'_mem (orbitNormFinset_nonempty q)
  rw [@Finset.mem_image _ _ (Classical.decEq _)] at hmem
  rcases hmem with ⟨u, _, hu⟩
  exact ⟨(ZMod.AddAutEquivUnits n).symm (Additive.ofMul u),
    by rw [canonicalGoodRep_def, ← hu, ofQuadDualLex_toQuadDualLex]⟩

theorem canonicalGoodRep_equiv {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    GoodEquiv q (canonicalGoodRep q) := by
  obtain ⟨σ, hcanon⟩ := canonicalGoodRep_eq_normalizeAndSort_aut q
  obtain ⟨π, ε, hπ⟩ := (by rw [hcanon]; exact normalizeAndSortQuad_equiv₁₂ _ :
    GoodEquiv₁₂ (autQuad σ q) (canonicalGoodRep q))
  exact ⟨π, ε, σ, by rw [autQuad_reorderQuad, autQuad_negMaskQuad, hπ]⟩

theorem canonicalGoodRep_isGood {n : ℕ} [NeZero n]
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2) :
    IsGoodDefiningRows (canonicalGoodRep q).1 (canonicalGoodRep q).2.1
      (canonicalGoodRep q).2.2.1 (canonicalGoodRep q).2.2.2 :=
  (canonicalGoodRep_equiv q).isGoodDefiningRows h

theorem canonicalGoodRep_isNormalizedSearchQuadruple {n : ℕ} [NeZero n] (hn : Odd n)
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2) :
    IsNormalizedSearchQuadruple hn (canonicalGoodRep q).1 (canonicalGoodRep q).2.1
      (canonicalGoodRep q).2.2.1 (canonicalGoodRep q).2.2.2 := by
  obtain ⟨σ, hcanon⟩ := canonicalGoodRep_eq_normalizeAndSort_aut q
  have hgood := canonicalGoodRep_isGood h
  have haσ := h.autQuad σ
  have hpos := normalizeAndSortQuad_pos_first (isPmOneSeq_iff.mp haσ.isPmOneSeq_second 0)
    (isPmOneSeq_iff.mp haσ.isPmOneSeq_third 0) (isPmOneSeq_iff.mp haσ.isPmOneSeq_fourth 0)
  rw [← hcanon] at hpos; rw [isNormalizedSearchQuadruple_iff]
  exact ⟨hgood.isPmOneSeq_first, hgood.isPmOneSeq_second, hgood.isPmOneSeq_third,
    hgood.isPmOneSeq_fourth, hgood.isSkewSeq_first, hgood.isSymmSeq_second,
    hgood.isSymmSeq_third, hgood.isSymmSeq_fourth, hpos.1, hpos.2.1, hpos.2.2⟩

/-- `canonicalGoodRep q` is the global `Pi.Lex`-minimum (`1 < -1`) of the entire `GoodEquiv`
class of `q`. -/
theorem canonicalGoodRep_isMin {n : ℕ} [NeZero n]
    {q q' : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (hb : q.2.1 0 = 1 ∨ q.2.1 0 = -1) (hc : q.2.2.1 0 = 1 ∨ q.2.2.1 0 = -1)
    (hd : q.2.2.2 0 = 1 ∨ q.2.2.2 0 = -1) (heq : GoodEquiv q q') :
    toQuadDualLex (canonicalGoodRep q) ≤ toQuadDualLex q' := by
  obtain ⟨π, ε, σ, rfl⟩ := heq
  let u : (ZMod n)ˣ := (ZMod.AddAutEquivUnits n σ).toMul
  have hσ : σ = (ZMod.AddAutEquivUnits n).symm (Additive.ofMul u) := by
    change σ = (ZMod.AddAutEquivUnits n).symm (ZMod.AddAutEquivUnits n σ)
    rw [(ZMod.AddAutEquivUnits n).symm_apply_apply]
  have hmem : toQuadDualLex (normalizeAndSortQuad (autQuad σ q)) ∈ orbitNormFinset q := by
    rw [orbitNormFinset_def, @Finset.mem_image _ _ (Classical.decEq _)]
    exact ⟨u, Finset.mem_univ _, by rw [← hσ]⟩
  have hle1 : toQuadDualLex (canonicalGoodRep q) ≤
      toQuadDualLex (normalizeAndSortQuad (autQuad σ q)) := by
    rw [canonicalGoodRep_def, toQuadDualLex_ofQuadDualLex]
    exact (orbitNormFinset q).min'_le _ hmem
  have hle2 : toQuadDualLex (normalizeAndSortQuad (autQuad σ q)) ≤
      toQuadDualLex (autQuad σ (reorderQuad π (negMaskQuad ε q))) := by
    rw [autQuad_reorderQuad, autQuad_negMaskQuad]
    exact normalizeAndSortQuad_isMin
      (by simpa [autQuad_apply, autSeq_zero_index] using hb)
      (by simpa [autQuad_apply, autSeq_zero_index] using hc)
      (by simpa [autQuad_apply, autSeq_zero_index] using hd) ⟨π, ε, rfl⟩
  exact hle1.trans hle2

/-- Canonicality theorem (`good.tex` lines 784–805): two quadruples with `{±1}` initial entries
in `b, c, d` are equivalent under `GoodEquiv` iff they have the same `canonicalGoodRep`. -/
theorem canonicalGoodRep_eq_iff {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (hb₁ : q₁.2.1 0 = 1 ∨ q₁.2.1 0 = -1) (hc₁ : q₁.2.2.1 0 = 1 ∨ q₁.2.2.1 0 = -1)
    (hd₁ : q₁.2.2.2 0 = 1 ∨ q₁.2.2.2 0 = -1)
    (hb₂ : q₂.2.1 0 = 1 ∨ q₂.2.1 0 = -1) (hc₂ : q₂.2.2.1 0 = 1 ∨ q₂.2.2.1 0 = -1)
    (hd₂ : q₂.2.2.2 0 = 1 ∨ q₂.2.2.2 0 = -1) :
    canonicalGoodRep q₁ = canonicalGoodRep q₂ ↔ GoodEquiv q₁ q₂ :=
  ⟨fun h ↦ (canonicalGoodRep_equiv q₁).trans (h ▸ (canonicalGoodRep_equiv q₂).symm),
    fun h ↦ toQuadDualLex_injective (le_antisymm
      (canonicalGoodRep_isMin hb₁ hc₁ hd₁ (h.trans (canonicalGoodRep_equiv q₂)))
      (canonicalGoodRep_isMin hb₂ hc₂ hd₂ (h.symm.trans (canonicalGoodRep_equiv q₁))))⟩

theorem IsGoodDefiningRows.canonicalGoodRep_eq_iff {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h₁ : IsGoodDefiningRows q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2)
    (h₂ : IsGoodDefiningRows q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2) :
    canonicalGoodRep q₁ = canonicalGoodRep q₂ ↔ GoodEquiv q₁ q₂ :=
  Papers.arxiv_1811_05094.canonicalGoodRep_eq_iff
    (isPmOneSeq_iff.mp h₁.isPmOneSeq_second 0) (isPmOneSeq_iff.mp h₁.isPmOneSeq_third 0)
    (isPmOneSeq_iff.mp h₁.isPmOneSeq_fourth 0) (isPmOneSeq_iff.mp h₂.isPmOneSeq_second 0)
    (isPmOneSeq_iff.mp h₂.isPmOneSeq_third 0) (isPmOneSeq_iff.mp h₂.isPmOneSeq_fourth 0)

end CanonicalRepresentative

/-! ### Section 4.6 Compression Commutation and Lifting -/

section CompressionEquivalence

/-- Apply `threeCompress` componentwise to a quadruple of sequences. -/
def threeCompressQuad {n : ℕ}
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) :=
  (threeCompress q.1, threeCompress q.2.1, threeCompress q.2.2.1, threeCompress q.2.2.2)

theorem threeCompressQuad_def {n : ℕ} :
    (threeCompressQuad (n := n)) = fun q ↦
      (threeCompress q.1, threeCompress q.2.1, threeCompress q.2.2.1, threeCompress q.2.2.2) := by
  rfl

theorem threeCompressQuad_apply {n : ℕ}
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    threeCompressQuad q =
      (threeCompress q.1, threeCompress q.2.1, threeCompress q.2.2.1, threeCompress q.2.2.2) := by
  rfl

@[simp] theorem threeCompressQuad_reorderQuad {n : ℕ} (π : Equiv.Perm (Fin 3))
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    threeCompressQuad (reorderQuad π q) = reorderQuad π (threeCompressQuad q) := by
  simp only [threeCompressQuad_apply, reorderQuad_apply, reorderTriple_apply,
    fin3_vec_map threeCompress q.2]

@[simp] theorem threeCompressQuad_negMaskQuad {n : ℕ} (ε : Fin 3 → Bool)
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    threeCompressQuad (negMaskQuad ε q) = negMaskQuad ε (threeCompressQuad q) := by
  simp only [threeCompressQuad_apply, negMaskQuad_apply, negMaskTriple_apply]
  cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp

/-- Induced homomorphism `AddAut (ZMod n) →+ AddAut (ZMod (n / d))` via `ZMod.unitsMap` when
`d ∣ n`. -/
def addAutDivMap {n d : ℕ} (hd : d ∣ n) : AddAut (ZMod n) →+ AddAut (ZMod (n / d)) where
  toFun σ := (ZMod.AddAutEquivUnits (n / d)).symm
    (Additive.ofMul (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) (ZMod.AddAutEquivUnits n σ).toMul))
  map_zero' := by rw [map_zero, toMul_zero, map_one, ofMul_one, map_zero]
  map_add' σ₁ σ₂ := by rw [map_add, toMul_add, map_mul, ofMul_mul, map_add]

theorem addAutDivMap_def {n d : ℕ} (hd : d ∣ n) (σ : AddAut (ZMod n)) :
    addAutDivMap hd σ = (ZMod.AddAutEquivUnits (n / d)).symm (Additive.ofMul
      (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) (ZMod.AddAutEquivUnits n σ).toMul)) := by rfl

theorem addAutDivMap_surjective {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Function.Surjective (addAutDivMap hd) := by
  intro σ'
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (Nat.div_dvd_of_dvd hd)
    (ZMod.AddAutEquivUnits (n / d) σ').toMul
  refine ⟨(ZMod.AddAutEquivUnits n).symm (Additive.ofMul u), ?_⟩
  rw [addAutDivMap_def, (ZMod.AddAutEquivUnits n).apply_symm_apply, toMul_ofMul, hu,
    ofMul_toMul, (ZMod.AddAutEquivUnits (n / d)).symm_apply_apply]

/-- `compressSeq d` commutes with index automorphisms `autSeq σ` via `addAutDivMap hd`. -/
theorem compressSeq_comp_addAut {n d : ℕ} [NeZero n] [NeZero (n / d)] (hd : d ∣ n)
    (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    compressSeq d (autSeq σ x) = autSeq (addAutDivMap hd σ) (compressSeq d x) := by
  rw [← ofZModInt_toZModInt (compressSeq d (autSeq σ x)),
    ← ofZModInt_toZModInt (autSeq (addAutDivMap hd σ) (compressSeq d x))]
  congr 1
  let u : (ZMod n)ˣ := (ZMod.AddAutEquivUnits n σ).toMul
  let u' : (ZMod (n / d))ˣ := ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u
  have hu' : (ZMod.AddAutEquivUnits (n / d) (addAutDivMap hd σ)).toMul = u' := by
    rw [addAutDivMap_def, (ZMod.AddAutEquivUnits (n / d)).apply_symm_apply, toMul_ofMul]
  ext m
  rw [toZModInt_compressSeq_eq_cyclicPeriodize hd, toZModInt_autSeq, hu',
    toZModInt_compressSeq_eq_cyclicPeriodize hd]
  have hfun : toZModInt (autSeq σ x) = fun y ↦ toZModInt x (u.val * y) :=
    funext (toZModInt_autSeq σ x)
  rw [hfun, ZMod.cyclicPeriodize_def, ZMod.cyclicPeriodize_def]; dsimp only
  let π : ZMod n →+* ZMod (n / d) := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d))
  have hπu : π u.val = u'.val := rfl
  refine Finset.sum_bij (fun k _ ↦ u.val * k) ?_ (fun _ _ _ _ h ↦ u.mulLeft.injective h) ?_
    fun _ _ ↦ rfl
  · intro k hk; rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by change π (u.val * k) = u'.val * m; rw [map_mul, hπu, hk.2]⟩
  · intro k' hk'; rw [Finset.mem_filter] at hk'
    refine ⟨u⁻¹.val * k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by rw [← mul_assoc, u.mul_inv, one_mul]⟩
    have hπinv : π u⁻¹.val = u'⁻¹.val := by
      change (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u⁻¹).val = u'⁻¹.val; rw [map_inv]
    change π (u⁻¹.val * k') = m
    rw [map_mul, hπinv, show π k' = u'.val * m from hk'.2, ← mul_assoc, u'.inv_mul, one_mul]

/-- `3`-compression commutes with index automorphisms `autSeq σ`. -/
theorem threeCompress_comp_addAut {n : ℕ} [NeZero n] [NeZero (n / 3)] (hd : 3 ∣ n)
    (σ : AddAut (ZMod n)) (x : Fin n → ℤ) :
    threeCompress (autSeq σ x) = autSeq (addAutDivMap hd σ) (threeCompress x) := by
  rw [threeCompress_eq_compressSeq hd, threeCompress_eq_compressSeq hd]
  exact compressSeq_comp_addAut hd σ x

/-- `threeCompressQuad` commutes with Operation 3 (`autQuad`). -/
theorem threeCompressQuad_autQuad {n : ℕ} [NeZero n] [NeZero (n / 3)] (hd : 3 ∣ n)
    (σ : AddAut (ZMod n)) (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    threeCompressQuad (autQuad σ q) = autQuad (addAutDivMap hd σ) (threeCompressQuad q) := by
  simp only [threeCompressQuad_apply, autQuad_apply, threeCompress_comp_addAut hd]

/-- Restricted equivalence using only Operation 1 (`reorderQuad`) and Operation 3 (`autQuad`),
without negation (`good.tex` §4.6, lines 843–849). -/
def ReorderAutEquiv {n : ℕ} [NeZero n]
    (q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) : Prop :=
  ∃ (π : Equiv.Perm (Fin 3)) (σ : AddAut (ZMod n)), autQuad σ (reorderQuad π q₁) = q₂

theorem reorderAutEquiv_def {n : ℕ} [NeZero n]
    (q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    ReorderAutEquiv q₁ q₂ = (∃ (π : Equiv.Perm (Fin 3)) (σ : AddAut (ZMod n)),
      autQuad σ (reorderQuad π q₁) = q₂) := by rfl

theorem reorderAutEquiv_iff {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)} :
    ReorderAutEquiv q₁ q₂ ↔ ∃ (π : Equiv.Perm (Fin 3)) (σ : AddAut (ZMod n)),
      autQuad σ (reorderQuad π q₁) = q₂ := by rfl

theorem ReorderAutEquiv.to_goodEquiv {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : ReorderAutEquiv q₁ q₂) : GoodEquiv q₁ q₂ := by
  obtain ⟨π, σ, rfl⟩ := h; exact ⟨π, fun _ ↦ false, σ, by rw [negMaskQuad_false]⟩

theorem ReorderAutEquiv.refl {n : ℕ} [NeZero n]
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) : ReorderAutEquiv q q :=
  ⟨1, 0, by rw [reorderQuad_one, autQuad_zero]⟩

theorem ReorderAutEquiv.symm {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : ReorderAutEquiv q₁ q₂) : ReorderAutEquiv q₂ q₁ := by
  obtain ⟨π, σ, rfl⟩ := h
  refine ⟨π⁻¹, -σ, ?_⟩
  rw [← autQuad_reorderQuad, ← autQuad_add, add_neg_cancel, autQuad_zero,
    ← reorderQuad_mul, inv_mul_cancel, reorderQuad_one]

theorem ReorderAutEquiv.trans {n : ℕ} [NeZero n]
    {q₁ q₂ q₃ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h₁₂ : ReorderAutEquiv q₁ q₂) (h₂₃ : ReorderAutEquiv q₂ q₃) : ReorderAutEquiv q₁ q₃ := by
  obtain ⟨π₁, σ₁, rfl⟩ := h₁₂
  obtain ⟨π₂, σ₂, rfl⟩ := h₂₃
  exact ⟨π₂ * π₁, σ₁ + σ₂, by rw [autQuad_add, ← autQuad_reorderQuad, reorderQuad_mul]⟩

theorem equivalence_reorderAutEquiv {n : ℕ} [NeZero n] :
    Equivalence (ReorderAutEquiv (n := n)) :=
  ⟨ReorderAutEquiv.refl, ReorderAutEquiv.symm, ReorderAutEquiv.trans⟩

theorem ReorderAutEquiv.isGoodDefiningRows {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (heq : ReorderAutEquiv q₁ q₂) (h : IsGoodDefiningRows q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2) :
    IsGoodDefiningRows q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 :=
  heq.to_goodEquiv.isGoodDefiningRows h

/-- `ReorderAutEquiv` preserves positive first entries `b 0 = c 0 = d 0 = 1`. -/
theorem ReorderAutEquiv.pos_first {n : ℕ} [NeZero n]
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (heq : ReorderAutEquiv q₁ q₂) (hb : q₁.2.1 0 = 1) (hc : q₁.2.2.1 0 = 1)
    (hd : q₁.2.2.2 0 = 1) : q₂.2.1 0 = 1 ∧ q₂.2.2.1 0 = 1 ∧ q₂.2.2.2 0 = 1 := by
  obtain ⟨π, σ, rfl⟩ := heq
  rw [autQuad_apply]; dsimp only
  rw [autSeq_zero_index, autSeq_zero_index, autSeq_zero_index, reorderQuad_apply]
  exact reorderTriple_all (P := fun x : Fin n → ℤ ↦ x 0 = 1) π q₁.2 ⟨hb, hc, hd⟩

/-- **Section 4.6 lifting theorem (`good.tex` lines 846–849)**: if `threeCompressQuad q` is
equivalent to `c'` via `ReorderAutEquiv`, then by surjectivity of `ZMod.unitsMap` there exists
`qLift` equivalent to `q` via `ReorderAutEquiv` (hence also `GoodEquiv`) whose `3`-compression
equals `c'`. -/
theorem ReorderAutEquiv.exists_lift_threeCompressQuad {n : ℕ} [NeZero n] [NeZero (n / 3)]
    (hd : 3 ∣ n) {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    {c' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)}
    (hc : ReorderAutEquiv (threeCompressQuad q) c') :
    ∃ qLift : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ),
      ReorderAutEquiv q qLift ∧ threeCompressQuad qLift = c' := by
  obtain ⟨π, σ', hσ'⟩ := hc
  obtain ⟨σ, rfl⟩ := addAutDivMap_surjective hd σ'
  refine ⟨autQuad σ (reorderQuad π q), ⟨π, σ, rfl⟩, ?_⟩
  rw [threeCompressQuad_autQuad hd, threeCompressQuad_reorderQuad, hσ']

/-- Normalized search-quadruple lifting corollary (`good.tex` lines 846–849): lifting a
`ReorderAutEquiv`-equivalent compressed quadruple preserves `IsNormalizedSearchQuadruple` and
`IsGoodDefiningRows`. -/
theorem ReorderAutEquiv.exists_lift_isNormalizedSearchQuadruple {n : ℕ} [NeZero n] [NeZero (n / 3)]
    (hn : Odd n) (hd : 3 ∣ n) {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    {c' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)}
    (hc : ReorderAutEquiv (threeCompressQuad q) c')
    (hq : IsGoodDefiningRows q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hnorm : IsNormalizedSearchQuadruple hn q.1 q.2.1 q.2.2.1 q.2.2.2) :
    ∃ qLift : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ),
      ReorderAutEquiv q qLift ∧ GoodEquiv q qLift ∧ threeCompressQuad qLift = c' ∧
        IsGoodDefiningRows qLift.1 qLift.2.1 qLift.2.2.1 qLift.2.2.2 ∧
        IsNormalizedSearchQuadruple hn qLift.1 qLift.2.1 qLift.2.2.1 qLift.2.2.2 := by
  obtain ⟨qLift, hre, hcomp⟩ := hc.exists_lift_threeCompressQuad hd
  have hgood := hre.isGoodDefiningRows hq
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  simp_rw [isNormalizedSearchQuadruple_iff]
  obtain ⟨hpos1, hpos2, hpos3⟩ := hre.pos_first hnorm.2.2.2.2.2.2.2.2.1
    hnorm.2.2.2.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.2.2.2
  exact ⟨qLift, hre, hre.to_goodEquiv, hcomp, hgood, hgood.isPmOneSeq_first,
    hgood.isPmOneSeq_second, hgood.isPmOneSeq_third, hgood.isPmOneSeq_fourth,
    hgood.isSkewSeq_first, hgood.isSymmSeq_second, hgood.isSymmSeq_third,
    hgood.isSymmSeq_fourth, hpos1, hpos2, hpos3⟩

/-- Forward equivariance of `threeCompressQuad` under full `GoodEquiv`. -/
theorem GoodEquiv.threeCompressQuad {n : ℕ} [NeZero n] [NeZero (n / 3)] (hd : 3 ∣ n)
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)} (h : GoodEquiv q₁ q₂) :
    GoodEquiv (Papers.arxiv_1811_05094.threeCompressQuad q₁)
      (Papers.arxiv_1811_05094.threeCompressQuad q₂) := by
  obtain ⟨π, ε, σ, rfl⟩ := h
  refine ⟨π, ε, addAutDivMap hd σ, ?_⟩
  rw [threeCompressQuad_autQuad hd, threeCompressQuad_reorderQuad, threeCompressQuad_negMaskQuad]

/-- Forward equivariance of `threeCompressQuad` under `ReorderAutEquiv`. -/
theorem ReorderAutEquiv.threeCompressQuad {n : ℕ} [NeZero n] [NeZero (n / 3)] (hd : 3 ∣ n)
    {q₁ q₂ : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)}
    (h : ReorderAutEquiv q₁ q₂) :
    ReorderAutEquiv (Papers.arxiv_1811_05094.threeCompressQuad q₁)
      (Papers.arxiv_1811_05094.threeCompressQuad q₂) := by
  obtain ⟨π, σ, rfl⟩ := h
  exact ⟨π, addAutDivMap hd σ, by rw [threeCompressQuad_autQuad hd, threeCompressQuad_reorderQuad]⟩

end CompressionEquivalence

end Papers.arxiv_1811_05094

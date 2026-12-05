module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuji Kawai, Giovanni Sambin, "The
   principle of pointfree continuity", arXiv:1802.04512 (v4), https://arxiv.org/abs/1802.04512,
   DOI: https://doi.org/10.23638/LMCS-15(1:22)2019. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_1802_04512.ImageFactorisation
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Continuity on Formal Real Numbers and the Formal Unit Interval

Section 4 (and Section 1 remark) of Kawai and Sambin (`arXiv:1802.04512v4`, LMCS 2019):
`formalReal`, `formalUnitInterval`, `ratIdealPoint`, Cederquist–Negri compactness
(`formalUnitInterval_compact`), finite covers (`idealPointCov_formalReal_finset_iff`),
equivalences (`spatiality_formalReal_equivalences`,
`popcFormalUnitInterval_iff_pointfreeContinuity_formalNat`),
`PoPCFormalUnitInterval.pointfreeContinuity_formalReal`, and
`isCompactFormalUnitInterval_classical`.

## Source correspondence (`ContMF_lmcs_arXiv_20190219.tex`, `arXiv:1802.04512v4`)
- Section 1 (lines 238--241) & Section 4 (Definition 4.1 `eg:FormalReal`, Lemma 4.2 `lem:FinCovR`,
  Theorem 4.3 `thm:SpatialityFR`, Corollary 4.4, lines 2187--2344).
-/

public section
universe u v
namespace Papers.arxiv_1802_04512
open FormalTopology

/-! ### Formal real numbers and the formal unit interval -/

/-- Nonempty open rational interval `(p, q)` with `p < q`, forming `S_ℛ`. -/
@[ext] structure RatInterval where
  /-- Left rational endpoint. -/ p : ℚ
  /-- Right rational endpoint. -/ q : ℚ
  /-- Strict endpoint ordering `p < q`. -/ lt : p < q

instance instDecidableEqRatInterval : DecidableEq RatInterval := fun I J ↦
  if hp : I.p = J.p then if hq : I.q = J.q then isTrue (RatInterval.ext hp hq)
    else isFalse fun h ↦ hq (congrArg RatInterval.q h)
  else isFalse fun h ↦ hp (congrArg RatInterval.p h)
instance instInhabitedRatInterval : Inhabited RatInterval := ⟨⟨0, 1, zero_lt_one⟩⟩

/-- Inclusion preorder `(p, q) ≤_ℛ (p', q') ↔ p' ≤ p ∧ q ≤ q'` on rational intervals. -/
def formalRealLe (I J : RatInterval) : Prop := J.p ≤ I.p ∧ I.q ≤ J.q
theorem formalRealLe_def (I J : RatInterval) :
    formalRealLe I J ↔ J.p ≤ I.p ∧ I.q ≤ J.q := Iff.rfl
@[simp, grind =] theorem formalRealLe_iff {I J} :
    formalRealLe I J ↔ J.p ≤ I.p ∧ I.q ≤ J.q := Iff.rfl
theorem formalRealLe_refl (I : RatInterval) : formalRealLe I I := ⟨le_rfl, le_rfl⟩
theorem formalRealLe.trans {I J K} (h₁ : formalRealLe I J) (h₂ : formalRealLe J K) :
    formalRealLe I K := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

/-- Strict inclusion relation `(p, q) <_ℛ (p', q') ↔ p' < p ∧ q < q'` on rational intervals. -/
def formalRealLt (I J : RatInterval) : Prop := J.p < I.p ∧ I.q < J.q
theorem formalRealLt_def (I J : RatInterval) :
    formalRealLt I J ↔ J.p < I.p ∧ I.q < J.q := Iff.rfl
@[simp, grind =] theorem formalRealLt_iff {I J} :
    formalRealLt I J ↔ J.p < I.p ∧ I.q < J.q := Iff.rfl
theorem formalRealLt.trans {I J K} (h₁ : formalRealLt I J) (h₂ : formalRealLt J K) :
    formalRealLt I K := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
theorem formalRealLt.trans_le {I J K} (h₁ : formalRealLt I J) (h₂ : formalRealLe J K) :
    formalRealLt I K := ⟨h₂.1.trans_lt h₁.1, h₁.2.trans_le h₂.2⟩
theorem formalRealLt.formalRealLe {I J} (h : formalRealLt I J) :
    Papers.arxiv_1802_04512.formalRealLe I J := ⟨h.1.le, h.2.le⟩

private def ratMid (a b : ℚ) : ℚ := (a + b) / 2
private theorem lt_ratMid {a b : ℚ} (h : a < b) : a < ratMid a b :=
  (add_self_div_two a).symm.trans_lt (div_lt_div_of_pos_right (add_lt_add_right h a) zero_lt_two)
private theorem ratMid_lt {a b : ℚ} (h : a < b) : ratMid a b < b :=
  (div_lt_div_of_pos_right (add_lt_add_left h b) zero_lt_two).trans_eq (add_self_div_two b)

/-- Inductively generated cover `◁_ℛ` of the formal topology of real numbers. -/
inductive FormalRealCov : RatInterval → Set RatInterval → Prop where
  /-- Reflexivity. -/ | mem {I U} : I ∈ U → FormalRealCov I U
  /-- Monotonicity along `≤_ℛ`. -/
  | le {I J U} : formalRealLe I J → FormalRealCov J U → FormalRealCov I U
  /-- Shrinking along `<_ℛ`. -/
  | shrink {I U} : (∀ J : RatInterval, formalRealLt J I → FormalRealCov J U) → FormalRealCov I U
  /-- Overlapping binary split for `p < p' < q' < q`. -/
  | split {p p' q' q : ℚ} (hp : p < p') (hpq : p' < q') (hq : q' < q) {U} :
      FormalRealCov ⟨p, q', lt_trans hp hpq⟩ U → FormalRealCov ⟨p', q, lt_trans hpq hq⟩ U →
      FormalRealCov ⟨p, q, lt_trans (lt_trans hp hpq) hq⟩ U

private theorem FormalRealCov.split_iv {I p' q' U} (hp : I.p < p') (hpq : p' < q')
    (hq : q' < I.q) (h₁ : FormalRealCov ⟨I.p, q', lt_trans hp hpq⟩ U)
    (h₂ : FormalRealCov ⟨p', I.q, lt_trans hpq hq⟩ U) : FormalRealCov I U :=
  .le ⟨le_rfl, le_rfl⟩ (.split hp hpq hq h₁ h₂)

theorem isBasicCover_formalRealCov : IsBasicCover FormalRealCov :=
  ⟨fun _ _ ↦ .mem, fun {_ _ _} hIU hUV ↦ by
    induction hIU with
    | mem h => exact hUV _ h
    | le hIJ _ ih => exact .le hIJ (ih hUV)
    | shrink _ ih => exact .shrink fun J hJI ↦ ih J hJI hUV
    | split hp hpq hq _ _ ih₁ ih₂ => exact .split hp hpq hq (ih₁ hUV) (ih₂ hUV)⟩

private theorem formalRealCov_le_trans {a U} (haU : FormalRealCov a U) :
    ∀ {c W}, formalRealLe c a →
      (∀ u ∈ U, ∀ d, formalRealLe d c → formalRealLe d u → FormalRealCov d W) →
      FormalRealCov c W := by
  induction haU with
  | mem ha => exact fun hca hUW ↦ hUW _ ha _ (formalRealLe_refl _) hca
  | le haa' _ ih => exact fun hca hUW ↦ ih (hca.trans haa') hUW
  | shrink _ ih =>
    exact fun hca hUW ↦ .shrink fun c' hc'c ↦ ih c' (hc'c.trans_le hca) (formalRealLe_refl c')
      fun u hu d hdc' ↦ hUW u hu d (hdc'.trans hc'c.formalRealLe)
  | @split _ p' q' _ _ hpq _ _ _ _ ih₁ ih₂ =>
    refine fun {c W} hca hUW ↦ ?_
    if hcq : c.q ≤ q' then exact ih₁ ⟨hca.1, hcq⟩ hUW
    else if hpc : p' ≤ c.p then exact ih₂ ⟨hpc, hca.2⟩ hUW
    else
      have hp' := lt_of_not_ge hpc; have hq' := lt_of_not_ge hcq
      exact .split_iv hp' hpq hq'
        (ih₁ ⟨hca.1, le_rfl⟩ fun u hu e hed ↦ hUW u hu e (hed.trans ⟨le_rfl, hq'.le⟩))
        (ih₂ ⟨le_rfl, hca.2⟩ fun u hu e hed ↦ hUW u hu e (hed.trans ⟨hp'.le, le_rfl⟩))

theorem isConvergentCover_formalRealCov : IsConvergentCover FormalRealCov :=
  ⟨isBasicCover_formalRealCov, fun a _ _ haU haV ↦
    formalRealCov_le_trans haU (formalRealLe_refl a) fun u hu _ hda hdu ↦
      formalRealCov_le_trans haV hda fun v hv _ hed hev ↦
        .mem ⟨u, hu, v, hv, .le (hed.trans hdu) (.mem rfl), .le hev (.mem rfl)⟩⟩

/-- Bundled convergent cover `(S_ℛ, ◁_ℛ)` of the formal real numbers. -/
@[expose] def formalRealConvergentCover : ConvergentCover.{0} where
  carrier := RatInterval; cov := FormalRealCov; isBasicCover := isBasicCover_formalRealCov
  convergent _ _ _ := isConvergentCover_formalRealCov.convergent
/-- The formal topology of real numbers `ℛ = (S_ℛ, ◁_ℛ, ⋉_ℛ)` with greatest positivity. -/
@[expose] def formalReal : PositiveTopology.{0} := formalRealConvergentCover.toMaxPositiveTopology
@[simp] theorem formalReal_carrier : (formalReal : Type) = RatInterval := by rfl
@[simp, grind =] theorem formalReal_cov (I U) : formalReal.cov I U ↔ FormalRealCov I U := by rfl
@[simp, grind =] theorem formalReal_pos (I U) :
    formalReal.pos I U ↔ maxPositivityRel FormalRealCov I U := by rfl
theorem hasMaxPositivity_formalReal : HasMaxPositivity formalReal :=
  (hasMaxPositivity_def formalReal).mpr fun _ _ h ↦ h

/-- Inductively generated cover `◁_{ℐ[0,1]}` of the formal unit interval. -/
inductive FormalUnitIntervalCov : RatInterval → Set RatInterval → Prop where
  /-- Reflexivity. -/ | mem {I U} : I ∈ U → FormalUnitIntervalCov I U
  /-- Subset weakening. -/
  | mono {I U V} : FormalUnitIntervalCov I U → U ⊆ V → FormalUnitIntervalCov I V
  /-- Monotonicity along `≤_ℛ`. -/
  | le {I J U} : formalRealLe I J → FormalUnitIntervalCov J U → FormalUnitIntervalCov I U
  /-- Shrinking along `<_ℛ`. -/
  | shrink {I U} : (∀ J, formalRealLt J I → FormalUnitIntervalCov J U) → FormalUnitIntervalCov I U
  /-- Overlapping binary split for `p < p' < q' < q`. -/
  | split {p p' q' q : ℚ} (hp : p < p') (hpq : p' < q') (hq : q' < q) {U} :
      FormalUnitIntervalCov ⟨p, q', lt_trans hp hpq⟩ U →
      FormalUnitIntervalCov ⟨p', q, lt_trans hpq hq⟩ U →
      FormalUnitIntervalCov ⟨p, q, lt_trans (lt_trans hp hpq) hq⟩ U
  /-- Intervals strictly left of `0` are covered by `∅`. -/
  | left_empty {p q : ℚ} (hpq : p < q) (hq0 : q < 0) : FormalUnitIntervalCov ⟨p, q, hpq⟩ ∅
  /-- Intervals strictly right of `1` are covered by `∅`. -/
  | right_empty {p q : ℚ} (hpq : p < q) (h1p : 1 < p) : FormalUnitIntervalCov ⟨p, q, hpq⟩ ∅

private theorem formalRealCov_to_unit {I W U} (h : FormalRealCov I W)
    (hW : ∀ J ∈ W, FormalUnitIntervalCov J U) : FormalUnitIntervalCov I U := by
  induction h with
  | mem hJ => exact hW _ hJ
  | le hIJ _ ih => exact .le hIJ (ih hW)
  | shrink _ ih => exact .shrink fun J hJI ↦ ih J hJI hW
  | split hp hpq hq _ _ ih₁ ih₂ => exact .split hp hpq hq (ih₁ hW) (ih₂ hW)

/-- Basic intervals lying strictly outside `[0, 1]`, satisfying `q < 0` or `1 < p`. -/
def unitOutside : Set RatInterval := {I | I.q < 0 ∨ 1 < I.p}
@[simp, grind =] theorem mem_unitOutside_iff {I} : I ∈ unitOutside ↔ I.q < 0 ∨ 1 < I.p := by rfl
private theorem FormalUnitIntervalCov.of_out {I} (hI : I ∈ unitOutside) (U : Set RatInterval) :
    FormalUnitIntervalCov I U :=
  hI.elim (fun hq ↦ .le ⟨le_rfl, le_rfl⟩ ((left_empty I.lt hq).mono (Set.empty_subset U)))
    fun hp ↦ .le ⟨le_rfl, le_rfl⟩ ((right_empty I.lt hp).mono (Set.empty_subset U))

theorem formalUnitIntervalCov_iff_formalRealCov_unitOutside (I : RatInterval)
    (U : Set RatInterval) : FormalUnitIntervalCov I U ↔ FormalRealCov I (unitOutside ∪ U) := by
  refine ⟨fun h ↦ ?_, fun h ↦ formalRealCov_to_unit h fun _ hJ ↦ hJ.elim (.of_out · U) .mem⟩
  induction h with
  | mem hIU => exact .mem (.inr hIU)
  | mono _ hsub ih =>
    exact isBasicCover_formalRealCov.mono (Set.union_subset_union_right _ hsub) ih
  | le hIJ _ ih => exact .le hIJ ih
  | shrink _ ih => exact .shrink ih
  | split hp hpq hq _ _ ih₁ ih₂ => exact .split hp hpq hq ih₁ ih₂
  | left_empty _ hq => exact .mem (.inl (.inl hq))
  | right_empty _ hp => exact .mem (.inl (.inr hp))

theorem isBasicCover_formalUnitIntervalCov : IsBasicCover FormalUnitIntervalCov :=
  ⟨fun _ _ ↦ .mem, fun {_ _ _} hIU hUV ↦
    (formalUnitIntervalCov_iff_formalRealCov_unitOutside _ _).mpr (isBasicCover_formalRealCov.trans
      ((formalUnitIntervalCov_iff_formalRealCov_unitOutside _ _).mp hIU) fun _ hJ ↦ hJ.elim
        (.mem ∘ .inl) fun hJU ↦
          (formalUnitIntervalCov_iff_formalRealCov_unitOutside _ _).mp (hUV _ hJU))⟩

theorem isConvergentCover_formalUnitIntervalCov : IsConvergentCover FormalUnitIntervalCov :=
  ⟨isBasicCover_formalUnitIntervalCov, fun a U V haU haV ↦
    formalRealCov_to_unit (isConvergentCover_formalRealCov.convergent
      ((formalUnitIntervalCov_iff_formalRealCov_unitOutside a U).mp haU)
      ((formalUnitIntervalCov_iff_formalRealCov_unitOutside a V).mp haV)) fun _ ↦ by
      rintro ⟨u, huO | huU, v, hv, hcu, hcv⟩
      · exact formalRealCov_to_unit hcu fun _ hx ↦ .of_out (Set.mem_singleton_iff.mp hx ▸ huO) _
      · exact hv.elim (fun hvO ↦ formalRealCov_to_unit hcv fun _ hx ↦
            .of_out (Set.mem_singleton_iff.mp hx ▸ hvO) _)
          fun hvV ↦ .mem ⟨u, huU, v, hvV, formalRealCov_to_unit hcu fun _ ↦ .mem,
            formalRealCov_to_unit hcv fun _ ↦ .mem⟩⟩

/-- Bundled convergent cover `(S_ℛ, ◁_{ℐ[0,1]})` of the formal unit interval. -/
@[expose] def formalUnitIntervalConvergentCover : ConvergentCover.{0} where
  carrier := RatInterval; cov := FormalUnitIntervalCov
  isBasicCover := isBasicCover_formalUnitIntervalCov
  convergent _ _ _ := isConvergentCover_formalUnitIntervalCov.convergent
/-- The formal unit interval `ℐ[0,1] = (S_ℛ, ◁_{ℐ[0,1]}, ⋉_{ℐ[0,1]})` with max positivity. -/
@[expose] def formalUnitInterval : PositiveTopology.{0} :=
  formalUnitIntervalConvergentCover.toMaxPositiveTopology
@[simp] theorem formalUnitInterval_carrier : (formalUnitInterval : Type) = RatInterval := by rfl
@[simp, grind =] theorem formalUnitInterval_cov (I U) :
    formalUnitInterval.cov I U ↔ FormalUnitIntervalCov I U := by rfl
@[simp, grind =] theorem formalUnitInterval_pos (I U) :
    formalUnitInterval.pos I U ↔ maxPositivityRel FormalUnitIntervalCov I U := by rfl
theorem hasMaxPositivity_formalUnitInterval : HasMaxPositivity formalUnitInterval :=
  (hasMaxPositivity_def formalUnitInterval).mpr fun _ _ h ↦ h

/-! ### Rational ideal points and `[0, 1] ⊆ IPt(ℛ)` -/

private theorem ratIdealPoint_splits {r : ℚ} {I U} (hIU : FormalRealCov I U)
    (hr : I.p < r ∧ r < I.q) : ∃ J ∈ U, J.p < r ∧ r < J.q := by
  induction hIU with
  | mem h => exact ⟨_, h, hr⟩
  | le hIJ _ ih => exact ih ⟨hIJ.1.trans_lt hr.1, hr.2.trans_le hIJ.2⟩
  | shrink _ ih =>
    exact ih ⟨ratMid _ r, ratMid r _, (ratMid_lt hr.1).trans (lt_ratMid hr.2)⟩
      ⟨lt_ratMid hr.1, ratMid_lt hr.2⟩ ⟨ratMid_lt hr.1, lt_ratMid hr.2⟩
  | @split _ _ q' _ _ hpq _ _ _ _ ih₁ ih₂ =>
    exact if hrq' : r < q' then ih₁ ⟨hr.1, hrq'⟩ else ih₂ ⟨hpq.trans_le (le_of_not_gt hrq'), hr.2⟩

private theorem formalRealLe_of_singleton_cov {I J} (h : FormalRealCov I {J}) :
    formalRealLe I J := by
  have hr : ∀ r : ℚ, I.p < r → r < I.q → J.p < r ∧ r < J.q := fun r hp hq ↦
    let ⟨_, huJ, hu⟩ := ratIdealPoint_splits h ⟨hp, hq⟩; Set.mem_singleton_iff.mp huJ ▸ hu
  refine ⟨le_of_not_gt fun h1 ↦ ?_, le_of_not_gt fun h2 ↦ ?_⟩
  · have hm := lt_min I.lt h1; exact lt_irrefl _ ((hr _ (lt_ratMid hm)
      ((ratMid_lt hm).trans_le (min_le_left _ _))).1.trans
      ((ratMid_lt hm).trans_le (min_le_right _ _)))
  · have hm := max_lt I.lt h2; exact lt_irrefl _ (((le_max_right _ _).trans_lt (lt_ratMid hm)).trans
      (hr _ ((le_max_left _ _).trans_lt (lt_ratMid hm)) (ratMid_lt hm)).2)

private theorem isIdealPoint_formalReal_iff (α : Set RatInterval) :
    IsIdealPoint formalReal α ↔ α.Nonempty ∧
      (∀ I ∈ α, ∀ J ∈ α, ∃ M ∈ α, formalRealLe M I ∧ formalRealLe M J) ∧
      ∀ I ∈ α, ∀ U, FormalRealCov I U → ∃ u ∈ U, u ∈ α :=
  ((isIdealPoint_iff_isFormalPoint_of_hasMaxPositivity hasMaxPositivity_formalReal α).trans
    (isFormalPoint_def formalRealConvergentCover α)).trans (and_congr_right' (and_congr_left'
    ⟨fun h I hI J hJ ↦ let ⟨M, hM, h1, h2⟩ := h I hI J hJ
      ⟨M, hM, formalRealLe_of_singleton_cov h1, formalRealLe_of_singleton_cov h2⟩,
     fun h I hI J hJ ↦ let ⟨M, hM, h1, h2⟩ := h I hI J hJ
      ⟨M, hM, .le h1 (.mem rfl), .le h2 (.mem rfl)⟩⟩))

/-- Ideal point of `formalReal` with carrier `{I : RatInterval | I.p < r ∧ r < I.q}`. -/
def ratIdealPoint (r : ℚ) : IdealPoint formalReal where
  carrier := {I | I.p < r ∧ r < I.q}
  isIdealPoint := (isIdealPoint_formalReal_iff _).mpr
    ⟨⟨⟨r - 1, r + 1, (sub_one_lt r).trans (lt_add_one r)⟩, sub_one_lt r, lt_add_one r⟩,
      fun _ hI _ hJ ↦ ⟨⟨max _ _, min _ _, (max_lt hI.1 hJ.1).trans (lt_min hI.2 hJ.2)⟩,
        ⟨max_lt hI.1 hJ.1, lt_min hI.2 hJ.2⟩, ⟨le_max_left _ _, min_le_left _ _⟩,
        ⟨le_max_right _ _, min_le_right _ _⟩⟩, fun _ hI _ hU ↦ ratIdealPoint_splits hU hI⟩
@[simp, grind =] theorem mem_ratIdealPoint_iff {r I} :
    I ∈ (ratIdealPoint r).carrier ↔ I.p < r ∧ r < I.q := by rfl

private theorem IdealPoint.exists_lt_mem (α : IdealPoint formalReal) {I} (hI : I ∈ α.carrier) :
    ∃ J ∈ α.carrier, formalRealLt J I :=
  setOverlaps_iff.mp (α.isIdealPoint.splits hI (U := {J | formalRealLt J I})
    (.shrink fun _ hJI ↦ .mem hJI))
private theorem IdealPoint.exists_le_mem (α : IdealPoint formalReal) {I J} (hI : I ∈ α.carrier)
    (hJ : J ∈ α.carrier) : ∃ M ∈ α.carrier, formalRealLe M I ∧ formalRealLe M J :=
  ((isIdealPoint_formalReal_iff α.carrier).mp α.isIdealPoint).2.1 I hI J hJ
private theorem IdealPoint.lt_endpoint (α : IdealPoint formalReal) {I J} (hI : I ∈ α.carrier)
    (hJ : J ∈ α.carrier) : I.p < J.q :=
  let ⟨M, _, h1, h2⟩ := α.exists_le_mem hI hJ; h1.1.trans_lt (M.lt.trans_le h2.2)

/-- Subcollection `[0, 1] ⊆ IPt(ℛ)` of ideal points of `formalReal` in the unit interval. -/
def IsInFormalUnitInterval (α : IdealPoint formalReal) : Prop :=
  ∀ I ∈ α.carrier, 0 ≤ I.q ∧ I.p ≤ 1
theorem isInFormalUnitInterval_def (α : IdealPoint formalReal) :
    IsInFormalUnitInterval α ↔ ∀ I ∈ α.carrier, 0 ≤ I.q ∧ I.p ≤ 1 := Iff.rfl
@[simp, grind =] theorem isInFormalUnitInterval_iff {α} :
    IsInFormalUnitInterval α ↔ ∀ I ∈ α.carrier, 0 ≤ I.q ∧ I.p ≤ 1 := Iff.rfl
theorem isInFormalUnitInterval_iff_strict (α : IdealPoint formalReal) :
    IsInFormalUnitInterval α ↔ ∀ I ∈ α.carrier, 0 < I.q ∧ I.p < 1 :=
  ⟨fun h _ hI ↦ let ⟨J, hJ, hJI⟩ := α.exists_lt_mem hI
    ⟨(h J hJ).1.trans_lt hJI.2, hJI.1.trans_le (h J hJ).2⟩,
   fun h I hI ↦ ⟨(h I hI).1.le, (h I hI).2.le⟩⟩
theorem isInFormalUnitInterval_iff_disjoint_unitOutside (α : IdealPoint formalReal) :
    IsInFormalUnitInterval α ↔ Disjoint α.carrier unitOutside :=
  (isInFormalUnitInterval_def α).trans ⟨fun h ↦ Set.disjoint_left.mpr fun I hI ho ↦
    ho.elim (not_lt_of_ge (h I hI).1) (not_lt_of_ge (h I hI).2), fun hd _ hI ↦
    ⟨le_of_not_gt fun hq ↦ Set.disjoint_left.mp hd hI (.inl hq),
      le_of_not_gt fun hp ↦ Set.disjoint_left.mp hd hI (.inr hp)⟩⟩

theorem isIdealPoint_formalUnitInterval_iff (α : Set RatInterval) :
    IsIdealPoint formalUnitInterval α ↔
      IsIdealPoint formalReal α ∧ ∀ I ∈ α, 0 ≤ I.q ∧ I.p ≤ 1 := by
  have hUI := (isIdealPoint_iff_isFormalPoint_of_hasMaxPositivity
    hasMaxPositivity_formalUnitInterval α).trans
      (isFormalPoint_def formalUnitIntervalConvergentCover α)
  refine ⟨fun h₀ ↦ ?_, fun ⟨hRα, hb⟩ ↦ ?_⟩
  · obtain ⟨hne, hfilt, hsplit⟩ := hUI.mp h₀
    have hno : ∀ I ∈ α, I ∉ unitOutside := fun I hI ho ↦
      let ⟨_, hm, _⟩ := hsplit I hI ∅ (.of_out ho ∅); hm
    refine ⟨(isIdealPoint_formalReal_iff α).mpr ⟨hne, fun I hI J hJ ↦ ?_,
      fun I hI U hU ↦ hsplit I hI U (formalRealCov_to_unit hU fun _ ↦ .mem)⟩, fun I hI ↦
        ⟨le_of_not_gt fun hq ↦ hno I hI (.inl hq), le_of_not_gt fun hp ↦ hno I hI (.inr hp)⟩⟩
    obtain ⟨K, hKα, hKI, hKJ⟩ := hfilt I hI J hJ
    obtain ⟨M, ⟨_, hu, _, hv, hMu, hMv⟩, hMα⟩ := hsplit K hKα _ (formalRealCov_to_unit
      (isConvergentCover_formalRealCov.convergent
        ((formalUnitIntervalCov_iff_formalRealCov_unitOutside K {I}).mp hKI)
        ((formalUnitIntervalCov_iff_formalRealCov_unitOutside K {J}).mp hKJ)) fun _ ↦ .mem)
    have ok : ∀ {X Y}, FormalRealCov M {X} → X ∈ unitOutside ∪ {Y} → formalRealLe M Y :=
      fun hMX hXY ↦ let hle := formalRealLe_of_singleton_cov hMX
        hXY.elim (fun ho ↦ (hno M hMα (ho.elim (fun hq ↦ .inl (hle.2.trans_lt hq))
          fun hp ↦ .inr (hp.trans_le hle.1))).elim) (Set.mem_singleton_iff.mp · ▸ hle)
    exact ⟨M, hMα, ok hMu hu, ok hMv hv⟩
  · obtain ⟨hne, hfilt, hsplit⟩ := (isIdealPoint_formalReal_iff α).mp hRα
    refine hUI.mpr ⟨hne, fun I hI J hJ ↦ let ⟨M, hM, h1, h2⟩ := hfilt I hI J hJ
      ⟨M, hM, .le h1 (.mem rfl), .le h2 (.mem rfl)⟩, fun I hI U hU ↦ ?_⟩
    obtain ⟨u, huO | huU, huα⟩ :=
      hsplit I hI _ ((formalUnitIntervalCov_iff_formalRealCov_unitOutside I U).mp hU)
    · exact huO.elim (absurd · (not_lt_of_ge (hb u huα).1)) (absurd · (not_lt_of_ge (hb u huα).2))
    · exact ⟨u, huU, huα⟩

/-- Carrier-preserving bijection `IPt(ℐ[0,1]) ≃ {α : IPt(ℛ) // IsInFormalUnitInterval α}`. -/
def idealPointFormalUnitIntervalEquiv :
    IdealPoint formalUnitInterval ≃ {α : IdealPoint formalReal // IsInFormalUnitInterval α} where
  toFun α := ⟨⟨α.carrier, ((isIdealPoint_formalUnitInterval_iff α.carrier).mp α.isIdealPoint).1⟩,
    ((isIdealPoint_formalUnitInterval_iff α.carrier).mp α.isIdealPoint).2⟩
  invFun α := ⟨α.1.carrier,
    (isIdealPoint_formalUnitInterval_iff α.1.carrier).mpr ⟨α.1.isIdealPoint, α.2⟩⟩
  left_inv _ := IdealPoint.ext rfl; right_inv _ := Subtype.ext (IdealPoint.ext rfl)
@[simp] theorem idealPointFormalUnitIntervalEquiv_apply_carrier
    (α : IdealPoint formalUnitInterval) :
    ((idealPointFormalUnitIntervalEquiv α).1).carrier = α.carrier := by rfl
@[simp] theorem idealPointFormalUnitIntervalEquiv_symm_apply_carrier
    (α : {α : IdealPoint formalReal // IsInFormalUnitInterval α}) :
    (idealPointFormalUnitIntervalEquiv.symm α).carrier = α.1.carrier := by rfl

/-! ### Finite covers of `formalReal` and Cederquist–Negri compactness -/

private theorem formalRealCov_of_forall_rat_mem_finset (V : Finset RatInterval) :
    ∀ I, (∀ r : ℚ, I.p < r → r < I.q → ∃ J ∈ V, J.p < r ∧ r < J.q) → FormalRealCov I ↑V := by
  induction V using Finset.induction_on with
  | empty => exact fun I h ↦
      (Finset.notMem_empty _ (h _ (lt_ratMid I.lt) (ratMid_lt I.lt)).choose_spec.1).elim
  | @insert A W _ ih =>
    intro I hrat
    have memW : ∀ {r}, I.p < r → r < I.q → (r ≤ A.p ∨ A.q ≤ r) →
        ∃ B ∈ W, B.p < r ∧ r < B.q := fun h1 h2 hA ↦ let ⟨J, hJ, hJr⟩ := hrat _ h1 h2
      ⟨J, (Finset.mem_insert.mp hJ).resolve_left fun h ↦
        hA.elim (not_le_of_gt (h ▸ hJr.1)) (not_le_of_gt (h ▸ hJr.2)), hJr⟩
    have covW : ∀ L, formalRealLe L I →
        (∀ r : ℚ, L.p < r → r < L.q → (r ≤ A.p ∨ A.q ≤ r) ∨ ∃ B ∈ W, B.p < r ∧ r < B.q) →
        FormalRealCov L (↑(insert A W) : Set RatInterval) := fun L hLI hL ↦
      isBasicCover_formalRealCov.mono (Finset.coe_insert A W ▸ Set.subset_insert A _)
        (ih L fun r h1 h2 ↦ (hL r h1 h2).elim (memW (hLI.1.trans_lt h1) (h2.trans_le hLI.2)) id)
    have from_left : ∀ {L}, formalRealLe L I → A.p ≤ L.p →
        FormalRealCov L (↑(insert A W) : Set RatInterval) := fun {L} hLI hAp ↦ by
      if hLqA : L.q ≤ A.q then exact .le ⟨hAp, hLqA⟩ (.mem (by simp))
      else if hAqLp : A.q ≤ L.p then
        exact covW L hLI fun _ hLr _ ↦ .inl (.inr (hAqLp.trans hLr.le))
      else
        have hAq := lt_of_not_ge hLqA; have hLp := lt_of_not_ge hAqLp
        obtain ⟨C, hCW, hCA⟩ := memW (hLI.1.trans_lt hLp) (hAq.trans_le hLI.2) (.inr le_rfl)
        have hm := max_lt hLp hCA.1; have hp' := (le_max_left L.p C.p).trans_lt (lt_ratMid hm)
        exact .split_iv hp' (ratMid_lt hm) hAq (.le (J := A) ⟨hAp, le_rfl⟩ (.mem (by simp)))
          (covW _ ⟨hLI.1.trans hp'.le, hLI.2⟩ fun r hp'r _ ↦ if hr : A.q ≤ r then .inl (.inr hr)
            else .inr ⟨C, hCW, ((le_max_right _ _).trans_lt (lt_ratMid hm)).trans hp'r,
              (lt_of_not_ge hr).trans hCA.2⟩)
    if hAp : A.p ≤ I.p then exact from_left (formalRealLe_refl I) hAp
    else if hIqAp : I.q ≤ A.p then
      exact covW I (formalRealLe_refl I) fun _ _ hrI ↦ .inl (.inl (hrI.le.trans hIqAp))
    else
      have hIp := lt_of_not_ge hAp; have hIq := lt_of_not_ge hIqAp
      obtain ⟨B, hBW, hBA⟩ := memW hIp hIq (.inl le_rfl)
      have hm := lt_min hIq hBA.2; have hq' := (ratMid_lt hm).trans_le (min_le_left I.q B.q)
      exact .split_iv hIp (lt_ratMid hm) hq' (covW _ ⟨le_rfl, hq'.le⟩ fun r _ hrq' ↦
        if hr : r ≤ A.p then .inl (.inl hr) else .inr ⟨B, hBW, hBA.1.trans (lt_of_not_ge hr),
          hrq'.trans ((ratMid_lt hm).trans_le (min_le_right _ _))⟩)
        (from_left ⟨hIp.le, le_rfl⟩ le_rfl)

/-- Coincidence of finite covers in `idealPointPositiveTopology formalReal` and `formalReal` for
`Finset` subsets. -/
theorem idealPointCov_formalReal_finset_iff (I : RatInterval) (V : Finset RatInterval) :
    (idealPointPositiveTopology formalReal).cov I (↑V : Set RatInterval) ↔
      formalReal.cov I (↑V : Set RatInterval) :=
  ⟨fun h ↦ formalRealCov_of_forall_rat_mem_finset V I fun r hp hq ↦
    let ⟨J, hJ, hJV⟩ :=
      (idealPointPositiveTopology_cov (𝒮 := formalReal) I _).mp h (ratIdealPoint r) ⟨hp, hq⟩
    ⟨J, Finset.mem_coe.mp hJV, hJ⟩, cov_idealPointPositiveTopology_of_cov (𝒮 := formalReal)⟩

/-- Coincidence of finite covers in `idealPointPositiveTopology formalReal` and `formalReal` for
`Set.Finite` subsets. -/
theorem idealPointCov_formalReal_of_finite_iff (I : RatInterval) {U : Set RatInterval}
    (hU : U.Finite) : (idealPointPositiveTopology formalReal).cov I U ↔ formalReal.cov I U := by
  obtain ⟨V, rfl⟩ := hU.exists_finset_coe; exact idealPointCov_formalReal_finset_iff I V

private theorem unitCov_of_max_min {J W : RatInterval} (hp : W.p < max 0 J.p)
    (hq : min 1 J.q < W.q) : FormalUnitIntervalCov J {W} := by
  let qL := if W.p < 0 then ratMid W.p 0 else -1
  let pR := if 1 < W.q then ratMid 1 W.q else 2
  let L : RatInterval := ⟨min J.p qL - 1, qL, (sub_one_lt _).trans_le (min_le_right _ _)⟩
  let R : RatInterval := ⟨pR, max J.q pR + 1, (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hL : L ∈ unitOutside :=
    .inl (by dsimp [L, qL]; split_ifs with h; exacts [ratMid_lt h, by decide])
  have hR : R ∈ unitOutside :=
    .inr (by dsimp [R, pR]; split_ifs with h; exacts [lt_ratMid h, by decide])
  let V : Finset RatInterval := {L, W, R}
  refine formalRealCov_to_unit (formalRealCov_of_forall_rat_mem_finset V J fun r h1 h2 ↦ ?_)
    fun K hK ↦ ?_
  · if hrW : r ≤ W.p then
      have hW0 : W.p < 0 := (lt_max_iff.mp hp).resolve_right (not_lt_of_gt (h1.trans_le hrW))
      exact ⟨L, by simp [V], ((sub_one_lt _).trans_le (min_le_left _ _)).trans_le h1.le,
        by dsimp [L, qL]; split_ifs; exact hrW.trans_lt (lt_ratMid hW0)⟩
    else if hWr : W.q ≤ r then
      have h1W : 1 < W.q := (min_lt_iff.mp hq).resolve_right (not_lt_of_gt (hWr.trans_lt h2))
      exact ⟨R, by simp [V], by dsimp [R, pR]; split_ifs; exact (ratMid_lt h1W).trans_le hWr,
        h2.le.trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))⟩
    else exact ⟨W, by simp [V], lt_of_not_ge hrW, lt_of_not_ge hWr⟩
  · simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl | rfl; exacts [.of_out hL _, .mem rfl, .of_out hR _]

private theorem formalRealCov_finset_of_lt {I W} (h : FormalRealCov I W) :
    ∀ J, formalRealLt J I → ∃ V : Finset RatInterval, ↑V ⊆ W ∧ FormalRealCov J ↑V := by
  induction h with
  | @mem I₀ _ hIW =>
    exact fun J hJI ↦ ⟨{I₀}, by simpa using hIW, .le hJI.formalRealLe (.mem (by simp))⟩
  | le hIK _ ih => exact fun J hJI ↦ ih J (hJI.trans_le hIK)
  | @shrink I₀ _ _ ih =>
    exact fun J hJI ↦ ih ⟨ratMid I₀.p J.p, ratMid J.q I₀.q,
      (ratMid_lt hJI.1).trans (J.lt.trans (lt_ratMid hJI.2))⟩
      ⟨lt_ratMid hJI.1, ratMid_lt hJI.2⟩ J ⟨ratMid_lt hJI.1, lt_ratMid hJI.2⟩
  | @split _ p' q' _ _ hpq _ _ _ _ ih₁ ih₂ =>
    intro J hJI; if hJq' : J.q < q' then exact ih₁ J ⟨hJI.1, hJq'⟩
    else if hp'J : p' < J.p then exact ih₂ J ⟨hp'J, hJI.2⟩
    else
      have hp'm := lt_ratMid hpq; have hmq' := ratMid_lt hpq
      have hJp₁ := (le_of_not_gt hp'J).trans_lt (lt_ratMid hp'm)
      have hp₁q₁ := (ratMid_lt hp'm).trans (lt_ratMid hmq')
      have hq₁J := (ratMid_lt hmq').trans_le (le_of_not_gt hJq')
      obtain ⟨V₁, hV₁W, hc₁⟩ := ih₁ ⟨J.p, _, hJp₁.trans hp₁q₁⟩ ⟨hJI.1, ratMid_lt hmq'⟩
      obtain ⟨V₂, hV₂W, hc₂⟩ := ih₂ ⟨_, J.q, hp₁q₁.trans hq₁J⟩ ⟨lt_ratMid hp'm, hJI.2⟩
      exact ⟨V₁ ∪ V₂, Finset.coe_union V₁ V₂ ▸ Set.union_subset hV₁W hV₂W, .split_iv hJp₁ hp₁q₁ hq₁J
        (isBasicCover_formalRealCov.mono (Finset.coe_union V₁ V₂ ▸ Set.subset_union_left) hc₁)
        (isBasicCover_formalRealCov.mono (Finset.coe_union V₁ V₂ ▸ Set.subset_union_right) hc₂)⟩

/-- Cederquist–Negri formal compactness of `formalUnitInterval`: every cover has a finite
subcover. -/
theorem formalUnitInterval_compact (U : Set RatInterval)
    (hU : SubsetCovers formalUnitInterval.cov Set.univ U) : ∃ V : Finset RatInterval,
      (↑V : Set RatInterval) ⊆ U ∧
        SubsetCovers formalUnitInterval.cov Set.univ (↑V : Set RatInterval) := by
  let I₀ : RatInterval := ⟨-1, 2, by decide⟩
  obtain ⟨W, hWU, hI₀W⟩ := formalRealCov_finset_of_lt
    ((formalUnitIntervalCov_iff_formalRealCov_unitOutside _ U).mp (hU ⟨-2, 3, by decide⟩ trivial))
    I₀ ⟨by decide, by decide⟩
  let V := W.filter fun K ↦ ¬ (K.q < 0 ∨ 1 < K.p)
  have hI₀V : FormalUnitIntervalCov I₀ ↑V := formalRealCov_to_unit hI₀W fun K hKW ↦
    if ho : K.q < 0 ∨ 1 < K.p then .of_out ho _
    else .mem (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKW, ho⟩))
  exact ⟨V, fun K hK ↦ let ⟨hKW, hno⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hK)
    (hWU (Finset.mem_coe.mpr hKW)).resolve_left hno, fun K _ ↦
      isBasicCover_formalUnitIntervalCov.trans (unitCov_of_max_min (W := I₀)
        (lt_of_lt_of_le (by decide) (le_max_left 0 K.p))
        (lt_of_le_of_lt (min_le_left 1 K.q) (by decide)))
        fun _ hX ↦ Set.mem_singleton_iff.mp hX ▸ hI₀V⟩

/-! ### Spatiality of `formalReal`, Heine–Borel, and pointfree continuity -/

/-- Principle of pointfree continuity `PoPC_{ℐ[0,1]}` for `formalUnitInterval` into all positive
topologies equipped with the greatest positivity compatible with their cover. -/
def PoPCFormalUnitInterval : Prop :=
  ∀ 𝒯 : PositiveTopology.{v}, HasMaxPositivity 𝒯 → PointfreeContinuity formalUnitInterval 𝒯
theorem popcFormalUnitInterval_def : PoPCFormalUnitInterval.{v} ↔ ∀ 𝒯 : PositiveTopology.{v},
    HasMaxPositivity 𝒯 → PointfreeContinuity formalUnitInterval 𝒯 := Iff.rfl

/-- Heine–Borel covering property for `[0, 1] ⊆ IPt(ℛ)`. -/
def IsCompactFormalUnitInterval : Prop := ∀ U : Set RatInterval,
  (∀ α : IdealPoint formalReal, IsInFormalUnitInterval α → SetOverlaps α.carrier U) →
  ∃ V : Finset RatInterval, (↑V : Set RatInterval) ⊆ U ∧
    ∀ α : IdealPoint formalReal, IsInFormalUnitInterval α →
      SetOverlaps α.carrier (↑V : Set RatInterval)
theorem isCompactFormalUnitInterval_def : IsCompactFormalUnitInterval ↔ ∀ U : Set RatInterval,
    (∀ α : IdealPoint formalReal, IsInFormalUnitInterval α → SetOverlaps α.carrier U) →
    ∃ V : Finset RatInterval, (↑V : Set RatInterval) ⊆ U ∧
      ∀ α : IdealPoint formalReal, IsInFormalUnitInterval α →
        SetOverlaps α.carrier (↑V : Set RatInterval) := Iff.rfl

/-- Characterization of `IsCompactFormalUnitInterval` in terms of `idealPointPositiveTopology`. -/
theorem isCompactFormalUnitInterval_iff_idealPointCov :
    IsCompactFormalUnitInterval ↔ ∀ U : Set RatInterval,
      SubsetCovers (idealPointPositiveTopology formalUnitInterval).cov Set.univ U →
      ∃ V : Finset RatInterval, (↑V : Set RatInterval) ⊆ U ∧
        SubsetCovers (idealPointPositiveTopology formalUnitInterval).cov Set.univ
          (↑V : Set RatInterval) := by
  have cov_iff : ∀ W : Set RatInterval,
      SubsetCovers (idealPointPositiveTopology formalUnitInterval).cov Set.univ W ↔
        ∀ α : IdealPoint formalReal, IsInFormalUnitInterval α → SetOverlaps α.carrier W := fun W ↦
    ⟨fun h α hα ↦ let α' := idealPointFormalUnitIntervalEquiv.symm ⟨α, hα⟩
      (idealPointPositiveTopology_cov (𝒮 := formalUnitInterval) _ W).mp
        (h α'.nonempty.choose trivial) α' α'.nonempty.choose_spec,
     fun h I _ ↦ (idealPointPositiveTopology_cov (𝒮 := formalUnitInterval) I W).mpr fun α' _ ↦
      h (idealPointFormalUnitIntervalEquiv α').1 (idealPointFormalUnitIntervalEquiv α').2⟩
  simp_rw [isCompactFormalUnitInterval_def, cov_iff]

/-- Pointfree continuity from `formalUnitInterval` to `formalNat` implies Heine–Borel compactness
of the formal unit interval. -/
theorem isCompactFormalUnitInterval_of_pointfreeContinuity_formalNat
    (hcont : PointfreeContinuity formalUnitInterval formalNat) : IsCompactFormalUnitInterval := by
  rw [isCompactFormalUnitInterval_iff_idealPointCov]; intro U hU
  have hs := (pointfreeContinuity_def formalUnitInterval formalNat).mp hcont
    (fun (a : RatInterval) (n : ℕ) ↦ (∃ u ∈ U, formalRealLe a u) ∧ n = 0)
    ((mapsIdealPoints_def formalUnitInterval formalNat _).mpr fun α ↦ by
      obtain ⟨I, hI⟩ := α.nonempty; obtain ⟨u, huα, huU⟩ :=
        (idealPointPositiveTopology_cov (𝒮 := formalUnitInterval) I U).mp (hU I trivial) α hI
      exact (isIdealPoint_formalNat_iff _).mpr ⟨0, Set.Subset.antisymm
        (by rintro (n : ℕ) ⟨_, _, _, rfl⟩; rfl)
        (Set.singleton_subset_iff.mpr ⟨u, huα, ⟨u, huU, formalRealLe_refl u⟩, rfl⟩)⟩)
  obtain ⟨V, hVU, hcovV⟩ := formalUnitInterval_compact U fun I hI ↦
    isBasicCover_formalUnitIntervalCov.trans (hs.fm1 I hI) fun _ ⟨_, _, ⟨u, huU, hau⟩, _⟩ ↦
      .le hau (.mem huU)
  exact ⟨V, hVU, fun I hI ↦
    cov_idealPointPositiveTopology_of_cov (𝒮 := formalUnitInterval) (hcovV I hI)⟩

private theorem ratAff_strictMono (a d : ℚ) (hd : 0 < d) : StrictMono (a + d * ·) :=
  fun _ _ ht ↦ add_lt_add_right (mul_lt_mul_of_pos_left ht hd) a

private def ratAffEquiv (a d : ℚ) (hd : 0 < d) : RatInterval ≃ RatInterval where
  toFun K := ⟨a + d * K.p, a + d * K.q, ratAff_strictMono a d hd K.lt⟩
  invFun L := ⟨-a / d + d⁻¹ * L.p, -a / d + d⁻¹ * L.q,
    ratAff_strictMono (-a / d) d⁻¹ (inv_pos.mpr hd) L.lt⟩
  left_inv K := by ext <;> (dsimp; field_simp [hd.ne']; ring)
  right_inv L := by ext <;> (dsimp; field_simp [hd.ne']; ring)

private theorem formalRealCov_scale (a d : ℚ) (hd : 0 < d) {K U} (h : FormalRealCov K U) :
    FormalRealCov (ratAffEquiv a d hd K) (ratAffEquiv a d hd '' U) := by
  let e := ratAffEquiv a d hd
  have hm := ratAff_strictMono a d hd; have hi := ratAff_strictMono (-a / d) d⁻¹ (inv_pos.mpr hd)
  induction h with
  | mem hKU => exact .mem ⟨_, hKU, rfl⟩
  | le hKL _ ih => exact .le ⟨hm.monotone hKL.1, hm.monotone hKL.2⟩ ih
  | @shrink K₀ _ _ ih =>
    refine .shrink fun M hM ↦ ?_; have hK₀ := e.symm_apply_apply K₀
    exact (e.apply_symm_apply M) ▸ ih (e.symm M)
      ⟨(congrArg RatInterval.p hK₀) ▸ hi hM.1, (congrArg RatInterval.q hK₀) ▸ hi hM.2⟩
  | split hp hpq hq _ _ ih₁ ih₂ => exact .split (hm hp) (hm hpq) (hm hq) ih₁ ih₂

private def mapIdealPointScale (a d : ℚ) (hd : 0 < d) (α : IdealPoint formalReal) :
    IdealPoint formalReal where
  carrier := ratAffEquiv a d hd '' α.carrier
  isIdealPoint := by
    let e := ratAffEquiv a d hd; have hm := (ratAff_strictMono a d hd).monotone
    refine (isIdealPoint_formalReal_iff _).mpr ⟨α.nonempty.image _, ?_, ?_⟩
    · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩; obtain ⟨M, hM, h1, h2⟩ := α.exists_le_mem hK₁ hK₂
      exact ⟨_, ⟨M, hM, rfl⟩, ⟨hm h1.1, hm h1.2⟩, ⟨hm h2.1, hm h2.2⟩⟩
    · rintro _ ⟨K, hK, rfl⟩ W hW
      have hs : FormalRealCov (e.symm (e K)) (e.symm '' W) :=
        formalRealCov_scale (-a / d) d⁻¹ (inv_pos.mpr hd) hW
      rw [e.symm_apply_apply] at hs
      obtain ⟨u, hu, L, hLW, rfl⟩ := setOverlaps_iff.mp (α.isIdealPoint.splits hK hs)
      exact ⟨L, hLW, _, hu, e.apply_symm_apply L⟩

/-- Heine–Borel compactness of the formal unit interval implies spatiality of `formalReal`. -/
theorem IsCompactFormalUnitInterval.isSpatial_formalReal (hcomp : IsCompactFormalUnitInterval) :
    IsSpatial formalReal :=
  (isSpatial_def formalReal).mpr fun I U hIU ↦ FormalRealCov.shrink fun J hJI ↦ by
    have hd : 0 < J.q - J.p := sub_pos.mpr J.lt
    let e := ratAffEquiv J.p (J.q - J.p) hd; let uI : RatInterval := ⟨0, 1, zero_lt_one⟩
    have heuI : e uI = J := by ext <;> (dsimp [e, uI, ratAffEquiv]; ring)
    have huIJ : e.symm J = uI := by rw [← heuI, e.symm_apply_apply]
    have hi := ratAff_strictMono (-J.p / (J.q - J.p)) (J.q - J.p)⁻¹ (inv_pos.mpr hd)
    obtain ⟨V₀, hV₀U₀, hV₀cov⟩ := hcomp {K | e K ∈ U} fun α hα ↦ by
      let α' := idealPointFormalUnitIntervalEquiv.symm ⟨α, hα⟩; obtain ⟨N, hN⟩ := α'.nonempty
      have hI₀α := α'.mem_of_cov_singleton hN (unitCov_of_max_min (W := e.symm I)
        (((hi hJI.1).trans_eq (congrArg RatInterval.p huIJ)).trans_le (le_max_left _ _))
        ((min_le_left _ _).trans_lt (lt_of_eq_of_lt (congrArg RatInterval.q huIJ).symm (hi hJI.2))))
      obtain ⟨_, ⟨K, hKα, rfl⟩, hwU⟩ := (idealPointPositiveTopology_cov (𝒮 := formalReal) I U).mp
        hIU (mapIdealPointScale J.p (J.q - J.p) hd α) ⟨e.symm I, hI₀α, e.apply_symm_apply I⟩
      exact ⟨K, hKα, hwU⟩
    have huIV₀ : FormalRealCov uI ↑V₀ := (idealPointCov_formalReal_finset_iff uI V₀).mp
      ((idealPointPositiveTopology_cov (𝒮 := formalReal) uI _).mpr fun β huIβ ↦
        hV₀cov β fun K hK ↦ ⟨(β.lt_endpoint huIβ hK).le, (β.lt_endpoint hK huIβ).le⟩)
    exact isBasicCover_formalRealCov.mono (by rintro _ ⟨K, hKV₀, rfl⟩; exact hV₀U₀ hKV₀)
      (heuI ▸ formalRealCov_scale J.p (J.q - J.p) hd huIV₀)

/-- Spatiality of `formalReal` implies spatiality of `formalUnitInterval`. -/
theorem isSpatial_formalUnitInterval_of_isSpatial_formalReal (hsp : IsSpatial formalReal) :
    IsSpatial formalUnitInterval :=
  (isSpatial_def formalUnitInterval).mpr fun I U hIU ↦ FormalUnitIntervalCov.shrink fun J hJI ↦ by
    if hJq0 : J.q ≤ 0 then exact .shrink fun K hKJ ↦ .of_out (.inl (hKJ.2.trans_le hJq0)) _
    else if h1Jp : 1 ≤ J.p then exact .shrink fun K hKJ ↦ .of_out (.inr (h1Jp.trans_lt hKJ.1)) _
    else
      let u := max 0 J.p; let v := min 1 J.q
      have huv : u < v := max_lt (lt_min zero_lt_one (lt_of_not_ge hJq0))
        (lt_min (lt_of_not_ge h1Jp) J.lt)
      have hIpu := hJI.1.trans_le (le_max_right 0 J.p)
      have hvIq := (min_le_right 1 J.q).trans_lt hJI.2
      have hrat : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → I.p < r → r < I.q → ∃ a ∈ U, a.p < r ∧ r < a.q :=
        fun r hr0 hr1 hpr hrq ↦
          let ⟨a, ha, haU⟩ := (idealPointPositiveTopology_cov (𝒮 := formalUnitInterval) I U).mp
            hIU (idealPointFormalUnitIntervalEquiv.symm ⟨ratIdealPoint r, fun _ ⟨hp, hq⟩ ↦
              ⟨(hr0.trans_lt hq).le, (hp.trans_le hr1).le⟩⟩) ⟨hpr, hrq⟩
          ⟨a, haU, ha⟩
      obtain ⟨(au : RatInterval), hauU, hau⟩ :=
        hrat u (le_max_left 0 J.p) (huv.le.trans (min_le_left 1 J.q)) hIpu (huv.trans hvIq)
      obtain ⟨(av : RatInterval), havU, hav⟩ :=
        hrat v ((le_max_left 0 J.p).trans huv.le) (min_le_left 1 J.q) (hIpu.trans huv) hvIq
      have hm₁ := lt_min huv hau.2; let u₁ := ratMid u (min v au.q)
      have huu₁ : u < u₁ := lt_ratMid hm₁
      have hu₁au : u₁ < au.q := (ratMid_lt hm₁).trans_le (min_le_right _ _)
      have hm₂ := max_lt ((ratMid_lt hm₁).trans_le (min_le_left _ _)) hav.1
      let v₁ := ratMid (max u₁ av.p) v
      have hu₁v₁ : u₁ < v₁ := (le_max_left _ _).trans_lt (lt_ratMid hm₂)
      have havv₁ : av.p < v₁ := (le_max_right _ _).trans_lt (lt_ratMid hm₂)
      have hv₁v : v₁ < v := ratMid_lt hm₂
      let M₀ : RatInterval := ⟨u₁, v₁, hu₁v₁⟩
      have hc₀ : FormalRealCov M₀ U := (isSpatial_def formalReal).mp hsp M₀ U
        ((idealPointPositiveTopology_cov (𝒮 := formalReal) M₀ U).mpr fun α hM₀ ↦
          (idealPointPositiveTopology_cov (𝒮 := formalUnitInterval) I U).mp hIU
            (idealPointFormalUnitIntervalEquiv.symm ⟨α, fun X hX ↦
              ⟨((le_max_left 0 J.p).trans_lt (huu₁.trans (α.lt_endpoint hM₀ hX))).le,
                ((α.lt_endpoint hX hM₀).trans (hv₁v.trans_le (min_le_left 1 J.q))).le⟩⟩)
            (α.mem_of_cov_singleton hM₀ (.le ⟨(hIpu.trans huu₁).le, (hv₁v.trans hvIq).le⟩
              (.mem rfl))))
      let W : RatInterval := ⟨au.p, av.q, hau.1.trans (huv.trans hav.2)⟩
      let V : Finset RatInterval := {au, M₀, av}
      have hWU : FormalRealCov W U := isBasicCover_formalRealCov.trans
        (formalRealCov_of_forall_rat_mem_finset V W fun r h1 h2 ↦
          if hr₁ : r < au.q then ⟨au, by simp [V], h1, hr₁⟩
          else if hr₂ : av.p < r then ⟨av, by simp [V], hr₂, h2⟩
          else ⟨M₀, by simp [V], hu₁au.trans_le (le_of_not_gt hr₁),
            (le_of_not_gt hr₂).trans_lt havv₁⟩)
        fun K hK ↦ by
          simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hK
          rcases hK with rfl | rfl | rfl; exacts [.mem hauU, hc₀, .mem havU]
      exact isBasicCover_formalUnitIntervalCov.trans (unitCov_of_max_min (W := W) hau.1 hav.2)
        fun _ hX ↦ Set.mem_singleton_iff.mp hX ▸ formalRealCov_to_unit hWU fun _ ↦ .mem

private theorem PoPCFormalUnitInterval.of_spatial (h : IsSpatial formalUnitInterval) :
    PoPCFormalUnitInterval.{v} := fun _ hT ↦ h.pointfreeContinuity hT

/-- `PoPCFormalUnitInterval` holds iff pointfree continuity holds from `formalUnitInterval` into
`formalNat`. -/
theorem popcFormalUnitInterval_iff_pointfreeContinuity_formalNat :
    PoPCFormalUnitInterval.{v} ↔ PointfreeContinuity formalUnitInterval formalNat :=
  ⟨fun h ↦ pointfreeContinuity_formalNat_of_ulift
      (h (discretePositiveTopology (ULift.{v} ℕ))
        (hasMaxPositivity_discretePositiveTopology (ULift.{v} ℕ))),
   fun h ↦ .of_spatial
    (isSpatial_formalUnitInterval_of_isSpatial_formalReal
      (isCompactFormalUnitInterval_of_pointfreeContinuity_formalNat h).isSpatial_formalReal)⟩

/-- `PoPCFormalUnitInterval` is equivalent to Heine–Borel compactness of the formal unit
interval. -/
theorem popcFormalUnitInterval_iff_isCompactFormalUnitInterval :
    PoPCFormalUnitInterval.{v} ↔ IsCompactFormalUnitInterval :=
  ⟨fun h ↦ isCompactFormalUnitInterval_of_pointfreeContinuity_formalNat
    (popcFormalUnitInterval_iff_pointfreeContinuity_formalNat.mp h), fun h ↦
    .of_spatial (isSpatial_formalUnitInterval_of_isSpatial_formalReal h.isSpatial_formalReal)⟩

/-- Heine–Borel compactness of the formal unit interval is equivalent to spatiality of
`formalReal`. -/
theorem isCompactFormalUnitInterval_iff_isSpatial_formalReal :
    IsCompactFormalUnitInterval ↔ IsSpatial formalReal :=
  ⟨IsCompactFormalUnitInterval.isSpatial_formalReal, fun h ↦
    popcFormalUnitInterval_iff_isCompactFormalUnitInterval.{0}.mp
      (.of_spatial (isSpatial_formalUnitInterval_of_isSpatial_formalReal h))⟩

/-- `formalReal` is spatial if and only if `formalUnitInterval` is spatial. -/
theorem isSpatial_formalReal_iff_isSpatial_formalUnitInterval :
    IsSpatial formalReal ↔ IsSpatial formalUnitInterval :=
  ⟨isSpatial_formalUnitInterval_of_isSpatial_formalReal, fun h ↦
    (popcFormalUnitInterval_iff_isCompactFormalUnitInterval.{0}.mp
      (.of_spatial h)).isSpatial_formalReal⟩

/-- `PoPCFormalUnitInterval` is equivalent to spatiality of `formalReal`. -/
theorem popcFormalUnitInterval_iff_isSpatial_formalReal :
    PoPCFormalUnitInterval.{v} ↔ IsSpatial formalReal :=
  popcFormalUnitInterval_iff_isCompactFormalUnitInterval.trans
    isCompactFormalUnitInterval_iff_isSpatial_formalReal

/-- Equivalence of `PoPCFormalUnitInterval`, `IsCompactFormalUnitInterval`, spatiality of
`formalReal`, and spatiality of `formalUnitInterval`. -/
theorem spatiality_formalReal_equivalences :
    (PoPCFormalUnitInterval.{v} ↔ IsCompactFormalUnitInterval) ∧
      (IsCompactFormalUnitInterval ↔ IsSpatial formalReal) ∧
      (IsSpatial formalReal ↔ IsSpatial formalUnitInterval) ∧
      (IsSpatial formalUnitInterval ↔ PoPCFormalUnitInterval.{v}) :=
  ⟨popcFormalUnitInterval_iff_isCompactFormalUnitInterval,
    isCompactFormalUnitInterval_iff_isSpatial_formalReal,
    isSpatial_formalReal_iff_isSpatial_formalUnitInterval,
    (popcFormalUnitInterval_iff_isSpatial_formalReal.trans
      isSpatial_formalReal_iff_isSpatial_formalUnitInterval).symm⟩

/-- `PoPCFormalUnitInterval` implies `PointfreeContinuity formalReal 𝒯` for every positive
topology `𝒯` equipped with the greatest positivity compatible with its cover. -/
theorem PoPCFormalUnitInterval.pointfreeContinuity_formalReal_of_hasMaxPositivity
    {𝒯 : PositiveTopology.{v}} (h : PoPCFormalUnitInterval.{u}) (hT : HasMaxPositivity 𝒯) :
    PointfreeContinuity formalReal 𝒯 :=
  (popcFormalUnitInterval_iff_isSpatial_formalReal.mp h).pointfreeContinuity hT

/-- `PoPCFormalUnitInterval` implies that any relation `S_ℛ → S_ℛ → Prop` mapping ideal points of
`formalReal` to ideal points of `formalReal` is a formal map `formalReal → formalReal`. -/
theorem PoPCFormalUnitInterval.pointfreeContinuity_formalReal (h : PoPCFormalUnitInterval.{v}) :
    PointfreeContinuity formalReal formalReal :=
  h.pointfreeContinuity_formalReal_of_hasMaxPositivity hasMaxPositivity_formalReal

/-! ### Classical non-vacuity of the Heine–Borel covering property and spatiality -/

private theorem half_pow_lt_of_pos {ε : ℚ} (hε : 0 < ε) : (1 / 2 : ℚ) ^ ε.den < ε := by
  have hd : (0 : ℚ) < ε.den := Nat.cast_pos.mpr ε.pos
  have hpow : (ε.den : ℚ) < (2 : ℚ) ^ ε.den := by exact_mod_cast Nat.lt_two_pow_self
  have hnum : (1 : ℚ) ≤ ε.num := by exact_mod_cast Int.add_one_le_iff.mpr (Rat.num_pos.mpr hε)
  exact (one_div_pow 2 ε.den).trans_lt ((one_div_lt_one_div_of_lt hd hpow).trans_le
    ((div_le_div_of_nonneg_right hnum hd.le).trans_eq (Rat.num_div_den ε)))

private theorem exists_lt_half_not_cov {U K} (hK : ¬ FormalRealCov K U) : ∃ L : RatInterval,
    formalRealLt L K ∧ L.q - L.p ≤ (K.q - K.p) * (1 / 2) ∧ ¬ FormalRealCov L U := by
  by_contra hall; refine hK (.shrink fun K' hK'K ↦ ?_); by_contra hK'
  have hmL := lt_ratMid K'.lt; have hmR := ratMid_lt K'.lt
  have hc : ∀ M : RatInterval, formalRealLt M K → M.q - M.p = (K'.q - K'.p) * (1 / 2) →
      FormalRealCov M U := fun M hMK hMeq ↦ by
    by_contra hM; exact hall ⟨M, hMK, hMeq.trans_le
      (mul_le_mul_of_nonneg_right (sub_le_sub hK'K.2.le hK'K.1.le) (by norm_num)), hM⟩
  exact hK' (.split_iv (lt_ratMid hmL) (ratMid_lt hmL) hmR
    (hc ⟨K'.p, ratMid K'.p K'.q, hmL⟩ ⟨hK'K.1, hmR.trans hK'K.2⟩ (by dsimp [ratMid]; ring))
    (.split (ratMid_lt hmL) (lt_ratMid hmR) (ratMid_lt hmR)
      (hc ⟨_, _, (ratMid_lt hmL).trans (lt_ratMid hmR)⟩
        ⟨hK'K.1.trans (lt_ratMid hmL), (ratMid_lt hmR).trans hK'K.2⟩ (by dsimp [ratMid]; ring))
      (hc ⟨ratMid K'.p K'.q, K'.q, hmR⟩ ⟨hK'K.1.trans hmL, hK'K.2⟩ (by dsimp [ratMid]; ring))))

/-- Classical Heine–Borel theorem for `[0, 1] ⊆ IPt(ℛ)` under standard Lean axioms, witnessing
joint inhabitation of all four equivalent conditions on `formalReal` and `formalUnitInterval`. -/
theorem isCompactFormalUnitInterval_classical : IsCompactFormalUnitInterval := by
  refine isCompactFormalUnitInterval_iff_isSpatial_formalReal.mpr
    ((isSpatial_def formalReal).mpr fun I U hIU ↦ ?_); by_contra hno
  have ⟨seq, hseq0, hs⟩ : ∃ seq : ℕ → {K : RatInterval // ¬ FormalRealCov K U},
      seq 0 = ⟨I, hno⟩ ∧ ∀ n, formalRealLt (seq (n + 1)).1 (seq n).1 ∧
        (seq (n + 1)).1.q - (seq (n + 1)).1.p ≤ ((seq n).1.q - (seq n).1.p) * (1 / 2) := by
    let f : ℕ → {K : RatInterval // ¬ FormalRealCov K U} := Nat.rec ⟨I, hno⟩ fun _ Kn ↦
      ⟨(exists_lt_half_not_cov Kn.2).choose, (exists_lt_half_not_cov Kn.2).choose_spec.2.2⟩
    exact ⟨f, rfl, fun n ↦ ⟨(exists_lt_half_not_cov (f n).2).choose_spec.1,
      (exists_lt_half_not_cov (f n).2).choose_spec.2.1⟩⟩
  have hle : ∀ {m n}, m ≤ n → formalRealLe (seq n).1 (seq m).1 := fun {m n} hmn ↦
    Nat.le_induction (formalRealLe_refl _) (fun k _ ih ↦ (hs k).1.formalRealLe.trans ih) n hmn
  have hw : ∀ n, (seq n).1.q - (seq n).1.p ≤ (I.q - I.p) * (1 / 2 : ℚ) ^ n :=
    Nat.rec (by simp [hseq0]) fun k ih ↦ ((hs k).2.trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))).trans_eq (by rw [pow_succ, mul_assoc])
  have hα : IsIdealPoint formalReal {J | ∃ n, formalRealLe (seq n).1 J} := by
    refine (isIdealPoint_formalReal_iff _).mpr ⟨⟨I, 0, hseq0 ▸ formalRealLe_refl I⟩, ?_, ?_⟩
    · rintro A ⟨n, hn⟩ B ⟨m, hm⟩; exact ⟨(seq (max n m)).1, ⟨max n m, formalRealLe_refl _⟩,
        (hle (Nat.le_max_left n m)).trans hn, (hle (Nat.le_max_right n m)).trans hm⟩
    · intro X hX W hXW; induction hXW with
      | mem h => exact ⟨_, h, hX⟩
      | le hXY _ ih => obtain ⟨n, hn⟩ := hX; exact ih ⟨n, hn.trans hXY⟩
      | shrink _ ih =>
        obtain ⟨n, hn⟩ := hX
        exact ih (seq (n + 1)).1 ((hs n).1.trans_le hn) ⟨n + 1, formalRealLe_refl _⟩
      | @split _ p' q' _ _ hpq _ _ _ _ ih₁ ih₂ =>
        obtain ⟨n, hn⟩ := hX; let δ := (q' - p') / (I.q - I.p); have hIpos := sub_pos.mpr I.lt
        let k := max n δ.den
        have hk : (seq k).1.q - (seq k).1.p < q' - p' := lt_of_le_of_lt (hw k) (by
          rw [mul_comm]; exact (lt_div_iff₀ hIpos).mp (lt_of_le_of_lt (pow_le_pow_of_le_one
            (by norm_num) (by norm_num) (Nat.le_max_right n δ.den))
            (half_pow_lt_of_pos (div_pos (sub_pos.mpr hpq) hIpos))))
        have hkn := (hle (Nat.le_max_left n δ.den)).trans hn
        if hq' : (seq k).1.q ≤ q' then exact ih₁ ⟨k, hkn.1, hq'⟩
        else exact ih₂ ⟨k, le_of_not_gt fun hlt ↦
          not_le_of_gt hk (sub_le_sub (lt_of_not_ge hq').le hlt.le), hkn.2⟩
  obtain ⟨J, ⟨n, hnJ⟩, hJU⟩ := (idealPointPositiveTopology_cov (𝒮 := formalReal) I U).mp hIU
    ⟨_, hα⟩ ⟨0, hseq0 ▸ formalRealLe_refl I⟩
  exact (seq n).2 (.le hnJ (.mem hJU))

end Papers.arxiv_1802_04512

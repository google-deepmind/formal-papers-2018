module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_02703.Defs

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Partition Grouping, Finer Unions, and Common Refinement for Small Sets

Partition manipulation, inclusion characterization, and common refinement theorems for small
block sequences in Cantor space `ℕ → Bool`, formalizing the second half of Section 2 of
Bartoszyński and Shelah, *"A note on small sets of reals"* (`arXiv:1805.02703v1`).

## Main declarations

- `Papers.arxiv_1805_02703.pasteInterSdiff`: pastes binary assignments on `↥(A ∩ B)` and
  `↥(B \ A)` into an assignment on `B`.
- `Papers.arxiv_1805_02703.coreFinset`: the core family of assignments on `↥(A ∩ B)` whose
  every extension to `B` lies in a given family `J'`.
- `Papers.arxiv_1805_02703.groupedBlock`, `Papers.arxiv_1805_02703.groupedFinset`: block
  grouping of `(I, J)` along a partition `a : ℕ → Finset ℕ`.
- `Papers.arxiv_1805_02703.limsupBlockSet_grouped_eq`,
  `Papers.arxiv_1805_02703.isSmallBlockSeq_grouped`,
  `Papers.arxiv_1805_02703.isPartition_grouped`: invariance of `limsupBlockSet` and
  preservation of `IsSmallBlockSeq` and `IsPartition` under block grouping.
- `Papers.arxiv_1805_02703.finerUnionFinset`,
  `Papers.arxiv_1805_02703.limsupBlockSet_finerUnionFinset_eq`,
  `Papers.arxiv_1805_02703.isSmall_union_of_finer`: union of two small limsup sets when one
  coordinate partition refines the other.
- `Papers.arxiv_1805_02703.limsupBlockSet_subset_iff`: combinatorial characterization of
  `limsupBlockSet I J ⊆ limsupBlockSet I' J'` for small block sequences.
- `Papers.arxiv_1805_02703.exists_common_refinement_between_small`: existence of an
  interpolating small block sequence on a common refinement of two partitions whenever
  `limsupBlockSet I J ⊆ limsupBlockSet I' J'`.
- `Papers.arxiv_1805_02703.not_limsupBlockSet_subset_of_split_blocks`,
  `Papers.arxiv_1805_02703.not_limsupBlockSet_subset_of_split_blocks_sdiff`: reusable
  non-inclusion criteria when infinitely many blocks split across pairs of target blocks and hit
  all dense product rectangles.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.02703v1`, Section 2, lines 375–526):
- Lemma 7 (`main.tex:380-389`): `groupedBlock`, `groupedFinset`,
  `limsupBlockSet_grouped_eq`, `isSmallBlockSeq_grouped`, `isPartition_grouped`.
- Lemma 8 (`main.tex:391-406`): `finerUnionFinset`,
  `limsupBlockSet_finerUnionFinset_eq`, `isSmallBlockSeq_finerUnionFinset`,
  `isSmall_union_of_finer`.
- Theorem 9 (`main.tex:413-421`, proof at `main.tex:491-526`):
  `exists_common_refinement_between_small`.
- Lemma 10 (`main.tex:424-489`): `limsupBlockSet_subset_iff`,
  `limsupBlockSet_subset_iff_coreFinset`.

## Implementation notes

In the proof of Theorem 9 (`main.tex:509-517`, `arXiv:1805.02703v1`), the cylinder extensions of
$J''_{n,m}$ along distinct slices $I_n \cap I'_m$ can overlap inside $J'_m$, so the raw additive
per-$m$ estimate $\sum_n |J''_{n,m}| / 2^{|I_n \cap I'_m|} \le |J'_m| / 2^{|I'_m|}$ need not hold
without a constant factor. Theorem 9 itself holds unchanged: we prove the independence-product
estimate $1 - |J'_m| / 2^{|I'_m|} \le \prod_n (1 - |J''_{n,m}| / 2^{|I_n \cap I'_m|}) \le
(1 + \sum_n |J''_{n,m}| / 2^{|I_n \cap I'_m|})^{-1}$, yielding
$\sum_n |J''_{n,m}| / 2^{|I_n \cap I'_m|} \le 2 |J'_m| / 2^{|I'_m|}$ whenever
$|J'_m| / 2^{|I'_m|} \le 1 / 2$ (all but finitely many $m$). See `README.md` (`## Formalization
Notes`).
-/

public section

open Filter Set
open scoped Function

namespace Papers.arxiv_1805_02703

/-! ### Pasting assignments and universal-extension cores -/

/-- Paste a binary assignment `v` on `↥(A ∩ B)` with a binary assignment `u` on `↥(B \ A)` to
obtain an assignment on `B`. -/
@[expose] def pasteInterSdiff {A B : Finset ℕ} (v : ∀ _ : ↥(A ∩ B), Bool)
    (u : ∀ _ : ↥(B \ A), Bool) : ∀ _ : B, Bool :=
  fun i ↦
    if hi : i.1 ∈ A then
      v ⟨i.1, Finset.mem_inter.mpr ⟨hi, i.2⟩⟩
    else
      u ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩

lemma pasteInterSdiff_def {A B : Finset ℕ} (v : ∀ _ : ↥(A ∩ B), Bool)
    (u : ∀ _ : ↥(B \ A), Bool) :
    pasteInterSdiff v u = fun i ↦
      if hi : i.1 ∈ A then
        v ⟨i.1, Finset.mem_inter.mpr ⟨hi, i.2⟩⟩
      else
        u ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ := rfl

/-- Evaluating `pasteInterSdiff v u` at a coordinate `i : B` lying in `A` returns `v` at `i`. -/
theorem pasteInterSdiff_apply_of_mem {A B : Finset ℕ} (v : ∀ _ : ↥(A ∩ B), Bool)
    (u : ∀ _ : ↥(B \ A), Bool) (i : B) (hi : i.1 ∈ A) :
    pasteInterSdiff v u i = v ⟨i.1, Finset.mem_inter.mpr ⟨hi, i.2⟩⟩ :=
  dite_eq_left hi

/-- Evaluating `pasteInterSdiff v u` at a coordinate `i : B` outside `A` returns `u` at `i`. -/
theorem pasteInterSdiff_apply_of_notMem {A B : Finset ℕ} (v : ∀ _ : ↥(A ∩ B), Bool)
    (u : ∀ _ : ↥(B \ A), Bool) (i : B) (hi : i.1 ∉ A) :
    pasteInterSdiff v u i = u ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ :=
  dite_eq_right hi

@[simp]
theorem restrictBlock_inter_pasteInterSdiff {A B : Finset ℕ} (v : ∀ _ : ↥(A ∩ B), Bool)
    (u : ∀ _ : ↥(B \ A), Bool) :
    restrictBlock Finset.inter_subset_right (pasteInterSdiff v u) = v := by
  funext i
  have hi : i.1 ∈ A := (Finset.mem_inter.mp i.2).1
  simp [restrictBlock_apply, pasteInterSdiff_def, hi]

@[simp]
theorem restrictBlock_sdiff_pasteInterSdiff {A B : Finset ℕ} (v : ∀ _ : ↥(A ∩ B), Bool)
    (u : ∀ _ : ↥(B \ A), Bool) :
    restrictBlock Finset.sdiff_subset (pasteInterSdiff v u) = u := by
  funext i
  have hi : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
  simp [restrictBlock_apply, pasteInterSdiff_def, hi]

@[simp]
theorem pasteInterSdiff_restrictBlock {A B : Finset ℕ} (t : ∀ _ : B, Bool) :
    pasteInterSdiff (restrictBlock (A := A ∩ B) Finset.inter_subset_right t)
      (restrictBlock Finset.sdiff_subset t) = t := by
  funext i
  by_cases hi : i.1 ∈ A <;> simp [pasteInterSdiff_def, restrictBlock_apply, hi]

@[simp]
theorem pasteInterSdiff_restrict {A B : Finset ℕ} (x : ℕ → Bool) :
    pasteInterSdiff ((A ∩ B).restrict x) ((B \ A).restrict x) = B.restrict x := by
  rw [← restrictBlock_comp_restrict (Finset.inter_subset_right (s₁ := A) (s₂ := B)) x,
    ← restrictBlock_comp_restrict (Finset.sdiff_subset (s := B) (t := A)) x,
    pasteInterSdiff_restrictBlock]

private def equivInterSdiff (A B : Finset ℕ) :
    (∀ _ : B, Bool) ≃ (∀ _ : ↥(A ∩ B), Bool) × (∀ _ : ↥(B \ A), Bool) where
  toFun t := (restrictBlock Finset.inter_subset_right t, restrictBlock Finset.sdiff_subset t)
  invFun p := pasteInterSdiff p.1 p.2
  left_inv t := pasteInterSdiff_restrictBlock t
  right_inv p := by
    ext i
    · exact congr_fun (restrictBlock_inter_pasteInterSdiff p.1 p.2) i
    · exact congr_fun (restrictBlock_sdiff_pasteInterSdiff p.1 p.2) i

private def equivSubSdiff {A B : Finset ℕ} (hAB : A ⊆ B) :
    (∀ _ : B, Bool) ≃ (∀ _ : A, Bool) × (∀ _ : ↥(B \ A), Bool) where
  toFun t := (restrictBlock hAB t, restrictBlock Finset.sdiff_subset t)
  invFun p i :=
    if hi : i.1 ∈ A then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
  left_inv t := by
    funext i
    by_cases hi : i.1 ∈ A <;> simp [hi, restrictBlock_apply]
  right_inv p := by
    ext i
    · simp [restrictBlock_apply, i.2]
    · simp [restrictBlock_apply, (Finset.mem_sdiff.mp i.2).2]

private lemma card_inter_add_card_sdiff_eq (A B : Finset ℕ) :
    (A ∩ B).card + (B \ A).card = B.card := by
  have hdisj : Disjoint (A ∩ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).1
  have hunion : A ∩ B ∪ B \ A = B := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_sdiff_univ_div {D : Finset ℕ} (C : Finset (∀ _ : D, Bool)) :
    ((Finset.univ \ C).card : ℝ) / (2 : ℝ) ^ D.card =
      1 - (C.card : ℝ) / (2 : ℝ) ^ D.card := by
  have hle : C.card ≤ (Finset.univ : Finset (∀ _ : D, Bool)).card := Finset.card_le_univ C
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Nat.cast_sub hle,
    Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
    Finset.card_univ, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat, sub_div,
    div_self (by positivity)]

private lemma card_restrictBlock_filter_div {A B : Finset ℕ} (hAB : A ⊆ B)
    (J : Finset (∀ _ : A, Bool)) :
    ((Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ J).card : ℝ) /
        (2 : ℝ) ^ B.card =
      (J.card : ℝ) / (2 : ℝ) ^ A.card := by
  have hbij :
      (Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ J).card =
        (J ×ˢ (Finset.univ : Finset (∀ _ : ↥(B \ A), Bool))).card := by
    refine Finset.card_bij (fun s _ ↦ equivSubSdiff hAB s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩
    · intro s₁ _ s₂ _ heq
      exact (equivSubSdiff hAB).injective heq
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨(equivSubSdiff hAB).symm p, ?_, (equivSubSdiff hAB).apply_symm_apply p⟩
      have h1 : restrictBlock hAB ((equivSubSdiff hAB).symm p) = p.1 :=
        congr_arg Prod.fst ((equivSubSdiff hAB).apply_symm_apply p)
      simp [h1, hp.1]
  have hB : B.card = A.card + (B \ A).card := by
    rw [← card_inter_add_card_sdiff_eq A B, Finset.inter_eq_left.mpr hAB]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_bool, Finset.card_univ, Fintype.card_coe]
  push_cast
  conv_lhs => rhs; rw [hB, pow_add]
  have hpos : (2 : ℝ) ^ (B \ A).card ≠ 0 := by positivity
  field_simp [hpos]

/-- The core family of assignments on `↥(A ∩ B)` whose every extension to `B` belongs to `J'`. -/
@[expose] def coreFinset (A B : Finset ℕ) (J' : Finset (∀ _ : B, Bool)) :
    Finset (∀ _ : ↥(A ∩ B), Bool) :=
  Finset.univ.filter fun v ↦ ∀ u : (∀ _ : ↥(B \ A), Bool), pasteInterSdiff v u ∈ J'

lemma coreFinset_def (A B : Finset ℕ) (J' : Finset (∀ _ : B, Bool)) :
    coreFinset A B J' =
      Finset.univ.filter fun v ↦ ∀ u : (∀ _ : ↥(B \ A), Bool), pasteInterSdiff v u ∈ J' := rfl

@[simp, grind =]
theorem mem_coreFinset_iff {A B : Finset ℕ} {J' : Finset (∀ _ : B, Bool)}
    {v : ∀ _ : ↥(A ∩ B), Bool} :
    v ∈ coreFinset A B J' ↔ ∀ u : (∀ _ : ↥(B \ A), Bool), pasteInterSdiff v u ∈ J' := by
  simp [coreFinset_def]

/-- An assignment `v` on `↥(A ∩ B)` lies in `coreFinset A B J'` if and only if there exists
`t ∈ J'` agreeing with `v` on `A ∩ B` whose restriction extends under all assignments on `B \ A`
into `J'`. -/
theorem mem_coreFinset_iff_exists_eq {A B : Finset ℕ} {J' : Finset (∀ _ : B, Bool)}
    {v : ∀ _ : ↥(A ∩ B), Bool} :
    v ∈ coreFinset A B J' ↔
      ∃ t ∈ J', v = restrictBlock Finset.inter_subset_right t ∧
        ∀ u : (∀ _ : ↥(B \ A), Bool),
          pasteInterSdiff (restrictBlock Finset.inter_subset_right t) u ∈ J' := by
  rw [mem_coreFinset_iff]
  refine ⟨fun hv ↦ ⟨pasteInterSdiff v (fun _ ↦ false), hv (fun _ ↦ false), ?_, ?_⟩,
    fun ⟨_, _, hvt, hall⟩ ↦ hvt ▸ hall⟩ <;> simp [hv]

/-- The relative density of `coreFinset A B J'` on `A ∩ B` is at most the relative density of
`J'` on `B`. -/
theorem card_coreFinset_div_le (A B : Finset ℕ) (J' : Finset (∀ _ : B, Bool)) :
    ((coreFinset A B J').card : ℝ) / (2 : ℝ) ^ (A ∩ B).card ≤
      (J'.card : ℝ) / (2 : ℝ) ^ B.card := by
  have hle_nat : (coreFinset A B J').card * 2 ^ (B \ A).card ≤ J'.card := by
    have hprod :
        ((coreFinset A B J') ×ˢ (Finset.univ : Finset (∀ _ : ↥(B \ A), Bool))).card =
          (coreFinset A B J').card * 2 ^ (B \ A).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_bool, Finset.card_univ, Fintype.card_coe]
    rw [← hprod]
    refine Finset.card_le_card_of_injOn (fun p ↦ pasteInterSdiff p.1 p.2) (fun p hp ↦ ?_)
      fun _ _ _ _ heq ↦ (equivInterSdiff A B).symm.injective heq
    rw [Finset.mem_coe, Finset.mem_product] at hp
    exact Finset.mem_coe.mpr ((mem_coreFinset_iff.mp hp.1) p.2)
  have hB : B.card = (A ∩ B).card + (B \ A).card := (card_inter_add_card_sdiff_eq A B).symm
  rw [div_le_div_iff₀ (by positivity) (by positivity), hB, pow_add]
  have hle_real : ((coreFinset A B J').card : ℝ) * (2 : ℝ) ^ (B \ A).card ≤ J'.card := by
    exact_mod_cast hle_nat
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (A ∩ B).card by positivity]

/-! ### Grouping coordinate blocks along a partition -/

/-- Given coordinate blocks `I : ℕ → Finset ℕ` and a grouping `a : ℕ → Finset ℕ`,
`groupedBlock I a n` is the union $\bigcup_{l \in a_n} I_l$. -/
@[expose] def groupedBlock (I a : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ :=
  (a n).biUnion I

lemma groupedBlock_def (I a : ℕ → Finset ℕ) (n : ℕ) :
    groupedBlock I a n = (a n).biUnion I := rfl

@[simp, grind =]
theorem mem_groupedBlock_iff {I a : ℕ → Finset ℕ} {n x : ℕ} :
    x ∈ groupedBlock I a n ↔ ∃ l ∈ a n, x ∈ I l :=
  Finset.mem_biUnion

/-- Every constituent block `I l` with `l ∈ a n` is contained in `groupedBlock I a n`. -/
theorem subset_groupedBlock {I a : ℕ → Finset ℕ} {n l : ℕ} (hl : l ∈ a n) :
    I l ⊆ groupedBlock I a n :=
  Finset.subset_biUnion_of_mem I hl

/-- Given `(I, J)` and a grouping `a : ℕ → Finset ℕ`, `groupedFinset I J a n` consists of all
assignments on `groupedBlock I a n` whose restriction to `I l` belongs to `J l` for some
`l ∈ a n`. -/
@[expose] def groupedFinset (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool))
    (a : ℕ → Finset ℕ) (n : ℕ) : Finset (∀ _ : groupedBlock I a n, Bool) :=
  (a n).attach.biUnion fun l ↦
    Finset.univ.filter fun s ↦ restrictBlock (subset_groupedBlock l.2) s ∈ J l.1

lemma groupedFinset_def (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool))
    (a : ℕ → Finset ℕ) (n : ℕ) :
    groupedFinset I J a n =
      (a n).attach.biUnion fun l ↦
        Finset.univ.filter fun s ↦ restrictBlock (subset_groupedBlock l.2) s ∈ J l.1 := rfl

@[simp, grind =]
theorem mem_groupedFinset_iff {I : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {a : ℕ → Finset ℕ} {n : ℕ} {s : ∀ _ : groupedBlock I a n, Bool} :
    s ∈ groupedFinset I J a n ↔
      ∃ (l : ℕ) (hl : l ∈ a n), restrictBlock (subset_groupedBlock hl) s ∈ J l := by
  simp only [groupedFinset_def, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_filter,
    Finset.mem_univ, true_and, Subtype.exists]

/-- An assignment `s` belongs to `groupedFinset I J a n` iff its restriction to `I l` agrees with
some `t ∈ J l` for some `l ∈ a n`. -/
theorem mem_groupedFinset_iff_exists_eq {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)} {a : ℕ → Finset ℕ} {n : ℕ}
    {s : ∀ _ : groupedBlock I a n, Bool} :
    s ∈ groupedFinset I J a n ↔
      ∃ (l : ℕ) (hl : l ∈ a n), ∃ t ∈ J l, restrictBlock (subset_groupedBlock hl) s = t := by
  rw [mem_groupedFinset_iff]
  exact ⟨fun ⟨l, hl, hs⟩ ↦ ⟨l, hl, _, hs, rfl⟩, fun ⟨l, hl, _, ht, heq⟩ ↦ ⟨l, hl, heq ▸ ht⟩⟩

private lemma summable_sum_of_pairwise_disjoint {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l)
    (hsum : Summable f) {a : ℕ → Finset ℕ} (ha : Pairwise (Disjoint on a)) :
    Summable (fun n ↦ ∑ l ∈ a n, f l) := by
  refine summable_of_sum_range_le (fun n ↦ Finset.sum_nonneg fun l _ ↦ hf l) (c := ∑' l, f l)
    fun N ↦ ?_
  rw [← Finset.sum_biUnion fun x _ y _ hxy ↦ ha hxy]
  exact hsum.sum_le_tsum _ fun l _ ↦ hf l

/-- Grouping `(I, J)` along any partition `a` of `ℕ` into finite sets leaves `limsupBlockSet`
unchanged. -/
theorem limsupBlockSet_grouped_eq {I : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {a : ℕ → Finset ℕ} (ha : IsPartition a) :
    limsupBlockSet (groupedBlock I a) (groupedFinset I J a) = limsupBlockSet I J := by
  ext x
  rw [mem_limsupBlockSet_iff_infinite, mem_limsupBlockSet_iff_infinite]
  refine ⟨fun hinf ↦ ?_, fun hinf ↦ ?_⟩
  · have hex : ∀ n : {n : ℕ | (groupedBlock I a n).restrict x ∈ groupedFinset I J a n},
        ∃ l ∈ a n.1, (I l).restrict x ∈ J l := by
      intro ⟨n, hn⟩
      rw [Set.mem_ofPred_eq, mem_groupedFinset_iff] at hn
      obtain ⟨l, hl, hxl⟩ := hn
      rw [restrictBlock_comp_restrict] at hxl
      exact ⟨l, hl, hxl⟩
    choose g hg_mem hg_J using hex
    have hg_inj : Function.Injective g := fun n₁ n₂ heq ↦ Subtype.ext <| by
      by_contra hne
      exact Finset.disjoint_left.mp (ha.pairwise_disjoint hne) (hg_mem n₁) (heq ▸ hg_mem n₂)
    have : Infinite {n : ℕ | (groupedBlock I a n).restrict x ∈ groupedFinset I J a n} :=
      hinf.to_subtype
    exact Set.infinite_of_injective_forall_mem hg_inj fun n ↦ hg_J n
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    refine hinf ((Finset.finite_toSet (hfin.toFinset.biUnion a)).subset fun l hl ↦ ?_)
    rw [Set.mem_ofPred_eq] at hl
    obtain ⟨n, hln⟩ := ha.exists_mem l
    have hxn : (groupedBlock I a n).restrict x ∈ groupedFinset I J a n :=
      mem_groupedFinset_iff.mpr ⟨l, hln, by rwa [restrictBlock_comp_restrict]⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨n, hfin.mem_toFinset.mpr hxn, hln⟩)

/-- Grouping a small block sequence `(I, J)` along a partition `a` preserves `IsSmallBlockSeq`. -/
theorem isSmallBlockSeq_grouped {I : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {a : ℕ → Finset ℕ} (hIJ : IsSmallBlockSeq I J) (ha : IsPartition a) :
    IsSmallBlockSeq (groupedBlock I a) (groupedFinset I J a) := by
  rw [isSmallBlockSeq_iff]
  refine ⟨fun n m hnm ↦ ?_, ?_⟩
  · rw [Function.onFun, groupedBlock_def, groupedBlock_def, Finset.disjoint_biUnion_left]
    intro l₁ hl₁
    rw [Finset.disjoint_biUnion_right]
    exact fun l₂ hl₂ ↦ hIJ.pairwise_disjoint fun hle ↦
      Finset.disjoint_left.mp (ha.pairwise_disjoint hnm) hl₁ (hle ▸ hl₂)
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_sum_of_pairwise_disjoint (fun _ ↦ by positivity) hIJ.summable ha.pairwise_disjoint)
    have hcard_le : (groupedFinset I J a n).card ≤
        ∑ l ∈ (a n).attach, (Finset.univ.filter fun s : (∀ _ : groupedBlock I a n, Bool) ↦
          restrictBlock (subset_groupedBlock l.2) s ∈ J l.1).card := Finset.card_biUnion_le
    calc ((groupedFinset I J a n).card : ℝ) / (2 : ℝ) ^ (groupedBlock I a n).card
        ≤ (∑ l ∈ (a n).attach, ((Finset.univ.filter fun s : (∀ _ : groupedBlock I a n, Bool) ↦
            restrictBlock (subset_groupedBlock l.2) s ∈ J l.1).card : ℝ)) /
            (2 : ℝ) ^ (groupedBlock I a n).card := by gcongr; exact_mod_cast hcard_le
      _ = ∑ l ∈ a n, ((J l).card : ℝ) / (2 : ℝ) ^ (I l).card := by
          rw [Finset.sum_div,
            ← Finset.sum_attach (a n) fun l ↦ ((J l).card : ℝ) / (2 : ℝ) ^ (I l).card]
          exact Finset.sum_congr rfl fun l _ ↦
            card_restrictBlock_filter_div (subset_groupedBlock l.2) (J l.1)

/-- Grouping a partition `I` of `ℕ` along a partition `a` of `ℕ` yields a partition of `ℕ`. -/
theorem isPartition_grouped {I a : ℕ → Finset ℕ} (hI : IsPartition I) (ha : IsPartition a) :
    IsPartition (groupedBlock I a) := by
  rw [isPartition_iff]
  refine ⟨fun n m hnm ↦ ?_, fun n ↦ ?_, fun k ↦ ?_⟩
  · rw [Function.onFun, groupedBlock_def, groupedBlock_def, Finset.disjoint_biUnion_left]
    intro l₁ hl₁
    rw [Finset.disjoint_biUnion_right]
    exact fun l₂ hl₂ ↦ hI.pairwise_disjoint fun h ↦
      Finset.disjoint_left.mp (ha.pairwise_disjoint hnm) hl₁ (h ▸ hl₂)
  · obtain ⟨l, hl⟩ := ha.nonempty n
    obtain ⟨x, hx⟩ := hI.nonempty l
    exact ⟨x, mem_groupedBlock_iff.mpr ⟨l, hl, hx⟩⟩
  · obtain ⟨l, hl⟩ := hI.exists_mem k
    obtain ⟨n, hn⟩ := ha.exists_mem l
    exact ⟨n, mem_groupedBlock_iff.mpr ⟨l, hn, hl⟩⟩

/-! ### Union of small sets along a finer partition -/

/-- Witnessing family on `I' n` combining `J' n` with extensions of patterns from all subblocks
`I k ⊆ I' n`. -/
@[expose] noncomputable def finerUnionFinset (I : ℕ → Finset ℕ)
    (J : ∀ k, Finset (∀ _ : I k, Bool)) (I' : ℕ → Finset ℕ)
    (J' : ∀ n, Finset (∀ _ : I' n, Bool)) (n : ℕ) : Finset (∀ _ : I' n, Bool) :=
  J' n ∪ @Finset.filter (∀ _ : I' n, Bool)
    (fun s ↦ ∃ (k : ℕ) (hk : I k ⊆ I' n), restrictBlock hk s ∈ J k)
    (Classical.decPred _) Finset.univ

lemma finerUnionFinset_def (I : ℕ → Finset ℕ) (J : ∀ k, Finset (∀ _ : I k, Bool))
    (I' : ℕ → Finset ℕ) (J' : ∀ n, Finset (∀ _ : I' n, Bool)) (n : ℕ) :
    finerUnionFinset I J I' J' n =
      J' n ∪ @Finset.filter (∀ _ : I' n, Bool)
        (fun s ↦ ∃ (k : ℕ) (hk : I k ⊆ I' n), restrictBlock hk s ∈ J k)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_finerUnionFinset_iff {I : ℕ → Finset ℕ} {J : ∀ k, Finset (∀ _ : I k, Bool)}
    {I' : ℕ → Finset ℕ} {J' : ∀ n, Finset (∀ _ : I' n, Bool)} {n : ℕ}
    {s : ∀ _ : I' n, Bool} :
    s ∈ finerUnionFinset I J I' J' n ↔
      s ∈ J' n ∨ ∃ (k : ℕ) (hk : I k ⊆ I' n), restrictBlock hk s ∈ J k := by
  simp [finerUnionFinset_def]

private lemma finite_inter_nonempty_left {I : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on I))
    (B : Finset ℕ) : {n : ℕ | (I n ∩ B).Nonempty}.Finite := by
  let f : {n : ℕ | (I n ∩ B).Nonempty} → B := fun n ↦
    ⟨n.2.choose, (Finset.mem_inter.mp n.2.choose_spec).2⟩
  have hf_inj : Function.Injective f := fun n₁ n₂ heq ↦ Subtype.ext <| by
    by_contra hne
    have h₁ : n₁.2.choose ∈ I n₁.1 := (Finset.mem_inter.mp n₁.2.choose_spec).1
    have h₂ : n₂.2.choose ∈ I n₂.1 := (Finset.mem_inter.mp n₂.2.choose_spec).1
    have hval : n₁.2.choose = n₂.2.choose := congr_arg Subtype.val heq
    exact Finset.disjoint_left.mp (hdisj hne) h₁ (hval ▸ h₂)
  have : Finite {n : ℕ | (I n ∩ B).Nonempty} := Finite.of_injective f hf_inj
  exact Set.toFinite _

private lemma finite_subset_of_partition {I : ℕ → Finset ℕ} (hI : IsPartition I)
    (B : Finset ℕ) : {k : ℕ | I k ⊆ B}.Finite :=
  (finite_inter_nonempty_left hI.pairwise_disjoint B).subset fun k hk ↦ by
    obtain ⟨x, hx⟩ := hI.nonempty k
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, hk hx⟩⟩

/-- When `I` and `I'` are partitions of `ℕ` and `I` refines `I'`, the sequence
`(I', finerUnionFinset I J I' J')` represents `limsupBlockSet I J ∪ limsupBlockSet I' J'`. -/
theorem limsupBlockSet_finerUnionFinset_eq {I I' : ℕ → Finset ℕ}
    {J : ∀ k, Finset (∀ _ : I k, Bool)} {J' : ∀ n, Finset (∀ _ : I' n, Bool)}
    (hI : IsPartition I) (hI' : IsPartition I') (hfiner : ∀ k, ∃ n, I k ⊆ I' n) :
    limsupBlockSet I' (finerUnionFinset I J I' J') =
      limsupBlockSet I J ∪ limsupBlockSet I' J' := by
  ext x
  simp only [Set.mem_union, mem_limsupBlockSet_iff_infinite]
  have hsplit :
      {n : ℕ | (I' n).restrict x ∈ finerUnionFinset I J I' J' n} =
        {n : ℕ | (I' n).restrict x ∈ J' n} ∪
          {n : ℕ | ∃ k : ℕ, I k ⊆ I' n ∧ (I k).restrict x ∈ J k} := by
    ext n; simp [mem_finerUnionFinset_iff, restrictBlock_comp_restrict]
  rw [hsplit, Set.infinite_union]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hJ' | hJ
    · exact Or.inr hJ'
    · left
      choose g hg_sub hg_mem using
        fun n : {n : ℕ | ∃ k : ℕ, I k ⊆ I' n ∧ (I k).restrict x ∈ J k} ↦ n.2
      have hg_inj : Function.Injective g := fun n₁ n₂ heq ↦ Subtype.ext <| by
        obtain ⟨y, hy⟩ := hI.nonempty (g n₁)
        exact hI'.eq_of_mem (hg_sub n₁ hy) (hg_sub n₂ (heq ▸ hy))
      have : Infinite {n : ℕ | ∃ k : ℕ, I k ⊆ I' n ∧ (I k).restrict x ∈ J k} := hJ.to_subtype
      exact Set.infinite_of_injective_forall_mem hg_inj fun n ↦ hg_mem n
  · rcases h with hJ | hJ'
    · right
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hK_fin : (⋃ n ∈ hfin.toFinset, {k : ℕ | I k ⊆ I' n}).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦ finite_subset_of_partition hI (I' n)
      refine hJ (hK_fin.subset fun k hk ↦ ?_)
      obtain ⟨n, hkn⟩ := hfiner k
      exact Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨k, hkn, hk⟩) hkn
    · exact Or.inl hJ'

/-- When `I` is a partition and `(I, J)` and `(I', J')` are small block sequences,
`(I', finerUnionFinset I J I' J')` is a small block sequence. -/
theorem isSmallBlockSeq_finerUnionFinset {I I' : ℕ → Finset ℕ}
    {J : ∀ k, Finset (∀ _ : I k, Bool)} {J' : ∀ n, Finset (∀ _ : I' n, Bool)}
    (hI : IsPartition I) (hIJ : IsSmallBlockSeq I J) (hIJ' : IsSmallBlockSeq I' J') :
    IsSmallBlockSeq I' (finerUnionFinset I J I' J') := by
  classical
  rw [isSmallBlockSeq_iff]
  refine ⟨hIJ'.pairwise_disjoint, ?_⟩
  let a : ℕ → Finset ℕ := fun n ↦ (finite_subset_of_partition hI (I' n)).toFinset
  have ha_disj : Pairwise (Disjoint on a) := fun n₁ n₂ hne ↦ Finset.disjoint_left.mpr
    fun k hk₁ hk₂ ↦ by
      obtain ⟨y, hy⟩ := hI.nonempty k
      exact Finset.disjoint_left.mp (hIJ'.pairwise_disjoint hne)
        (((Set.Finite.mem_toFinset _).mp hk₁) hy) (((Set.Finite.mem_toFinset _).mp hk₂) hy)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hIJ'.summable.add
      (summable_sum_of_pairwise_disjoint (fun _ ↦ by positivity) hIJ.summable ha_disj))
  have hsub_fin : finerUnionFinset I J I' J' n ⊆
      J' n ∪ (a n).attach.biUnion fun k ↦ Finset.univ.filter fun s : (∀ _ : I' n, Bool) ↦
        restrictBlock ((Set.Finite.mem_toFinset _).mp k.2) s ∈ J k.1 := by
    intro s hs
    rcases mem_finerUnionFinset_iff.mp hs with hs' | ⟨k, hk, hsk⟩
    · exact Finset.mem_union_left _ hs'
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨k, (Set.Finite.mem_toFinset _).mpr hk⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩⟩)
  have hcard_le : (finerUnionFinset I J I' J' n).card ≤
      (J' n).card + ∑ k ∈ (a n).attach, (Finset.univ.filter fun s : (∀ _ : I' n, Bool) ↦
        restrictBlock ((Set.Finite.mem_toFinset _).mp k.2) s ∈ J k.1).card :=
    (Finset.card_le_card hsub_fin).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  calc ((finerUnionFinset I J I' J' n).card : ℝ) / (2 : ℝ) ^ (I' n).card
      ≤ (((J' n).card : ℝ) + ∑ k ∈ (a n).attach,
          ((Finset.univ.filter fun s : (∀ _ : I' n, Bool) ↦
            restrictBlock ((Set.Finite.mem_toFinset _).mp k.2) s ∈ J k.1).card : ℝ)) /
          (2 : ℝ) ^ (I' n).card := by gcongr; exact_mod_cast hcard_le
    _ = ((J' n).card : ℝ) / (2 : ℝ) ^ (I' n).card +
          ∑ k ∈ a n, ((J k).card : ℝ) / (2 : ℝ) ^ (I k).card := by
        rw [add_div, Finset.sum_div,
          ← Finset.sum_attach (a n) fun k ↦ ((J k).card : ℝ) / (2 : ℝ) ^ (I k).card]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦
          card_restrictBlock_filter_div ((Set.Finite.mem_toFinset _).mp k.2) (J k.1)

/-- If `(I, J)` and `(I', J')` are small block sequences on partitions `I` and `I'` of `ℕ` such
that `I` is a finer partition than `I'`, then `limsupBlockSet I J ∪ limsupBlockSet I' J'` is
small. -/
theorem isSmall_union_of_finer {I I' : ℕ → Finset ℕ}
    {J : ∀ k, Finset (∀ _ : I k, Bool)} {J' : ∀ n, Finset (∀ _ : I' n, Bool)}
    (hI : IsPartition I) (hI' : IsPartition I')
    (hIJ : IsSmallBlockSeq I J) (hIJ' : IsSmallBlockSeq I' J')
    (hfiner : ∀ k, ∃ n, I k ⊆ I' n) :
    IsSmall (limsupBlockSet I J ∪ limsupBlockSet I' J') :=
  ⟨I', finerUnionFinset I J I' J', isSmallBlockSeq_finerUnionFinset hI hIJ hIJ',
    (limsupBlockSet_finerUnionFinset_eq hI hI' hfiner).symm.subset⟩

/-! ### Characterization of inclusion between small block sets -/

private lemma exists_compl_nonempty_of_summable {I' : ℕ → Finset ℕ}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hsum : Summable (fun m ↦ ((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card)) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ t : (∀ _ : I' m, Bool), t ∉ J' m := by
  classical
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero 1 zero_lt_one
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hdist := hM₀ m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hlt_nat : (J' m).card < (Finset.univ : Finset (∀ _ : I' m, Bool)).card := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
      Finset.card_univ, Fintype.card_coe]
    exact_mod_cast (div_lt_one (by positivity)).mp hdist
  obtain ⟨t, ht⟩ := Finset.nonempty_of_ne_empty (s := Finset.univ \ J' m) fun he ↦
    (ne_of_lt hlt_nat) ((Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).antisymm
      (Finset.card_le_univ _)).symm
  exact ⟨t, (Finset.mem_sdiff.mp ht).2⟩

private lemma exists_thinned_seq {I I' : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on I)) (hdisj' : Pairwise (Disjoint on I'))
    {F : Set ℕ} (hF : F.Infinite) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ (∀ k, z k ∈ F) ∧
      ∀ ⦃k₁ k₂ m : ℕ⦄, (I (z k₁) ∩ I' m).Nonempty → (I (z k₂) ∩ I' m).Nonempty → k₁ = k₂ := by
  classical
  let hitM : Finset ℕ → Finset ℕ := fun B ↦ (finite_inter_nonempty_left hdisj' B).toFinset
  let forbid : Finset ℕ → Finset ℕ := fun B ↦ B ∪ (hitM B).biUnion I'
  have hstep : ∀ (N : ℕ) (C : Finset ℕ), ∃ n ∈ F, N < n ∧ Disjoint (I n) C := fun N C ↦ by
    have hfin : (Set.Iic N ∪ {n : ℕ | (I n ∩ C).Nonempty}).Finite :=
      (Set.finite_Iic N).union (finite_inter_nonempty_left hdisj C)
    obtain ⟨n, hnF, hn_not⟩ := (hF.sdiff hfin).nonempty
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_ofPred_eq, not_or,
      Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hn_not
    exact ⟨n, hnF, Nat.lt_of_not_ge hn_not.1, hn_not.2⟩
  let stepFn : {p : ℕ × Finset ℕ // p.1 ∈ F ∧ I p.1 ⊆ p.2} →
      {p : ℕ × Finset ℕ // p.1 ∈ F ∧ I p.1 ⊆ p.2} := fun prev ↦
    let n₁ := (hstep prev.1.1 (forbid prev.1.2)).choose
    have hn₁ := (hstep prev.1.1 (forbid prev.1.2)).choose_spec
    ⟨(n₁, prev.1.2 ∪ I n₁), hn₁.1, Finset.subset_union_right⟩
  let build : ℕ → {p : ℕ × Finset ℕ // p.1 ∈ F ∧ I p.1 ⊆ p.2} :=
    Nat.rec ⟨(hF.nonempty.choose, I hF.nonempty.choose), hF.nonempty.choose_spec,
      Finset.Subset.refl _⟩ fun _ prev ↦ stepFn prev
  let z : ℕ → ℕ := fun k ↦ (build k).1.1
  have hz_strict : StrictMono z := strictMono_nat_of_lt_succ fun j ↦
    (hstep (build j).1.1 (forbid (build j).1.2)).choose_spec.2.1
  have hprefix_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → I (z i) ⊆ (build j).1.2 := fun i j hij ↦ by
    induction hij with
    | refl => exact (build i).2.2
    | @step m _ ih => exact ih.trans Finset.subset_union_left
  have hsep : ∀ ⦃k₁ k₂ m : ℕ⦄, k₁ < k₂ →
      (I (z k₁) ∩ I' m).Nonempty → (I (z k₂) ∩ I' m).Nonempty → False := by
    intro k₁ k₂ m hlt h₁ h₂
    cases k₂ with
    | zero => omega
    | succ j =>
      obtain ⟨x, hx⟩ := h₁
      rw [Finset.mem_inter] at hx
      have hm_mem : m ∈ hitM (build j).1.2 := (Set.Finite.mem_toFinset _).mpr
        ⟨x, Finset.mem_inter.mpr ⟨hx.2, hprefix_mono (Nat.le_of_lt_succ hlt) hx.1⟩⟩
      have hI'm_sub : I' m ⊆ forbid (build j).1.2 :=
        (Finset.subset_biUnion_of_mem I' hm_mem).trans Finset.subset_union_right
      obtain ⟨y, hy⟩ := h₂
      rw [Finset.mem_inter] at hy
      exact Finset.disjoint_left.mp
        (hstep (build j).1.1 (forbid (build j).1.2)).choose_spec.2.2 hy.1 (hI'm_sub hy.2)
  refine ⟨z, hz_strict, fun k ↦ (build k).2.1, fun k₁ k₂ m h₁ h₂ ↦ ?_⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (hsep hlt h₁ h₂)
  · rfl
  · exact False.elim (hsep hgt h₂ h₁)

private lemma apply_block_congr {I : ℕ → Finset ℕ} (f : ∀ k, ∀ _ : I k, Bool)
    {k₁ k₂ l : ℕ} (hk : k₁ = k₂) (h₁ : l ∈ I k₁) (h₂ : l ∈ I k₂) :
    f k₁ ⟨l, h₁⟩ = f k₂ ⟨l, h₂⟩ := by
  subst hk; rfl

/-- Combinatorial characterization of `limsupBlockSet I J ⊆ limsupBlockSet I' J'` for small
block sequences `(I, J)` and `(I', J')`: inclusion holds if and only if for all sufficiently
large `n` and every `s ∈ J n`, there exist `m` and `t ∈ J' m` with `I n ∩ I' m` nonempty,
agreeing with `s` on `I n ∩ I' m`, and extending along every assignment on `I' m \ I n` inside
`J' m`. -/
theorem limsupBlockSet_subset_iff
    {I I' : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hIJ : IsSmallBlockSeq I J) (hIJ' : IsSmallBlockSeq I' J') :
    limsupBlockSet I J ⊆ limsupBlockSet I' J' ↔
      ∀ᶠ n in Filter.atTop, ∀ s ∈ J n, ∃ m : ℕ, ∃ t ∈ J' m,
        (I n ∩ I' m).Nonempty ∧
          restrictBlock Finset.inter_subset_left s =
            restrictBlock Finset.inter_subset_right t ∧
          ∀ u : (∀ _ : ↥(I' m \ I n), Bool),
            pasteInterSdiff (restrictBlock Finset.inter_subset_right t) u ∈ J' m := by
  classical
  refine ⟨fun hsub ↦ ?_, fun hev ↦ ?_⟩
  · by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    let F : Set ℕ := {n : ℕ | ∃ s ∈ J n, ∀ m : ℕ, (I n ∩ I' m).Nonempty →
      ∃ u : (∀ _ : ↥(I' m \ I n), Bool),
        pasteInterSdiff (restrictBlock Finset.inter_subset_left s) u ∉ J' m}
    have hF_inf : F.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro a
      obtain ⟨n, hn_ge, s, hsJ, hfail⟩ := hnot (a + 1)
      refine ⟨n, ⟨s, hsJ, fun m hne ↦ ?_⟩, by omega⟩
      by_contra hall
      push Not at hall
      obtain ⟨u, hu⟩ := hfail m
        (pasteInterSdiff (restrictBlock Finset.inter_subset_left s) (fun _ ↦ false))
        (hall (fun _ ↦ false)) hne (restrictBlock_inter_pasteInterSdiff _ _).symm
      rw [restrictBlock_inter_pasteInterSdiff] at hu
      exact hu (hall u)
    obtain ⟨z, hz_strict, hz_mem, hz_sep⟩ :=
      exists_thinned_seq hIJ.pairwise_disjoint hIJ'.pairwise_disjoint hF_inf
    choose s_z hs_z hu_z using fun k : ℕ ↦ hz_mem k
    obtain ⟨M₀, hM₀⟩ := exists_compl_nonempty_of_summable hIJ'.summable
    let t_out : ∀ m, (∀ _ : I' m, Bool) := fun m ↦
      if hm : M₀ ≤ m then (hM₀ m hm).choose else fun _ ↦ false
    let valOnM : ∀ m, (∀ _ : I' m, Bool) := fun m ↦
      if hkm : ∃ k, (I (z k) ∩ I' m).Nonempty then
        pasteInterSdiff (restrictBlock Finset.inter_subset_left (s_z hkm.choose))
          (hu_z hkm.choose m hkm.choose_spec).choose
      else
        t_out m
    have hvalOnM_notMem : ∀ m ≥ M₀, valOnM m ∉ J' m := fun m hm ↦ by
      by_cases hkm : ∃ k, (I (z k) ∩ I' m).Nonempty
      · simp only [valOnM, dite_eq_left hkm]
        exact (hu_z hkm.choose m hkm.choose_spec).choose_spec
      · simp only [valOnM, dite_eq_right hkm, t_out, dite_eq_left hm]
        exact (hM₀ m hm).choose_spec
    let x : ℕ → Bool := fun l ↦
      if hk : ∃ k, l ∈ I (z k) then
        s_z hk.choose ⟨l, hk.choose_spec⟩
      else if hm : ∃ m, l ∈ I' m then
        valOnM hm.choose ⟨l, hm.choose_spec⟩
      else
        false
    have hx_I : ∀ k : ℕ, (I (z k)).restrict x = s_z k := fun k ↦ by
      funext i
      have hex_k : ∃ k', i.1 ∈ I (z k') := ⟨k, i.2⟩
      have hk_eq : hex_k.choose = k := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hIJ.pairwise_disjoint (hz_strict.injective.ne hne)) hex_k.choose_spec i.2
      simp only [Finset.restrict, x, dite_eq_left hex_k]
      exact apply_block_congr (I := fun j ↦ I (z j)) s_z hk_eq hex_k.choose_spec i.2
    have hx_I' : ∀ m : ℕ, (I' m).restrict x = valOnM m := fun m ↦ by
      funext i
      by_cases hk : ∃ k', i.1 ∈ I (z k')
      · have hkm : ∃ k, (I (z k) ∩ I' m).Nonempty :=
          ⟨hk.choose, i.1, Finset.mem_inter.mpr ⟨hk.choose_spec, i.2⟩⟩
        have hkc : hkm.choose = hk.choose :=
          hz_sep hkm.choose_spec ⟨i.1, Finset.mem_inter.mpr ⟨hk.choose_spec, i.2⟩⟩
        have hi_kc : i.1 ∈ I (z hkm.choose) := hkc ▸ hk.choose_spec
        simp only [Finset.restrict, x, dite_eq_left hk, valOnM, dite_eq_left hkm,
          pasteInterSdiff_apply_of_mem _ _ i hi_kc, restrictBlock_apply]
        exact apply_block_congr (I := fun j ↦ I (z j)) s_z hkc.symm hk.choose_spec hi_kc
      · have hex_m : ∃ m', i.1 ∈ I' m' := ⟨m, i.2⟩
        have hm_eq : hex_m.choose = m := by
          by_contra hne
          exact Finset.disjoint_left.mp (hIJ'.pairwise_disjoint hne) hex_m.choose_spec i.2
        simp only [Finset.restrict, x, dite_eq_right hk, dite_eq_left hex_m]
        exact apply_block_congr valOnM hm_eq hex_m.choose_spec i.2
    have hx_mem_I : x ∈ limsupBlockSet I J :=
      mem_limsupBlockSet_iff_forall_exists.mpr fun N ↦
        ⟨z N, hz_strict.id_le N, (hx_I N).symm ▸ hs_z N⟩
    obtain ⟨m, hm, hxm⟩ := mem_limsupBlockSet_iff_forall_exists.mp (hsub hx_mem_I) M₀
    rw [hx_I' m] at hxm
    exact hvalOnM_notMem m hm hxm
  · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    intro x hx
    rw [mem_limsupBlockSet_iff_infinite] at hx ⊢
    have hS_inf : {n : ℕ | N₀ ≤ n ∧ (I n).restrict x ∈ J n}.Infinite :=
      (hx.sdiff (Set.finite_lt_nat N₀)).mono fun n hn ↦ by
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hn
        exact ⟨hn.2, hn.1⟩
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hcov_fin : (⋃ m ∈ hfin.toFinset, {n : ℕ | (I n ∩ I' m).Nonempty}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun m _ ↦
        finite_inter_nonempty_left hIJ.pairwise_disjoint (I' m)
    refine hS_inf (hcov_fin.subset fun n ⟨hn_ge, hxn⟩ ↦ ?_)
    obtain ⟨m, _, _, hne, heq, hall⟩ := hN₀ n hn_ge ((I n).restrict x) hxn
    have hp := hall ((I' m \ I n).restrict x)
    rw [← heq, restrictBlock_comp_restrict, pasteInterSdiff_restrict] at hp
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hp) hne

/-- Reformulation of `limsupBlockSet_subset_iff` directly in terms of `coreFinset`. -/
theorem limsupBlockSet_subset_iff_coreFinset
    {I I' : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hIJ : IsSmallBlockSeq I J) (hIJ' : IsSmallBlockSeq I' J') :
    limsupBlockSet I J ⊆ limsupBlockSet I' J' ↔
      ∀ᶠ n in Filter.atTop, ∀ s ∈ J n, ∃ m : ℕ,
        (I n ∩ I' m).Nonempty ∧
          restrictBlock Finset.inter_subset_left s ∈ coreFinset (I n) (I' m) (J' m) := by
  rw [limsupBlockSet_subset_iff hIJ hIJ']
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ forall₂_congr fun s _ ↦
    exists_congr fun m ↦ ?_)
  rw [mem_coreFinset_iff_exists_eq]
  exact ⟨fun ⟨t, ht, hne, heq, hall⟩ ↦ ⟨hne, t, ht, heq, hall⟩,
    fun ⟨hne, t, ht, heq, hall⟩ ↦ ⟨t, ht, hne, heq, hall⟩⟩

/-! ### Common refinement between nested small block sets -/

private lemma card_avoid_slices_div {A : ℕ → Finset ℕ} {C : ∀ n, Finset (∀ _ : A n, Bool)}
    (F : Finset ℕ) (D : Finset ℕ) (hdisj : (F : Set ℕ).PairwiseDisjoint A)
    (hsub : ∀ n ∈ F, A n ⊆ D) :
    ((Finset.univ.filter fun t : (∀ _ : D, Bool) ↦
        ∀ n (hn : n ∈ F), restrictBlock (hsub n hn) t ∉ C n).card : ℝ) /
        (2 : ℝ) ^ D.card =
      ∏ n ∈ F, (1 - ((C n).card : ℝ) / (2 : ℝ) ^ (A n).card) := by
  classical
  induction F using Finset.induction generalizing D with
  | empty =>
    simp [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool]
  | @insert n₀ F' hn₀ ih =>
    have hdisj' : (F' : Set ℕ).PairwiseDisjoint A := hdisj.subset (Finset.subset_insert n₀ F')
    have h₀ : A n₀ ⊆ D := hsub n₀ (Finset.mem_insert_self n₀ F')
    have hsub' : ∀ n ∈ F', A n ⊆ D \ A n₀ := fun n hn ↦
      Finset.subset_sdiff.mpr ⟨hsub n (Finset.mem_insert_of_mem hn),
        hdisj (Finset.mem_insert_of_mem hn) (Finset.mem_insert_self n₀ F')
          fun heq ↦ hn₀ (heq ▸ hn)⟩
    let restFinset : Finset (∀ _ : ↥(D \ A n₀), Bool) :=
      Finset.univ.filter fun u ↦ ∀ n (hn : n ∈ F'), restrictBlock (hsub' n hn) u ∉ C n
    have hcard_split :
        (Finset.univ.filter fun t : (∀ _ : D, Bool) ↦
          ∀ n (hn : n ∈ insert n₀ F'), restrictBlock (hsub n hn) t ∉ C n).card =
          ((Finset.univ \ C n₀) ×ˢ restFinset).card := by
      refine Finset.card_bij (fun t _ ↦ equivSubSdiff h₀ t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          ht n₀ (Finset.mem_insert_self n₀ F')⟩, ?_⟩
        simp only [equivSubSdiff, Equiv.coe_fn_mk, restFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        intro n hn
        rw [restrictBlock_restrictBlock]
        exact ht n (Finset.mem_insert_of_mem hn)
      · intro t₁ _ t₂ _ heq
        exact (equivSubSdiff h₀).injective heq
      · intro p hp
        rw [Finset.mem_product] at hp
        refine ⟨(equivSubSdiff h₀).symm p, ?_, (equivSubSdiff h₀).apply_symm_apply p⟩
        have hp_eq := (equivSubSdiff h₀).apply_symm_apply p
        have h1 : restrictBlock h₀ ((equivSubSdiff h₀).symm p) = p.1 :=
          congr_arg Prod.fst hp_eq
        have h2 : restrictBlock Finset.sdiff_subset ((equivSubSdiff h₀).symm p) = p.2 :=
          congr_arg Prod.snd hp_eq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hn'
        · rw [show hsub n hn = h₀ from rfl, h1]
          exact (Finset.mem_sdiff.mp hp.1).2
        · have htrans : restrictBlock (hsub n hn) ((equivSubSdiff h₀).symm p) =
              restrictBlock (hsub' n hn')
                (restrictBlock Finset.sdiff_subset ((equivSubSdiff h₀).symm p)) := rfl
          rw [htrans, h2]
          exact (Finset.mem_filter.mp hp.2).2 n hn'
    have hD_card : D.card = (A n₀).card + (D \ A n₀).card := by
      rw [← card_inter_add_card_sdiff_eq (A n₀) D, Finset.inter_eq_left.mpr h₀]
    rw [hcard_split, Finset.card_product, Nat.cast_mul, hD_card, pow_add, mul_div_mul_comm,
      card_sdiff_univ_div (C n₀), ih (D \ A n₀) hdisj' hsub', Finset.prod_insert hn₀]

/-- Complement-product inequality for universal-extension cores across pairwise disjoint
coordinate slices `I n` of `B`: every element outside `J'` avoids `coreFinset (I n) B J'` on
every slice `I n ∩ B`. -/
theorem one_sub_card_div_le_prod_coreFinset {I : ℕ → Finset ℕ} (F : Finset ℕ) (B : Finset ℕ)
    (J' : Finset (∀ _ : B, Bool)) (hdisj : (F : Set ℕ).PairwiseDisjoint I) :
    1 - (J'.card : ℝ) / (2 : ℝ) ^ B.card ≤
      ∏ n ∈ F, (1 - ((coreFinset (I n) B J').card : ℝ) / (2 : ℝ) ^ (I n ∩ B).card) := by
  classical
  have hdisj_inter : (F : Set ℕ).PairwiseDisjoint (fun n ↦ I n ∩ B) := fun _ hn₁ _ hn₂ hne ↦
    (hdisj hn₁ hn₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub_B : ∀ n ∈ F, I n ∩ B ⊆ B := fun _ _ ↦ Finset.inter_subset_right
  rw [← card_avoid_slices_div (C := fun n ↦ coreFinset (I n) B J') F B hdisj_inter hsub_B,
    ← card_sdiff_univ_div J']
  have hcompl_sub : Finset.univ \ J' ⊆
      Finset.univ.filter fun t : (∀ _ : B, Bool) ↦
        ∀ n (hn : n ∈ F), restrictBlock (hsub_B n hn) t ∉ coreFinset (I n) B J' := by
    intro t ht
    rw [Finset.mem_sdiff] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun n _ hmem ↦ ht.2 ?_⟩
    have hp := (mem_coreFinset_iff.mp hmem) (restrictBlock Finset.sdiff_subset t)
    rwa [pasteInterSdiff_restrictBlock] at hp
  have hcard_le : ((Finset.univ \ J').card : ℝ) ≤
      (Finset.univ.filter fun t : (∀ _ : B, Bool) ↦
        ∀ n (hn : n ∈ F), restrictBlock (hsub_B n hn) t ∉ coreFinset (I n) B J').card := by
    exact_mod_cast Finset.card_le_card hcompl_sub
  gcongr

private lemma prod_one_sub_bounds {ι : Type*} (F : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ F, 0 ≤ p i) (hp1 : ∀ i ∈ F, p i ≤ 1) :
    ∏ i ∈ F, (1 - p i) ≤ 1 ∧ (∏ i ∈ F, (1 - p i)) * (1 + ∑ i ∈ F, p i) ≤ 1 := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ hp0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, p i ≤ 1 := fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi)
    have ha0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a s)
    have ha1 : p a ≤ 1 := hp1 a (Finset.mem_insert_self a s)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - p i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs1 i hi)
    obtain ⟨hP1, hIH⟩ := ih hs0 hs1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ i ∈ s, (1 - p i)
    set S := ∑ i ∈ s, p i
    refine ⟨by nlinarith, ?_⟩
    calc (1 - p a) * P * (1 + (p a + S))
        = (1 - p a) * (P * (1 + S) + P * p a) := by ring
      _ ≤ (1 - p a) * (1 + p a) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr ha1)
      _ = 1 - p a ^ 2 := by ring
      _ ≤ 1 := by nlinarith

private lemma prod_one_sub_le_inv_one_add_sum {ι : Type*} (F : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ F, 0 ≤ p i) (hp1 : ∀ i ∈ F, p i ≤ 1) :
    ∏ i ∈ F, (1 - p i) ≤ (1 + ∑ i ∈ F, p i)⁻¹ := by
  have hpos : 0 < 1 + ∑ i ∈ F, p i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hp0)
  rw [← one_div, le_div_iff₀ hpos]
  exact (prod_one_sub_bounds F p hp0 hp1).2

private lemma card_coreFinset_div_le_one (A B : Finset ℕ) (J' : Finset (∀ _ : B, Bool)) :
    ((coreFinset A B J').card : ℝ) / (2 : ℝ) ^ (A ∩ B).card ≤ 1 := by
  refine (div_le_one (by positivity)).mpr ?_
  have hle : (coreFinset A B J').card ≤
      (Finset.univ : Finset (∀ _ : ↥(A ∩ B), Bool)).card := Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
    Finset.card_univ, Fintype.card_coe] at hle
  exact_mod_cast hle

/-- Reciprocal-sum upper bound on the product of complementary relative densities of
`coreFinset (I n) B J'` across any finite index set `F`. -/
theorem prod_one_sub_coreFinset_le_inv {I : ℕ → Finset ℕ} (F : Finset ℕ) (B : Finset ℕ)
    (J' : Finset (∀ _ : B, Bool)) :
    ∏ n ∈ F, (1 - ((coreFinset (I n) B J').card : ℝ) / (2 : ℝ) ^ (I n ∩ B).card) ≤
      (1 + ∑ n ∈ F, ((coreFinset (I n) B J').card : ℝ) / (2 : ℝ) ^ (I n ∩ B).card)⁻¹ :=
  prod_one_sub_le_inv_one_add_sum F
    (fun n ↦ ((coreFinset (I n) B J').card : ℝ) / (2 : ℝ) ^ (I n ∩ B).card)
    (fun _ _ ↦ by positivity)
    (fun n _ ↦ card_coreFinset_div_le_one (I n) B J')

/-- Whenever `(J'.card : ℝ) / 2 ^ B.card ≤ 1 / 2` and `I` is pairwise disjoint on `F`, the sum
of relative densities of `coreFinset (I n) B J'` over `n ∈ F` is at most twice the relative
density of `J'`. -/
theorem sum_card_coreFinset_div_le_two_mul {I : ℕ → Finset ℕ} (F : Finset ℕ) (B : Finset ℕ)
    (J' : Finset (∀ _ : B, Bool)) (hdisj : (F : Set ℕ).PairwiseDisjoint I)
    (hJ' : (J'.card : ℝ) / (2 : ℝ) ^ B.card ≤ 1 / 2) :
    ∑ n ∈ F, ((coreFinset (I n) B J').card : ℝ) / (2 : ℝ) ^ (I n ∩ B).card ≤
      2 * ((J'.card : ℝ) / (2 : ℝ) ^ B.card) := by
  let p : ℕ → ℝ := fun n ↦ ((coreFinset (I n) B J').card : ℝ) / (2 : ℝ) ^ (I n ∩ B).card
  have hp0 : ∀ n ∈ F, 0 ≤ p n := fun _ _ ↦ by positivity
  have hp1 : ∀ n ∈ F, p n ≤ 1 := fun n _ ↦ card_coreFinset_div_le_one (I n) B J'
  have hprod := one_sub_card_div_le_prod_coreFinset F B J' hdisj
  have hmul := (prod_one_sub_bounds F p hp0 hp1).2
  have hsum_nonneg : 0 ≤ ∑ n ∈ F, p n := Finset.sum_nonneg hp0
  nlinarith

private lemma restrict_mem_coreFinset_congr {I I' : ℕ → Finset ℕ}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)} {n₁ n₂ m₁ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (x : ℕ → Bool) :
    (I n₁ ∩ I' m₁).restrict x ∈ coreFinset (I n₁) (I' m₁) (J' m₁) ↔
      (I n₂ ∩ I' m₂).restrict x ∈ coreFinset (I n₂) (I' m₂) (J' m₂) := by
  subst hn hm; rfl

/-- Given two partitions `I` and `I'` of `ℕ` and small block sequences `(I, J)` and `(I', J')`
satisfying `limsupBlockSet I J ⊆ limsupBlockSet I' J'`, there exists a partition `I''` finer
than both `I` and `I'` together with a small block sequence `(I'', J'')` interpolating between
`limsupBlockSet I J` and `limsupBlockSet I' J'`. -/
theorem exists_common_refinement_between_small
    {I I' : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hI : IsPartition I) (hI' : IsPartition I')
    (hIJ : IsSmallBlockSeq I J) (hIJ' : IsSmallBlockSeq I' J')
    (hsub : limsupBlockSet I J ⊆ limsupBlockSet I' J') :
    ∃ (I'' : ℕ → Finset ℕ) (J'' : ∀ k, Finset (∀ _ : I'' k, Bool)),
      IsPartition I'' ∧ IsSmallBlockSeq I'' J'' ∧
        (∀ k, ∃ n, I'' k ⊆ I n) ∧ (∀ k, ∃ m, I'' k ⊆ I' m) ∧
        limsupBlockSet I J ⊆ limsupBlockSet I'' J'' ∧
        limsupBlockSet I'' J'' ⊆ limsupBlockSet I' J' := by
  classical
  let S : Set ℕ := {z : ℕ | (I (Nat.unpair z).1 ∩ I' (Nat.unpair z).2).Nonempty}
  have hS_inf : S.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let U : Finset ℕ := hfin.toFinset.biUnion fun z ↦ I (Nat.unpair z).1 ∩ I' (Nat.unpair z).2
    refine Set.infinite_univ ((Finset.finite_toSet U).subset fun x _ ↦ ?_)
    obtain ⟨n, hn⟩ := hI.exists_mem x
    obtain ⟨m, hm⟩ := hI'.exists_mem x
    have hx_inter : x ∈ I n ∩ I' m := Finset.mem_inter.mpr ⟨hn, hm⟩
    have hz_mem : Nat.pair n m ∈ S := by
      simp only [S, Set.mem_ofPred_eq, Nat.unpair_pair]; exact ⟨x, hx_inter⟩
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Nat.pair n m,
      hfin.mem_toFinset.mpr hz_mem, ?_⟩)
    simpa [Nat.unpair_pair] using hx_inter
  let idx : ℕ → ℕ := Nat.nth (· ∈ S)
  have hidx_inj : Function.Injective idx := Nat.nth_injective hS_inf
  have hidx_mem : ∀ k, idx k ∈ S := fun k ↦ Nat.nth_mem_of_infinite hS_inf k
  let p : ℕ → ℕ × ℕ := fun k ↦ Nat.unpair (idx k)
  have hp_inj : Function.Injective p := fun k₁ k₂ heq ↦ hidx_inj <| by
    rw [← Nat.pair_unpair (idx k₁), ← Nat.pair_unpair (idx k₂)]
    exact congrArg (fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2) heq
  have hp_surj : ∀ n m : ℕ, (I n ∩ I' m).Nonempty → ∃ k, p k = (n, m) := fun n m hne ↦ by
    have hz : Nat.pair n m ∈ S := by simp only [S, Set.mem_ofPred_eq, Nat.unpair_pair]; exact hne
    exact ⟨Nat.count (· ∈ S) (Nat.pair n m), by simp [p, idx, Nat.nth_count hz, Nat.unpair_pair]⟩
  let I'' : ℕ → Finset ℕ := fun k ↦ I (p k).1 ∩ I' (p k).2
  let J'' : ∀ k, Finset (∀ _ : I'' k, Bool) := fun k ↦
    coreFinset (I (p k).1) (I' (p k).2) (J' (p k).2)
  have hdisj'' : Pairwise (Disjoint on I'') := fun k₁ k₂ hne ↦ by
    rw [Function.onFun]
    by_cases h1 : (p k₁).1 = (p k₂).1
    · exact (hIJ'.pairwise_disjoint fun h2 ↦ hp_inj.ne hne (Prod.ext h1 h2)).mono
        Finset.inter_subset_right Finset.inter_subset_right
    · exact (hIJ.pairwise_disjoint h1).mono Finset.inter_subset_left Finset.inter_subset_left
  have hpart'' : IsPartition I'' := by
    rw [isPartition_iff]
    refine ⟨hdisj'', fun k ↦ hidx_mem k, fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := hI.exists_mem x
    obtain ⟨m, hm⟩ := hI'.exists_mem x
    obtain ⟨k, hk⟩ := hp_surj n m ⟨x, Finset.mem_inter.mpr ⟨hn, hm⟩⟩
    exact ⟨k, by simp [I'', hk, hn, hm]⟩
  have hsum'' : Summable (fun k ↦ ((J'' k).card : ℝ) / (2 : ℝ) ^ (I'' k).card) := by
    let Nm : ℕ → Finset ℕ := fun m ↦
      (finite_inter_nonempty_left hIJ.pairwise_disjoint (I' m)).toFinset
    let w : ℕ → ℕ → ℝ := fun n m ↦
      ((coreFinset (I n) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n ∩ I' m).card
    have hw_nonneg : ∀ n m, 0 ≤ w n m := fun _ _ ↦ by positivity
    obtain ⟨M₀, hM₀⟩ :=
      Metric.tendsto_atTop.mp hIJ'.summable.tendsto_atTop_zero (1 / 2) (by norm_num)
    have hslice_le : ∀ m ≥ M₀,
        ∑ n ∈ Nm m, w n m ≤ 2 * (((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card) := fun m hm ↦ by
      have hd := hM₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact sum_card_coreFinset_div_le_two_mul (Nm m) (I' m) (J' m)
        (fun a _ b _ hab ↦ hIJ.pairwise_disjoint hab) (le_of_lt hd)
    let C₀ : ℝ := ∑ m ∈ Finset.range M₀, ∑ n ∈ Nm m, w n m
    let C : ℝ := C₀ + 2 * ∑' m, ((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card
    refine summable_of_sum_range_le (fun k ↦ hw_nonneg (p k).1 (p k).2) (c := C) fun K ↦ ?_
    let Mmax : ℕ := (Finset.range K).sup (fun k ↦ (p k).2) + 1
    let Sig : Finset (Σ _ : ℕ, ℕ) := (Finset.range Mmax).sigma Nm
    have hsum_le_sig : ∑ k ∈ Finset.range K, w (p k).1 (p k).2 ≤ ∑ s ∈ Sig, w s.2 s.1 := by
      have himg : ∑ k ∈ Finset.range K, w (p k).1 (p k).2 =
          ∑ s ∈ (Finset.range K).image (fun k ↦ (⟨(p k).2, (p k).1⟩ : Σ _ : ℕ, ℕ)),
            w s.2 s.1 := by
        symm
        refine Finset.sum_image fun k₁ _ k₂ _ heq ↦ ?_
        injection heq with h2 h1
        exact hp_inj (Prod.ext h1 h2)
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ hw_nonneg s.2 s.1
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (p j).2) hk)),
        (Set.Finite.mem_toFinset _).mpr (hidx_mem k)⟩
    have hsub_u : Finset.range Mmax ⊆
        Finset.range M₀ ∪ (Finset.range Mmax).filter (M₀ ≤ ·) := fun m hm ↦
      if h : m < M₀ then Finset.mem_union_left _ (Finset.mem_range.mpr h)
      else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, Nat.le_of_not_lt h⟩)
    have hdisj_u : Disjoint (Finset.range M₀) ((Finset.range Mmax).filter (M₀ ≤ ·)) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        have := Finset.mem_range.mp hm₁; have := (Finset.mem_filter.mp hm₂).2; omega
    calc ∑ k ∈ Finset.range K, w (p k).1 (p k).2
        ≤ ∑ m ∈ Finset.range Mmax, ∑ n ∈ Nm m, w n m := by
            rwa [Finset.sum_sigma (Finset.range Mmax) Nm fun s ↦ w s.2 s.1] at hsum_le_sig
      _ ≤ ∑ m ∈ Finset.range M₀ ∪ (Finset.range Mmax).filter (M₀ ≤ ·),
            ∑ n ∈ Nm m, w n m := Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun m _ _ ↦
              Finset.sum_nonneg fun n _ ↦ hw_nonneg n m
      _ = C₀ + ∑ m ∈ (Finset.range Mmax).filter (M₀ ≤ ·), ∑ n ∈ Nm m, w n m :=
            Finset.sum_union hdisj_u
      _ ≤ C₀ + ∑ m ∈ (Finset.range Mmax).filter (M₀ ≤ ·),
            2 * (((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card) := by
            gcongr with m hm; exact hslice_le m (Finset.mem_filter.mp hm).2
      _ ≤ C := by
            rw [← Finset.mul_sum]
            have htsum := hIJ'.summable.sum_le_tsum
              ((Finset.range Mmax).filter (M₀ ≤ ·)) fun _ _ ↦ by positivity
            linarith
  refine ⟨I'', J'', hpart'', ⟨hdisj'', hsum''⟩,
    fun k ↦ ⟨(p k).1, Finset.inter_subset_left⟩,
    fun k ↦ ⟨(p k).2, Finset.inter_subset_right⟩, ?_, ?_⟩
  · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((limsupBlockSet_subset_iff_coreFinset hIJ hIJ').mp hsub)
    intro x hx
    rw [mem_limsupBlockSet_iff_infinite] at hx ⊢
    have hL_inf : {n : ℕ | N₀ ≤ n ∧ (I n).restrict x ∈ J n}.Infinite :=
      (hx.sdiff (Set.finite_lt_nat N₀)).mono fun n hn ↦ by
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hn; exact ⟨hn.2, hn.1⟩
    choose g hg using fun n : {n : ℕ | N₀ ≤ n ∧ (I n).restrict x ∈ J n} ↦
      hp_surj n.1 _ (hN₀ n.1 n.2.1 ((I n.1).restrict x) n.2.2).choose_spec.1
    have hg_inj : Function.Injective g := fun n₁ n₂ heq ↦ Subtype.ext <| by
      have h1 : (p (g n₁)).1 = n₁.1 := congr_arg Prod.fst (hg n₁)
      have h2 : (p (g n₂)).1 = n₂.1 := congr_arg Prod.fst (hg n₂)
      rw [← h1, ← h2, heq]
    have : Infinite {n : ℕ | N₀ ≤ n ∧ (I n).restrict x ∈ J n} := hL_inf.to_subtype
    refine Set.infinite_of_injective_forall_mem hg_inj fun n ↦ ?_
    rw [Set.mem_ofPred_eq]
    have hcore := (hN₀ n.1 n.2.1 ((I n.1).restrict x) n.2.2).choose_spec.2
    rw [restrictBlock_comp_restrict] at hcore
    exact (restrict_mem_coreFinset_congr (congr_arg Prod.fst (hg n)).symm
      (congr_arg Prod.snd (hg n)).symm x).mp hcore
  · intro x hx
    rw [mem_limsupBlockSet_iff_infinite] at hx ⊢
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let Kfin : Finset ℕ :=
      (hfin.toFinset.sigma fun m ↦
        (finite_inter_nonempty_left hIJ.pairwise_disjoint (I' m)).toFinset).biUnion fun s ↦
          if hne : (I s.2 ∩ I' s.1).Nonempty then {(hp_surj s.2 s.1 hne).choose} else ∅
    refine hx ((Finset.finite_toSet Kfin).subset fun k hk ↦ ?_)
    rw [Set.mem_ofPred_eq] at hk
    have hxm : (I' (p k).2).restrict x ∈ J' (p k).2 := by
      have hp := (mem_coreFinset_iff.mp hk) ((I' (p k).2 \ I (p k).1).restrict x)
      rwa [pasteInterSdiff_restrict] at hp
    have hne : (I (p k).1 ∩ I' (p k).2).Nonempty := hidx_mem k
    have hk_eq : (hp_surj (p k).1 (p k).2 hne).choose = k :=
      hp_inj (hp_surj (p k).1 (p k).2 hne).choose_spec
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨(p k).2, (p k).1⟩,
      Finset.mem_sigma.mpr ⟨hfin.mem_toFinset.mpr hxm, (Set.Finite.mem_toFinset _).mpr hne⟩, ?_⟩)
    simp [hne, hk_eq]

/-! ### Non-inclusion criterion for split blocks -/

/-- If `(I₀, J₀)` and `(I', J')` are small block sequences and along a strictly increasing index
sequence `idx` with target sequences `m₀, m₁ → ∞` each block `I₀ (idx t)` is covered by
`I' (m₀ t) ∪ I' (m₁ t)` while `J₀ (idx t)` meets every pair of dense subsets `B₀, B₁` (of
relative density at least `1 / 2`) on the two slices `I₀ (idx t) ∩ I' (m₀ t)` and
`I₀ (idx t) ∩ I' (m₁ t)`, then `limsupBlockSet I₀ J₀` is not contained in `limsupBlockSet I' J'`. -/
theorem not_limsupBlockSet_subset_of_split_blocks
    {I₀ I' : ℕ → Finset ℕ} {J₀ : ∀ n, Finset (∀ _ : I₀ n, Bool)}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hIJ₀ : IsSmallBlockSeq I₀ J₀) (hIJ' : IsSmallBlockSeq I' J')
    {idx m₀ m₁ : ℕ → ℕ} (hidx : StrictMono idx)
    (hm₀ : Tendsto m₀ atTop atTop) (hm₁ : Tendsto m₁ atTop atTop)
    (hcov : ∀ t, I₀ (idx t) ⊆ I' (m₀ t) ∪ I' (m₁ t))
    (hhit : ∀ (t : ℕ) (B₀ : Finset (∀ _ : ↥(I₀ (idx t) ∩ I' (m₀ t)), Bool))
      (B₁ : Finset (∀ _ : ↥(I₀ (idx t) ∩ I' (m₁ t)), Bool)),
      1 / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ (I₀ (idx t) ∩ I' (m₀ t)).card →
      1 / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (I₀ (idx t) ∩ I' (m₁ t)).card →
      ∃ s ∈ J₀ (idx t),
        restrictBlock Finset.inter_subset_left s ∈ B₀ ∧
          restrictBlock Finset.inter_subset_left s ∈ B₁) :
    ¬ (limsupBlockSet I₀ J₀ ⊆ limsupBlockSet I' J') := by
  classical
  intro hsub
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((limsupBlockSet_subset_iff_coreFinset hIJ₀ hIJ').mp hsub)
  obtain ⟨M₀, hM₀⟩ :=
    Metric.tendsto_atTop.mp hIJ'.summable.tendsto_atTop_zero (1 / 2) (by norm_num)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hm₀ M₀)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hm₁ M₀)
  let t : ℕ := max N₀ (max T₀ T₁)
  have ht_idx : N₀ ≤ idx t := le_trans (le_max_left _ _) (hidx.id_le t)
  have ht_m₀ : M₀ ≤ m₀ t := hT₀ t (le_trans (le_max_left _ _) (le_max_right _ _))
  have ht_m₁ : M₀ ≤ m₁ t := hT₁ t (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcompl_half : ∀ r ≥ M₀,
      1 / 2 ≤ ((Finset.univ \ coreFinset (I₀ (idx t)) (I' r) (J' r)).card : ℝ) /
        (2 : ℝ) ^ (I₀ (idx t) ∩ I' r).card := fun r hr ↦ by
    have hd := hM₀ r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hcore_le := (card_coreFinset_div_le (I₀ (idx t)) (I' r) (J' r)).trans (le_of_lt hd)
    rw [card_sdiff_univ_div]
    linarith
  obtain ⟨s, hsJ, hs₀, hs₁⟩ := hhit t
    (Finset.univ \ coreFinset (I₀ (idx t)) (I' (m₀ t)) (J' (m₀ t)))
    (Finset.univ \ coreFinset (I₀ (idx t)) (I' (m₁ t)) (J' (m₁ t)))
    (hcompl_half (m₀ t) ht_m₀) (hcompl_half (m₁ t) ht_m₁)
  obtain ⟨m, ⟨x, hx⟩, hscore⟩ := hN₀ (idx t) ht_idx s hsJ
  rw [Finset.mem_inter] at hx
  rcases Finset.mem_union.mp (hcov t hx.1) with hx₀ | hx₁
  · have hm_eq : m = m₀ t := by
      by_contra hne_m
      exact Finset.disjoint_left.mp (hIJ'.pairwise_disjoint hne_m) hx.2 hx₀
    subst hm_eq
    exact (Finset.mem_sdiff.mp hs₀).2 hscore
  · have hm_eq : m = m₁ t := by
      by_contra hne_m
      exact Finset.disjoint_left.mp (hIJ'.pairwise_disjoint hne_m) hx.2 hx₁
    subst hm_eq
    exact (Finset.mem_sdiff.mp hs₁).2 hscore

/-- Variant of `not_limsupBlockSet_subset_of_split_blocks` formulated directly on the complement
slice `↥(I₀ (idx t) \ (I₀ (idx t) ∩ I' (m₀ t)))` when `m₀ t ≠ m₁ t`. -/
theorem not_limsupBlockSet_subset_of_split_blocks_sdiff
    {I₀ I' : ℕ → Finset ℕ} {J₀ : ∀ n, Finset (∀ _ : I₀ n, Bool)}
    {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hIJ₀ : IsSmallBlockSeq I₀ J₀) (hIJ' : IsSmallBlockSeq I' J')
    {idx m₀ m₁ : ℕ → ℕ} (hidx : StrictMono idx) (hm_ne : ∀ t, m₀ t ≠ m₁ t)
    (hm₀ : Tendsto m₀ atTop atTop) (hm₁ : Tendsto m₁ atTop atTop)
    (hcov : ∀ t, I₀ (idx t) ⊆ I' (m₀ t) ∪ I' (m₁ t))
    (hhit : ∀ (t : ℕ) (B₀ : Finset (∀ _ : ↥(I₀ (idx t) ∩ I' (m₀ t)), Bool))
      (B₁ : Finset (∀ _ : ↥(I₀ (idx t) \ (I₀ (idx t) ∩ I' (m₀ t))), Bool)),
      1 / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ (I₀ (idx t) ∩ I' (m₀ t)).card →
      1 / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (I₀ (idx t) \ (I₀ (idx t) ∩ I' (m₀ t))).card →
      ∃ s ∈ J₀ (idx t),
        restrictBlock Finset.inter_subset_left s ∈ B₀ ∧
          restrictBlock Finset.sdiff_subset s ∈ B₁) :
    ¬ (limsupBlockSet I₀ J₀ ⊆ limsupBlockSet I' J') := by
  refine not_limsupBlockSet_subset_of_split_blocks hIJ₀ hIJ' hidx hm₀ hm₁ hcov
    fun t B₀ B₁ hB₀ hB₁ ↦ ?_
  have hsdiff_eq : I₀ (idx t) \ (I₀ (idx t) ∩ I' (m₀ t)) = I₀ (idx t) ∩ I' (m₁ t) := by
    have hdisj : Disjoint (I' (m₀ t)) (I' (m₁ t)) := hIJ'.pairwise_disjoint (hm_ne t)
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨fun ⟨hxI, hx_not⟩ ↦ ⟨hxI, ?_⟩,
      fun ⟨hxI, hx₁⟩ ↦ ⟨hxI, fun ⟨_, hx₀⟩ ↦ Finset.disjoint_left.mp hdisj hx₀ hx₁⟩⟩
    rcases Finset.mem_union.mp (hcov t hxI) with hx₀ | hx₁
    · exact False.elim (hx_not ⟨hxI, hx₀⟩)
    · exact hx₁
  let B₁' : Finset (∀ _ : ↥(I₀ (idx t) \ (I₀ (idx t) ∩ I' (m₀ t))), Bool) :=
    castBlockFinset hsdiff_eq.symm B₁
  have hB₁' : 1 / 2 ≤ (B₁'.card : ℝ) /
      (2 : ℝ) ^ (I₀ (idx t) \ (I₀ (idx t) ∩ I' (m₀ t))).card := by
    rw [card_castBlockFinset, hsdiff_eq]; exact hB₁
  obtain ⟨s, hsJ, hs₀, hs₁'⟩ := hhit t B₀ B₁' hB₀ hB₁'
  have hmem : ∀ {U V : Finset ℕ} (hUV : U = V) (hU : U ⊆ I₀ (idx t)) (hV : V ⊆ I₀ (idx t))
      (F : Finset (∀ _ : V, Bool)),
      restrictBlock hU s ∈ castBlockFinset hUV.symm F ↔ restrictBlock hV s ∈ F := by
    intro U V hUV _ _ _
    subst hUV; rfl
  exact ⟨s, hsJ, hs₀, (hmem hsdiff_eq Finset.sdiff_subset Finset.inter_subset_left B₁).mp hs₁'⟩

end Papers.arxiv_1805_02703

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Bell Number Bijections and Super-Linear Ratio Growth (`arXiv:1804.02160`)

This module establishes the combinatorial Bell-number identities needed for both the sharp upper
bound `O(B_{f+1} L)` and the asymptotic disproof of the paper's literal `O(B_f L)` claim in
Lemma 1 (`arXiv:1804.02160`, Section 3.2, `main.tex:322-324`):

- `card_finpartition_eq_bell`: `Fintype.card (Finpartition s) = Nat.bell s.card`.
- `card_subset_finpartition_eq_bell_succ`: the number of pairs `(U, P)` with `U ∈ F.powerset` and
  `P : Finpartition U` equals `Nat.bell (F.card + 1)`.
- `card_nonempty_subset_finpartition_eq`: the number of pairs `(U, P)` with
  `U ∈ F.powerset.erase ∅` and `P : Finpartition U` equals `Nat.bell (F.card + 1) - 1`.
- `card_setoid_eq_bell`: `Nat.card (Setoid (Fin n)) = Nat.bell n`.
- `exists_bell_succ_gt_mul`: `∀ K : ℕ, ∃ f ≥ 1, K * Nat.bell f < Nat.bell (f + 1)`, proved via
  `Cslib.SetPartition.pow_le_card_setoid` from `CslibFrontier`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

/-! ### Counting `Finpartition`s by Bell Numbers -/

section BellCounting

variable {α : Type*} [DecidableEq α]

private def finpartitionInsertFwd {a : α} {s : Finset α} (ha : a ∉ s)
    (P : Finpartition (insert a s)) : Σ t : s.powerset, Finpartition (s \ t.1) :=
  let t : Finset α := (P.part a).erase a
  have ht_sub : t ∈ s.powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxa, hxp⟩
    rcases Finset.mem_insert.mp (P.part_subset a hxp) with rfl | hxs
    · exact absurd rfl hxa
    · exact hxs
  have hpa : P.part a = insert a t :=
    (Finset.insert_erase (P.mem_part_self.mpr (Finset.mem_insert_self a s))).symm
  have hdiff : insert a s \ P.part a = s \ t := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, hpa]
    constructor
    · rintro ⟨rfl | hxs, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hxs, fun hxt ↦ hnot (Or.inr hxt)⟩
    · rintro ⟨hxs, hnot⟩
      refine ⟨Or.inr hxs, ?_⟩
      rintro (rfl | hxt)
      · exact ha hxs
      · exact hnot hxt
  ⟨⟨t, ht_sub⟩, (P.avoid (P.part a)).copy hdiff⟩

private def finpartitionInsertBwd {a : α} {s : Finset α} (ha : a ∉ s)
    (x : Σ t : s.powerset, Finpartition (s \ t.1)) : Finpartition (insert a s) :=
  let t := x.1.1
  have ht : t ⊆ s := Finset.mem_powerset.mp x.1.2
  have hne : (insert a t : Finset α) ≠ ⊥ := Finset.insert_ne_empty a t
  have hdisj : Disjoint (s \ t) (insert a t) := by
    rw [Finset.disjoint_left]
    intro z hz hzt
    rcases Finset.mem_sdiff.mp hz with ⟨hzs, hznt⟩
    rcases Finset.mem_insert.mp hzt with rfl | hzt'
    · exact ha hzs
    · exact hznt hzt'
  have hsup : (s \ t) ⊔ insert a t = insert a s := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro (⟨hzs, _⟩ | (rfl | hzt))
      · exact Or.inr hzs
      · exact Or.inl rfl
      · exact Or.inr (ht hzt)
    · rintro (rfl | hzs)
      · exact Or.inr (Or.inl rfl)
      · by_cases hzt : z ∈ t
        · exact Or.inr (Or.inr hzt)
        · exact Or.inl ⟨hzs, hzt⟩
  x.2.extend hne hdisj hsup

private def finpartitionInsertEquiv {a : α} {s : Finset α} (ha : a ∉ s) :
    Finpartition (insert a s) ≃ Σ t : s.powerset, Finpartition (s \ t.1) where
  toFun := finpartitionInsertFwd ha
  invFun := finpartitionInsertBwd ha
  left_inv P := by
    ext b
    change b ∈ insert (insert a ((P.part a).erase a)) ((P.avoid (P.part a)).parts) ↔ b ∈ P.parts
    have ha_mem : a ∈ P.part a := P.mem_part_self.mpr (Finset.mem_insert_self a s)
    rw [Finset.insert_erase ha_mem, Finset.mem_insert, Finpartition.mem_avoid]
    constructor
    · rintro (rfl | ⟨d, hd, hnd, rfl⟩)
      · exact P.part_mem.mpr (Finset.mem_insert_self a s)
      · have hne : d ≠ P.part a := fun h ↦ hnd (h ▸ le_rfl)
        have hdisj : Disjoint d (P.part a) :=
          P.disjoint hd (P.part_mem.mpr (Finset.mem_insert_self a s)) hne
        rwa [Finset.sdiff_eq_self_of_disjoint hdisj]
    · intro hb
      by_cases heq : b = P.part a
      · exact Or.inl heq
      · right
        have hdisj : Disjoint b (P.part a) :=
          P.disjoint hb (P.part_mem.mpr (Finset.mem_insert_self a s)) heq
        refine ⟨b, hb, ?_, Finset.sdiff_eq_self_of_disjoint hdisj⟩
        intro hle
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
        exact Finset.disjoint_left.mp hdisj hx (hle hx)
  right_inv := fun ⟨⟨t, ht⟩, Q⟩ ↦ by
    have ht_sub : t ⊆ s := Finset.mem_powerset.mp ht
    let P := finpartitionInsertBwd ha ⟨⟨t, ht⟩, Q⟩
    have hP_parts : P.parts = insert (insert a t) Q.parts := rfl
    have hpart_a : P.part a = insert a t :=
      P.part_eq_of_mem (hP_parts ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_self a t)
    have ha_not_t : a ∉ t := fun h ↦ ha (ht_sub h)
    have ht_eq : (P.part a).erase a = t := by
      rw [hpart_a, Finset.erase_insert ha_not_t]
    refine Sigma.ext (Subtype.ext ht_eq) ?_
    have hheq : ∀ (s₁ s₂ : Finset α) (hs : s₁ = s₂) (Q₁ : Finpartition s₁) (Q₂ : Finpartition s₂),
        Q₁.parts = Q₂.parts → HEq Q₁ Q₂ := by
      rintro s₁ _ rfl Q₁ Q₂ hp
      exact heq_of_eq (Finpartition.ext hp)
    apply hheq
    · change s \ (P.part a).erase a = s \ t
      rw [ht_eq]
    · ext b
      change b ∈ (P.avoid (P.part a)).parts ↔ b ∈ Q.parts
      rw [Finpartition.mem_avoid, hP_parts, hpart_a]
      constructor
      · rintro ⟨d, hd, hnd, rfl⟩
        rcases Finset.mem_insert.mp hd with rfl | hdQ
        · exact absurd le_rfl hnd
        · have hdisj : Disjoint d (insert a t) := by
            rw [Finset.disjoint_left]
            intro z hzd hzt
            rcases Finset.mem_sdiff.mp (Q.subset hdQ hzd) with ⟨hzs, hznt⟩
            rcases Finset.mem_insert.mp hzt with rfl | hzt'
            · exact ha hzs
            · exact hznt hzt'
          rwa [Finset.sdiff_eq_self_of_disjoint hdisj]
      · intro hbQ
        have hdisj : Disjoint b (insert a t) := by
          rw [Finset.disjoint_left]
          intro z hzb hzt
          rcases Finset.mem_sdiff.mp (Q.subset hbQ hzb) with ⟨hzs, hznt⟩
          rcases Finset.mem_insert.mp hzt with rfl | hzt'
          · exact ha hzs
          · exact hznt hzt'
        refine ⟨b, Finset.mem_insert_of_mem hbQ, ?_, Finset.sdiff_eq_self_of_disjoint hdisj⟩
        intro hle
        obtain ⟨z, hz⟩ := Q.nonempty_of_mem_parts hbQ
        exact Finset.disjoint_left.mp hdisj hz (hle hz)

/-- The number of partitions of a finite set `s` equals the Bell number `Nat.bell s.card`. -/
theorem card_finpartition_eq_bell (s : Finset α) :
    Fintype.card (Finpartition s) = Nat.bell s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
    · subst hn
      simp only [Finset.card_empty, Nat.bell_zero]
      change Fintype.card (Finpartition (⊥ : Finset α)) = 1
      exact Fintype.card_unique
    · set s' := s.erase a
      have ha' : a ∉ s' := Finset.notMem_erase a s
      have hs_eq : insert a s' = s := Finset.insert_erase ha
      have hcard' : s'.card + 1 = n := by
        rw [← hn, ← hs_eq, Finset.card_insert_of_notMem ha']
      rw [← hs_eq, Fintype.card_congr (finpartitionInsertEquiv ha'), Fintype.card_sigma,
        ← hcard', Nat.bell_succ]
      have hsum_sub :
          ∑ t : s'.powerset, Fintype.card (Finpartition (s' \ t.1)) =
          ∑ t ∈ s'.powerset, Nat.bell (s'.card - t.card) := by
        rw [← Finset.sum_coe_sort s'.powerset]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hlt : (s' \ t.1).card < n := by
          have := Finset.card_le_card (Finset.sdiff_subset (s := s') (t := t.1))
          omega
        rw [ih (s' \ t.1).card hlt (s' \ t.1) rfl,
          Finset.card_sdiff_of_subset (Finset.mem_powerset.mp t.2)]
      rw [hsum_sub]
      have hgroup :
          ∑ t ∈ s'.powerset, Nat.bell (s'.card - t.card) =
          ∑ k ∈ Finset.Iic s'.card, ∑ t ∈ s'.powersetCard k, Nat.bell (s'.card - t.card) := by
        have hpow : s'.powerset = (Finset.Iic s'.card).biUnion (s'.powersetCard ·) := by
          ext t
          simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Iic,
            Finset.mem_powersetCard]
          constructor
          · intro ht; exact ⟨t.card, Finset.card_le_card ht, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        rw [hpow, Finset.sum_biUnion]
        intro i _ j _ hij
        change Disjoint (s'.powersetCard i) (s'.powersetCard j)
        rw [Finset.disjoint_left]
        intro t hti htj
        exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
      rw [hgroup]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst :
          ∑ t ∈ s'.powersetCard k, Nat.bell (s'.card - t.card) =
          ∑ _t ∈ s'.powersetCard k, Nat.bell (s'.card - k) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- The number of pairs `(U, P)` consisting of a subset `U ⊆ F` and a partition `P` of `U` equals
`Nat.bell (F.card + 1)`. This counts the exact frontier partition-of-subset states for `Z_𝒮`
(`arXiv:1804.02160`, Section 3.2). -/
theorem card_subset_finpartition_eq_bell_succ (F : Finset α) :
    Fintype.card (Σ U : F.powerset, Finpartition U.1) = Nat.bell (F.card + 1) := by
  rw [Fintype.card_sigma, Nat.bell_succ, Finset.sum_coe_sort F.powerset (fun U ↦
    Fintype.card (Finpartition U))]
  have h1 :
      ∑ U ∈ F.powerset, Fintype.card (Finpartition U) =
      ∑ U ∈ F.powerset, Nat.bell U.card :=
    Finset.sum_congr rfl fun U _ ↦ card_finpartition_eq_bell U
  rw [h1]
  have hcompl :
      ∑ U ∈ F.powerset, Nat.bell U.card =
      ∑ U ∈ F.powerset, Nat.bell (F.card - U.card) := by
    refine Finset.sum_nbij (fun U ↦ F \ U) ?_ ?_ ?_ ?_
    · intro U _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro U hU V hV hUV
      dsimp only at hUV
      have hU' := Finset.mem_powerset.mp hU
      have hV' := Finset.mem_powerset.mp hV
      rw [← Finset.sdiff_sdiff_eq_self hU', ← Finset.sdiff_sdiff_eq_self hV', hUV]
    · intro V hV
      have hV' := Finset.mem_powerset.mp hV
      exact ⟨F \ V, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hV'⟩
    · intro U hU
      have hsub := Finset.mem_powerset.mp hU
      rw [Finset.card_sdiff_of_subset hsub, Nat.sub_sub_self (Finset.card_le_card hsub)]
  rw [hcompl]
  have hpow : F.powerset = (Finset.Iic F.card).biUnion (F.powersetCard ·) := by
    ext U
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_powersetCard]
    constructor
    · intro hU; exact ⟨U.card, Finset.card_le_card hU, hU, rfl⟩
    · rintro ⟨_, _, hU, _⟩; exact hU
  rw [hpow, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        ∑ U ∈ F.powersetCard k, Nat.bell (F.card - U.card) =
        ∑ _U ∈ F.powersetCard k, Nat.bell (F.card - k) :=
      Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_powersetCard.mp hU).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  · intro i _ j _ hij
    change Disjoint (F.powersetCard i) (F.powersetCard j)
    rw [Finset.disjoint_left]
    intro U hUi hUj
    exact hij ((Finset.mem_powersetCard.mp hUi).2.symm.trans (Finset.mem_powersetCard.mp hUj).2)

/-- The number of nonempty-subset partitions `(U, P)` (`U ∈ F.powerset.erase ∅`) equals
`Nat.bell (F.card + 1) - 1`. -/
theorem card_nonempty_subset_finpartition_eq (F : Finset α) :
    Fintype.card (Σ U : (F.powerset.erase ∅ : Finset (Finset α)), Finpartition U.1) =
      Nat.bell (F.card + 1) - 1 := by
  have htotal := card_subset_finpartition_eq_bell_succ F
  rw [Fintype.card_sigma, Finset.sum_coe_sort F.powerset (fun U ↦
    Fintype.card (Finpartition U))] at htotal
  rw [Fintype.card_sigma, Finset.sum_coe_sort (F.powerset.erase ∅) (fun U ↦
    Fintype.card (Finpartition U))]
  have hadd := Finset.sum_erase_add F.powerset (fun U ↦ Fintype.card (Finpartition U))
    (Finset.empty_mem_powerset F)
  have hempty : Fintype.card (Finpartition (∅ : Finset α)) = 1 := by
    change Fintype.card (Finpartition (⊥ : Finset α)) = 1
    exact Fintype.card_unique
  omega

end BellCounting

/-! ### `Setoid`–`Finpartition` Bijection and Ratio Growth `B_{f+1} / B_f → ∞` -/

section BellGrowth

/-- Equivalence between setoids on `Fin n` and `Finpartition`s of `Finset.univ : Finset (Fin n)`. -/
private noncomputable def setoidEquivFinpartition (n : ℕ) :
    Setoid (Fin n) ≃ Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact
    { toFun := fun s ↦ Finpartition.ofSetoid s
      invFun := fun P ↦ Setoid.ker P.part
      left_inv := fun s ↦ by
        ext a b
        change (Finpartition.ofSetoid s).part a = (Finpartition.ofSetoid s).part b ↔ s.r a b
        rw [← (Finpartition.ofSetoid s).mem_part_iff_part_eq_part (Finset.mem_univ a)
          (Finset.mem_univ b)]
        rw [Finpartition.mem_part_ofSetoid_iff_rel]
        exact ⟨fun h ↦ s.symm h, fun h ↦ s.symm h⟩
      right_inv := fun P ↦ by
        let Q := Finpartition.ofSetoid (Setoid.ker P.part)
        have hpeq : ∀ a : Fin n, Q.part a = P.part a := by
          intro a
          ext x
          rw [Finpartition.mem_part_ofSetoid_iff_rel]
          change P.part a = P.part x ↔ x ∈ P.part a
          rw [eq_comm, P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ a)]
        ext b
        change b ∈ Q.parts ↔ b ∈ P.parts
        constructor
        · intro hb
          obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts hb
          have heq : b = Q.part a := (Q.part_eq_of_mem hb ha).symm
          rw [heq, hpeq a]
          exact P.part_mem.mpr (Finset.mem_univ a)
        · intro hb
          obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hb
          have heq : b = P.part a := (P.part_eq_of_mem hb ha).symm
          rw [heq, ← hpeq a]
          exact Q.part_mem.mpr (Finset.mem_univ a) }

/-- The cardinality of `Setoid (Fin n)` equals `Nat.bell n`. -/
theorem card_setoid_eq_bell (n : ℕ) : Nat.card (Setoid (Fin n)) = Nat.bell n := by
  rw [Nat.card_congr (setoidEquivFinpartition n), Nat.card_eq_fintype_card,
    card_finpartition_eq_bell, Finset.card_univ, Fintype.card_fin]

private def optPull {n : ℕ} (b : Finset (Option (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ some x ∈ b

private def optFwdPart {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Option (Fin n)))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique ((Q.parts.image optPull).erase ∅)
    (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro a _
      refine ⟨optPull (Q.part (some a)), ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_erase, Finset.mem_image]
        refine ⟨?_, Q.part (some a), Q.part_mem.mpr (Finset.mem_univ _), rfl⟩
        intro hemp
        have hmem : a ∈ optPull (Q.part (some a)) := by simp [optPull, Q.mem_part_self]
        rw [hemp] at hmem
        exact Finset.notMem_empty a hmem
      · simp [optPull, Q.mem_part_self]
      · rintro t ⟨ht, hat⟩
        rw [Finset.mem_erase, Finset.mem_image] at ht
        rcases ht.2 with ⟨b, hbQ, rfl⟩
        have ha_b : some a ∈ b := (Finset.mem_filter.mp hat).2
        have hbeq : b = Q.part (some a) := (Q.part_eq_of_mem hbQ ha_b).symm
        rw [hbeq])
    (Finset.notMem_erase _ _)

private def optBwdNone {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Option (Fin n))) :=
  Finpartition.ofExistsUnique (insert {none} (P.parts.image (Finset.image some)))
    (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro x _
      cases x with
      | none =>
        refine ⟨{none}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩, ?_⟩
        rintro t ⟨ht, hnt⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · rcases Finset.mem_image.mp ht' with ⟨b, _, rfl⟩
          rcases Finset.mem_image.mp hnt with ⟨y, _, hy⟩
          cases hy
      | some a =>
        refine ⟨(P.part a).image some, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨P.part a, P.part_mem.mpr (Finset.mem_univ a), rfl⟩)
        · exact Finset.mem_image.mpr ⟨a, P.mem_part_self.mpr (Finset.mem_univ a), rfl⟩
        · rintro t ⟨ht, hat⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · simp at hat
          · rcases Finset.mem_image.mp ht' with ⟨b, hbP, rfl⟩
            rcases Finset.mem_image.mp hat with ⟨y, hyb, hy⟩
            injection hy with hya
            subst hya
            rw [P.part_eq_of_mem hbP hyb])
    (by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact Finset.singleton_ne_empty none h1.symm
      · rcases Finset.mem_image.mp h2 with ⟨b, hbP, hb0⟩
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hbP
        exact Finset.notMem_empty (some y) (hb0 ▸ Finset.mem_image_of_mem some hy))

private def optBwdSome {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (b0 : P.parts) : Finpartition (Finset.univ : Finset (Option (Fin n))) :=
  Finpartition.ofExistsUnique
    (insert (insert none (b0.1.image some)) ((P.parts.erase b0.1).image (Finset.image some)))
    (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro x _
      cases x with
      | none =>
        refine ⟨insert none (b0.1.image some),
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro t ⟨ht, hnt⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · rcases Finset.mem_image.mp ht' with ⟨b, _, rfl⟩
          rcases Finset.mem_image.mp hnt with ⟨y, _, hy⟩
          cases hy
      | some a =>
        by_cases hab : a ∈ b0.1
        · refine ⟨insert none (b0.1.image some),
            ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hab)⟩, ?_⟩
          rintro t ⟨ht, hat⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rfl
          · rcases Finset.mem_image.mp ht' with ⟨b, hbP, rfl⟩
            rcases Finset.mem_erase.mp hbP with ⟨hbne, hbP'⟩
            rcases Finset.mem_image.mp hat with ⟨y, hyb, hy⟩
            injection hy with hya
            subst hya
            exact absurd (P.eq_of_mem_parts hbP' b0.2 hyb hab) hbne
        · have hne : P.part a ≠ b0.1 := fun h ↦ hab (h ▸ P.mem_part_self.mpr (Finset.mem_univ a))
          refine ⟨(P.part a).image some, ⟨?_, ?_⟩, ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨P.part a, Finset.mem_erase.mpr ⟨hne, P.part_mem.mpr (Finset.mem_univ a)⟩, rfl⟩)
          · exact Finset.mem_image_of_mem some (P.mem_part_self.mpr (Finset.mem_univ a))
          · rintro t ⟨ht, hat⟩
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · rcases Finset.mem_insert.mp hat with h0 | h1
              · cases h0
              · rcases Finset.mem_image.mp h1 with ⟨y, hyb0, hy⟩
                injection hy with hya
                subst hya
                exact absurd hyb0 hab
            · rcases Finset.mem_image.mp ht' with ⟨b, hbP, rfl⟩
              rcases Finset.mem_image.mp hat with ⟨y, hyb, hy⟩
              injection hy with hya
              subst hya
              rw [P.part_eq_of_mem (Finset.mem_of_mem_erase hbP) hyb])
    (by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact Finset.insert_ne_empty none _ h1.symm
      · rcases Finset.mem_image.mp h2 with ⟨b, hbP, hb0'⟩
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hbP)
        exact Finset.notMem_empty (some y) (hb0' ▸ Finset.mem_image_of_mem some hy))

private def optFwd {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Option (Fin n)))) :
    Σ P : Finpartition (Finset.univ : Finset (Fin n)), Option P.parts :=
  let P := optFwdPart Q
  let q0 := optPull (Q.part none)
  if hq0 : q0 = ∅ then ⟨P, none⟩
  else
    have hmem : q0 ∈ P.parts := by
      change q0 ∈ (Q.parts.image optPull).erase ∅
      rw [Finset.mem_erase, Finset.mem_image]
      exact ⟨hq0, Q.part none, Q.part_mem.mpr (Finset.mem_univ _), rfl⟩
    ⟨P, some ⟨q0, hmem⟩⟩

private def optBwd {n : ℕ}
    (x : Σ P : Finpartition (Finset.univ : Finset (Fin n)), Option P.parts) :
    Finpartition (Finset.univ : Finset (Option (Fin n))) :=
  match x.2 with
  | none => optBwdNone x.1
  | some b0 => optBwdSome x.1 b0

/-- Inserting one extra element (`none`) into a partition of `Fin n`: either as a new singleton
block or into one of the existing blocks `P.parts`. -/
private def finpartitionOptionEquiv (n : ℕ) :
    Finpartition (Finset.univ : Finset (Option (Fin n))) ≃
      Σ P : Finpartition (Finset.univ : Finset (Fin n)), Option P.parts where
  toFun := optFwd
  invFun := optBwd
  left_inv Q := by
    by_cases hq0 : optPull (Q.part none) = ∅
    · have hfwd_val : optFwd Q = ⟨optFwdPart Q, none⟩ := by
        unfold optFwd; simp only [hq0, ↓reduceDIte]
      rw [hfwd_val]
      ext b
      change b ∈ insert {none} ((optFwdPart Q).parts.image (Finset.image some)) ↔ b ∈ Q.parts
      have hfwd : (optFwdPart Q).parts = (Q.parts.image optPull).erase ∅ := rfl
      rw [hfwd]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨c, ⟨hcne, d, hdQ, rfl⟩, rfl⟩)
        · have hQ0 : Q.part none = {none} := by
            ext x
            cases x with
            | none => simp [Q.mem_part_self]
            | some a =>
              simp only [Finset.mem_singleton, reduceCtorEq, iff_false]
              intro ha
              have : a ∈ optPull (Q.part none) := by simp [optPull, ha]
              rw [hq0] at this
              exact Finset.notMem_empty a this
          rw [← hQ0]
          exact Q.part_mem.mpr (Finset.mem_univ none)
        · have hnot0 : none ∉ d := by
            intro h0
            have hdeq : d = Q.part none := (Q.part_eq_of_mem hdQ h0).symm
            rw [hdeq] at hcne
            exact hcne hq0
          have heq : (optPull d).image some = d := by
            ext x
            cases x with
            | none => simp [optPull, hnot0]
            | some a => simp [optPull]
          rwa [heq]
      · intro hbQ
        by_cases h0 : none ∈ b
        · left
          have hbeq : b = Q.part none := (Q.part_eq_of_mem hbQ h0).symm
          rw [hbeq]
          ext x
          cases x with
          | none => simp [Q.mem_part_self]
          | some a =>
            simp only [Finset.mem_singleton, reduceCtorEq, iff_false]
            intro ha
            have : a ∈ optPull (Q.part none) := by simp [optPull, ha]
            rw [hq0] at this
            exact Finset.notMem_empty a this
        · right
          refine ⟨optPull b, ⟨?_, b, hbQ, rfl⟩, ?_⟩
          · obtain ⟨x, hxb⟩ := Q.nonempty_of_mem_parts hbQ
            cases x with
            | none => exact absurd hxb h0
            | some a =>
              intro hemp
              have : a ∈ optPull b := by simp [optPull, hxb]
              rw [hemp] at this
              exact Finset.notMem_empty a this
          · ext x
            cases x with
            | none => simp [optPull, h0]
            | some a => simp [optPull]
    · have hmem : optPull (Q.part none) ∈ (optFwdPart Q).parts := by
        change optPull (Q.part none) ∈ (Q.parts.image optPull).erase ∅
        rw [Finset.mem_erase, Finset.mem_image]
        exact ⟨hq0, Q.part none, Q.part_mem.mpr (Finset.mem_univ _), rfl⟩
      have hfwd_val : optFwd Q = ⟨optFwdPart Q, some ⟨optPull (Q.part none), hmem⟩⟩ := by
        unfold optFwd; simp only [hq0, ↓reduceDIte]
      rw [hfwd_val]
      ext b
      change b ∈ insert (insert none ((optPull (Q.part none)).image some))
        (((optFwdPart Q).parts.erase (optPull (Q.part none))).image (Finset.image some)) ↔
        b ∈ Q.parts
      have hfwd : (optFwdPart Q).parts = (Q.parts.image optPull).erase ∅ := rfl
      rw [hfwd]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      have hQ0_eq : insert none ((optPull (Q.part none)).image some) = Q.part none := by
        ext x
        cases x with
        | none => simp [optPull, Q.mem_part_self]
        | some a => simp [optPull]
      constructor
      · rintro (rfl | ⟨c, ⟨hcne0, _, d, hdQ, rfl⟩, rfl⟩)
        · rw [hQ0_eq]
          exact Q.part_mem.mpr (Finset.mem_univ none)
        · have hnot0 : none ∉ d := by
            intro h0
            have hdeq : d = Q.part none := (Q.part_eq_of_mem hdQ h0).symm
            exact hcne0 (by rw [hdeq])
          have heq : (optPull d).image some = d := by
            ext x
            cases x with
            | none => simp [optPull, hnot0]
            | some a => simp [optPull]
          rwa [heq]
      · intro hbQ
        by_cases h0 : none ∈ b
        · left
          rw [hQ0_eq]
          exact (Q.part_eq_of_mem hbQ h0).symm
        · right
          refine ⟨optPull b, ⟨?_, ?_, b, hbQ, rfl⟩, ?_⟩
          · intro hsame
            obtain ⟨x, hxb⟩ := Q.nonempty_of_mem_parts hbQ
            cases x with
            | none => exact absurd hxb h0
            | some a =>
              have ha1 : a ∈ optPull b := by simp [optPull, hxb]
              rw [hsame] at ha1
              have ha2 : some a ∈ Q.part none := (Finset.mem_filter.mp ha1).2
              have hbeq : b = Q.part none :=
                Q.eq_of_mem_parts hbQ (Q.part_mem.mpr (Finset.mem_univ none)) hxb ha2
              exact h0 (hbeq ▸ Q.mem_part_self.mpr (Finset.mem_univ none))
          · obtain ⟨x, hxb⟩ := Q.nonempty_of_mem_parts hbQ
            cases x with
            | none => exact absurd hxb h0
            | some a =>
              intro hemp
              have : a ∈ optPull b := by simp [optPull, hxb]
              rw [hemp] at this
              exact Finset.notMem_empty a this
          · ext x
            cases x with
            | none => simp [optPull, h0]
            | some a => simp [optPull]
  right_inv := fun ⟨P, opt⟩ ↦ by
    have hpull_eq : ∀ b : Finset (Fin n), optPull (b.image some) = b := fun b ↦ by
      ext x; simp [optPull]
    cases opt with
    | none =>
      have hP_eq : optFwdPart (optBwdNone P) = P := by
        ext c
        change c ∈ ((optBwdNone P).parts.image optPull).erase ∅ ↔ c ∈ P.parts
        have hbwd : (optBwdNone P).parts = insert {none} (P.parts.image (Finset.image some)) := rfl
        rw [hbwd]
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨hcne, b, rfl | ⟨d, hdP, rfl⟩, rfl⟩
          · exfalso; apply hcne; ext x; simp [optPull]
          · rwa [hpull_eq]
        · intro hcP
          exact ⟨P.ne_empty hcP, c.image some, Or.inr ⟨c, hcP, rfl⟩, hpull_eq c⟩
      have hpart : (optBwdNone P).part none = {none} :=
        (optBwdNone P).part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)
      have hq0_empty : optPull ((optBwdNone P).part none) = ∅ := by
        rw [hpart]; ext x; simp [optPull]
      change optFwd (optBwdNone P) = ⟨P, none⟩
      unfold optFwd
      simp only [hq0_empty, ↓reduceDIte]
      have hheq : ∀ (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))) (_ : P₁ = P₂),
          HEq (none : Option P₁.parts) (none : Option P₂.parts) := by
        rintro P₁ _ rfl; rfl
      exact Sigma.ext hP_eq (hheq _ P hP_eq)
    | some b0 =>
      have hpull_ins : optPull (insert none (b0.1.image some)) = b0.1 := by
        ext x; simp [optPull]
      have hP_eq : optFwdPart (optBwdSome P b0) = P := by
        ext c
        change c ∈ ((optBwdSome P b0).parts.image optPull).erase ∅ ↔ c ∈ P.parts
        have hbwd : (optBwdSome P b0).parts =
            insert (insert none (b0.1.image some))
              ((P.parts.erase b0.1).image (Finset.image some)) := rfl
        rw [hbwd]
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨_, b, rfl | ⟨d, ⟨_, hdP⟩, rfl⟩, rfl⟩
          · rw [hpull_ins]; exact b0.2
          · rwa [hpull_eq]
        · intro hcP
          by_cases hcb : c = b0.1
          · rw [hcb]
            exact ⟨P.ne_empty b0.2, insert none (b0.1.image some), Or.inl rfl, hpull_ins⟩
          · exact ⟨P.ne_empty hcP, c.image some,
              Or.inr ⟨c, ⟨hcb, hcP⟩, rfl⟩, hpull_eq c⟩
      have hpart : (optBwdSome P b0).part none = insert none (b0.1.image some) :=
        (optBwdSome P b0).part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      have hq0_eq : optPull ((optBwdSome P b0).part none) = b0.1 := by
        rw [hpart, hpull_ins]
      change optFwd (optBwdSome P b0) = ⟨P, some b0⟩
      unfold optFwd
      dsimp only
      split_ifs with h
      · rw [hq0_eq] at h
        exact absurd h (P.ne_empty b0.2)
      · refine Sigma.ext hP_eq ?_
        have hheq : ∀ (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))) (hP : P₁ = P₂)
            (x₁ : P₁.parts) (x₂ : P₂.parts), x₁.1 = x₂.1 → HEq (some x₁) (some x₂) := by
          rintro P₁ _ rfl ⟨a, ha⟩ ⟨b, hb⟩ hab
          subst hab; rfl
        exact hheq _ P hP_eq _ b0 hq0_eq

/-- Explicit recurrence identity `B_{n+1} = ∑_{P} (|P| + 1)` over all set partitions of `Fin n`. -/
theorem bell_succ_eq_sum_card_parts_add_one (n : ℕ) :
    Nat.bell (n + 1) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), (P.parts.card + 1) := by
  have h1 : Fintype.card (Finpartition (Finset.univ : Finset (Option (Fin n)))) =
      Nat.bell (n + 1) := by
    rw [card_finpartition_eq_bell, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  rw [← h1, Fintype.card_congr (finpartitionOptionEquiv n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Fintype.card_option, Fintype.card_coe]

/-- At most `M ^ n` partitions of `Fin n` have fewer than `M` blocks. -/
theorem card_finpartition_parts_lt_le (n M : ℕ) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
      P.parts.card < M).card ≤ M ^ n := by
  let S := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
    P.parts.card < M
  have hex : ∀ P ∈ S, ∃ f : Fin n → Fin M, ∀ x y : Fin n, P.part x = P.part y ↔ f x = f y := by
    intro P hP
    have hlt : P.parts.card < M := (Finset.mem_filter.mp hP).2
    let e : P.parts ≃ Fin P.parts.card := P.parts.equivFin
    let g : Fin n → Fin M := fun x ↦
      Fin.castLE (le_of_lt hlt) (e ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩)
    refine ⟨g, fun x y ↦ ?_⟩
    constructor
    · intro hxy
      simp only [g, hxy]
    · intro hg
      have h1 : e ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩ =
          e ⟨P.part y, P.part_mem.mpr (Finset.mem_univ y)⟩ := Fin.castLE_injective _ hg
      exact congrArg Subtype.val (e.injective h1)
  choose f hf using hex
  let φ : {P // P ∈ S} → (Fin n → Fin M) := fun P ↦ f P.1 P.2
  have hinj : Function.Injective φ := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hEq
    apply Subtype.ext
    have hpart_eq : ∀ x : Fin n, P₁.part x = P₂.part x := by
      intro x
      ext y
      rw [P₁.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
        P₂.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
        hf P₁ hP₁ y x, hf P₂ hP₂ y x]
      change (φ ⟨P₁, hP₁⟩) y = (φ ⟨P₁, hP₁⟩) x ↔ (φ ⟨P₂, hP₂⟩) y = (φ ⟨P₂, hP₂⟩) x
      rw [hEq]
    ext b
    constructor
    · intro hb
      obtain ⟨x, hx⟩ := P₁.nonempty_of_mem_parts hb
      have h1 : b = P₁.part x := (P₁.part_eq_of_mem hb hx).symm
      rw [h1, hpart_eq x]
      exact P₂.part_mem.mpr (Finset.mem_univ x)
    · intro hb
      obtain ⟨x, hx⟩ := P₂.nonempty_of_mem_parts hb
      have h1 : b = P₂.part x := (P₂.part_eq_of_mem hb hx).symm
      rw [h1, ← hpart_eq x]
      exact P₁.part_mem.mpr (Finset.mem_univ x)
  calc
    S.card = Fintype.card {P // P ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin n → Fin M) := Fintype.card_le_of_injective φ hinj
    _ = M ^ n := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The Bell number ratio `B_{f+1} / B_f` is unbounded: for every constant `K : ℕ`, there exists
`f ≥ 1` with `K * Nat.bell f < Nat.bell (f + 1)`. Uses `Cslib.SetPartition.pow_le_card_setoid` from
`CslibFrontier`. -/
theorem exists_bell_succ_gt_mul (K : ℕ) :
    ∃ f : ℕ, 1 ≤ f ∧ K * Nat.bell f < Nat.bell (f + 1) := by
  let M : ℕ := 2 * K + 2
  let j : ℕ := 2 * M
  let f : ℕ := j + M * j + 2
  have hf1 : 1 ≤ f := by omega
  have hMpos : 0 < M := by omega
  have hpow_cslib : j ^ (f - j) ≤ Nat.bell f := by
    rw [← card_setoid_eq_bell f]
    exact Cslib.SetPartition.pow_le_card_setoid f j
  have hsub_eq : f - j = M * j + 2 := by omega
  have h2pow_gt : 2 * M ^ f < j ^ (f - j) := by
    have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
    have hMj_lt : M ^ j ≤ (2 ^ M) ^ j := Nat.pow_le_pow_left (le_of_lt hM_lt) j
    have h2_mul : 2 * M ^ j < 2 ^ (f - j) := by
      rw [hsub_eq, pow_add, pow_mul 2 M j]
      have h1 : 2 * (2 ^ M) ^ j < (2 ^ M) ^ j * 2 ^ 2 := by
        have hpos : 0 < (2 ^ M) ^ j := by positivity
        omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hMj_lt) h1
    have hM_f_eq : M ^ f = M ^ j * M ^ (f - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : j ≤ f)]
    have hj_eq : j ^ (f - j) = 2 ^ (f - j) * M ^ (f - j) := by
      change (2 * M) ^ (f - j) = _
      rw [mul_pow]
    rw [hM_f_eq, hj_eq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h2_mul (Nat.pow_pos hMpos)
  have htwo_M_lt_bell : 2 * M ^ f < Nat.bell f := lt_of_lt_of_le h2pow_gt hpow_cslib
  let small := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin f)) ↦
    P.parts.card < M
  let large := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin f)) ↦
    M ≤ P.parts.card
  have hsmall_le : small.card ≤ M ^ f := card_finpartition_parts_lt_le f M
  have hcard_total : small.card + large.card = Nat.bell f := by
    have hdisj : Disjoint small large := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : small ∪ large = Finset.univ := by
      ext P
      simp only [small, large, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      card_finpartition_eq_bell, Finset.card_univ, Fintype.card_fin]
  have hbell_ge : M * large.card ≤ Nat.bell (f + 1) := by
    rw [bell_succ_eq_sum_card_parts_add_one]
    calc
      M * large.card = ∑ _P ∈ large, M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ large, (P.parts.card + 1) := by
        refine Finset.sum_le_sum fun P hP ↦ ?_
        have := (Finset.mem_filter.mp hP).2
        omega
      _ ≤ ∑ P : Finpartition (Finset.univ : Finset (Fin f)), (P.parts.card + 1) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  refine ⟨f, hf1, ?_⟩
  have hlarge_gt : Nat.bell f < 2 * large.card := by omega
  have hK_mul : K * Nat.bell f < M * large.card := by
    have hbell_pos : 0 < Nat.bell f := by omega
    calc
      K * Nat.bell f < (K + 1) * Nat.bell f := by
        rw [add_mul, one_mul]; omega
      _ < (K + 1) * (2 * large.card) := Nat.mul_lt_mul_of_pos_left hlarge_gt (Nat.succ_pos K)
      _ = M * large.card := by
        change (K + 1) * (2 * large.card) = (2 * K + 2) * large.card
        ring
  exact lt_of_lt_of_le hK_mul hbell_ge

end BellGrowth

end Papers.arxiv_1804_02160

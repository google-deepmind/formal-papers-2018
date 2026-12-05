module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1810_07422.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fredman's Family $\Gamma$ and the Block Family $U(n, k)$ (Section 6, Propositions 5–6)

This module constructs the permutation families underlying the $\Omega(n \log k)$
comparison-tree lower bound in Section 6 (`main.tex:833-921`) of Gawrychowski, Manea, and Serafin,
"Fast and Longest Rollercoasters" (`arXiv:1810.07422`):

1. **Fredman's family $\Gamma(m, \ell)$** (`main.tex:847-884`) and **Proposition 5**
   (`\label{pro:split}`, `prop_gamma_unique_split`): every permutation in $\Gamma$ admits a unique
   partition into $\ell$ decreasing subsequences, and distinct permutations in $\Gamma$ have
   distinct unique partitions.
2. **Block family $U(n, k)$** (`main.tex:894-921`) and **Proposition 6**
   (`\label{pro:partition}`, `prop_U_unique_partition`): for all $4 \le k \le n/3$ (with a
   strictly increasing tail of length $n \bmod (3k - 3)$, reducing verbatim to the paper's
   block construction when $(3k - 3) \mid n$), every permutation in $U$ has longest
   $k$-rollercoaster length $D = k \lfloor n / (3k - 3) \rfloor + (n \bmod (3k - 3))$ and admits
   a unique partition into $D$ decreasing subsequences, distinct across $U$.

## Main definitions

* `Papers.arxiv_1810_07422.IsDecPartition`, `SamePartition`: partitions into decreasing
  subsequences and partition equivalence up to color relabeling.
* `Papers.arxiv_1810_07422.rankPerm`: order-preserving rank permutation of an injective map.
* `Papers.arxiv_1810_07422.gammaPart`, `fredmanPerm`: Fredman's permutation family $\Gamma$.
* `Papers.arxiv_1810_07422.UParam`, `uPart`, `uPerm`: the block family $U(n, k)$.

## Main results

* `Papers.arxiv_1810_07422.prop_gamma_unique_split` (**Proposition 5**).
* `Papers.arxiv_1810_07422.uPerm_maxKRollercoasterLength`: exact $k$-rollercoaster length on $U$.
* `Papers.arxiv_1810_07422.prop_U_unique_partition` (**Proposition 6**).
-/

public section

namespace Papers.arxiv_1810_07422

section PartitionsAndRankPerm

variable {α : Type*} [LinearOrder α]

/-- A `d`-coloring `c : Fin n → Fin d` is a partition of `S` into `d` strictly decreasing
subsequences if any two indices `i < j` receiving the same color satisfy `S j < S i`. -/
def IsDecPartition {n : ℕ} (S : Fin n → α) (d : ℕ) (c : Fin n → Fin d) : Prop :=
  ∀ i j : Fin n, i < j → c i = c j → S j < S i

/-- Two colorings `c₁, c₂` induce the same set partition of `Fin n` iff they have identical
equivalence classes. -/
def SamePartition {n d₁ d₂ : ℕ} (c₁ : Fin n → Fin d₁) (c₂ : Fin n → Fin d₂) : Prop :=
  ∀ i j : Fin n, c₁ i = c₁ j ↔ c₂ i = c₂ j

/-- Unfolding lemma for `IsDecPartition`. -/
theorem isDecPartition_iff {n d : ℕ} {S : Fin n → α} {c : Fin n → Fin d} :
    IsDecPartition S d c ↔ ∀ i j : Fin n, i < j → c i = c j → S j < S i := Iff.rfl

/-- Unfolding lemma for `SamePartition`. -/
theorem samePartition_iff {n d₁ d₂ : ℕ} {c₁ : Fin n → Fin d₁} {c₂ : Fin n → Fin d₂} :
    SamePartition c₁ c₂ ↔ ∀ i j : Fin n, c₁ i = c₁ j ↔ c₂ i = c₂ j := Iff.rfl

/-- Any strictly increasing subsequence intersects each color class of a decreasing partition in
at most one index, so `lisLength S ≤ d`. -/
theorem lisLength_le_of_isDecPartition {n d : ℕ} {S : Fin n → α} {c : Fin n → Fin d}
    (hc : IsDecPartition S d c) : lisLength S ≤ d := by
  obtain ⟨idx, hinc, hlen⟩ := exists_lisLength S
  rw [← hlen]
  have hnodup : idx.Nodup := hinc.isSubseqIdx.nodup
  have hinj : Set.InjOn c (idx.toFinset : Set (Fin n)) := by
    intro i hi j hj heq
    have hi' : i ∈ idx := List.mem_toFinset.mp (Finset.mem_coe.mp hi)
    have hj' : j ∈ idx := List.mem_toFinset.mp (Finset.mem_coe.mp hj)
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hi'
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hj'
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have h1 := (List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hinc)) p q hp hq hpq
      exact absurd (lt_trans h1.2 (hc _ _ h1.1 heq)) (lt_irrefl _)
    · rfl
    · have h1 := (List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hinc)) q p hq hp hqp
      exact absurd (lt_trans h1.2 (hc _ _ h1.1 heq.symm)) (lt_irrefl _)
  have hcard := Finset.card_image_of_injOn hinj
  have hle : (idx.toFinset.image c).card ≤ Fintype.card (Fin d) := Finset.card_le_univ _
  rw [Fintype.card_fin, hcard, List.toFinset_card_of_nodup hnodup] at hle
  exact hle

/-- Convert any injective key `code : Fin m → ℕ` into an order-isomorphic permutation
`Equiv.Perm (Fin m)` via rank counting. -/
noncomputable def rankPerm {m : ℕ} (code : Fin m → ℕ)
    (hcode : Function.Injective code) : Equiv.Perm (Fin m) := by
  classical
  let f : Fin m → Fin m := fun i =>
    ⟨(Finset.univ.filter fun j => code j < code i).card, by
      have hss : (Finset.univ.filter fun j => code j < code i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hmem : i ∈ Finset.univ.filter fun j => code j < code i := by
          rw [heq]; exact Finset.mem_univ i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact lt_irrefl _ hmem
      have hlt := Finset.card_lt_card hss
      simpa using hlt⟩
  have hlt_iff : ∀ i j : Fin m, f i < f j ↔ code i < code j := by
    have hdir : ∀ a b : Fin m, code a < code b → f a < f b := by
      intro a b hab
      rw [Fin.lt_def]
      dsimp only [f]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact lt_trans hx hab
      · have hmem : a ∈ Finset.univ.filter fun j => code j < code b := by
          simp [hab]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact lt_irrefl _ hmem
    intro i j
    constructor
    · intro hlt
      rcases lt_trichotomy (code i) (code j) with h | h | h
      · exact h
      · rw [hcode h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hdir j i h)) (lt_irrefl _)
    · exact hdir i j
  have hinj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy (code i) (code j) with h | h | h
    · exact absurd ((hlt_iff i j).mpr h) (by rw [heq]; exact lt_irrefl _)
    · exact hcode h
    · exact absurd ((hlt_iff j i).mpr h) (by rw [heq]; exact lt_irrefl _)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- `rankPerm` strictly preserves the order of keys `code`. -/
theorem rankPerm_lt_iff {m : ℕ} {code : Fin m → ℕ}
    (hcode : Function.Injective code) (i j : Fin m) :
    rankPerm code hcode i < rankPerm code hcode j ↔ code i < code j := by
  classical
  change (Finset.univ.filter fun x => code x < code i).card <
      (Finset.univ.filter fun x => code x < code j).card ↔ code i < code j
  have hdir : ∀ a b : Fin m, code a < code b →
      (Finset.univ.filter fun x => code x < code a).card <
      (Finset.univ.filter fun x => code x < code b).card := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hab
    · have hmem : a ∈ Finset.univ.filter fun x => code x < code b := by simp [hab]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact lt_irrefl _ hmem
  constructor
  · intro hlt
    rcases lt_trichotomy (code i) (code j) with h | h | h
    · exact h
    · rw [hcode h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (hdir j i h)) (lt_irrefl _)
  · exact hdir i j

private theorem rankPerm_le_iff {m : ℕ} {code : Fin m → ℕ}
    (hcode : Function.Injective code) (i j : Fin m) :
    rankPerm code hcode i ≤ rankPerm code hcode j ↔ code i ≤ code j := by
  rw [← not_lt, ← not_lt, rankPerm_lt_iff hcode]

end PartitionsAndRankPerm

section FredmanGamma

/-- Part assignment `P_1, ..., P_l` for a permutation in Fredman's family `Γ(m, l)`
(`main.tex:853-860`), parameterized by middle-element choices `f : Fin (m - 2 * l) → Fin l`. -/
def gammaPart (m l : ℕ) (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) (i : Fin m) : Fin l :=
  if h1 : i.val < l then ⟨i.val, h1⟩
  else if h2 : i.val < m - l then f ⟨i.val - l, by omega⟩
  else ⟨i.val - (m - l), by omega⟩

private def gammaCode (m l : ℕ) (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) (i : Fin m) : ℕ :=
  (gammaPart m l h f i).val * m + (m - 1 - i.val)

private theorem gammaCode_lt_mul {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l)
    (i : Fin m) : gammaCode m l h f i < l * m := by
  unfold gammaCode
  have hp := (gammaPart m l h f i).isLt
  have hi := i.isLt
  have hsub : m - 1 - i.val < m := by omega
  nlinarith

private theorem gammaCode_injective {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) :
    Function.Injective (gammaCode m l h f) := by
  intro i j heq
  unfold gammaCode at heq
  have hi := i.isLt
  have hj := j.isLt
  have hsi : m - 1 - i.val < m := by omega
  have hsj : m - 1 - j.val < m := by omega
  have hp : (gammaPart m l h f i).val = (gammaPart m l h f j).val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hsub : m - 1 - i.val = m - 1 - j.val := by
    rw [hp] at heq; omega
  exact Fin.ext (by omega)

private theorem gammaCode_lt_iff {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l)
    (i j : Fin m) :
    gammaCode m l h f i < gammaCode m l h f j ↔
      gammaPart m l h f i < gammaPart m l h f j ∨
        (gammaPart m l h f i = gammaPart m l h f j ∧ j < i) := by
  unfold gammaCode
  have hi := i.isLt; have hj := j.isLt
  have hsi : m - 1 - i.val < m := by omega
  have hsj : m - 1 - j.val < m := by omega
  constructor
  · intro hlt
    rcases lt_trichotomy (gammaPart m l h f i) (gammaPart m l h f j) with hp | hp | hp
    · exact Or.inl hp
    · refine Or.inr ⟨hp, Fin.lt_def.mpr ?_⟩
      rw [hp] at hlt; omega
    · exfalso
      have hpv : (gammaPart m l h f j).val < (gammaPart m l h f i).val := Fin.lt_def.mp hp
      nlinarith
  · rintro (hp | ⟨hp, hji⟩)
    · have hpv : (gammaPart m l h f i).val < (gammaPart m l h f j).val := Fin.lt_def.mp hp
      nlinarith
    · rw [hp]; have := Fin.lt_def.mp hji; omega

/-- Fredman's permutation in `Γ(m, l)` associated with middle-part assignment
`f : Fin (m - 2 * l) → Fin l` (`main.tex:847-863`). -/
noncomputable def fredmanPerm (m l : ℕ) (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) :
    Equiv.Perm (Fin m) :=
  rankPerm (gammaCode m l h f) (gammaCode_injective h f)

theorem fredmanPerm_lt_iff {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) (i j : Fin m) :
    fredmanPerm m l h f i < fredmanPerm m l h f j ↔
      gammaPart m l h f i < gammaPart m l h f j ∨
        (gammaPart m l h f i = gammaPart m l h f j ∧ j < i) :=
  (rankPerm_lt_iff (gammaCode_injective h f) i j).trans (gammaCode_lt_iff h f i j)

theorem gammaPart_isDecPartition {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) :
    IsDecPartition (fredmanPerm m l h f) l (gammaPart m l h f) := by
  intro i j hij heq
  exact (fredmanPerm_lt_iff h f j i).mpr (Or.inr ⟨heq.symm, hij⟩)

/-- Every permutation in `Γ(m, l)` has `lisLength = l` (`main.tex:860-861`). -/
theorem fredmanPerm_lisLength {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) :
    lisLength (fredmanPerm m l h f) = l := by
  apply le_antisymm (lisLength_le_of_isDecPartition (gammaPart_isDecPartition h f))
  let pref : List (Fin m) := (List.finRange l).map fun p => ⟨p.val, by omega⟩
  have hlen : pref.length = l := by simp [pref]
  calc l = pref.length := hlen.symm
    _ ≤ lisLength (fredmanPerm m l h f) := by
      apply length_le_lisLength
      rw [isIncSubseq_iff, List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [pref, List.length_map, List.length_finRange] at ha hb
      simp only [pref, List.getElem_map, List.getElem_finRange]
      refine ⟨Fin.lt_def.mpr hab, (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)⟩
      simp only [gammaPart, Fin.val_cast, ha, hb, ↓reduceDIte]
      exact Fin.lt_def.mpr hab

/-- Every permutation in `Γ(m, l)` has `ldsLength ≤ m - 2 * l + 2` (`main.tex:861-862`). -/
theorem fredmanPerm_ldsLength_le {m l : ℕ} (h : 2 * l ≤ m) (f : Fin (m - 2 * l) → Fin l) :
    ldsLength (fredmanPerm m l h f) ≤ m - 2 * l + 2 := by
  obtain ⟨idx, hdec, hlen⟩ := exists_ldsLength (fredmanPerm m l h f)
  rw [← hlen]
  have hnodup : idx.Nodup := hdec.isSubseqIdx.nodup
  rw [← List.toFinset_card_of_nodup hnodup]
  let P := idx.toFinset.filter fun i : Fin m => i.val < l
  let M := idx.toFinset.filter fun i : Fin m => l ≤ i.val ∧ i.val < m - l
  let S := idx.toFinset.filter fun i : Fin m => m - l ≤ i.val
  have hcov : idx.toFinset ⊆ P ∪ (M ∪ S) := by
    intro i hi
    simp only [P, M, S, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : i.val < l
    · exact Or.inl ⟨hi, h1⟩
    · by_cases h2 : i.val < m - l
      · exact Or.inr (Or.inl ⟨hi, by omega, h2⟩)
      · exact Or.inr (Or.inr ⟨hi, by omega⟩)
  have hP1 : P.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [P, Finset.mem_filter, List.mem_toFinset] at hi hj
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hi.1
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hj.1
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have h1 := (List.pairwise_iff_getElem.mp (isDecSubseq_iff.mp hdec)) p q hp hq hpq
      have hinc : fredmanPerm m l h f idx[p] < fredmanPerm m l h f idx[q] := by
        refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
        simp only [gammaPart, hi.2, hj.2, ↓reduceDIte]
        exact Fin.lt_def.mpr (Fin.lt_def.mp h1.1)
      exact absurd (lt_trans h1.2 hinc) (lt_irrefl _)
    · rfl
    · have h1 := (List.pairwise_iff_getElem.mp (isDecSubseq_iff.mp hdec)) q p hq hp hqp
      have hinc : fredmanPerm m l h f idx[q] < fredmanPerm m l h f idx[p] := by
        refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
        simp only [gammaPart, hi.2, hj.2, ↓reduceDIte]
        exact Fin.lt_def.mpr (Fin.lt_def.mp h1.1)
      exact absurd (lt_trans h1.2 hinc) (lt_irrefl _)
  have hS1 : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [S, Finset.mem_filter, List.mem_toFinset] at hi hj
    have hni1 : ¬ i.val < l := by omega
    have hni2 : ¬ i.val < m - l := by omega
    have hnj1 : ¬ j.val < l := by omega
    have hnj2 : ¬ j.val < m - l := by omega
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hi.1
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hj.1
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have h1 := (List.pairwise_iff_getElem.mp (isDecSubseq_iff.mp hdec)) p q hp hq hpq
      have hinc : fredmanPerm m l h f idx[p] < fredmanPerm m l h f idx[q] := by
        refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
        simp only [gammaPart, hni1, hni2, hnj1, hnj2, ↓reduceDIte]
        exact Fin.lt_def.mpr (by have := Fin.lt_def.mp h1.1; dsimp; omega)
      exact absurd (lt_trans h1.2 hinc) (lt_irrefl _)
    · rfl
    · have h1 := (List.pairwise_iff_getElem.mp (isDecSubseq_iff.mp hdec)) q p hq hp hqp
      have hinc : fredmanPerm m l h f idx[q] < fredmanPerm m l h f idx[p] := by
        refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
        simp only [gammaPart, hni1, hni2, hnj1, hnj2, ↓reduceDIte]
        exact Fin.lt_def.mpr (by have := Fin.lt_def.mp h1.1; dsimp; omega)
      exact absurd (lt_trans h1.2 hinc) (lt_irrefl _)
  have hM : M.card ≤ m - 2 * l := by
    have hsub : M.image Fin.val ⊆ Finset.Ico l (m - l) := by
      intro v hv
      simp only [Finset.mem_image, M, Finset.mem_filter] at hv
      obtain ⟨i, ⟨_, h1, h2⟩, rfl⟩ := hv
      exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc
    omega
  have hcard_le : idx.toFinset.card ≤ P.card + (M.card + S.card) :=
    le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

/-- **Proposition 5** (`\label{pro:split}`, `main.tex:864-884`):
every permutation in Fredman's family `Γ(m, l)` can be partitioned into `l` decreasing
subsequences in only one way (`SamePartition c (gammaPart m l h f)`), and distinct middle
assignments produce distinct partitions (and distinct permutations). -/
theorem prop_gamma_unique_split {m l : ℕ} (h : 2 * l ≤ m) :
    (∀ (f : Fin (m - 2 * l) → Fin l) (c : Fin m → Fin l),
      IsDecPartition (fredmanPerm m l h f) l c → SamePartition c (gammaPart m l h f)) ∧
    (∀ f₁ f₂ : Fin (m - 2 * l) → Fin l,
      SamePartition (gammaPart m l h f₁) (gammaPart m l h f₂) → f₁ = f₂) := by
  constructor
  · intro f c hc
    -- Step A: `c` is bijective on `l_prefix`; normalize `c` by the induced permutation `σ`.
    let prefMap : Fin l → Fin l := fun p => c ⟨p.val, by omega⟩
    have hpref_inj : Function.Injective prefMap := by
      intro p₁ p₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdec := hc ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ (Fin.lt_def.mpr hlt) heq
        have hinc : fredmanPerm m l h f ⟨p₁.val, by omega⟩ <
            fredmanPerm m l h f ⟨p₂.val, by omega⟩ := by
          refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
          simp only [gammaPart, p₁.isLt, p₂.isLt, ↓reduceDIte]; exact hlt
        exact absurd (lt_trans hdec hinc) (lt_irrefl _)
      · have hdec := hc ⟨p₂.val, by omega⟩ ⟨p₁.val, by omega⟩ (Fin.lt_def.mpr hgt) heq.symm
        have hinc : fredmanPerm m l h f ⟨p₂.val, by omega⟩ <
            fredmanPerm m l h f ⟨p₁.val, by omega⟩ := by
          refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
          simp only [gammaPart, p₁.isLt, p₂.isLt, ↓reduceDIte]; exact hgt
        exact absurd (lt_trans hdec hinc) (lt_irrefl _)
    let σ : Equiv.Perm (Fin l) :=
      Equiv.ofBijective prefMap (Finite.injective_iff_bijective.mp hpref_inj)
    let c' : Fin m → Fin l := fun i => σ.symm (c i)
    have hc' : IsDecPartition (fredmanPerm m l h f) l c' :=
      fun i j hij heq => hc i j hij (σ.symm.injective heq)
    have hc'_pref : ∀ p : Fin l, c' ⟨p.val, by omega⟩ = p := by
      intro p; exact σ.symm_apply_apply p
    -- Step B: `c'` is bijective on `l_suffix` and fixes every suffix position by induction.
    let sufMap : Fin l → Fin l := fun p => c' ⟨m - l + p.val, by omega⟩
    have hsuf_inj : Function.Injective sufMap := by
      intro p₁ p₂ heq
      by_contra hne
      have hnot1 : ¬ m - l + p₁.val < l := by omega
      have hnot2 : ¬ m - l + p₁.val < m - l := by omega
      have hnot3 : ¬ m - l + p₂.val < l := by omega
      have hnot4 : ¬ m - l + p₂.val < m - l := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdec := hc' ⟨m - l + p₁.val, by omega⟩ ⟨m - l + p₂.val, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) heq
        have hinc : fredmanPerm m l h f ⟨m - l + p₁.val, by omega⟩ <
            fredmanPerm m l h f ⟨m - l + p₂.val, by omega⟩ := by
          refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
          simp only [gammaPart, hnot1, hnot2, hnot3, hnot4, ↓reduceDIte]
          exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; dsimp; omega)
        exact absurd (lt_trans hdec hinc) (lt_irrefl _)
      · have hdec := hc' ⟨m - l + p₂.val, by omega⟩ ⟨m - l + p₁.val, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) heq.symm
        have hinc : fredmanPerm m l h f ⟨m - l + p₂.val, by omega⟩ <
            fredmanPerm m l h f ⟨m - l + p₁.val, by omega⟩ := by
          refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
          simp only [gammaPart, hnot1, hnot2, hnot3, hnot4, ↓reduceDIte]
          exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hgt; dsimp; omega)
        exact absurd (lt_trans hdec hinc) (lt_irrefl _)
    have hsuf_surj : Function.Surjective sufMap := (Finite.injective_iff_bijective.mp hsuf_inj).2
    have hc'_suf : ∀ (p : ℕ) (hp : p < l), c' ⟨m - l + p, by omega⟩ = ⟨p, hp⟩ := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        intro hp
        obtain ⟨r, hr⟩ := hsuf_surj ⟨p, hp⟩
        have hnot1 : ¬ m - l + r.val < l := by omega
        have hnot2 : ¬ m - l + r.val < m - l := by omega
        have hdec := hc' ⟨p, by omega⟩ ⟨m - l + r.val, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) ((hc'_pref ⟨p, hp⟩).trans hr.symm)
        have hr_le : r.val ≤ p := by
          by_contra hgt
          have hinc : fredmanPerm m l h f ⟨p, by omega⟩ <
              fredmanPerm m l h f ⟨m - l + r.val, by omega⟩ := by
            refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
            simp only [gammaPart, hp, hnot1, hnot2, ↓reduceDIte]
            exact Fin.lt_def.mpr (by dsimp; omega)
          exact absurd (lt_trans hdec hinc) (lt_irrefl _)
        have hr_ge : p ≤ r.val := by
          by_contra hlt
          have hprev := ih r.val (by omega) r.isLt
          have h1 : sufMap r = ⟨r.val, r.isLt⟩ := hprev
          rw [hr] at h1
          have := congrArg Fin.val h1; dsimp at this; omega
        have hreq : r = ⟨p, hp⟩ := Fin.ext (by dsimp only; omega)
        rw [hreq] at hr; exact hr
    -- Step C: `c' i = gammaPart m l h f i` for every `i : Fin m`.
    have hc'_eq : ∀ i : Fin m, c' i = gammaPart m l h f i := by
      intro i
      by_cases h1 : i.val < l
      · simp only [gammaPart, h1, ↓reduceDIte]
        simpa using hc'_pref ⟨i.val, h1⟩
      · by_cases h2 : i.val < m - l
        · let q := c' i
          let p := gammaPart m l h f i
          have hdec1 := hc' ⟨q.val, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega))
            (hc'_pref q)
          have hp_le_q : p.val ≤ q.val := by
            by_contra hgt
            have hinc : fredmanPerm m l h f ⟨q.val, by omega⟩ < fredmanPerm m l h f i := by
              refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
              have hgq : gammaPart m l h f ⟨q.val, by omega⟩ = q := by
                simp only [gammaPart, q.isLt, ↓reduceDIte]
              rw [hgq]
              exact Fin.lt_def.mpr (by change q.val < p.val; omega)
            exact absurd (lt_trans hdec1 hinc) (lt_irrefl _)
          have hdec2 := hc' i ⟨m - l + q.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
            (hc'_suf q.val q.isLt).symm
          have hq_le_p : q.val ≤ p.val := by
            by_contra hgt
            have hnot1 : ¬ m - l + q.val < l := by omega
            have hnot2 : ¬ m - l + q.val < m - l := by omega
            have hinc : fredmanPerm m l h f i <
                fredmanPerm m l h f ⟨m - l + q.val, by omega⟩ := by
              refine (fredmanPerm_lt_iff h f _ _).mpr (Or.inl ?_)
              have hgq : gammaPart m l h f ⟨m - l + q.val, by omega⟩ = q := by
                simp only [gammaPart, hnot1, hnot2, ↓reduceDIte]
                exact Fin.ext (by dsimp; omega)
              rw [hgq]
              exact Fin.lt_def.mpr (by change p.val < q.val; omega)
            exact absurd (lt_trans hdec2 hinc) (lt_irrefl _)
          exact Fin.ext (by omega)
        · simp only [gammaPart, h1, h2, ↓reduceDIte]
          have hsub : m - l + (i.val - (m - l)) = i.val := by omega
          simpa [hsub] using hc'_suf (i.val - (m - l)) (by omega)
    intro i j
    rw [← hc'_eq i, ← hc'_eq j]
    exact ⟨fun heq => congrArg σ.symm heq, fun heq => σ.symm.injective heq⟩
  · intro f₁ f₂ hsame
    funext t
    let i : Fin m := ⟨l + t.val, by omega⟩
    let p : Fin l := f₁ t
    have hgp1 : gammaPart m l h f₁ i = p := by
      have h1 : ¬ l + t.val < l := by omega
      have h2 : l + t.val < m - l := by omega
      simp only [gammaPart, i, h1, h2, ↓reduceDIte, p]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hgp2 : gammaPart m l h f₂ i = f₂ t := by
      have h1 : ¬ l + t.val < l := by omega
      have h2 : l + t.val < m - l := by omega
      simp only [gammaPart, i, h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hpref1 : gammaPart m l h f₁ ⟨p.val, by omega⟩ = p := by
      simp [gammaPart, p.isLt]
    have hpref2 : gammaPart m l h f₂ ⟨p.val, by omega⟩ = p := by
      simp [gammaPart, p.isLt]
    have hiff := hsame i ⟨p.val, by omega⟩
    rw [hgp1, hpref1, hgp2, hpref2] at hiff
    exact (hiff.mp rfl).symm

end FredmanGamma

section BlockFamilyU

/-- Block size `3 * k - 3` in the family `U(n, k)`. -/
abbrev uBlockSize (k : ℕ) : ℕ := 3 * k - 3

/-- Number of full blocks `n / (3 * k - 3)` in `U(n, k)`. -/
abbrev uNumBlocks (n k : ℕ) : ℕ := n / (3 * k - 3)

/-- Tail length `n % (3 * k - 3)` appended after the full blocks of `U(n, k)`. -/
abbrev uTailLen (n k : ℕ) : ℕ := n - (n / (3 * k - 3)) * (3 * k - 3)

/-- Target LIS and `k`-rollercoaster length `D = k * (n / (3k - 3)) + (n % (3k - 3))` on `U`. -/
abbrev uTargetLIS (n k : ℕ) : ℕ :=
  (n / (3 * k - 3)) * k + (n - (n / (3 * k - 3)) * (3 * k - 3))

/-- Parameter space of the family `U(n, k)` (`main.tex:894-906`): `q = n / (3k - 3)` independent
choices of Fredman middle assignments in `Fin (k - 3) → Fin k`. -/
abbrev UParam (n k : ℕ) : Type := Fin (uNumBlocks n k) → Fin (k - 3) → Fin k

/-- Canonical decreasing-subsequence partition of `uPerm` into `uTargetLIS n k` parts:
`k` parts per block (via `gammaPart`) and `1` singleton part per tail element. -/
def uPart {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i : Fin n) : Fin (uTargetLIS n k) :=
  if hblk : i.val < uNumBlocks n k * uBlockSize k then
    let b := i.val / uBlockSize k
    let off := i.val % uBlockSize k
    have hBpos : 0 < uBlockSize k := by dsimp [uBlockSize]; omega
    have hb_lt : b < uNumBlocks n k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hblk)
    have hoff_lt : off < uBlockSize k := Nat.mod_lt i.val hBpos
    have h2k : 2 * k ≤ uBlockSize k := by dsimp [uBlockSize]; omega
    let gp := gammaPart (uBlockSize k) k h2k
      (fun t => u ⟨b, hb_lt⟩ ⟨t.val, by have ht := t.isLt; dsimp only [uBlockSize] at ht; omega⟩)
      ⟨off, hoff_lt⟩
    ⟨b * k + gp.val, by
      have hgp := gp.isLt
      have hbk : (b + 1) * k ≤ uNumBlocks n k * k := Nat.mul_le_mul_right k (by omega)
      have hbk_eq : (b + 1) * k = b * k + k := by ring
      change b * k + gp.val < uNumBlocks n k * k + (n - uNumBlocks n k * uBlockSize k)
      omega⟩
  else
    ⟨uNumBlocks n k * k + (i.val - uNumBlocks n k * uBlockSize k), by
      have := i.isLt
      change uNumBlocks n k * k + (i.val - uNumBlocks n k * uBlockSize k) <
        uNumBlocks n k * k + (n - uNumBlocks n k * uBlockSize k)
      omega⟩

private def uCode {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i : Fin n) : ℕ :=
  if hblk : i.val < uNumBlocks n k * uBlockSize k then
    let b := i.val / uBlockSize k
    let off := i.val % uBlockSize k
    have hBpos : 0 < uBlockSize k := by dsimp [uBlockSize]; omega
    have hb_lt : b < uNumBlocks n k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hblk)
    have hoff_lt : off < uBlockSize k := Nat.mod_lt i.val hBpos
    have h2k : 2 * k ≤ uBlockSize k := by dsimp [uBlockSize]; omega
    b * (k * uBlockSize k) +
      gammaCode (uBlockSize k) k h2k
        (fun t => u ⟨b, hb_lt⟩ ⟨t.val, by have ht := t.isLt; dsimp only [uBlockSize] at ht; omega⟩)
        ⟨off, hoff_lt⟩
  else
    uNumBlocks n k * (k * uBlockSize k) + (i.val - uNumBlocks n k * uBlockSize k)

private theorem uCode_of_lt {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i : Fin n)
    (hi : i.val < uNumBlocks n k * uBlockSize k) :
    have hBpos : 0 < uBlockSize k := by dsimp [uBlockSize]; omega
    have hbi : i.val / uBlockSize k < uNumBlocks n k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have h2k : 2 * k ≤ uBlockSize k := by dsimp [uBlockSize]; omega
    uCode hk u i = (i.val / uBlockSize k) * (k * uBlockSize k) +
      gammaCode (uBlockSize k) k h2k
        (fun t => u ⟨i.val / uBlockSize k, hbi⟩
          ⟨t.val, by have ht := t.isLt; dsimp only [uBlockSize] at ht; omega⟩)
        ⟨i.val % uBlockSize k, Nat.mod_lt _ hBpos⟩ := by
  unfold uCode; simp only [hi, ↓reduceDIte]

private theorem uCode_of_ge {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i : Fin n)
    (hi : ¬ i.val < uNumBlocks n k * uBlockSize k) :
    uCode hk u i =
      uNumBlocks n k * (k * uBlockSize k) + (i.val - uNumBlocks n k * uBlockSize k) := by
  unfold uCode; simp only [hi, ↓reduceDIte]

private theorem uPart_val_of_lt {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i : Fin n)
    (hi : i.val < uNumBlocks n k * uBlockSize k) :
    have hBpos : 0 < uBlockSize k := by dsimp [uBlockSize]; omega
    have hbi : i.val / uBlockSize k < uNumBlocks n k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have h2k : 2 * k ≤ uBlockSize k := by dsimp [uBlockSize]; omega
    (uPart hk u i).val = (i.val / uBlockSize k) * k +
      (gammaPart (uBlockSize k) k h2k
        (fun t => u ⟨i.val / uBlockSize k, hbi⟩
          ⟨t.val, by have ht := t.isLt; dsimp only [uBlockSize] at ht; omega⟩)
        ⟨i.val % uBlockSize k, Nat.mod_lt _ hBpos⟩).val := by
  unfold uPart; simp only [hi, ↓reduceDIte]

private theorem uPart_val_of_ge {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i : Fin n)
    (hi : ¬ i.val < uNumBlocks n k * uBlockSize k) :
    (uPart hk u i).val = uNumBlocks n k * k + (i.val - uNumBlocks n k * uBlockSize k) := by
  unfold uPart; simp only [hi, ↓reduceDIte]

private theorem uBlockSize_props {k : ℕ} (hk : 4 ≤ k) :
    uBlockSize k = 3 * k - 3 ∧ 0 < uBlockSize k ∧ 2 * k ≤ uBlockSize k :=
  ⟨rfl, by unfold uBlockSize; omega, by unfold uBlockSize; omega⟩

/-- For `4 ≤ k` and `3 * k ≤ n`, the target LIS length `uTargetLIS n k` is at least `k`. -/
theorem le_uTargetLIS {n k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n) : k ≤ uTargetLIS n k := by
  have hq_pos : 1 ≤ uNumBlocks n k := Nat.div_pos (by omega) (by omega)
  have hmul : k ≤ uNumBlocks n k * k := Nat.le_mul_of_pos_left k hq_pos
  unfold uNumBlocks at hmul
  unfold uTargetLIS
  omega

private theorem uCode_injective {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) :
    Function.Injective (uCode hk u) := by
  intro i j heq
  set B := uBlockSize k
  set q := uNumBlocks n k
  obtain ⟨hB_eq, hBpos, h2k⟩ := uBlockSize_props hk
  by_cases hi : i.val < q * B <;> by_cases hj : j.val < q * B
  · rw [uCode_of_lt hk u i hi, uCode_of_lt hk u j hj] at heq
    have hbi : i.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hbj : j.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have hgi := gammaCode_lt_mul h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
      ⟨i.val % B, Nat.mod_lt _ hBpos⟩
    have hgj := gammaCode_lt_mul h2k (fun t => u ⟨j.val / B, hbj⟩ ⟨t.val, by omega⟩)
      ⟨j.val % B, Nat.mod_lt _ hBpos⟩
    have hb_eq : i.val / B = j.val / B := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hge_eq :
        gammaCode B k h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
          ⟨i.val % B, Nat.mod_lt _ hBpos⟩ =
        gammaCode B k h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
          ⟨j.val % B, Nat.mod_lt _ hBpos⟩ := by
      have hbf : (⟨j.val / B, hbj⟩ : Fin q) = ⟨i.val / B, hbi⟩ := Fin.ext hb_eq.symm
      have hmul_eq : (i.val / uBlockSize k) * (k * uBlockSize k) =
          (j.val / uBlockSize k) * (k * uBlockSize k) :=
        congrArg (· * (k * uBlockSize k)) hb_eq
      rw [hbf, ← hmul_eq] at heq
      exact Nat.add_left_cancel heq
    have hoff_eq : i.val % B = j.val % B :=
      congrArg Fin.val (gammaCode_injective h2k _ hge_eq)
    have hdiv_i := Nat.div_add_mod i.val B
    have hdiv_j := Nat.div_add_mod j.val B
    exact Fin.ext (by rw [← hdiv_i, ← hdiv_j, hb_eq, hoff_eq])
  · rw [uCode_of_lt hk u i hi, uCode_of_ge hk u j hj] at heq
    change (i.val / B) * (k * B) + _ = q * (k * B) + (j.val - q * B) at heq
    have hbi : i.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hgi := gammaCode_lt_mul h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
      ⟨i.val % B, Nat.mod_lt _ hBpos⟩
    nlinarith
  · rw [uCode_of_ge hk u i hi, uCode_of_lt hk u j hj] at heq
    change q * (k * B) + (i.val - q * B) = (j.val / B) * (k * B) + _ at heq
    have hbj : j.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have hgj := gammaCode_lt_mul h2k (fun t => u ⟨j.val / B, hbj⟩ ⟨t.val, by omega⟩)
      ⟨j.val % B, Nat.mod_lt _ hBpos⟩
    nlinarith
  · rw [uCode_of_ge hk u i hi, uCode_of_ge hk u j hj] at heq
    change q * (k * B) + (i.val - q * B) = q * (k * B) + (j.val - q * B) at heq
    exact Fin.ext (by omega)

/-- The permutation in `U(n, k)` determined by `u : UParam n k` (`main.tex:896-906`). -/
noncomputable def uPerm {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) : Equiv.Perm (Fin n) :=
  rankPerm (uCode hk u) (uCode_injective hk u)

private theorem uPerm_lt_iff {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) (i j : Fin n) :
    uPerm hk u i < uPerm hk u j ↔ uCode hk u i < uCode hk u j :=
  rankPerm_lt_iff (uCode_injective hk u) i j

/-- Cross-block and tail monotonicity of `uPerm`: if `i < j` and `uPerm hk u j < uPerm hk u i`,
then `i` and `j` lie in the SAME full block `b < q`. -/
private theorem uPerm_same_block_of_inv {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) {i j : Fin n}
    (hij : i < j) (hinv : uPerm hk u j < uPerm hk u i) :
    i.val < uNumBlocks n k * uBlockSize k ∧
    j.val < uNumBlocks n k * uBlockSize k ∧
    i.val / uBlockSize k = j.val / uBlockSize k := by
  rw [uPerm_lt_iff] at hinv
  set B := uBlockSize k
  set q := uNumBlocks n k
  obtain ⟨hB_eq, hBpos, h2k⟩ := uBlockSize_props hk
  have hijv : i.val < j.val := Fin.lt_def.mp hij
  by_cases hi : i.val < q * B <;> by_cases hj : j.val < q * B
  · rw [uCode_of_lt hk u i hi, uCode_of_lt hk u j hj] at hinv
    have hbi : i.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hbj : j.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have hgi := gammaCode_lt_mul h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
      ⟨i.val % B, Nat.mod_lt _ hBpos⟩
    have hgj := gammaCode_lt_mul h2k (fun t => u ⟨j.val / B, hbj⟩ ⟨t.val, by omega⟩)
      ⟨j.val % B, Nat.mod_lt _ hBpos⟩
    have hle : i.val / B ≤ j.val / B := Nat.div_le_div_right (le_of_lt hijv)
    refine ⟨hi, hj, ?_⟩
    by_contra hne
    have hlt : i.val / B < j.val / B := lt_of_le_of_ne hle hne
    nlinarith
  · rw [uCode_of_lt hk u i hi, uCode_of_ge hk u j hj] at hinv
    change q * (k * B) + (j.val - q * B) < (i.val / B) * (k * B) + _ at hinv
    have hbi : i.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hgi := gammaCode_lt_mul h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
      ⟨i.val % B, Nat.mod_lt _ hBpos⟩
    nlinarith
  · omega
  · rw [uCode_of_ge hk u i hi, uCode_of_ge hk u j hj] at hinv
    change q * (k * B) + (j.val - q * B) < q * (k * B) + (i.val - q * B) at hinv
    omega

private theorem uCode_block_lt_of_div_lt {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k)
    {i j : Fin n} (hi : i.val < uNumBlocks n k * uBlockSize k)
    (hj : j.val < uNumBlocks n k * uBlockSize k)
    (hdiv : i.val / uBlockSize k < j.val / uBlockSize k) :
    uCode hk u i < uCode hk u j := by
  rw [uCode_of_lt hk u i hi, uCode_of_lt hk u j hj]
  have hBpos : 0 < uBlockSize k := by unfold uBlockSize; omega
  have h2k : 2 * k ≤ uBlockSize k := by unfold uBlockSize; omega
  have hbi : i.val / uBlockSize k < uNumBlocks n k :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have hgi := gammaCode_lt_mul h2k
    (fun t => u ⟨i.val / uBlockSize k, hbi⟩
      ⟨t.val, by have := t.isLt; unfold uBlockSize at this; omega⟩)
    ⟨i.val % uBlockSize k, Nat.mod_lt _ hBpos⟩
  nlinarith

private theorem uCode_block_lt_tail {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k)
    {i j : Fin n} (hi : i.val < uNumBlocks n k * uBlockSize k)
    (hj : ¬ j.val < uNumBlocks n k * uBlockSize k) :
    uCode hk u i < uCode hk u j := by
  rw [uCode_of_lt hk u i hi, uCode_of_ge hk u j hj]
  have hBpos : 0 < uBlockSize k := by unfold uBlockSize; omega
  have h2k : 2 * k ≤ uBlockSize k := by unfold uBlockSize; omega
  have hbi : i.val / uBlockSize k < uNumBlocks n k :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have hgi := gammaCode_lt_mul h2k
    (fun t => u ⟨i.val / uBlockSize k, hbi⟩
      ⟨t.val, by have := t.isLt; unfold uBlockSize at this; omega⟩)
    ⟨i.val % uBlockSize k, Nat.mod_lt _ hBpos⟩
  nlinarith

private theorem uCode_tail_lt {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k)
    {i j : Fin n} (hi : ¬ i.val < uNumBlocks n k * uBlockSize k)
    (hj : ¬ j.val < uNumBlocks n k * uBlockSize k) (hij : i.val < j.val) :
    uCode hk u i < uCode hk u j := by
  rw [uCode_of_ge hk u i hi, uCode_of_ge hk u j hj]
  omega

/-- Within any full block `b < q`, `uPerm hk u` is strictly order-isomorphic to
`fredmanPerm B k _ (u b)`. -/
private theorem uPerm_block_lt_iff {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k)
    (b : Fin (uNumBlocks n k)) (x y : Fin (uBlockSize k))
    {hx : b.val * uBlockSize k + x.val < n} {hy : b.val * uBlockSize k + y.val < n} :
    uPerm hk u ⟨b.val * uBlockSize k + x.val, hx⟩ <
      uPerm hk u ⟨b.val * uBlockSize k + y.val, hy⟩ ↔
    fredmanPerm (uBlockSize k) k (by unfold uBlockSize; omega)
      (fun t => u b ⟨t.val, by have ht := t.isLt; unfold uBlockSize at ht; omega⟩) x <
    fredmanPerm (uBlockSize k) k (by unfold uBlockSize; omega)
      (fun t => u b ⟨t.val, by have ht := t.isLt; unfold uBlockSize at ht; omega⟩) y := by
  have hBpos : 0 < uBlockSize k := by unfold uBlockSize; omega
  have h2k : 2 * k ≤ uBlockSize k := by unfold uBlockSize; omega
  rw [uPerm_lt_iff, fredmanPerm, rankPerm_lt_iff]
  have hx_lt : b.val * uBlockSize k + x.val < uNumBlocks n k * uBlockSize k := by
    have h1 : (b.val + 1) * uBlockSize k ≤ uNumBlocks n k * uBlockSize k :=
      Nat.mul_le_mul_right (uBlockSize k) b.isLt
    nlinarith [x.isLt]
  have hy_lt : b.val * uBlockSize k + y.val < uNumBlocks n k * uBlockSize k := by
    have h1 : (b.val + 1) * uBlockSize k ≤ uNumBlocks n k * uBlockSize k :=
      Nat.mul_le_mul_right (uBlockSize k) b.isLt
    nlinarith [y.isLt]
  rw [uCode_of_lt hk u ⟨b.val * uBlockSize k + x.val, hx⟩ hx_lt,
    uCode_of_lt hk u ⟨b.val * uBlockSize k + y.val, hy⟩ hy_lt]
  have hdiv_x : (b.val * uBlockSize k + x.val) / uBlockSize k = b.val := by
    rw [mul_comm b.val (uBlockSize k), Nat.mul_add_div hBpos, Nat.div_eq_of_lt x.isLt,
      Nat.add_zero]
  have hmod_x : (b.val * uBlockSize k + x.val) % uBlockSize k = x.val := by
    rw [mul_comm b.val (uBlockSize k), Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  have hdiv_y : (b.val * uBlockSize k + y.val) / uBlockSize k = b.val := by
    rw [mul_comm b.val (uBlockSize k), Nat.mul_add_div hBpos, Nat.div_eq_of_lt y.isLt,
      Nat.add_zero]
  have hmod_y : (b.val * uBlockSize k + y.val) % uBlockSize k = y.val := by
    rw [mul_comm b.val (uBlockSize k), Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
  have hfx : (⟨(b.val * uBlockSize k + x.val) % uBlockSize k, Nat.mod_lt _ hBpos⟩ :
      Fin (uBlockSize k)) = x := Fin.ext hmod_x
  have hfy : (⟨(b.val * uBlockSize k + y.val) % uBlockSize k, Nat.mod_lt _ hBpos⟩ :
      Fin (uBlockSize k)) = y := Fin.ext hmod_y
  dsimp only
  simp only [hdiv_x, hdiv_y, hfx, hfy, Fin.eta, Nat.add_lt_add_iff_left]

/-- `uPart hk u` is a valid decreasing partition of `uPerm hk u` into `uTargetLIS n k` parts. -/
theorem uPart_isDecPartition {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) :
    IsDecPartition (uPerm hk u) (uTargetLIS n k) (uPart hk u) := by
  intro i j hij heq
  set B := uBlockSize k
  set q := uNumBlocks n k
  obtain ⟨hB_eq, hBpos, h2k⟩ := uBlockSize_props hk
  have hv := congrArg Fin.val heq
  by_cases hi : i.val < q * B <;> by_cases hj : j.val < q * B
  · rw [uPart_val_of_lt hk u i hi, uPart_val_of_lt hk u j hj] at hv
    have hbi : i.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hbj : j.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have hgp_i := (gammaPart B k h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
      ⟨i.val % B, Nat.mod_lt _ hBpos⟩).isLt
    have hgp_j := (gammaPart B k h2k (fun t => u ⟨j.val / B, hbj⟩ ⟨t.val, by omega⟩)
      ⟨j.val % B, Nat.mod_lt _ hBpos⟩).isLt
    have hb_eq : i.val / B = j.val / B := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hoff_lt : i.val % B < j.val % B := by
      have h1 := Nat.div_add_mod i.val B; have h2 := Nat.div_add_mod j.val B
      rw [hb_eq] at h1
      have := Fin.lt_def.mp hij; omega
    have hbf : (⟨j.val / B, hbj⟩ : Fin q) = ⟨i.val / B, hbi⟩ := Fin.ext hb_eq.symm
    have hgp_eq :
        gammaPart B k h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
          ⟨i.val % B, Nat.mod_lt _ hBpos⟩ =
        gammaPart B k h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
          ⟨j.val % B, Nat.mod_lt _ hBpos⟩ := by
      have hmul_eq : (i.val / uBlockSize k) * k = (j.val / uBlockSize k) * k :=
        congrArg (· * k) hb_eq
      rw [hbf, ← hmul_eq] at hv
      exact Fin.ext (Nat.add_left_cancel hv)
    have hi_n : (i.val / B) * B + i.val % B < n := by
      have := Nat.div_add_mod i.val B; rw [mul_comm]; omega
    have hj_n : (i.val / B) * B + j.val % B < n := by
      have := Nat.div_add_mod j.val B; rw [hb_eq, mul_comm]; omega
    have hi_eq : (⟨(i.val / B) * uBlockSize k + i.val % B, hi_n⟩ : Fin n) = i :=
      Fin.ext (by dsimp [B]; rw [mul_comm, Nat.div_add_mod])
    have hj_eq : (⟨(i.val / B) * uBlockSize k + j.val % B, hj_n⟩ : Fin n) = j :=
      Fin.ext (by dsimp [B]; rw [hb_eq, mul_comm, Nat.div_add_mod])
    have hlt_perm :=
      (uPerm_block_lt_iff hk u ⟨i.val / B, hbi⟩
        ⟨j.val % B, Nat.mod_lt _ hBpos⟩ ⟨i.val % B, Nat.mod_lt _ hBpos⟩
        (hx := hj_n) (hy := hi_n)).mpr
        ((fredmanPerm_lt_iff h2k _ _ _).mpr (Or.inr ⟨hgp_eq.symm, Fin.lt_def.mpr hoff_lt⟩))
    rw [hi_eq, hj_eq] at hlt_perm
    exact hlt_perm
  · rw [uPart_val_of_lt hk u i hi, uPart_val_of_ge hk u j hj] at hv
    change (i.val / B) * k + _ = q * k + (j.val - q * B) at hv
    have hbi : i.val / B < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hgp_i := (gammaPart B k h2k (fun t => u ⟨i.val / B, hbi⟩ ⟨t.val, by omega⟩)
      ⟨i.val % B, Nat.mod_lt _ hBpos⟩).isLt
    have h1 : (i.val / B + 1) * k ≤ q * k := Nat.mul_le_mul_right k hbi
    nlinarith
  · have := Fin.lt_def.mp hij; omega
  · rw [uPart_val_of_ge hk u i hi, uPart_val_of_ge hk u j hj] at hv
    change q * k + (i.val - q * B) = q * k + (j.val - q * B) at hv
    have := Fin.lt_def.mp hij; omega

/-- Every permutation in `U(n, k)` has `ldsLength < k` (`main.tex:902-903`). -/
theorem uPerm_ldsLength_lt {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) :
    ldsLength (uPerm hk u) < k := by
  obtain ⟨idx, hdec, hlen⟩ := exists_ldsLength (uPerm hk u)
  rw [← hlen]
  cases idx with
  | nil => simp; omega
  | cons a rest =>
    cases rest with
    | nil => simp; omega
    | cons b tail =>
      have hab := (List.pairwise_cons.mp (isDecSubseq_iff.mp hdec)).1 b (List.mem_cons_self ..)
      obtain ⟨ha_blk, _, hab_div⟩ := uPerm_same_block_of_inv hk u hab.1 hab.2
      set B := 3 * k - 3
      set q := n / B
      have hBpos : 0 < B := by omega
      have h2k : 2 * k ≤ B := by omega
      let blk : Fin q := ⟨a.val / B, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha_blk)⟩
      have hall_blk : ∀ x ∈ a :: b :: tail, x.val < q * B ∧ x.val / B = blk.val := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ha_blk, rfl⟩
        · have hax := (List.pairwise_cons.mp (isDecSubseq_iff.mp hdec)).1 x hx'
          obtain ⟨_, hx_blk, hdiv⟩ := uPerm_same_block_of_inv hk u hax.1 hax.2
          exact ⟨hx_blk, hdiv.symm⟩
      let idxB : List (Fin B) := (a :: b :: tail).map fun x => ⟨x.val % B, Nat.mod_lt _ hBpos⟩
      have hdecB : IsDecSubseq (fredmanPerm B k h2k (fun t => u blk ⟨t.val, by omega⟩)) idxB := by
        rw [isDecSubseq_iff, List.pairwise_iff_getElem]
        intro p₁ p₂ hp₁ hp₂ hpq
        simp only [idxB, List.length_map] at hp₁ hp₂
        simp only [idxB, List.getElem_map]
        have h1 := (List.pairwise_iff_getElem.mp (isDecSubseq_iff.mp hdec)) p₁ p₂ hp₁ hp₂ hpq
        have hb1 := hall_blk _ (List.getElem_mem hp₁)
        have hb2 := hall_blk _ (List.getElem_mem hp₂)
        have hoff_lt : ((a :: b :: tail)[p₁]'hp₁).val % B < ((a :: b :: tail)[p₂]'hp₂).val % B := by
          have hd1 := Nat.div_add_mod ((a :: b :: tail)[p₁]'hp₁).val B
          have hd2 := Nat.div_add_mod ((a :: b :: tail)[p₂]'hp₂).val B
          rw [hb1.2] at hd1; rw [hb2.2] at hd2
          have := Fin.lt_def.mp h1.1; omega
        refine ⟨Fin.lt_def.mpr hoff_lt, ?_⟩
        have heq1 : (⟨blk.val * B + ((a :: b :: tail)[p₁]'hp₁).val % B, by
            have := Nat.div_add_mod ((a :: b :: tail)[p₁]'hp₁).val B
            have := ((a :: b :: tail)[p₁]'hp₁).isLt
            rw [← hb1.2, mul_comm]; omega⟩ : Fin n) = (a :: b :: tail)[p₁]'hp₁ :=
          Fin.ext (by dsimp; rw [← hb1.2, mul_comm, Nat.div_add_mod])
        have heq2 : (⟨blk.val * B + ((a :: b :: tail)[p₂]'hp₂).val % B, by
            have := Nat.div_add_mod ((a :: b :: tail)[p₂]'hp₂).val B
            have := ((a :: b :: tail)[p₂]'hp₂).isLt
            rw [← hb2.2, mul_comm]; omega⟩ : Fin n) = (a :: b :: tail)[p₂]'hp₂ :=
          Fin.ext (by dsimp; rw [← hb2.2, mul_comm, Nat.div_add_mod])
        have hlt := h1.2
        rw [← heq1, ← heq2] at hlt
        exact (uPerm_block_lt_iff hk u blk _ _).mp hlt
      have hle_lds := length_le_ldsLength hdecB
      have hbound := fredmanPerm_ldsLength_le h2k (fun t => u blk ⟨t.val, by omega⟩)
      simp only [idxB, List.length_map] at hle_lds
      have hB_eq : B - 2 * k + 2 = k - 1 := by omega
      omega

/-- Every permutation in `U(n, k)` has `lisLength = uTargetLIS n k` (`main.tex:903-905`). -/
theorem uPerm_lisLength {n k : ℕ} (hk : 4 ≤ k) (u : UParam n k) :
    lisLength (uPerm hk u) = uTargetLIS n k := by
  apply le_antisymm (lisLength_le_of_isDecPartition (uPart_isDecPartition hk u))
  set B := uBlockSize k
  set q := uNumBlocks n k
  obtain ⟨hB_eq, hBpos, h2k⟩ := uBlockSize_props hk
  have hmul_le : q * B ≤ n := Nat.div_mul_le_self n B
  -- Build increasing subsequence: `k`-prefix of each of the `q` blocks + all tail elements.
  let blkIdx : List (Fin n) :=
    (List.finRange (q * k)).map fun t =>
      ⟨(t.val / k) * B + (t.val % k), by
        have hbk : t.val / k < q := Nat.div_lt_of_lt_mul (mul_comm q k ▸ t.isLt)
        have hmk : t.val % k < k := Nat.mod_lt t.val (by omega)
        have h1 : (t.val / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hbk
        nlinarith⟩
  let tailIdx : List (Fin n) :=
    (List.finRange (n - q * B)).map fun t => ⟨q * B + t.val, by omega⟩
  let fullIdx : List (Fin n) := blkIdx ++ tailIdx
  have hlen : fullIdx.length = uTargetLIS n k := by
    simp [fullIdx, blkIdx, tailIdx, uTargetLIS, q, B]
  calc uTargetLIS n k = fullIdx.length := hlen.symm
    _ ≤ lisLength (uPerm hk u) := by
      apply length_le_lisLength
      rw [isIncSubseq_iff, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [blkIdx, List.length_map, List.length_finRange] at ha hb
        simp only [blkIdx, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hba : a / k < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
        have hbb : b / k < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)
        have hma : a % k < k := Nat.mod_lt a (by omega)
        have hmb : b % k < k := Nat.mod_lt b (by omega)
        have hdiv_le : a / k ≤ b / k := Nat.div_le_div_right (le_of_lt hab)
        by_cases hbeq : a / k = b / k
        · have hm_lt : a % k < b % k := by
            have h1 := Nat.div_add_mod a k; have h2 := Nat.div_add_mod b k
            rw [hbeq] at h1; omega
          refine ⟨Fin.lt_def.mpr (by dsimp; rw [hbeq]; omega), ?_⟩
          have hx_n : (a / k) * B + a % k < n := by
            have h1 : (a / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hba; nlinarith
          have hy_n : (a / k) * B + b % k < n := by
            have h1 : (a / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hba; nlinarith
          have hlt_blk :=
            (uPerm_block_lt_iff hk u ⟨a / k, hba⟩
              (⟨a % k, by omega⟩ : Fin B) (⟨b % k, by omega⟩ : Fin B)
              (hx := hx_n) (hy := hy_n)).mpr <| by
              refine (fredmanPerm_lt_iff h2k _ _ _).mpr (Or.inl ?_)
              simp only [gammaPart, hma, hmb, ↓reduceDIte]
              exact Fin.lt_def.mpr hm_lt
          have hcast2 :
              (⟨(b / k) * B + b % k, by
                have h1 : (b / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hbb; nlinarith⟩ :
                Fin n) = ⟨(a / k) * B + b % k, hy_n⟩ :=
            Fin.ext (by dsimp; rw [hbeq])
          simpa only [hcast2] using hlt_blk
        · have hblt : a / k < b / k := lt_of_le_of_ne hdiv_le hbeq
          refine ⟨Fin.lt_def.mpr (by
            dsimp only
            have hstep : (a / k + 1) * B ≤ (b / k) * B := Nat.mul_le_mul_right B hblt
            rw [Nat.add_mul, one_mul] at hstep
            omega), ?_⟩
          rw [uPerm_lt_iff]
          have ha_blk : (a / k) * B + a % k < q * B := by
            have h1 : (a / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hba; nlinarith
          have hb_blk : (b / k) * B + b % k < q * B := by
            have h1 : (b / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hbb; nlinarith
          have hd1 : ((a / k) * B + a % k) / B = a / k := by
            rw [mul_comm (a / k) B, Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt (a := a % k) (b := B) (by omega), Nat.add_zero]
          have hd2 : ((b / k) * B + b % k) / B = b / k := by
            rw [mul_comm (b / k) B, Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt (a := b % k) (b := B) (by omega), Nat.add_zero]
          exact uCode_block_lt_of_div_lt hk u ha_blk hb_blk
            (by dsimp only; rw [hd1, hd2]; exact hblt)
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [tailIdx, List.length_map, List.length_finRange] at ha hb
        simp only [tailIdx, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        rw [uPerm_lt_iff]
        exact uCode_tail_lt hk u
          (by change ¬ q * B + a < q * B; omega)
          (by change ¬ q * B + b < q * B; omega)
          (by dsimp only; omega)
      · intro i hi j hj
        simp only [blkIdx, List.mem_map, List.mem_finRange, true_and] at hi
        simp only [tailIdx, List.mem_map, List.mem_finRange, true_and] at hj
        obtain ⟨t₁, rfl⟩ := hi
        obtain ⟨t₂, rfl⟩ := hj
        have hba : t₁.val / k < q := Nat.div_lt_of_lt_mul (mul_comm q k ▸ t₁.isLt)
        have hma : t₁.val % k < k := Nat.mod_lt t₁.val (by omega)
        have ha_blk : (t₁.val / k) * B + t₁.val % k < q * B := by
          have h1 : (t₁.val / k + 1) * B ≤ q * B := Nat.mul_le_mul_right B hba; nlinarith
        refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        rw [uPerm_lt_iff]
        exact uCode_block_lt_tail hk u ha_blk (by change ¬ q * B + t₂.val < q * B; omega)

/-- For any `S` with `ldsLength S < k`, every `k`-rollercoaster in `S` is a single increasing
subsequence (or empty), so `maxKRollercoasterLength k S ≤ lisLength S`. -/
theorem maxKRollercoasterLength_le_lisLength_of_lds_lt {α : Type*} [LinearOrder α]
    {n k : ℕ} {S : Fin n → α} (hS : Function.Injective S) (hlds : ldsLength S < k) :
    maxKRollercoasterLength k S ≤ lisLength S := by
  obtain ⟨idx, hrc, hlen⟩ := exists_maxKRollercoaster k S
  rw [← hlen]
  have hrc' := isKRollercoasterSubseq_iff.mp hrc
  have hinc : IsIncSubseq S idx := by
    rw [isIncSubseq_iff, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hlt_idx := (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hrc'.1)) a b ha hb hab
    refine ⟨hlt_idx, ?_⟩
    -- Prove `S idx[a] < S idx[b]` by proving every adjacent step `S idx[t] < S idx[t + 1]`.
    have hadj_inc : ∀ t (ht : t + 1 < idx.length), S (idx[t]'(by omega)) < S (idx[t + 1]'ht) := by
      intro t ht
      by_contra hnot
      have hne : S (idx[t]'(by omega)) ≠ S (idx[t + 1]'ht) := fun h =>
        ne_of_lt ((List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hrc'.1)) t (t + 1)
          (by omega) ht (by omega)) (hS h)
      have hgt : S (idx[t + 1]'ht) < S (idx[t]'(by omega)) :=
        lt_of_le_of_ne (not_lt.mp hnot) hne.symm
      have hadj := hrc'.1.adjDistinct_map hS
      obtain ⟨p, q, hp, hq, hcr⟩ :=
        exists_isConstRun_containing (bs := dirs (idx.map S)) (t := t) (by simp; omega)
      have hdir_t : (dirs (idx.map S))[t]'(by simp; omega) = false := by
        rw [getElem_dirs, decide_eq_false_iff_not]
        simp only [List.getElem_map, not_lt]
        exact le_of_lt hgt
      have hrun : IsRun (idx.map S) p (q + 1) :=
        (isRun_iff_isConstRun_dirs hadj (by simp; omega)).mpr ⟨by omega, by simpa using hcr⟩
      have hk_run : k ≤ (q + 1) - p + 1 := hrc'.2.run_len_ge hrun
      have hdec_slice : IsDecSlice (idx.map S) p (q + 1) := by
        rw [isDecSlice_iff_adj]
        refine ⟨by omega, by have := hcr.isConstSlice.lt_length; simp at this ⊢; omega,
          fun r hr hpr hrq => ?_⟩
        have h1 := hcr.isConstSlice.getElem_eq (t := r) (by simp at hr ⊢; omega) hpr (by omega)
        have h2 := hcr.isConstSlice.getElem_eq (t := t) (by simp; omega) hp hq
        have hfalse : (dirs (idx.map S))[r]'(by simp at hr ⊢; omega) = false :=
          h1.trans (h2.symm.trans hdir_t)
        rw [getElem_dirs, decide_eq_false_iff_not] at hfalse
        have hne' : (idx.map S)[r]'(by omega) ≠ (idx.map S)[r + 1]'hr :=
          adjDistinct_iff.mp hadj r hr
        exact lt_of_le_of_ne (not_lt.mp hfalse) hne'.symm
      let sub := (idx.drop p).take ((q + 1) - p + 1)
      have hq_lt : q + 1 < idx.length := by
        have := hcr.isConstSlice.lt_length; simp at this; omega
      have hsub_len : sub.length = (q + 1) - p + 1 := by
        simp [sub]; omega
      have hsub_dec : IsDecSubseq S sub := by
        rw [isDecSubseq_iff, List.pairwise_iff_getElem]
        intro u v hu hv huv
        rw [hsub_len] at hu hv
        simp only [sub, List.getElem_take, List.getElem_drop]
        have h1 := (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hrc'.1)) (p + u) (p + v)
          (by omega) (by omega) (by omega)
        have h2 := hdec_slice.gt_of_lt (i := p + u) (j := p + v)
          (by simp; omega) (by simp; omega) (by omega) (by omega) (by omega)
        simp only [List.getElem_map] at h2
        exact ⟨h1, h2⟩
      have hle_lds := length_le_ldsLength hsub_dec
      omega
    suffices ∀ d (hbd : a + d + 1 < idx.length), S (idx[a]'ha) < S (idx[a + d + 1]'hbd) by
      have h := this (b - a - 1) (by omega)
      have heq : a + (b - a - 1) + 1 = b := by omega
      simpa [heq] using h
    intro d
    induction d with
    | zero => intro hbd; exact hadj_inc a hbd
    | succ d ih =>
      intro hbd
      exact lt_trans (ih (by omega)) (hadj_inc (a + d + 1) hbd)
  exact length_le_lisLength hinc

/-- For every `4 ≤ k`, `3 * k ≤ n`, and `u : UParam n k`,
`maxKRollercoasterLength k (uPerm hk u) = uTargetLIS n k` (`main.tex:903-905`). -/
theorem uPerm_maxKRollercoasterLength {n k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n) (u : UParam n k) :
    maxKRollercoasterLength k (uPerm hk u) = uTargetLIS n k := by
  apply le_antisymm
  · exact (maxKRollercoasterLength_le_lisLength_of_lds_lt (uPerm hk u).injective
      (uPerm_ldsLength_lt hk u)).trans (uPerm_lisLength hk u).le
  · obtain ⟨idx, hinc, hlen⟩ := exists_lisLength (uPerm hk u)
    have hq_pos : 1 ≤ uNumBlocks n k := Nat.div_pos (by omega) (by omega)
    have hD_ge : k ≤ uTargetLIS n k := by
      have : k ≤ uNumBlocks n k * k := Nat.le_mul_of_pos_left k hq_pos
      dsimp only [uTargetLIS, uNumBlocks] at this ⊢
      omega
    have hrc : IsKRollercoasterSubseq k (uPerm hk u) idx :=
      isKRollercoasterSubseq_iff.mpr
        ⟨hinc.isSubseqIdx, isKRollercoaster_of_strictInc hinc.pairwise_lt_map
          (by rw [List.length_map, hlen, uPerm_lisLength hk u]; exact hD_ge)⟩
    have hle := length_le_maxKRollercoasterLength hrc
    rw [hlen, uPerm_lisLength hk u] at hle
    exact hle

/-- **Proposition 6** (`\label{pro:partition}`, `main.tex:908-921`):
every permutation `uPerm hk u` in `U(n, k)` admits a unique partition into `D = uTargetLIS n k`
decreasing subsequences (`SamePartition c (uPart hk u)`), and distinct parameters in `UParam n k`
have distinct unique partitions. -/
theorem prop_U_unique_partition {n k : ℕ} (hk : 4 ≤ k) :
    (∀ (u : UParam n k) (c : Fin n → Fin (uTargetLIS n k)),
      IsDecPartition (uPerm hk u) (uTargetLIS n k) c → SamePartition c (uPart hk u)) ∧
    (∀ u₁ u₂ : UParam n k, SamePartition (uPart hk u₁) (uPart hk u₂) → u₁ = u₂) := by
  set B := uBlockSize k
  set q := uNumBlocks n k
  set D := uTargetLIS n k
  have hB_eq : B = 3 * k - 3 := rfl
  have hD_eq : D = q * k + (n - q * B) := rfl
  have hBpos : 0 < B := by omega
  have h2k : 2 * k ≤ B := by omega
  have hmul_le : q * B ≤ n := Nat.div_mul_le_self n B
  constructor
  · intro u c hc
    -- No color class can mix elements from distinct blocks or include a tail element with another.
    have hsame_grp : ∀ i j : Fin n, c i = c j → i ≠ j →
        i.val < q * B ∧ j.val < q * B ∧ i.val / B = j.val / B := by
      intro i j hceq hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact uPerm_same_block_of_inv hk u hlt (hc i j hlt hceq)
      · obtain ⟨h1, h2, h3⟩ := uPerm_same_block_of_inv hk u hgt (hc j i hgt hceq.symm)
        exact ⟨h2, h1, h3.symm⟩
    -- Define the color set `C_blk b` of each block `b < q` and `C_tail` of the tail.
    classical
    let Cblk : Fin q → Finset (Fin D) := fun b =>
      (Finset.univ.filter fun i : Fin n => i.val < q * B ∧ i.val / B = b.val).image c
    let Ctail : Finset (Fin D) :=
      (Finset.univ.filter fun i : Fin n => q * B ≤ i.val).image c
    -- Each block `b` has `k` distinct colors (its `k`-prefix is increasing!).
    have hCblk_ge : ∀ b : Fin q, k ≤ (Cblk b).card := by
      intro b
      let pref : Finset (Fin n) :=
        (Finset.univ : Finset (Fin k)).image fun p =>
          ⟨b.val * B + p.val, by
            have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [p.isLt]⟩
      have hsub : pref.image c ⊆ Cblk b := by
        intro col hcol
        simp only [Finset.mem_image, pref] at hcol
        obtain ⟨i, ⟨p, _, rfl⟩, rfl⟩ := hcol
        refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [p.isLt]
        · dsimp only
          rw [mul_comm b.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hinj_c : Set.InjOn c (pref : Set (Fin n)) := by
        intro i hi j hj heq
        simp only [Finset.mem_coe, pref, Finset.mem_image, Finset.mem_univ, true_and] at hi hj
        obtain ⟨p₁, rfl⟩ := hi; obtain ⟨p₂, rfl⟩ := hj
        by_contra hne
        have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · have hdec := hc _ _ (Fin.lt_def.mpr (by dsimp; omega)) heq
          have hp1_lt : b.val * B + p₁.val < n := by
            have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt
            nlinarith [p₁.isLt]
          have hp2_lt : b.val * B + p₂.val < n := by
            have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt
            nlinarith [p₂.isLt]
          have hinc : uPerm hk u ⟨b.val * B + p₁.val, hp1_lt⟩ <
              uPerm hk u ⟨b.val * B + p₂.val, hp2_lt⟩ := by
            rw [uPerm_block_lt_iff hk u b ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩]
            refine (fredmanPerm_lt_iff h2k _ _ _).mpr (Or.inl ?_)
            simp only [gammaPart, p₁.isLt, p₂.isLt, ↓reduceDIte]; exact hlt
          exact absurd (lt_trans hdec hinc) (lt_irrefl _)
        · have hdec := hc _ _ (Fin.lt_def.mpr (by dsimp; omega)) heq.symm
          have hp1_lt : b.val * B + p₁.val < n := by
            have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt
            nlinarith [p₁.isLt]
          have hp2_lt : b.val * B + p₂.val < n := by
            have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt
            nlinarith [p₂.isLt]
          have hinc : uPerm hk u ⟨b.val * B + p₂.val, hp2_lt⟩ <
              uPerm hk u ⟨b.val * B + p₁.val, hp1_lt⟩ := by
            rw [uPerm_block_lt_iff hk u b ⟨p₂.val, by omega⟩ ⟨p₁.val, by omega⟩]
            refine (fredmanPerm_lt_iff h2k _ _ _).mpr (Or.inl ?_)
            simp only [gammaPart, p₁.isLt, p₂.isLt, ↓reduceDIte]; exact hgt
          exact absurd (lt_trans hdec hinc) (lt_irrefl _)
      have hcard_pref : pref.card = k := by
        rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
      calc k = pref.card := hcard_pref.symm
        _ = (pref.image c).card := (Finset.card_image_of_injOn hinj_c).symm
        _ ≤ (Cblk b).card := Finset.card_le_card hsub
    -- Tail uses `n - q * B` distinct colors.
    have hCtail_eq : Ctail.card = n - q * B := by
      have hinj :
          Set.InjOn c ((Finset.univ.filter fun i : Fin n => q * B ≤ i.val) : Set (Fin n)) := by
        intro i hi j hj heq
        by_contra hne
        have := (hsame_grp i j heq hne).1
        simp only [Finset.mem_coe, Finset.mem_filter] at hi; omega
      rw [Finset.card_image_of_injOn hinj]
      have hbij : (Finset.univ.filter fun i : Fin n => q * B ≤ i.val).card =
          (Finset.univ : Finset (Fin (n - q * B))).card := by
        refine Finset.card_bij
          (fun i hi => ⟨i.val - q * B, by
            simp only [Finset.mem_filter] at hi; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            simp only [Finset.mem_filter] at hi₁ hi₂
            have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
          (fun t _ => ⟨⟨q * B + t.val, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    -- All `Cblk b` and `Ctail` are pairwise disjoint!
    have hdisj_blk : Pairwise fun b₁ b₂ : Fin q => Disjoint (Cblk b₁) (Cblk b₂) := by
      intro b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro col h1 h2
      simp only [Cblk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨i, ⟨_, hbi⟩, rfl⟩ := h1
      obtain ⟨j, ⟨_, hbj⟩, hceq⟩ := h2
      have hij : i ≠ j := fun h => hne (Fin.ext (by rw [← hbi, h, hbj]))
      have := (hsame_grp j i hceq hij.symm).2.2
      exact hne (Fin.ext (by omega))
    have hdisj_tail : ∀ b : Fin q, Disjoint (Cblk b) Ctail := by
      intro b
      rw [Finset.disjoint_left]
      intro col h1 h2
      simp only [Cblk, Ctail, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      obtain ⟨i, ⟨hi, _⟩, rfl⟩ := h1
      obtain ⟨j, hj, hceq⟩ := h2
      have hij : i ≠ j := fun h => by rw [h] at hi; omega
      have := (hsame_grp j i hceq hij.symm).1
      omega
    -- Counting forces `(Cblk b).card = k` for every `b : Fin q`!
    have hsum_le : (∑ b : Fin q, (Cblk b).card) + Ctail.card ≤ D := by
      have hdisj_u : Disjoint (Finset.univ.biUnion Cblk) Ctail := by
        rw [Finset.disjoint_left]
        intro col h1 h2
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h1
        exact Finset.disjoint_left.mp (hdisj_tail b) hb h2
      have hcard_u : (Finset.univ.biUnion Cblk ∪ Ctail).card =
          (∑ b : Fin q, (Cblk b).card) + Ctail.card := by
        rw [Finset.card_union_of_disjoint hdisj_u,
          Finset.card_biUnion (fun b₁ _ b₂ _ hne => hdisj_blk hne)]
      rw [← hcard_u]
      have hle := Finset.card_le_univ (Finset.univ.biUnion Cblk ∪ Ctail)
      simpa using hle
    have hCblk_eq : ∀ b : Fin q, (Cblk b).card = k := by
      intro b
      by_contra hne
      have hgt : k + 1 ≤ (Cblk b).card := by have := hCblk_ge b; omega
      have hsum_ge : q * k + 1 ≤ ∑ x : Fin q, (Cblk x).card := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun x : Fin q => (Cblk x).card)
          (Finset.mem_univ b)
        have hrest : (q - 1) * k ≤ ∑ x ∈ Finset.univ.erase b, (Cblk x).card := by
          calc (q - 1) * k = (Finset.univ.erase b).card * k := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
                  Fintype.card_fin]
            _ = ∑ _x ∈ Finset.univ.erase b, k := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
            _ ≤ ∑ x ∈ Finset.univ.erase b, (Cblk x).card :=
                Finset.sum_le_sum fun x _ => hCblk_ge x
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (fun h0 => by have := b.isLt; omega)
        have hmul_sub : (q - 1) * k + k = q * k := by
          have : q - 1 + 1 = q := by omega
          calc (q - 1) * k + k = (q - 1 + 1) * k := by ring
            _ = q * k := by rw [this]
        omega
      rw [hCtail_eq] at hsum_le
      omega
    -- On each block `b`, `c` induces a `k`-decreasing partition of `fredmanPerm B k _ (u b)`!
    have hblk_same : ∀ (b : Fin q) (x y : Fin B),
        let ix : Fin n := ⟨b.val * B + x.val, by
          have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [x.isLt]⟩
        let iy : Fin n := ⟨b.val * B + y.val, by
          have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [y.isLt]⟩
        c ix = c iy ↔
          gammaPart B k h2k (fun t => u b ⟨t.val, by omega⟩) x =
            gammaPart B k h2k (fun t => u b ⟨t.val, by omega⟩) y := by
      intro b x y
      let eB : Cblk b ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCblk_eq b])
      let cB : Fin B → Fin k := fun z =>
        let iz : Fin n := ⟨b.val * B + z.val, by
          have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [z.isLt]⟩
        eB ⟨c iz, Finset.mem_image.mpr ⟨iz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [iz]
          have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [z.isLt],
          by
            dsimp [iz]
            rw [mul_comm b.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt z.isLt,
              Nat.add_zero]⟩, rfl⟩⟩
      have hcB : IsDecPartition (fredmanPerm B k h2k (fun t => u b ⟨t.val, by omega⟩)) k cB := by
        intro z₁ z₂ hz heq
        have hceq : c ⟨b.val * B + z₁.val, _⟩ = c ⟨b.val * B + z₂.val, _⟩ :=
          congrArg Subtype.val (eB.injective heq)
        have hdec := hc _ _ (Fin.lt_def.mpr (by dsimp; omega)) hceq
        exact (uPerm_block_lt_iff hk u b z₂ z₁).mp hdec
      have hsp := (prop_gamma_unique_split h2k).1 _ cB hcB x y
      rw [← hsp]
      dsimp only [cB]
      constructor
      · intro h; exact congrArg eB (Subtype.ext h)
      · intro h; exact congrArg Subtype.val (eB.injective h)
    -- Conclude `SamePartition c (uPart hk u)` globally!
    intro i j
    constructor
    · intro hceq
      by_cases hij : i = j
      · rw [hij]
      · obtain ⟨hi, hj, hdiv⟩ := hsame_grp i j hceq hij
        let b : Fin q := ⟨i.val / B, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)⟩
        have hi_eq : (⟨b.val * B + i.val % B, by
            have := Nat.div_add_mod i.val B; dsimp [b]; rw [mul_comm]; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp [b]; rw [mul_comm, Nat.div_add_mod])
        have hj_eq : (⟨b.val * B + j.val % B, by
            have := Nat.div_add_mod j.val B; dsimp [b]; rw [hdiv, mul_comm]; omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp [b]; rw [hdiv, mul_comm, Nat.div_add_mod])
        have hgp := (hblk_same b ⟨i.val % B, Nat.mod_lt _ hBpos⟩ ⟨j.val % B, Nat.mod_lt _ hBpos⟩).mp
          (by simpa [hi_eq, hj_eq] using hceq)
        apply Fin.ext
        rw [uPart_val_of_lt hk u i hi, uPart_val_of_lt hk u j hj]
        have hbf : (⟨j.val / B, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩ : Fin q) = b :=
          Fin.ext hdiv.symm
        have hmul_eq : (i.val / B) * k = (j.val / B) * k := by rw [hdiv]
        dsimp only [B, q] at hbf hmul_eq ⊢
        rw [hbf, hmul_eq]
        exact congrArg ((j.val / uBlockSize k) * k + ·) (congrArg Fin.val hgp)
    · intro hueq
      by_cases hij : i = j
      · rw [hij]
      · have hgp_same : i.val < q * B ∧ j.val < q * B ∧ i.val / B = j.val / B := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact uPerm_same_block_of_inv hk u hlt (uPart_isDecPartition hk u i j hlt hueq)
          · obtain ⟨h1, h2, h3⟩ := uPerm_same_block_of_inv hk u hgt
              (uPart_isDecPartition hk u j i hgt hueq.symm)
            exact ⟨h2, h1, h3.symm⟩
        obtain ⟨hi, hj, hdiv⟩ := hgp_same
        let b : Fin q := ⟨i.val / B, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)⟩
        have hi_eq : (⟨b.val * B + i.val % B, by
            have := Nat.div_add_mod i.val B; dsimp [b]; rw [mul_comm]; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp [b]; rw [mul_comm, Nat.div_add_mod])
        have hj_eq : (⟨b.val * B + j.val % B, by
            have := Nat.div_add_mod j.val B; dsimp [b]; rw [hdiv, mul_comm]; omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp [b]; rw [hdiv, mul_comm, Nat.div_add_mod])
        have hv := congrArg Fin.val hueq
        rw [uPart_val_of_lt hk u i hi, uPart_val_of_lt hk u j hj] at hv
        have hbf : (⟨j.val / B, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩ : Fin q) = b :=
          Fin.ext hdiv.symm
        have hmul_eq : (i.val / B) * k = (j.val / B) * k := by rw [hdiv]
        dsimp only [B, q] at hbf hmul_eq
        rw [hbf, hmul_eq] at hv
        have hgp :
            gammaPart B k h2k (fun t => u b ⟨t.val, by omega⟩) ⟨i.val % B, Nat.mod_lt _ hBpos⟩ =
            gammaPart B k h2k (fun t => u b ⟨t.val, by omega⟩) ⟨j.val % B, Nat.mod_lt _ hBpos⟩ :=
          Fin.ext (Nat.add_left_cancel hv)
        have hc_eq :=
          (hblk_same b ⟨i.val % B, Nat.mod_lt _ hBpos⟩ ⟨j.val % B, Nat.mod_lt _ hBpos⟩).mpr hgp
        simpa [hi_eq, hj_eq] using hc_eq
  · intro u₁ u₂ hsame
    funext b t
    have hfun : (fun s : Fin (B - 2 * k) => u₁ b ⟨s.val, by omega⟩) =
        (fun s : Fin (B - 2 * k) => u₂ b ⟨s.val, by omega⟩) := by
      apply (prop_gamma_unique_split h2k).2
      intro x y
      let ix : Fin n := ⟨b.val * B + x.val, by
        have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [x.isLt]⟩
      let iy : Fin n := ⟨b.val * B + y.val, by
        have h1 : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [y.isLt]⟩
      have h1 := hsame ix iy
      have hix_lt : ix.val < q * B := by
        dsimp only [ix]
        have h' : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [x.isLt]
      have hiy_lt : iy.val < q * B := by
        dsimp only [iy]
        have h' : (b.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B b.isLt; nlinarith [y.isLt]
      have hdx : ix.val / B = b.val := by
        dsimp [ix]; rw [mul_comm b.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt x.isLt,
          Nat.add_zero]
      have hdy : iy.val / B = b.val := by
        dsimp [iy]; rw [mul_comm b.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt y.isLt,
          Nat.add_zero]
      have hmx : (⟨ix.val % B, Nat.mod_lt _ hBpos⟩ : Fin B) = x :=
        Fin.ext (by dsimp [ix]; rw [mul_comm b.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt])
      have hmy : (⟨iy.val % B, Nat.mod_lt _ hBpos⟩ : Fin B) = y :=
        Fin.ext (by dsimp [iy]; rw [mul_comm b.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt])
      rw [Fin.ext_iff, Fin.ext_iff, uPart_val_of_lt hk u₁ ix hix_lt,
        uPart_val_of_lt hk u₁ iy hiy_lt, uPart_val_of_lt hk u₂ ix hix_lt,
        uPart_val_of_lt hk u₂ iy hiy_lt] at h1
      dsimp only [B, q] at hdx hdy hmx hmy
      simp only [hdx, hdy, hmx, hmy, Nat.add_left_cancel_iff] at h1
      exact ⟨fun h => Fin.ext (h1.mp (congrArg Fin.val h)),
        fun h => Fin.ext (h1.mpr (congrArg Fin.val h))⟩
    have hval := congrFun hfun ⟨t.val, by omega⟩
    simpa using hval

end BlockFamilyU

end Papers.arxiv_1810_07422

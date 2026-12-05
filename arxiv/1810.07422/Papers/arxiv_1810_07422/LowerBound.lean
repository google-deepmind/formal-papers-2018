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


public import Papers.arxiv_1810_07422.LowerBoundFamily
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\Omega(n \log k)$ Comparison-Tree Lower Bound for Longest $k$-Rollercoasters (Section 6)

This module completes Section 6 (`main.tex:923-963`) of Gawrychowski, Manea, and Serafin,
"Fast and Longest Rollercoasters" (`arXiv:1810.07422`), building on `LowerBoundFamily`:

1. **Lemma 9** (`\label{lem:fredman}`, Fredman 1975 Lemma 3.6, `fredman_lemma`): for any partial
   order $P$ on `Fin n`, the minimum number of decreasing subsequences relative to $P$ equals the
   maximum LIS length over all linear extensions of $P$ (proved via Dilworth's theorem from
   `CslibFrontier` and Szpilrajn's extension theorem from `Mathlib`).
2. **Lemma 10** (`main.tex:935-953`, `leaf_consistent_unique_U`): at most one permutation in $U$
   can be consistent with any root-to-leaf path of a comparison algorithm computing
   `maxKRollercoasterLength k`.
3. **Theorem 5** (`\label{thm:lb}`, `rollercoaster_comparison_lower_bound`,
   `rollercoaster_comparison_lower_bound_real`): any comparison-based algorithm
   `alg : FreeM (LEQuery (Fin n)) ℕ` computing `maxKRollercoasterLength k` on all permutations of
   `Fin n` (for `4 ≤ k` and `3 * k ≤ n`) performs at least
   `Nat.clog 2 (k ^ ((k - 3) * (n / (3 * k - 3))))` comparisons (and in particular at least
   `(1 / 18 : ℝ) * n * Real.logb 2 k` comparisons) in the worst case.

## Main definitions

* `Papers.arxiv_1810_07422.IsDecRelPartition`, `IsLinearExtension`: partial-order decreasing
  partitions and linear extensions.
* `Papers.arxiv_1810_07422.recordPath`: trace-recording comparison-tree wrapper preserving
  `countQueries`.

## Main results

* `Papers.arxiv_1810_07422.fredman_lemma` (**Lemma 9**).
* `Papers.arxiv_1810_07422.leaf_consistent_unique_U` (**Lemma 10**, `main.tex:935-937`).
* `Papers.arxiv_1810_07422.rollercoaster_comparison_lower_bound`,
  `rollercoaster_comparison_lower_bound_real` (**Theorem 5**).
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib Cslib.FreeM Cslib.Query

section FredmanLemmaAndLowerBound

/-- A `d`-coloring `c : Fin n → Fin d` partitions `Fin n` into `d` decreasing subsequences
relative to a partial order `P` if `i < j` and `c i = c j` imply `P.lt j i`. -/
def IsDecRelPartition {n : ℕ} (P : PartialOrder (Fin n)) (d : ℕ) (c : Fin n → Fin d) : Prop :=
  ∀ i j : Fin n, i < j → c i = c j → P.lt j i

/-- A permutation `S : Equiv.Perm (Fin n)` is a linear extension of `P : PartialOrder (Fin n)`
if `P.le i j` implies `S i ≤ S j`. -/
def IsLinearExtension {n : ℕ} (P : PartialOrder (Fin n)) (S : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, P.le i j → S i ≤ S j

/-- Private wrapper type for the decreasing-subsequence poset `i ≤_Q j ↔ i = j ∨ (i < j ∧ j <_P i)`
used in the proof of Lemma 9 (Fredman's Lemma 3.6). -/
private def DecPoset {n : ℕ} (_P : PartialOrder (Fin n)) : Type := Fin n

private def DecPoset.equiv {n : ℕ} (P : PartialOrder (Fin n)) : DecPoset P ≃ Fin n :=
  Equiv.refl _

@[instance_reducible]
private def decPosetOrder {n : ℕ} (P : PartialOrder (Fin n)) : PartialOrder (DecPoset P) where
  le i j := DecPoset.equiv P i = DecPoset.equiv P j ∨
    (DecPoset.equiv P i < DecPoset.equiv P j ∧ P.lt (DecPoset.equiv P j) (DecPoset.equiv P i))
  le_refl i := Or.inl rfl
  le_trans i j k hij hjk := by
    rcases hij with h1 | ⟨hlt1, hp1⟩
    · rwa [h1]
    · rcases hjk with h2 | ⟨hlt2, hp2⟩
      · exact Or.inr ⟨h2 ▸ hlt1, h2 ▸ hp1⟩
      · exact Or.inr ⟨Fin.lt_def.mpr (Nat.lt_trans (Fin.lt_def.mp hlt1) (Fin.lt_def.mp hlt2)),
          @lt_trans (Fin n) P.toPreorder _ _ _ hp2 hp1⟩
  le_antisymm i j hij hji := by
    rcases hij with h1 | ⟨hlt1, _⟩
    · exact (DecPoset.equiv P).injective h1
    · rcases hji with h2 | ⟨hlt2, _⟩
      · exact ((DecPoset.equiv P).injective h2).symm
      · exact absurd (Nat.lt_trans (Fin.lt_def.mp hlt1) (Fin.lt_def.mp hlt2)) (Nat.lt_irrefl _)

/-- **Lemma 9** (`\label{lem:fredman}`, Fredman 1975 Lemma 3.6, `main.tex:928-931`):
for any partial order `P` on `Fin n` and any `m : ℕ`, `Fin n` can be partitioned into `m`
decreasing subsequences relative to `P` if and only if every linear extension `S` of `P`
satisfies `lisLength S ≤ m`. -/
theorem fredman_lemma {n : ℕ} (P : PartialOrder (Fin n)) (m : ℕ) :
    (∃ c : Fin n → Fin m, IsDecRelPartition P m c) ↔
      ∀ S : Equiv.Perm (Fin n), IsLinearExtension P S → lisLength S ≤ m := by
  constructor
  · rintro ⟨c, hc⟩ S hS
    refine lisLength_le_of_isDecPartition (c := c) (isDecPartition_iff.mpr fun i j hij hceq => ?_)
    have hlt := hc i j hij hceq
    have hle := hS j i (@le_of_lt (Fin n) P.toPreorder _ _ hlt)
    have hne : S j ≠ S i := fun heq =>
      @lt_irrefl (Fin n) P.toPreorder i ((S.injective heq) ▸ hlt)
    exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h)))
  · intro hbound
    classical
    let _instPO : PartialOrder (DecPoset P) := decPosetOrder P
    let _instFin : Fintype (DecPoset P) := inferInstanceAs (Fintype (Fin n))
    obtain ⟨A, cQ, hA_anti, hcQ⟩ :=
      Cslib.Algorithms.Lean.MaxFlow.exists_isAntichain_and_chain_coloring (α := DecPoset P)
    let Afin : Finset (Fin n) := A.map (DecPoset.equiv P).toEmbedding
    have hAfin_card : Afin.card = A.card := Finset.card_map _
    -- Antichain property translated to `Fin n`: no `a, b ∈ Afin` satisfy `a < b ∧ P.lt b a`.
    have hA_no : ∀ a ∈ Afin, ∀ b ∈ Afin, a < b → ¬ P.le b a := by
      intro a ha b hb hab hba
      simp only [Afin, Finset.mem_map, Equiv.toEmbedding_apply] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := fun h =>
        Nat.ne_of_lt (Fin.lt_def.mp hab) (congrArg Fin.val (congrArg (DecPoset.equiv P) h))
      have hplt : P.lt (DecPoset.equiv P b') (DecPoset.equiv P a') :=
        (P.lt_iff_le_not_ge _ _).mpr
          ⟨hba, fun h => hne ((DecPoset.equiv P).injective (P.le_antisymm _ _ h hba))⟩
      exact hA_anti ha' hb' hne (Or.inr ⟨hab, hplt⟩)
    -- Construct the extended partial order `P'` in which `Afin` is strictly increasing!
    let rExt : Fin n → Fin n → Prop := fun x y =>
      P.le x y ∨ ∃ a ∈ Afin, ∃ b ∈ Afin, P.le x a ∧ a < b ∧ P.le b y
    have hrExt_po : IsPartialOrder (Fin n) rExt :=
      { refl := fun x => Or.inl (P.le_refl x)
        trans := fun x y z hxy hyz => by
          rcases hxy with h1 | ⟨a₁, ha₁, b₁, hb₁, hxa₁, hab₁, hb₁y⟩
          · rcases hyz with h2 | ⟨a₂, ha₂, b₂, hb₂, hya₂, hab₂, hb₂z⟩
            · exact Or.inl (P.le_trans _ _ _ h1 h2)
            · exact Or.inr ⟨a₂, ha₂, b₂, hb₂, P.le_trans _ _ _ h1 hya₂, hab₂, hb₂z⟩
          · rcases hyz with h2 | ⟨a₂, ha₂, b₂, hb₂, hya₂, hab₂, hb₂z⟩
            · exact Or.inr ⟨a₁, ha₁, b₁, hb₁, hxa₁, hab₁, P.le_trans _ _ _ hb₁y h2⟩
            · have hb₁a₂ : P.le b₁ a₂ := P.le_trans _ _ _ hb₁y hya₂
              have hb₁_le_a₂ : b₁.val ≤ a₂.val := by
                by_contra hlt
                exact hA_no a₂ ha₂ b₁ hb₁ (Fin.lt_def.mpr (Nat.lt_of_not_le hlt)) hb₁a₂
              have hlt1 := Fin.lt_def.mp hab₁
              have hlt2 := Fin.lt_def.mp hab₂
              exact Or.inr ⟨a₁, ha₁, b₂, hb₂, hxa₁,
                Fin.lt_def.mpr
                  (Nat.lt_of_lt_of_le hlt1 (Nat.le_trans hb₁_le_a₂ (Nat.le_of_lt hlt2))),
                hb₂z⟩
        antisymm := fun x y hxy hyx => by
          rcases hxy with h1 | ⟨a₁, ha₁, b₁, hb₁, hxa₁, hab₁, hb₁y⟩
          · rcases hyx with h2 | ⟨a₂, ha₂, b₂, hb₂, hya₂, hab₂, hb₂x⟩
            · exact P.le_antisymm _ _ h1 h2
            · exact absurd (P.le_trans _ _ _ hb₂x (P.le_trans _ _ _ h1 hya₂))
                (hA_no a₂ ha₂ b₂ hb₂ hab₂)
          · rcases hyx with h2 | ⟨a₂, ha₂, b₂, hb₂, hya₂, hab₂, hb₂x⟩
            · exact absurd (P.le_trans _ _ _ hb₁y (P.le_trans _ _ _ h2 hxa₁))
                (hA_no a₁ ha₁ b₁ hb₁ hab₁)
            · have hb₁a₂ : P.le b₁ a₂ := P.le_trans _ _ _ hb₁y hya₂
              have hb₂a₁ : P.le b₂ a₁ := P.le_trans _ _ _ hb₂x hxa₁
              have h1 : b₁.val ≤ a₂.val := by
                by_contra hlt
                exact hA_no a₂ ha₂ b₁ hb₁ (Fin.lt_def.mpr (Nat.lt_of_not_le hlt)) hb₁a₂
              have h2 : b₂.val ≤ a₁.val := by
                by_contra hlt
                exact hA_no a₁ ha₁ b₂ hb₂ (Fin.lt_def.mpr (Nat.lt_of_not_le hlt)) hb₂a₁
              have hlt1 := Fin.lt_def.mp hab₁
              have hlt2 := Fin.lt_def.mp hab₂
              exact absurd
                (Nat.lt_of_lt_of_le hlt1
                  (Nat.le_trans h1 (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt2 h2))))
                (Nat.lt_irrefl _) }
    -- Extend `rExt` to a linear order via Szpilrajn (`extend_partialOrder`) and rank it.
    obtain ⟨s, hs_lin, hr_le_s⟩ := extend_partialOrder rExt
    let sRank : Fin n → ℕ := fun i => (Finset.univ.filter fun j => s j i ∧ j ≠ i).card
    have hsRank_lt : ∀ i j : Fin n, s i j ∧ i ≠ j → sRank i < sRank j := by
      intro i j ⟨hij, hne⟩
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨hs_lin.trans _ _ _ hx.1 hij, fun hxj => ?_⟩
        subst hxj
        exact hx.2 (hs_lin.antisymm _ _ hx.1 hij)
      · have hmem : i ∈ Finset.univ.filter fun x => s x j ∧ x ≠ j := by simp [hij, hne]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.2 rfl
    have hsRank_inj : Function.Injective sRank := by
      intro i j heq
      by_contra hne
      rcases hs_lin.total i j with hij | hji
      · exact absurd (hsRank_lt i j ⟨hij, hne⟩) (by rw [heq]; exact Nat.lt_irrefl _)
      · exact absurd (hsRank_lt j i ⟨hji, Ne.symm hne⟩) (by rw [heq]; exact Nat.lt_irrefl _)
    let S : Equiv.Perm (Fin n) := rankPerm sRank hsRank_inj
    have hS_ext : IsLinearExtension P S := by
      intro i j hij
      by_cases heq : i = j
      · rw [heq]; exact Fin.le_def.mpr (Nat.le_refl _)
      · exact Fin.le_def.mpr (Nat.le_of_lt (Fin.lt_def.mp ((rankPerm_lt_iff hsRank_inj i j).mpr
          (hsRank_lt i j ⟨hr_le_s i j (Or.inl hij), heq⟩))))
    have hA_inc : IsIncSubseq S (finsetToIdx Afin) := by
      rw [isIncSubseq_iff, List.pairwise_iff_getElem]
      intro p q hp hq hpq
      have hsub := isSubseqIdx_iff.mp (isSubseqIdx_finsetToIdx Afin)
      have hij := (List.pairwise_iff_getElem.mp hsub) p q hp hq hpq
      have hi_mem : (finsetToIdx Afin)[p]'hp ∈ Afin := mem_finsetToIdx.mp (List.getElem_mem hp)
      have hj_mem : (finsetToIdx Afin)[q]'hq ∈ Afin := mem_finsetToIdx.mp (List.getElem_mem hq)
      have hr : rExt ((finsetToIdx Afin)[p]'hp) ((finsetToIdx Afin)[q]'hq) :=
        Or.inr ⟨_, hi_mem, _, hj_mem, P.le_refl _, hij, P.le_refl _⟩
      have hne_ij : (finsetToIdx Afin)[p]'hp ≠ (finsetToIdx Afin)[q]'hq := fun h =>
        Nat.ne_of_lt (Fin.lt_def.mp hij) (congrArg Fin.val h)
      exact ⟨hij, (rankPerm_lt_iff hsRank_inj _ _).mpr
        (hsRank_lt _ _ ⟨hr_le_s _ _ hr, hne_ij⟩)⟩
    have hA_le_lis : A.card ≤ lisLength S := by
      rw [← hAfin_card, ← length_finsetToIdx]
      exact length_le_lisLength hA_inc
    have hA_le_m : A.card ≤ m := le_trans hA_le_lis (hbound S hS_ext)
    refine ⟨fun i => Fin.castLE hA_le_m (cQ ((DecPoset.equiv P).symm i)), fun i j hij hceq => ?_⟩
    have hcq_eq : cQ ((DecPoset.equiv P).symm i) = cQ ((DecPoset.equiv P).symm j) :=
      Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val hceq)
    have hne_ij : i ≠ j := fun h => Nat.ne_of_lt (Fin.lt_def.mp hij) (congrArg Fin.val h)
    have hcomp := hcQ (cQ ((DecPoset.equiv P).symm i)) rfl hcq_eq.symm
      (fun h => hne_ij ((DecPoset.equiv P).symm.injective h))
    rcases hcomp with (heq | ⟨_, hplt⟩) | (heq | ⟨hji, _⟩)
    · exact absurd heq hne_ij
    · exact hplt
    · exact absurd heq hne_ij.symm
    · exact absurd (Nat.lt_trans (Fin.lt_def.mp hij) (Fin.lt_def.mp hji)) (Nat.lt_irrefl _)

/-- **Lemma 10** (`main.tex:935-953`):
if `alg : FreeM (LEQuery (Fin n)) ℕ` computes `maxKRollercoasterLength k` on all permutations of
`Fin n` (for `4 ≤ k`, `3 * k ≤ n`), then any two parameters `u₁, u₂ : UParam n k` whose
permutations agree on every comparison along `u₁`'s execution path must be equal (`u₁ = u₂`). -/
theorem leaf_consistent_unique_U {n k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n)
    (alg : FreeM (LEQuery (Fin n)) ℕ)
    (hcorrect : ∀ σ : Equiv.Perm (Fin n),
      alg.eval (LEQuery.keyOracle σ) = maxKRollercoasterLength k σ)
    {u₁ u₂ : UParam n k}
    (hagree : ∀ a b : Fin n, (a, b) ∈ LEQuery.queriedPairs (LEQuery.keyOracle (uPerm hk u₁)) alg →
      LEQuery.keyOracle (uPerm hk u₁) (.le a b) = LEQuery.keyOracle (uPerm hk u₂) (.le a b)) :
    u₁ = u₂ := by
  let T := LEQuery.queriedPairs (LEQuery.keyOracle (uPerm hk u₁)) alg
  let S₁ := uPerm hk u₁
  let S₂ := uPerm hk u₂
  -- Partial order `P_T` generated by the comparison outcomes along `T`.
  let E : Fin n → Fin n → Prop := fun x y =>
    ((x, y) ∈ T ∧ S₁ x ≤ S₁ y) ∨ ((y, x) ∈ T ∧ S₁ x < S₁ y)
  have hE_le : ∀ x y, E x y → S₁ x ≤ S₁ y := by
    intro x y h; rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h1
    · exact le_of_lt h2
  have hRT_le : ∀ x y, Relation.ReflTransGen E x y → S₁ x ≤ S₁ y := by
    intro x y h; induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_trans ih (hE_le _ _ hstep)
  let P_T : PartialOrder (Fin n) :=
    { le := Relation.ReflTransGen E
      lt := fun x y => Relation.ReflTransGen E x y ∧ ¬ Relation.ReflTransGen E y x
      le_refl := fun _ => Relation.ReflTransGen.refl
      le_trans := fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun x y h1 h2 => S₁.injective (le_antisymm (hRT_le x y h1) (hRT_le y x h2)) }
  -- Every linear extension `σ` of `P_T` agrees with `S₁` on `T`, hence has `lisLength σ ≤ D`.
  have hlis_le : ∀ σ : Equiv.Perm (Fin n), IsLinearExtension P_T σ →
      lisLength σ ≤ uTargetLIS n k := by
    intro σ hσ
    have hσ_agree : ∀ a b, (a, b) ∈ T →
        LEQuery.keyOracle S₁ (.le a b) = LEQuery.keyOracle σ (.le a b) := by
      intro a b hab
      simp only [LEQuery.keyOracle_le]
      by_cases hle : S₁ a ≤ S₁ b
      · have hP : P_T.le a b := Relation.ReflTransGen.single (Or.inl ⟨hab, hle⟩)
        simp [hle, hσ a b hP]
      · have hlt : S₁ b < S₁ a := Fin.lt_def.mpr (Nat.lt_of_not_le fun h => hle (Fin.le_def.mpr h))
        have hP : P_T.le b a := Relation.ReflTransGen.single (Or.inr ⟨hab, hlt⟩)
        have hne : a ≠ b := fun h => by
          rw [h] at hlt; exact Nat.lt_irrefl _ (Fin.lt_def.mp hlt)
        have hσ_lt : σ b < σ a :=
          Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Fin.le_def.mp (hσ b a hP))
            fun h => hne (σ.injective (Fin.ext h)).symm)
        have hnotσ : ¬ σ a ≤ σ b := fun h =>
          Nat.not_le_of_gt (Fin.lt_def.mp hσ_lt) (Fin.le_def.mp h)
        simp [hle, hnotσ]
    have heval := LEQuery.eval_eq_of_agree (LEQuery.keyOracle S₁) (LEQuery.keyOracle σ) alg hσ_agree
    rw [hcorrect σ, hcorrect S₁, uPerm_maxKRollercoasterLength hk hn u₁] at heval
    by_contra hgt
    have hD_ge : k ≤ uTargetLIS n k := le_uTargetLIS hk hn
    obtain ⟨idx, hinc, hlen⟩ := exists_lisLength σ
    have hrc : IsKRollercoasterSubseq k σ idx :=
      isKRollercoasterSubseq_iff.mpr
        ⟨hinc.isSubseqIdx, isKRollercoaster_of_strictInc hinc.pairwise_lt_map
          (by rw [List.length_map]; omega)⟩
    have hle := length_le_maxKRollercoasterLength hrc
    omega
  -- By Lemma 9 (Fredman), there exists a `P_T`-decreasing partition `c` into `D` parts.
  obtain ⟨c, hc⟩ := (fredman_lemma P_T (uTargetLIS n k)).mpr hlis_le
  -- Both `S₁` and `S₂` are linear extensions of `P_T`!
  have hS₁_ext : IsLinearExtension P_T S₁ := hRT_le
  have hS₂_ext : IsLinearExtension P_T S₂ := by
    intro x y h
    induction h with
    | refl => exact Fin.le_def.mpr (Nat.le_refl _)
    | tail _ hstep ih =>
      refine Fin.le_def.mpr (Nat.le_trans (Fin.le_def.mp ih) (Fin.le_def.mp ?_))
      rcases hstep with ⟨hab, hle⟩ | ⟨hab, hlt⟩
      · have ha := hagree _ _ hab
        simp only [LEQuery.keyOracle_le] at ha
        change decide (S₁ _ ≤ S₁ _) = decide (S₂ _ ≤ S₂ _) at ha
        rw [decide_eq_true hle] at ha
        exact decide_eq_true_eq.mp ha.symm
      · have ha := hagree _ _ hab
        have hnot : ¬ S₁ _ ≤ S₁ _ := fun h =>
          Nat.not_le_of_gt (Fin.lt_def.mp hlt) (Fin.le_def.mp h)
        simp only [LEQuery.keyOracle_le] at ha
        change decide (S₁ _ ≤ S₁ _) = decide (S₂ _ ≤ S₂ _) at ha
        rw [decide_eq_false hnot] at ha
        exact Fin.le_def.mpr (Nat.le_of_lt (Nat.lt_of_not_le fun h =>
          decide_eq_false_iff_not.mp ha.symm (Fin.le_def.mpr h)))
  have hc1 : IsDecPartition S₁ (uTargetLIS n k) c := isDecPartition_iff.mpr fun i j hij hceq =>
    Fin.lt_def.mpr (Nat.lt_of_le_of_ne
      (Fin.le_def.mp (hS₁_ext j i (@le_of_lt (Fin n) P_T.toPreorder _ _ (hc i j hij hceq))))
      fun h => Nat.ne_of_lt (Fin.lt_def.mp hij) (congrArg Fin.val (S₁.injective (Fin.ext h)).symm))
  have hc2 : IsDecPartition S₂ (uTargetLIS n k) c := isDecPartition_iff.mpr fun i j hij hceq =>
    Fin.lt_def.mpr (Nat.lt_of_le_of_ne
      (Fin.le_def.mp (hS₂_ext j i (@le_of_lt (Fin n) P_T.toPreorder _ _ (hc i j hij hceq))))
      fun h => Nat.ne_of_lt (Fin.lt_def.mp hij) (congrArg Fin.val (S₂.injective (Fin.ext h)).symm))
  have hs1 := samePartition_iff.mp ((prop_U_unique_partition hk).1 u₁ c hc1)
  have hs2 := samePartition_iff.mp ((prop_U_unique_partition hk).1 u₂ c hc2)
  exact (prop_U_unique_partition hk).2 u₁ u₂
    (samePartition_iff.mpr fun i j => (hs1 i j).symm.trans (hs2 i j))

/-- Wrapper recording the full sequence of `(pair, answer)` comparison outcomes along an execution
of `alg : FreeM (LEQuery α) γ` without changing its query count. -/
def recordPath {α γ : Type} :
    FreeM (LEQuery α) γ → FreeM (LEQuery α) (List ((α × α) × Bool))
  | .pure _ => pure []
  | .liftBind (.le a b) cont =>
    FreeM.lift (.le a b) >>= fun ans =>
      (((a, b), ans) :: ·) <$> recordPath (cont ans)

/-- Reduction equation for `recordPath` on a comparison node. -/
theorem recordPath_liftBind {α γ : Type} (a b : α)
    (cont : Bool → FreeM (LEQuery α) γ) :
    recordPath (FreeM.lift (.le a b) >>= cont) =
      (FreeM.lift (.le a b) >>= fun ans => (((a, b), ans) :: ·) <$> recordPath (cont ans)) := by
  rw [recordPath.eq_def]; rfl

/-- Recording the comparison trace does not change the number of queries performed. -/
theorem recordPath_countQueries {α γ : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (alg : FreeM (LEQuery α) γ) :
    (recordPath alg).countQueries oracle = alg.countQueries oracle := by
  induction alg with
  | pure _ => rfl
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    simp only [FreeM.bind_eq_bind, recordPath_liftBind, FreeM.countQueries_liftBind,
      FreeM.countQueries_map, ih]

private theorem agree_of_recordPath_eval_eq {α γ : Type}
    (o₁ o₂ : {ι : Type} → LEQuery α ι → ι) (alg : FreeM (LEQuery α) γ)
    (heq : (recordPath alg).eval o₁ = (recordPath alg).eval o₂) :
    ∀ a b, (a, b) ∈ LEQuery.queriedPairs o₁ alg → o₁ (.le a b) = o₂ (.le a b) := by
  induction alg with
  | pure _ => intro a b h; simp at h
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    simp only [FreeM.bind_eq_bind, recordPath_liftBind, FreeM.eval_liftBind, FreeM.eval_map,
      List.cons.injEq, Prod.mk.injEq] at heq
    obtain ⟨⟨_, hans⟩, htail⟩ := heq
    intro c d hcd
    rw [FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind] at hcd
    rcases List.mem_cons.mp hcd with hhead | hmem
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; exact hans
    · rw [← hans] at htail
      exact ih (o₁ (.le a b)) htail c d hmem

/-- **Theorem 5** (`\label{thm:lb}`, `main.tex:958-962`, exact integer ceiling-log form):
for every `4 ≤ k` and `3 * k ≤ n`, any comparison-based algorithm `alg : FreeM (LEQuery (Fin n)) ℕ`
computing `maxKRollercoasterLength k` on all permutations of `Fin n` performs at least
`Nat.clog 2 (k ^ ((k - 3) * (n / (3 * k - 3))))` comparisons on some permutation `σ`. -/
theorem rollercoaster_comparison_lower_bound {n k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n)
    (alg : FreeM (LEQuery (Fin n)) ℕ)
    (hcorrect : ∀ σ : Equiv.Perm (Fin n),
      alg.eval (LEQuery.keyOracle σ) = maxKRollercoasterLength k σ) :
    ∃ σ : Equiv.Perm (Fin n),
      Nat.clog 2 (k ^ ((k - 3) * (n / (3 * k - 3)))) ≤
        alg.countQueries (LEQuery.keyOracle σ) := by
  classical
  let N := Fintype.card (UParam n k)
  have hN_eq : N = k ^ ((k - 3) * (n / (3 * k - 3))) := by
    change Fintype.card (Fin (n / (3 * k - 3)) → Fin (k - 3) → Fin k) = _
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul]
  have hN_pos : 0 < N := by rw [hN_eq]; exact Nat.pow_pos (by omega)
  let eU : Fin N ≃ UParam n k := (Fintype.equivFin (UParam n k)).symm
  let oracles : Fin N → ({ι : Type} → LEQuery (Fin n) ι → ι) :=
    fun idx => LEQuery.keyOracle (uPerm hk (eU idx))
  have hinj : Function.Injective (fun idx => (recordPath alg).eval (oracles idx)) := by
    intro idx₁ idx₂ heq
    have hagree := agree_of_recordPath_eval_eq (oracles idx₁) (oracles idx₂) alg heq
    exact eU.injective (leaf_consistent_unique_U hk hn alg hcorrect hagree)
  obtain ⟨idx, hge⟩ :=
    Cslib.FreeM.exists_countQueries_ge_clog 2 LEQuery.cardResponse_le_two
      (recordPath alg) oracles hN_pos hinj
  rw [recordPath_countQueries, hN_eq] at hge
  exact ⟨uPerm hk (eU idx), hge⟩

/-- **Theorem 5** (`\label{thm:lb}`, `main.tex:958-962`, explicit $\Omega(n \log k)$ real bound):
for every `4 ≤ k` and `3 * k ≤ n`, any comparison-based algorithm computing
`maxKRollercoasterLength k` on all permutations of `Fin n` performs at least
`(1 / 18 : ℝ) * n * Real.logb 2 k` comparisons on some permutation `σ`. -/
theorem rollercoaster_comparison_lower_bound_real {n k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n)
    (alg : FreeM (LEQuery (Fin n)) ℕ)
    (hcorrect : ∀ σ : Equiv.Perm (Fin n),
      alg.eval (LEQuery.keyOracle σ) = maxKRollercoasterLength k σ) :
    ∃ σ : Equiv.Perm (Fin n),
      (1 / 18 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) ≤
        (alg.countQueries (LEQuery.keyOracle σ) : ℝ) := by
  obtain ⟨σ, hge⟩ := rollercoaster_comparison_lower_bound hk hn alg hcorrect
  refine ⟨σ, ?_⟩
  set q := n / (3 * k - 3)
  set E := (k - 3) * q
  set c := Nat.clog 2 (k ^ E)
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hn_lt : n < (q + 1) * (3 * k - 3) := by
    have h : n < q * (3 * k - 3) + (3 * k - 3) :=
      Nat.lt_div_mul_add (a := n) (b := 3 * k - 3) (by omega)
    have hmul : (q + 1) * (3 * k - 3) = q * (3 * k - 3) + (3 * k - 3) := by ring
    omega
  have hn_le_18E : n ≤ 18 * E := by
    have h1 : (q + 1) * (3 * k - 3) ≤ 2 * q * (3 * k - 3) := by nlinarith
    have h2 : 3 * k - 3 = 3 * (k - 1) := by omega
    have h3 : k - 1 ≤ 3 * (k - 3) := by omega
    have h4 : 2 * q * (3 * k - 3) = 6 * q * (k - 1) := by rw [h2]; ring
    have h5 : 6 * q * (k - 1) ≤ 6 * q * (3 * (k - 3)) := Nat.mul_le_mul_left _ h3
    have h6 : 6 * q * (3 * (k - 3)) = 18 * E := by dsimp [E]; ring
    omega
  have hpow : k ^ E ≤ 2 ^ c := Nat.le_pow_clog (by omega) _
  have hpow_real : ((k : ℝ) ^ E) ≤ (2 : ℝ) ^ c := by exact_mod_cast hpow
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ E := pow_pos hk_pos E
  have hlog_le : Real.logb 2 ((k : ℝ) ^ E) ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
    Real.logb_le_logb_of_le (by norm_num) hpow_pos hpow_real
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_le
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
  have hn_real : (n : ℝ) ≤ 18 * (E : ℝ) := by exact_mod_cast hn_le_18E
  have hc_real : (c : ℝ) ≤ (alg.countQueries (LEQuery.keyOracle σ) : ℝ) := by exact_mod_cast hge
  have hstep1 : (n : ℝ) * Real.logb 2 (k : ℝ) ≤ (18 * (E : ℝ)) * Real.logb 2 (k : ℝ) :=
    mul_le_mul_of_nonneg_right hn_real hlog_nonneg
  linarith

end FredmanLemmaAndLowerBound

end Papers.arxiv_1810_07422

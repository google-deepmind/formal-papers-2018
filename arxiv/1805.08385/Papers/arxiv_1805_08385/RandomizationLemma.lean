module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1805_08385.MultiIndex

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Randomization lemma (Lemma 2)

This module formalizes the combinatorial counting bijections and the **Randomization lemma**
(`lem:randlemma`, `eq:randlemmastate`) from Section 3 of Childs–Ostrander–Su (`arXiv:1805.08385`).

## Main definitions

* `Papers.arxiv_1805_08385.NondegSelection`: strictly increasing `s`-tuples in `Fin (κ * L)`
  whose mapped Hamiltonian indices are pairwise distinct.
* `Papers.arxiv_1805_08385.selectionRowCount`: row-count vector of a selection.

## Main results

* `Papers.arxiv_1805_08385.card_nondegMultiIndex_mul_factorial`: exact nondegenerate multi-index
  count `#nondeg * s! = L.descFactorial s * κ^s`.
* `Papers.arxiv_1805_08385.randomization_lemma`: Lemma 2 (`lem:randlemma`, `eq:randlemmastate`).
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Combinatorial counting lemmas for Lemma 2 (`lem:randlemma`) -/

section Combinatorics

/-- Any two strictly monotone bijections between finite linear orders are equal. -/
private theorem strictMono_eq_of_bijective {α β : Type*} [Finite α] [Finite β]
    [LinearOrder α] [LinearOrder β] {f g : α → β}
    (hf : StrictMono f) (hg : StrictMono g)
    (hf_bij : Function.Bijective f) (hg_bij : Function.Bijective g) :
    f = g := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hlt_card : ∀ (h : α → β) (hh : StrictMono h) (hb : Function.Bijective h) (x : α),
      (Finset.univ.filter fun y : β => y < h x).card =
        (Finset.univ.filter fun a : α => a < x).card := by
    intro h hh hb x
    have himg :
        (Finset.univ.filter fun y : β => y < h x) =
          (Finset.univ.filter fun a : α => a < x).image h := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        obtain ⟨a, rfl⟩ := hb.2 y
        exact ⟨a, hh.lt_iff_lt.mp hy, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact hh ha
    rw [himg, Finset.card_image_of_injective _ hh.injective]
  funext x
  have hcard :
      (Finset.univ.filter fun y : β => y < f x).card =
        (Finset.univ.filter fun y : β => y < g x).card := by
    rw [hlt_card f hf hf_bij x, hlt_card g hg hg_bij x]
  rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · have hss : (Finset.univ.filter fun y : β => y < f x) ⊂
        (Finset.univ.filter fun y : β => y < g x) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans hlt⟩, fun h => ?_⟩
      have hmem : f x ∈ Finset.univ.filter fun y : β => y < g x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← h] at hmem
      exact lt_irrefl (f x) (Finset.mem_filter.mp hmem).2
    exact absurd hcard (ne_of_lt (Finset.card_lt_card hss))
  · exact heq
  · have hss : (Finset.univ.filter fun y : β => y < g x) ⊂
        (Finset.univ.filter fun y : β => y < f x) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans hgt⟩, fun h => ?_⟩
      have hmem : g x ∈ Finset.univ.filter fun y : β => y < f x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [← h] at hmem
      exact lt_irrefl (g x) (Finset.mem_filter.mp hmem).2
    exact absurd hcard.symm (ne_of_lt (Finset.card_lt_card hss))

/-- Counting Lemma A: for any two embeddings `u, m : Fin s ↪ Fin L`, the number of permutations
`σ ∈ Sym(L)` mapping `u k` to `m k` for all `k` is `(L - s)!`. -/
theorem card_perm_agree_on_embedding {L s : ℕ} (u m : Fin s ↪ Fin L) :
    Fintype.card { σ : Equiv.Perm (Fin L) // ∀ k : Fin s, σ (u k) = m k } =
      Nat.factorial (L - s) := by
  classical
  let eU : (Set.range u) ⊕ ↑((Set.range u)ᶜ : Set (Fin L)) ≃ Fin L :=
    Equiv.Set.sumCompl (Set.range u)
  let eM : (Set.range m) ⊕ ↑((Set.range m)ᶜ : Set (Fin L)) ≃ Fin L :=
    Equiv.Set.sumCompl (Set.range m)
  have hcardU : Fintype.card (Set.range u) = s := by
    rw [← Fintype.card_congr (Equiv.ofInjective u u.injective), Fintype.card_fin]
  have hcardM : Fintype.card (Set.range m) = s := by
    rw [← Fintype.card_congr (Equiv.ofInjective m m.injective), Fintype.card_fin]
  have hcardUc : Fintype.card ↑((Set.range u)ᶜ : Set (Fin L)) = L - s := by
    have hsum := Fintype.card_congr eU
    rw [Fintype.card_sum, Fintype.card_fin, hcardU] at hsum
    omega
  have hcardMc : Fintype.card ↑((Set.range m)ᶜ : Set (Fin L)) = L - s := by
    have hsum := Fintype.card_congr eM
    rw [Fintype.card_sum, Fintype.card_fin, hcardM] at hsum
    omega
  let eImg : Set.range u ≃ Set.range m :=
    (Equiv.ofInjective u u.injective).symm.trans (Equiv.ofInjective m m.injective)
  let eCompl : ↑((Set.range u)ᶜ : Set (Fin L)) ≃ ↑((Set.range m)ᶜ : Set (Fin L)) :=
    Fintype.equivOfCardEq (hcardUc.trans hcardMc.symm)
  let σ₀ : Equiv.Perm (Fin L) :=
    eU.symm.trans ((Equiv.sumCongr eImg eCompl).trans eM)
  have hσ₀ : ∀ k : Fin s, σ₀ (u k) = m k := by
    intro k
    have h1 : eU.symm (u k) = Sum.inl ⟨u k, ⟨k, rfl⟩⟩ := by
      apply eU.injective
      simp [eU]
    simp only [σ₀, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl, eImg, eM]
    have h2 : (Equiv.ofInjective u u.injective).symm ⟨u k, ⟨k, rfl⟩⟩ = k := by
      apply (Equiv.ofInjective u u.injective).injective
      simp
    simp [h2]
  let φ :
      Equiv.Perm ↑((Set.range u)ᶜ : Set (Fin L)) ≃
        { σ : Equiv.Perm (Fin L) // ∀ k : Fin s, σ (u k) = m k } :=
    { toFun := fun τ =>
        ⟨(eU.symm.trans ((Equiv.sumCongr (Equiv.refl _) τ).trans eU)).trans σ₀, by
          intro k
          have h1 : eU.symm (u k) = Sum.inl ⟨u k, ⟨k, rfl⟩⟩ := by
            apply eU.injective
            simp [eU]
          simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
          change σ₀ (u k) = m k
          exact hσ₀ k⟩
      invFun := fun σ =>
        let ρ : Equiv.Perm (Fin L) := σ.1.trans σ₀.symm
        have hρ_fix : ∀ k : Fin s, ρ (u k) = u k := by
          intro k
          simp only [ρ, Equiv.trans_apply, σ.2 k]
          apply σ₀.injective
          simp [hσ₀ k]
        have hρ_mem : ∀ x : Fin L, ρ x ∈ (Set.range u)ᶜ ↔ x ∈ (Set.range u)ᶜ := by
          intro x
          simp only [Set.mem_compl_iff, Set.mem_range, not_iff_not]
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k, ρ.injective ?_⟩
            rw [hρ_fix k, hk]
          · rintro ⟨k, rfl⟩
            exact ⟨k, (hρ_fix k).symm⟩
        Equiv.Perm.subtypePerm ρ hρ_mem
      left_inv := fun τ => by
        ext ⟨x, hx⟩
        simp [Equiv.Perm.subtypePerm, eU]
      right_inv := fun σ => by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ Set.range u
        · rcases hx with ⟨k, rfl⟩
          have h1 : eU.symm (u k) = Sum.inl ⟨u k, ⟨k, rfl⟩⟩ := by
            apply eU.injective
            simp [eU]
          simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
          have h2 : eU (Sum.inl ⟨u k, ⟨k, rfl⟩⟩) = u k := rfl
          rw [h2, hσ₀ k, σ.2 k]
        · have h1 : eU.symm x = Sum.inr ⟨x, hx⟩ := by
            apply eU.injective
            simp [eU]
          simp [Equiv.Perm.subtypePerm, h1, eU] }
  rw [← Fintype.card_congr φ, Fintype.card_perm, hcardUc]

/-- Nondegenerate selections: strictly increasing `s`-tuples in `Fin (κ * L)` whose mapped
Hamiltonian indices `π_{κ_r}(l_r)` are pairwise distinct. -/
abbrev NondegSelection {κ L : ℕ} (π : Fin κ → Equiv.Perm (Fin L)) (s : ℕ) :=
  { g : Fin s ↪o Fin (κ * L) //
      Function.Injective fun k : Fin s =>
        let p := finProdFinEquiv.symm (g k)
        π p.1 p.2 }

/-- Bijection between nondegenerate multi-indices of degree `s` and `NondegSelection π s`. -/
noncomputable def nondegMultiIndexEquivSelection {κ L : ℕ} (π : Fin κ → Equiv.Perm (Fin L))
    (s : ℕ) :
    { α : Fin (κ * L) → ℕ //
        α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (IsNondegMultiIndex π) } ≃ NondegSelection π s := by
  classical
  refine
    { toFun := fun ⟨α, hα⟩ =>
        let hmem := Finset.mem_filter.mp hα
        have hsum : ∑ i : Fin (κ * L), α i = s := (Finset.mem_piAntidiag.mp hmem.1).1
        have hle1 : ∀ i, α i ≤ 1 := hmem.2.1
        let S : Finset (Fin (κ * L)) := Finset.univ.filter fun i => α i = 1
        have hScard : S.card = s := by
          have h1 : ∑ i : Fin (κ * L), α i = ∑ i : Fin (κ * L), if α i = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have := hle1 i
            interval_cases (α i) <;> simp
          rw [← hsum, h1, Finset.sum_boole, Nat.cast_id]
        let g : Fin s ↪o Fin (κ * L) := S.orderEmbOfFin hScard
        ⟨g, by
          intro k₁ k₂ hk
          have hm₁ : α (g k₁) ≠ 0 := by
            have : g k₁ ∈ S := Finset.orderEmbOfFin_mem S hScard k₁
            have := (Finset.mem_filter.mp this).2
            omega
          have hm₂ : α (g k₂) ≠ 0 := by
            have : g k₂ ∈ S := Finset.orderEmbOfFin_mem S hScard k₂
            have := (Finset.mem_filter.mp this).2
            omega
          exact g.injective (hmem.2.2 (g k₁) (g k₂) hm₁ hm₂ hk)⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨fun i => if i ∈ Finset.univ.image g then 1 else 0, by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩,
              ⟨fun i => by by_cases h : i ∈ Finset.univ.image g <;> simp [h], ?_⟩⟩
          · rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.card_image_of_injective _ g.injective, Finset.card_fin]
          · intro i j hi hj hπ
            have hi' : i ∈ Finset.univ.image g := by
              by_contra h; simp [h] at hi
            have hj' : j ∈ Finset.univ.image g := by
              by_contra h; simp [h] at hj
            rcases Finset.mem_image.mp hi' with ⟨k₁, _, rfl⟩
            rcases Finset.mem_image.mp hj' with ⟨k₂, _, rfl⟩
            exact congrArg g (hg hπ)⟩
      left_inv := fun ⟨α, hα⟩ => by
        apply Subtype.ext
        ext i
        have hmem := Finset.mem_filter.mp hα
        have hle1 : ∀ j, α j ≤ 1 := hmem.2.1
        have hsum : ∑ j : Fin (κ * L), α j = s := (Finset.mem_piAntidiag.mp hmem.1).1
        let S : Finset (Fin (κ * L)) := Finset.univ.filter fun j => α j = 1
        have hScard : S.card = s := by
          have h1 : ∑ j : Fin (κ * L), α j = ∑ j : Fin (κ * L), if α j = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have := hle1 j
            interval_cases (α j) <;> simp
          rw [← hsum, h1, Finset.sum_boole, Nat.cast_id]
        have himg : Finset.univ.image (S.orderEmbOfFin hScard) = S := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩
            exact Finset.orderEmbOfFin_mem S hScard k
          · intro hj
            have hrange := Finset.range_orderEmbOfFin S hScard
            have : j ∈ Set.range (S.orderEmbOfFin hScard) := by
              rw [hrange]
              exact hj
            exact this
        change (if i ∈ Finset.univ.image (S.orderEmbOfFin hScard) then 1 else 0) = α i
        rw [himg]
        have := hle1 i
        interval_cases hval : α i <;> simp [S, hval]
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        have hS :
            (Finset.univ.filter fun i : Fin (κ * L) =>
              (if i ∈ Finset.univ.image g then 1 else 0) = 1) = Finset.univ.image g := by
          ext i
          by_cases h : i ∈ Finset.univ.image g <;> simp [h]
        have huniq :
            ∀ (S : Finset (Fin (κ * L))) (hSc : S.card = s),
              S = Finset.univ.image g → S.orderEmbOfFin hSc = g := by
          rintro S hSc rfl
          have hrange : Set.range (Finset.orderEmbOfFin (Finset.univ.image g) hSc) =
              Set.range g := by
            rw [Finset.range_orderEmbOfFin]
            ext x
            simp
          exact OrderEmbedding.eq_of_range_eq hrange
        exact huniq _ _ hS }

/-- Product over a `0/1` indicator along `List.finRange N` equals the product over the strictly
increasing order embedding of its support. -/
theorem prod_finRange_indicator {d : Type*} [Fintype d] [DecidableEq d] {N s : ℕ}
    (f : Fin N → Matrix d d ℂ) (g : Fin s ↪o Fin N) :
    ((List.finRange N).map fun i =>
      if i ∈ Finset.univ.image g then f i else 1).prod =
      ((List.finRange s).map fun k => f (g k)).prod := by
  have hfilter :
      ((List.finRange N).filter fun i => decide (i ∈ Finset.univ.image g)) =
        (List.finRange s).map g := by
    have hsorted₁ : (((List.finRange N).filter fun i =>
        decide (i ∈ Finset.univ.image g))).Pairwise (· ≤ ·) :=
      ((List.pairwise_lt_finRange N).filter _).imp fun h => le_of_lt h
    have hsorted₂ : ((List.finRange s).map g).Pairwise (· ≤ ·) :=
      ((List.pairwise_lt_finRange s).map g fun _ _ h => g.strictMono h).imp fun h => le_of_lt h
    have hperm :
        List.Perm ((List.finRange N).filter fun i => decide (i ∈ Finset.univ.image g))
          ((List.finRange s).map g) := by
      refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x => ?_
      · exact (List.nodup_finRange N).filter _
      · exact (List.nodup_finRange s).map g.injective
      · simp [List.mem_filter, List.mem_finRange, Finset.mem_image]
    exact hperm.eq_of_pairwise' hsorted₁ hsorted₂
  have hprod_ite : ∀ (l : List (Fin N)) (P : Fin N → Bool),
      (l.map fun i => if P i then f i else 1).prod = ((l.filter P).map f).prod := by
    intro l P
    induction l with
    | nil => simp
    | cons a rest ih =>
      by_cases hP : P a
      · simp [hP, ih]
      · simp [hP, ih]
  calc
    ((List.finRange N).map fun i => if i ∈ Finset.univ.image g then f i else 1).prod
        = ((List.finRange N).map fun i =>
            if decide (i ∈ Finset.univ.image g) then f i else 1).prod := by
          congr 1; ext i; simp
    _ = (((List.finRange N).filter fun i => decide (i ∈ Finset.univ.image g)).map f).prod :=
          hprod_ite (List.finRange N) (fun i => decide (i ∈ Finset.univ.image g))
    _ = (((List.finRange s).map g).map f).prod := by rw [hfilter]
    _ = ((List.finRange s).map fun k => f (g k)).prod := by rw [List.map_map]; rfl

/-- Rewrite `stageNondegTerm` as a sum over `NondegSelection π s`. -/
theorem stageNondegTerm_eq_sum_selection {d : Type*} [Fintype d] [DecidableEq d]
    {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    stageNondegTerm q π σ H lam s =
      ∑ g : NondegSelection π s,
        (∏ k : Fin s, ((q (finProdFinEquiv.symm (g.1 k)).1 : ℂ) * lam)) •
          ((List.finRange s).map fun k =>
            H (σ (π (finProdFinEquiv.symm (g.1 k)).1 (finProdFinEquiv.symm (g.1 k)).2))).prod := by
  rw [stageNondegTerm_eq]
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv (nondegMultiIndexEquivSelection π s) _ _ fun x => ?_
  set g := nondegMultiIndexEquivSelection π s x
  have hx : x = (nondegMultiIndexEquivSelection π s).symm g :=
    ((nondegMultiIndexEquivSelection π s).symm_apply_apply x).symm
  rw [hx]
  change stageTermOfMultiIndex q π σ H lam
      (fun i => if i ∈ Finset.univ.image g.1 then 1 else 0) = _
  rw [stageTermOfMultiIndex_eq]
  have hterm :
      ((List.finRange (κ * L)).map fun i =>
        let p := finProdFinEquiv.symm i
        (Nat.factorial (if i ∈ Finset.univ.image g.1 then 1 else 0) : ℂ)⁻¹ •
          (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) ^
            (if i ∈ Finset.univ.image g.1 then 1 else 0)).prod =
      ((List.finRange (κ * L)).map fun i =>
        if i ∈ Finset.univ.image g.1 then
          let p := finProdFinEquiv.symm i
          ((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))
        else 1).prod := by
    congr 1
    refine List.map_congr_left fun i _ => ?_
    by_cases hi : i ∈ Finset.univ.image g.1 <;> simp [hi]
  rw [hterm, prod_finRange_indicator]
  have hprod_smul : ∀ (l : List (Fin s)) (c : Fin s → ℂ) (M : Fin s → Matrix d d ℂ),
      (l.map fun k => c k • M k).prod = (l.map c).prod • (l.map M).prod := by
    intro l c M
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm]
  rw [hprod_smul, Fin.prod_univ_def]

/-- Row-count vector of a strictly increasing selection `g : Fin s ↪o Fin (κ * L)`. -/
def selectionRowCount {κ L s : ℕ} (g : Fin s ↪o Fin (κ * L)) : Fin κ → ℕ :=
  fun a => (Finset.univ.filter fun k : Fin s => (finProdFinEquiv.symm (g k)).1 = a).card

/-- The row counts of any `g : Fin s ↪o Fin (κ * L)` sum to `s`. -/
theorem selectionRowCount_mem_piAntidiag {κ L s : ℕ} (g : Fin s ↪o Fin (κ * L)) :
    selectionRowCount g ∈ Finset.piAntidiag (Finset.univ : Finset (Fin κ)) s := by
  refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩
  unfold selectionRowCount
  have := Finset.card_eq_sum_card_fiberwise (f := fun k : Fin s => (finProdFinEquiv.symm (g k)).1)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

/-- The row component `k ↦ (finProdFinEquiv.symm (g k)).1` of an order embedding is monotone. -/
theorem selection_row_monotone {κ L s : ℕ} (g : Fin s ↪o Fin (κ * L)) :
    Monotone fun k : Fin s => (finProdFinEquiv.symm (g k)).1 := by
  intro k₁ k₂ hk
  have hlt : (g k₁).1 ≤ (g k₂).1 := g.monotone hk
  set p₁ := finProdFinEquiv.symm (g k₁)
  set p₂ := finProdFinEquiv.symm (g k₂)
  have h1 : p₁.2.1 + L * p₁.1.1 = (g k₁).1 :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply (g k₁))
  have h2 : p₂.2.1 + L * p₂.1.1 = (g k₂).1 :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply (g k₂))
  have hb₁ : p₁.2.1 < L := p₁.2.2
  have hb₂ : p₂.2.1 < L := p₂.2.2
  by_contra hnot
  push Not at hnot
  have hgt : p₂.1.1 + 1 ≤ p₁.1.1 := hnot
  have hmul : L * (p₂.1.1 + 1) ≤ L * p₁.1.1 := Nat.mul_le_mul_left L hgt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Two monotone functions `f₁, f₂ : Fin s → Fin κ` with identical fiber sizes are equal. -/
private theorem eq_of_monotone_of_card_fiber_eq {κ s : ℕ} {f₁ f₂ : Fin s → Fin κ}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hcard : ∀ a : Fin κ,
      (Finset.univ.filter fun k : Fin s => f₁ k = a).card =
        (Finset.univ.filter fun k : Fin s => f₂ k = a).card) :
    f₁ = f₂ := by
  have hle_iff : ∀ (f : Fin s → Fin κ) (hf : Monotone f) (a : Fin κ) (k : Fin s),
      f k ≤ a ↔ k.1 < (Finset.univ.filter fun j : Fin s => f j ≤ a).card := by
    intro f hf a k
    let I : Finset (Fin s) := Finset.univ.filter fun j : Fin s => f j ≤ a
    have hdown : ∀ j₁ j₂ : Fin s, j₁ ≤ j₂ → j₂ ∈ I → j₁ ∈ I := by
      intro j₁ j₂ hj h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf hj).trans (Finset.mem_filter.mp h2).2⟩
    have hIeq : I = Finset.univ.filter fun j : Fin s => j.1 < I.card := by
      by_cases hne : I.Nonempty
      · let m : Fin s := I.max' hne
        have hm : m ∈ I := Finset.max'_mem I hne
        have hIm : I = Finset.univ.filter fun j : Fin s => j.1 ≤ m.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj; exact Finset.le_max' I j hj
          · intro hj; exact hdown j m hj hm
        have hIcard : I.card = m.1 + 1 := by
          rw [hIm]
          have hbij :
              (Finset.univ.filter fun j : Fin s => j.1 ≤ m.1).card =
                (Finset.range (m.1 + 1)).card := by
            refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
              omega
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro n hn
              simp only [Finset.mem_range] at hn
              refine ⟨⟨n, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
          rw [hbij, Finset.card_range]
        rw [hIcard, hIm]
        ext j
        simp
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hmem : k ∈ I ↔ k.1 < I.card := by
      conv_lhs => rw [hIeq]
      simp
    simpa [I] using hmem
  have hle_card : ∀ a : Fin κ,
      (Finset.univ.filter fun j : Fin s => f₁ j ≤ a).card =
        (Finset.univ.filter fun j : Fin s => f₂ j ≤ a).card := by
    intro a
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f₁)
      (s := Finset.univ.filter fun j : Fin s => f₁ j ≤ a)
      (t := Finset.univ.filter fun b : Fin κ => b ≤ a)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    have h2 := Finset.card_eq_sum_card_fiberwise (f := f₂)
      (s := Finset.univ.filter fun j : Fin s => f₂ j ≤ a)
      (t := Finset.univ.filter fun b : Fin κ => b ≤ a)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    rw [h1, h2]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hba : b ≤ a := (Finset.mem_filter.mp hb).2
    have heq₁ :
        (Finset.univ.filter fun j : Fin s => f₁ j ≤ a).filter (fun j => f₁ j = b) =
          Finset.univ.filter fun j : Fin s => f₁ j = b := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; exact h ▸ hba
    have heq₂ :
        (Finset.univ.filter fun j : Fin s => f₂ j ≤ a).filter (fun j => f₂ j = b) =
          Finset.univ.filter fun j : Fin s => f₂ j = b := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; exact h ▸ hba
    rw [heq₁, heq₂, hcard b]
  ext k
  apply le_antisymm
  · exact (hle_iff f₁ hf₁ (f₂ k) k).mpr
      (by rw [hle_card]; exact (hle_iff f₂ hf₂ (f₂ k) k).mp le_rfl)
  · exact (hle_iff f₂ hf₂ (f₁ k) k).mpr
      (by rw [← hle_card]; exact (hle_iff f₁ hf₁ (f₁ k) k).mp le_rfl)

/-- Existence of a monotone function `Fin s → Fin κ` with prescribed fiber sizes `r`. -/
private theorem exists_monotone_with_fiber_card {κ s : ℕ} (r : Fin κ → ℕ)
    (hr : ∑ a : Fin κ, r a = s) :
    ∃ f : Fin s → Fin κ, Monotone f ∧
      ∀ a : Fin κ, (Finset.univ.filter fun k : Fin s => f k = a).card = r a := by
  let l : List (Fin κ) := (List.finRange κ).flatMap fun a => List.replicate (r a) a
  have hlen : l.length = s := by
    simp only [l, List.length_flatMap, List.length_replicate]
    rw [← Fin.sum_univ_def]
    exact hr
  refine ⟨fun k => l[k.1]'(by omega), ?_, ?_⟩
  · have hpair : l.Pairwise (· ≤ ·) := by
      refine List.pairwise_flatMap.mpr ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      refine (List.pairwise_lt_finRange κ).imp ?_
      intro a b hab x hx y hy
      rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
      exact le_of_lt hab
    intro k₁ k₂ hk
    by_cases heq : k₁ = k₂
    · subst heq; exact le_rfl
    · have hlt : k₁.1 < k₂.1 := lt_of_le_of_ne hk (fun h => heq (Fin.ext h))
      exact List.pairwise_iff_getElem.mp hpair k₁.1 k₂.1 (by omega) (by omega) hlt
  · intro a
    have hcount : l.count a = r a := by
      have hcnt : ∀ (xs : List (Fin κ)),
          (xs.flatMap fun b => List.replicate (r b) b).count a =
            (xs.map fun b => if b = a then r b else 0).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons b rest ih =>
          rw [List.flatMap_cons, List.count_append, ih, List.map_cons, List.sum_cons]
          congr 1
          by_cases hba : b = a
          · subst hba; simp
          · simp [hba, List.count_replicate]
      rw [hcnt, ← Fin.sum_univ_def]
      simp
    have hcard :
        (Finset.univ.filter fun k : Fin s => l[k.1]'(by omega) = a).card = l.count a := by
      have h1 :
          (Finset.univ.filter fun k : Fin s => l[k.1]'(by omega) = a).card =
            ((List.finRange s).filter fun k => decide (l[k.1]'(by omega) = a)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange s).filter _)]
        congr 1
        ext k
        simp
      rw [h1, List.count_eq_countP]
      have hofFn : l = (List.finRange s).map fun k => l[k.1]'(by omega) := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
        simp
      conv_rhs => rw [hofFn]
      rw [List.countP_map, ← List.countP_eq_length_filter]
      rfl
    exact hcard.trans hcount

/-- Auxiliary dependent-cast helper for applying a family of fiber permutations. -/
private theorem fiberPerm_apply_cast {κ s : ℕ} {row : Fin s → Fin κ}
    (φ : ∀ a : Fin κ, Equiv.Perm { k : Fin s // row k = a })
    {a b : Fin κ} (hab : a = b) (x : { k : Fin s // row k = a }) :
    ((φ b).symm ⟨x.1, hab ▸ x.2⟩).1 = ((φ a).symm x).1 := by
  subst hab
  rfl

/-- Auxiliary dependent-cast helper for applying a family of fiber permutations forward. -/
private theorem fiberPerm_symm_cast {κ s : ℕ} {row : Fin s → Fin κ}
    (φ : ∀ a : Fin κ, Equiv.Perm { k : Fin s // row k = a })
    {a b : Fin κ} (hab : a = b) (x : { k : Fin s // row k = a }) :
    (φ b ⟨x.1, hab ▸ x.2⟩).1 = (φ a x).1 := by
  subst hab
  rfl

/-- Number of permutations of `Fin s` preserving a map `row : Fin s → Fin κ` equals the product of
factorials of its fiber sizes. -/
private theorem card_rowPreservingPerm {κ s : ℕ} (row : Fin s → Fin κ) :
    Fintype.card { τ : Equiv.Perm (Fin s) // ∀ k : Fin s, row (τ k) = row k } =
      ∏ a : Fin κ, Nat.factorial (Finset.univ.filter fun k : Fin s => row k = a).card := by
  classical
  let e :
      { τ : Equiv.Perm (Fin s) // ∀ k : Fin s, row (τ k) = row k } ≃
        (∀ a : Fin κ, Equiv.Perm { k : Fin s // row k = a }) :=
    { toFun := fun τ a =>
        Equiv.Perm.subtypePerm τ.1 (fun k => by rw [τ.2 k])
      invFun := fun φ =>
        ⟨{ toFun := fun k => (φ (row k) ⟨k, rfl⟩).1
           invFun := fun k => ((φ (row k)).symm ⟨k, rfl⟩).1
           left_inv := fun k => by
             dsimp only
             have hk : row (φ (row k) ⟨k, rfl⟩).1 = row k := (φ (row k) ⟨k, rfl⟩).2
             rw [fiberPerm_apply_cast φ hk.symm (φ (row k) ⟨k, rfl⟩)]
             simp
           right_inv := fun k => by
             dsimp only
             have hk : row ((φ (row k)).symm ⟨k, rfl⟩).1 = row k :=
               ((φ (row k)).symm ⟨k, rfl⟩).2
             rw [fiberPerm_symm_cast φ hk.symm ((φ (row k)).symm ⟨k, rfl⟩)]
             simp },
         fun k => (φ (row k) ⟨k, rfl⟩).2⟩
      left_inv := fun τ => by
        apply Subtype.ext
        ext k
        rfl
      right_inv := fun φ => by
        funext a
        apply Equiv.ext
        rintro ⟨k, hk⟩
        apply Subtype.ext
        exact (fiberPerm_symm_cast φ hk ⟨k, rfl⟩).symm }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.card_perm, Fintype.card_subtype]

/-- Counting Lemma B: for any count vector `r ∈ piAntidiag univ s`, the number of nondegenerate
selections `g : NondegSelection π s` with row counts `r` satisfies
`card * ∏ a, (r a)! = L.descFactorial s`. -/
theorem card_nondegSelection_fiber_mul_factorial {κ L s : ℕ}
    (π : Fin κ → Equiv.Perm (Fin L))
    {r : Fin κ → ℕ} (hr : r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin κ)) s) :
    Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } *
        (∏ a : Fin κ, Nat.factorial (r a)) =
      Nat.descFactorial L s := by
  classical
  have hrsum : ∑ a : Fin κ, r a = s := (Finset.mem_piAntidiag.mp hr).1
  obtain ⟨row, hrow_mono, hrow_card⟩ := exists_monotone_with_fiber_card r hrsum
  have hrow_eq : ∀ g : { g : NondegSelection π s // selectionRowCount g.1 = r },
      (fun k : Fin s => (finProdFinEquiv.symm (g.1.1 k)).1) = row := by
    intro g
    refine eq_of_monotone_of_card_fiber_eq (selection_row_monotone g.1.1) hrow_mono fun a => ?_
    have := congrFun g.2 a
    simpa [selectionRowCount, hrow_card a] using this
  let RowPerm := { τ : Equiv.Perm (Fin s) // ∀ k : Fin s, row (τ k) = row k }
  let S (a : Fin κ) : Finset (Fin s) := Finset.univ.filter fun k : Fin s => row k = a
  let fwd :
      { g : NondegSelection π s // selectionRowCount g.1 = r } × RowPerm → (Fin s ↪ Fin L) :=
    fun ⟨g, τ⟩ =>
      ⟨fun k => π (row k) (finProdFinEquiv.symm (g.1.1 (τ.1 k))).2, by
        intro k₁ k₂ heq
        have hr1 : (finProdFinEquiv.symm (g.1.1 (τ.1 k₁))).1 = row k₁ := by
          rw [congrFun (hrow_eq g) (τ.1 k₁), τ.2 k₁]
        have hr2 : (finProdFinEquiv.symm (g.1.1 (τ.1 k₂))).1 = row k₂ := by
          rw [congrFun (hrow_eq g) (τ.1 k₂), τ.2 k₂]
        have hπeq :
            π (finProdFinEquiv.symm (g.1.1 (τ.1 k₁))).1
                (finProdFinEquiv.symm (g.1.1 (τ.1 k₁))).2 =
            π (finProdFinEquiv.symm (g.1.1 (τ.1 k₂))).1
                (finProdFinEquiv.symm (g.1.1 (τ.1 k₂))).2 := by
          rw [hr1, hr2]
          exact heq
        exact τ.1.injective (g.1.2 hπeq)⟩
  let colOf (u : Fin s ↪ Fin L) (a : Fin κ) : Finset (Fin L) :=
    (S a).image fun k => (π a).symm (u k)
  have hcolCard : ∀ (u : Fin s ↪ Fin L) (a : Fin κ), (colOf u a).card = (S a).card := by
    intro u a
    refine Finset.card_image_of_injective (S a) ?_
    intro x y hxy
    exact u.injective ((π a).symm.injective hxy)
  let sortMap (u : Fin s ↪ Fin L) (a : Fin κ) : S a ≃o colOf u a :=
    ((S a).orderIsoOfFin rfl).symm.trans ((colOf u a).orderIsoOfFin (hcolCard u a))
  have hsort_cast : ∀ (u : Fin s ↪ Fin L) {a b : Fin κ} (hab : a = b) (x : S a),
      (sortMap u b ⟨x.1, hab ▸ x.2⟩).1 = (sortMap u a x).1 := by
    intro u a b hab x
    subst hab
    rfl
  have hsort_symm_cast : ∀ (u : Fin s ↪ Fin L) {a b : Fin κ} (hab : a = b) (y : colOf u a),
      ((sortMap u b).symm ⟨y.1, hab ▸ y.2⟩).1 = ((sortMap u a).symm y).1 := by
    intro u a b hab y
    subst hab
    rfl
  let bwd :
      (Fin s ↪ Fin L) →
        { g : NondegSelection π s // selectionRowCount g.1 = r } × RowPerm := fun u =>
    let gFun : Fin s → Fin (κ * L) := fun k =>
      finProdFinEquiv (row k, (sortMap u (row k) ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩⟩).1)
    have hg_strict : StrictMono gFun := by
      intro k₁ k₂ hk
      have hrow_le : row k₁ ≤ row k₂ := hrow_mono (le_of_lt hk)
      by_cases hreq : row k₁ = row k₂
      · have hlt_col :
            (sortMap u (row k₁) ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 <
              (sortMap u (row k₂) ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 := by
          have hk' :
              (⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : S (row k₁)) <
                ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq.symm⟩⟩ := hk
          have hs := (sortMap u (row k₁)).strictMono hk'
          have hcast := hsort_cast u hreq.symm
            ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          exact lt_of_lt_of_eq hs hcast
        change (finProdFinEquiv _).1 < (finProdFinEquiv _).1
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hreq]
        exact Nat.add_lt_add_right hlt_col _
      · have hrow_lt : (row k₁).1 < (row k₂).1 :=
          lt_of_le_of_ne hrow_le (fun h => hreq (Fin.ext h))
        have hcol1_lt : (sortMap u (row k₁) ⟨k₁, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, rfl⟩⟩).1.1 < L :=
          (sortMap u (row k₁) _).1.2
        change (finProdFinEquiv _).1 < (finProdFinEquiv _).1
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        have hmul : L * ((row k₁).1 + 1) ≤ L * (row k₂).1 := Nat.mul_le_mul_left L hrow_lt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    let gEmb : Fin s ↪o Fin (κ * L) := OrderEmbedding.ofStrictMono gFun hg_strict
    have hg_inj : Function.Injective fun k : Fin s =>
        let p := finProdFinEquiv.symm (gEmb k)
        π p.1 p.2 := by
      intro k₁ k₂ hπ
      simp only [gEmb, OrderEmbedding.coe_ofStrictMono, gFun, Equiv.symm_apply_apply] at hπ
      have hm₁ := (sortMap u (row k₁) ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2
      have hm₂ := (sortMap u (row k₂) ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2
      rcases Finset.mem_image.mp hm₁ with ⟨j₁, hj₁S, hj₁⟩
      rcases Finset.mem_image.mp hm₂ with ⟨j₂, hj₂S, hj₂⟩
      rw [← hj₁, ← hj₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hπ
      have hj_eq : j₁ = j₂ := u.injective hπ
      have hreq : row k₁ = row k₂ := by
        have h1 := (Finset.mem_filter.mp hj₁S).2
        have h2 := (Finset.mem_filter.mp hj₂S).2
        rw [← h1, hj_eq, h2]
      have hcast := hsort_cast u hreq.symm ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hsub :
          sortMap u (row k₁) ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
            sortMap u (row k₁) ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq.symm⟩⟩ := by
        apply Subtype.ext
        rw [hcast, ← hj₁, ← hj₂, hj_eq, hreq]
      exact congrArg Subtype.val ((sortMap u (row k₁)).injective hsub)
    have hg_row : selectionRowCount gEmb = r := by
      ext a
      simp only [selectionRowCount, gEmb, OrderEmbedding.coe_ofStrictMono, gFun,
        Equiv.symm_apply_apply]
      exact hrow_card a
    let τFun : Fin s → Fin s := fun k =>
      ((sortMap u (row k)).symm ⟨(π (row k)).symm (u k),
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩).1
    have hτ_row : ∀ k : Fin s, row (τFun k) = row k := fun k =>
      (Finset.mem_filter.mp ((sortMap u (row k)).symm _).2).2
    have hτ_bij : Function.Bijective τFun := by
      refine (Fintype.bijective_iff_injective_and_card τFun).mpr ⟨?_, rfl⟩
      intro k₁ k₂ heq
      have hreq : row k₁ = row k₂ := by
        rw [← hτ_row k₁, heq, hτ_row k₂]
      have hcast := hsort_symm_cast u hreq.symm
        ⟨(π (row k₂)).symm (u k₂),
          Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
      have hsub :
          (sortMap u (row k₁)).symm ⟨(π (row k₁)).symm (u k₁),
              Finset.mem_image.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩ =
            (sortMap u (row k₁)).symm ⟨(π (row k₁)).symm (u k₂),
              Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hreq.symm⟩, rfl⟩⟩ := by
        apply Subtype.ext
        change τFun k₁ = _
        rw [heq]
        simpa [τFun, hreq] using hcast.symm
      have hval := congrArg Subtype.val ((sortMap u (row k₁)).symm.injective hsub)
      exact u.injective ((π (row k₁)).symm.injective hval)
    (⟨⟨gEmb, hg_inj⟩, hg_row⟩, ⟨Equiv.ofBijective τFun hτ_bij, hτ_row⟩)
  have hfwd_bwd : ∀ u : Fin s ↪ Fin L, fwd (bwd u) = u := by
    intro u
    apply Function.Embedding.ext
    intro k
    set x := (sortMap u (row k)).symm ⟨(π (row k)).symm (u k),
      Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    have hx_row : row x.1 = row k := (Finset.mem_filter.mp x.2).2
    have hEq : (sortMap u (row x.1) ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
        (sortMap u (row k) x).1 := hsort_cast u hx_row.symm x
    have hap : sortMap u (row k) x = ⟨(π (row k)).symm (u k),
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩ :=
      OrderIso.apply_symm_apply _ _
    change (π (row k)) (finProdFinEquiv.symm (finProdFinEquiv
      (row x.1, (sortMap u (row x.1) ⟨x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩⟩).1))).2 = u k
    rw [Equiv.symm_apply_apply]
    dsimp only
    rw [hEq, hap]
    simp
  have hbwd_fwd :
      ∀ x : { g : NondegSelection π s // selectionRowCount g.1 = r } × RowPerm,
        bwd (fwd x) = x := by
    rintro ⟨g, τ⟩
    have hcol_eq : ∀ a : Fin κ,
        colOf (fwd (g, τ)) a = (S a).image fun k' => (finProdFinEquiv.symm (g.1.1 k')).2 := by
      intro a
      ext c
      simp only [colOf, Finset.mem_image, fwd]
      constructor
      · rintro ⟨k, hkS, rfl⟩
        have hka : row k = a := (Finset.mem_filter.mp hkS).2
        refine ⟨τ.1 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [τ.2 k, hka]⟩, ?_⟩
        simp [hka]
      · rintro ⟨k', hk'S, rfl⟩
        have hk'a : row k' = a := (Finset.mem_filter.mp hk'S).2
        have hinv_row : row (τ.1.symm k') = a := by
          have := τ.2 (τ.1.symm k')
          simpa [hk'a] using this.symm
        refine ⟨τ.1.symm k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_row⟩, ?_⟩
        simp [hinv_row]
    have hcol_strict : ∀ a : Fin κ,
        StrictMono fun k' : S a => (finProdFinEquiv.symm (g.1.1 k'.1)).2 := by
      intro a k₁ k₂ hk
      have hlt : (g.1.1 k₁.1).1 < (g.1.1 k₂.1).1 := g.1.1.strictMono hk
      set p₁ := finProdFinEquiv.symm (g.1.1 k₁.1)
      set p₂ := finProdFinEquiv.symm (g.1.1 k₂.1)
      have h1 : p₁.2.1 + L * p₁.1.1 = (g.1.1 k₁.1).1 :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply (g.1.1 k₁.1))
      have h2 : p₂.2.1 + L * p₂.1.1 = (g.1.1 k₂.1).1 :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply (g.1.1 k₂.1))
      have hr1 : p₁.1 = a := by
        rw [congrFun (hrow_eq g) k₁.1, (Finset.mem_filter.mp k₁.2).2]
      have hr2 : p₂.1 = a := by
        rw [congrFun (hrow_eq g) k₂.1, (Finset.mem_filter.mp k₂.2).2]
      rw [hr1] at h1
      rw [hr2] at h2
      change p₁.2.1 < p₂.2.1
      omega
    have hsort_eq : ∀ (a : Fin κ) (k' : S a),
        (sortMap (fwd (g, τ)) a k').1 = (finProdFinEquiv.symm (g.1.1 k'.1)).2 := by
      intro a k'
      let f₂ : S a → colOf (fwd (g, τ)) a := fun j =>
        ⟨(finProdFinEquiv.symm (g.1.1 j.1)).2, by
          rw [hcol_eq a]
          exact Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩
      have hf₂_strict : StrictMono f₂ := fun j₁ j₂ hj => hcol_strict a hj
      have hf₂_bij : Function.Bijective f₂ := by
        refine ⟨hf₂_strict.injective, ?_⟩
        rintro ⟨c, hc⟩
        rw [hcol_eq a] at hc
        rcases Finset.mem_image.mp hc with ⟨j, hjS, rfl⟩
        exact ⟨⟨j, hjS⟩, rfl⟩
      have heq := strictMono_eq_of_bijective (sortMap (fwd (g, τ)) a).strictMono hf₂_strict
        (sortMap (fwd (g, τ)) a).bijective hf₂_bij
      exact congrArg Subtype.val (congrFun heq k')
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply DFunLike.ext
      intro k
      change finProdFinEquiv (row k, (sortMap (fwd (g, τ)) (row k)
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1) = g.1.1 k
      rw [hsort_eq (row k) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩]
      dsimp only
      have hrk : (finProdFinEquiv.symm (g.1.1 k)).1 = row k := congrFun (hrow_eq g) k
      rw [← hrk]
      exact finProdFinEquiv.apply_symm_apply (g.1.1 k)
    · apply Subtype.ext
      apply Equiv.ext
      intro k
      set x := (sortMap (fwd (g, τ)) (row k)).symm ⟨(π (row k)).symm (fwd (g, τ) k),
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
      have hval : (sortMap (fwd (g, τ)) (row k) x).1 = (π (row k)).symm (fwd (g, τ) k) :=
        congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
      rw [hsort_eq (row k) x] at hval
      change (finProdFinEquiv.symm (g.1.1 x.1)).2 =
        (π (row k)).symm ((π (row k)) (finProdFinEquiv.symm (g.1.1 (τ.1 k))).2) at hval
      rw [Equiv.symm_apply_apply] at hval
      have hx_row : (finProdFinEquiv.symm (g.1.1 x.1)).1 = row k := by
        rw [congrFun (hrow_eq g) x.1, (Finset.mem_filter.mp x.2).2]
      have hτ_row' : (finProdFinEquiv.symm (g.1.1 (τ.1 k))).1 = row k := by
        rw [congrFun (hrow_eq g) (τ.1 k), τ.2 k]
      have hπeq :
          π (finProdFinEquiv.symm (g.1.1 x.1)).1 (finProdFinEquiv.symm (g.1.1 x.1)).2 =
            π (finProdFinEquiv.symm (g.1.1 (τ.1 k))).1
              (finProdFinEquiv.symm (g.1.1 (τ.1 k))).2 := by
        rw [hx_row, hτ_row', hval]
      exact g.1.2 hπeq
  let eAll :
      { g : NondegSelection π s // selectionRowCount g.1 = r } × RowPerm ≃ (Fin s ↪ Fin L) :=
    ⟨fwd, bwd, hbwd_fwd, hfwd_bwd⟩
  have hcard := Fintype.card_congr eAll
  rw [Fintype.card_prod, card_rowPreservingPerm row, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin] at hcard
  have hpi :
      (∏ a : Fin κ, Nat.factorial (Finset.univ.filter fun k : Fin s => row k = a).card) =
        ∏ a : Fin κ, Nat.factorial (r a) :=
    Finset.prod_congr rfl fun a _ => by rw [hrow_card a]
  rwa [hpi] at hcard

/-- Weighted sum over all nondegenerate selections (`eq:multinomial` in `lem:randlemma`). -/
theorem sum_nondegSelection_prod_weight {κ L s : ℕ} (π : Fin κ → Equiv.Perm (Fin L))
    (c : Fin κ → ℂ) :
    (∑ g : NondegSelection π s, ∏ k : Fin s, c (finProdFinEquiv.symm (g.1 k)).1) =
      (Nat.descFactorial L s : ℂ) * ((∑ a : Fin κ, c a) ^ s / (Nat.factorial s : ℂ)) := by
  classical
  have hsne : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  apply mul_left_cancel₀ hsne
  rw [mul_left_comm, mul_div_cancel₀ _ hsne]
  have hpart :
      (∑ g : NondegSelection π s, ∏ k : Fin s, c (finProdFinEquiv.symm (g.1 k)).1) =
        ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin κ)) s,
          ∑ g ∈ Finset.univ.filter (fun g : NondegSelection π s => selectionRowCount g.1 = r),
            ∏ k : Fin s, c (finProdFinEquiv.symm (g.1 k)).1 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun g : NondegSelection π s => selectionRowCount g.1)
      (fun g _ => selectionRowCount_mem_piAntidiag g.1)]
  rw [hpart, Finset.mul_sum, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hprod_eq :
      ∀ g ∈ Finset.univ.filter (fun g : NondegSelection π s => selectionRowCount g.1 = r),
        (∏ k : Fin s, c (finProdFinEquiv.symm (g.1 k)).1) = ∏ a : Fin κ, c a ^ r a := by
    intro g hg
    have hgr : selectionRowCount g.1 = r := (Finset.mem_filter.mp hg).2
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun k : Fin s => (finProdFinEquiv.symm (g.1 k)).1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcard : (Finset.univ.filter fun k : Fin s => (finProdFinEquiv.symm (g.1 k)).1 = a).card =
        r a := congrFun hgr a
    calc
      (∏ k ∈ Finset.univ.filter (fun k : Fin s => (finProdFinEquiv.symm (g.1 k)).1 = a),
          c (finProdFinEquiv.symm (g.1 k)).1)
          = ∏ _k ∈ Finset.univ.filter (fun k : Fin s => (finProdFinEquiv.symm (g.1 k)).1 = a),
              c a := Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      _ = c a ^ r a := by rw [Finset.prod_const, hcard]
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq :
      (Finset.univ.filter fun g : NondegSelection π s => selectionRowCount g.1 = r).card =
        Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } := by
    rw [Fintype.card_subtype]
  rw [hcard_eq]
  have hfac_rel :
      Nat.factorial s = Nat.multinomial Finset.univ r * ∏ a : Fin κ, Nat.factorial (r a) := by
    have hsum : ∑ a : Fin κ, r a = s := (Finset.mem_piAntidiag.mp hr).1
    have := Nat.multinomial_spec Finset.univ r
    rw [hsum, mul_comm] at this
    exact this.symm
  have hcnt := card_nondegSelection_fiber_mul_factorial π hr
  have hnat :
      Nat.factorial s * Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } =
        Nat.descFactorial L s * Nat.multinomial Finset.univ r := by
    calc
      Nat.factorial s * Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r }
          = Nat.multinomial Finset.univ r *
              (Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } *
                ∏ a : Fin κ, Nat.factorial (r a)) := by
            rw [hfac_rel]; ring
      _ = Nat.multinomial Finset.univ r * Nat.descFactorial L s := by rw [hcnt]
      _ = Nat.descFactorial L s * Nat.multinomial Finset.univ r := mul_comm _ _
  have hC :
      (Nat.factorial s : ℂ) *
          (Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } : ℂ) =
        (Nat.descFactorial L s : ℂ) * (Nat.multinomial Finset.univ r : ℂ) := by
    exact_mod_cast hnat
  calc
    (Nat.factorial s : ℂ) *
        ((Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } : ℂ) *
          ∏ a : Fin κ, c a ^ r a)
        = ((Nat.factorial s : ℂ) *
            (Fintype.card { g : NondegSelection π s // selectionRowCount g.1 = r } : ℂ)) *
            ∏ a : Fin κ, c a ^ r a := by ring
    _ = (Nat.descFactorial L s : ℂ) *
          ((Nat.multinomial Finset.univ r : ℂ) * ∏ a : Fin κ, c a ^ r a) := by
        rw [hC]; ring

/-- Total cardinality of nondegenerate multi-indices of degree `s`:
`#nondeg * s! = L.descFactorial s * κ^s`. -/
theorem card_nondegMultiIndex_mul_factorial {κ L s : ℕ} (π : Fin κ → Equiv.Perm (Fin L)) :
    ((Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
        (IsNondegMultiIndex π)).card * Nat.factorial s =
      Nat.descFactorial L s * κ ^ s := by
  have hcard :
      ((Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (IsNondegMultiIndex π)).card =
        Fintype.card (NondegSelection π s) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (nondegMultiIndexEquivSelection π s)
  rw [hcard]
  have hsum := sum_nondegSelection_prod_weight π (fun _ : Fin κ => (1 : ℂ)) (s := s)
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fin] at hsum
  have hsne : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hC : (Fintype.card (NondegSelection π s) : ℂ) * (Nat.factorial s : ℂ) =
      (Nat.descFactorial L s : ℂ) * (κ : ℂ) ^ s := by
    calc
      (Fintype.card (NondegSelection π s) : ℂ) * (Nat.factorial s : ℂ)
          = (Nat.descFactorial L s : ℂ) * ((κ : ℂ) ^ s / (Nat.factorial s : ℂ)) *
              (Nat.factorial s : ℂ) := by rw [hsum]
      _ = (Nat.descFactorial L s : ℂ) * (κ : ℂ) ^ s := by
            rw [mul_assoc, div_mul_cancel₀ _ hsne]
  exact_mod_cast hC

end Combinatorics

/-! ### Lemma 2: Randomization lemma (`lem:randlemma`) -/

section RandomizationMain

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Lemma 2 (Randomization lemma, `lem:randlemma`)** of Childs–Ostrander–Su (`arXiv:1805.08385`):
for any stage weights `q : Fin κ → ℝ`, stage permutations `π : Fin κ → Perm (Fin L)`, matrices
`H : Fin L → Matrix d d ℂ`, `λ ∈ ℂ`, and `s ∈ ℕ`, the `s`th-order nondegenerate term of the
average evolution `eq:avg` equals
`[(q₁ + ⋯ + q_κ) λ]^s / s! * ∑_{m₁,…,m_s pairwise distinct} H_{m₁} ⋯ H_{m_s}`.

Note: holds for arbitrary `s ∈ ℕ` (generalizing `0 < s ≤ L`) and arbitrary matrices `H_j`
(generalizing Hermitian `H_j`). -/
theorem randomization_lemma {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    avgNondegTerm q π H lam s =
      ((((∑ a : Fin κ, (q a : ℂ)) * lam) ^ s) / (Nat.factorial s : ℂ)) •
        ∑ m : Fin s ↪ Fin L, ((List.finRange s).map fun i => H (m i)).prod := by
  classical
  rw [avgNondegTerm_eq]
  simp_rw [stageNondegTerm_eq_sum_selection]
  rw [Finset.sum_comm]
  let w : NondegSelection π s → ℂ := fun g =>
    ∏ k : Fin s, ((q (finProdFinEquiv.symm (g.1 k)).1 : ℂ) * lam)
  let uOf (g : NondegSelection π s) : Fin s ↪ Fin L :=
    ⟨fun k => π (finProdFinEquiv.symm (g.1 k)).1 (finProdFinEquiv.symm (g.1 k)).2, g.2⟩
  have hinner : ∀ g : NondegSelection π s,
      (∑ σ : Equiv.Perm (Fin L),
        w g • ((List.finRange s).map fun k => H (σ (uOf g k))).prod) =
      (w g * (Nat.factorial (L - s) : ℂ)) •
        ∑ m : Fin s ↪ Fin L, ((List.finRange s).map fun k => H (m k)).prod := by
    intro g
    rw [← Finset.smul_sum]
    have hfib :
        (∑ σ : Equiv.Perm (Fin L), ((List.finRange s).map fun k => H (σ (uOf g k))).prod) =
        ∑ m : Fin s ↪ Fin L,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin L) =>
              (uOf g).trans σ.toEmbedding = m),
            ((List.finRange s).map fun k => H (σ (uOf g k))).prod := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin L) => (uOf g).trans σ.toEmbedding)
        (fun _ _ => Finset.mem_univ _)]
    rw [hfib, ← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin L) =>
        (uOf g).trans σ.toEmbedding = m),
        ((List.finRange s).map fun k => H (σ (uOf g k))).prod =
          ((List.finRange s).map fun k => H (m k)).prod := by
      intro σ hσ
      have hm := (Finset.mem_filter.mp hσ).2
      congr 1
      refine List.map_congr_left fun k _ => ?_
      have hmk : σ (uOf g k) = m k := by
        simpa [Function.Embedding.trans_apply] using congrFun (congrArg DFunLike.coe hm) k
      rw [hmk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin L) =>
          (uOf g).trans σ.toEmbedding = m).card = Nat.factorial (L - s) := by
      rw [← Fintype.card_subtype]
      have heq :
          { σ : Equiv.Perm (Fin L) // (uOf g).trans σ.toEmbedding = m } ≃
            { σ : Equiv.Perm (Fin L) // ∀ k : Fin s, σ (uOf g k) = m k } :=
        Equiv.subtypeEquivRight fun σ => by
          constructor
          · intro h k
            simpa [Function.Embedding.trans_apply] using congrFun (congrArg DFunLike.coe h) k
          · intro h
            apply Function.Embedding.ext
            intro k
            exact h k
      rw [Fintype.card_congr heq]
      exact card_perm_agree_on_embedding (uOf g) m
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ]
  have hrewrite :
      (∑ g : NondegSelection π s,
        ∑ σ : Equiv.Perm (Fin L),
          w g • ((List.finRange s).map fun k => H (σ (uOf g k))).prod) =
      ((∑ g : NondegSelection π s, w g) * (Nat.factorial (L - s) : ℂ)) •
        ∑ m : Fin s ↪ Fin L, ((List.finRange s).map fun k => H (m k)).prod := by
    simp_rw [hinner, ← Finset.sum_smul, Finset.sum_mul]
  change ((Nat.factorial L : ℂ)⁻¹) •
      (∑ g : NondegSelection π s,
        ∑ σ : Equiv.Perm (Fin L),
          w g • ((List.finRange s).map fun k => H (σ (uOf g k))).prod) = _
  rw [hrewrite, smul_smul]
  by_cases hsL : s ≤ L
  · have hwsum :
        (∑ g : NondegSelection π s, w g) =
          (Nat.descFactorial L s : ℂ) *
            ((((∑ a : Fin κ, (q a : ℂ)) * lam) ^ s) / (Nat.factorial s : ℂ)) := by
      have := sum_nondegSelection_prod_weight π (fun a : Fin κ => (q a : ℂ) * lam) (s := s)
      simpa only [w, ← Finset.sum_mul] using this
    rw [hwsum]
    congr 1
    have hdesc : Nat.descFactorial L s * Nat.factorial (L - s) = Nat.factorial L := by
      have h := Nat.descFactorial_mul_descFactorial (k := s) (m := L) (n := L) hsL
      rw [Nat.descFactorial_self, Nat.descFactorial_self] at h; linarith
    have hdescC : (Nat.descFactorial L s : ℂ) * (Nat.factorial (L - s) : ℂ) =
        (Nat.factorial L : ℂ) := by exact_mod_cast hdesc
    have hLne : (Nat.factorial L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
    calc
      (Nat.factorial L : ℂ)⁻¹ * ((Nat.descFactorial L s : ℂ) *
          (((∑ a : Fin κ, (q a : ℂ)) * lam) ^ s / (Nat.factorial s : ℂ)) *
          (Nat.factorial (L - s) : ℂ))
          = ((Nat.factorial L : ℂ)⁻¹ *
              ((Nat.descFactorial L s : ℂ) * (Nat.factorial (L - s) : ℂ))) *
              (((∑ a : Fin κ, (q a : ℂ)) * lam) ^ s / (Nat.factorial s : ℂ)) := by ring
      _ = (((∑ a : Fin κ, (q a : ℂ)) * lam) ^ s / (Nat.factorial s : ℂ)) := by
            rw [hdescC, inv_mul_cancel₀ hLne, one_mul]
  · push Not at hsL
    have hempty : IsEmpty (Fin s ↪ Fin L) := ⟨fun e => by
      have := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at this; omega⟩
    have hsum0 : (∑ m : Fin s ↪ Fin L, ((List.finRange s).map fun i => H (m i)).prod) = 0 :=
      Finset.sum_eq_zero fun m _ => (hempty.false m).elim
    rw [hsum0, smul_zero, smul_zero]

end RandomizationMain

end Papers.arxiv_1805_08385

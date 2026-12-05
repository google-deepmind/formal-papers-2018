module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hales, "Walter Talbot's thesis",
   arXiv:1805.06890 (v1), https://arxiv.org/abs/1805.06890. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_06890.SpechtPartitions

import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Irreducible Decomposition of $\mathrm{Herm}(V)$ for the Symmetric Group

This module formalizes the representation-theoretic core of Section 1 of Thomas Hales's synopsis
of Walter Talbot's 1934 thesis (`arXiv:1805.06890v1`, `talbot.tex:43-71`):

* Character and isomorphism decompositions of $\mathrm{Sym}^2(V_{\mathbb{R}})$ and
  $\Lambda^2(V_{\mathbb{R}})$ into real Specht modules via Young's rule (`TauCeti`), giving
  $\mathrm{Sym}^2(V_{\mathbb{R}}) \cong S^{(n)} \oplus S^{(n-1, 1)} \oplus S^{(n-2, 2)}$ for
  $n \ge 4$ and $\Lambda^2(V_{\mathbb{R}}) \cong S^{(n-2, 1, 1)}$ for $n \ge 3$.
* The main four-irreducible decomposition (`hermitianFDRep_stdComplex_iso`):
  $\mathrm{Herm}(V) \cong S^{(n)} \oplus S^{(n-1, 1)} \oplus S^{(n-2, 2)} \oplus S^{(n-2, 1, 1)}$
  for $n \ge 4$, together with the low-rank boundary decompositions at $n = 2$ and $n = 3$ and
  the $n = 4$ non-vacuity dimension and simplicity witnesses.
-/

@[expose] public section

open scoped BigOperators
open CategoryTheory YoungDiagram

namespace Papers.arxiv_1805_06890

/-! ### Irreducible Decomposition of $\mathrm{Sym}^2(V_{\mathbb{R}})$, $\Lambda^2(V_{\mathbb{R}})$,
and $\mathrm{Herm}(V)$ -/

section MainDecomposition

/-- Helper: characterizing `youngBlock (schreyerPartition n 2)` for `4 ≤ n`. -/
private theorem youngBlock_schreyerPartition_two_eq_one_iff {n : ℕ} (hn : 4 ≤ n) (j : Fin n) :
    (TauCeti.youngBlock (schreyerPartition n 2) j : ℕ) = 1 ↔
      j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
  set μ := schreyerPartition n 2
  have hsort : μ.parts.sort (· ≥ ·) = [n - 2, 2] := by
    simpa [μ] using sort_parts_schreyerPartition (d := n) (i := 2) le_rfl hn
  have hlen : (μ.parts.sort (· ≥ ·)).length = 2 := by rw [hsort]; rfl
  have hget : ∀ (k : ℕ) (hk : k < (μ.parts.sort (· ≥ ·)).length),
      (μ.parts.sort (· ≥ ·))[k] = [n - 2, 2].getD k 0 := fun k hk ↦ by
    rw [← List.getD_eq_getElem _ 0 hk, hsort]
  have hlt1 : 1 < (μ.parts.sort (· ≥ ·)).length := by omega
  have h0_lt : 0 < (μ.parts.sort (· ≥ ·)).get ⟨1, hlt1⟩ := by
    rw [List.get_eq_getElem, hget]; simp
  have h1_lt : 1 < (μ.parts.sort (· ≥ ·)).get ⟨1, hlt1⟩ := by
    rw [List.get_eq_getElem, hget]; simp
  have hp0 : TauCeti.youngBlocksEquiv μ ⟨⟨1, hlt1⟩, ⟨0, h0_lt⟩⟩ = ⟨n - 2, by omega⟩ := by
    apply Fin.ext
    rw [TauCeti.youngBlocksEquiv_apply, Fin.sum_univ_one, List.get_eq_getElem, hget]; simp
  have hp1 : TauCeti.youngBlocksEquiv μ ⟨⟨1, hlt1⟩, ⟨1, h1_lt⟩⟩ = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    rw [TauCeti.youngBlocksEquiv_apply, Fin.sum_univ_one, List.get_eq_getElem, hget]; simp; omega
  constructor
  · intro hj
    obtain ⟨⟨i, x⟩, rfl⟩ := (TauCeti.youngBlocksEquiv μ).surjective j
    rw [TauCeti.youngBlock_youngBlocksEquiv] at hj
    have hi : i = ⟨1, hlt1⟩ := Fin.ext hj
    subst hi
    have hget1 : (μ.parts.sort (· ≥ ·)).get ⟨1, hlt1⟩ = 2 := by
      rw [List.get_eq_getElem, hget]; rfl
    have hxlt : x.1 < 2 := Nat.lt_of_lt_of_eq x.2 hget1
    rcases (by omega : x.1 = 0 ∨ x.1 = 1) with hx0 | hx1
    · left; rw [show x = ⟨0, h0_lt⟩ from Fin.ext hx0, hp0]
    · right; rw [show x = ⟨1, h1_lt⟩ from Fin.ext hx1, hp1]
  · rintro (rfl | rfl)
    · rw [← hp0, TauCeti.youngBlock_youngBlocksEquiv]
    · rw [← hp1, TauCeti.youngBlock_youngBlocksEquiv]

/-- Helper: `youngSubgroup (schreyerPartition n 2)` is the stabilizer of `{n - 2, n - 1}`. -/
private theorem mem_youngSubgroup_schreyerPartition_two_iff {n : ℕ} (hn : 4 ≤ n)
    (w : Equiv.Perm (Fin n)) :
    w ∈ TauCeti.youngSubgroup (schreyerPartition n 2) ↔
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).map w.toEmbedding =
        {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
  have hlen : ((schreyerPartition n 2).parts.sort (· ≥ ·)).length = 2 := by
    rw [sort_parts_schreyerPartition (d := n) (i := 2) le_rfl hn]; rfl
  rw [TauCeti.mem_youngSubgroup_iff, funext_iff]
  constructor
  · intro hw
    ext x
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 : (TauCeti.youngBlock (schreyerPartition n 2) a : ℕ) = 1 :=
        (youngBlock_schreyerPartition_two_eq_one_iff hn a).mpr ha
      have h2 := congrArg Fin.val (hw a)
      simp only [Function.comp_apply] at h2
      exact (youngBlock_schreyerPartition_two_eq_one_iff hn (w a)).mp (h2.trans h1)
    · intro hx
      refine ⟨w⁻¹ x, ?_, w.apply_symm_apply x⟩
      have h1 : (TauCeti.youngBlock (schreyerPartition n 2) x : ℕ) = 1 :=
        (youngBlock_schreyerPartition_two_eq_one_iff hn x).mpr hx
      have h2 := congrArg Fin.val (hw (w⁻¹ x))
      rw [Function.comp_apply, show w (w⁻¹ x) = x from w.apply_symm_apply x] at h2
      exact (youngBlock_schreyerPartition_two_eq_one_iff hn (w⁻¹ x)).mp (h2.symm.trans h1)
  · intro hmap a
    apply Fin.ext
    have hlt1 : (TauCeti.youngBlock (schreyerPartition n 2) (w a) : ℕ) < 2 := by
      have := (TauCeti.youngBlock (schreyerPartition n 2) (w a)).2; omega
    have hlt2 : (TauCeti.youngBlock (schreyerPartition n 2) a : ℕ) < 2 := by
      have := (TauCeti.youngBlock (schreyerPartition n 2) a).2; omega
    have hiff : (TauCeti.youngBlock (schreyerPartition n 2) (w a) : ℕ) = 1 ↔
        (TauCeti.youngBlock (schreyerPartition n 2) a : ℕ) = 1 := by
      rw [youngBlock_schreyerPartition_two_eq_one_iff hn,
        youngBlock_schreyerPartition_two_eq_one_iff hn]
      have hm := Finset.ext_iff.mp hmap (w a)
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Equiv.toEmbedding_apply] at hm
      constructor
      · intro hwa
        obtain ⟨b, hb, hba⟩ := hm.mpr hwa
        exact (w.injective hba) ▸ hb
      · intro ha
        exact hm.mp ⟨a, ha, rfl⟩
    simp only [Function.comp_apply]; omega

/-- Helper: characterizing `youngBlock (hookPartition n 2)` for `4 ≤ n`. -/
private theorem youngBlock_hookPartition_two_cases {n : ℕ} (hn : 4 ≤ n) (j : Fin n) :
    ((TauCeti.youngBlock (hookPartition n 2) j : ℕ) = 1 ↔ j = ⟨n - 2, by omega⟩) ∧
    ((TauCeti.youngBlock (hookPartition n 2) j : ℕ) = 2 ↔ j = ⟨n - 1, by omega⟩) := by
  set μ := hookPartition n 2
  have hsort : μ.parts.sort (· ≥ ·) = [n - 2, 1, 1] := by
    simpa [μ] using sort_parts_hookPartition (d := n) (i := 2) (by omega)
  have hlen : (μ.parts.sort (· ≥ ·)).length = 3 := by rw [hsort]; rfl
  have hget : ∀ (k : ℕ) (hk : k < (μ.parts.sort (· ≥ ·)).length),
      (μ.parts.sort (· ≥ ·))[k] = [n - 2, 1, 1].getD k 0 := fun k hk ↦ by
    rw [← List.getD_eq_getElem _ 0 hk, hsort]
  have hlt1 : 1 < (μ.parts.sort (· ≥ ·)).length := by omega
  have hlt2 : 2 < (μ.parts.sort (· ≥ ·)).length := by omega
  have h0_1 : 0 < (μ.parts.sort (· ≥ ·)).get ⟨1, hlt1⟩ := by
    rw [List.get_eq_getElem, hget]; simp
  have h0_2 : 0 < (μ.parts.sort (· ≥ ·)).get ⟨2, hlt2⟩ := by
    rw [List.get_eq_getElem, hget]; simp
  have hp0 : TauCeti.youngBlocksEquiv μ ⟨⟨1, hlt1⟩, ⟨0, h0_1⟩⟩ = ⟨n - 2, by omega⟩ := by
    apply Fin.ext
    rw [TauCeti.youngBlocksEquiv_apply, Fin.sum_univ_one, List.get_eq_getElem, hget]; simp
  have hp1 : TauCeti.youngBlocksEquiv μ ⟨⟨2, hlt2⟩, ⟨0, h0_2⟩⟩ = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    rw [TauCeti.youngBlocksEquiv_apply, Fin.sum_univ_two]
    have hg0 : (μ.parts.sort (· ≥ ·)).get (Fin.castLE (by omega : 2 ≤ _) 0) = n - 2 := by
      rw [List.get_eq_getElem, hget]; rfl
    have hg1 : (μ.parts.sort (· ≥ ·)).get (Fin.castLE (by omega : 2 ≤ _) 1) = 1 := by
      rw [List.get_eq_getElem, hget]; rfl
    rw [hg0, hg1]; simp; omega
  have hget1 : (μ.parts.sort (· ≥ ·)).get ⟨1, hlt1⟩ = 1 := by
    rw [List.get_eq_getElem, hget]; rfl
  have hget2 : (μ.parts.sort (· ≥ ·)).get ⟨2, hlt2⟩ = 1 := by
    rw [List.get_eq_getElem, hget]; rfl
  constructor <;> constructor
  · intro hj
    obtain ⟨⟨i, x⟩, rfl⟩ := (TauCeti.youngBlocksEquiv μ).surjective j
    rw [TauCeti.youngBlock_youngBlocksEquiv] at hj
    have hi : i = ⟨1, hlt1⟩ := Fin.ext hj
    subst hi
    have hxlt : x.1 < 1 := Nat.lt_of_lt_of_eq x.2 hget1
    rw [show x = ⟨0, h0_1⟩ from Fin.ext (by omega), hp0]
  · rintro rfl; rw [← hp0, TauCeti.youngBlock_youngBlocksEquiv]
  · intro hj
    obtain ⟨⟨i, x⟩, rfl⟩ := (TauCeti.youngBlocksEquiv μ).surjective j
    rw [TauCeti.youngBlock_youngBlocksEquiv] at hj
    have hi : i = ⟨2, hlt2⟩ := Fin.ext hj
    subst hi
    have hxlt : x.1 < 1 := Nat.lt_of_lt_of_eq x.2 hget2
    rw [show x = ⟨0, h0_2⟩ from Fin.ext (by omega), hp1]
  · rintro rfl; rw [← hp1, TauCeti.youngBlock_youngBlocksEquiv]

/-- Helper: `youngSubgroup (hookPartition n 2)` fixes `n - 2` and `n - 1` pointwise. -/
private theorem mem_youngSubgroup_hookPartition_two_iff {n : ℕ} (hn : 4 ≤ n)
    (w : Equiv.Perm (Fin n)) :
    w ∈ TauCeti.youngSubgroup (hookPartition n 2) ↔
      w ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∧ w ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  set p₀ : Fin n := ⟨n - 2, by omega⟩
  set p₁ : Fin n := ⟨n - 1, by omega⟩
  have hlen : ((hookPartition n 2).parts.sort (· ≥ ·)).length = 3 := by
    rw [sort_parts_hookPartition (d := n) (i := 2) (by omega)]; rfl
  rw [TauCeti.mem_youngSubgroup_iff, funext_iff]
  constructor
  · intro hw
    have hc := fun x ↦ youngBlock_hookPartition_two_cases hn x
    constructor
    · have h2 := congrArg Fin.val (hw p₀)
      simp only [Function.comp_apply] at h2
      exact (hc (w p₀)).1.mp (h2.trans ((hc p₀).1.mpr rfl))
    · have h2 := congrArg Fin.val (hw p₁)
      simp only [Function.comp_apply] at h2
      exact (hc (w p₁)).2.mp (h2.trans ((hc p₁).2.mpr rfl))
  · rintro ⟨hw0, hw1⟩ a
    apply Fin.ext
    have hlt1 : (TauCeti.youngBlock (hookPartition n 2) (w a) : ℕ) < 3 := by
      have := (TauCeti.youngBlock (hookPartition n 2) (w a)).2; omega
    have hlt2 : (TauCeti.youngBlock (hookPartition n 2) a : ℕ) < 3 := by
      have := (TauCeti.youngBlock (hookPartition n 2) a).2; omega
    have hc := fun x ↦ youngBlock_hookPartition_two_cases hn x
    have h1 : (TauCeti.youngBlock (hookPartition n 2) (w a) : ℕ) = 1 ↔
        (TauCeti.youngBlock (hookPartition n 2) a : ℕ) = 1 := by
      rw [(hc (w a)).1, (hc a).1]
      exact ⟨fun h ↦ w.injective (h.trans hw0.symm), fun h ↦ by rw [h, hw0]⟩
    have h2 : (TauCeti.youngBlock (hookPartition n 2) (w a) : ℕ) = 2 ↔
        (TauCeti.youngBlock (hookPartition n 2) a : ℕ) = 2 := by
      rw [(hc (w a)).2, (hc a).2]
      exact ⟨fun h ↦ w.injective (h.trans hw1.symm), fun h ↦ by rw [h, hw1]⟩
    simp only [Function.comp_apply]; omega

/-- Helper: permutation character of `(n - 2, 2)` equals
`char (Sym² V_ℝ)`. -/
private theorem char_permutationModule_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModule (R := ℚ) (schreyerPartition n 2)).ρ.character σ : ℝ) =
      _root_.Representation.character (k := ℝ) (symBilinRep (stdRealRep n)) σ := by
  set p₀ : Fin n := ⟨n - 2, by omega⟩
  set p₁ : Fin n := ⟨n - 1, by omega⟩
  have hp₀₁ : p₀ ≠ p₁ := by intro h; have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
  set H := TauCeti.youngSubgroup (schreyerPartition n 2)
  let B₂ : Finset (Fin n) := {p₀, p₁}
  have hB₂ : B₂.card = 2 := Finset.card_pair hp₀₁
  let S₂ := {S : Finset (Fin n) // S.card = 2}
  let toS₂ : Equiv.Perm (Fin n) ⧸ H → S₂ := fun q ↦
    Quotient.liftOn' q (fun w : Equiv.Perm (Fin n) ↦
      (⟨B₂.map w.toEmbedding, by simp [hB₂]⟩ : S₂)) (by
      intro w₁ w₂ hrel
      rw [QuotientGroup.leftRel_apply] at hrel
      have hmem := (mem_youngSubgroup_schreyerPartition_two_iff hn (w₁⁻¹ * w₂)).mp hrel
      apply Subtype.ext
      calc B₂.map w₁.toEmbedding = (B₂.map (w₁⁻¹ * w₂).toEmbedding).map w₁.toEmbedding := by
            rw [hmem]
        _ = B₂.map w₂.toEmbedding := by
            rw [Finset.map_map]; congr 1; ext y; simp)
  have htoS₂_bij : Function.Bijective toS₂ := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn' with | h w₁ =>
      induction q₂ using Quotient.inductionOn' with | h w₂ =>
      have hmap : B₂.map w₁.toEmbedding = B₂.map w₂.toEmbedding := congrArg Subtype.val heq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, mem_youngSubgroup_schreyerPartition_two_iff hn]
      ext x
      have hx := Finset.ext_iff.mp hmap (w₁ x)
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply, B₂] at hx ⊢
      constructor
      · rintro ⟨a, ha, hwa⟩
        have h1 : w₁ x = w₂ a := by
          have := congrArg w₁ hwa; simpa using this.symm
        obtain ⟨b, hb, hbx⟩ := hx.mpr ⟨a, ha, h1.symm⟩
        exact (w₁.injective hbx) ▸ hb
      · intro hxmem
        obtain ⟨a, ha, hwa⟩ := hx.mp ⟨x, hxmem, rfl⟩
        exact ⟨a, ha, by apply w₁.injective; simpa using hwa⟩
    · rintro ⟨S, hS⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
      obtain ⟨w, hw0, hw1⟩ := perm_exists_pair hp₀₁ hab
      refine ⟨Quotient.mk'' w, Subtype.ext ?_⟩
      ext x
      simp [toS₂, B₂, hw0, hw1, eq_comm]
  have htoS₂_smul : ∀ (q : Equiv.Perm (Fin n) ⧸ H),
      (toS₂ (σ • q)).1 = (toS₂ q).1.map σ.toEmbedding := by
    intro q
    induction q using Quotient.inductionOn' with | h w =>
    change B₂.map (σ * w).toEmbedding = (B₂.map w.toEmbedding).map σ.toEmbedding
    rw [Finset.map_map]; congr 1
  let eFix : {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} ≃
      {S : S₂ // S.1.map σ.toEmbedding = S.1} :=
    Equiv.subtypeEquiv (Equiv.ofBijective toS₂ htoS₂_bij) (fun q ↦ by
      dsimp only [Equiv.ofBijective_apply]
      constructor
      · intro hq
        rw [← htoS₂_smul q, hq]
      · intro hS
        exact htoS₂_bij.1 (Subtype.ext ((htoS₂_smul q).trans hS)))
  let F : Finset (Fin n) := Finset.univ.filter fun a ↦ σ a = a
  let F₂ : Finset (Fin n) := Finset.univ.filter fun a ↦ (σ ^ 2) a = a
  let P_fix : Finset (Fin n × Fin n) := F.offDiag
  let P_swap : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ σ p.1 = p.2 ∧ σ p.2 = p.1
  let P : Finset (Fin n × Fin n) := P_fix ∪ P_swap
  have hdisj : Disjoint P_fix P_swap := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [P_fix, Finset.mem_offDiag, F, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [P_swap, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact h2.1 (h1.1.symm.trans h2.2.1)
  have hP_swap_card : P_swap.card = (F₂ \ F).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [P_swap, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sdiff, F₂, F, Finset.mem_filter, Finset.mem_univ, true_and,
        sq, Equiv.Perm.mul_apply]
      exact ⟨by rw [hp.2.1, hp.2.2], fun ha ↦ hp.1 (ha.symm.trans hp.2.1)⟩
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
      dsimp at ha; subst ha
      simp only [P_swap, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Prod.ext rfl (h1.2.1.symm.trans h2.2.1)
    · intro a ha
      simp only [Finset.mem_sdiff, F₂, F, Finset.mem_filter, Finset.mem_univ, true_and,
        sq, Equiv.Perm.mul_apply] at ha
      exact ⟨(a, σ a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ ha.2 h.symm, rfl, ha.1⟩, rfl⟩
  have hF_sub : F ⊆ F₂ := by
    intro a ha
    simp only [F, F₂, Finset.mem_filter, Finset.mem_univ, true_and, sq,
      Equiv.Perm.mul_apply] at ha ⊢
    rw [ha, ha]
  let Sfix : Finset S₂ := Finset.univ.filter fun S : S₂ ↦ S.1.map σ.toEmbedding = S.1
  have hdouble : P.card = 2 * Sfix.card := by
    let pairToS₂ : Fin n × Fin n → S₂ := fun p ↦
      if h : p.1 ≠ p.2 then ⟨{p.1, p.2}, Finset.card_pair h⟩ else ⟨B₂, hB₂⟩
    have hmap_mem : ∀ p ∈ P, pairToS₂ p ∈ Sfix := by
      rintro ⟨a, b⟩ hp
      have hab : a ≠ b ∧ ((σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)) := by
        simp only [P, Finset.mem_union, P_fix, Finset.mem_offDiag, F, P_swap, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        rcases hp with ⟨ha, hb, hab⟩ | ⟨hab, h1, h2⟩
        · exact ⟨hab, Or.inl ⟨ha, hb⟩⟩
        · exact ⟨hab, Or.inr ⟨h1, h2⟩⟩
      simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and, pairToS₂, dite_eq_left hab.1]
      ext x
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
      rcases hab.2 with ⟨ha, hb⟩ | ⟨h1, h2⟩
      · constructor
        · rintro ⟨y, rfl | rfl, rfl⟩
          · left; exact ha
          · right; exact hb
        · rintro (hx | hx)
          · exact ⟨a, Or.inl rfl, hx ▸ ha⟩
          · exact ⟨b, Or.inr rfl, hx ▸ hb⟩
      · constructor
        · rintro ⟨y, rfl | rfl, rfl⟩
          · right; exact h1
          · left; exact h2
        · rintro (hx | hx)
          · exact ⟨b, Or.inr rfl, hx ▸ h2⟩
          · exact ⟨a, Or.inl rfl, hx ▸ h1⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap_mem]
    have hfib : ∀ S ∈ Sfix, (P.filter fun p ↦ pairToS₂ p = S).card = 2 := by
      rintro ⟨S, hS⟩ hSfix
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
      simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and] at hSfix
      have ha_mem : σ a = a ∨ σ a = b := by
        have := (Finset.ext_iff.mp hSfix (σ a)).mp (by simp)
        simpa using this
      have hb_mem : σ b = a ∨ σ b = b := by
        have := (Finset.ext_iff.mp hSfix (σ b)).mp (by simp)
        simpa using this
      have hcases : (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) := by
        rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
        · exact absurd (σ.injective (ha.trans hb.symm)) hab
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (σ.injective (ha.trans hb.symm)) hab
      have hset : P.filter (fun p ↦ pairToS₂ p = ⟨{a, b}, Finset.card_pair hab⟩) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hp, heq⟩
          have hxy : x ≠ y := by
            simp only [P, Finset.mem_union, P_fix, Finset.mem_offDiag, P_swap,
              Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases hp with ⟨_, _, h⟩ | ⟨h, _⟩ <;> exact h
          dsimp only [pairToS₂] at heq
          rw [dite_eq_left hxy] at heq
          have heq' : ({x, y} : Finset (Fin n)) = {a, b} := congrArg Subtype.val heq
          have hx := (Finset.ext_iff.mp heq' x).mp (by simp)
          have hy := (Finset.ext_iff.mp heq' y).mp (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine ⟨?_, by simp [pairToS₂, hab]⟩
            simp only [P, Finset.mem_union, P_fix, Finset.mem_offDiag, F, P_swap,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2, hab⟩
            · exact Or.inr ⟨hab, h1, h2⟩
          · refine ⟨?_, by simp [pairToS₂, hab.symm, Finset.pair_comm]⟩
            simp only [P, Finset.mem_union, P_fix, Finset.mem_offDiag, F, P_swap,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h2, h1, hab.symm⟩
            · exact Or.inr ⟨hab.symm, h2, h1⟩
      rw [hset, Finset.card_pair (by intro h; exact hab (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP_card : P.card = F.card * F.card - F.card + (F₂.card - F.card) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.offDiag_card, hP_swap_card,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub]
  have hcard_eq : Nat.card {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} = Sfix.card := by
    rw [Nat.card_congr eFix, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hF_le : F.card ≤ F.card * F.card := Nat.le_mul_self F.card
  have hF_le2 : F.card ≤ F₂.card := Finset.card_le_card hF_sub
  have htwo_nat : 2 * Nat.card {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} =
      F.card * F.card - F.card + (F₂.card - F.card) := by
    rw [hcard_eq, ← hdouble, hP_card]
  have htwo_real : 2 * (Nat.card {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} : ℝ) =
      ((F.card : ℝ) - 1) ^ 2 + ((F₂.card : ℝ) - 1) := by
    have hz : (2 * Nat.card {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} : ℝ) =
        ((F.card * F.card - F.card + (F₂.card - F.card) : ℕ) : ℝ) := by
      exact_mod_cast htwo_nat
    rw [Nat.cast_add, Nat.cast_sub hF_le, Nat.cast_sub hF_le2, Nat.cast_mul] at hz
    linarith
  have hstd : ∀ w : Equiv.Perm (Fin n),
      (stdRealRep n).character w = ((Finset.univ.filter fun a : Fin n ↦ w a = a).card : ℝ) - 1 := by
    intro w
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    rw [congrFun (_root_.Representation.char_iso (stdRealRepEquivStandardRep n)) w,
      TauCeti.char_standardRepresentation, char_ofMulAction_fin_eq_card_fixed]
  rw [TauCeti.char_permutationModule, Rat.cast_natCast, char_symBilinRep, hstd σ, hstd (σ ^ 2)]
  have hFdef : (F.card : ℝ) = ((Finset.univ.filter fun a : Fin n ↦ σ a = a).card : ℝ) := rfl
  have hF2def : (F₂.card : ℝ) =
      ((Finset.univ.filter fun a : Fin n ↦ (σ ^ 2) a = a).card : ℝ) := rfl
  rw [← hFdef, ← hF2def]
  linarith

/-- Helper: permutation character of `(n - 2, 1, 1)` equals `f₁(σ) * (f₁(σ) - 1)`. -/
private theorem char_permutationModule_hookPartition_two {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModule (R := ℚ) (hookPartition n 2)).ρ.character σ : ℝ) =
      ((stdRealRep n).character σ + 1) * (stdRealRep n).character σ := by
  set p₀ : Fin n := ⟨n - 2, by omega⟩
  set p₁ : Fin n := ⟨n - 1, by omega⟩
  have hp₀₁ : p₀ ≠ p₁ := by intro h; have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
  set H := TauCeti.youngSubgroup (hookPartition n 2)
  let Pairs := {p : Fin n × Fin n // p.1 ≠ p.2}
  let toP : Equiv.Perm (Fin n) ⧸ H → Pairs := fun q ↦
    Quotient.liftOn' q (fun w : Equiv.Perm (Fin n) ↦
      (⟨(w p₀, w p₁), fun h ↦ hp₀₁ (w.injective h)⟩ : Pairs)) (by
      intro w₁ w₂ hrel
      rw [QuotientGroup.leftRel_apply] at hrel
      obtain ⟨h0, h1⟩ := (mem_youngSubgroup_hookPartition_two_iff hn (w₁⁻¹ * w₂)).mp hrel
      apply Subtype.ext
      simp only [Equiv.Perm.mul_apply] at h0 h1
      exact Prod.ext (by simpa using (congrArg w₁ h0).symm) (by simpa using (congrArg w₁ h1).symm))
  have htoP_bij : Function.Bijective toP := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn' with | h w₁ =>
      induction q₂ using Quotient.inductionOn' with | h w₂ =>
      have hp := congrArg Subtype.val heq
      dsimp [toP] at hp
      have h0 : w₁ p₀ = w₂ p₀ := congrArg Prod.fst hp
      have h1 : w₁ p₁ = w₂ p₁ := congrArg Prod.snd hp
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, mem_youngSubgroup_hookPartition_two_iff hn]
      exact ⟨by rw [Equiv.Perm.mul_apply, ← h0]; exact w₁.symm_apply_apply p₀,
        by rw [Equiv.Perm.mul_apply, ← h1]; exact w₁.symm_apply_apply p₁⟩
    · rintro ⟨⟨a, b⟩, hab⟩
      obtain ⟨w, hw0, hw1⟩ := perm_exists_pair hp₀₁ hab
      exact ⟨Quotient.mk'' w, Subtype.ext (Prod.ext hw0 hw1)⟩
  have htoP_smul : ∀ (q : Equiv.Perm (Fin n) ⧸ H),
      (toP (σ • q)).1 = (σ (toP q).1.1, σ (toP q).1.2) := by
    intro q
    induction q using Quotient.inductionOn' with | h w =>
    rfl
  let F : Finset (Fin n) := Finset.univ.filter fun a ↦ σ a = a
  let e1 : {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} ≃
      {p : Pairs // σ p.1.1 = p.1.1 ∧ σ p.1.2 = p.1.2} :=
    Equiv.subtypeEquiv (Equiv.ofBijective toP htoP_bij) (fun q ↦ by
      dsimp only [Equiv.ofBijective_apply]
      constructor
      · intro hq
        have h := congrArg Subtype.val (congrArg toP hq)
        rw [htoP_smul] at h
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩
        exact htoP_bij.1 (Subtype.ext ((htoP_smul q).trans (Prod.ext h1 h2))))
  let eFix : {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} ≃ {p : Fin n × Fin n // p ∈ F.offDiag} :=
    e1.trans
    { toFun := fun ⟨⟨p, hp⟩, hfix⟩ ↦
        ⟨p, Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix.2⟩, hp⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        let h := Finset.mem_offDiag.mp hp
        ⟨⟨p, h.2.2⟩, ⟨(Finset.mem_filter.mp h.1).2, (Finset.mem_filter.mp h.2.1).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card {q : Equiv.Perm (Fin n) ⧸ H // σ • q = q} = F.card * F.card - F.card := by
    rw [Nat.card_congr eFix, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card]
  have hF_le : F.card ≤ F.card * F.card := Nat.le_mul_self F.card
  have hstd : (stdRealRep n).character σ = (F.card : ℝ) - 1 := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    rw [congrFun (_root_.Representation.char_iso (stdRealRepEquivStandardRep n)) σ,
      TauCeti.char_standardRepresentation, char_ofMulAction_fin_eq_card_fixed]
  rw [TauCeti.char_permutationModule, Rat.cast_natCast, hcard, Nat.cast_sub hF_le, Nat.cast_mul,
    hstd]
  ring

/-- Helper: dominance bound `∑ r < k, rowLen l r ≥ ∑ r < k, rowLen ν r`. -/
private theorem sum_rowLen_ge_of_dominates {n : ℕ} {l ν : n.Partition} (h : l.Dominates ν)
    (k : ℕ) :
    ∑ r ∈ Finset.range k, (ofPartition ν).rowLen r ≤
      ∑ r ∈ Finset.range k, (ofPartition l).rowLen r := by
  have hdom := Nat.Partition.dominates_iff.mp h k
  rwa [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst] at hdom

/-- Helper: partitions dominating `(n - 2, 2)` for `4 ≤ n`. -/
private theorem dominates_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n) {l : n.Partition}
    (h : l.Dominates (schreyerPartition n 2)) :
    l = Nat.Partition.indiscrete n ∨ l = hookPartition n 1 ∨ l = schreyerPartition n 2 := by
  have h1 := sum_rowLen_ge_of_dominates h 1
  have h2 := sum_rowLen_ge_of_dominates h 2
  rw [Finset.sum_range_one, Finset.sum_range_one,
    rowLen_ofPartition_schreyerPartition_zero le_rfl hn] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    rowLen_ofPartition_schreyerPartition_zero le_rfl hn,
    rowLen_ofPartition_schreyerPartition_one le_rfl hn] at h2
  have htot : (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 ≤ n := by
    have := YoungDiagram.sum_range_rowLen_eq_card_filter_fst (ofPartition l) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at this
    calc (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1
        = ((ofPartition l).cells.filter fun c ↦ c.1 < 2).card := this
      _ ≤ (ofPartition l).cells.card := Finset.card_filter_le _ _
      _ = n := YoungDiagram.card_ofPartition l
  have hcol : (ofPartition l).colLen 0 ≤ 2 := by
    by_contra hgt
    have hmem : (2, 0) ∈ ofPartition l := (YoungDiagram.mem_iff_lt_colLen).mpr (by omega)
    have hfilt := YoungDiagram.sum_range_rowLen_eq_card_filter_fst (ofPartition l) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hfilt
    have hsub : ((ofPartition l).cells.filter fun c ↦ c.1 < 2) ⊂ (ofPartition l).cells :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
        have h20 : (2, 0) ∈ (ofPartition l).cells.filter fun c ↦ c.1 < 2 := by
          rw [heq]; simpa [YoungDiagram.mem_cells] using hmem
        simp at h20⟩
    have hlt : (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 < n := by
      calc (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1
          = ((ofPartition l).cells.filter fun c ↦ c.1 < 2).card := hfilt
        _ < (ofPartition l).cells.card := Finset.card_lt_card hsub
        _ = n := YoungDiagram.card_ofPartition l
    omega
  have hr01 : (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 = n := by omega
  have hr2 : (ofPartition l).rowLen 2 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hcol
  rcases (by omega : (ofPartition l).rowLen 0 = n ∨ (ofPartition l).rowLen 0 = n - 1 ∨
      (ofPartition l).rowLen 0 = n - 2) with hr0 | hr0 | hr0
  · left
    refine partition_ext_three_rows (by omega) ?_ ?_ ?_ ?_
    · rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by omega)]; simp
    · rw [rowLen_indiscrete_of_pos (by omega)]; simpa using hr0
    · rw [rowLen_indiscrete_of_pos (by omega)]
      simp only [one_ne_zero, ↓reduceIte]; omega
    · rw [rowLen_indiscrete_of_pos (by omega)]; simp [hr2]
  · right; left
    refine partition_ext_three_rows (by omega) ?_ ?_ ?_ ?_
    · rw [colLen_zero_ofPartition_hookPartition (by omega)]; omega
    · rw [rowLen_hookPartition_one (by omega)]; simpa using hr0
    · rw [rowLen_hookPartition_one (by omega)]
      simp only [one_ne_zero, ↓reduceIte]; omega
    · rw [rowLen_hookPartition_one (by omega)]; simp [hr2]
  · right; right
    refine partition_ext_three_rows (by omega) ?_ ?_ ?_ ?_
    · rw [colLen_zero_ofPartition_schreyerPartition le_rfl hn]; omega
    · rw [rowLen_schreyerPartition_two hn]; simpa using hr0
    · rw [rowLen_schreyerPartition_two hn]
      simp only [one_ne_zero, ↓reduceIte]; omega
    · rw [rowLen_schreyerPartition_two hn]; simp [hr2]

/-- Helper: partitions dominating `(n - 2, 1, 1)` for `4 ≤ n`. -/
private theorem dominates_hookPartition_two {n : ℕ} (hn : 4 ≤ n) {l : n.Partition}
    (h : l.Dominates (hookPartition n 2)) :
    l = Nat.Partition.indiscrete n ∨ l = hookPartition n 1 ∨
      l = schreyerPartition n 2 ∨ l = hookPartition n 2 := by
  have h1 := sum_rowLen_ge_of_dominates h 1
  have h2 := sum_rowLen_ge_of_dominates h 2
  have h3 := sum_rowLen_ge_of_dominates h 3
  rw [Finset.sum_range_one, Finset.sum_range_one, rowLen_hookPartition_two (by omega)] at h1
  simp only [↓reduceIte] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    rowLen_hookPartition_two (by omega), rowLen_hookPartition_two (by omega)] at h2
  simp only [↓reduceIte, one_ne_zero, true_or] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rowLen_hookPartition_two (by omega), rowLen_hookPartition_two (by omega),
    rowLen_hookPartition_two (by omega)] at h3
  simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, true_or, or_true] at h3
  have htot :
      (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 + (ofPartition l).rowLen 2 ≤ n := by
    have := YoungDiagram.sum_range_rowLen_eq_card_filter_fst (ofPartition l) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at this
    calc (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 + (ofPartition l).rowLen 2
        = ((ofPartition l).cells.filter fun c ↦ c.1 < 3).card := this
      _ ≤ (ofPartition l).cells.card := Finset.card_filter_le _ _
      _ = n := YoungDiagram.card_ofPartition l
  have hcol : (ofPartition l).colLen 0 ≤ 3 := by
    by_contra hgt
    have hmem : (3, 0) ∈ ofPartition l := (YoungDiagram.mem_iff_lt_colLen).mpr (by omega)
    have hfilt := YoungDiagram.sum_range_rowLen_eq_card_filter_fst (ofPartition l) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hfilt
    have hsub : ((ofPartition l).cells.filter fun c ↦ c.1 < 3) ⊂ (ofPartition l).cells :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
        have h30 : (3, 0) ∈ (ofPartition l).cells.filter fun c ↦ c.1 < 3 := by
          rw [heq]; simpa [YoungDiagram.mem_cells] using hmem
        simp at h30⟩
    have hlt :
        (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 + (ofPartition l).rowLen 2 < n := by
      calc (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 + (ofPartition l).rowLen 2
          = ((ofPartition l).cells.filter fun c ↦ c.1 < 3).card := hfilt
        _ < (ofPartition l).cells.card := Finset.card_lt_card hsub
        _ = n := YoungDiagram.card_ofPartition l
    omega
  have hr012 :
      (ofPartition l).rowLen 0 + (ofPartition l).rowLen 1 + (ofPartition l).rowLen 2 = n := by
    omega
  have ha12 : (ofPartition l).rowLen 2 ≤ (ofPartition l).rowLen 1 :=
    YoungDiagram.rowLen_anti (ofPartition l) 1 2 (by omega)
  rcases (by omega : (ofPartition l).rowLen 0 = n ∨ (ofPartition l).rowLen 0 = n - 1 ∨
      ((ofPartition l).rowLen 0 = n - 2 ∧ (ofPartition l).rowLen 1 = 2) ∨
      ((ofPartition l).rowLen 0 = n - 2 ∧ (ofPartition l).rowLen 1 = 1)) with
    hr0 | hr0 | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
  · left
    refine partition_ext_three_rows hcol ?_ ?_ ?_ ?_
    · rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by omega)]; simp
    · rw [rowLen_indiscrete_of_pos (by omega)]; simpa using hr0
    · rw [rowLen_indiscrete_of_pos (by omega)]
      simp only [one_ne_zero, ↓reduceIte]; omega
    · rw [rowLen_indiscrete_of_pos (by omega)]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]; omega
  · right; left
    refine partition_ext_three_rows hcol ?_ ?_ ?_ ?_
    · rw [colLen_zero_ofPartition_hookPartition (by omega)]; omega
    · rw [rowLen_hookPartition_one (by omega)]; simpa using hr0
    · rw [rowLen_hookPartition_one (by omega)]
      simp only [one_ne_zero, ↓reduceIte]; omega
    · rw [rowLen_hookPartition_one (by omega)]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; omega
  · right; right; left
    refine partition_ext_three_rows hcol ?_ ?_ ?_ ?_
    · rw [colLen_zero_ofPartition_schreyerPartition le_rfl hn]; omega
    · rw [rowLen_schreyerPartition_two hn]; simpa using hr0
    · rw [rowLen_schreyerPartition_two hn]; simpa using hr1
    · rw [rowLen_schreyerPartition_two hn]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; omega
  · right; right; right
    refine partition_ext_three_rows hcol ?_ ?_ ?_ ?_
    · rw [colLen_zero_ofPartition_hookPartition (by omega)]
    · rw [rowLen_hookPartition_two (by omega)]; simpa using hr0
    · rw [rowLen_hookPartition_two (by omega)]; simpa using hr1
    · rw [rowLen_hookPartition_two (by omega)]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_true, ↓reduceIte]; omega

/-- Helper: in any SSYT `T` with `k` zeros in total, all zeros lie in row `0`, and `T 0 j = 0` iff
`j < k` (for `j < μ.rowLen 0`). -/
private theorem ssyt_row_zero_eq_zero_iff {μ : YoungDiagram} (T : _root_.SemistandardYoungTableau μ)
    {k : ℕ} (hk : SemistandardYoungTableau.content T 0 = k) {j : ℕ} (hj : j < μ.rowLen 0) :
    T 0 j = 0 ↔ j < k := by
  have hzero_cells : (μ.cells.filter fun c ↦ T c.1 c.2 = 0) =
      ((Finset.range (μ.rowLen 0)).image (0, ·)).filter fun c ↦ T c.1 c.2 = 0 := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, h0⟩
      have hr : r = 0 := Nat.eq_zero_of_le_zero (h0 ▸ SemistandardYoungTableau.le_entry T hmem)
      subst hr
      exact ⟨⟨c, YoungDiagram.mem_iff_lt_rowLen.mp hmem, rfl, rfl⟩, h0⟩
    · rintro ⟨⟨c', hc', rfl, rfl⟩, h0⟩
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hc', h0⟩
  have hk_card : ((Finset.range (μ.rowLen 0)).filter fun c ↦ T 0 c = 0).card = k := by
    rw [← hk, SemistandardYoungTableau.content_apply, hzero_cells]
    refine Finset.card_bij (fun c _ ↦ (0, c)) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Prod.mk.injEq] at hc ⊢
      exact ⟨⟨c, hc.1, trivial, rfl⟩, hc.2⟩
    · intro _ _ _ _ h; exact congrArg Prod.snd h
    · rintro ⟨r, c⟩ hc
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hc
      obtain ⟨⟨c', hc', rfl, rfl⟩, h0⟩ := hc
      exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', h0⟩, rfl⟩
  constructor
  · intro hj0
    have hsub : Finset.range (j + 1) ⊆ (Finset.range (μ.rowLen 0)).filter fun c ↦ T 0 c = 0 := by
      intro c hc
      rw [Finset.mem_range] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hle := T.row_weak_of_le (show c ≤ j by omega) (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, hk_card] at hle
    omega
  · intro hjk
    by_contra hne
    have hsub : ((Finset.range (μ.rowLen 0)).filter fun c ↦ T 0 c = 0) ⊆ Finset.range j := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
      by_contra hge
      have hle := T.row_weak_of_le (show j ≤ c by omega) (YoungDiagram.mem_iff_lt_rowLen.mpr hc.1)
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, hk_card] at hle
    omega

/-- Helper: every entry of a tableau has positive content. -/
private theorem ssyt_content_pos {μ : YoungDiagram} (T : _root_.SemistandardYoungTableau μ)
    {i j : ℕ} (h : (i, j) ∈ μ) : 0 < SemistandardYoungTableau.content T (T i j) := by
  rw [SemistandardYoungTableau.content_apply]
  exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr
    ⟨by simpa [YoungDiagram.mem_cells] using h, rfl⟩⟩

/-- Helper: filtering `Finset.range m` by an impossible value yields `∅`. -/
private theorem filter_range_eq_empty_of_ne {m : ℕ} {f : ℕ → ℕ} {v : ℕ}
    (h : ∀ c < m, f c ≠ v) : (Finset.range m).filter (fun c ↦ f c = v) = ∅ := by
  ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  exact h c

/-- Helper: `K_{(n), (n-2, 2)} = 1` for `4 ≤ n`. -/
private theorem kostka_indiscrete_schreyer2 {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.kostkaNumber (Nat.Partition.indiscrete n) (schreyerPartition n 2) = 1 := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def, Nat.card_eq_one_iff_unique]
  let T₀ : _root_.SemistandardYoungTableau (ofPartition (Nat.Partition.indiscrete n)) :=
    { entry := fun i j ↦ if i = 0 ∧ j < n then (if j < n - 2 then 0 else 1) else 0
      row_weak' := fun {i j1 j2} hj hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_indiscrete_of_pos (by omega)] at hmem
        split_ifs at hmem ⊢ <;> omega
      col_strict' := fun {i1 i2 j} hi hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_indiscrete_of_pos (by omega)] at hmem
        split_ifs at hmem <;> omega
      zeros' := fun {i j} hnot ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_indiscrete_of_pos (by omega)] at hnot
        split_ifs at hnot ⊢ <;> omega }
  have hT₀_app : ∀ i j, T₀ i j = if i = 0 ∧ j < n then (if j < n - 2 then 0 else 1) else 0 :=
    fun _ _ ↦ rfl
  have hT₀ :
      ⇑(SemistandardYoungTableau.content T₀) = (ofPartition (schreyerPartition n 2)).rowLen := by
    funext k
    rw [SemistandardYoungTableau.content_apply, rowLen_schreyerPartition_two hn,
      cells_indiscrete (by omega), Finset.filter_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
    rcases k with _ | _ | k
    · have : (Finset.range n).filter (fun c ↦ T₀ 0 c = 0) = Finset.range (n - 2) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, hT₀_app]
        by_cases h1 : c < n - 2 <;> by_cases h3 : c < n <;> simp [h1, h3]; omega
      rw [this, Finset.card_range]; simp
    · have : (Finset.range n).filter (fun c ↦ T₀ 0 c = 1) = Finset.Ico (n - 2) n := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hT₀_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c < n <;> simp [h1, h2] <;> omega
      rw [this, Nat.card_Ico]; simp; omega
    · rw [filter_range_eq_empty_of_ne (fun c hc ↦ by
        rw [hT₀_app]; simp only [true_and, hc, ↓reduceIte]; split_ifs <;> simp),
        Finset.card_empty]; simp
  refine ⟨⟨fun T₁ T₂ ↦ Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)⟩, ⟨⟨T₀, hT₀⟩⟩⟩
  have hval : ∀ (T : {T : _root_.SemistandardYoungTableau
      (ofPartition (Nat.Partition.indiscrete n)) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition (schreyerPartition n 2)).rowLen}),
      T.1 i j = T₀ i j := by
    intro T
    by_cases hmem : (i, j) ∈ ofPartition (Nat.Partition.indiscrete n)
    · have hij := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_indiscrete_of_pos (by omega)] at hij
      have hi : i = 0 := by by_contra hne; simp [hne] at hij
      subst hi; simp only [↓reduceIte] at hij
      have hk0 : SemistandardYoungTableau.content T.1 0 = n - 2 := by
        have := congrFun T.2 0; rwa [rowLen_schreyerPartition_two hn] at this
      have hpos := ssyt_content_pos T.1 hmem
      rw [congrFun T.2 (T.1 0 j), rowLen_schreyerPartition_two hn] at hpos
      have hle1 : T.1 0 j ≤ 1 := by by_contra hgt; split_ifs at hpos <;> omega
      have hiff := ssyt_row_zero_eq_zero_iff T.1 hk0
        (by rw [rowLen_indiscrete_of_pos (by omega)]; simpa)
      rw [hT₀_app]; split_ifs <;> omega
    · rw [T.1.zeros hmem, T₀.zeros hmem]
  rw [hval T₁, hval T₂]

/-- Helper: `K_{(n-1, 1), (n-2, 2)} = 1` for `4 ≤ n`. -/
private theorem kostka_hook1_schreyer2 {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.kostkaNumber (hookPartition n 1) (schreyerPartition n 2) = 1 := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def, Nat.card_eq_one_iff_unique]
  let T₀ : _root_.SemistandardYoungTableau (ofPartition (hookPartition n 1)) :=
    { entry := fun i j ↦
        if i = 0 ∧ j < n - 1 then (if j < n - 2 then 0 else 1)
        else if i = 1 ∧ j = 0 then 1 else 0
      row_weak' := fun {i j1 j2} hj hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)] at hmem
        split_ifs at hmem ⊢ <;> omega
      col_strict' := fun {i1 i2 j} hi hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)] at hmem
        split_ifs at hmem ⊢ <;> omega
      zeros' := fun {i j} hnot ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)] at hnot
        split_ifs at hnot ⊢ <;> omega }
  have hT₀_app : ∀ i j, T₀ i j =
      if i = 0 ∧ j < n - 1 then (if j < n - 2 then 0 else 1)
      else if i = 1 ∧ j = 0 then 1 else 0 := fun _ _ ↦ rfl
  have hnotmem : (1, 0) ∉ (Finset.range (n - 1)).image (0, ·) := by simp
  have hT₀ :
      ⇑(SemistandardYoungTableau.content T₀) = (ofPartition (schreyerPartition n 2)).rowLen := by
    funext k
    rw [SemistandardYoungTableau.content_apply, rowLen_schreyerPartition_two hn,
      cells_hookPartition_one (by omega), Finset.filter_insert]
    rcases k with _ | _ | k
    · have h10 : T₀ 1 0 ≠ 0 := by rw [hT₀_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 1)).filter (fun c ↦ T₀ 0 c = 0) = Finset.range (n - 2) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, hT₀_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c < n - 1 <;> simp [h1, h2]; omega
      rw [this, Finset.card_range]; simp
    · have h10 : T₀ 1 0 = 1 := by rw [hT₀_app]; simp
      rw [ite_eq_left h10,
        Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1),
        Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 1)).filter (fun c ↦ T₀ 0 c = 1) = {n - 2} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hT₀_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c = n - 2 <;> by_cases h3 : c < n - 1 <;>
          simp [h1, h2, h3] <;> omega
      rw [this, Finset.card_singleton]; simp
    · have h10 : T₀ 1 0 ≠ k + 2 := by rw [hT₀_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      rw [filter_range_eq_empty_of_ne (fun c hc ↦ by
        rw [hT₀_app]; simp only [true_and, hc, ↓reduceIte]; split_ifs <;> simp),
        Finset.card_empty]; simp
  refine ⟨⟨fun T₁ T₂ ↦ Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)⟩, ⟨⟨T₀, hT₀⟩⟩⟩
  have hval : ∀ (T : {T : _root_.SemistandardYoungTableau (ofPartition (hookPartition n 1)) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition (schreyerPartition n 2)).rowLen}),
      T.1 i j = T₀ i j := by
    intro T
    by_cases hmem : (i, j) ∈ ofPartition (hookPartition n 1)
    · have hpos := ssyt_content_pos T.1 hmem
      rw [congrFun T.2 (T.1 i j), rowLen_schreyerPartition_two hn] at hpos
      have hle1 : T.1 i j ≤ 1 := by by_contra hgt; split_ifs at hpos <;> omega
      have hge := SemistandardYoungTableau.le_entry T.1 hmem
      have hij := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_hookPartition_one (by omega)] at hij
      rcases i with _ | _ | i
      · simp only [↓reduceIte] at hij
        have hk0 : SemistandardYoungTableau.content T.1 0 = n - 2 := by
          have := congrFun T.2 0; rwa [rowLen_schreyerPartition_two hn] at this
        have hiff := ssyt_row_zero_eq_zero_iff T.1 hk0
          (by rw [rowLen_hookPartition_one (by omega)]; simpa)
        rw [hT₀_app]; split_ifs <;> omega
      · simp at hij
        have hj0 : j = 0 := by omega
        subst hj0
        change 1 ≤ T.1 1 0 at hge; change T.1 1 0 ≤ 1 at hle1
        change T.1 1 0 = T₀ 1 0; rw [hT₀_app]; simp; omega
      · simp at hij
    · rw [T.1.zeros hmem, T₀.zeros hmem]
  rw [hval T₁, hval T₂]

/-- Helper: `K_{(n), (n-2, 1, 1)} = 1` for `4 ≤ n`. -/
private theorem kostka_indiscrete_hook2 {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.kostkaNumber (Nat.Partition.indiscrete n) (hookPartition n 2) = 1 := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def, Nat.card_eq_one_iff_unique]
  let T₀ : _root_.SemistandardYoungTableau (ofPartition (Nat.Partition.indiscrete n)) :=
    { entry := fun i j ↦
        if i = 0 ∧ j < n then (if j < n - 2 then 0 else if j = n - 2 then 1 else 2) else 0
      row_weak' := fun {i j1 j2} hj hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_indiscrete_of_pos (by omega)] at hmem
        split_ifs at hmem ⊢ <;> omega
      col_strict' := fun {i1 i2 j} hi hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_indiscrete_of_pos (by omega)] at hmem
        split_ifs at hmem <;> omega
      zeros' := fun {i j} hnot ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_indiscrete_of_pos (by omega)] at hnot
        split_ifs at hnot ⊢ <;> omega }
  have hT₀_app : ∀ i j, T₀ i j =
      if i = 0 ∧ j < n then (if j < n - 2 then 0 else if j = n - 2 then 1 else 2) else 0 :=
    fun _ _ ↦ rfl
  have hT₀ : ⇑(SemistandardYoungTableau.content T₀) = (ofPartition (hookPartition n 2)).rowLen := by
    funext k
    rw [SemistandardYoungTableau.content_apply, rowLen_hookPartition_two (by omega),
      cells_indiscrete (by omega), Finset.filter_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
    rcases k with _ | _ | _ | k
    · have : (Finset.range n).filter (fun c ↦ T₀ 0 c = 0) = Finset.range (n - 2) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, hT₀_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c = n - 2 <;> by_cases h3 : c < n <;>
          simp [h1, h2, h3] <;> omega
      rw [this, Finset.card_range]; simp
    · have : (Finset.range n).filter (fun c ↦ T₀ 0 c = 1) = {n - 2} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hT₀_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c = n - 2 <;> by_cases h4 : c < n <;>
          simp [h1, h2, h4] <;> omega
      rw [this, Finset.card_singleton]; simp
    · have : (Finset.range n).filter (fun c ↦ T₀ 0 c = 2) = {n - 1} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hT₀_app]
        constructor
        · rintro ⟨hc, h2⟩
          simp only [true_and, hc, ↓reduceIte] at h2; split_ifs at h2 <;> omega
        · rintro rfl
          refine ⟨by omega, ?_⟩
          simp [show ¬ n - 1 < n - 2 by omega, show n - 1 ≠ n - 2 by omega, show n - 1 < n by omega]
      rw [this, Finset.card_singleton]; simp
    · rw [filter_range_eq_empty_of_ne (fun c hc ↦ by
        rw [hT₀_app]; simp only [true_and, hc, ↓reduceIte]; split_ifs <;> simp),
        Finset.card_empty]; simp
  refine ⟨⟨fun T₁ T₂ ↦ Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)⟩, ⟨⟨T₀, hT₀⟩⟩⟩
  have hval : ∀ (T : {T : _root_.SemistandardYoungTableau
      (ofPartition (Nat.Partition.indiscrete n)) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition (hookPartition n 2)).rowLen}),
      T.1 i j = T₀ i j := by
    intro T
    by_cases hmem : (i, j) ∈ ofPartition (Nat.Partition.indiscrete n)
    · have hij := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_indiscrete_of_pos (by omega)] at hij
      have hi : i = 0 := by by_contra hne; simp [hne] at hij
      subst hi; simp only [↓reduceIte] at hij
      have hk0 : SemistandardYoungTableau.content T.1 0 = n - 2 := by
        have := congrFun T.2 0; rwa [rowLen_hookPartition_two (by omega)] at this
      have hk1 : SemistandardYoungTableau.content T.1 1 = 1 := by
        have := congrFun T.2 1; rwa [rowLen_hookPartition_two (by omega)] at this
      have hk2 : SemistandardYoungTableau.content T.1 2 = 1 := by
        have := congrFun T.2 2; rwa [rowLen_hookPartition_two (by omega)] at this
      have hiff0 : ∀ c < n, T.1 0 c = 0 ↔ c < n - 2 := fun c hc ↦
        ssyt_row_zero_eq_zero_iff T.1 hk0 (by rw [rowLen_indiscrete_of_pos (by omega)]; simpa)
      have h12 : ∀ c < n, T.1 0 c ≤ 2 := fun c hc ↦ by
        have hpos := ssyt_content_pos T.1 (i := 0) (j := c) (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [rowLen_indiscrete_of_pos (by omega)]; simpa using hc))
        rw [congrFun T.2 (T.1 0 c), rowLen_hookPartition_two (by omega)] at hpos
        by_contra hgt; split_ifs at hpos <;> omega
      have hlt_n2 : T.1 0 (n - 2) ≠ 0 := fun h ↦ by have := (hiff0 (n - 2) (by omega)).mp h; omega
      have hlt_n1 : T.1 0 (n - 1) ≠ 0 := fun h ↦ by have := (hiff0 (n - 1) (by omega)).mp h; omega
      have hle_last : T.1 0 (n - 2) ≤ T.1 0 (n - 1) :=
        T.1.row_weak (by omega) (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [rowLen_indiscrete_of_pos (by omega)]; simp; omega))
      have hne_last : T.1 0 (n - 2) ≠ T.1 0 (n - 1) := by
        intro heq
        have hmem_pair : ∀ v, (v = 1 ∨ v = 2) → ∃ c < n, T.1 0 c = v := by
          intro v hv
          have hpos : 0 < ((ofPartition (Nat.Partition.indiscrete n)).cells.filter
              fun p ↦ T.1 p.1 p.2 = v).card := by
            rw [← SemistandardYoungTableau.content_apply]; rcases hv with rfl | rfl <;> omega
          obtain ⟨⟨r, c⟩, hrc⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
            rowLen_indiscrete_of_pos (by omega : 1 ≤ n)] at hrc
          have hr : r = 0 := by by_contra hne; simp [hne] at hrc
          subst hr; simp only [↓reduceIte] at hrc; exact ⟨c, hrc.1, hrc.2⟩
        have h12_n2 := h12 (n - 2) (by omega)
        have hother : ∃ c < n, T.1 0 c = (if T.1 0 (n - 2) = 1 then 2 else 1) :=
          hmem_pair _ (by split_ifs <;> omega)
        obtain ⟨c, hcn, hcval⟩ := hother
        have hc0 : T.1 0 c ≠ 0 := by split_ifs at hcval <;> omega
        have hcge : n - 2 ≤ c := by by_contra hlt; exact hc0 ((hiff0 c hcn).mpr (by omega))
        rcases (by omega : c = n - 2 ∨ c = n - 1) with rfl | rfl <;> split_ifs at hcval <;> omega
      have h12_n2 := h12 (n - 2) (by omega)
      have h12_n1 := h12 (n - 1) (by omega)
      rw [hT₀_app]
      by_cases hlt : j < n - 2
      · rw [ite_eq_left ⟨rfl, hij⟩, ite_eq_left hlt, (hiff0 j hij).mpr hlt]
      · rcases (by omega : j = n - 2 ∨ j = n - 1) with rfl | rfl
        · rw [ite_eq_left ⟨rfl, hij⟩, ite_eq_right hlt, ite_eq_left rfl]; omega
        · rw [ite_eq_left ⟨rfl, hij⟩, ite_eq_right hlt, ite_eq_right (by omega)]; omega
    · rw [T.1.zeros hmem, T₀.zeros hmem]
  rw [hval T₁, hval T₂]

/-- Helper: `K_{(n-1, 1), (n-2, 1, 1)} = 2` for `4 ≤ n`. -/
private theorem kostka_hook1_hook2 {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.kostkaNumber (hookPartition n 1) (hookPartition n 2) = 2 := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def]
  let mkT (b : Bool) : _root_.SemistandardYoungTableau (ofPartition (hookPartition n 1)) :=
    { entry := fun i j ↦
        if i = 0 ∧ j < n - 1 then (if j < n - 2 then 0 else if b then 2 else 1)
        else if i = 1 ∧ j = 0 then (if b then 1 else 2) else 0
      row_weak' := fun {i j1 j2} hj hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)] at hmem
        cases b <;> split_ifs at hmem ⊢ <;> omega
      col_strict' := fun {i1 i2 j} hi hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)] at hmem
        cases b <;> split_ifs at hmem ⊢ <;> omega
      zeros' := fun {i j} hnot ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)] at hnot
        cases b <;> split_ifs at hnot ⊢ <;> omega }
  have hmkT_app : ∀ b i j, mkT b i j =
      if i = 0 ∧ j < n - 1 then (if j < n - 2 then 0 else if b then 2 else 1)
      else if i = 1 ∧ j = 0 then (if b then 1 else 2) else 0 := fun _ _ _ ↦ rfl
  have hnotmem : (1, 0) ∉ (Finset.range (n - 1)).image (0, ·) := by simp
  have hmkT : ∀ b : Bool,
      ⇑(SemistandardYoungTableau.content (mkT b)) = (ofPartition (hookPartition n 2)).rowLen := by
    intro b; funext k
    rw [SemistandardYoungTableau.content_apply, rowLen_hookPartition_two (by omega),
      cells_hookPartition_one (by omega), Finset.filter_insert]
    cases b <;> rcases k with _ | _ | _ | k
    · have h10 : mkT false 1 0 ≠ 0 := by rw [hmkT_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 1)).filter (fun c ↦ mkT false 0 c = 0) = Finset.range (n - 2) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, hmkT_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c < n - 1 <;> simp [h1, h2]; omega
      rw [this, Finset.card_range]; simp
    · have h10 : mkT false 1 0 ≠ 1 := by rw [hmkT_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 1)).filter (fun c ↦ mkT false 0 c = 1) = {n - 2} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmkT_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c < n - 1 <;> simp [h1, h2] <;> omega
      rw [this, Finset.card_singleton]; simp
    · have h10 : mkT false 1 0 = 2 := by rw [hmkT_app]; simp
      rw [ite_eq_left h10, Finset.card_insert_of_notMem
        (fun h ↦ hnotmem (Finset.mem_filter.mp h).1), Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      rw [filter_range_eq_empty_of_ne (fun c hc ↦ by
        rw [hmkT_app]; simp only [true_and, hc, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp), Finset.card_empty]; simp
    · have h10 : mkT false 1 0 ≠ k + 3 := by rw [hmkT_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        filter_range_eq_empty_of_ne (fun c hc ↦ by
          rw [hmkT_app]; simp only [true_and, hc, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp), Finset.card_empty]; simp
    · have h10 : mkT true 1 0 ≠ 0 := by rw [hmkT_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 1)).filter (fun c ↦ mkT true 0 c = 0) = Finset.range (n - 2) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, hmkT_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c < n - 1 <;> simp [h1, h2]; omega
      rw [this, Finset.card_range]; simp
    · have h10 : mkT true 1 0 = 1 := by rw [hmkT_app]; simp
      rw [ite_eq_left h10, Finset.card_insert_of_notMem
        (fun h ↦ hnotmem (Finset.mem_filter.mp h).1), Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        filter_range_eq_empty_of_ne (fun c hc ↦ by
          rw [hmkT_app]; simp only [true_and, hc, ↓reduceIte]; split_ifs <;> simp),
        Finset.card_empty]; simp
    · have h10 : mkT true 1 0 ≠ 2 := by rw [hmkT_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 1)).filter (fun c ↦ mkT true 0 c = 2) = {n - 2} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmkT_app]
        by_cases h1 : c < n - 2 <;> by_cases h2 : c < n - 1 <;> simp [h1, h2] <;> omega
      rw [this, Finset.card_singleton]; simp
    · have h10 : mkT true 1 0 ≠ k + 3 := by rw [hmkT_app]; simp
      rw [ite_eq_right h10, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        filter_range_eq_empty_of_ne (fun c hc ↦ by
          rw [hmkT_app]; simp only [true_and, hc, ↓reduceIte]; split_ifs <;> simp),
        Finset.card_empty]; simp
  let e : {T : _root_.SemistandardYoungTableau (ofPartition (hookPartition n 1)) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition (hookPartition n 2)).rowLen} ≃ Bool :=
    { toFun := fun T ↦ decide (T.1 1 0 = 1)
      invFun := fun b ↦ ⟨mkT b, hmkT b⟩
      left_inv := fun T ↦ Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
        have hk0 : SemistandardYoungTableau.content T.1 0 = n - 2 := by
          have := congrFun T.2 0; rwa [rowLen_hookPartition_two (by omega)] at this
        have hle2 : ∀ p ∈ ofPartition (hookPartition n 1), T.1 p.1 p.2 ≤ 2 := fun p hp ↦ by
          have hpos := ssyt_content_pos T.1 hp
          rw [congrFun T.2 (T.1 p.1 p.2), rowLen_hookPartition_two (by omega)] at hpos
          by_contra hgt; split_ifs at hpos <;> omega
        have h10_mem : (1, 0) ∈ ofPartition (hookPartition n 1) := by
          rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)]; simp
        have h0n2_mem : (0, n - 2) ∈ ofPartition (hookPartition n 1) := by
          rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookPartition_one (by omega)]; simp; omega
        have h10_ge : 1 ≤ T.1 1 0 := SemistandardYoungTableau.le_entry T.1 h10_mem
        have h10_le : T.1 1 0 ≤ 2 := hle2 (1, 0) h10_mem
        have h0n2_le : T.1 0 (n - 2) ≤ 2 := hle2 (0, n - 2) h0n2_mem
        have hiff0 : ∀ c < n - 1, T.1 0 c = 0 ↔ c < n - 2 := fun c hc ↦
          ssyt_row_zero_eq_zero_iff T.1 hk0 (by rw [rowLen_hookPartition_one (by omega)]; simpa)
        have h0n2_ne0 : T.1 0 (n - 2) ≠ 0 :=
          fun h ↦ by have := (hiff0 (n - 2) (by omega)).mp h; omega
        have hne : T.1 0 (n - 2) ≠ T.1 1 0 := by
          intro heq
          have hcard2 : 2 ≤ SemistandardYoungTableau.content T.1 (T.1 1 0) := by
            rw [SemistandardYoungTableau.content_apply]
            have hsub : ({(0, n - 2), (1, 0)} : Finset (ℕ × ℕ)) ⊆
                (ofPartition (hookPartition n 1)).cells.filter fun p ↦ T.1 p.1 p.2 = T.1 1 0 := by
              intro p hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact Finset.mem_filter.mpr
                  ⟨by simpa [YoungDiagram.mem_cells] using h0n2_mem, heq⟩
              · exact Finset.mem_filter.mpr
                  ⟨by simpa [YoungDiagram.mem_cells] using h10_mem, rfl⟩
            have hc := Finset.card_le_card hsub
            rwa [Finset.card_pair (by intro h; cases h)] at hc
          rw [congrFun T.2 (T.1 1 0), rowLen_hookPartition_two (by omega)] at hcard2
          split_ifs at hcard2 <;> omega
        by_cases hmem : (i, j) ∈ ofPartition (hookPartition n 1)
        · have hij := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          rw [rowLen_hookPartition_one (by omega)] at hij
          rcases i with _ | _ | i
          · simp only [↓reduceIte] at hij
            by_cases hlt : j < n - 2
            · have h0 := (hiff0 j hij).mpr hlt
              rw [h0, hmkT_app]; simp [hij, hlt]
            · have hj : j = n - 2 := by omega
              subst hj; rw [hmkT_app, ite_eq_left ⟨rfl, hij⟩, ite_eq_right hlt]
              by_cases h1 : T.1 1 0 = 1 <;> simp [h1] <;> omega
          · simp at hij
            have hj : j = 0 := by omega
            subst hj; rw [hmkT_app]
            by_cases h1 : T.1 1 0 = 1 <;> simp [h1]; omega
          · simp at hij
        · rw [T.1.zeros hmem, (mkT _).zeros hmem])
      right_inv := fun b ↦ by cases b <;> simp [hmkT_app] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Helper: `K_{(n-2, 2), (n-2, 1, 1)} = 1` for `4 ≤ n`. -/
private theorem kostka_schreyer2_hook2 {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.kostkaNumber (schreyerPartition n 2) (hookPartition n 2) = 1 := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def, Nat.card_eq_one_iff_unique]
  let T₀ : _root_.SemistandardYoungTableau (ofPartition (schreyerPartition n 2)) :=
    { entry := fun i j ↦
        if i = 0 ∧ j < n - 2 then 0
        else if i = 1 ∧ j = 0 then 1
        else if i = 1 ∧ j = 1 then 2 else 0
      row_weak' := fun {i j1 j2} hj hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_schreyerPartition_two hn] at hmem
        split_ifs at hmem ⊢ <;> omega
      col_strict' := fun {i1 i2 j} hi hmem ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_schreyerPartition_two hn] at hmem
        split_ifs at hmem ⊢ <;> omega
      zeros' := fun {i j} hnot ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_schreyerPartition_two hn] at hnot
        split_ifs at hnot ⊢ <;> omega }
  have hT₀_app : ∀ i j, T₀ i j =
      if i = 0 ∧ j < n - 2 then 0
      else if i = 1 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then 2 else 0 := fun _ _ ↦ rfl
  have hT₀ : ⇑(SemistandardYoungTableau.content T₀) = (ofPartition (hookPartition n 2)).rowLen := by
    funext k
    rw [SemistandardYoungTableau.content_apply, rowLen_hookPartition_two (by omega),
      cells_schreyerPartition_two hn, Finset.filter_insert, Finset.filter_insert]
    have hn11 : (1, 1) ∉ (Finset.range (n - 2)).image (0, ·) := by simp
    rcases k with _ | _ | _ | k
    · rw [ite_eq_right (by rw [hT₀_app]; simp), ite_eq_right (by rw [hT₀_app]; simp),
        Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 2)).filter (fun c ↦ T₀ 0 c = 0) = Finset.range (n - 2) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, hT₀_app]
        by_cases h1 : c < n - 2 <;> simp [h1]
      rw [this, Finset.card_range]; simp
    · rw [ite_eq_left (by rw [hT₀_app]; simp), ite_eq_right (by rw [hT₀_app]; simp),
        Finset.card_insert_of_notMem (fun h ↦ by
          have := (Finset.mem_filter.mp h).1; simp at this),
        Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 2)).filter (fun c ↦ T₀ 0 c = 1) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and, hT₀_app]; intro hc; simp only [hc, and_self, ↓reduceIte]; omega
      rw [this, Finset.card_empty]; simp
    · rw [ite_eq_right (by rw [hT₀_app]; simp), ite_eq_left (by rw [hT₀_app]; simp),
        Finset.card_insert_of_notMem (fun h ↦ hn11 (Finset.mem_filter.mp h).1),
        Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 2)).filter (fun c ↦ T₀ 0 c = 2) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and, hT₀_app]; intro hc; simp only [hc, and_self, ↓reduceIte]; omega
      rw [this, Finset.card_empty]; simp
    · rw [ite_eq_right (by rw [hT₀_app]; simp), ite_eq_right (by rw [hT₀_app]; simp),
        Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
      have : (Finset.range (n - 2)).filter (fun c ↦ T₀ 0 c = k + 3) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and, hT₀_app]; intro hc; simp only [hc, and_self, ↓reduceIte]; omega
      rw [this, Finset.card_empty]; simp
  refine ⟨⟨fun T₁ T₂ ↦ Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)⟩, ⟨⟨T₀, hT₀⟩⟩⟩
  have hval : ∀ (T : {T : _root_.SemistandardYoungTableau (ofPartition (schreyerPartition n 2)) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition (hookPartition n 2)).rowLen}),
      T.1 i j = T₀ i j := by
    intro T
    have hk0 : SemistandardYoungTableau.content T.1 0 = n - 2 := by
      have := congrFun T.2 0; rwa [rowLen_hookPartition_two (by omega)] at this
    have h10_mem : (1, 0) ∈ ofPartition (schreyerPartition n 2) := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_schreyerPartition_two hn]; simp
    have h11_mem : (1, 1) ∈ ofPartition (schreyerPartition n 2) := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_schreyerPartition_two hn]; simp
    have h10_ge : 1 ≤ T.1 1 0 := SemistandardYoungTableau.le_entry T.1 h10_mem
    have h11_ge : 1 ≤ T.1 1 1 := SemistandardYoungTableau.le_entry T.1 h11_mem
    have hle2 : ∀ p ∈ ofPartition (schreyerPartition n 2), T.1 p.1 p.2 ≤ 2 := fun p hp ↦ by
      have hpos := ssyt_content_pos T.1 hp
      rw [congrFun T.2 (T.1 p.1 p.2), rowLen_hookPartition_two (by omega)] at hpos
      by_contra hgt; split_ifs at hpos <;> omega
    have h10_le : T.1 1 0 ≤ 2 := hle2 (1, 0) h10_mem
    have h11_le : T.1 1 1 ≤ 2 := hle2 (1, 1) h11_mem
    have hle_row1 : T.1 1 0 ≤ T.1 1 1 := T.1.row_weak (by decide) h11_mem
    have hne_row1 : T.1 1 0 ≠ T.1 1 1 := by
      intro heq
      have hcard2 : 2 ≤ SemistandardYoungTableau.content T.1 (T.1 1 0) := by
        rw [SemistandardYoungTableau.content_apply]
        have hsub : ({(1, 0), (1, 1)} : Finset (ℕ × ℕ)) ⊆
            (ofPartition (schreyerPartition n 2)).cells.filter fun p ↦ T.1 p.1 p.2 = T.1 1 0 := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_filter.mpr
              ⟨by simpa [YoungDiagram.mem_cells] using h10_mem, rfl⟩
          · exact Finset.mem_filter.mpr
              ⟨by simpa [YoungDiagram.mem_cells] using h11_mem, heq.symm⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (by intro h; cases h)] at hc
      rw [congrFun T.2 (T.1 1 0), rowLen_hookPartition_two (by omega)] at hcard2
      split_ifs at hcard2 <;> omega
    by_cases hmem : (i, j) ∈ ofPartition (schreyerPartition n 2)
    · have hij := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_schreyerPartition_two hn] at hij
      rcases i with _ | _ | i
      · simp only [↓reduceIte] at hij
        have h0 := (ssyt_row_zero_eq_zero_iff T.1 hk0
          (by rw [rowLen_schreyerPartition_two hn]; simpa)).mpr hij
        rw [h0, hT₀_app]; simp [hij]
      · simp at hij
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> (rw [hT₀_app]; simp; omega)
      · simp at hij
    · rw [T.1.zeros hmem, T₀.zeros hmem]
  rw [hval T₁, hval T₂]

/-- For `4 ≤ n`, the character of $\mathrm{Sym}^2(V_{\mathbb{R}})$ equals the sum of the Specht
characters of $(n)$, $(n - 1, 1)$, and $(n - 2, 2)$. -/
theorem char_symBilinRep_stdReal_eq_specht {n : ℕ} (hn : 4 ≤ n) (g : Equiv.Perm (Fin n)) :
    _root_.Representation.character (k := ℝ) (symBilinRep (stdRealRep n)) g =
      (spechtModuleℝ (Nat.Partition.indiscrete n)).character g +
      (spechtModuleℝ (hookPartition n 1)).character g +
      (spechtModuleℝ (schreyerPartition n 2)).character g := by
  rw [← char_permutationModule_schreyerPartition_two hn g,
    TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar]
  obtain ⟨hne01, hne02, _, hne12, _, _⟩ := constituents_pairwise_ne hn
  let S : Finset n.Partition :=
    {Nat.Partition.indiscrete n, hookPartition n 1, schreyerPartition n 2}
  have hsub : ∑ l : n.Partition,
      (TauCeti.kostkaNumber l (schreyerPartition n 2) : ℚ) *
        (TauCeti.spechtChar l g : ℚ) =
      ∑ l ∈ S, (TauCeti.kostkaNumber l (schreyerPartition n 2) : ℚ) *
        (TauCeti.spechtChar l g : ℚ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro l _ hnot
    have hnd : ¬ l.Dominates (schreyerPartition n 2) := by
      intro hd
      apply hnot
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      exact dominates_schreyerPartition_two hn hd
    rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hnd, Nat.cast_zero, zero_mul]
  rw [hsub]
  dsimp only [S]
  rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton, kostka_indiscrete_schreyer2 hn, kostka_hook1_schreyer2 hn,
    TauCeti.kostkaNumber_self]
  simp only [Nat.cast_one, one_mul, Rat.cast_add, Rat.cast_intCast, character_spechtModuleℝ_intCast]
  ring

/-- For `4 ≤ n`, the character of $\Lambda^2(V_{\mathbb{R}})$ equals the Specht character of
$(n - 2, 1, 1)$. -/
theorem char_altBilinRep_stdReal_eq_specht {n : ℕ} (hn : 4 ≤ n) (g : Equiv.Perm (Fin n)) :
    _root_.Representation.character (k := ℝ) (altBilinRep (stdRealRep n)) g =
      (spechtModuleℝ (hookPartition n 2)).character g := by
  have hperm := char_permutationModule_hookPartition_two hn g
  rw [TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar] at hperm
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := constituents_pairwise_ne hn
  let S : Finset n.Partition :=
    {Nat.Partition.indiscrete n, hookPartition n 1, schreyerPartition n 2, hookPartition n 2}
  have hsub : ∑ l : n.Partition,
      (TauCeti.kostkaNumber l (hookPartition n 2) : ℚ) * (TauCeti.spechtChar l g : ℚ) =
      ∑ l ∈ S, (TauCeti.kostkaNumber l (hookPartition n 2) : ℚ) * (TauCeti.spechtChar l g : ℚ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro l _ hnot
    have hnd : ¬ l.Dominates (hookPartition n 2) := by
      intro hd
      apply hnot
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      exact dominates_hookPartition_two hn hd
    rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hnd, Nat.cast_zero, zero_mul]
  rw [hsub] at hperm
  dsimp only [S] at hperm
  rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
    Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_insert (by simp [hne23]), Finset.sum_singleton,
    kostka_indiscrete_hook2 hn, kostka_hook1_hook2 hn, kostka_schreyer2_hook2 hn,
    TauCeti.kostkaNumber_self] at hperm
  push_cast at hperm
  have hsym := char_symBilinRep_stdReal_eq_specht hn g
  have hstd := char_stdRealRep_eq_spechtChar_hookPartition_one (by omega) g
  have hsum_sq : _root_.Representation.character (k := ℝ) (symBilinRep (stdRealRep n)) g +
      _root_.Representation.character (k := ℝ) (altBilinRep (stdRealRep n)) g =
      (stdRealRep n).character g ^ 2 := by
    rw [char_symBilinRep, char_altBilinRep]; ring
  simp only [character_spechtModuleℝ_intCast] at hsym ⊢
  linarith

/-- For `4 ≤ n`, the character of $V_{\mathbb{R}} \otimes V_{\mathbb{R}}$ splits into the four
Specht characters $(n)$, $(n - 1, 1)$, $(n - 2, 2)$, and $(n - 2, 1, 1)$. -/
theorem char_stdRealRep_sq_eq_sum_specht {n : ℕ} (hn : 4 ≤ n) (g : Equiv.Perm (Fin n)) :
    (stdRealRep n).character g ^ 2 =
      (spechtModuleℝ (Nat.Partition.indiscrete n)).character g +
      (spechtModuleℝ (hookPartition n 1)).character g +
      (spechtModuleℝ (schreyerPartition n 2)).character g +
      (spechtModuleℝ (hookPartition n 2)).character g := by
  have hsym := char_symBilinRep (stdRealRep n) g
  have halt := char_altBilinRep (stdRealRep n) g
  have hsym_sp := char_symBilinRep_stdReal_eq_specht hn g
  have halt_sp := char_altBilinRep_stdReal_eq_specht hn g
  linarith

/-- For `4 ≤ n`, $\mathrm{Sym}^2(V_{\mathbb{R}})$ is isomorphic in
`FDRep ℝ (Equiv.Perm (Fin n))` to $1 \oplus V_{\mathbb{R}} \oplus V_{n-2, 2}$. -/
theorem nonempty_iso_symBilin_stdReal {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (FDRep.of (R := ℝ) (symBilinRep (stdRealRep n)) ≅
      spechtModuleℝ (Nat.Partition.indiscrete n) ⊞
      spechtModuleℝ (hookPartition n 1) ⊞
      spechtModuleℝ (schreyerPartition n 2)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [FDRep.character_of, char_symBilinRep_stdReal_eq_specht hn g,
    FDRep.char_biprod, Pi.add_apply, FDRep.char_biprod, Pi.add_apply]
  ring

/-- For `3 ≤ n`, $\Lambda^2(V_{\mathbb{R}})$ is isomorphic in
`FDRep ℝ (Equiv.Perm (Fin n))` to $V_{n-2, 1, 1}$. -/
theorem nonempty_iso_altBilin_stdReal {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (FDRep.of (R := ℝ) (altBilinRep (stdRealRep n)) ≅
      spechtModuleℝ (hookPartition n 2)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · apply FDRep.nonempty_iso_of_character_eq
    funext g
    rw [FDRep.character_of, char_altBilinRep,
      char_stdRealRep_eq_spechtChar_hookPartition_one (by decide) g,
      char_stdRealRep_eq_spechtChar_hookPartition_one (by decide) (g ^ 2),
      character_spechtModuleℝ_intCast]
    have hh1 : hookPartition 3 1 = TauCeti.Nat.Partition.singletonSecondRow 1 := by
      simpa using hookPartition_one (by decide : 2 ≤ 3)
    have hh2 : hookPartition 3 2 = TauCeti.Nat.Partition.ones 3 :=
      hookPartition_sub_one (by decide : 1 ≤ 3)
    rw [hh1, hh2, spechtChar_singletonSecondRow, spechtChar_singletonSecondRow,
      TauCeti.spechtChar_ones]
    have hfin : ∀ w : Equiv.Perm (Fin 3),
        2 * (Equiv.Perm.sign w : ℤ) =
          (((Finset.univ.filter fun a : Fin 3 ↦ w a = a).card : ℤ) - 1) ^ 2 -
            (((Finset.univ.filter fun a : Fin 3 ↦ (w ^ 2) a = a).card : ℤ) - 1) := by
      decide
    have hg : (2 * ((Equiv.Perm.sign g : ℤ) : ℝ)) =
        (((Finset.univ.filter fun a : Fin 3 ↦ g a = a).card : ℝ) - 1) ^ 2 -
          (((Finset.univ.filter fun a : Fin 3 ↦ (g ^ 2) a = a).card : ℝ) - 1) := by
      exact_mod_cast hfin g
    push_cast at hg ⊢
    linarith
  · apply FDRep.nonempty_iso_of_character_eq
    funext g
    rw [FDRep.character_of, char_altBilinRep_stdReal_eq_specht (by omega) g]

/-- Bundled `FDRep ℝ (Equiv.Perm (Fin n))` object for
`hermitianRepresentation (stdComplexRep n)`. -/
noncomputable def hermitianStdComplexFDRep (n : ℕ) : FDRep ℝ (Equiv.Perm (Fin n)) :=
  FDRep.of (hermitianRepresentation (stdComplexRep n))

/-- Helper: character of `hermitianStdComplexFDRep n` equals `(stdRealRep n).character g ^ 2`. -/
private theorem character_hermitianStdComplexFDRep (n : ℕ) (g : Equiv.Perm (Fin n)) :
    (hermitianStdComplexFDRep n).character g = (stdRealRep n).character g ^ 2 := by
  rw [hermitianStdComplexFDRep, FDRep.character_of, char_hermitianRepresentation_stdComplex]

/-- Helper: `hermitianStdComplexFDRep n` splits as the direct sum of `symBilinRep` and
`altBilinRep` for every `n : ℕ`. -/
private theorem nonempty_iso_hermitianFDRep_sym_biprod_alt (n : ℕ) :
    Nonempty (hermitianStdComplexFDRep n ≅
      FDRep.of (R := ℝ) (symBilinRep (stdRealRep n)) ⊞
        FDRep.of (R := ℝ) (altBilinRep (stdRealRep n))) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [character_hermitianStdComplexFDRep n g, FDRep.char_biprod, Pi.add_apply,
    FDRep.character_of, FDRep.character_of, char_symBilinRep, char_altBilinRep]
  ring

/-- **Main Lemma (`talbot.tex:55-71`)**: For `4 ≤ n`, the real $S_n$-representation
$\mathrm{Herm}(V)$ on Hermitian forms over the $(n - 1)$-dimensional standard representation $V$
decomposes into irreducible real Specht modules as
$$\mathrm{Herm}(V) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{n-2, 2} \oplus V_{n-2, 1, 1}.$$ -/
theorem hermitianFDRep_stdComplex_iso {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (hermitianStdComplexFDRep n ≅
      spechtModuleℝ (Nat.Partition.indiscrete n) ⊞
      spechtModuleℝ (hookPartition n 1) ⊞
      spechtModuleℝ (schreyerPartition n 2) ⊞
      spechtModuleℝ (hookPartition n 2)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [character_hermitianStdComplexFDRep n g, char_stdRealRep_sq_eq_sum_specht hn g,
    FDRep.char_biprod, Pi.add_apply, FDRep.char_biprod, Pi.add_apply,
    FDRep.char_biprod, Pi.add_apply]
  ring

end MainDecomposition

/-! ### Low-Rank Boundary Cases ($n = 2, 3$) and Non-Vacuity Witness ($n = 4$) -/

section BoundaryAndNonVacuity

/-- Boundary case `n = 2`: $\mathrm{Herm}(V)$ is isomorphic to the trivial representation `1`. -/
theorem hermitianFDRep_stdComplex_iso_two :
    Nonempty (hermitianStdComplexFDRep 2 ≅
      spechtModuleℝ (Nat.Partition.indiscrete 2)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [character_hermitianStdComplexFDRep 2 g,
    char_stdRealRep_eq_spechtChar_hookPartition_one le_rfl g,
    hookPartition_sub_one (by decide : 1 ≤ 2),
    TauCeti.spechtChar_ones, character_spechtModuleℝ_intCast,
    TauCeti.spechtChar_indiscrete]
  have hsign : ((Equiv.Perm.sign g : ℤ) : ℝ) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  simpa using hsign

/-- Boundary case `n = 3` (symmetric part): $\mathrm{Sym}^2(V_{\mathbb{R}}) \cong
1 \oplus V_{\mathbb{R}}$. -/
theorem nonempty_iso_symBilin_stdReal_three :
    Nonempty (FDRep.of (R := ℝ) (symBilinRep (stdRealRep 3)) ≅
      spechtModuleℝ (Nat.Partition.indiscrete 3) ⊞
      spechtModuleℝ (hookPartition 3 1)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [FDRep.character_of, char_symBilinRep,
    char_stdRealRep_eq_spechtChar_hookPartition_one (by decide) g,
    char_stdRealRep_eq_spechtChar_hookPartition_one (by decide) (g ^ 2),
    FDRep.char_biprod, Pi.add_apply,
    character_spechtModuleℝ_intCast, character_spechtModuleℝ_intCast,
    TauCeti.spechtChar_indiscrete]
  have hh1 : hookPartition 3 1 = TauCeti.Nat.Partition.singletonSecondRow 1 := by
    simpa using hookPartition_one (by decide : 2 ≤ 3)
  rw [hh1, spechtChar_singletonSecondRow, spechtChar_singletonSecondRow]
  have hfin : ∀ w : Equiv.Perm (Fin 3),
      2 * (1 + (((Finset.univ.filter fun a : Fin 3 ↦ w a = a).card : ℤ) - 1)) =
        (((Finset.univ.filter fun a : Fin 3 ↦ w a = a).card : ℤ) - 1) ^ 2 +
          (((Finset.univ.filter fun a : Fin 3 ↦ (w ^ 2) a = a).card : ℤ) - 1) := by
    decide
  have hg : (2 * (1 + (((Finset.univ.filter fun a : Fin 3 ↦ g a = a).card : ℝ) - 1))) =
      (((Finset.univ.filter fun a : Fin 3 ↦ g a = a).card : ℝ) - 1) ^ 2 +
        (((Finset.univ.filter fun a : Fin 3 ↦ (g ^ 2) a = a).card : ℝ) - 1) := by
    exact_mod_cast hfin g
  push_cast at hg ⊢
  linarith

/-- Boundary case `n = 3`: $\mathrm{Herm}(V) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{1, 1, 1}$. -/
theorem hermitianFDRep_stdComplex_iso_three :
    Nonempty (hermitianStdComplexFDRep 3 ≅
      spechtModuleℝ (Nat.Partition.indiscrete 3) ⊞
      spechtModuleℝ (hookPartition 3 1) ⊞
      spechtModuleℝ (hookPartition 3 2)) := by
  obtain ⟨eSplit⟩ := nonempty_iso_hermitianFDRep_sym_biprod_alt 3
  obtain ⟨eSym⟩ := nonempty_iso_symBilin_stdReal_three
  obtain ⟨eAlt⟩ := nonempty_iso_altBilin_stdReal le_rfl
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  have h1 := congrFun (FDRep.char_iso eSplit) g
  have h2 := congrFun (FDRep.char_iso eSym) g
  have h3 := congrFun (FDRep.char_iso eAlt) g
  rw [h1, FDRep.char_biprod, Pi.add_apply, h2, h3, FDRep.char_biprod, Pi.add_apply,
    FDRep.char_biprod, Pi.add_apply, FDRep.char_biprod, Pi.add_apply]
  ring

/-- Non-vacuity witness at `n = 4`: the four irreducible constituents have dimensions
`1 + 3 + 2 + 3 = 9`. -/
theorem finrank_specht_constituents_four :
    Module.finrank ℝ (spechtModuleℝ (Nat.Partition.indiscrete 4)) = 1 ∧
    Module.finrank ℝ (spechtModuleℝ (hookPartition 4 1)) = 3 ∧
    Module.finrank ℝ (spechtModuleℝ (schreyerPartition 4 2)) = 2 ∧
    Module.finrank ℝ (spechtModuleℝ (hookPartition 4 2)) = 3 := by
  refine ⟨by rw [finrank_spechtModuleℝ, TauCeti.finrank_spechtModule_indiscrete], ?_, ?_, ?_⟩
  · rw [finrank_spechtModuleℝ, finrank_spechtModule_hookPartition (by decide)]; decide
  · rw [finrank_spechtModuleℝ,
      finrank_spechtModule_schreyerPartition_succ (d := 4) (i := 1) le_rfl le_rfl]; decide
  · rw [finrank_spechtModuleℝ, finrank_spechtModule_hookPartition (by decide)]; decide

/-- Non-vacuity witness at `n = 4`: $\dim_{\mathbb{R}} \mathrm{Herm}(V) = 9$. -/
theorem finrank_hermitianFDRep_stdComplex_four :
    Module.finrank ℝ (hermitianStdComplexFDRep 4) = 9 := by
  obtain ⟨e⟩ := hermitianFDRep_stdComplex_iso le_rfl
  obtain ⟨hd0, hd1, hd22, hd211⟩ := finrank_specht_constituents_four
  have h1 := congrFun (FDRep.char_iso e) 1
  rw [← FDRep.character_ρ, _root_.Representation.char_one,
    FDRep.char_biprod, Pi.add_apply, FDRep.char_biprod, Pi.add_apply,
    FDRep.char_biprod, Pi.add_apply,
    ← FDRep.character_ρ, ← FDRep.character_ρ, ← FDRep.character_ρ, ← FDRep.character_ρ,
    _root_.Representation.char_one, _root_.Representation.char_one,
    _root_.Representation.char_one, _root_.Representation.char_one, hd0, hd1, hd22, hd211] at h1
  exact_mod_cast h1

/-- Non-vacuity witness at `n = 4`: all four Specht summands are simple. -/
theorem simple_specht_constituents_four :
    Simple (spechtModuleℝ (Nat.Partition.indiscrete 4)) ∧
    Simple (spechtModuleℝ (hookPartition 4 1)) ∧
    Simple (spechtModuleℝ (schreyerPartition 4 2)) ∧
    Simple (spechtModuleℝ (hookPartition 4 2)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
end BoundaryAndNonVacuity
end Papers.arxiv_1805_06890

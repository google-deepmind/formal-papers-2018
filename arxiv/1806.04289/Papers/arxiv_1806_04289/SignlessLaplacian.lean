module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.Defs
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Skeleton Ideals and the Reduced Signless Laplacian (Section 4)

This module formalizes Section 4 of Dochtermann & King (*Trees, parking functions, and standard
monomials of skeleton ideals*, `arXiv:1806.04289v4`):

1. **Proposition 4.2**: for every `n ≥ 1`, the number of standard
   monomials of the one-skeleton ideal `M_n^{(1)}` (and hence `dim_K(S / M_n^{(1)})`) equals
   `(2 * n - 1) * (n - 1) ^ (n - 1)`.
2. **Definition 4.3 & Proposition 4.4**: for a finite simple graph `G`
   with distinguished sink vertex `r`, the reduced signless Laplacian
   `reducedSignlessLapMatrix G R r` deletes row and column `r` from `G.signlessLapMatrix R`.
   For `K_{n+1}` on `Fin (n + 1)` (`n ≥ 1`), `det (reducedSignlessLapMatrix ⊤ R 0) =
   (2n - 1)(n - 1)^(n - 1)`, yielding `|stan_n^1| = det Q̃(K_{n+1})`.
3. **Proposition 4.5 (Bapat, Theorem 7.8)**: for every finite simple graph `G`
   on `V` with root `r : V`,
   `det (reducedSignlessLapMatrix G ℤ r) = ∑ H ∈ spanningTUSubgraphs G r,
   4 ^ (numUnicyclicComponents H r)`,
   where `H` ranges over all rooted spanning `TU`-subgraphs of `(G, r)` (proved in
   `Papers.arxiv_1806_04289.BapatTheorem`). Here we define `IsOddUnicyclic`,
   `IsRootedSpanningTUSubgraph`, `numUnicyclicComponents`, and `spanningTUSubgraphs`.
   (Root component is a
   tree and all other components are odd-unicyclic).

## Main declarations

- `natCard_standardMonomialExponents_oneSkeleton`, `finrank_quotient_oneSkeleton`: Proposition 4.2.
- `reducedSignlessLapMatrix`, `reducedSignlessLapMatrixFin`, `det_reducedSignlessLapMatrixFin_top`,
  `det_reducedSignlessLapMatrix_top`,
  `natCard_standardMonomialExponents_oneSkeleton_eq_det_reducedSignlessLapMatrix`:
  Definition 4.3 and Proposition 4.4.
- `IsOddUnicyclic`, `IsRootedSpanningTUSubgraph`, `numUnicyclicComponents`,
  `spanningTUSubgraphs`: definitions for Proposition 4.5 (proved in `BapatTheorem`).

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4), Section 4:
  - Proposition 4.2:
    `natCard_standardMonomialExponents_oneSkeleton`, `finrank_quotient_oneSkeleton`.
  - Definition 4.3 & Proposition 4.4:
    `reducedSignlessLapMatrix`, `reducedSignlessLapMatrixFin`, `det_reducedSignlessLapMatrix_top`,
    `natCard_standardMonomialExponents_oneSkeleton_eq_det_reducedSignlessLapMatrix`.
  - Proposition 4.5 (Bapat, Theorem 7.8):
    `IsOddUnicyclic`, `IsRootedSpanningTUSubgraph`, `numUnicyclicComponents`,
    `spanningTUSubgraphs` (theorem in `Papers.arxiv_1806_04289.BapatTheorem`).
-/

public section

namespace Papers.arxiv_1806_04289

open MvPolynomial SimpleGraph
open scoped Matrix

/-! ### 1. Proposition 4.2 (Standard Monomials of the One-Skeleton Ideal `M_n^{(1)}`) -/

section OneSkeleton

/-- Characterization of standard monomials of the one-skeleton ideal `M_n^{(1)}`: every coordinate
is strictly less than `n`, and at most one coordinate equals `n - 1`. -/
theorem mem_standardMonomialExponents_oneSkeleton_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n →₀ ℕ} :
    α ∈ standardMonomialExponents (skeletonParkingIdeal R n 1) ↔
      (∀ i : Fin n, α i < n) ∧ (Finset.univ.filter fun i : Fin n ↦ α i = n - 1).card ≤ 1 := by
  rw [mem_standardMonomialExponents_skeletonParkingIdeal_iff_card]
  constructor
  · intro h
    have h1 := h 1 le_rfl (by omega)
    have h2 := h 2 (by omega) le_rfl
    have hlt : ∀ i : Fin n, α i < n := by
      intro i
      by_contra hge
      push Not at hge
      have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ n - 1 + 1 ≤ α j).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      omega
    refine ⟨hlt, ?_⟩
    by_cases hn1 : n = 1
    · subst hn1
      have hle : (Finset.univ.filter fun i : Fin 1 ↦ α i = 1 - 1).card ≤
          (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ _
      simpa using hle
    · have heq : (Finset.univ.filter fun i : Fin n ↦ α i = n - 1) =
          Finset.univ.filter fun i : Fin n ↦ n - 2 + 1 ≤ α i := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hlt i
        omega
      rw [heq]
      omega
  · rintro ⟨hlt, hle1⟩ r hr1 hr2
    have hr_cases : r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl
    · have hemp : (Finset.univ.filter fun i : Fin n ↦ n - 1 + 1 ≤ α i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hi := hlt i
        omega
      rw [hemp, Finset.card_empty]
      omega
    · by_cases hn1 : n = 1
      · subst hn1
        have hle : (Finset.univ.filter fun i : Fin 1 ↦ 1 - 2 + 1 ≤ α i).card ≤
            (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ _
        have h1 : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
        omega
      · have heq : (Finset.univ.filter fun i : Fin n ↦ n - 2 + 1 ≤ α i) =
            Finset.univ.filter fun i : Fin n ↦ α i = n - 1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hi := hlt i
          omega
        rw [heq]
        omega

/-- **Proposition 4.2**: for every `n ≥ 1` and nontrivial
commutative semiring `R`, the number of standard monomials of `M_n^{(1)}` equals
`(2 * n - 1) * (n - 1) ^ (n - 1)`. -/
theorem natCard_standardMonomialExponents_oneSkeleton (R : Type*) [CommSemiring R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (standardMonomialExponents (skeletonParkingIdeal R n 1)) =
      (2 * n - 1) * (n - 1) ^ (n - 1) := by
  classical
  let S : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun f ↦ (Finset.univ.filter fun i : Fin n ↦ (f i).1 = n - 1).card ≤ 1
  let e : standardMonomialExponents (skeletonParkingIdeal R n 1) ≃ ↥S :=
    { toFun := fun ⟨α, hα⟩ ↦
        have h := (mem_standardMonomialExponents_oneSkeleton_iff hn).mp hα
        ⟨fun i ↦ ⟨α i, h.1 i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1),
          (mem_standardMonomialExponents_oneSkeleton_iff hn).mpr
            ⟨fun i ↦ (f i).2, (Finset.mem_filter.mp hf).2⟩⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext <| Finsupp.ext fun _ ↦ rfl
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun _ ↦ Fin.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  let S₀ : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun f ↦ (Finset.univ.filter fun i : Fin n ↦ (f i).1 = n - 1).card = 0
  let S₁ : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun f ↦ (Finset.univ.filter fun i : Fin n ↦ (f i).1 = n - 1).card = 1
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro f h0 h1
    have := (Finset.mem_filter.mp h0).2
    have := (Finset.mem_filter.mp h1).2
    omega
  have hunion : S = S₀ ∪ S₁ := by
    ext f
    simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard0 : S₀.card = (n - 1) ^ n := by
    let e0 : ↥S₀ ≃ (Fin n → Fin (n - 1)) :=
      { toFun := fun ⟨f, hf⟩ i ↦
          have h0 := (Finset.mem_filter.mp hf).2
          have hne : (f i).1 ≠ n - 1 := fun heq ↦ by
            have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ (f j).1 = n - 1).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
            omega
          ⟨(f i).1, by have := (f i).2; omega⟩
        invFun := fun g ↦
          ⟨fun i ↦ ⟨(g i).1, by have := (g i).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_zero.mpr <| by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              have := (g i).2; omega⟩⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun _ ↦ Fin.ext rfl
        right_inv := fun g ↦ funext fun _ ↦ Fin.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e0, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have hcard1 : S₁.card = n * (n - 1) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let saEquiv (i₀ : Fin (m + 1)) : Fin m ≃ {i : Fin (m + 1) // i ≠ i₀} :=
      Equiv.ofBijective (fun t ↦ ⟨i₀.succAbove t, Fin.succAbove_ne i₀ t⟩)
        ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨i, hi⟩ ↦ by obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi; exact ⟨t, rfl⟩⟩
    let e1 : ↥S₁ ≃ Fin (m + 1) × (Fin m → Fin m) :=
      { toFun := fun ⟨f, hf⟩ ↦
          have hc1 : (Finset.univ.filter fun i : Fin (m + 1) ↦ (f i).1 = m).card = 1 := by
            simpa [Nat.add_sub_cancel] using (Finset.mem_filter.mp hf).2
          let i₀ : Fin (m + 1) := Classical.choose (Finset.card_eq_one.mp hc1)
          have hi₀_eq : (Finset.univ.filter fun i : Fin (m + 1) ↦ (f i).1 = m) = {i₀} :=
            Classical.choose_spec (Finset.card_eq_one.mp hc1)
          (i₀, fun t ↦
            have hne : (f (i₀.succAbove t)).1 ≠ m := fun heq ↦ by
              have hmem : i₀.succAbove t ∈ ({i₀} : Finset (Fin (m + 1))) := by
                rw [← hi₀_eq]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              exact Fin.succAbove_ne i₀ t (Finset.mem_singleton.mp hmem)
            ⟨(f (i₀.succAbove t)).1, by have := (f (i₀.succAbove t)).2; omega⟩)
        invFun := fun ⟨i₀, g⟩ ↦
          let f : Fin (m + 1) → Fin (m + 1) := fun i ↦
            if h : i = i₀ then ⟨m, Nat.lt_succ_self m⟩
            else
              let t := (saEquiv i₀).symm ⟨i, h⟩
              ⟨(g t).1, Nat.lt_succ_of_lt (g t).2⟩
          ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ (f i).1 = m) = {i₀} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
              by_cases hi : i = i₀
              · rw [dite_eq_left hi]; simp [hi]
              · rw [dite_eq_right hi]
                have hlt := (g ((saEquiv i₀).symm ⟨i, hi⟩)).2
                constructor
                · intro heq
                  change (g ((saEquiv i₀).symm ⟨i, hi⟩)).1 = m at heq
                  omega
                · intro heq; exact (hi heq).elim
            rw [Nat.add_sub_cancel, hfilt, Finset.card_singleton]⟩⟩
        left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hc1 : (Finset.univ.filter fun j : Fin (m + 1) ↦ (f j).1 = m).card = 1 := by
            simpa [Nat.add_sub_cancel] using (Finset.mem_filter.mp hf).2
          let i₀ := Classical.choose (Finset.card_eq_one.mp hc1)
          have hi₀_eq : (Finset.univ.filter fun j : Fin (m + 1) ↦ (f j).1 = m) = {i₀} :=
            Classical.choose_spec (Finset.card_eq_one.mp hc1)
          dsimp only
          by_cases hi : i = i₀
          · rw [dite_eq_left hi]
            have hmem : i₀ ∈ Finset.univ.filter fun j : Fin (m + 1) ↦ (f j).1 = m := by
              rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
            exact Fin.ext (by subst hi; exact ((Finset.mem_filter.mp hmem).2).symm)
          · rw [dite_eq_right hi]
            have hinv : i₀.succAbove ((saEquiv i₀).symm ⟨i, hi⟩) = i :=
              congrArg Subtype.val ((saEquiv i₀).apply_symm_apply ⟨i, hi⟩)
            exact Fin.ext (by
              change (f (i₀.succAbove ((saEquiv i₀).symm ⟨i, hi⟩))).1 = (f i).1
              rw [hinv])
        right_inv := fun ⟨i₀, g⟩ ↦ by
          dsimp only
          have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦
              (if h : i = i₀ then (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))
               else ⟨(g ((saEquiv i₀).symm ⟨i, h⟩)).1,
                 Nat.lt_succ_of_lt (g _).2⟩).1 = m) = {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hi : i = i₀
            · rw [dite_eq_left hi]; simp [hi]
            · rw [dite_eq_right hi]
              have hlt := (g ((saEquiv i₀).symm ⟨i, hi⟩)).2
              constructor
              · intro heq
                change (g ((saEquiv i₀).symm ⟨i, hi⟩)).1 = m at heq
                omega
              · intro heq; exact (hi heq).elim
          have hi₀_uniq : Classical.choose (Finset.card_eq_one.mp
              (by rw [hfilt, Finset.card_singleton] :
                (Finset.univ.filter fun i : Fin (m + 1) ↦ _).card = 1)) = i₀ := by
            have hspec := Classical.choose_spec (Finset.card_eq_one.mp
              (by rw [hfilt, Finset.card_singleton] :
                (Finset.univ.filter fun i : Fin (m + 1) ↦ _).card = 1))
            exact Finset.singleton_injective (hspec.symm.trans hfilt)
          refine Prod.ext hi₀_uniq (funext fun t ↦ Fin.ext ?_)
          dsimp only
          rw [hi₀_uniq, dite_eq_right (Fin.succAbove_ne i₀ t)]
          have hsymm : (saEquiv i₀).symm ⟨i₀.succAbove t, Fin.succAbove_ne i₀ t⟩ = t :=
            (saEquiv i₀).symm_apply_apply t
          simp [hsymm] }
    rw [← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have h2 : 2 * (m + 1) - 1 = m + (m + 1) := by omega
  rw [h2]
  ring

/-- **Proposition 4.2 (vector-space dimension)**: over any field `K` and `n ≥ 1`,
`Module.finrank K (MvPolynomial (Fin n) K ⧸ skeletonParkingIdeal K n 1) =
(2 * n - 1) * (n - 1) ^ (n - 1)`. -/
theorem finrank_quotient_oneSkeleton (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (MvPolynomial (Fin n) K ⧸ skeletonParkingIdeal K n 1) =
      (2 * n - 1) * (n - 1) ^ (n - 1) := by
  rw [finrank_quotient_eq_natCard (isMonomialIdeal_skeletonParkingIdeal K n 1),
    natCard_standardMonomialExponents_oneSkeleton K hn]

end OneSkeleton

/-! ### 2. Definition 4.3 & Proposition 4.4 (Reduced Signless Laplacian of `K_{n+1}`) -/

section ReducedSignlessLaplacian

/-- **Definition 4.3**: the *reduced signless Laplacian* `Q̃(G)` of a finite simple graph `G` with
distinguished sink vertex `r : V`, obtained by deleting row and column `r` from
`G.signlessLapMatrix R`. -/
@[expose] def reducedSignlessLapMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [AddMonoidWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : V) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} R :=
  (G.signlessLapMatrix R).submatrix Subtype.val Subtype.val

/-- Entry formula for `reducedSignlessLapMatrix`. -/
lemma reducedSignlessLapMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*)
    [AddMonoidWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : V)
    (u v : {x : V // x ≠ r}) :
    reducedSignlessLapMatrix G R r u v = G.signlessLapMatrix R u.1 v.1 := rfl

/-- `Fin n`-indexed reduced signless Laplacian of a simple graph `G` on `Fin (n + 1)` with sink
`0`, deleting row and column `0`. -/
@[expose] def reducedSignlessLapMatrixFin {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (R : Type*)
    [AddMonoidWithOne R] [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) R :=
  (G.signlessLapMatrix R).submatrix Fin.succ Fin.succ

/-- Entry formula for `reducedSignlessLapMatrixFin`. -/
lemma reducedSignlessLapMatrixFin_apply {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (R : Type*)
    [AddMonoidWithOne R] [DecidableRel G.Adj] (i j : Fin n) :
    reducedSignlessLapMatrixFin G R i j = G.signlessLapMatrix R i.succ j.succ := rfl

/-- Deleting row and column `0` via `{v // v ≠ 0}` or via `Fin.succ` gives the same determinant. -/
theorem det_reducedSignlessLapMatrix_zero_eq_fin {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (R : Type*) [CommRing R] [DecidableRel G.Adj] :
    (reducedSignlessLapMatrix G R 0).det = (reducedSignlessLapMatrixFin G R).det := by
  let e : Fin n ≃ {v : Fin (n + 1) // v ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun v ↦ v.1.pred v.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun v ↦ Subtype.ext (Fin.succ_pred v.1 v.2) }
  have hsub : (reducedSignlessLapMatrix G R 0).submatrix e e = reducedSignlessLapMatrixFin G R := by
    ext i j; rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self]

/-- Helper: sequentially subtracting row `0` from all rows in a finset `s` not containing `0`
preserves the determinant. -/
private lemma det_sub_row_zero_finset {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (s : Finset (Fin (m + 1)))
    (h0 : (0 : Fin (m + 1)) ∉ s) :
    (Matrix.of fun i j ↦ if i ∈ s then A i j - A 0 j else A i j).det = A.det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact congrArg Matrix.det (by ext i j; simp)
  | insert a s ha ih =>
    have h0a : a ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self a s)
    have h0s : (0 : Fin (m + 1)) ∉ s := fun h ↦ h0 (Finset.mem_insert_of_mem h)
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j ↦ if i ∈ s then A i j - A 0 j else A i j
    have hM0 : M 0 = A 0 := by ext j; simp [M, h0s]
    have hMa : M a = A a := by ext j; simp [M, ha]
    have hupd : (Matrix.of fun i j ↦ if i ∈ insert a s then A i j - A 0 j else A i j) =
        M.updateRow a (M a + (-1 : R) • M 0) := by
      ext i j
      by_cases hia : i = a
      · subst hia
        simp only [Matrix.of_apply, Finset.mem_insert_self, ↓reduceIte, Matrix.updateRow_self,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMa, hM0]
        ring
      · simp only [Matrix.of_apply, Finset.mem_insert, hia, false_or,
          Matrix.updateRow_ne hia, M]
    rw [hupd, Matrix.det_updateRow_add_smul_self M h0a (-1), ih h0s]

/-- Helper: adding all columns in `s` (`0 ∉ s`) to column `0` preserves the determinant. -/
private lemma det_add_cols_to_zero {m : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (s : Finset (Fin (m + 1)))
    (h0 : (0 : Fin (m + 1)) ∉ s) :
    (Matrix.of fun i j ↦ if j = 0 then B i 0 + ∑ k ∈ s, B i k else B i j).det = B.det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact congrArg Matrix.det (by ext i j; by_cases hj : j = 0 <;> simp [hj])
  | insert a s ha ih =>
    have h0a : (0 : Fin (m + 1)) ≠ a := fun h ↦ h0 (h ▸ Finset.mem_insert_self a s)
    have h0s : (0 : Fin (m + 1)) ∉ s := fun h ↦ h0 (Finset.mem_insert_of_mem h)
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j ↦ if j = 0 then B i 0 + ∑ k ∈ s, B i k else B i j
    have hstep :
        (Matrix.of fun i j ↦ if j = 0 then B i 0 + ∑ k ∈ insert a s, B i k else B i j)ᵀ =
          Mᵀ.updateRow 0 (Mᵀ 0 + (1 : R) • Mᵀ a) := by
      ext j i
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, Matrix.updateRow_self, Pi.add_apply,
          Matrix.transpose_apply, M, Matrix.of_apply, one_smul, h0a.symm, Finset.sum_insert ha]
        ring
      · simp only [hj, ↓reduceIte, Matrix.updateRow_ne hj, Matrix.transpose_apply, M,
          Matrix.of_apply]
    rw [← Matrix.det_transpose, hstep, Matrix.det_updateRow_add_smul_self Mᵀ h0a 1,
      Matrix.det_transpose, ih h0s]

/-- **Proposition 4.4 (determinant of `Q̃(K_{n+1})`)**: over any commutative ring `R` and `n ≥ 1`,
`det (reducedSignlessLapMatrixFin (⊤ : SimpleGraph (Fin (n + 1))) R) =
(2 * n - 1) * (n - 1) ^ (n - 1)`. -/
theorem det_reducedSignlessLapMatrixFin_top (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (reducedSignlessLapMatrixFin (⊤ : SimpleGraph (Fin (n + 1))) R).det =
      (2 * (n : R) - 1) * ((n : R) - 1) ^ (n - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let A := reducedSignlessLapMatrixFin (⊤ : SimpleGraph (Fin (m + 2))) R
  have hA : ∀ i j : Fin (m + 1), A i j = if i = j then ((m + 1 : ℕ) : R) else 1 := by
    intro i j
    dsimp only [A, reducedSignlessLapMatrixFin, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [SimpleGraph.signlessLapMatrix_apply_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : (⊤ : SimpleGraph (Fin (m + 2))).neighborFinset i.succ =
          Finset.univ.erase i.succ := by
        ext x; simp
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp
    · rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ (fun h ↦ hij (Fin.succ_injective _ h))]
      simp [hij, (Fin.succ_injective _).ne hij]
  let s : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have h0s : (0 : Fin (m + 1)) ∉ s := Finset.notMem_erase 0 Finset.univ
  have hs_card : s.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i ∈ s then A i j - A 0 j else A i j
  have hdetAB : B.det = A.det := det_sub_row_zero_finset A s h0s
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if j = 0 then B i 0 + ∑ k ∈ s, B i k else B i j
  have hdetBC : C.det = B.det := det_add_cols_to_zero B s h0s
  have hB0 : ∀ j : Fin (m + 1), B 0 j = if j = 0 then ((m + 1 : ℕ) : R) else 1 := by
    intro j
    simp only [B, Matrix.of_apply, h0s, ↓reduceIte, hA]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  have hBi : ∀ {i : Fin (m + 1)}, i ≠ 0 → ∀ j : Fin (m + 1),
      B i j = if j = 0 then -(m : R) else if j = i then (m : R) else 0 := by
    intro i hi j
    have his : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    simp only [B, Matrix.of_apply, his, ↓reduceIte, hA]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [hi, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hji : j = i
      · subst hji
        simp only [hj0, ↓reduceIte, hi.symm, Nat.cast_add, Nat.cast_one]
        ring
      · have hij : i ≠ j := Ne.symm hji
        simp only [hj0, hji, hij, ↓reduceIte, Ne.symm hj0, sub_self]
  have hC00 : C 0 0 = 2 * ((m + 1 : ℕ) : R) - 1 := by
    simp only [C, Matrix.of_apply, ↓reduceIte, hB0]
    have hsum : ∑ k ∈ s, (if k = 0 then ((m + 1 : ℕ) : R) else 1) = (m : R) := by
      have h1 : ∀ k ∈ s, (if k = 0 then ((m + 1 : ℕ) : R) else 1) = (1 : R) := fun k hk ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp hk).1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hs_card, nsmul_eq_mul, mul_one]
    rw [hsum]
    push_cast
    ring
  have hCi0 : ∀ {i : Fin (m + 1)}, i ≠ 0 → C i 0 = 0 := by
    intro i hi
    have his : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    simp only [C, Matrix.of_apply, ↓reduceIte, hBi hi]
    have hsum : ∑ k ∈ s, (if k = 0 then -(m : R) else if k = i then (m : R) else 0) = (m : R) := by
      have h1 : ∀ k ∈ s,
          (if k = 0 then -(m : R) else if k = i then (m : R) else 0) =
            if k = i then (m : R) else 0 := fun k hk ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp hk).1]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' s i, ite_eq_left his]
    rw [hsum, neg_add_cancel]
  have hCij : ∀ {i j : Fin (m + 1)}, i ≠ 0 → j ≠ 0 → C i j = if j = i then (m : R) else 0 := by
    intro i j hi hj
    simp only [C, Matrix.of_apply, hj, ↓reduceIte, hBi hi]
  have hUT : C.IsUpperTriangular := by
    intro i j hji
    have hi0 : i ≠ 0 := by intro h0; subst h0; exact (Fin.not_lt_zero j) hji
    by_cases hj0 : j = 0
    · subst hj0; exact hCi0 hi0
    · have hne : j ≠ i := ne_of_lt hji
      rw [hCij hi0 hj0, ite_eq_right hne]
  have hdetC : C.det = (2 * ((m + 1 : ℕ) : R) - 1) * (m : R) ^ m := by
    rw [Matrix.det_of_isUpperTriangular hUT, Fin.prod_univ_succ, hC00]
    congr 1
    have hdiag : ∀ t : Fin m, C t.succ t.succ = (m : R) := fun t ↦ by
      rw [hCij (Fin.succ_ne_zero t) (Fin.succ_ne_zero t), ite_eq_left rfl]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hdetAB, ← hdetBC, hdetC, Nat.add_sub_cancel]
  push_cast
  ring

/-- **Proposition 4.4 (`{v // v ≠ 0}` form)**:
`det (reducedSignlessLapMatrix (⊤ : SimpleGraph (Fin (n + 1))) R 0) =
(2 * n - 1) * (n - 1) ^ (n - 1)` for all `n ≥ 1`. -/
theorem det_reducedSignlessLapMatrix_top (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (reducedSignlessLapMatrix (⊤ : SimpleGraph (Fin (n + 1))) R 0).det =
      (2 * (n : R) - 1) * ((n : R) - 1) ^ (n - 1) := by
  rw [det_reducedSignlessLapMatrix_zero_eq_fin, det_reducedSignlessLapMatrixFin_top R hn]

/-- **Proposition 4.4**: for every `n ≥ 1` and nontrivial commutative
semiring `R`, `|stan_n^1| = det Q̃(K_{n+1})`. -/
theorem natCard_standardMonomialExponents_oneSkeleton_eq_det_reducedSignlessLapMatrix
    (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (standardMonomialExponents (skeletonParkingIdeal R n 1)) : ℤ) =
      (reducedSignlessLapMatrix (⊤ : SimpleGraph (Fin (n + 1))) ℤ 0).det := by
  rw [natCard_standardMonomialExponents_oneSkeleton R hn, det_reducedSignlessLapMatrix_top ℤ hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2]
  push_cast
  ring

/-- **Proposition 4.4 (quotient dimension over a field `K`)**: for every `n ≥ 1`,
`dim_K (S / M_n^{(1)}) = det Q̃(K_{n+1})`. -/
theorem finrank_quotient_oneSkeleton_eq_det_reducedSignlessLapMatrix
    (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (Module.finrank K (MvPolynomial (Fin n) K ⧸ skeletonParkingIdeal K n 1) : ℤ) =
      (reducedSignlessLapMatrix (⊤ : SimpleGraph (Fin (n + 1))) ℤ 0).det := by
  rw [finrank_quotient_eq_natCard (isMonomialIdeal_skeletonParkingIdeal K n 1),
    natCard_standardMonomialExponents_oneSkeleton_eq_det_reducedSignlessLapMatrix K hn]

end ReducedSignlessLaplacian

/-! ### 3. Proposition 4.5 (Bapat's Theorem 7.8 on Rooted Spanning `TU`-Subgraphs) -/

section BapatTheorem

/-- A graph `H` on `W` is *odd unicyclic* if it is connected, has `|E(H)| = |W|`, and contains an
odd-length cycle. (On a finite vertex set, connectedness with `|E| = |W|` means `H` has a unique
cycle; existence of an odd cycle means that unique cycle has odd length.) -/
def IsOddUnicyclic {W : Type*} (H : SimpleGraph W) : Prop :=
  H.Connected ∧ Nat.card H.edgeSet = Nat.card W ∧
    ∃ (u : W) (p : H.Walk u u), p.IsCycle ∧ Odd p.length

/-- Definitional expansion of `IsOddUnicyclic`. -/
lemma isOddUnicyclic_iff {W : Type*} (H : SimpleGraph W) :
    IsOddUnicyclic H ↔
      H.Connected ∧ Nat.card H.edgeSet = Nat.card W ∧
        ∃ (u : W) (p : H.Walk u u), p.IsCycle ∧ Odd p.length := by
  rfl

/-- A spanning subgraph `H ≤ G` is a *rooted spanning `TU`-subgraph* of `(G, r)` if the connected
component of `H` containing `r` is a tree and every other connected component of `H` is odd
unicyclic (Bapat, Theorem 7.8; Dochtermann & King, Proposition 4.5). -/
def IsRootedSpanningTUSubgraph {V : Type*} (G : SimpleGraph V) (r : V) (H : SimpleGraph V) :
    Prop :=
  H ≤ G ∧
    (H.induce (H.connectedComponentMk r).supp).IsTree ∧
    ∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk r →
      IsOddUnicyclic (H.induce c.supp)

/-- Definitional expansion of `IsRootedSpanningTUSubgraph`. -/
lemma isRootedSpanningTUSubgraph_iff {V : Type*} (G : SimpleGraph V) (r : V) (H : SimpleGraph V) :
    IsRootedSpanningTUSubgraph G r H ↔
      H ≤ G ∧
        (H.induce (H.connectedComponentMk r).supp).IsTree ∧
        ∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk r →
          IsOddUnicyclic (H.induce c.supp) := by
  rfl

/-- Number `c(H)` of non-root (unicyclic) connected components of `H` relative to root `r`. -/
noncomputable def numUnicyclicComponents {V : Type*} (H : SimpleGraph V) (r : V) : ℕ :=
  Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk r}

/-- `Nat.card` definitional expansion of `numUnicyclicComponents`. -/
lemma numUnicyclicComponents_eq_natCard {V : Type*} (H : SimpleGraph V) (r : V) :
    numUnicyclicComponents H r =
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk r} := by
  rfl

/-- Finset of all rooted spanning `TU`-subgraphs of `(G, r)`. -/
noncomputable def spanningTUSubgraphs {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    Finset (SimpleGraph V) :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (fun H : SimpleGraph V ↦ IsRootedSpanningTUSubgraph G r H)
  (@Finset.univ (SimpleGraph V) (by classical infer_instance)).filter
    fun H ↦ IsRootedSpanningTUSubgraph G r H

lemma mem_spanningTUSubgraphs {V : Type*} [Fintype V] {G H : SimpleGraph V} {r : V} :
    H ∈ spanningTUSubgraphs G r ↔ IsRootedSpanningTUSubgraph G r H := by
  classical
  simp [spanningTUSubgraphs]

end BapatTheorem

end Papers.arxiv_1806_04289

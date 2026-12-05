module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_03749.SpanningTrees
public import Papers.arxiv_1803_03749.Determinants
public import Papers.arxiv_1803_03749.KirchhoffMatrix
public import PaperLib.Combinatorics.Graph.PruferCode
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Simple

/-!
# Cayley's Formula and Complete Bipartite Graphs (§6 of *Counting trees in a graph*)

Formalization of Section 6 (*Формула Кэли*, `trees.tex` lines 677–734) and the Prüfer-code
remark (`trees.tex` lines 787–788) of Anton Petrunin's *"Counting trees in a graph"*
(`arXiv:1803.03749v1`), developed on canonical multigraph carriers under standard Lean axioms:

- **Complete graph $\Pi_n$ (`completeMultigraph`)**: the loopless simple multigraph on `Fin n`
  with one edge for each unordered pair of distinct vertices, uniform vertex degree `n - 1`, and
  Kirchhoff minor `K_{\Pi_{k+1}} = (k + 1) I_k - J_k` (`kirchhoffMinor_completeMultigraph`).
- **Determinant of `(c + 1) I_m - J_m` and Cayley's formula
  (`spanningTreeCount_completeMultigraph`)**: direct axiomatic evaluation
  `det ((c + 1) I_m - J_m) = (c + 1 - m) * (c + 1) ^ (m - 1)` from `IsDeterminantFunction`,
  giving `|K_{\Pi_n}| = n ^ (n - 2)` and `τ(Π_n) = n ^ (n - 2)` for all `n ≥ 1` via Kirchhoff's
  Matrix–Tree Theorem (`(**)`).
- **Prüfer code connection (`completeMultigraphSpanningTreeEquivSimpleTree`)**: canonical bijection
  between spanning-tree edge sets of `completeMultigraph n` and `SimpleGraph` trees on `Fin n`,
  identifying `τ(Π_{n+2})` with `Nat.card {T : SimpleGraph (Fin (n + 2)) // T.IsTree}`
  (`= (n + 2) ^ n`).
- **Complete bipartite graph $\Pi_{m,n}$ (`completeBipartiteMultigraph`) and Section 6 Exercise**:
  block-determinant evaluation of the Kirchhoff minor of $\Pi_{m,n}$ giving
  `τ(Π_{m,n}) = m ^ (n - 1) * n ^ (m - 1)` for `1 ≤ m` and `1 ≤ n`, together with Petrunin's
  displayed benchmark `τ(Π_{4,3}) = 432`.
-/

public section

open Set Matrix
open scoped Graph Sym2

namespace Papers.arxiv_1803_03749

/-! ### 1. Determinant of `(c + 1) I_m - J_m` via Determinant Axioms (`trees.tex`, 711) -/

section CayleyMinorModel

/-- The `m × m` Laplacian-minor matrix `(c + 1) I_m - J_m`, having `c` on the diagonal and `-1`
off the diagonal (`trees.tex`, lines 696–708). -/
@[expose] def cayleyMinorMatrix (m : ℕ) {R : Type*} [Ring R] (c : R) :
    Matrix (Fin m) (Fin m) R :=
  (c + 1) • (1 : Matrix (Fin m) (Fin m) R) - Matrix.of fun _ _ ↦ (1 : R)

private lemma cayleyMinorMatrix_diag {m : ℕ} {R : Type*} [Ring R] (c : R) (i : Fin m) :
    cayleyMinorMatrix m c i i = c := by
  simp [cayleyMinorMatrix]

private lemma cayleyMinorMatrix_off_diag {m : ℕ} {R : Type*} [Ring R] (c : R)
    {i j : Fin m} (hij : i ≠ j) :
    cayleyMinorMatrix m c i j = -1 := by
  simp [cayleyMinorMatrix, hij]

private lemma cayleyMinor_step1 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) (c : R) :
    D ((cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ c + 1 - ((k + 1 : ℕ) : R))) =
      D (cayleyMinorMatrix (k + 1) c) := by
  have haux : ∀ s : Finset (Fin k),
      D ((cayleyMinorMatrix (k + 1) c).updateRow 0
        ((cayleyMinorMatrix (k + 1) c) 0 + ∑ j ∈ s, (cayleyMinorMatrix (k + 1) c) j.succ)) =
      D (cayleyMinorMatrix (k + 1) c) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [updateRow_eq_self]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      let A := (cayleyMinorMatrix (k + 1) c).updateRow 0
        ((cayleyMinorMatrix (k + 1) c) 0 + ∑ j ∈ s, (cayleyMinorMatrix (k + 1) c) j.succ)
      have hAa : A a.succ = (cayleyMinorMatrix (k + 1) c) a.succ := by
        simp [A, Fin.succ_ne_zero]
      have hupd : A.updateRow 0 (A 0 + (1 : R) • A a.succ) =
          (cayleyMinorMatrix (k + 1) c).updateRow 0
            ((cayleyMinorMatrix (k + 1) c) 0 +
              ((cayleyMinorMatrix (k + 1) c) a.succ +
                ∑ j ∈ s, (cayleyMinorMatrix (k + 1) c) j.succ)) := by
        ext i l
        by_cases hi : i = 0
        · subst hi
          simp only [A, updateRow_self, Pi.add_apply, one_smul, hAa]
          ring
        · simp [A, hi]
      rw [← hupd, hD.det_updateRow_add_smul_self A (Fin.succ_ne_zero a) 1, ih]
  have hrow0 : (cayleyMinorMatrix (k + 1) c).updateRow 0
      ((cayleyMinorMatrix (k + 1) c) 0 + ∑ j : Fin k, (cayleyMinorMatrix (k + 1) c) j.succ) =
      (cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ c + 1 - ((k + 1 : ℕ) : R)) := by
    ext i l
    by_cases hi : i = 0
    · subst hi
      simp only [updateRow_self, Pi.add_apply, Finset.sum_apply]
      induction l using Fin.cases with
      | zero =>
        have hsum : ∑ j : Fin k, cayleyMinorMatrix (k + 1) c j.succ 0 = -((k : ℕ) : R) := by
          have hterm : ∀ j : Fin k, cayleyMinorMatrix (k + 1) c j.succ 0 = -1 := fun j ↦
            cayleyMinorMatrix_off_diag c (Fin.succ_ne_zero j)
          simp [Finset.sum_congr rfl fun j _ ↦ hterm j]
        rw [cayleyMinorMatrix_diag, hsum]
        push_cast
        ring
      | succ l' =>
        have hsplit : ∑ j : Fin k, cayleyMinorMatrix (k + 1) c j.succ l'.succ =
            cayleyMinorMatrix (k + 1) c l'.succ l'.succ +
              ∑ j ∈ Finset.univ.erase l', cayleyMinorMatrix (k + 1) c j.succ l'.succ :=
          (Finset.add_sum_erase Finset.univ
            (fun j ↦ cayleyMinorMatrix (k + 1) c j.succ l'.succ) (Finset.mem_univ l')).symm
        have herase : ∑ j ∈ Finset.univ.erase l', cayleyMinorMatrix (k + 1) c j.succ l'.succ =
            -((k - 1 : ℕ) : R) := by
          have hterm : ∀ j ∈ Finset.univ.erase l',
              cayleyMinorMatrix (k + 1) c j.succ l'.succ = -1 := by
            intro j hj
            have hjl : j.succ ≠ l'.succ := (Fin.succ_injective k).ne (Finset.ne_of_mem_erase hj)
            exact cayleyMinorMatrix_off_diag c hjl
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ l'), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        rw [cayleyMinorMatrix_off_diag c (Fin.succ_ne_zero l').symm, hsplit,
          cayleyMinorMatrix_diag, herase]
        have hlt := l'.isLt
        have hk1 : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
          rw [Nat.cast_sub hk1]
          norm_num
        rw [hcast]
        push_cast
        ring
    · simp [hi]
  rw [← hrow0]
  exact haux Finset.univ

private lemma cayleyMinor_step3 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) (c : R) :
    D (Matrix.of (Fin.cases (fun _ ↦ (1 : R))
      (fun i' j ↦ if i'.succ = j then c + 1 else 0))) =
    D ((cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ 1)) := by
  let M₂ := (cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ 1)
  let step3Mat : Finset (Fin k) → Matrix (Fin (k + 1)) (Fin (k + 1)) R := fun s ↦
    Matrix.of (Fin.cases (fun _ ↦ (1 : R))
      (fun i' j ↦ if i' ∈ s then (if i'.succ = j then c + 1 else 0) else M₂ i'.succ j))
  suffices h : ∀ s : Finset (Fin k), D (step3Mat s) = D M₂ by
    have huniv : step3Mat Finset.univ =
        Matrix.of (Fin.cases (fun _ ↦ (1 : R))
          (fun i' j ↦ if i'.succ = j then c + 1 else 0)) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step3Mat]
      | succ b => simp [step3Mat]
    rw [← huniv]
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    congr 1
    ext i j
    induction i using Fin.cases with
    | zero => simp [step3Mat, M₂]
    | succ b => simp [step3Mat]
  | @insert a s ha ih =>
    have hA0 : step3Mat s 0 = fun _ ↦ 1 := by
      ext j; simp [step3Mat]
    have hAa : step3Mat s a.succ = M₂ a.succ := by
      ext j; simp [step3Mat, ha]
    have hupd : (step3Mat s).updateRow a.succ ((step3Mat s) a.succ + (1 : R) • (step3Mat s) 0) =
        step3Mat (insert a s) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step3Mat, (Fin.succ_ne_zero a).symm]
      | succ b =>
        by_cases hba : b = a
        · subst hba
          simp only [updateRow_self, Pi.add_apply, one_smul, hAa, hA0, step3Mat, of_apply,
            Fin.cases_succ, Finset.mem_insert_self, ↓reduceIte]
          by_cases hj : b.succ = j
          · subst hj; simp [M₂, Fin.succ_ne_zero, cayleyMinorMatrix_diag]
          · simp [M₂, Fin.succ_ne_zero, cayleyMinorMatrix_off_diag c hj, hj]
        · have hbs : b.succ ≠ a.succ := (Fin.succ_injective k).ne hba
          simp [step3Mat, hbs, hba]
    rw [← hupd, hD.det_updateRow_add_smul_self (step3Mat s) (Fin.succ_ne_zero a).symm 1, ih]

private lemma cayleyMinor_step4 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) (c : R) :
    D (Matrix.of (Fin.cases (fun _ ↦ (1 : R))
      (fun i' j ↦ if i'.succ = j then c + 1 else 0))) =
    (c + 1) ^ k * D ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ ↦ 1)) := by
  let M₄ := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ ↦ 1)
  let step4Mat : Finset (Fin k) → Matrix (Fin (k + 1)) (Fin (k + 1)) R := fun s ↦
    Matrix.of (Fin.cases (fun _ ↦ (1 : R))
      (fun i' j ↦ if i' ∈ s then (if i'.succ = j then c + 1 else 0)
        else (if i'.succ = j then 1 else 0)))
  suffices h : ∀ s : Finset (Fin k), D (step4Mat s) = (c + 1) ^ s.card * D M₄ by
    have huniv : step4Mat Finset.univ =
        Matrix.of (Fin.cases (fun _ ↦ (1 : R))
          (fun i' j ↦ if i'.succ = j then c + 1 else 0)) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step4Mat]
      | succ b => simp [step4Mat]
    rw [← huniv, h Finset.univ, Finset.card_univ, Fintype.card_fin]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    ext i j
    induction i using Fin.cases with
    | zero => simp [step4Mat, M₄]
    | succ b =>
      by_cases hj : b.succ = j
      · subst hj; simp [step4Mat, M₄, Fin.succ_ne_zero]
      · simp [step4Mat, M₄, Fin.succ_ne_zero, hj]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    have hupd : (step4Mat s).updateRow a.succ ((c + 1) • (step4Mat s) a.succ) =
        step4Mat (insert a s) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step4Mat, (Fin.succ_ne_zero a).symm]
      | succ b =>
        by_cases hba : b = a
        · subst hba
          by_cases hj : b.succ = j
          · rcases hj with rfl; simp [step4Mat, ha]
          · simp [step4Mat, ha, hj]
        · have hbs : b.succ ≠ a.succ := (Fin.succ_injective k).ne hba
          simp [step4Mat, hbs, hba]
    rw [← hupd, hD.det_updateRow_smul (step4Mat s) a.succ (c + 1), ih]

private lemma cayleyMinor_step5 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) :
    D ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ ↦ 1)) = 1 := by
  let M₄ := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ ↦ 1)
  have haux : ∀ s : Finset (Fin k),
      D (M₄.updateRow 0 (M₄ 0 + ∑ j ∈ s, (-1 : R) • M₄ j.succ)) = D M₄ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [updateRow_eq_self]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      let A := M₄.updateRow 0 (M₄ 0 + ∑ j ∈ s, (-1 : R) • M₄ j.succ)
      have hAa : A a.succ = M₄ a.succ := by simp [A, Fin.succ_ne_zero]
      have hupd : A.updateRow 0 (A 0 + (-1 : R) • A a.succ) =
          M₄.updateRow 0 (M₄ 0 + ((-1 : R) • M₄ a.succ + ∑ j ∈ s, (-1 : R) • M₄ j.succ)) := by
        ext i l
        by_cases hi : i = 0
        · subst hi
          simp only [A, updateRow_self, Pi.add_apply, hAa]
          ring
        · simp [A, hi]
      rw [← hupd, hD.det_updateRow_add_smul_self A (Fin.succ_ne_zero a) (-1), ih]
  have hone : M₄.updateRow 0 (M₄ 0 + ∑ j : Fin k, (-1 : R) • M₄ j.succ) = 1 := by
    ext i j
    induction i using Fin.cases with
    | zero =>
      simp only [updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      induction j using Fin.cases with
      | zero =>
        have h0 : ∀ a : Fin k, M₄ a.succ 0 = 0 := fun a ↦ by simp [M₄, Fin.succ_ne_zero]
        simp [M₄, h0]
      | succ l' =>
        have hsplit : ∑ a : Fin k, (-1 : R) * M₄ a.succ l'.succ =
            (-1 : R) * M₄ l'.succ l'.succ +
              ∑ a ∈ Finset.univ.erase l', (-1 : R) * M₄ a.succ l'.succ :=
          (Finset.add_sum_erase Finset.univ
            (fun a ↦ (-1 : R) * M₄ a.succ l'.succ) (Finset.mem_univ l')).symm
        have herase : ∑ a ∈ Finset.univ.erase l', (-1 : R) * M₄ a.succ l'.succ = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hal : a.succ ≠ l'.succ := (Fin.succ_injective k).ne (Finset.ne_of_mem_erase ha)
          simp [M₄, Fin.succ_ne_zero, hal]
        rw [hsplit, herase]
        simp [M₄, Fin.succ_ne_zero, one_apply_ne (Fin.succ_ne_zero l').symm]
    | succ b =>
      by_cases hbj : b.succ = j
      · rcases hbj with rfl; simp [M₄, Fin.succ_ne_zero]
      · simp [M₄, Fin.succ_ne_zero, hbj]
  have h := haux Finset.univ
  rw [hone, hD.det_one] at h
  exact h.symm

/-- Direct evaluation of `D ((c + 1) I_m - J_m) = (c + 1 - m) * (c + 1) ^ (m - 1)` from
Petrunin's three determinant axioms `IsDeterminantFunction D` (`trees.tex`, line 711). -/
theorem det_cayleyMinorMatrix_of_isDeterminantFunction {m : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin m) (Fin m) R → R} (hD : IsDeterminantFunction D)
    (hm : 1 ≤ m) (c : R) :
    D (cayleyMinorMatrix m c) = (c + 1 - (m : R)) * (c + 1) ^ (m - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hsmul : ((cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ 1)).updateRow 0
      ((c + 1 - ((k + 1 : ℕ) : R)) •
        ((cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ 1)) 0) =
      (cayleyMinorMatrix (k + 1) c).updateRow 0 (fun _ ↦ c + 1 - ((k + 1 : ℕ) : R)) := by
    ext i l
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [← cayleyMinor_step1 hD c, ← hsmul, hD.det_updateRow_smul,
    ← cayleyMinor_step3 hD c, cayleyMinor_step4 hD c, cayleyMinor_step5 hD]
  simp only [Nat.succ_sub_one, mul_one, Nat.succ_eq_add_one]

/-- Closed-form determinant of `(c + 1) I_m - J_m` over any commutative ring `R`. -/
theorem det_cayleyMinorMatrix {m : ℕ} {R : Type*} [CommRing R] (hm : 1 ≤ m) (c : R) :
    (cayleyMinorMatrix m c).det = (c + 1 - (m : R)) * (c + 1) ^ (m - 1) :=
  det_cayleyMinorMatrix_of_isDeterminantFunction matrixDet_isDeterminantFunction hm c

/-- Cayley minor determinant specialization: for `n ≥ 2`,
`det (n I_{n - 1} - J_{n - 1}) = n ^ (n - 2)` (`trees.tex`, line 712). -/
theorem det_cayleyMinorMatrix_cayley {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    (cayleyMinorMatrix (n - 1) ((n : R) - 1)).det = (n : R) ^ (n - 2) := by
  rw [det_cayleyMinorMatrix (by omega)]
  have hsub : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h1 : ((n : R) - 1 + 1 - ((n - 1 : ℕ) : R)) = 1 := by rw [hsub]; ring
  have h2 : ((n : R) - 1 + 1) = (n : R) := by ring
  have h3 : n - 1 - 1 = n - 2 := by omega
  rw [h1, h2, h3, one_mul]

end CayleyMinorModel

/-! ### 2. Complete Graph $\Pi_n$ and Cayley's Formula (`trees.tex`, lines 680–724) -/

section CompleteGraph

/-- Petrunin's complete graph $\Pi_n$ on `n` vertices (`Fin n`), in which every pair of distinct
vertices is joined by a unique unordered edge. -/
@[expose] def completeMultigraph (n : ℕ) : Graph (Fin n) (Sym2 (Fin n)) where
  vertexSet := Set.univ
  edgeSet := {e : Sym2 (Fin n) | ¬ e.IsDiag}
  IsLink e x y := ¬ e.IsDiag ∧ s(x, y) = e
  isLink_symm _ _ := { symm _ _ h := ⟨h.1, Sym2.eq_swap.trans h.2⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hu hx := by
    rcases Sym2.eq_iff.mp (hu.2.trans hx.2.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    induction e using Sym2.ind with
    | _ x y => exact ⟨fun h ↦ ⟨x, y, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp]
theorem completeMultigraph_vertexSet (n : ℕ) : V(completeMultigraph n) = Set.univ := rfl

@[simp]
theorem completeMultigraph_edgeSet (n : ℕ) :
    E(completeMultigraph n) = {e : Sym2 (Fin n) | ¬ e.IsDiag} := rfl

@[simp]
theorem completeMultigraph_isLink (n : ℕ) (e : Sym2 (Fin n)) (x y : Fin n) :
    (completeMultigraph n).IsLink e x y ↔ ¬ e.IsDiag ∧ s(x, y) = e := Iff.rfl

instance completeMultigraph_loopless (n : ℕ) : (completeMultigraph n).Loopless where
  not_isLoopAt _ x h := h.1 (h.2 ▸ Sym2.diag_isDiag x)

instance completeMultigraph_simple (n : ℕ) : (completeMultigraph n).Simple where
  eq_of_isLink _ _ _ _ he hf := he.2.symm.trans hf.2

instance instFintypeEdgeSetCompleteMultigraph (n : ℕ) : Fintype E(completeMultigraph n) :=
  Subtype.fintype fun e : Sym2 (Fin n) ↦ ¬ e.IsDiag

/-- Every vertex of the complete graph $\Pi_n$ has degree `n - 1` (`trees.tex`, line 694). -/
theorem completeMultigraph_degree {n : ℕ} (v : Fin n) :
    (completeMultigraph n).degree v = n - 1 := by
  have hloop : (completeMultigraph n).loopSet v = ∅ :=
    eq_empty_of_forall_notMem fun e he ↦ (completeMultigraph n).not_isLoopAt e v he
  have hdeg : (completeMultigraph n).degree v = ((completeMultigraph n).incidenceSet v).ncard := by
    rw [(completeMultigraph n).degree_eq_ncard_add_ncard_of_finite v, hloop, Set.ncard_empty,
      add_zero]
  have hinc : (completeMultigraph n).incidenceSet v =
      (fun u : Fin n ↦ s(v, u)) '' ((Finset.univ.erase v : Finset (Fin n)) : Set (Fin n)) := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, completeMultigraph_isLink, mem_image,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, fun ⟨u, huv, he⟩ ↦ ⟨u, he ▸ Sym2.mk_isDiag_iff.not.mpr (Ne.symm huv), he⟩⟩
    rintro ⟨u, hdiag, rfl⟩
    exact ⟨u, fun huv ↦ hdiag (huv ▸ Sym2.diag_isDiag u), rfl⟩
  have hinj : Set.InjOn (fun u : Fin n ↦ s(v, u))
      ((Finset.univ.erase v : Finset (Fin n)) : Set (Fin n)) := by
    intro u₁ _ u₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [hdeg, hinc, hinj.ncard_image, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma multigraphAdjMatrix_completeMultigraph_apply (n : ℕ) (i j : Fin n) :
    multigraphAdjMatrix (completeMultigraph n) i j = if i = j then 0 else 1 := by
  classical
  split_ifs with hij
  · subst hij
    exact multigraphAdjMatrix_diag_of_loopless (completeMultigraph n) i
  · rw [multigraphAdjMatrix_apply_eq_card]
    have hdiag : ¬ s(i, j).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij
    have hfilt : (Finset.univ.filter fun e : E(completeMultigraph n) ↦
        (completeMultigraph n).IsLink e.1 i j) = {⟨s(i, j), hdiag⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, completeMultigraph_isLink,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hs⟩ ↦ Subtype.ext hs.symm, fun he ↦ he ▸ ⟨hdiag, rfl⟩⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- The Kirchhoff minor `K_{\Pi_{k+1}}` of the complete graph $\Pi_{k+1}$ has diagonal entries `k`
and off-diagonal entries `-1`, matching `cayleyMinorMatrix k k` (`trees.tex`, lines 696–708). -/
theorem kirchhoffMinor_completeMultigraph (k : ℕ) :
    kirchhoffMinor (completeMultigraph (k + 1)) = cayleyMinorMatrix k ((k : ℤ)) := by
  ext i j
  rw [kirchhoffMinor_apply, kirchhoffLaplacian_eq_degree_sub_adj_of_loopless, Matrix.sub_apply,
    multigraphAdjMatrix_completeMultigraph_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, completeMultigraph_degree, cayleyMinorMatrix_diag]
    simp
  · have hne : i.castSucc ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hij
    rw [Matrix.diagonal_apply_ne _ hne, cayleyMinorMatrix_off_diag _ hij]
    simp [hne]

/-- Determinant of the Kirchhoff minor of $\Pi_n$ (`trees.tex`, line 712): `|K_{\Pi_n}| = n^{n-2}`
for `n ≥ 2`. -/
theorem det_kirchhoffMinor_completeMultigraph {n : ℕ} (hn : 2 ≤ n) :
    (kirchhoffMinor (completeMultigraph ((n - 1) + 1))).det = (n : ℤ) ^ (n - 2) := by
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
  rw [kirchhoffMinor_completeMultigraph, hsub]
  exact det_cayleyMinorMatrix_cayley hn

/-- The 1-vertex complete graph $\Pi_1$ has a unique spanning tree: `τ(Π_1) = 1`. -/
theorem spanningTreeCount_completeMultigraph_one :
    (completeMultigraph 1).spanningTreeCount = 1 := by
  have hE : E(completeMultigraph 1) = ∅ :=
    eq_empty_of_forall_notMem fun e he ↦
      he (Subsingleton.elim e s(0, 0) ▸ Sym2.diag_isDiag (0 : Fin 1))
  have hconn : (completeMultigraph 1).Connected := by
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨0, mem_univ _⟩, fun x y _ _ ↦ Subsingleton.elim x y ▸ Graph.Reachable.refl (mem_univ x)⟩
  have htree : (completeMultigraph 1).IsTree :=
    (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr
      ⟨hconn, by rw [hE]; simp [Set.ncard_univ]⟩
  exact spanningTreeCount_eq_one_of_isTree htree

/-- **Cayley's Formula (`trees.tex`, line 714)**: for `n ≥ 2`, the number of spanning trees of
the complete graph $\Pi_n$ is `τ(Π_n) = n ^ (n - 2)`. -/
theorem spanningTreeCount_completeMultigraph {n : ℕ} (hn : 2 ≤ n) :
    (completeMultigraph n).spanningTreeCount = n ^ (n - 2) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hdet : ((completeMultigraph (k + 1)).spanningTreeCount : ℤ) =
      ((k + 1 : ℕ) : ℤ) ^ (k + 1 - 2) := by
    rw [spanningTreeCount_eq_det_kirchhoffMinor (completeMultigraph (k + 1)) rfl,
      kirchhoffMinor_completeMultigraph]
    have hk : (k : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hk]
    exact det_cayleyMinorMatrix_cayley hn
  push_cast at hdet
  exact Int.ofNat.inj hdet

/-- Cayley's formula `τ(Π_n) = n ^ (n - 2)` for every positive integer `n ≥ 1` (`trees.tex`,
line 715). -/
theorem spanningTreeCount_completeMultigraph_pos {n : ℕ} (hn : 1 ≤ n) :
    (completeMultigraph n).spanningTreeCount = n ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact spanningTreeCount_completeMultigraph_one
  · exact spanningTreeCount_completeMultigraph hgt

/-- Small complete-graph spanning-tree counts matching Petrunin's illustration (`Π_2`, `Π_3`,
`Π_4`, `Π_5`). -/
theorem spanningTreeCount_completeMultigraph_two :
    (completeMultigraph 2).spanningTreeCount = 1 := by
  rw [spanningTreeCount_completeMultigraph (by decide)]; norm_num

theorem spanningTreeCount_completeMultigraph_three :
    (completeMultigraph 3).spanningTreeCount = 3 := by
  rw [spanningTreeCount_completeMultigraph (by decide)]; norm_num

theorem spanningTreeCount_completeMultigraph_four :
    (completeMultigraph 4).spanningTreeCount = 16 := by
  rw [spanningTreeCount_completeMultigraph (by decide)]; norm_num

theorem spanningTreeCount_completeMultigraph_five :
    (completeMultigraph 5).spanningTreeCount = 125 := by
  rw [spanningTreeCount_completeMultigraph (by decide)]; norm_num

end CompleteGraph

/-! ### 3. Prüfer Code Equivalence (`trees.tex`, lines 787–788) -/

section PruferConnection

private lemma ofSimpleGraph_isTree_iff {α : Type*} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).IsTree ↔ H.IsTree := by
  have hloop : (Graph.ofSimpleGraph H).Loopless := by
    rw [Graph.loopless_iff_forall_ne_of_adj]
    intro u v huv
    exact H.ne_of_adj ((Graph.ofSimpleGraph_adj_iff u v).mp huv)
  rw [Graph.isTree_iff_loopless_and_existsUnique_isPath, SimpleGraph.isTree_iff_existsUnique_path]
  refine ⟨fun ⟨_, hne, huniq⟩ ↦ ⟨?_, fun x y ↦ ?_⟩,
    fun ⟨hne, huniq⟩ ↦ ⟨hloop, ?_, fun x _ y _ ↦ ?_⟩⟩
  · obtain ⟨x, _⟩ := hne
    exact ⟨x⟩
  · obtain ⟨p, hp, hp_uniq⟩ := huniq x (mem_univ x) y (mem_univ y)
    refine ⟨p.toSimpleGraph, (Graph.Walk.isPath_toSimpleGraph_iff p).mpr hp, fun q hq ↦ ?_⟩
    have hq' : q.toGraph.IsPath := (SimpleGraph.Walk.isPath_toGraph_iff q).mpr hq
    exact (SimpleGraph.Walk.toSimpleGraph_toGraph q).symm.trans
      (congrArg Graph.Walk.toSimpleGraph (hp_uniq q.toGraph hq'))
  · obtain ⟨x⟩ := hne
    exact ⟨x, mem_univ x⟩
  · obtain ⟨p, hp, hp_uniq⟩ := huniq x y
    refine ⟨p.toGraph, (SimpleGraph.Walk.isPath_toGraph_iff p).mpr hp, fun q hq ↦ ?_⟩
    have hq' : q.toSimpleGraph.IsPath := (Graph.Walk.isPath_toSimpleGraph_iff q).mpr hq
    exact (Graph.Walk.toGraph_toSimpleGraph q).symm.trans
      (congrArg SimpleGraph.Walk.toGraph (hp_uniq q.toSimpleGraph hq'))

private lemma completeMultigraph_restrict_eq_ofSimpleGraph {n : ℕ} {S : Set (Sym2 (Fin n))}
    (hS : S ⊆ E(completeMultigraph n)) :
    (completeMultigraph n).restrict S = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet S) := by
  have hedge : (SimpleGraph.fromEdgeSet S).edgeSet = S := by
    ext e
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hS he⟩⟩
  refine Graph.ext rfl fun e x y ↦ ?_
  rw [Graph.restrict_isLink, completeMultigraph_isLink, Graph.ofSimpleGraph_isLink, hedge]
  exact ⟨fun ⟨heS, _, hs⟩ ↦ ⟨hs.symm, hs ▸ heS⟩,
    fun ⟨hs, heS⟩ ↦ ⟨heS, hS heS, hs.symm⟩⟩

/-- Canonical bijection between spanning-tree edge sets of `completeMultigraph n` and `SimpleGraph`
trees on `Fin n` (`trees.tex`, line 787). -/
def completeMultigraphSpanningTreeEquivSimpleTree (n : ℕ) :
    (completeMultigraph n).spanningTreeSets ≃ {T : SimpleGraph (Fin n) // T.IsTree} where
  toFun S :=
    ⟨SimpleGraph.fromEdgeSet S.1,
      (ofSimpleGraph_isTree_iff _).mp
        ((completeMultigraph_restrict_eq_ofSimpleGraph S.2.1) ▸ S.2.2.isTree)⟩
  invFun T :=
    have hsub : T.1.edgeSet ⊆ E(completeMultigraph n) :=
      fun _ he ↦ T.1.not_isDiag_of_mem_edgeSet he
    ⟨T.1.edgeSet, hsub, (Graph.isSpanningTree_def _ _).mpr
      ⟨(completeMultigraph n).restrict_isSpanningSubgraph T.1.edgeSet, by
        rw [completeMultigraph_restrict_eq_ofSimpleGraph hsub, SimpleGraph.fromEdgeSet_edgeSet]
        exact (ofSimpleGraph_isTree_iff T.1).mpr T.2⟩⟩
  left_inv S := Subtype.ext <| by
    dsimp only
    ext e
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, S.2.1 he⟩⟩
  right_inv T := Subtype.ext (SimpleGraph.fromEdgeSet_edgeSet T.1)

/-- The spanning-tree count of `completeMultigraph (n + 2)` equals the number of labeled
`SimpleGraph` trees on `Fin (n + 2)`, connecting Petrunin's determinant formula to the Prüfer
code bijection (`SimpleGraph.pruferEquiv`). -/
theorem spanningTreeCount_completeMultigraph_eq_card_isTree (n : ℕ) :
    (completeMultigraph (n + 2)).spanningTreeCount =
      Nat.card {T : SimpleGraph (Fin (n + 2)) // T.IsTree} := by
  let e := (completeMultigraphSpanningTreeEquivSimpleTree (n + 2)).trans (Equiv.Set.univ _).symm
  rw [Graph.spanningTreeCount_def, Set.ncard_congr' e, Set.ncard_univ]

/-- Prüfer-code proof of Cayley's formula (`trees.tex`, line 787):
`τ(Π_{n+2}) = Nat.card {T : SimpleGraph (Fin (n + 2)) // T.IsTree} = (n + 2) ^ n`. -/
theorem spanningTreeCount_completeMultigraph_of_pruferCode (n : ℕ) :
    (completeMultigraph (n + 2)).spanningTreeCount = (n + 2) ^ n :=
  (spanningTreeCount_completeMultigraph_eq_card_isTree n).trans
    (SimpleGraph.natCard_isTree_fin_add_two n)

end PruferConnection

/-! ### 4. Complete Bipartite Graph $\Pi_{m,n}$ and Section 6 Exercise (`trees.tex`, 726–733) -/

section CompleteBipartiteGraph

/-- Petrunin's complete bipartite graph $\Pi_{m,n}$ (`trees.tex`, line 726), whose vertex set is
partitioned into parts `Fin m` and `Fin n` with one edge `(i, j)` joining every `Sum.inl i` to
every `Sum.inr j`. -/
@[expose] def completeBipartiteMultigraph (m n : ℕ) : Graph (Fin m ⊕ Fin n) (Fin m × Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s(Sum.inl e.1, Sum.inr e.2)
  isLink_symm _ _ := { symm _ _ h := Sym2.eq_swap.trans h }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hu hx := by
    rcases Sym2.eq_iff.mp (hu.trans hx.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨Sum.inl e.1, Sum.inr e.2, rfl⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp]
theorem completeBipartiteMultigraph_vertexSet (m n : ℕ) :
    V(completeBipartiteMultigraph m n) = Set.univ := rfl

@[simp]
theorem completeBipartiteMultigraph_edgeSet (m n : ℕ) :
    E(completeBipartiteMultigraph m n) = Set.univ := rfl

@[simp]
theorem completeBipartiteMultigraph_isLink (m n : ℕ) (e : Fin m × Fin n)
    (x y : Fin m ⊕ Fin n) :
    (completeBipartiteMultigraph m n).IsLink e x y ↔
      s(x, y) = s(Sum.inl e.1, Sum.inr e.2) := Iff.rfl

instance completeBipartiteMultigraph_loopless (m n : ℕ) :
    (completeBipartiteMultigraph m n).Loopless where
  not_isLoopAt e x h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h2.symm.trans h1)

instance completeBipartiteMultigraph_simple (m n : ℕ) :
    (completeBipartiteMultigraph m n).Simple where
  eq_of_isLink e f x y he hf := by
    simp only [completeBipartiteMultigraph_isLink] at he hf
    rcases Sym2.eq_iff.mp (he.symm.trans hf) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 Sum.inl_ne_inr

instance instFintypeEdgeSetCompleteBipartiteMultigraph (m n : ℕ) :
    Fintype E(completeBipartiteMultigraph m n) :=
  Subtype.fintype fun _ : Fin m × Fin n ↦ True

private def completeBipartiteFinGraph (m n : ℕ) : Graph (Fin (m + n)) (Fin m × Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s(Fin.castAdd n e.1, Fin.natAdd m e.2)
  isLink_symm _ _ := { symm _ _ h := Sym2.eq_swap.trans h }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hu hx := by
    rcases Sym2.eq_iff.mp (hu.trans hx.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨Fin.castAdd n e.1, Fin.natAdd m e.2, rfl⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

private instance completeBipartiteFinGraph_loopless (m n : ℕ) :
    (completeBipartiteFinGraph m n).Loopless where
  not_isLoopAt e x h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt := e.1.isLt
      have hval : (Fin.castAdd n e.1 : Fin (m + n)).val = (Fin.natAdd m e.2 : Fin (m + n)).val :=
        congrArg Fin.val (h1.symm.trans h2)
      simp at hval
      omega
    · have hlt := e.1.isLt
      have hval : (Fin.castAdd n e.1 : Fin (m + n)).val = (Fin.natAdd m e.2 : Fin (m + n)).val :=
        congrArg Fin.val (h2.symm.trans h1)
      simp at hval
      omega

private instance instFintypeEdgeSetCompleteBipartiteFinGraph (m n : ℕ) :
    Fintype E(completeBipartiteFinGraph m n) :=
  Subtype.fintype fun _ : Fin m × Fin n ↦ True

private def completeBipartiteIsoFin (m n : ℕ) :
    (completeBipartiteMultigraph m n).Iso (completeBipartiteFinGraph m n) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨finSumFinEquiv x.1, mem_univ _⟩
      invFun := fun y ↦ ⟨finSumFinEquiv.symm y.1, mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (finSumFinEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (finSumFinEquiv.apply_symm_apply y.1) }
  edgeEquiv := Equiv.refl _
  map_isLink_iff e x y := by
    simp only [completeBipartiteFinGraph, completeBipartiteMultigraph_isLink]
    change s(finSumFinEquiv x.1, finSumFinEquiv y.1) =
        s(Fin.castAdd n e.1.1, Fin.natAdd m e.1.2) ↔
      s(x.1, y.1) = s(Sum.inl e.1.1, Sum.inr e.1.2)
    have hmap : Sym2.map finSumFinEquiv s(Sum.inl e.1.1, Sum.inr e.1.2) =
        s(Fin.castAdd n e.1.1, Fin.natAdd m e.1.2) := by
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (Sym2.map finSumFinEquiv.symm) h
      simpa [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] using h'
    · simpa [hmap] using congrArg (Sym2.map finSumFinEquiv) h

/-- The `(m + n') × (m + n')` block Kirchhoff minor of $\Pi_{m, n'+1}$ obtained by deleting the
last vertex in the second part: top-left block `(n' + 1) I_m`, off-diagonal blocks `-1`, and
bottom-right block `m I_{n'}`. -/
def bipartiteMinorBlock (m n' : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin m ⊕ Fin n') (Fin m ⊕ Fin n') R :=
  Matrix.fromBlocks
    (((n' + 1 : ℕ) : R) • (1 : Matrix (Fin m) (Fin m) R))
    (Matrix.of fun _ _ ↦ (-1 : R))
    (Matrix.of fun _ _ ↦ (-1 : R))
    ((m : R) • (1 : Matrix (Fin n') (Fin n') R))

private lemma completeBipartiteFinGraph_adj_left_left (m n : ℕ) (i₁ i₂ : Fin m) :
    multigraphAdjMatrix (completeBipartiteFinGraph m n) (Fin.castAdd n i₁) (Fin.castAdd n i₂) =
      0 := by
  classical
  rw [multigraphAdjMatrix_apply_eq_card, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro e _ h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · have hval : (Fin.castAdd n i₂ : Fin (m + n)).val = (Fin.natAdd m e.1.2 : Fin (m + n)).val :=
      congrArg Fin.val h2
    have hlt := i₂.isLt; simp at hval; omega
  · have hval : (Fin.castAdd n i₁ : Fin (m + n)).val = (Fin.natAdd m e.1.2 : Fin (m + n)).val :=
      congrArg Fin.val h1
    have hlt := i₁.isLt; simp at hval; omega

private lemma completeBipartiteFinGraph_adj_right_right (m n : ℕ) (j₁ j₂ : Fin n) :
    multigraphAdjMatrix (completeBipartiteFinGraph m n) (Fin.natAdd m j₁) (Fin.natAdd m j₂) =
      0 := by
  classical
  rw [multigraphAdjMatrix_apply_eq_card, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro e _ h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
  · have hval : (Fin.natAdd m j₁ : Fin (m + n)).val = (Fin.castAdd n e.1.1 : Fin (m + n)).val :=
      congrArg Fin.val h1
    have hlt := e.1.1.isLt; simp at hval; omega
  · have hval : (Fin.natAdd m j₂ : Fin (m + n)).val = (Fin.castAdd n e.1.1 : Fin (m + n)).val :=
      congrArg Fin.val h2
    have hlt := e.1.1.isLt; simp at hval; omega

private lemma completeBipartiteFinGraph_adj_left_right (m n : ℕ) (i : Fin m) (j : Fin n) :
    multigraphAdjMatrix (completeBipartiteFinGraph m n) (Fin.castAdd n i) (Fin.natAdd m j) =
      1 := by
  classical
  rw [multigraphAdjMatrix_apply_eq_card]
  have hfilt : (Finset.univ.filter fun e : E(completeBipartiteFinGraph m n) ↦
      (completeBipartiteFinGraph m n).IsLink e.1 (Fin.castAdd n i) (Fin.natAdd m j)) =
      {⟨(i, j), trivial⟩} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change s(Fin.castAdd n i, Fin.natAdd m j) = s(Fin.castAdd n e.1.1, Fin.natAdd m e.1.2) ↔
      e = ⟨(i, j), trivial⟩
    refine ⟨fun h ↦ Subtype.ext ?_, fun he ↦ he ▸ rfl⟩
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Fin.castAdd_inj.mp h1).symm ((Fin.natAdd_inj m).mp h2).symm
    · have hval : (Fin.castAdd n i : Fin (m + n)).val = (Fin.natAdd m e.1.2 : Fin (m + n)).val :=
        congrArg Fin.val h1
      have hlt := i.isLt; simp at hval; omega
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

private lemma completeBipartiteFinGraph_adj_right_left (m n : ℕ) (j : Fin n) (i : Fin m) :
    multigraphAdjMatrix (completeBipartiteFinGraph m n) (Fin.natAdd m j) (Fin.castAdd n i) =
      1 := by
  have hsym := congr_fun₂ (isSymm_multigraphAdjMatrix (completeBipartiteFinGraph m n))
    (Fin.natAdd m j) (Fin.castAdd n i)
  rw [Matrix.transpose_apply] at hsym
  rw [← hsym, completeBipartiteFinGraph_adj_left_right]

private lemma completeBipartiteFinGraph_degree_left (m n : ℕ) (i : Fin m) :
    (completeBipartiteFinGraph m n).degree (Fin.castAdd n i) = n := by
  have hloop : (completeBipartiteFinGraph m n).loopSet (Fin.castAdd n i) = ∅ :=
    eq_empty_of_forall_notMem fun e he ↦ (completeBipartiteFinGraph m n).not_isLoopAt e _ he
  have hdeg : (completeBipartiteFinGraph m n).degree (Fin.castAdd n i) =
      ((completeBipartiteFinGraph m n).incidenceSet (Fin.castAdd n i)).ncard := by
    rw [(completeBipartiteFinGraph m n).degree_eq_ncard_add_ncard_of_finite _, hloop,
      Set.ncard_empty, add_zero]
  have hinc : (completeBipartiteFinGraph m n).incidenceSet (Fin.castAdd n i) =
      Set.range (fun j : Fin n ↦ (i, j)) := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, mem_range]
    change (∃ y : Fin (m + n), s(Fin.castAdd n i, y) = s(Fin.castAdd n e.1, Fin.natAdd m e.2)) ↔
      ∃ j : Fin n, (i, j) = e
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨Fin.natAdd m j, hj ▸ rfl⟩⟩
    rintro ⟨y, hy⟩
    rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨e.2, Prod.ext (Fin.castAdd_inj.mp h1) rfl⟩
    · have hval : (Fin.castAdd n i : Fin (m + n)).val = (Fin.natAdd m e.2 : Fin (m + n)).val :=
        congrArg Fin.val h1
      have hlt := i.isLt; simp at hval; omega
  have hinj : Function.Injective (fun j : Fin n ↦ (i, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hdeg, hinc, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma completeBipartiteFinGraph_degree_right (m n : ℕ) (j : Fin n) :
    (completeBipartiteFinGraph m n).degree (Fin.natAdd m j) = m := by
  have hloop : (completeBipartiteFinGraph m n).loopSet (Fin.natAdd m j) = ∅ :=
    eq_empty_of_forall_notMem fun e he ↦ (completeBipartiteFinGraph m n).not_isLoopAt e _ he
  have hdeg : (completeBipartiteFinGraph m n).degree (Fin.natAdd m j) =
      ((completeBipartiteFinGraph m n).incidenceSet (Fin.natAdd m j)).ncard := by
    rw [(completeBipartiteFinGraph m n).degree_eq_ncard_add_ncard_of_finite _, hloop,
      Set.ncard_empty, add_zero]
  have hinc : (completeBipartiteFinGraph m n).incidenceSet (Fin.natAdd m j) =
      Set.range (fun i : Fin m ↦ (i, j)) := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, mem_range]
    change (∃ y : Fin (m + n), s(Fin.natAdd m j, y) = s(Fin.castAdd n e.1, Fin.natAdd m e.2)) ↔
      ∃ i : Fin m, (i, j) = e
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨Fin.castAdd n i, hi ▸ Sym2.eq_swap⟩⟩
    rintro ⟨y, hy⟩
    rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hval : (Fin.natAdd m j : Fin (m + n)).val = (Fin.castAdd n e.1 : Fin (m + n)).val :=
        congrArg Fin.val h1
      have hlt := e.1.isLt; simp at hval; omega
    · exact ⟨e.1, Prod.ext rfl ((Fin.natAdd_inj m).mp h1)⟩
  have hinj : Function.Injective (fun i : Fin m ↦ (i, j)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [hdeg, hinc, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma kirchhoffMinor_completeBipartiteFinGraph_reindex (m n' : ℕ) :
    (kirchhoffMinor (completeBipartiteFinGraph m (n' + 1))).submatrix
      finSumFinEquiv finSumFinEquiv = bipartiteMinorBlock m n' ℤ := by
  ext r c
  simp only [submatrix_apply, kirchhoffMinor_apply,
    kirchhoffLaplacian_eq_degree_sub_adj_of_loopless, Matrix.sub_apply, bipartiteMinorBlock]
  rcases r with i | j <;> rcases c with i' | j'
  · have hcast1 : (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n')).castSucc =
        Fin.castAdd (n' + 1) i := by
      ext; simp [finSumFinEquiv_apply_left]
    have hcast2 : (finSumFinEquiv (Sum.inl i' : Fin m ⊕ Fin n')).castSucc =
        Fin.castAdd (n' + 1) i' := by
      ext; simp [finSumFinEquiv_apply_left]
    rw [hcast1, hcast2, completeBipartiteFinGraph_adj_left_left]
    simp only [Matrix.diagonal_apply, completeBipartiteFinGraph_degree_left,
      Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hii : i = i'
    · subst hii; simp
    · have hne : (Fin.castAdd (n' + 1) i : Fin (m + (n' + 1))) ≠ Fin.castAdd (n' + 1) i' :=
        fun h ↦ hii (Fin.castAdd_inj.mp h)
      simp [hii, hne]
  · have hcast1 : (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n')).castSucc =
        Fin.castAdd (n' + 1) i := by
      ext; simp [finSumFinEquiv_apply_left]
    have hcast2 : (finSumFinEquiv (Sum.inr j' : Fin m ⊕ Fin n')).castSucc =
        Fin.natAdd m j'.castSucc := by
      ext; simp [finSumFinEquiv_apply_right]
    have hne : (Fin.castAdd (n' + 1) i : Fin (m + (n' + 1))) ≠ Fin.natAdd m j'.castSucc := by
      intro h; have hval := congrArg Fin.val h; have hlt := i.isLt; simp at hval; omega
    rw [hcast1, hcast2, completeBipartiteFinGraph_adj_left_right]
    simp [hne]
  · have hcast1 : (finSumFinEquiv (Sum.inr j : Fin m ⊕ Fin n')).castSucc =
        Fin.natAdd m j.castSucc := by
      ext; simp [finSumFinEquiv_apply_right]
    have hcast2 : (finSumFinEquiv (Sum.inl i' : Fin m ⊕ Fin n')).castSucc =
        Fin.castAdd (n' + 1) i' := by
      ext; simp [finSumFinEquiv_apply_left]
    have hne : (Fin.natAdd m j.castSucc : Fin (m + (n' + 1))) ≠ Fin.castAdd (n' + 1) i' := by
      intro h; have hval := congrArg Fin.val h; have hlt := i'.isLt; simp at hval; omega
    rw [hcast1, hcast2, completeBipartiteFinGraph_adj_right_left]
    simp [hne]
  · have hcast1 : (finSumFinEquiv (Sum.inr j : Fin m ⊕ Fin n')).castSucc =
        Fin.natAdd m j.castSucc := by
      ext; simp [finSumFinEquiv_apply_right]
    have hcast2 : (finSumFinEquiv (Sum.inr j' : Fin m ⊕ Fin n')).castSucc =
        Fin.natAdd m j'.castSucc := by
      ext; simp [finSumFinEquiv_apply_right]
    rw [hcast1, hcast2, completeBipartiteFinGraph_adj_right_right]
    simp only [Matrix.diagonal_apply, completeBipartiteFinGraph_degree_right,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hjj : j = j'
    · subst hjj; simp
    · have hne : (Fin.natAdd m j.castSucc : Fin (m + (n' + 1))) ≠ Fin.natAdd m j'.castSucc :=
        fun h ↦ hjj (Fin.castSucc_inj.mp ((Fin.natAdd_inj m).mp h))
      simp [hjj, hne]

private lemma det_bipartiteMinorBlock_rat {m n' : ℕ} (hm : 1 ≤ m) :
    (bipartiteMinorBlock m n' ℚ).det = (m : ℚ) ^ n' * ((n' + 1 : ℕ) : ℚ) ^ (m - 1) := by
  have hn_ne : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  let L : Matrix (Fin m ⊕ Fin n') (Fin m ⊕ Fin n') ℚ :=
    Matrix.fromBlocks
      (1 : Matrix (Fin m) (Fin m) ℚ)
      0
      (Matrix.of fun _ _ ↦ ((n' + 1 : ℕ) : ℚ)⁻¹)
      (1 : Matrix (Fin n') (Fin n') ℚ)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let S : Matrix (Fin n') (Fin n') ℚ :=
    ((m : ℚ) / ((n' + 1 : ℕ) : ℚ)) • cayleyMinorMatrix n' (((n' + 1 : ℕ) : ℚ) - 1)
  have hprod : L * bipartiteMinorBlock m n' ℚ =
      Matrix.fromBlocks
        (((n' + 1 : ℕ) : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ))
        (Matrix.of fun _ _ ↦ (-1 : ℚ))
        0
        S := by
    dsimp only [L, bipartiteMinorBlock]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp; field_simp [hn_ne]; ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_mul, S, cayleyMinorMatrix, Matrix.sub_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hn_ne]; ring
      · simp only [hij, ↓reduceIte]; field_simp [hn_ne]; ring
  have hdet_eq : (bipartiteMinorBlock m n' ℚ).det =
      (((n' + 1 : ℕ) : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)).det * S.det := by
    have hmul := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hL_det, one_mul, Matrix.det_fromBlocks_zero₂₁] at hmul
    exact hmul
  have hA_det : (((n' + 1 : ℕ) : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)).det =
      ((n' + 1 : ℕ) : ℚ) ^ m := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  rw [hdet_eq, hA_det]
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · have hS0 : S.det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, pow_zero, one_mul]
      exact Matrix.det_isEmpty
    rw [hS0, mul_one, pow_zero, one_mul]
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    conv_lhs => rw [← hm_sub]
    ring
  · have hlap : (cayleyMinorMatrix n' (((n' + 1 : ℕ) : ℚ) - 1)).det =
        ((n' + 1 : ℕ) : ℚ) ^ (n' - 1) := by
      rw [det_cayleyMinorMatrix hn']
      have h1 : (((n' + 1 : ℕ) : ℚ) - 1 + 1 - (n' : ℚ)) = 1 := by push_cast; ring
      have h2 : (((n' + 1 : ℕ) : ℚ) - 1 + 1) = ((n' + 1 : ℕ) : ℚ) := by ring
      rw [h1, h2, one_mul]
    rw [Matrix.det_smul, Fintype.card_fin, hlap, div_pow]
    have hexp1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hexp2 : n' - 1 + 1 = n' := Nat.sub_add_cancel hn'
    calc
      ((n' + 1 : ℕ) : ℚ) ^ m *
          ((m : ℚ) ^ n' / ((n' + 1 : ℕ) : ℚ) ^ n' * ((n' + 1 : ℕ) : ℚ) ^ (n' - 1))
        = ((n' + 1 : ℕ) : ℚ) ^ (m - 1 + 1) *
            ((m : ℚ) ^ n' / ((n' + 1 : ℕ) : ℚ) ^ (n' - 1 + 1) *
              ((n' + 1 : ℕ) : ℚ) ^ (n' - 1)) := by rw [hexp1, hexp2]
      _ = (m : ℚ) ^ n' * ((n' + 1 : ℕ) : ℚ) ^ (m - 1) := by
            rw [pow_succ, pow_succ]
            field_simp [hn_ne]

private lemma det_bipartiteMinorBlock_int {m n' : ℕ} (hm : 1 ≤ m) :
    (bipartiteMinorBlock m n' ℤ).det = (m : ℤ) ^ n' * ((n' + 1 : ℕ) : ℤ) ^ (m - 1) := by
  have hmap : (Int.castRingHom ℚ).mapMatrix (bipartiteMinorBlock m n' ℤ) =
      bipartiteMinorBlock m n' ℚ := by
    ext r c
    rcases r with i | j <;> rcases c with i' | j'
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, bipartiteMinorBlock,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hii : i = i' <;> simp [hii]
    · simp [bipartiteMinorBlock]
    · simp [bipartiteMinorBlock]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, bipartiteMinorBlock,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hjj : j = j' <;> simp [hjj]
  have hrat := (Int.castRingHom ℚ).map_det (bipartiteMinorBlock m n' ℤ)
  rw [hmap, det_bipartiteMinorBlock_rat hm] at hrat
  have hrat' : ((bipartiteMinorBlock m n' ℤ).det : ℚ) =
      (((m : ℤ) ^ n' * ((n' + 1 : ℕ) : ℤ) ^ (m - 1) : ℤ) : ℚ) := by
    simpa [eq_intCast] using hrat
  exact Int.cast_injective hrat'

/-- **Section 6 Exercise (`trees.tex`, line 731)**: for `1 ≤ m` and `1 ≤ n`, the number of spanning
trees of the complete bipartite graph $\Pi_{m,n}$ is `τ(Π_{m,n}) = m ^ (n - 1) * n ^ (m - 1)`. -/
theorem spanningTreeCount_completeBipartiteMultigraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteMultigraph m n).spanningTreeCount = m ^ (n - 1) * n ^ (m - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
  have hiso : (completeBipartiteMultigraph m (n' + 1)).spanningTreeCount =
      (completeBipartiteFinGraph m (n' + 1)).spanningTreeCount :=
    Iso.spanningTreeCount_eq (completeBipartiteIsoFin m (n' + 1))
  have hdet_reindex :
      (kirchhoffMinor (completeBipartiteFinGraph m (n' + 1))).det =
        (bipartiteMinorBlock m n' ℤ).det := by
    rw [← kirchhoffMinor_completeBipartiteFinGraph_reindex m n',
      Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have hcount : ((completeBipartiteFinGraph m (n' + 1)).spanningTreeCount : ℤ) =
      ((m : ℤ) ^ n' * ((n' + 1 : ℕ) : ℤ) ^ (m - 1)) := by
    rw [spanningTreeCount_eq_det_kirchhoffMinor (completeBipartiteFinGraph m (n' + 1)) rfl,
      hdet_reindex, det_bipartiteMinorBlock_int hm]
  rw [hiso, Nat.succ_sub_one]
  push_cast at hcount ⊢
  exact Int.ofNat.inj hcount

/-- Petrunin's Section 6 benchmark (`trees.tex`, line 727, `pics/Pi34(1)`): the complete bipartite
graph $\Pi_{4,3}$ has `τ(Π_{4,3}) = 4 ^ 2 * 3 ^ 3 = 432` spanning trees. -/
theorem spanningTreeCount_completeBipartiteMultigraph_four_three :
    (completeBipartiteMultigraph 4 3).spanningTreeCount = 432 := by
  rw [spanningTreeCount_completeBipartiteMultigraph (by decide) (by decide)]
  norm_num

end CompleteBipartiteGraph

end Papers.arxiv_1803_03749

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Gorodetsky, "Mean values of arithmetic
   functions in short intervals and in arithmetic progressions in the large-degree limit",
   arXiv:1810.00483 (v2), https://arxiv.org/abs/1810.00483, DOI: https://doi.org/10.1112/mtk.12032.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

import PaperLib.Combinatorics.SymmetricFunction.Bases
import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Brick Tabloids, the Eğecioğlu–Remmel Base-Change Formula, and Row-Weight Bounds

This module formalizes the symmetric-function base-change theory via $\lambda$-brick tabloids
needed to express monomial symmetric polynomials in the power-sum basis, together with the
combinatorial bound on summed brick tabloid weights. All theorems are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1810_00483.BrickTabloid`: $\lambda$-brick tabloids of shape $\mu$ filling
  `YoungDiagram.ofPartition μ`, together with `DecidableEq` and `Fintype` instances and cell
  partitioning theorems (`brickCells`, `biUnion_brickCells_row`, `biUnion_brickCells_eq_cells`).
- `Papers.arxiv_1810_00483.brickTabloidWeight`,
  `Papers.arxiv_1810_00483.brickTabloidTotalWeight`: the tabloid weight $w(T)$ (product of
  rightmost brick lengths in each row) and total weight $w(B_{\lambda,\mu})$.
- `Papers.arxiv_1810_00483.card_brickTabloid_fig1`,
  `Papers.arxiv_1810_00483.weights_brickTabloid_fig1`,
  `Papers.arxiv_1810_00483.brickTabloidTotalWeight_fig1`: verification of the $(3,2,1,1)$-brick
  tabloids of shape $(4,3)$ ($7$ tabloids, weights $\{6,3,3,2,6,1,3\}$, total weight $24$).
- `Papers.arxiv_1810_00483.cycleTypeProb`,
  `Papers.arxiv_1810_00483.cycleTypeProb_eq_zPart_inv`: the uniform cycle-type probability
  $\mathrm{P}_\mu = z_\mu^{-1}$ on $S_n$.
- `Papers.arxiv_1810_00483.connCoeff`,
  `Papers.arxiv_1810_00483.msymm_eq_sum_connCoeff_psumPart`,
  `Papers.arxiv_1810_00483.aeval_msymm_eq_sum_connCoeff_aeval_psumPart`,
  `Papers.arxiv_1810_00483.connCoeff_unique`: the Eğecioğlu–Remmel transition coefficients
  $c_{\lambda,\mu} = (-1)^{\ell(\lambda)-\ell(\mu)} w(B_{\lambda,\mu}) \mathrm{P}_\mu$
  expressing $m_\lambda = \sum_{\mu \vdash n} c_{\lambda,\mu} p_\mu$ over any $\mathbb{Q}$-algebra
  and their uniqueness for $m \ge n$.
- `Papers.arxiv_1810_00483.sum_brickTabloidTotalWeight_le_sum_choose`: the binomial upper bound
  $\sum_{\lambda \vdash n,\, \ell(\lambda) \le k} w(B_{\lambda,\mu}) \le \sum_{i=0}^k \binom{n}{i}$.

## Source correspondence

Source file: `MeanValue.tex` (`arXiv:1810.00483v2`), Section 5.2:
- Monomial-to-power-sum base change (lines 479–483): `msymm_eq_sum_connCoeff_psumPart`,
  `connCoeff_unique`.
- Figure 1 (lines 494–560): `card_brickTabloid_fig1`, `weights_brickTabloid_fig1`,
  `brickTabloidTotalWeight_fig1`.
- Eğecioğlu–Remmel transition formula (lines 564–572): `cycleTypeProb`, `connCoeff`,
  `connCoeff_eq_zpow`, `msymm_eq_sum_connCoeff_psumPart`.
- Lemma 5.3 (lines 574–606): `sum_brickTabloidTotalWeight_le_sum_choose`.
-/

public section

namespace Papers.arxiv_1810_00483

open Finset MvPolynomial

/-! ### Brick tabloids and Young-diagram cell decompositions -/

section BrickTabloidDefs

/-- A $\lambda$-brick tabloid of shape $\mu$ for partitions $\lambda, \mu \vdash n$: a filling
of the rows of the Young diagram `YoungDiagram.ofPartition mu` by non-overlapping horizontal bricks
of positive integer lengths, where bricks of the same length are indistinguishable and the multiset
of all brick lengths equals `lam.parts`. -/
@[ext]
structure BrickTabloid {n : ℕ} (lam mu : n.Partition) where
  /-- Left-to-right list of brick lengths in each row of `YoungDiagram.ofPartition mu`. -/
  rows : Fin (YoungDiagram.ofPartition mu).rowLens.length → List ℕ
  /-- Every brick has length at least `1`. -/
  rows_pos : ∀ i x, x ∈ rows i → 1 ≤ x
  /-- The brick lengths in row `i` sum to the `i`-th row length of `YoungDiagram.ofPartition mu`. -/
  rows_sum : ∀ i, (rows i).sum = (YoungDiagram.ofPartition mu).rowLens[i]
  /-- The multiset of all brick lengths across all rows equals `lam.parts`. -/
  bricks_eq : ↑(List.ofFn rows).flatten = lam.parts

instance {n : ℕ} (lam mu : n.Partition) : DecidableEq (BrickTabloid lam mu) :=
  fun a b ↦ decidable_of_iff (a.rows = b.rows)
    ⟨fun h ↦ BrickTabloid.ext h, congrArg BrickTabloid.rows⟩

private theorem length_rowLens_ofPartition {n : ℕ} (mu : n.Partition) :
    (YoungDiagram.ofPartition mu).rowLens.length = mu.parts.card := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.length_sort]

/-- Every row of `YoungDiagram.ofPartition mu` has positive length, so the brick list `T.rows i`
in a brick tabloid is nonempty. -/
theorem BrickTabloid.rowNonempty {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) : T.rows i ≠ [] := by
  intro h
  have hpos : 0 < (YoungDiagram.ofPartition mu).rowLens[i] :=
    (YoungDiagram.ofPartition mu).pos_of_mem_rowLens _ (List.getElem_mem i.isLt)
  have hsum := T.rows_sum i
  rw [h, List.sum_nil] at hsum
  omega

/-- The total number of bricks in `T : BrickTabloid lam mu` equals `lam.parts.card`. -/
theorem BrickTabloid.sum_length_rows {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) :
    ∑ i, (T.rows i).length = lam.parts.card := by
  have h := congrArg Multiset.card T.bricks_eq
  rw [Multiset.coe_card, List.length_flatten, List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- A `BrickTabloid lam mu` only exists when `mu.parts.card ≤ lam.parts.card`. -/
theorem BrickTabloid.card_parts_le {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) :
    mu.parts.card ≤ lam.parts.card := by
  have hlen : ∀ i : Fin (YoungDiagram.ofPartition mu).rowLens.length, 1 ≤ (T.rows i).length :=
    fun i ↦ List.length_pos_iff.mpr (T.rowNonempty i)
  calc
    mu.parts.card = (YoungDiagram.ofPartition mu).rowLens.length :=
      (length_rowLens_ofPartition mu).symm
    _ = ∑ _ : Fin (YoungDiagram.ofPartition mu).rowLens.length, 1 := by simp
    _ ≤ ∑ i, (T.rows i).length := Finset.sum_le_sum fun i _ ↦ hlen i
    _ = lam.parts.card := T.sum_length_rows

private theorem sigma_brickTabloid_ext {n : ℕ} {mu : n.Partition} {lam₁ lam₂ : n.Partition}
    (hlam : lam₁ = lam₂) {T₁ : BrickTabloid lam₁ mu} {T₂ : BrickTabloid lam₂ mu}
    (hrows : T₁.rows = T₂.rows) :
    (⟨lam₁, T₁⟩ : Σ lam : n.Partition, BrickTabloid lam mu) = ⟨lam₂, T₂⟩ := by
  subst hlam; congr 1; exact BrickTabloid.ext hrows

/-- Bijection between `Σ lam : n.Partition, BrickTabloid lam mu` and families of compositions of
the row lengths of `YoungDiagram.ofPartition mu`. -/
def brickTabloidEquivSigma {n : ℕ} (mu : n.Partition) :
    (Σ lam : n.Partition, BrickTabloid lam mu) ≃
      ∀ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
        Composition ((YoungDiagram.ofPartition mu).rowLens[i]) where
  toFun p i := ⟨p.2.rows i, fun hx ↦ p.2.rows_pos i _ hx, p.2.rows_sum i⟩
  invFun f :=
    let parts : Multiset ℕ := ↑(List.ofFn fun i ↦ (f i).blocks).flatten
    have hpos : ∀ {x : ℕ}, x ∈ parts → 0 < x := by
      intro x hx
      rw [Multiset.mem_coe, List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx; rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      exact (f i).blocks_pos hxl
    have hsum : parts.sum = n := by
      change ((List.ofFn fun i ↦ (f i).blocks).flatten).sum = n
      rw [List.sum_flatten, List.map_ofFn, List.sum_ofFn]
      have hrow : ∑ i, (List.sum ∘ fun i ↦ (f i).blocks) i =
          ∑ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
            (YoungDiagram.ofPartition mu).rowLens[i] :=
        Finset.sum_congr rfl fun i _ ↦ (f i).blocks_sum
      rw [hrow, ← List.sum_ofFn]
      change (List.ofFn fun i : Fin (YoungDiagram.ofPartition mu).rowLens.length ↦
        (YoungDiagram.ofPartition mu).rowLens[i.1]).sum = n
      rw [List.ofFn_getElem]; simp
    let lam : n.Partition := ⟨parts, hpos, hsum⟩
    ⟨lam, ⟨fun i ↦ (f i).blocks, fun i _ hx ↦ (f i).blocks_pos hx,
      fun i ↦ (f i).blocks_sum, rfl⟩⟩
  left_inv := by rintro ⟨lam, T⟩; exact sigma_brickTabloid_ext (Nat.Partition.ext T.bricks_eq) rfl
  right_inv f := by ext1 i; exact Composition.ext rfl

/-- Equivalence between `BrickTabloid lam mu` and row-composition families whose combined multiset
of brick lengths equals `lam.parts`. -/
def brickTabloidEquiv {n : ℕ} (lam mu : n.Partition) :
    BrickTabloid lam mu ≃
      {f : ∀ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
          Composition ((YoungDiagram.ofPartition mu).rowLens[i]) //
        ↑(List.ofFn fun i ↦ (f i).blocks).flatten = lam.parts} where
  toFun T := ⟨brickTabloidEquivSigma mu ⟨lam, T⟩, T.bricks_eq⟩
  invFun f :=
    { rows := fun i ↦ (f.1 i).blocks
      rows_pos := fun i _ hx ↦ (f.1 i).blocks_pos hx
      rows_sum := fun i ↦ (f.1 i).blocks_sum
      bricks_eq := f.2 }
  left_inv _ := BrickTabloid.ext rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ Composition.ext rfl)

instance {n : ℕ} (lam mu : n.Partition) : Fintype (BrickTabloid lam mu) :=
  Fintype.ofEquiv _ (brickTabloidEquiv lam mu).symm

/-- When `lam.parts.card < mu.parts.card`, there are no `lam`-brick tabloids of shape `mu`. -/
theorem isEmpty_brickTabloid_of_card_lt {n : ℕ} {lam mu : n.Partition}
    (h : lam.parts.card < mu.parts.card) : IsEmpty (BrickTabloid lam mu) :=
  ⟨fun T ↦ absurd T.card_parts_le (not_le_of_gt h)⟩

end BrickTabloidDefs

section YoungCells

/-- Starting column index of the `j`-th brick in row `i` of `T : BrickTabloid lam mu`. -/
def brickStart {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : ℕ) : ℕ :=
  ((T.rows i).take j).sum

/-- The set of Young-diagram cells covered by the `j`-th brick in row `i` of
`T : BrickTabloid lam mu`. -/
def brickCells {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) :
    Finset (ℕ × ℕ) :=
  {i.1} ×ˢ Finset.Ico (brickStart T i j) (brickStart T i j + (T.rows i)[j])

/-- Definitional expansion of `brickStart`. -/
theorem brickStart_def {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : ℕ) :
    brickStart T i j = ((T.rows i).take j).sum := (rfl)

/-- Definitional expansion of `brickCells`. -/
theorem brickCells_def {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) :
    brickCells T i j =
      {i.1} ×ˢ Finset.Ico (brickStart T i j) (brickStart T i j + (T.rows i)[j]) := (rfl)

@[simp, grind =]
theorem brickStart_zero {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) :
    brickStart T i 0 = 0 := by
  simp [brickStart]

theorem brickStart_succ {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) {j : ℕ} (hj : j < (T.rows i).length) :
    brickStart T i (j + 1) = brickStart T i j + (T.rows i)[j] := by
  simp only [brickStart, List.sum_take_succ _ _ hj]

theorem brickStart_mono {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) :
    Monotone (brickStart T i) :=
  List.monotone_sum_take _

theorem brickStart_le_rowLen {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : ℕ) :
    brickStart T i j ≤ (YoungDiagram.ofPartition mu).rowLen i.1 := by
  calc
    brickStart T i j ≤ (T.rows i).sum := by
      conv_rhs => rw [← List.sum_take_add_sum_drop (T.rows i) j]
      exact Nat.le_add_right _ _
    _ = (YoungDiagram.ofPartition mu).rowLens[i] := T.rows_sum i
    _ = (YoungDiagram.ofPartition mu).rowLen i.1 := YoungDiagram.get_rowLens

/-- The number of cells in `brickCells T i j` equals the brick length `(T.rows i)[j]`. -/
@[simp, grind =]
theorem brickCells_card {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) :
    (brickCells T i j).card = (T.rows i)[j] := by
  simp [brickCells]

/-- Every brick covers at least one square of the Young diagram. -/
theorem brickCells_nonempty {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) :
    (brickCells T i j).Nonempty := by
  rw [← Finset.card_pos, brickCells_card]
  exact T.rows_pos i _ (List.getElem_mem j.isLt)

/-- Every brick in row `i` lies entirely within row `i` of `YoungDiagram.ofPartition mu`. -/
theorem brickCells_subset_row {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) :
    brickCells T i j ⊆ (YoungDiagram.ofPartition mu).row i.1 := by
  intro c hc
  rw [brickCells, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hc
  rw [YoungDiagram.row_eq_prod, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  refine ⟨hc.1, ?_⟩
  calc
    c.2 < brickStart T i j + (T.rows i)[j] := hc.2.2
    _ = brickStart T i (j + 1) := (brickStart_succ T i j.isLt).symm
    _ ≤ (YoungDiagram.ofPartition mu).rowLen i.1 := brickStart_le_rowLen T i (j + 1)

/-- Distinct bricks in a tabloid cover disjoint sets of Young-diagram cells. -/
theorem brickCells_pairwiseDisjoint {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) :
    Set.PairwiseDisjoint
      (Set.univ : Set ((i : Fin (YoungDiagram.ofPartition mu).rowLens.length) ×
        Fin (T.rows i).length))
      fun p ↦ brickCells T p.1 p.2 := by
  rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hpq
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [brickCells, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hc₁ hc₂
  obtain rfl | hi := eq_or_ne i₁ i₂
  · have hj : j₁ ≠ j₂ := fun h ↦ hpq (congrArg (Sigma.mk i₁) h)
    dsimp only [Fin.getElem_fin] at hc₁ hc₂
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · have hle : brickStart T i₁ (j₁ + 1) ≤ brickStart T i₁ j₂ :=
        brickStart_mono T i₁ (Nat.succ_le_of_lt hlt)
      rw [brickStart_succ T i₁ j₁.isLt] at hle
      omega
    · have hle : brickStart T i₁ (j₂ + 1) ≤ brickStart T i₁ j₁ :=
        brickStart_mono T i₁ (Nat.succ_le_of_lt hlt)
      rw [brickStart_succ T i₁ j₂.isLt] at hle
      omega
  · exact hi (Fin.ext (hc₁.1.symm.trans hc₂.1))

/-- The bricks in row `i` partition the `i`-th row of `YoungDiagram.ofPartition mu`. -/
theorem biUnion_brickCells_row {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) :
    Finset.univ.biUnion (fun j : Fin (T.rows i).length ↦ brickCells T i j) =
      (YoungDiagram.ofPartition mu).row i.1 := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun j _ ↦ brickCells_subset_row T i j)
    fun c hc ↦ ?_
  rw [YoungDiagram.row_eq_prod, Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hc
  obtain ⟨hci, hcb⟩ := hc
  have hsum : c.2 < (T.rows i).sum := by
    rw [T.rows_sum i]
    dsimp only [Fin.getElem_fin]
    rwa [YoungDiagram.get_rowLens]
  have hcomp : ∃ j : ℕ, c.2 < brickStart T i (j + 1) ∧ j < (T.rows i).length := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (List.length_pos_iff.mpr (T.rowNonempty i))
    refine ⟨(T.rows i).length - 1, ?_, by omega⟩
    have htake : (T.rows i).take ((T.rows i).length - 1 + 1) = T.rows i :=
      List.take_of_length_le (by omega)
    simpa [brickStart, htake] using hsum
  classical
  let j0 : ℕ := Nat.find hcomp
  have hj0_spec : c.2 < brickStart T i (j0 + 1) ∧ j0 < (T.rows i).length := Nat.find_spec hcomp
  have hj0_le : brickStart T i j0 ≤ c.2 := by
    cases hj0 : j0 with
    | zero => simp
    | succ k =>
      by_contra! hlt
      exact Nat.find_min hcomp (show k < j0 by omega) ⟨hlt, by omega⟩
  rw [Finset.mem_biUnion]
  refine ⟨⟨j0, hj0_spec.2⟩, Finset.mem_univ _, ?_⟩
  rw [brickCells, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
  refine ⟨hci, hj0_le, ?_⟩
  have hsucc := hj0_spec.1
  rwa [brickStart_succ T i hj0_spec.2] at hsucc

/-- All bricks of `T : BrickTabloid lam mu` partition the entire set of cells of
`YoungDiagram.ofPartition mu`. -/
theorem biUnion_brickCells_eq_cells {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) :
    Finset.univ.biUnion
        (fun p : (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) × Fin (T.rows i).length ↦
          brickCells T p.1 p.2) =
      (YoungDiagram.ofPartition mu).cells := by
  ext ⟨a, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨i, j, hab⟩
    exact (YoungDiagram.mem_row_iff.mp (brickCells_subset_row T i j hab)).1
  · intro hab
    have ha : a < (YoungDiagram.ofPartition mu).rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
      exact (YoungDiagram.ofPartition mu).up_left_mem le_rfl (Nat.zero_le b) hab
    have hrow : (a, b) ∈ (YoungDiagram.ofPartition mu).row a :=
      YoungDiagram.mk_mem_row_iff.mpr hab
    rw [← biUnion_brickCells_row T ⟨a, ha⟩, Finset.mem_biUnion] at hrow
    obtain ⟨j, _, hj⟩ := hrow
    exact ⟨⟨a, ha⟩, j, hj⟩

end YoungCells

/-! ### Brick tabloid weights and the shape `(4, 3)` benchmark -/

section Weights

/-- Weight of an individual brick in `T`: equal to its length if it is the rightmost brick in its
row, and `1` otherwise. -/
def brickWeight {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) : ℕ :=
  if (j : ℕ) + 1 = (T.rows i).length then (T.rows i)[j] else 1

/-- Definitional expansion of `brickWeight`. -/
theorem brickWeight_def {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu)
    (i : Fin (YoungDiagram.ofPartition mu).rowLens.length) (j : Fin (T.rows i).length) :
    brickWeight T i j =
      if (j : ℕ) + 1 = (T.rows i).length then (T.rows i)[j] else 1 := (rfl)

/-- Weight $w(T)$ of a brick tabloid `T`: the product of the lengths of the rightmost brick in each
row of `YoungDiagram.ofPartition mu`. -/
def brickTabloidWeight {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) : ℕ :=
  ∏ i : Fin (YoungDiagram.ofPartition mu).rowLens.length, (T.rows i).getLast (T.rowNonempty i)

/-- Definitional expansion of `brickTabloidWeight`. -/
theorem brickTabloidWeight_def {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) :
    brickTabloidWeight T =
      ∏ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
        (T.rows i).getLast (T.rowNonempty i) := (rfl)

/-- Every brick tabloid has positive weight (`≥ 1`). -/
theorem brickTabloidWeight_pos {n : ℕ} {lam mu : n.Partition} (T : BrickTabloid lam mu) :
    0 < brickTabloidWeight T :=
  Finset.prod_pos fun i _ ↦ T.rows_pos i _ (List.getLast_mem (T.rowNonempty i))

/-- `brickTabloidWeight T` equals the product of `brickWeight T i j` over all bricks in `T`. -/
theorem brickTabloidWeight_eq_prod_brickWeight {n : ℕ} {lam mu : n.Partition}
    (T : BrickTabloid lam mu) :
    brickTabloidWeight T =
      ∏ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
        ∏ j : Fin (T.rows i).length, brickWeight T i j := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlen : 0 < (T.rows i).length := List.length_pos_iff.mpr (T.rowNonempty i)
  let jLast : Fin (T.rows i).length := ⟨(T.rows i).length - 1, Nat.sub_lt hlen zero_lt_one⟩
  have hprod : ∏ j : Fin (T.rows i).length, brickWeight T i j = brickWeight T i jLast := by
    refine Finset.prod_eq_single jLast (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hjv : (j : ℕ) ≠ (T.rows i).length - 1 := fun h ↦ hj (Fin.ext h)
    have hne : (j : ℕ) + 1 ≠ (T.rows i).length := by have := j.isLt; omega
    simp [brickWeight, hne]
  rw [hprod, brickWeight]
  dsimp only [jLast, Fin.getElem_fin]
  rw [ite_eq_left (by omega), List.getLast_eq_getElem]

/-- Total weight $w(B_{\lambda,\mu}) = \sum_{T \in B_{\lambda,\mu}} w(T)$ of all $\lambda$-brick
tabloids of shape $\mu$. -/
def brickTabloidTotalWeight {n : ℕ} (lam mu : n.Partition) : ℕ :=
  ∑ T : BrickTabloid lam mu, brickTabloidWeight T

/-- Definitional expansion of `brickTabloidTotalWeight`. -/
theorem brickTabloidTotalWeight_def {n : ℕ} (lam mu : n.Partition) :
    brickTabloidTotalWeight lam mu = ∑ T : BrickTabloid lam mu, brickTabloidWeight T := (rfl)

/-- If `lam.parts.card < mu.parts.card`, then `brickTabloidTotalWeight lam mu = 0`. -/
theorem brickTabloidTotalWeight_eq_zero_of_card_lt {n : ℕ} {lam mu : n.Partition}
    (h : lam.parts.card < mu.parts.card) : brickTabloidTotalWeight lam mu = 0 := by
  have := isEmpty_brickTabloid_of_card_lt h
  simp [brickTabloidTotalWeight]

end Weights

section FigureOneBenchmark

/-- The content partition `(3, 2, 1, 1)` of `7` in the concrete shape `(4, 3)` example. -/
def lamFig1 : Nat.Partition 7 :=
  ⟨{3, 2, 1, 1}, by decide, by decide⟩

/-- The shape partition `(4, 3)` of `7` in the concrete `(3, 2, 1, 1)` example. -/
def muFig1 : Nat.Partition 7 :=
  ⟨{4, 3}, by decide, by decide⟩

private theorem rowLens_muFig1 :
    (YoungDiagram.ofPartition muFig1).rowLens = [4, 3] := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  have hlen : (muFig1.parts.sort (· ≥ ·)).length = 2 := by
    rw [Multiset.length_sort]; decide
  rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
  have hsort : (↑[a, b] : Multiset ℕ) = ({4, 3} : Multiset ℕ) := by
    rw [← hab]; exact Multiset.sort_eq muFig1.parts (· ≥ ·)
  have hperm : [a, b].Perm [4, 3] := Multiset.coe_eq_coe.mp hsort
  have hpw := hab ▸ Multiset.pairwise_sort muFig1.parts (· ≥ ·)
  rw [List.pairwise_pair] at hpw
  have ha : a ∈ ([4, 3] : List ℕ) := hperm.mem_iff.mp (by simp)
  have hb : b ∈ ([4, 3] : List ℕ) := hperm.mem_iff.mp (by simp)
  have h4 : (({a, b} : Multiset ℕ)).count 4 = 1 :=
    (congrArg (Multiset.count 4) hsort).trans (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exfalso; revert h4; decide
  · exact hab
  · omega
  · exfalso; revert h4; decide

private theorem list_sum_three {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) (hsum : l.sum = 3) :
    l = [3] ∨ l = [2, 1] ∨ l = [1, 2] ∨ l = [1, 1, 1] := by
  match l with
  | [] => simp only [List.sum_nil] at hsum; omega
  | [a] => simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; exact Or.inl rfl
  | [a, b] =>
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | [a, b, c] =>
    have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl⟩ := (by omega : a = 1 ∧ b = 1 ∧ c = 1)
    exact Or.inr (Or.inr (Or.inr rfl))
  | a :: b :: c :: d :: _ =>
    have := hpos a (by simp); have := hpos b (by simp)
    have := hpos c (by simp); have := hpos d (by simp)
    simp only [List.sum_cons] at hsum; omega

private theorem list_of_211 {l : List ℕ} (hl : (l : Multiset ℕ) = {2, 1, 1}) :
    l = [2, 1, 1] ∨ l = [1, 2, 1] ∨ l = [1, 1, 2] := by
  have hlen : l.length = 3 := by simpa using congrArg Multiset.card hl
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
  have hperm : [a, b, c].Perm [2, 1, 1] := Multiset.coe_eq_coe.mp hl
  have ha : a ∈ ([2, 1, 1] : List ℕ) := hperm.mem_iff.mp (by simp)
  have hb : b ∈ ([2, 1, 1] : List ℕ) := hperm.mem_iff.mp (by simp)
  have hc : c ∈ ([2, 1, 1] : List ℕ) := hperm.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      (exfalso; revert hl; decide)

private theorem list_of_31 {l : List ℕ} (hl : (l : Multiset ℕ) = {3, 1}) :
    l = [3, 1] ∨ l = [1, 3] := by
  have hlen : l.length = 2 := by simpa using congrArg Multiset.card hl
  rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
  have hperm : [a, b].Perm [3, 1] := Multiset.coe_eq_coe.mp hl
  have ha : a ∈ ([3, 1] : List ℕ) := hperm.mem_iff.mp (by simp)
  have hb : b ∈ ([3, 1] : List ℕ) := hperm.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hl; decide)

private theorem fig1_rowLen_0 :
    (YoungDiagram.ofPartition muFig1).rowLens[0]'(by rw [rowLens_muFig1]; decide) = 4 := by
  simp only [rowLens_muFig1]; rfl

private theorem fig1_rowLen_1 :
    (YoungDiagram.ofPartition muFig1).rowLens[1]'(by rw [rowLens_muFig1]; decide) = 3 := by
  simp only [rowLens_muFig1]; rfl

private theorem list_ofFn_len2 {α : Type*} {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  refine List.ext_getElem (by simp [hn]) fun i _ hi ↦ ?_
  have hi2 : i < 2 := by simpa using hi
  rw [List.getElem_ofFn]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

private theorem fig1_rowLens_len : (YoungDiagram.ofPartition muFig1).rowLens.length = 2 := by
  rw [rowLens_muFig1]; rfl

private abbrev fig1R0 : Fin (YoungDiagram.ofPartition muFig1).rowLens.length :=
  ⟨0, by rw [fig1_rowLens_len]; omega⟩

private abbrev fig1R1 : Fin (YoungDiagram.ofPartition muFig1).rowLens.length :=
  ⟨1, by rw [fig1_rowLens_len]; omega⟩

private theorem brickTabloid_fig1_cases (T : BrickTabloid lamFig1 muFig1) :
    (T.rows fig1R0 = [2, 1, 1] ∧ T.rows fig1R1 = [3]) ∨
    (T.rows fig1R0 = [1, 2, 1] ∧ T.rows fig1R1 = [3]) ∨
    (T.rows fig1R0 = [1, 1, 2] ∧ T.rows fig1R1 = [3]) ∨
    (T.rows fig1R0 = [3, 1] ∧ T.rows fig1R1 = [2, 1]) ∨
    (T.rows fig1R0 = [1, 3] ∧ T.rows fig1R1 = [2, 1]) ∨
    (T.rows fig1R0 = [3, 1] ∧ T.rows fig1R1 = [1, 2]) ∨
    (T.rows fig1R0 = [1, 3] ∧ T.rows fig1R1 = [1, 2]) := by
  have h1 : (T.rows fig1R1).sum = 3 := (T.rows_sum fig1R1).trans fig1_rowLen_1
  have hbricks : (T.rows fig1R0 : Multiset ℕ) + (T.rows fig1R1 : Multiset ℕ) = {3, 2, 1, 1} := by
    have hb := T.bricks_eq
    rw [list_ofFn_len2 fig1_rowLens_len T.rows] at hb
    simpa [lamFig1] using hb
  rcases list_sum_three (T.rows_pos fig1R1) h1 with hr1 | hr1 | hr1 | hr1
  · rcases list_of_211 (eq_tsub_of_add_eq (hr1 ▸ hbricks)) with hr0 | hr0 | hr0
    · exact Or.inl ⟨hr0, hr1⟩
    · exact Or.inr (Or.inl ⟨hr0, hr1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr0, hr1⟩))
  · rcases list_of_31 (eq_tsub_of_add_eq (hr1 ▸ hbricks)) with hr0 | hr0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, hr1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, hr1⟩))))
  · rcases list_of_31 (eq_tsub_of_add_eq (hr1 ▸ hbricks)) with hr0 | hr0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, hr1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr0, hr1⟩)))))
  · exfalso
    have hc := congrArg (Multiset.count 1) hbricks
    rw [hr1] at hc
    have hcnt : Multiset.count 1 ({3, 2, 1, 1} : Multiset ℕ) = 2 := by decide
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons_self,
      List.count_nil, hcnt] at hc; omega

private def mkFig1Tabloid (l₀ l₁ : List ℕ) (hpos₀ : ∀ x ∈ l₀, 1 ≤ x)
    (hpos₁ : ∀ x ∈ l₁, 1 ≤ x) (hs₀ : l₀.sum = 4) (hs₁ : l₁.sum = 3)
    (hb : (l₀ : Multiset ℕ) + (l₁ : Multiset ℕ) = {3, 2, 1, 1}) :
    BrickTabloid lamFig1 muFig1 where
  rows i := if i.1 = 0 then l₀ else l₁
  rows_pos i x hx := by split_ifs at hx <;> [exact hpos₀ x hx; exact hpos₁ x hx]
  rows_sum i := by
    have hlen := fig1_rowLens_len
    rcases i with ⟨idx, hidx⟩
    rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
    · exact hs₀.trans fig1_rowLen_0.symm
    · exact hs₁.trans fig1_rowLen_1.symm
  bricks_eq := by rw [list_ofFn_len2 fig1_rowLens_len]; simpa [lamFig1] using hb

private def fig1TabloidOfFin : Fin 7 → BrickTabloid lamFig1 muFig1
  | 0 => mkFig1Tabloid [1, 1, 2] [3] (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 => mkFig1Tabloid [2, 1, 1] [3] (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 => mkFig1Tabloid [1, 2, 1] [3] (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3 => mkFig1Tabloid [3, 1] [1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  | 4 => mkFig1Tabloid [1, 3] [1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  | 5 => mkFig1Tabloid [3, 1] [2, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
  | 6 => mkFig1Tabloid [1, 3] [2, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

private def fig1EquivFin7 : BrickTabloid lamFig1 muFig1 ≃ Fin 7 where
  toFun T :=
    if T.rows fig1R0 = [1, 1, 2] ∧ T.rows fig1R1 = [3] then 0
    else if T.rows fig1R0 = [2, 1, 1] ∧ T.rows fig1R1 = [3] then 1
    else if T.rows fig1R0 = [1, 2, 1] ∧ T.rows fig1R1 = [3] then 2
    else if T.rows fig1R0 = [3, 1] ∧ T.rows fig1R1 = [1, 2] then 3
    else if T.rows fig1R0 = [1, 3] ∧ T.rows fig1R1 = [1, 2] then 4
    else if T.rows fig1R0 = [3, 1] ∧ T.rows fig1R1 = [2, 1] then 5
    else 6
  invFun := fig1TabloidOfFin
  left_inv T := by
    have hlen := fig1_rowLens_len
    have hrow : ∀ (l₀ l₁ : List ℕ) (hpos₀ hpos₁ hs₀ hs₁ hb),
        T.rows fig1R0 = l₀ → T.rows fig1R1 = l₁ →
        mkFig1Tabloid l₀ l₁ hpos₀ hpos₁ hs₀ hs₁ hb = T := by
      intro l₀ l₁ _ _ _ _ _ h₀ h₁
      ext1; funext i; rcases i with ⟨idx, hidx⟩
      rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
      · simpa [mkFig1Tabloid] using h₀.symm
      · simpa [mkFig1Tabloid] using h₁.symm
    rcases brickTabloid_fig1_cases T with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1, fig1TabloidOfFin, hrow _ _ _ _ _ _ _ h0 h1]
  right_inv k := by fin_cases k <;> simp [fig1TabloidOfFin, mkFig1Tabloid]

private theorem brickTabloidWeight_fig1TabloidOfFin (k : Fin 7) :
    brickTabloidWeight (fig1TabloidOfFin k) =
      match k with | 0 => 6 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 6 | 5 => 1 | 6 => 3 := by
  have hlen := fig1_rowLens_len
  have hprod : ∀ T : BrickTabloid lamFig1 muFig1, brickTabloidWeight T =
      (T.rows fig1R0).getLast (T.rowNonempty _) *
        (T.rows fig1R1).getLast (T.rowNonempty _) := fun T ↦ by
    rw [brickTabloidWeight]
    have hidx : (Finset.univ : Finset (Fin (YoungDiagram.ofPartition muFig1).rowLens.length)) =
        {fig1R0, fig1R1} := by ext ⟨i, hi⟩; simp [Fin.ext_iff]; omega
    rw [hidx, Finset.prod_pair (by decide)]
  fin_cases k <;> (rw [hprod]; simp [fig1TabloidOfFin, mkFig1Tabloid])

/-- There are exactly `7` brick tabloids of content `(3, 2, 1, 1)` and shape `(4, 3)`. -/
theorem card_brickTabloid_fig1 : Fintype.card (BrickTabloid lamFig1 muFig1) = 7 := by
  rw [Fintype.card_congr fig1EquivFin7, Fintype.card_fin]

/-- The multiset of weights of the seven `(3, 2, 1, 1)`-brick tabloids of shape `(4, 3)` is
`{6, 3, 3, 2, 6, 1, 3}`. -/
theorem weights_brickTabloid_fig1 :
    (Finset.univ : Finset (BrickTabloid lamFig1 muFig1)).val.map brickTabloidWeight =
      ({6, 3, 3, 2, 6, 1, 3} : Multiset ℕ) := by
  have hmap : (Finset.univ : Finset (BrickTabloid lamFig1 muFig1)).val.map brickTabloidWeight =
      (Finset.univ : Finset (Fin 7)).val.map (fun k ↦ brickTabloidWeight (fig1TabloidOfFin k)) := by
    rw [← Finset.map_univ_equiv fig1EquivFin7.symm]
    simp only [Finset.map_val, Multiset.map_map, Function.comp_def, Equiv.coe_toEmbedding]
    rfl
  rw [hmap]
  simp only [brickTabloidWeight_fig1TabloidOfFin]
  decide

/-- The total weight of the `(3, 2, 1, 1)`-brick tabloids of shape `(4, 3)` equals `24`. -/
theorem brickTabloidTotalWeight_fig1 : brickTabloidTotalWeight lamFig1 muFig1 = 24 := by
  rw [brickTabloidTotalWeight, Finset.sum_eq_multiset_sum, weights_brickTabloid_fig1]
  decide

end FigureOneBenchmark

/-! ### Cycle-type probabilities and the Eğecioğlu–Remmel theorem -/

section CycleTypeAndBaseChange

/-- The uniform probability $\mathrm{P}_\mu$ that a permutation $\pi \in S_n$ has cycle type
`mu`. -/
noncomputable def cycleTypeProb {n : ℕ} (mu : n.Partition) : ℚ :=
  (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = mu.parts} : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `cycleTypeProb`. -/
theorem cycleTypeProb_def {n : ℕ} (mu : n.Partition) :
    cycleTypeProb mu =
      (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = mu.parts} : ℚ) /
        (n.factorial : ℚ) := (rfl)

/-- The cycle-type probability $\mathrm{P}_\mu$ equals `1 / z_μ`, where `z_μ = TauCeti.zPart μ`. -/
theorem cycleTypeProb_eq_zPart_inv {n : ℕ} (mu : n.Partition) :
    cycleTypeProb mu = (TauCeti.zPart mu : ℚ)⁻¹ := by
  have hmul : (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = mu.parts} : ℚ) *
      (TauCeti.zPart mu : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast TauCeti.card_partition_parts_mul_zPart_fin n mu
  have hz : (TauCeti.zPart mu : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos mu).ne'
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [cycleTypeProb, div_eq_iff hfac]
  symm
  rw [inv_mul_eq_iff_eq_mul₀ hz, mul_comm, hmul]

/-- The cycle-type probabilities over all partitions of `n` sum to `1`. -/
theorem sum_cycleTypeProb (n : ℕ) : ∑ mu : n.Partition, cycleTypeProb mu = 1 := by
  simp_rw [cycleTypeProb_eq_zPart_inv]
  exact TauCeti.sum_inv_zPart n

/-- The transition coefficient `c_{λ, μ}` in the power-sum expansion of `m_λ`, defined by
$(-1)^{\ell(\lambda) + \ell(\mu)} w(B_{\lambda,\mu}) \mathrm{P}_\mu$. -/
noncomputable def connCoeff {n : ℕ} (lam mu : n.Partition) : ℚ :=
  (-1 : ℚ) ^ (lam.parts.card + mu.parts.card) *
    (brickTabloidTotalWeight lam mu : ℚ) * cycleTypeProb mu

/-- Definitional expansion of `connCoeff`. -/
theorem connCoeff_def {n : ℕ} (lam mu : n.Partition) :
    connCoeff lam mu =
      (-1 : ℚ) ^ (lam.parts.card + mu.parts.card) *
        (brickTabloidTotalWeight lam mu : ℚ) * cycleTypeProb mu := (rfl)

/-- The signed expression $(-1)^{\ell(\lambda) - \ell(\mu)} w(B_{\lambda,\mu}) \mathrm{P}_\mu$
with integer exponent equals `connCoeff lam mu`. -/
theorem connCoeff_eq_zpow {n : ℕ} (lam mu : n.Partition) :
    connCoeff lam mu =
      (-1 : ℚ) ^ ((lam.parts.card : ℤ) - (mu.parts.card : ℤ)) *
        (brickTabloidTotalWeight lam mu : ℚ) * cycleTypeProb mu := by
  have hsign : (-1 : ℚ) ^ (lam.parts.card + mu.parts.card) =
      (-1 : ℚ) ^ ((lam.parts.card : ℤ) - (mu.parts.card : ℤ)) := by
    have hexp : ((lam.parts.card : ℤ) - (mu.parts.card : ℤ)) + 2 * (mu.parts.card : ℤ) =
        ((lam.parts.card + mu.parts.card : ℕ) : ℤ) := by omega
    rw [← zpow_natCast (-1 : ℚ), ← hexp, zpow_add₀ (by norm_num),
      show (2 : ℤ) * (mu.parts.card : ℤ) = 2 * mu.parts.card from rfl,
      zpow_mul, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
  rw [connCoeff, hsign]

private noncomputable def eulerDeriv {A : Type*} [CommSemiring A] (f : PowerSeries A) :
    PowerSeries A :=
  PowerSeries.mk fun n ↦ (n : A) * f.coeff n

@[simp]
private theorem coeff_eulerDeriv {A : Type*} [CommSemiring A] (f : PowerSeries A) (n : ℕ) :
    (eulerDeriv f).coeff n = (n : A) * f.coeff n := by
  simp [eulerDeriv]

private theorem eulerDeriv_mul {A : Type*} [CommSemiring A] (f g : PowerSeries A) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  ext n
  simp only [coeff_eulerDeriv, PowerSeries.coeff_mul, map_add]
  have hlhs : (n : A) * ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2 =
      ∑ p ∈ Finset.antidiagonal n,
        ((p.1 : A) * f.coeff p.1 * g.coeff p.2 + f.coeff p.1 * ((p.2 : A) * g.coeff p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, Nat.cast_add]
    ring
  rw [hlhs, Finset.sum_add_distrib]

private theorem eulerDeriv_prod {ι A : Type*} [CommSemiring A] [DecidableEq ι]
    (s : Finset ι) (F : ι → PowerSeries A) :
    eulerDeriv (∏ i ∈ s, F i) = ∑ i ∈ s, (∏ j ∈ s.erase i, F j) * eulerDeriv (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    ext n
    cases n <;> simp [eulerDeriv]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, eulerDeriv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, mul_comm (eulerDeriv (F a))]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne
    have hmem : a ∉ s.erase i := fun h ↦ ha (Finset.erase_subset _ _ h)
    rw [her, Finset.prod_insert hmem]
    ring

private theorem mul_hsymm_eq_sum_hsymm_mul_psum {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (m : ℕ) :
    (m : MvPolynomial σ R) * MvPolynomial.hsymm σ R m =
      ∑ j ∈ Finset.Icc 1 m, MvPolynomial.hsymm σ R (m - j) * MvPolynomial.psum σ R j := by
  cases m with
  | zero => simp
  | succ m =>
    let F : σ → PowerSeries (MvPolynomial σ R) := fun i ↦ PowerSeries.mk fun k ↦ X i ^ k
    let G : σ → PowerSeries (MvPolynomial σ R) :=
      fun i ↦ PowerSeries.mk fun k ↦ if k = 0 then 0 else X i ^ k
    have hFG (i : σ) : eulerDeriv (F i) = F i * G i := by
      ext k
      cases k with
      | zero => simp [F, G]
      | succ k =>
        rw [coeff_eulerDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
        simp only [F, G, PowerSeries.coeff_mk, Nat.sub_self, ite_true, mul_zero, add_zero]
        have hterm : ∑ x ∈ Finset.range (k + 1),
            (X i : MvPolynomial σ R) ^ x *
              (if k + 1 - x = 0 then 0 else X i ^ (k + 1 - x)) =
            ∑ _ ∈ Finset.range (k + 1), (X i : MvPolynomial σ R) ^ (k + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          rw [ite_eq_right (by omega), ← pow_add, show x + (k + 1 - x) = k + 1 by omega]
        rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hH : eulerDeriv (∏ i : σ, F i) = (∏ i : σ, F i) * ∑ i : σ, G i := by
      rw [eulerDeriv_prod]
      simp_rw [hFG, ← mul_assoc, Finset.prod_erase_mul Finset.univ F (Finset.mem_univ _)]
      rw [← Finset.mul_sum]
    have hprodF : ∏ i : σ, F i = PowerSeries.mk fun k ↦ MvPolynomial.hsymm σ R k :=
      (TauCeti.mk_hsymm_eq_prod_mk_pow (σ := σ) R).symm
    have hsumG : ∑ i : σ, G i =
        PowerSeries.mk fun k ↦ if k = 0 then 0 else MvPolynomial.psum σ R k := by
      ext k
      simp only [map_sum, PowerSeries.coeff_mk, G, MvPolynomial.psum]
      split_ifs <;> simp
    rw [hprodF, hsumG] at hH
    have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hH
    rw [coeff_eulerDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hcoeff
    simp only [PowerSeries.coeff_mk, Nat.sub_self, ite_true, mul_zero, add_zero] at hcoeff
    rw [hcoeff]
    refine Finset.sum_nbij' (fun k ↦ m + 1 - k) (fun j ↦ m + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_range] at hk; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      rw [ite_eq_right (by omega), show m + 1 - (m + 1 - k) = k by omega]

private def compHeadSplitTo {m : ℕ} :
    Composition m → Unit ⊕ (Σ a : Finset.Ico 1 m, Composition (m - a.1))
  | ⟨[], _, _⟩ => Sum.inl ()
  | ⟨[_], _, _⟩ => Sum.inl ()
  | ⟨a :: b :: l, hpos, hsum⟩ =>
    have ha : 1 ≤ a := hpos (by simp)
    have hb : 1 ≤ b := hpos (by simp)
    have hsum' : a + (b + l.sum) = m := by simpa using hsum
    Sum.inr ⟨⟨a, Finset.mem_Ico.mpr ⟨ha, by omega⟩⟩,
      ⟨b :: l, fun hx ↦ hpos (by simp [hx]), by simp; omega⟩⟩

private def compHeadSplitInv {m : ℕ} (hm : 1 ≤ m) :
    Unit ⊕ (Σ a : Finset.Ico 1 m, Composition (m - a.1)) → Composition m
  | Sum.inl () => Composition.single m hm
  | Sum.inr ⟨a, c'⟩ =>
    have ha := Finset.mem_Ico.mp a.2
    ((Composition.single a.1 ha.1).append c').cast (by omega)

private def compositionHeadSplitEquiv {m : ℕ} (hm : 1 ≤ m) :
    Composition m ≃ Unit ⊕ (Σ a : Finset.Ico 1 m, Composition (m - a.1)) where
  toFun := compHeadSplitTo
  invFun := compHeadSplitInv hm
  left_inv c := by
    rcases c with ⟨blocks, hpos, hsum⟩
    rcases blocks with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at hsum; omega
    · have ha : a = m := by simpa using hsum
      subst ha; exact Composition.ext rfl
    · exact Composition.ext rfl
  right_inv
    | Sum.inl () => by simp [compHeadSplitInv, compHeadSplitTo, Composition.single]
    | Sum.inr ⟨⟨a, ha⟩, c'⟩ => by
      have ha' := Finset.mem_Ico.mp ha
      rcases c' with ⟨blocks, hpos, hsum⟩
      rcases blocks with _ | ⟨b, l⟩
      · simp at hsum; omega
      · dsimp [compHeadSplitInv, compHeadSplitTo, Composition.append, Composition.single]
        congr 1

/-- Expressing the power sum `p_m` (`m ≥ 1`) in terms of products of complete homogeneous
symmetric polynomials indexed by compositions of `m`. -/
theorem psum_eq_sum_composition_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] :
    ∀ (m : ℕ), 1 ≤ m →
      MvPolynomial.psum σ R m =
        ∑ c : Composition m,
          (-1 : MvPolynomial σ R) ^ (c.length - 1) *
            ((c.blocks.getLast?.getD 0 : ℕ) : MvPolynomial σ R) *
            (c.blocks.map (MvPolynomial.hsymm σ R)).prod := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hrec : MvPolynomial.psum σ R m =
      (m : MvPolynomial σ R) * MvPolynomial.hsymm σ R m -
        ∑ a ∈ Finset.Ico 1 m, MvPolynomial.hsymm σ R a * MvPolynomial.psum σ R (m - a) := by
    have hmul := mul_hsymm_eq_sum_hsymm_mul_psum (σ := σ) (R := R) m
    rw [← Finset.insert_right_Ico hm, Finset.sum_insert (by simp),
      Nat.sub_self, MvPolynomial.hsymm_zero, one_mul] at hmul
    have hswap : ∑ j ∈ Finset.Ico 1 m,
          MvPolynomial.hsymm σ R (m - j) * MvPolynomial.psum σ R j =
        ∑ a ∈ Finset.Ico 1 m, MvPolynomial.hsymm σ R a * MvPolynomial.psum σ R (m - a) := by
      refine Finset.sum_nbij' (fun j ↦ m - j) (fun a ↦ m - a) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro a ha; simp only [Finset.mem_Ico] at ha; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [Nat.sub_sub_self (by omega)]
    rw [hswap] at hmul
    exact eq_sub_of_add_eq hmul.symm
  rw [hrec, ← Equiv.sum_comp (compositionHeadSplitEquiv hm).symm]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  have hhead :
      (-1 : MvPolynomial σ R) ^
            (((compositionHeadSplitEquiv hm).symm (Sum.inl default)).length - 1) *
          (((((compositionHeadSplitEquiv hm).symm (Sum.inl default)).blocks.getLast?.getD 0 :
            ℕ) : MvPolynomial σ R)) *
          ((((compositionHeadSplitEquiv hm).symm (Sum.inl default)).blocks.map
            (MvPolynomial.hsymm σ R)).prod) =
        (m : MvPolynomial σ R) * MvPolynomial.hsymm σ R m := by
    simp [compositionHeadSplitEquiv, compHeadSplitInv]
  have htail :
      ∑ x : Finset.Ico 1 m, ∑ y : Composition (m - x.1),
          (-1 : MvPolynomial σ R) ^
              (((compositionHeadSplitEquiv hm).symm (Sum.inr ⟨x, y⟩)).length - 1) *
            (((((compositionHeadSplitEquiv hm).symm (Sum.inr ⟨x, y⟩)).blocks.getLast?.getD 0 :
              ℕ) : MvPolynomial σ R)) *
            ((((compositionHeadSplitEquiv hm).symm (Sum.inr ⟨x, y⟩)).blocks.map
              (MvPolynomial.hsymm σ R)).prod) =
        - ∑ a ∈ Finset.Ico 1 m, MvPolynomial.hsymm σ R a * MvPolynomial.psum σ R (m - a) := by
    have hstep (x : Finset.Ico 1 m) :
        ∑ y : Composition (m - x.1),
            (-1 : MvPolynomial σ R) ^
                (((compositionHeadSplitEquiv hm).symm (Sum.inr ⟨x, y⟩)).length - 1) *
              (((((compositionHeadSplitEquiv hm).symm (Sum.inr ⟨x, y⟩)).blocks.getLast?.getD 0 :
                ℕ) : MvPolynomial σ R)) *
              ((((compositionHeadSplitEquiv hm).symm (Sum.inr ⟨x, y⟩)).blocks.map
                (MvPolynomial.hsymm σ R)).prod) =
          -(MvPolynomial.hsymm σ R x.1 * MvPolynomial.psum σ R (m - x.1)) := by
      have hx' := Finset.mem_Ico.mp x.2
      rw [ih (m - x.1) (by omega) (by omega), Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rcases c' with ⟨blocks, hpos, hsum⟩
      rcases blocks with _ | ⟨b, l⟩
      · simp at hsum; omega
      · have hlen : (x.1 :: b :: l).length - 1 = ((b :: l).length - 1) + 1 := by
          simp only [List.length_cons]; omega
        change (-1 : MvPolynomial σ R) ^ ((x.1 :: b :: l).length - 1) *
            (((x.1 :: b :: l).getLast?.getD 0 : ℕ) : MvPolynomial σ R) *
            ((x.1 :: b :: l).map (MvPolynomial.hsymm σ R)).prod = _
        have hlast : (x.1 :: b :: l).getLast?.getD 0 = (b :: l).getLast?.getD 0 := rfl
        rw [hlen, hlast, pow_succ, List.map_cons, List.prod_cons]
        change _ = -(MvPolynomial.hsymm σ R x.1 * ((-1 : MvPolynomial σ R) ^ ((b :: l).length - 1) *
          (((b :: l).getLast?.getD 0 : ℕ) : MvPolynomial σ R) *
          ((b :: l).map (MvPolynomial.hsymm σ R)).prod))
        ring
    simp_rw [hstep]
    rw [Finset.sum_coe_sort (Finset.Ico 1 m)
      (fun a ↦ -(MvPolynomial.hsymm σ R a * MvPolynomial.psum σ R (m - a))),
      Finset.sum_neg_distrib]
  rw [hhead, htail, sub_eq_add_neg]

/-- Expansion of `psumPart σ R mu` in terms of `hsymmPart σ R lam` weighted by
`(-1)^(ℓ(λ) + ℓ(μ)) * w(B_{λ, μ})`. -/
theorem psumPart_eq_sum_brickTabloidTotalWeight_hsymmPart {σ R : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing R] {n : ℕ} (mu : n.Partition) :
    MvPolynomial.psumPart σ R mu =
      ∑ lam : n.Partition,
        ((-1 : R) ^ (lam.parts.card + mu.parts.card) *
          (brickTabloidTotalWeight lam mu : R)) • MvPolynomial.hsymmPart σ R lam := by
  let L := (YoungDiagram.ofPartition mu).rowLens
  have hparts_mu : mu.parts = ↑L := by
    dsimp only [L]
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    exact (Multiset.sort_eq mu.parts (· ≥ ·)).symm
  have hprod_mu : MvPolynomial.psumPart σ R mu =
      ∏ i : Fin L.length, MvPolynomial.psum σ R L[i] := by
    rw [MvPolynomial.psumPart, hparts_mu, Multiset.map_coe, Multiset.prod_coe]
    conv_lhs => rw [← @List.ofFn_getElem _ L, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hprod_mu]
  have hrow (i : Fin L.length) :
      MvPolynomial.psum σ R L[i] = ∑ c : Composition L[i],
        (-1 : MvPolynomial σ R) ^ (c.length - 1) * ((c.blocks.getLast?.getD 0 : ℕ) :
          MvPolynomial σ R) * (c.blocks.map (MvPolynomial.hsymm σ R)).prod :=
    psum_eq_sum_composition_hsymm L[i]
      ((YoungDiagram.ofPartition mu).pos_of_mem_rowLens _ (List.getElem_mem i.isLt))
  simp_rw [hrow]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (brickTabloidEquivSigma mu), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hterm (T : BrickTabloid lam mu) :
      ∏ i : Fin L.length,
        ((-1 : MvPolynomial σ R) ^ ((brickTabloidEquivSigma mu ⟨lam, T⟩ i).length - 1) *
          (((brickTabloidEquivSigma mu ⟨lam, T⟩ i).blocks.getLast?.getD 0 : ℕ) :
            MvPolynomial σ R) *
          ((brickTabloidEquivSigma mu ⟨lam, T⟩ i).blocks.map
            (MvPolynomial.hsymm σ R)).prod) =
        ((-1 : R) ^ (lam.parts.card + mu.parts.card) * (brickTabloidWeight T : R)) •
          MvPolynomial.hsymmPart σ R lam := by
    have h1 : ∏ i : Fin L.length,
        (-1 : MvPolynomial σ R) ^ ((brickTabloidEquivSigma mu ⟨lam, T⟩ i).length - 1) =
        (-1 : MvPolynomial σ R) ^ (lam.parts.card + mu.parts.card) := by
      rw [Finset.prod_pow_eq_pow_sum]
      have hsum_len : ∑ i : Fin L.length, ((T.rows i).length - 1) + mu.parts.card =
          lam.parts.card := by
        have h1s : ∑ i : Fin L.length, ((T.rows i).length - 1 + 1) =
            ∑ i : Fin L.length, (T.rows i).length :=
          Finset.sum_congr rfl fun i _ ↦
            Nat.sub_add_cancel (List.length_pos_iff.mpr (T.rowNonempty i))
        have hcard : (∑ _ : Fin L.length, 1) = mu.parts.card := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          exact length_rowLens_ofPartition mu
        rw [Finset.sum_add_distrib, hcard] at h1s
        exact h1s.trans T.sum_length_rows
      have hpar : lam.parts.card + mu.parts.card =
          ∑ i : Fin L.length, ((T.rows i).length - 1) + 2 * mu.parts.card := by omega
      change (-1 : MvPolynomial σ R) ^ (∑ i : Fin L.length, ((T.rows i).length - 1)) = _
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have h2 : ∏ i : Fin L.length,
        (((brickTabloidEquivSigma mu ⟨lam, T⟩ i).blocks.getLast?.getD 0 : ℕ) :
          MvPolynomial σ R) = (brickTabloidWeight T : MvPolynomial σ R) := by
      rw [brickTabloidWeight, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change ((T.rows i).getLast?.getD 0 : MvPolynomial σ R) =
        ((T.rows i).getLast (T.rowNonempty i) : MvPolynomial σ R)
      rw [List.getLast?_eq_some_getLast (T.rowNonempty i), Option.getD_some]
    have h3 : ∏ i : Fin L.length,
        ((brickTabloidEquivSigma mu ⟨lam, T⟩ i).blocks.map (MvPolynomial.hsymm σ R)).prod =
        MvPolynomial.hsymmPart σ R lam := by
      rw [MvPolynomial.hsymmPart, ← T.bricks_eq, Multiset.map_coe, Multiset.prod_coe,
        List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn, List.prod_ofFn]
      rfl
    simp only [Finset.prod_mul_distrib]
    rw [h1, h2, h3, Algebra.smul_def]
    simp [mul_assoc]
  calc
    ∑ T : BrickTabloid lam mu, _
        = ∑ T : BrickTabloid lam mu,
            ((-1 : R) ^ (lam.parts.card + mu.parts.card) * (brickTabloidWeight T : R)) •
              MvPolynomial.hsymmPart σ R lam :=
          Finset.sum_congr rfl fun T _ ↦ hterm T
    _ = ((-1 : R) ^ (lam.parts.card + mu.parts.card) *
            (brickTabloidTotalWeight lam mu : R)) • MvPolynomial.hsymmPart σ R lam := by
          rw [← Finset.sum_smul, brickTabloidTotalWeight, Nat.cast_sum, Finset.mul_sum]

private theorem eq_of_sum_C_mul_map_hsymmPart {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ}
    {f g : n.Partition → A}
    (h : ∑ lam : n.Partition,
        MvPolynomial.C (f lam) *
          MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.hsymmPart (Fin n) ℚ lam) =
      ∑ lam : n.Partition,
        MvPolynomial.C (g lam) *
          MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.hsymmPart (Fin n) ℚ lam))
    (φ : A →ₗ[ℚ] ℚ) (lam : n.Partition) :
    φ (f lam) = φ (g lam) := by
  have hsum : ∑ mu : n.Partition, (φ (f mu) - φ (g mu)) • MvPolynomial.hsymmPart (Fin n) ℚ mu =
      0 := by
    have heq : ∑ mu : n.Partition, φ (f mu) • MvPolynomial.hsymmPart (Fin n) ℚ mu =
        ∑ mu : n.Partition, φ (g mu) • MvPolynomial.hsymmPart (Fin n) ℚ mu := by
      ext e
      have hc := congrArg (MvPolynomial.lcoeff A e) h
      simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map] at hc
      have hcφ := congrArg φ hc
      simp only [map_sum] at hcφ
      have hterm (k : n.Partition → A) (mu : n.Partition) :
          φ (k mu * algebraMap ℚ A ((MvPolynomial.hsymmPart (Fin n) ℚ mu).coeff e)) =
            (φ (k mu) • MvPolynomial.hsymmPart (Fin n) ℚ mu).coeff e := by
        have hmul : k mu * algebraMap ℚ A ((MvPolynomial.hsymmPart (Fin n) ℚ mu).coeff e) =
            (MvPolynomial.hsymmPart (Fin n) ℚ mu).coeff e • k mu := by
          rw [Algebra.smul_def, mul_comm]
        rw [hmul, φ.map_smul, smul_eq_mul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
      simp_rw [hterm] at hcφ
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      exact hcφ
    rw [← sub_eq_zero] at heq
    simpa only [Finset.sum_sub_distrib, sub_smul] using heq
  have hstable : ∑ mu : n.Partition, (φ (f mu) - φ (g mu)) • TauCeti.stableHsymmPart ℚ mu = 0 := by
    refine TauCeti.stableSymmetricProj_injective_of_le (R := ℚ) (le_rfl : n ≤ n) (Subtype.ext ?_)
    rw [map_zero, ZeroMemClass.coe_zero]
    change (TauCeti.symmetricHomogeneousSubmodule (Fin n) ℚ n).subtype
        (TauCeti.stableSymmetricProj ℚ n n
          (∑ mu : n.Partition, (φ (f mu) - φ (g mu)) • TauCeti.stableHsymmPart ℚ mu)) = 0
    rw [map_sum, map_sum]
    simp only [map_smul, Submodule.coe_subtype, TauCeti.coe_stableSymmetricProj_stableHsymmPart]
    exact hsum
  have hpair := congrArg
    (fun x ↦ TauCeti.stableHallInner ℚ n x (TauCeti.stableMsymm ℚ lam)) hstable
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, map_zero, LinearMap.zero_apply,
    TauCeti.stableHallInner_stableHsymmPart_stableMsymm, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
  exact sub_eq_zero.mp hpair

private theorem msymm_eq_sum_connCoeff_psumPart_rat {σ : Type*} [Fintype σ] [DecidableEq σ]
    {n : ℕ} (lam : n.Partition) :
    MvPolynomial.msymm σ ℚ lam =
      ∑ mu : n.Partition,
        algebraMap ℚ (MvPolynomial σ ℚ) (connCoeff lam mu) * MvPolynomial.psumPart σ ℚ mu := by
  let A := MvPolynomial σ ℚ
  let S := MvPolynomial (Fin n) A
  let u : Fin n → S := MvPolynomial.X
  let v : σ → S := fun j ↦ MvPolynomial.C (MvPolynomial.X j)
  have hu (p : MvPolynomial (Fin n) ℚ) :
      MvPolynomial.aeval u p = MvPolynomial.map (algebraMap ℚ A) p := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, u, MvPolynomial.map_X]
  have hv (q : MvPolynomial σ ℚ) : MvPolynomial.aeval v q = MvPolynomial.C q := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, v]
  have h1 := TauCeti.sum_aeval_hsymmPart_mul_aeval_msymm (σ := Fin n) (τ := σ) (R := ℚ)
    (S := S) u v n
  have h2 := TauCeti.sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart (σ := Fin n) (τ := σ)
    (R := ℚ) (S := S) u v n
  have hkern := h1.trans h2.symm
  have hid (q : ℚ) : algebraMap ℚ ℚ q = q := rfl
  simp only [hu, hv, hid] at hkern
  have h2_expand :
      ∑ mu : n.Partition,
          (TauCeti.zPart mu : ℚ)⁻¹ •
            (MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.psumPart (Fin n) ℚ mu) *
              MvPolynomial.C (MvPolynomial.psumPart σ ℚ mu)) =
        ∑ nu : n.Partition,
          MvPolynomial.C
              (∑ mu : n.Partition,
                algebraMap ℚ A (connCoeff nu mu) * MvPolynomial.psumPart σ ℚ mu) *
            MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.hsymmPart (Fin n) ℚ nu) := by
    have hmu (mu : n.Partition) :
        (TauCeti.zPart mu : ℚ)⁻¹ •
            (MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.psumPart (Fin n) ℚ mu) *
              MvPolynomial.C (MvPolynomial.psumPart σ ℚ mu)) =
          ∑ nu : n.Partition,
            MvPolynomial.C (algebraMap ℚ A (connCoeff nu mu) * MvPolynomial.psumPart σ ℚ mu) *
              MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.hsymmPart (Fin n) ℚ nu) := by
      rw [psumPart_eq_sum_brickTabloidTotalWeight_hsymmPart (σ := Fin n) (R := ℚ) mu,
        map_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, map_mul,
        ← cycleTypeProb_eq_zPart_inv mu, connCoeff]
      simp only [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.algebraMap_apply,
        map_mul]
      ring
    simp_rw [hmu]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← map_sum]
  rw [h2_expand] at hkern
  have hcomm :
      ∑ nu : n.Partition,
          MvPolynomial.C (MvPolynomial.msymm σ ℚ nu) *
            MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.hsymmPart (Fin n) ℚ nu) =
        ∑ nu : n.Partition,
          MvPolynomial.C
              (∑ mu : n.Partition,
                algebraMap ℚ A (connCoeff nu mu) * MvPolynomial.psumPart σ ℚ mu) *
            MvPolynomial.map (algebraMap ℚ A) (MvPolynomial.hsymmPart (Fin n) ℚ nu) := by
    rw [← hkern]
    exact Finset.sum_congr rfl fun nu _ ↦ mul_comm _ _
  ext d
  exact eq_of_sum_C_mul_map_hsymmPart hcomm (MvPolynomial.lcoeff ℚ d) lam

private theorem map_msymm {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    [CommSemiring S] (f : R →+* S) {n : ℕ} (lam : n.Partition) :
    MvPolynomial.map f (MvPolynomial.msymm σ R lam) = MvPolynomial.msymm σ S lam := by
  simp [MvPolynomial.msymm, map_sum, ← Multiset.prod_hom']

private theorem map_psum {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (k : ℕ) :
    MvPolynomial.map f (MvPolynomial.psum σ R k) = MvPolynomial.psum σ S k := by
  simp [MvPolynomial.psum]

private theorem map_psumPart {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {n : ℕ} (mu : n.Partition) :
    MvPolynomial.map f (MvPolynomial.psumPart σ R mu) = MvPolynomial.psumPart σ S mu := by
  simp [MvPolynomial.psumPart, ← Multiset.prod_hom', map_psum]

/-- **Eğecioğlu–Remmel base-change theorem**: over any commutative $\mathbb{Q}$-algebra `R` and
any finite alphabet `σ`, the monomial symmetric polynomial `m_λ` expands in the power-sum basis as
$m_\lambda = \sum_{\mu \vdash n} c_{\lambda,\mu} p_\mu$. -/
theorem msymm_eq_sum_connCoeff_psumPart {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [Algebra ℚ R] {n : ℕ} (lam : n.Partition) :
    MvPolynomial.msymm σ R lam =
      ∑ mu : n.Partition,
        algebraMap ℚ (MvPolynomial σ R) (connCoeff lam mu) * MvPolynomial.psumPart σ R mu := by
  have h := congrArg (MvPolynomial.map (algebraMap ℚ R))
    (msymm_eq_sum_connCoeff_psumPart_rat (σ := σ) lam)
  rw [map_msymm, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_apply,
    map_psumPart]

/-- **Evaluated Eğecioğlu–Remmel formula**: evaluating `m_λ` at `x : σ → S` in a commutative
`R`-algebra `S` equals $\sum_{\mu \vdash n} c_{\lambda,\mu} p_\mu(x)$. -/
theorem aeval_msymm_eq_sum_connCoeff_aeval_psumPart {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [Algebra ℚ R] [CommSemiring S] [Algebra R S] (x : σ → S) {n : ℕ}
    (lam : n.Partition) :
    MvPolynomial.aeval x (MvPolynomial.msymm σ R lam) =
      ∑ mu : n.Partition,
        algebraMap R S (algebraMap ℚ R (connCoeff lam mu)) *
          MvPolynomial.aeval x (MvPolynomial.psumPart σ R mu) := by
  rw [msymm_eq_sum_connCoeff_psumPart, map_sum]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [map_mul, MvPolynomial.algebraMap_apply, MvPolynomial.aeval_C]

/-- **Uniqueness of base-change coefficients**: whenever `n ≤ Fintype.card σ`, `connCoeff lam` is
the unique family `c : n.Partition → ℚ` satisfying
$m_\lambda = \sum_{\mu \vdash n} c_\mu p_\mu$ in `MvPolynomial σ ℚ`. -/
theorem connCoeff_unique_of_le_card {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (hn : n ≤ Fintype.card σ) (lam : n.Partition) (c : n.Partition → ℚ)
    (hc : MvPolynomial.msymm σ ℚ lam =
      ∑ mu : n.Partition, c mu • MvPolynomial.psumPart σ ℚ mu) :
    c = connCoeff lam := by
  have heq : ∑ mu : n.Partition, (c mu - connCoeff lam mu) • MvPolynomial.psumPart σ ℚ mu = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc]
    have h0 := msymm_eq_sum_connCoeff_psumPart (σ := σ) (R := ℚ) lam
    have hsmul : ∑ mu : n.Partition,
          algebraMap ℚ (MvPolynomial σ ℚ) (connCoeff lam mu) * MvPolynomial.psumPart σ ℚ mu =
        ∑ mu : n.Partition, connCoeff lam mu • MvPolynomial.psumPart σ ℚ mu := by
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [← Algebra.smul_def]
    rw [← hsmul, ← h0, sub_self]
  funext mu
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_psumPart σ ℚ hn) _ heq mu)

/-- **Uniqueness of base-change coefficients in `m` variables (`m ≥ n`)**: `connCoeff lam` is the
unique rational expansion of `m_λ` in `p_μ` over `Fin m`. -/
theorem connCoeff_unique {m n : ℕ} (hm : n ≤ m) (lam : n.Partition) (c : n.Partition → ℚ)
    (hc : MvPolynomial.msymm (Fin m) ℚ lam =
      ∑ mu : n.Partition, c mu • MvPolynomial.psumPart (Fin m) ℚ mu) :
    c = connCoeff lam :=
  connCoeff_unique_of_le_card (by simpa using hm) lam c hc

end CycleTypeAndBaseChange

/-! ### Generating-function upper bound on summed brick tabloid weights -/

section WeightBound

private noncomputable def rowWeightPoly (m : ℕ) : Polynomial ℕ :=
  ∑ c : Composition m, Polynomial.monomial c.length (c.blocks.getLast?.getD 0)

private def compSuccSplitTo {m : ℕ} :
    Composition (m + 1) → Composition m ⊕ Composition m
  | ⟨[], _, _⟩ => Sum.inl (Composition.ones m)
  | ⟨0 :: _, _, _⟩ => Sum.inl (Composition.ones m)
  | ⟨1 :: l, hpos, hsum⟩ =>
    Sum.inl ⟨l, fun hx ↦ hpos (by simp [hx]), by
      have hs : (1 :: l).sum = m + 1 := hsum
      simp only [List.sum_cons] at hs; omega⟩
  | ⟨(k + 2) :: l, hpos, hsum⟩ =>
    Sum.inr ⟨(k + 1) :: l, fun hx ↦ by
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx <;> [omega; exact hpos (by simp [hx])], by
      have hs : ((k + 2) :: l).sum = m + 1 := hsum
      simp only [List.sum_cons] at hs ⊢; omega⟩

private def compSuccSplitInv {m : ℕ} :
    Composition m ⊕ Composition m → Composition (m + 1)
  | Sum.inl c' =>
    ⟨1 :: c'.blocks, fun hx ↦ by
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx <;> [omega; exact c'.blocks_pos hx], by
      have hs := c'.blocks_sum; simp [List.sum_cons, hs, add_comm]⟩
  | Sum.inr ⟨[], _, _⟩ => Composition.ones (m + 1)
  | Sum.inr ⟨0 :: _, _, _⟩ => Composition.ones (m + 1)
  | Sum.inr ⟨(k + 1) :: l, hpos, hsum⟩ =>
    ⟨(k + 2) :: l, fun hx ↦ by
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx <;> [omega; exact hpos (by simp [hx])], by
      have hs : ((k + 1) :: l).sum = m := hsum
      simp only [List.sum_cons] at hs ⊢; omega⟩

private def compositionSuccSplitEquiv {m : ℕ} (hm : 1 ≤ m) :
    Composition (m + 1) ≃ Composition m ⊕ Composition m where
  toFun := compSuccSplitTo
  invFun := compSuccSplitInv
  left_inv c := by
    rcases c with ⟨blocks, hpos, hsum⟩
    rcases blocks with _ | ⟨_ | _ | k, l⟩
    · simp at hsum
    · exact absurd (hpos List.mem_cons_self) (by omega)
    · exact Composition.ext rfl
    · exact Composition.ext rfl
  right_inv
    | Sum.inl c' => by simp [compSuccSplitInv, compSuccSplitTo]
    | Sum.inr c' => by
      rcases c' with ⟨blocks, hpos, hsum⟩
      rcases blocks with _ | ⟨_ | k, l⟩
      · simp at hsum; omega
      · exact absurd (hpos List.mem_cons_self) (by omega)
      · exact congrArg Sum.inr (Composition.ext rfl)

private theorem rowWeightPoly_succ_eq {m : ℕ} (hm : 1 ≤ m) :
    rowWeightPoly (m + 1) = (1 + Polynomial.X) * rowWeightPoly m + Polynomial.X := by
  rw [rowWeightPoly, ← Equiv.sum_comp (compositionSuccSplitEquiv hm).symm, Fintype.sum_sum_type]
  have hinl :
      ∑ c' : Composition m,
          Polynomial.monomial (((compositionSuccSplitEquiv hm).symm (Sum.inl c')).length)
            (((compositionSuccSplitEquiv hm).symm (Sum.inl c')).blocks.getLast?.getD 0) =
        Polynomial.X * rowWeightPoly m := by
    rw [rowWeightPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rcases c' with ⟨blocks, hpos, hsum⟩
    rcases blocks with _ | ⟨a, l⟩
    · simp at hsum; omega
    · have h1 : (Polynomial.X : Polynomial ℕ) = Polynomial.monomial 1 1 := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one]
      have hlen : (compSuccSplitInv (Sum.inl ⟨a :: l, hpos, hsum⟩)).length =
          (⟨a :: l, hpos, hsum⟩ : Composition m).length + 1 := by
        simp [compSuccSplitInv, Composition.length]
      have hlast : (compSuccSplitInv (Sum.inl ⟨a :: l, hpos, hsum⟩)).blocks.getLast?.getD 0 =
          (⟨a :: l, hpos, hsum⟩ : Composition m).blocks.getLast?.getD 0 := rfl
      change Polynomial.monomial (compSuccSplitInv (Sum.inl ⟨a :: l, hpos, hsum⟩)).length
        ((compSuccSplitInv (Sum.inl ⟨a :: l, hpos, hsum⟩)).blocks.getLast?.getD 0) = _
      rw [hlen, hlast, h1, Polynomial.monomial_mul_monomial, one_mul, add_comm 1]
  have hinr :
      ∑ c' : Composition m,
          Polynomial.monomial (((compositionSuccSplitEquiv hm).symm (Sum.inr c')).length)
            (((compositionSuccSplitEquiv hm).symm (Sum.inr c')).blocks.getLast?.getD 0) =
        rowWeightPoly m + Polynomial.X := by
    have heq : ∑ c' : Composition m,
          Polynomial.monomial (((compositionSuccSplitEquiv hm).symm (Sum.inr c')).length)
            (((compositionSuccSplitEquiv hm).symm (Sum.inr c')).blocks.getLast?.getD 0) =
        ∑ c' : Composition m,
          (Polynomial.monomial c'.length (c'.blocks.getLast?.getD 0) +
            if c' = Composition.single m hm then Polynomial.X else 0) := by
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rcases c' with ⟨blocks, hpos, hsum⟩
      rcases blocks with _ | ⟨_ | k, l⟩
      · simp at hsum; omega
      · exact absurd (hpos List.mem_cons_self) (by omega)
      · rcases l with _ | ⟨b, l'⟩
        · have hk : k + 1 = m := by simpa using hsum
          have hsingle : (⟨[k + 1], hpos, hsum⟩ : Composition m) = Composition.single m hm := by
            ext1; simp [hk]
          rw [ite_eq_left hsingle]
          change Polynomial.monomial 1 (k + 2) = Polynomial.monomial 1 (k + 1) + Polynomial.X
          have h1 : (Polynomial.X : Polynomial ℕ) = Polynomial.monomial 1 1 := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one]
          rw [h1, ← map_add (Polynomial.monomial 1)]
        · have hne : (⟨(k + 1) :: b :: l', hpos, hsum⟩ : Composition m) ≠
              Composition.single m hm := by
            intro h; have := congrArg Composition.blocks h; simp at this
          rw [ite_eq_right hne, add_zero]
          rfl
    rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rfl
  rw [hinl, hinr]
  ring

private theorem rowWeightPoly_add_one {m : ℕ} (hm : 1 ≤ m) :
    rowWeightPoly m + 1 = (1 + Polynomial.X) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have huniv : (Finset.univ : Finset (Composition 1)) = {Composition.single 1 Nat.one_pos} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact (Composition.eq_single_iff_length Nat.one_pos).mpr
        (Nat.le_antisymm c.length_le (c.length_pos_of_pos Nat.one_pos))
    have h1 : rowWeightPoly 1 = Polynomial.X := by
      simp only [rowWeightPoly, huniv, Finset.sum_singleton, Composition.single_length,
        Composition.single_blocks, List.getLast?_singleton, Option.getD_some]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one]
    rw [h1]
    ring
  | succ k hk ih =>
    rw [rowWeightPoly_succ_eq hk]
    calc
      (1 + Polynomial.X) * rowWeightPoly k + Polynomial.X + 1
          = (1 + Polynomial.X) * (rowWeightPoly k + 1) := by ring
      _ = (1 + Polynomial.X) * (1 + Polynomial.X) ^ k := by rw [ih]
      _ = (1 + Polynomial.X) ^ (k + 1) := by ring

private theorem coeff_rowWeightPoly_le {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (rowWeightPoly m).coeff j ≤ ((1 + Polynomial.X : Polynomial ℕ) ^ m).coeff j := by
  rw [← rowWeightPoly_add_one hm, Polynomial.coeff_add]
  exact Nat.le_add_right _ _

private theorem coeff_mul_le_coeff_mul {p₁ q₁ p₂ q₂ : Polynomial ℕ}
    (h₁ : ∀ j, p₁.coeff j ≤ q₁.coeff j) (h₂ : ∀ j, p₂.coeff j ≤ q₂.coeff j) (j : ℕ) :
    (p₁ * p₂).coeff j ≤ (q₁ * q₂).coeff j := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul (h₁ x.1) (h₂ x.2)

private theorem coeff_prod_le_coeff_prod {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℕ)
    (h : ∀ i ∈ s, ∀ j, (f i).coeff j ≤ (g i).coeff j) (j : ℕ) :
    (∏ i ∈ s, f i).coeff j ≤ (∏ i ∈ s, g i).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_le_coeff_mul (h a (Finset.mem_insert_self a s))
      (fun k ↦ ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) k) j

private theorem sum_monomial_brickTabloidTotalWeight_eq_prod {n : ℕ} (mu : n.Partition) :
    ∑ lam : n.Partition, Polynomial.monomial lam.parts.card (brickTabloidTotalWeight lam mu) =
      ∏ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
        rowWeightPoly ((YoungDiagram.ofPartition mu).rowLens[i]) := by
  symm
  simp only [rowWeightPoly]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (brickTabloidEquivSigma mu), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hprod_mon : ∀ (s : Finset (Fin (YoungDiagram.ofPartition mu).rowLens.length))
      (d c : Fin (YoungDiagram.ofPartition mu).rowLens.length → ℕ),
      ∏ i ∈ s, Polynomial.monomial (d i) (c i) =
        Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
    intro s d c
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Finset.prod_insert ha,
        Polynomial.monomial_mul_monomial]
  have hterm (T : BrickTabloid lam mu) :
      ∏ i : Fin (YoungDiagram.ofPartition mu).rowLens.length,
        Polynomial.monomial (brickTabloidEquivSigma mu ⟨lam, T⟩ i).length
          ((brickTabloidEquivSigma mu ⟨lam, T⟩ i).blocks.getLast?.getD 0) =
        Polynomial.monomial lam.parts.card (brickTabloidWeight T) := by
    rw [hprod_mon]
    refine congr_arg₂ (fun d c ↦ Polynomial.monomial d c) ?_ ?_
    · change ∑ i, (T.rows i).length = lam.parts.card
      exact T.sum_length_rows
    · rw [brickTabloidWeight]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (T.rows i).getLast?.getD 0 = (T.rows i).getLast (T.rowNonempty i)
      rw [List.getLast?_eq_some_getLast (T.rowNonempty i), Option.getD_some]
  simp_rw [hterm]
  rw [brickTabloidTotalWeight, map_sum]

private theorem coeff_one_add_X_pow_nat (n i : ℕ) :
    ((1 + Polynomial.X : Polynomial ℕ) ^ n).coeff i = n.choose i := by
  rw [add_comm 1 Polynomial.X, add_pow]
  simp only [one_pow, mul_one]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      Polynomial.X ^ m * (n.choose m : Polynomial ℕ) =
        Polynomial.monomial m (n.choose m) := fun m _ ↦ by
    rw [mul_comm, show (n.choose m : Polynomial ℕ) = Polynomial.C (n.choose m) from rfl,
      Polynomial.C_mul_X_pow_eq_monomial]
  rw [Finset.sum_congr rfl hterm, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : i < n + 1
  · rw [Finset.sum_eq_single i (fun m _ hm ↦ ite_eq_right hm)
      (fun h ↦ absurd (Finset.mem_range.mpr hi) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦
        hi (by rw [← h]; exact Finset.mem_range.mp hm),
      Nat.choose_eq_zero_of_lt (by omega)]

/-- **Row-weight bound**: for any partition `μ ⊢ n` and any `k : ℕ`, the sum of
`brickTabloidTotalWeight lam mu` over partitions `λ ⊢ n` with `λ.parts.card ≤ k` is at most
`∑ i ∈ Finset.range (k + 1), n.choose i`. -/
theorem sum_brickTabloidTotalWeight_le_sum_choose (n k : ℕ) (mu : n.Partition) :
    ∑ lam : n.Partition with lam.parts.card ≤ k, brickTabloidTotalWeight lam mu ≤
      ∑ i ∈ Finset.range (k + 1), n.choose i := by
  let L := (YoungDiagram.ofPartition mu).rowLens
  have hcoeff_le (i : ℕ) :
      (∑ lam : n.Partition, Polynomial.monomial lam.parts.card
          (brickTabloidTotalWeight lam mu)).coeff i ≤ n.choose i := by
    rw [sum_monomial_brickTabloidTotalWeight_eq_prod]
    calc
      (∏ j : Fin L.length, rowWeightPoly L[j]).coeff i
          ≤ (∏ j : Fin L.length, (1 + Polynomial.X : Polynomial ℕ) ^ L[j]).coeff i :=
        coeff_prod_le_coeff_prod Finset.univ _ _
          (fun j _ ↦ coeff_rowWeightPoly_le
            ((YoungDiagram.ofPartition mu).pos_of_mem_rowLens _ (List.getElem_mem j.isLt))) i
      _ = ((1 + Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin L.length, L[j])).coeff i := by
        rw [Finset.prod_pow_eq_pow_sum]
      _ = ((1 + Polynomial.X : Polynomial ℕ) ^ n).coeff i := by
        have hsum : ∑ j : Fin L.length, L[j] = n := by
          rw [← List.sum_ofFn]
          change (List.ofFn fun j : Fin L.length ↦ L[j.1]).sum = n
          rw [List.ofFn_getElem]
          simp [L]
        rw [hsum]
      _ = n.choose i := coeff_one_add_X_pow_nat n i
  have hlhs :
      ∑ lam : n.Partition with lam.parts.card ≤ k, brickTabloidTotalWeight lam mu =
        ∑ i ∈ Finset.range (k + 1),
          (∑ lam : n.Partition,
            Polynomial.monomial lam.parts.card (brickTabloidTotalWeight lam mu)).coeff i := by
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases hk : lam.parts.card ≤ k
    · have hmem : lam.parts.card ∈ Finset.range (k + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      rw [ite_eq_left hk,
        Finset.sum_eq_single lam.parts.card (fun i _ hi ↦ ite_eq_right hi.symm)
          (fun h ↦ absurd hmem h),
        ite_eq_left rfl]
    · rw [ite_eq_right hk]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun heq ↦ ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
  rw [hlhs]
  exact Finset.sum_le_sum fun i _ ↦ hcoeff_le i

end WeightBound

end Papers.arxiv_1810_00483

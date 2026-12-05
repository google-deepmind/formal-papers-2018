module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mélodie Lapointe, "Number of Orbits of Discrete Interval Exchanges", arXiv:1810.13000
(DMTCS 21(3), #17, 2019; DOI: 10.23638/DMTCS-21-3-17), https://arxiv.org/abs/1810.13000.
Original paper copyright © 2019 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.List.InsertIdx
public import TauCeti.GroupTheory.Perm.Cycle.Notation
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Symmetric Discrete Interval Exchanges: Definitions, Basic Properties, and Edit Operations

This module formalizes Section 2 (, Definition ) of Mélodie
Lapointe, *Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`; DMTCS **21**(3),
2019, #17), using Mathlib's `Composition n`, `Equiv.Perm (Fin n)`, and `TauCeti.orbitCount`.

## Main declarations

- `Composition.dietBlock`: the $i$-th subinterval $B_i$ of `Fin n` (corresponding to
  $\llbracket 1 + \sum_{j < i} \lambda_j, \sum_{j \le i} \lambda_j \rrbracket \subseteq
  \llbracket 1, n \rrbracket$).
- `Composition.transParam`: the $i$-th translation parameter
  $s_i = \sum_{j > i} \lambda_j - \sum_{j < i} \lambda_j$, proved strictly decreasing
  (`transParam_strictAnti`).
- `Composition.dietPerm`: the symmetric discrete interval exchange
  $T_\lambda \in \mathrm{Sym}(\mathrm{Fin}\, n)$ mapping $x \in B_i$ to $x + s_i$, with inverse
  $T_\lambda^{-1} = T_{\lambda^{\mathrm{rev}}}$ (`dietPerm_symm_eq_dietPerm_reverse`) and equal
  orbit count (`orbitCount_dietPerm_reverse`).
- `Composition.IsCircular`: minimality predicate `TauCeti.orbitCount (dietPerm c) = 1`.
- `Composition.dietPerm_comp3542_eq_formPerm`, `Composition.orbitCount_dietPerm_comp3542`: worked
  verification of the paper's example
  $T_{(3,5,4,2)} = (1,12,6,9,3,14,2,13)(4,7,10)(5,8,11)$ with $3$ orbits.
- `Composition.eraseBlock`, `Composition.subBlock`, `Composition.addBlock`,
  `Composition.insertBlock`: part deletion, subtraction, addition, and insertion operations on
  compositions with full API for `blocks`, `length`, `blocksFun`, `sizeUpTo`, and `transParam`.

## Source correspondence

- `number_orbits_diet.tex`:
  - Section , Definition  (lines 112–131):
    `Composition.dietBlock`, `Composition.transParam`, `Composition.transParam_strictAnti`,
    `Composition.dietPerm`, `Composition.dietPerm_symm_eq_dietPerm_reverse`,
    `Composition.orbitCount_dietPerm_reverse`, `Composition.IsCircular`,
    `Composition.dietPerm_comp3542_eq_formPerm`, `Composition.orbitCount_dietPerm_comp3542`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

namespace Papers.arxiv_1810_13000

open Equiv Equiv.Perm

section DietBasics

variable {n : ℕ} (c : Composition n)

/-- The $i$-th subinterval $B_i$ of `Fin n` associated to a composition `c`, corresponding to
$\llbracket 1 + \sum_{j < i} \lambda_j, \sum_{j \le i} \lambda_j \rrbracket$. -/
def dietBlock (i : Fin c.length) : Finset (Fin n) :=
  Finset.univ.image (c.embedding i)

lemma dietBlock_def (i : Fin c.length) :
    (dietBlock c) i = Finset.univ.image (c.embedding i) := rfl

@[simp, grind =]
lemma mem_dietBlock_iff {i : Fin c.length} {x : Fin n} :
    x ∈ (dietBlock c) i ↔ c.index x = i := by
  simp only [dietBlock_def, Finset.mem_image, Finset.mem_univ, true_and]
  change x ∈ Set.range (c.embedding i) ↔ c.index x = i
  rw [c.mem_range_embedding_iff', eq_comm]

lemma mem_dietBlock_iff_le_lt {i : Fin c.length} {x : Fin n} :
    x ∈ (dietBlock c) i ↔ c.sizeUpTo i ≤ x.1 ∧ x.1 < c.sizeUpTo (i.1 + 1) := by
  simp only [dietBlock_def, Finset.mem_image, Finset.mem_univ, true_and]
  change x ∈ Set.range (c.embedding i) ↔ _
  simpa [Nat.succ_eq_add_one] using c.mem_range_embedding_iff

lemma sizeUpTo_add_blocksFun (i : Fin c.length) :
    c.sizeUpTo i + c.blocksFun i = c.sizeUpTo (i.1 + 1) :=
  (c.sizeUpTo_succ' i).symm

/-- The $i$-th translation parameter $s_i = \sum_{j > i} \lambda_j - \sum_{j < i} \lambda_j$ of a
symmetric discrete interval exchange associated to `c : Composition n`. -/
def transParam (i : Fin c.length) : ℤ :=
  (∑ j ∈ Finset.univ.filter (i < ·), (c.blocksFun j : ℤ)) -
    (∑ j ∈ Finset.univ.filter (· < i), (c.blocksFun j : ℤ))

lemma transParam_def (i : Fin c.length) :
    (transParam c) i =
      (∑ j ∈ Finset.univ.filter (i < ·), (c.blocksFun j : ℤ)) -
        (∑ j ∈ Finset.univ.filter (· < i), (c.blocksFun j : ℤ)) := rfl

private lemma sum_filter_lt_val (k : ℕ) (hk : k ≤ c.length) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin c.length ↦ j.1 < k), c.blocksFun j = c.sizeUpTo k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < c.length := hk
    have hsplit : Finset.univ.filter (fun j : Fin c.length ↦ j.1 < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun j : Fin c.length ↦ j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hlt⟩ : Fin c.length) ∉
        Finset.univ.filter (fun j : Fin c.length ↦ j.1 < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih (Nat.le_of_lt hlt), c.sizeUpTo_succ hlt, add_comm]
    rfl

lemma sum_filter_lt_blocksFun (i : Fin c.length) :
    ∑ j ∈ Finset.univ.filter (· < i), c.blocksFun j = c.sizeUpTo i := by
  have h : Finset.univ.filter (· < i) =
      Finset.univ.filter (fun j : Fin c.length ↦ j.1 < i.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h]
  exact sum_filter_lt_val c i.1 i.isLt.le

lemma sum_filter_le_blocksFun (i : Fin c.length) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), c.blocksFun j = c.sizeUpTo (i.1 + 1) := by
  have hle : (Finset.univ.filter (· ≤ i)) =
      Finset.univ.filter (fun j : Fin c.length ↦ j.1 < i.1 + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hle]
  exact sum_filter_lt_val c (i.1 + 1) i.isLt

lemma sum_filter_gt_blocksFun (i : Fin c.length) :
    ∑ j ∈ Finset.univ.filter (i < ·), c.blocksFun j = n - c.sizeUpTo (i.1 + 1) := by
  have hpart : (∑ j ∈ Finset.univ.filter (· ≤ i), c.blocksFun j) +
      (∑ j ∈ Finset.univ.filter (i < ·), c.blocksFun j) = n := by
    have hcomp : Finset.univ.filter (i < ·) =
        Finset.univ.filter (fun j : Fin c.length ↦ ¬ j ≤ i) := by
      ext j
      simp [not_le]
    rw [hcomp, Finset.sum_filter_add_sum_filter_not, c.sum_blocksFun]
  rw [(sum_filter_le_blocksFun c) i] at hpart
  omega

/-- Express `transParam c i` via prefix sums:
$s_i = n - \mathrm{sizeUpTo}(i) - \mathrm{sizeUpTo}(i + 1)$. -/
lemma transParam_eq_sub_sizeUpTo (i : Fin c.length) :
    (transParam c) i = (n : ℤ) - (c.sizeUpTo i : ℤ) - (c.sizeUpTo (i.1 + 1) : ℤ) := by
  rw [transParam_def]
  have hgt : ∑ j ∈ Finset.univ.filter (i < ·), (c.blocksFun j : ℤ) =
      ((n - c.sizeUpTo (i.1 + 1) : ℕ) : ℤ) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℤ) ((sum_filter_gt_blocksFun c) i)
  have hlt : ∑ j ∈ Finset.univ.filter (· < i), (c.blocksFun j : ℤ) =
      ((c.sizeUpTo i : ℕ) : ℤ) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℤ) ((sum_filter_lt_blocksFun c) i)
  have hle : c.sizeUpTo (i.1 + 1) ≤ n := c.sizeUpTo_le (i.1 + 1)
  rw [hgt, hlt, Nat.cast_sub hle]
  omega

/-- Express `transParam c i` via prefix sum and current block length:
$s_i = n - 2 \cdot \mathrm{sizeUpTo}(i) - \lambda_i$. -/
lemma transParam_eq_sub_two_mul_sizeUpTo (i : Fin c.length) :
    (transParam c) i = (n : ℤ) - 2 * (c.sizeUpTo i : ℤ) - (c.blocksFun i : ℤ) := by
  rw [(transParam_eq_sub_sizeUpTo c) i, ← (sizeUpTo_add_blocksFun c) i]
  push_cast
  omega

/-- Adjacent difference of translation parameters:
$s_i - s_{i+1} = \lambda_i + \lambda_{i+1}$. -/
lemma transParam_sub_succ {i : ℕ} (hi : i + 1 < c.length) :
    (transParam c) ⟨i, Nat.lt_of_succ_lt hi⟩ - (transParam c) ⟨i + 1, hi⟩ =
      (c.blocksFun ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ) + (c.blocksFun ⟨i + 1, hi⟩ : ℤ) := by
  rw [(transParam_eq_sub_sizeUpTo c), (transParam_eq_sub_sizeUpTo c)]
  have h1 := (sizeUpTo_add_blocksFun c) ⟨i, Nat.lt_of_succ_lt hi⟩
  have h2 := (sizeUpTo_add_blocksFun c) ⟨i + 1, hi⟩
  dsimp at h1 h2 ⊢
  omega

/-- The translation vector $(s_1, \dots, s_r)$ is strictly decreasing. -/
theorem transParam_strictAnti : StrictAnti (transParam c) := by
  intro i j hij
  rw [(transParam_eq_sub_sizeUpTo c), (transParam_eq_sub_sizeUpTo c)]
  have h1 : c.sizeUpTo i.1 < c.sizeUpTo (i.1 + 1) := c.sizeUpTo_strict_mono i.isLt
  have h2 : c.sizeUpTo (i.1 + 1) ≤ c.sizeUpTo j.1 := c.monotone_sizeUpTo hij
  have h3 : c.sizeUpTo j.1 < c.sizeUpTo (j.1 + 1) := c.sizeUpTo_strict_mono j.isLt
  omega

/-- Reversing the composition negates and reverses the translation vector:
$s^{\mathrm{rev}}_i = - s_{r - 1 - i}$. -/
lemma transParam_reverse (i : Fin c.reverse.length) :
    (transParam c.reverse) i = -(transParam c) (Fin.rev (Fin.cast c.length_reverse i)) := by
  rw [(transParam_eq_sub_sizeUpTo c.reverse), (transParam_eq_sub_sizeUpTo c)]
  have h1 := c.sizeUpTo_reverse i.1
  have h2 := c.sizeUpTo_reverse (i.1 + 1)
  have hlen : c.reverse.length = c.length := c.length_reverse
  have hrev_val : (Fin.rev (Fin.cast hlen i)).1 = c.length - (i.1 + 1) := by
    simp [Fin.val_rev]
  have heq : c.length - (i.1 + 1) + 1 = c.length - i.1 := by
    have hi' : i.1 < c.length := hlen ▸ i.isLt
    omega
  rw [hrev_val, heq, h1, h2]
  have hle1 : c.sizeUpTo (c.length - i.1) ≤ n := c.sizeUpTo_le _
  have hle2 : c.sizeUpTo (c.length - (i.1 + 1)) ≤ n := c.sizeUpTo_le _
  omega

lemma dietPermFun_bounds (x : Fin n) :
    0 ≤ (x : ℤ) + (transParam c) (c.index x) ∧
      ((x : ℤ) + (transParam c) (c.index x)).toNat < n := by
  set i := c.index x
  have hge : c.sizeUpTo i ≤ x.1 := c.sizeUpTo_index_le x
  have hlt : x.1 < c.sizeUpTo (i.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x
  have hle_n : c.sizeUpTo (i.1 + 1) ≤ n := c.sizeUpTo_le (i.1 + 1)
  rw [(transParam_eq_sub_sizeUpTo c) i]
  omega

/-- Underlying map of the symmetric discrete interval exchange $T_\lambda$ on `Fin n`. -/
def dietPermFun (x : Fin n) : Fin n :=
  ⟨((x : ℤ) + (transParam c) (c.index x)).toNat, ((dietPermFun_bounds c) x).2⟩

lemma dietPermFun_val (x : Fin n) :
    (((dietPermFun c) x : ℕ) : ℤ) = (x : ℤ) + (transParam c) (c.index x) := by
  simp only [dietPermFun]
  exact Int.toNat_of_nonneg ((dietPermFun_bounds c) x).1

private lemma dietPermFun_eq_add (x : Fin n) :
    ((dietPermFun c) x : ℕ) =
      (n - c.sizeUpTo ((c.index x).1 + 1)) + (x.1 - c.sizeUpTo (c.index x)) := by
  have hz := (dietPermFun_val c) x
  rw [(transParam_eq_sub_sizeUpTo c)] at hz
  have h1 : c.sizeUpTo (c.index x) ≤ x.1 := c.sizeUpTo_index_le x
  have h2 : c.sizeUpTo ((c.index x).1 + 1) ≤ n := c.sizeUpTo_le _
  omega

private lemma index_dietPermFun (x : Fin n) :
    c.reverse.index ((dietPermFun c) x) =
      Fin.cast c.length_reverse.symm (Fin.rev (c.index x)) := by
  set i := c.index x
  set j : Fin c.reverse.length := Fin.cast c.length_reverse.symm (Fin.rev i)
  rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
  have hval := (dietPermFun_eq_add c) x
  have hrev1 := c.sizeUpTo_reverse j.1
  have hrev2 := c.sizeUpTo_reverse (j.1 + 1)
  have hi_lt : i.1 < c.length := i.isLt
  have hj_val : j.1 = c.length - (i.1 + 1) := by
    simp only [j, Fin.val_cast, Fin.val_rev]
  have hj1 : c.length - j.1 = i.1 + 1 := by omega
  have hj2 : c.length - (j.1 + 1) = i.1 := by omega
  rw [hj1] at hrev1
  rw [hj2] at hrev2
  have hge : c.sizeUpTo i.1 ≤ x.1 := c.sizeUpTo_index_le x
  have hlt : x.1 < c.sizeUpTo (i.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x
  have hbi : c.sizeUpTo i.1 + c.blocksFun i = c.sizeUpTo (i.1 + 1) :=
    (sizeUpTo_add_blocksFun c) i
  have hpos : 0 < c.blocksFun i := c.one_le_blocksFun i
  have hle1 : c.sizeUpTo (i.1 + 1) ≤ n := c.sizeUpTo_le _
  have hle2 : c.sizeUpTo i.1 ≤ n := c.sizeUpTo_le _
  rw [hrev1, hrev2]
  change n - c.sizeUpTo (i.1 + 1) ≤ ((dietPermFun c) x : ℕ) ∧
    ((dietPermFun c) x : ℕ) < n - c.sizeUpTo i.1
  rw [hval]
  dsimp only [i] at hge hlt hbi hle1 hle2 ⊢
  omega

lemma dietPermFun_reverse_left_inv (x : Fin n) :
    (dietPermFun c.reverse) ((dietPermFun c) x) = x := by
  apply Fin.ext
  have hz1 := (dietPermFun_val c) x
  have hz2 := (dietPermFun_val c.reverse) ((dietPermFun c) x)
  have hidx := (index_dietPermFun c) x
  have htr : (transParam c.reverse) (c.reverse.index ((dietPermFun c) x)) =
      -(transParam c) (c.index x) := by
    rw [hidx, (transParam_reverse c)]
    congr 1
    have hfin : Fin.rev (Fin.cast c.length_reverse
        (Fin.cast c.length_reverse.symm (Fin.rev (c.index x)))) = c.index x := by
      ext
      simp
    rw [hfin]
  rw [htr] at hz2
  omega

/-- The **symmetric discrete interval exchange** $T_\lambda \in \mathrm{Sym}(\mathrm{Fin}\, n)$
associated to a composition $\lambda = (\lambda_1, \dots, \lambda_r)$ of $n$:
each element $x \in B_i$ is translated by $s_i = \sum_{j > i} \lambda_j - \sum_{j < i} \lambda_j$.
-/
def dietPerm : Perm (Fin n) where
  toFun := (dietPermFun c)
  invFun := (dietPermFun c.reverse)
  left_inv := (dietPermFun_reverse_left_inv c)
  right_inv x := by
    simpa only [Composition.reverse_reverse] using dietPermFun_reverse_left_inv c.reverse x

lemma dietPerm_apply_eq_fun (x : Fin n) : (dietPerm c) x = (dietPermFun c) x := rfl

/-- Evaluation of $T_\lambda(x)$ as an integer identity
$T_\lambda(x) = x + s_{c.\mathrm{index}(x)}$. -/
@[simp, grind =]
lemma dietPerm_apply_coe (x : Fin n) :
    (((dietPerm c) x : ℕ) : ℤ) = (x : ℤ) + (transParam c) (c.index x) :=
  (dietPermFun_val c) x

/-- Evaluation on the $i$-th block $B_i$: if $x \in B_i$, then $T_\lambda(x) = x + s_i$. -/
lemma dietPerm_apply_of_mem_dietBlock {i : Fin c.length} {x : Fin n}
    (hx : x ∈ (dietBlock c) i) :
    (((dietPerm c) x : ℕ) : ℤ) = (x : ℤ) + (transParam c) i := by
  have hidx : c.index x = i := (mem_dietBlock_iff (c := c)).mp hx
  rw [(dietPerm_apply_coe c), hidx]

/-- Explicit 1-indexed interval exchange formula on $\llbracket 1, n \rrbracket$:
$(T_\lambda(x) + 1) = (x + 1) + s_i$ for $x \in B_i$. -/
lemma dietPerm_apply_add_one {i : Fin c.length} {x : Fin n}
    (hx : x ∈ (dietBlock c) i) :
    (((dietPerm c) x : ℕ) + 1 : ℤ) = ((x : ℕ) + 1 : ℤ) + (transParam c) i := by
  have h := (dietPerm_apply_of_mem_dietBlock c) hx
  omega

/-- The inverse of a symmetric discrete interval exchange
$T_{(\lambda_1, \dots, \lambda_r)}$ is $T_{(\lambda_r, \dots, \lambda_1)}$. -/
@[simp, grind =]
theorem dietPerm_symm_eq_dietPerm_reverse : (dietPerm c)⁻¹ = (dietPerm c.reverse) := by
  ext x
  rfl

/-- $T_\lambda$ and $T_{\lambda^{\mathrm{rev}}}$ have the same number of orbits. -/
theorem orbitCount_dietPerm_reverse :
    TauCeti.orbitCount (dietPerm c.reverse) = TauCeti.orbitCount (dietPerm c) := by
  rw [← (dietPerm_symm_eq_dietPerm_reverse c), Equiv.Perm.orbitCount_inv]

/-- A composition $\lambda$ (or its symmetric discrete interval exchange $T_\lambda$) is
*circular* (or *minimal*) if $T_\lambda$ has exactly one orbit. -/
def IsCircular : Prop :=
  TauCeti.orbitCount (dietPerm c) = 1

lemma isCircular_def : (IsCircular c) = (TauCeti.orbitCount (dietPerm c) = 1) := rfl

lemma isCircular_iff : (IsCircular c) ↔ TauCeti.orbitCount (dietPerm c) = 1 := Iff.rfl

/-- Circularity is preserved under reversing the composition. -/
@[simp, grind =]
lemma isCircular_reverse_iff : (IsCircular c.reverse) ↔ (IsCircular c) := by
  simp only [isCircular_iff, orbitCount_dietPerm_reverse]

/-- On `Fin 1`, the unique composition `[1]` has $T_{(1)} = 1$, which is circular. -/
lemma isCircular_single_one : (IsCircular (Composition.single 1 Nat.one_pos)) := by
  rw [isCircular_iff]
  exact TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ by
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    exact SameCycle.refl _ _

private lemma dietPerm_ones_two_zero : (dietPerm (Composition.ones 2)) 0 = 1 := by
  apply Fin.ext
  have hval := (dietPerm_apply_coe (Composition.ones 2)) 0
  have hidx : (Composition.ones 2).index 0 = ⟨0, by simp⟩ := by
    rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
    simp
  have htp : (transParam (Composition.ones 2)) ⟨0, by simp⟩ = 1 := by
    rw [(transParam_eq_sub_sizeUpTo (Composition.ones 2))]
    simp
  rw [hidx, htp] at hval
  have hv : ((0 : Fin 2) : ℤ) = 0 := rfl
  rw [hv] at hval
  omega

private lemma dietPerm_ones_two_one : (dietPerm (Composition.ones 2)) 1 = 0 := by
  apply Fin.ext
  have hval := (dietPerm_apply_coe (Composition.ones 2)) 1
  have hidx : (Composition.ones 2).index 1 = ⟨1, by simp⟩ := by
    rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
    simp
  have htp : (transParam (Composition.ones 2)) ⟨1, by simp⟩ = -1 := by
    rw [(transParam_eq_sub_sizeUpTo (Composition.ones 2))]
    simp
  rw [hidx, htp] at hval
  have hv : ((1 : Fin 2) : ℤ) = 1 := rfl
  rw [hv] at hval
  omega

/-- On `Fin 2`, the composition `(1, 1)` gives the transposition $(0, 1)$, which is circular. -/
lemma isCircular_ones_two : (IsCircular (Composition.ones 2)) := by
  rw [isCircular_iff]
  exact TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ by
    fin_cases x <;> fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using dietPerm_ones_two_zero⟩
    · exact ⟨1, by simpa using dietPerm_ones_two_one⟩
    · exact ⟨0, rfl⟩

end DietBasics

section Example3542

/-- The composition $(3, 5, 4, 2)$ of $14$ from Section 2. -/
def comp3542 : Composition 14 where
  blocks := [3, 5, 4, 2]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- Translation vector of $(3, 5, 4, 2)$: $(11, 3, -6, -12)$. -/
theorem transParam_comp3542 :
    (fun i : Fin 4 ↦ (transParam comp3542) (Fin.cast (by decide : 4 = comp3542.length) i)) =
      ![11, 3, -6, -12] := by
  ext i
  rw [transParam_eq_sub_sizeUpTo]
  fin_cases i
  · change (14 : ℤ) - (comp3542.sizeUpTo 0 : ℤ) - (comp3542.sizeUpTo 1 : ℤ) = 11
    simp [comp3542, Composition.sizeUpTo]
  · change (14 : ℤ) - (comp3542.sizeUpTo 1 : ℤ) - (comp3542.sizeUpTo 2 : ℤ) = 3
    simp [comp3542, Composition.sizeUpTo]
  · change (14 : ℤ) - (comp3542.sizeUpTo 2 : ℤ) - (comp3542.sizeUpTo 3 : ℤ) = -6
    simp [comp3542, Composition.sizeUpTo]
  · change (14 : ℤ) - (comp3542.sizeUpTo 3 : ℤ) - (comp3542.sizeUpTo 4 : ℤ) = -12
    simp [comp3542, Composition.sizeUpTo]

private lemma comp3542_dietPerm_val (x : Fin 14) :
    ((dietPerm comp3542) x : ℕ) =
      if x.1 < 3 then x.1 + 11
      else if x.1 < 8 then x.1 + 3
      else if x.1 < 12 then x.1 - 6
      else x.1 - 12 := by
  have hz := (dietPerm_apply_coe comp3542) x
  have hb0 : x.1 < 3 → comp3542.index x = ⟨0, by decide⟩ := fun h ↦ by
    rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
    simp [comp3542, Composition.sizeUpTo]; omega
  have hb1 : 3 ≤ x.1 → x.1 < 8 → comp3542.index x = ⟨1, by decide⟩ := fun h1 h2 ↦ by
    rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
    simp [comp3542, Composition.sizeUpTo]; omega
  have hb2 : 8 ≤ x.1 → x.1 < 12 → comp3542.index x = ⟨2, by decide⟩ := fun h1 h2 ↦ by
    rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
    simp [comp3542, Composition.sizeUpTo]; omega
  have hb3 : 12 ≤ x.1 → comp3542.index x = ⟨3, by decide⟩ := fun h1 ↦ by
    rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
    simp [comp3542, Composition.sizeUpTo]; omega
  have ht := transParam_comp3542
  have ht0 : (transParam comp3542) ⟨0, by decide⟩ = 11 := congrFun ht 0
  have ht1 : (transParam comp3542) ⟨1, by decide⟩ = 3 := congrFun ht 1
  have ht2 : (transParam comp3542) ⟨2, by decide⟩ = -6 := congrFun ht 2
  have ht3 : (transParam comp3542) ⟨3, by decide⟩ = -12 := congrFun ht 3
  split_ifs with h1 h2 h3
  · rw [hb0 h1, ht0] at hz; omega
  · rw [hb1 (by omega) h2, ht1] at hz; omega
  · rw [hb2 (by omega) h3, ht2] at hz; omega
  · rw [hb3 (by omega), ht3] at hz; omega

/-- Cycle decomposition of $T_{(3, 5, 4, 2)}$ (1-indexed:
$(1, 12, 6, 9, 3, 14, 2, 13)(4, 7, 10)(5, 8, 11)$, i.e. 0-indexed
$(0, 11, 5, 8, 2, 13, 1, 12)(3, 6, 9)(4, 7, 10)$). -/
theorem dietPerm_comp3542_eq_formPerm :
    (dietPerm comp3542) =
      List.formPerm [0, 11, 5, 8, 2, 13, 1, 12] *
        List.formPerm [3, 6, 9] *
        List.formPerm [4, 7, 10] := by
  ext x
  rw [comp3542_dietPerm_val x]
  fin_cases x <;> decide

/-- $T_{(3, 5, 4, 2)}$ has exactly $3$ orbits. -/
theorem orbitCount_dietPerm_comp3542 :
    TauCeti.orbitCount (dietPerm comp3542) = 3 := by
  have hnot : (dietPerm comp3542).IsCycleNotation
      [[0, 11, 5, 8, 2, 13, 1, 12], [3, 6, 9], [4, 7, 10]] := by
    refine ⟨by decide, by decide, ?_⟩
    rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
      List.prod_singleton, ← mul_assoc, ← dietPerm_comp3542_eq_formPerm]
  have hparts := hnot.parts_partition_eq
  have hcard := Equiv.Perm.orbitCount_eq_card_parts_partition (dietPerm comp3542)
  rw [hparts] at hcard
  simpa using hcard

end Example3542

section CompositionEdits

variable {n : ℕ} (c : Composition n)

private lemma sum_eraseIdx {l : List ℕ} {t : ℕ} (ht : t < l.length) :
    (l.eraseIdx t).sum + l[t] = l.sum := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    cases t with
    | zero => simp [add_comm]
    | succ t =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
      simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih ht
      omega

private lemma sum_set_add {l : List ℕ} {t k : ℕ} (ht : t < l.length) :
    (l.set t (l[t] + k)).sum = l.sum + k := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    cases t with
    | zero => simp; omega
    | succ t =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ, ih ht]
      omega

private lemma sum_set_sub {l : List ℕ} {t k : ℕ} (ht : t < l.length) (hk : k ≤ l[t]) :
    (l.set t (l[t] - k)).sum = l.sum - k := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    cases t with
    | zero =>
      simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero] at hk ⊢
      omega
    | succ t =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
      simp only [List.getElem_cons_succ] at hk
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ, ih ht hk]
      have hle : l[t] ≤ l.sum := List.le_sum_of_mem (List.getElem_mem ht)
      omega

private lemma sum_insertIdx {l : List ℕ} {t k : ℕ} (ht : t ≤ l.length) :
    (l.insertIdx t k).sum = l.sum + k := by
  induction l generalizing t with
  | nil =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp
  | cons a l ih =>
    cases t with
    | zero => simp; omega
    | succ t =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ht
      simp only [List.insertIdx_succ_cons, List.sum_cons, ih ht]
      omega

/-- Delete the $t$-th block from `c : Composition n`, producing a composition of
`n - c.blocksFun t`. -/
def eraseBlock (t : Fin c.length) : Composition (n - c.blocksFun t) where
  blocks := c.blocks.eraseIdx t
  blocks_pos {x} hx := c.blocks_pos (List.mem_of_mem_eraseIdx hx)
  blocks_sum := by
    have hs := sum_eraseIdx t.isLt
    rw [c.blocks_sum] at hs
    change (c.blocks.eraseIdx t).sum = n - c.blocks[t.1]
    omega

@[simp]
lemma eraseBlock_blocks (t : Fin c.length) :
    ((eraseBlock c) t).blocks = c.blocks.eraseIdx t := rfl

@[simp]
lemma eraseBlock_length (t : Fin c.length) :
    ((eraseBlock c) t).length = c.length - 1 := by
  change (c.blocks.eraseIdx t).length = c.blocks.length - 1
  exact List.length_eraseIdx_of_lt t.isLt

lemma eraseBlock_blocksFun_lt (t : Fin c.length) (i : Fin ((eraseBlock c) t).length)
    (hi : i.1 < t.1) :
    ((eraseBlock c) t).blocksFun i = c.blocksFun ⟨i.1, Nat.lt_trans hi t.isLt⟩ := by
  have hi_len : i.1 < (c.blocks.eraseIdx t.1).length := ((eraseBlock_blocks c) t) ▸ i.isLt
  change (c.blocks.eraseIdx t.1)[i.1]'hi_len = c.blocks[i.1]
  exact List.getElem_eraseIdx_of_lt hi_len hi

lemma eraseBlock_blocksFun_ge (t : Fin c.length) (i : Fin ((eraseBlock c) t).length)
    (hi : t.1 ≤ i.1) :
    ((eraseBlock c) t).blocksFun i =
      c.blocksFun ⟨i.1 + 1, by
        have hlen : (c.blocks.eraseIdx t.1).length = c.blocks.length - 1 :=
          List.length_eraseIdx_of_lt t.isLt
        have hi_len : i.1 < (c.blocks.eraseIdx t.1).length := ((eraseBlock_blocks c) t) ▸ i.isLt
        change i.1 + 1 < c.blocks.length
        omega⟩ := by
  have hi_len : i.1 < (c.blocks.eraseIdx t.1).length := ((eraseBlock_blocks c) t) ▸ i.isLt
  have hlen : (c.blocks.eraseIdx t.1).length = c.blocks.length - 1 :=
    List.length_eraseIdx_of_lt t.isLt
  have hi1 : i.1 + 1 < c.blocks.length := by omega
  change (c.blocks.eraseIdx t.1)[i.1]'hi_len = c.blocks[i.1 + 1]'hi1
  exact List.getElem_eraseIdx_of_ge hi_len hi

lemma eraseBlock_sizeUpTo_le (t : Fin c.length) {k : ℕ} (hk : k ≤ t.1) :
    ((eraseBlock c) t).sizeUpTo k = c.sizeUpTo k := by
  simp only [Composition.sizeUpTo, eraseBlock_blocks]
  congr 1
  rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by
    rw [List.length_take]; exact le_min hk (Nat.le_trans hk t.isLt.le))]
  exact List.take_take.trans (by rw [min_eq_left hk])

lemma eraseBlock_sizeUpTo_gt (t : Fin c.length) {k : ℕ} (hk : t.1 ≤ k) :
    ((eraseBlock c) t).sizeUpTo k = c.sizeUpTo (k + 1) - c.blocksFun t := by
  induction k with
  | zero =>
    have ht0 : t.1 = 0 := by omega
    have h0 : c.sizeUpTo 1 = c.blocksFun t := by
      have hpos : 0 < c.length := by omega
      have hs := c.sizeUpTo_succ hpos
      rw [c.sizeUpTo_zero, zero_add] at hs
      have hbf : c.blocks[0] = c.blocksFun t := by
        simp only [Composition.blocksFun, List.get_eq_getElem, ht0]
      rw [hs, hbf, zero_add]
    rw [Composition.sizeUpTo_zero, h0, Nat.sub_self]
  | succ k ih =>
    by_cases hkt : t.1 ≤ k
    · by_cases hkl : k < ((eraseBlock c) t).length
      · have hkl' : k + 1 < c.length := by
          have := (eraseBlock_length c) t; omega
        rw [((eraseBlock c) t).sizeUpTo_succ hkl, ih hkt, c.sizeUpTo_succ hkl']
        have hbf := (eraseBlock_blocksFun_ge c) t ⟨k, hkl⟩ hkt
        have hbt : c.blocksFun t ≤ c.sizeUpTo (k + 1) := by
          have h1 : c.sizeUpTo (t.1 + 1) ≤ c.sizeUpTo (k + 1) :=
            c.monotone_sizeUpTo (by omega)
          have h2 : c.blocksFun t ≤ c.sizeUpTo (t.1 + 1) := by
            rw [← (sizeUpTo_add_blocksFun c) t]; exact Nat.le_add_left _ _
          exact h2.trans h1
        have hget : ((eraseBlock c) t).blocks[k] = c.blocks[k + 1] := hbf
        rw [hget]
        omega
      · have hlen := (eraseBlock_length c) t
        have h1 : ((eraseBlock c) t).length ≤ k + 1 := by omega
        have h2 : c.length ≤ k + 2 := by omega
        rw [((eraseBlock c) t).sizeUpTo_ofLength_le _ h1, c.sizeUpTo_ofLength_le _ h2]
    · have hkt_eq : k + 1 = t.1 := by omega
      have h1 : ((eraseBlock c) t).sizeUpTo (k + 1) = c.sizeUpTo (k + 1) :=
        (eraseBlock_sizeUpTo_le c) t (by omega)
      have h2 : c.sizeUpTo (k + 2) - c.blocksFun t = c.sizeUpTo (k + 1) := by
        have hlt : k + 1 < c.length := by omega
        have hs := c.sizeUpTo_succ hlt
        have hbf : c.blocks[k + 1] = c.blocksFun t := by
          simp only [Composition.blocksFun, List.get_eq_getElem, hkt_eq]
        rw [show k + 2 = k + 1 + 1 from rfl, hs, hbf]
        omega
      rw [h1, h2]

lemma transParam_eraseBlock_lt (t : Fin c.length) (i : Fin ((eraseBlock c) t).length)
    (hi : i.1 < t.1) :
    (transParam (eraseBlock c t)) i =
      (transParam c) ⟨i.1, Nat.lt_trans hi t.isLt⟩ - (c.blocksFun t : ℤ) := by
  rw [(transParam_eq_sub_sizeUpTo (eraseBlock c t)), (transParam_eq_sub_sizeUpTo c)]
  rw [(eraseBlock_sizeUpTo_le c) t hi.le, (eraseBlock_sizeUpTo_le c) t (by omega)]
  have hbt : c.blocksFun t ≤ n := c.blocksFun_le t
  rw [Nat.cast_sub hbt]
  dsimp
  omega

lemma transParam_eraseBlock_ge (t : Fin c.length) (i : Fin ((eraseBlock c) t).length)
    (hi : t.1 ≤ i.1) :
    (transParam (eraseBlock c t)) i =
      (transParam c) ⟨i.1 + 1, by
        have hlen := (eraseBlock_length c) t
        omega⟩ + (c.blocksFun t : ℤ) := by
  rw [(transParam_eq_sub_sizeUpTo (eraseBlock c t)), (transParam_eq_sub_sizeUpTo c)]
  rw [(eraseBlock_sizeUpTo_gt c) t hi, (eraseBlock_sizeUpTo_gt c) t (by omega)]
  have hbt : c.blocksFun t ≤ n := c.blocksFun_le t
  have h1 : c.sizeUpTo (t.1 + 1) ≤ c.sizeUpTo (i.1 + 1) := c.monotone_sizeUpTo (by omega)
  have h2 : c.blocksFun t ≤ c.sizeUpTo (t.1 + 1) := by
    rw [← (sizeUpTo_add_blocksFun c) t]; exact Nat.le_add_left _ _
  have hle1 : c.blocksFun t ≤ c.sizeUpTo (i.1 + 1) := h2.trans h1
  have hle2 : c.blocksFun t ≤ c.sizeUpTo (i.1 + 1 + 1) :=
    hle1.trans (c.monotone_sizeUpTo (by omega))
  rw [Nat.cast_sub hbt, Nat.cast_sub hle1, Nat.cast_sub hle2]
  dsimp
  omega

/-- Subtract `k < c.blocksFun t` from the $t$-th block of `c`. -/
def subBlock (t : Fin c.length) (k : ℕ) (hk : k < c.blocksFun t) : Composition (n - k) where
  blocks := c.blocks.set t (c.blocksFun t - k)
  blocks_pos {x} hx := by
    rcases List.mem_or_eq_of_mem_set hx with hx' | rfl
    · exact c.blocks_pos hx'
    · omega
  blocks_sum := by
    have hle : k ≤ c.blocks[t.1] := hk.le
    rw [show c.blocksFun t = c.blocks[t.1] from rfl, sum_set_sub t.isLt hle, c.blocks_sum]

@[simp]
lemma subBlock_blocks (t : Fin c.length) (k : ℕ) (hk : k < c.blocksFun t) :
    ((subBlock c) t k hk).blocks = c.blocks.set t (c.blocksFun t - k) := rfl

@[simp]
lemma subBlock_length (t : Fin c.length) (k : ℕ) (hk : k < c.blocksFun t) :
    ((subBlock c) t k hk).length = c.length := by
  change (c.blocks.set t.1 (c.blocksFun t - k)).length = c.blocks.length
  exact List.length_set

/-- Add `k` to the $t$-th block of `c : Composition n`, yielding `Composition (n + k)`. -/
def addBlock (t : Fin c.length) (k : ℕ) : Composition (n + k) where
  blocks := c.blocks.set t (c.blocksFun t + k)
  blocks_pos {x} hx := by
    rcases List.mem_or_eq_of_mem_set hx with hx' | rfl
    · exact c.blocks_pos hx'
    · have := c.one_le_blocksFun t; omega
  blocks_sum := by
    rw [show c.blocksFun t = c.blocks[t.1] from rfl, sum_set_add t.isLt, c.blocks_sum]

@[simp]
lemma addBlock_blocks (t : Fin c.length) (k : ℕ) :
    ((addBlock c) t k).blocks = c.blocks.set t (c.blocksFun t + k) := rfl

@[simp]
lemma addBlock_length (t : Fin c.length) (k : ℕ) :
    ((addBlock c) t k).length = c.length := by
  change (c.blocks.set t.1 (c.blocksFun t + k)).length = c.blocks.length
  exact List.length_set

lemma addBlock_blocksFun_eq (t : Fin c.length) (k : ℕ) (i : Fin ((addBlock c) t k).length) :
    ((addBlock c) t k).blocksFun i =
      if i.1 = t.1 then c.blocksFun t + k
      else c.blocksFun ⟨i.1, ((addBlock_length c) t k) ▸ i.isLt⟩ := by
  have hi : i.1 < c.length := ((addBlock_length c) t k) ▸ i.isLt
  have hi' : i.1 < (c.blocks.set t.1 (c.blocksFun t + k)).length := by
    rw [List.length_set]; exact hi
  change (c.blocks.set t.1 (c.blocksFun t + k))[i.1]'hi' = _
  rw [List.getElem_set]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

lemma addBlock_sizeUpTo_le (t : Fin c.length) (k : ℕ) {m : ℕ} (hm : m ≤ t.1) :
    ((addBlock c) t k).sizeUpTo m = c.sizeUpTo m := by
  simp only [Composition.sizeUpTo, addBlock_blocks]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set]
  · intro j hj₁ hj₂
    simp only [List.getElem_take]
    have hj_take : j < min m c.blocks.length := by
      simpa only [List.length_take] using hj₂
    have hjt : t.1 ≠ j := by
      have hm1 : j < m := lt_of_lt_of_le hj_take (min_le_left _ _)
      omega
    have hjl : j < (c.blocks.set t.1 (c.blocksFun t + k)).length := by
      rw [List.length_set]
      exact lt_of_lt_of_le hj_take (min_le_right _ _)
    rw [List.getElem_set]
    simp [hjt]

lemma addBlock_sizeUpTo_gt (t : Fin c.length) (k : ℕ) {m : ℕ} (hm : t.1 < m) :
    ((addBlock c) t k).sizeUpTo m = c.sizeUpTo m + k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases htm : t.1 < m
    · by_cases hml : m < c.length
      · have hml' : m < ((addBlock c) t k).length := ((addBlock_length c) t k).symm ▸ hml
        rw [((addBlock c) t k).sizeUpTo_succ hml', c.sizeUpTo_succ hml, ih htm]
        have hbf : ((addBlock c) t k).blocksFun ⟨m, hml'⟩ = c.blocksFun ⟨m, hml⟩ := by
          rw [(addBlock_blocksFun_eq c) t k ⟨m, hml'⟩]
          have hne : m ≠ t.1 := by omega
          simp [hne]
        have heq : ((addBlock c) t k).blocks[m] = c.blocks[m] := hbf
        rw [heq]
        omega
      · have h1 : ((addBlock c) t k).length ≤ m + 1 := by rw [(addBlock_length c)]; omega
        have h2 : c.length ≤ m + 1 := by omega
        rw [((addBlock c) t k).sizeUpTo_ofLength_le _ h1, c.sizeUpTo_ofLength_le _ h2]
    · have hmt : m = t.1 := by omega
      subst hmt
      have hml' : t.1 < ((addBlock c) t k).length := ((addBlock_length c) t k).symm ▸ t.isLt
      rw [((addBlock c) t k).sizeUpTo_succ hml', c.sizeUpTo_succ t.isLt,
        (addBlock_sizeUpTo_le c) t k le_rfl]
      have hbf : ((addBlock c) t k).blocksFun ⟨t.1, hml'⟩ = c.blocksFun t + k := by
        rw [(addBlock_blocksFun_eq c) t k ⟨t.1, hml'⟩]
        simp
      have heq : ((addBlock c) t k).blocks[t.1] = c.blocks[t.1] + k := hbf
      rw [heq]
      omega

lemma transParam_addBlock (t : Fin c.length) (k : ℕ) (i : Fin ((addBlock c) t k).length) :
    (transParam (addBlock c t k)) i =
      if i.1 < t.1 then (transParam c) ⟨i.1, ((addBlock_length c) t k) ▸ i.isLt⟩ + k
      else if i.1 = t.1 then (transParam c) t
      else (transParam c) ⟨i.1, ((addBlock_length c) t k) ▸ i.isLt⟩ - k := by
  have hi : i.1 < c.length := ((addBlock_length c) t k) ▸ i.isLt
  rw [(transParam_eq_sub_sizeUpTo (addBlock c t k))]
  split_ifs with hlt heq
  · rw [(addBlock_sizeUpTo_le c) t k hlt.le, (addBlock_sizeUpTo_le c) t k (by omega),
      (transParam_eq_sub_sizeUpTo c)]
    dsimp; omega
  · have hsz1 : ((addBlock c) t k).sizeUpTo i.1 = c.sizeUpTo t.1 := by
      rw [heq, (addBlock_sizeUpTo_le c) t k le_rfl]
    have hsz2 : ((addBlock c) t k).sizeUpTo (i.1 + 1) = c.sizeUpTo (t.1 + 1) + k := by
      rw [heq, (addBlock_sizeUpTo_gt c) t k (Nat.lt_succ_self _)]
    rw [hsz1, hsz2, (transParam_eq_sub_sizeUpTo c)]
    omega
  · have hgt : t.1 < i.1 := by omega
    rw [(addBlock_sizeUpTo_gt c) t k hgt, (addBlock_sizeUpTo_gt c) t k (by omega),
      (transParam_eq_sub_sizeUpTo c)]
    dsimp; omega

/-- Insert a positive block `k > 0` at index `t : Fin (c.length + 1)` into `c : Composition n`. -/
def insertBlock (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) : Composition (n + k) where
  blocks := c.blocks.insertIdx t k
  blocks_pos {x} hx := by
    rcases List.eq_or_mem_of_mem_insertIdx hx with rfl | hx'
    · exact hk
    · exact c.blocks_pos hx'
  blocks_sum := by
    rw [sum_insertIdx (Nat.le_of_lt_succ t.isLt), c.blocks_sum]

@[simp]
lemma insertBlock_blocks (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) :
    ((insertBlock c) t k hk).blocks = c.blocks.insertIdx t k := rfl

@[simp]
lemma insertBlock_length (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) :
    ((insertBlock c) t k hk).length = c.length + 1 := by
  change (c.blocks.insertIdx t.1 k).length = c.blocks.length + 1
  exact List.length_insertIdx_of_le_length (Nat.le_of_lt_succ t.isLt) k

lemma insertBlock_blocksFun_self (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) :
    ((insertBlock c) t k hk).blocksFun
      ⟨t.1, by rw [(insertBlock_length c)]; exact t.isLt⟩ = k := by
  have hlt : t.1 < (c.blocks.insertIdx t.1 k).length := by
    rw [List.length_insertIdx_of_le_length (Nat.le_of_lt_succ t.isLt)]
    exact t.isLt
  change (c.blocks.insertIdx t.1 k)[t.1]'hlt = k
  exact List.getElem_insertIdx_self hlt

lemma insertBlock_blocksFun_lt (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k)
    (i : Fin ((insertBlock c) t k hk).length) (hi : i.1 < t.1) :
    ((insertBlock c) t k hk).blocksFun i =
      c.blocksFun ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ t.isLt)⟩ := by
  have hi_len : i.1 < (c.blocks.insertIdx t.1 k).length := ((insertBlock_blocks c) t k hk) ▸ i.isLt
  have hi_c : i.1 < c.blocks.length := Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ t.isLt)
  change (c.blocks.insertIdx t.1 k)[i.1]'hi_len = c.blocks[i.1]'hi_c
  exact List.getElem_insertIdx_of_lt hi hi_len

lemma insertBlock_blocksFun_gt (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k)
    (i : Fin ((insertBlock c) t k hk).length) (hi : t.1 < i.1) :
    ((insertBlock c) t k hk).blocksFun i =
      c.blocksFun ⟨i.1 - 1, by
        have hlen : (c.blocks.insertIdx t.1 k).length = c.blocks.length + 1 :=
          List.length_insertIdx_of_le_length (Nat.le_of_lt_succ t.isLt) k
        have hi_len : i.1 < (c.blocks.insertIdx t.1 k).length :=
          ((insertBlock_blocks c) t k hk) ▸ i.isLt
        change i.1 - 1 < c.blocks.length
        omega⟩ := by
  have hlen : (c.blocks.insertIdx t.1 k).length = c.blocks.length + 1 :=
    List.length_insertIdx_of_le_length (Nat.le_of_lt_succ t.isLt) k
  have hi_len : i.1 < (c.blocks.insertIdx t.1 k).length := ((insertBlock_blocks c) t k hk) ▸ i.isLt
  have hi_c : i.1 - 1 < c.blocks.length := by omega
  change (c.blocks.insertIdx t.1 k)[i.1]'hi_len = c.blocks[i.1 - 1]'hi_c
  exact List.getElem_insertIdx_of_gt hi hi_len

lemma insertBlock_eraseBlock_self (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) :
    ((eraseBlock (insertBlock c t k hk))
      ⟨t.1, by rw [(insertBlock_length c)]; exact t.isLt⟩).blocks = c.blocks := by
  simp only [eraseBlock_blocks, insertBlock_blocks]
  exact List.eraseIdx_insertIdx_self k

lemma eraseBlock_insertBlock_self (t : Fin c.length) :
    (insertBlock ((eraseBlock c) t) ⟨t.1, by rw [(eraseBlock_length c)]; omega⟩ (c.blocksFun t)
      (c.one_le_blocksFun t)).blocks = c.blocks := by
  simp only [insertBlock_blocks, eraseBlock_blocks]
  exact List.insertIdx_eraseIdx_getElem t.isLt

lemma insertBlock_sizeUpTo_le (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k)
    {m : ℕ} (hm : m ≤ t.1) :
    ((insertBlock c) t k hk).sizeUpTo m = c.sizeUpTo m := by
  simp only [Composition.sizeUpTo, insertBlock_blocks]
  congr 1
  apply List.ext_getElem
  · have hl1 : (c.blocks.insertIdx t.1 k).length = c.length + 1 :=
      List.length_insertIdx_of_le_length (Nat.le_of_lt_succ t.isLt) k
    have hm' : m ≤ c.length := hm.trans (Nat.le_of_lt_succ t.isLt)
    simp only [List.length_take, hl1, c.blocks_length]
    omega
  · intro j hj₁ hj₂
    simp only [List.getElem_take]
    have hj_take : j < min m c.blocks.length := by
      simpa only [List.length_take] using hj₂
    have hjt : j < t.1 := lt_of_lt_of_le hj_take (le_trans (min_le_left _ _) hm)
    have hj_len : j < (c.blocks.insertIdx t.1 k).length := by
      rw [List.length_insertIdx_of_le_length (Nat.le_of_lt_succ t.isLt) k]
      have hjc : j < c.blocks.length := lt_of_lt_of_le hj_take (min_le_right _ _)
      omega
    exact List.getElem_insertIdx_of_lt hjt hj_len

lemma insertBlock_sizeUpTo_gt (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k)
    {m : ℕ} (hm : t.1 < m) :
    ((insertBlock c) t k hk).sizeUpTo m = c.sizeUpTo (m - 1) + k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases htm : t.1 < m
    · by_cases hml : m - 1 < c.length
      · have hml' : m < ((insertBlock c) t k hk).length := by
          rw [(insertBlock_length c)]; omega
        rw [((insertBlock c) t k hk).sizeUpTo_succ hml', ih htm, Nat.succ_sub_one]
        have hbf := (insertBlock_blocksFun_gt c) t k hk ⟨m, hml'⟩ htm
        have heq : ((insertBlock c) t k hk).blocks[m] = c.blocks[m - 1] := hbf
        rw [heq]
        have hs : c.sizeUpTo m = c.sizeUpTo (m - 1) + c.blocks[m - 1] := by
          have := c.sizeUpTo_succ hml
          rwa [show m - 1 + 1 = m from by omega] at this
        omega
      · have h1 : ((insertBlock c) t k hk).length ≤ m + 1 := by
          rw [(insertBlock_length c)]; omega
        have h2 : c.length ≤ m := by omega
        rw [((insertBlock c) t k hk).sizeUpTo_ofLength_le _ h1, Nat.succ_sub_one,
          c.sizeUpTo_ofLength_le _ h2]
    · have hmt : m = t.1 := by omega
      subst hmt
      have htl : t.1 < ((insertBlock c) t k hk).length := by
        rw [(insertBlock_length c)]; exact t.isLt
      rw [((insertBlock c) t k hk).sizeUpTo_succ htl, (insertBlock_sizeUpTo_le c) t k hk le_rfl]
      have hbf := (insertBlock_blocksFun_self c) t k hk
      have heq : ((insertBlock c) t k hk).blocks[t.1] = k := hbf
      rw [heq, Nat.add_sub_cancel]

/-- The $(t+1)$-th translation parameter of inserting $k$ at position $t$ equals
$\delta_t = n - 2 \sum_{j < t} \lambda_j$ (`line 531`). -/
lemma transParam_insertBlock_self (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) :
    (transParam (insertBlock c t k hk)) ⟨t.1, by rw [(insertBlock_length c)]; exact t.isLt⟩ =
      (n : ℤ) - 2 * (c.sizeUpTo t.1 : ℤ) := by
  rw [(transParam_eq_sub_two_mul_sizeUpTo (insertBlock c t k hk))]
  rw [(insertBlock_sizeUpTo_le c) t k hk le_rfl, (insertBlock_blocksFun_self c)]
  push_cast
  omega

end CompositionEdits

end Papers.arxiv_1810_13000

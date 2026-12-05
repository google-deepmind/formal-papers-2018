module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LabeledTree.RootedForestPrufer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uprooted Trees, Takács's Forest Formula, and Surface Inversions

This module formalizes the tree- and forest-theoretic objects and identities used in Section 3 of
Dochtermann and King's paper (`arXiv:1806.04289v4`):

1. **Takács's forest formula and Abel identity**: the recursive function `F(n, s) = s * n^(n-s-1)`
   counting labeled forests on `n` vertices with `s` trees having `s` specified vertices in distinct
   trees, its recursion `F(n, s) = ∑_{j=0}^{n-s} C(n - s, j) F(n - 1, s + j - 1)`, its closed form
   `s * n ^ (n - s - 1)`, the exact bijection with `SimpleGraph.IsRootedForest` on a finite vertex
   type `V` with fixed root set `R` of size `s`, and the root-degree identity
   `n ^ n = ∑_{s=1}^n C(n + 1, s + 1) * F(n, s)`.
2. **Uprooted trees on `Fin n`**: rooted trees `(T, r)` on `Fin n` in which the root `r` is
   strictly larger than all of its immediate descendants (neighbors of `r`), proved to have
   cardinality `(n - 1) ^ (n - 1)` for `n ≥ 1`, decomposed by root degree `s` (Proposition 3.6).
3. **Surface inversions**: for a rooted tree `(T, r)` on `Fin n`, a *surface inversion* is a pair
   `(α, β)` of non-root vertices such that `β` is a descendant of `α` (equivalently `α` lies on the
   unique path from `β` to `r`) and `α > β`.

## Main declarations

- `takacsForestCount`, `takacsForestCount_cast_rat`, `takacsForestCount_rec`,
  `sum_choose_mul_takacsForestCount`: Takács's forest count `F(n, s) = s * n^(n - s - 1)`, its
  recursion, its rational closed form, and the identity
  `n ^ n = ∑_{s=1}^n C(n + 1, s + 1) * F(n, s)`.
- `natCard_rootedForest_fixedRoots`: exact enumeration of rooted forests on `V` with a fixed
  nonempty root set `R` of size `s`.
- `IsUprootedTree`, `natCard_uprootedTrees_rootDegree`, `natCard_uprootedTrees`: uprooted trees on
  `Fin n`, their count by root degree `C(n, s + 1) * F(n - 1, s)`, and their total count
  `(n - 1) ^ (n - 1)` for `n ≥ 1` (Proposition 3.6).
- `IsTreeDescendant`, `IsSurfaceInversion`, `surfaceInversionCount`,
  `surfaceInversionCount_eq_natCard`: descendant relation and surface inversion count of a rooted
  tree on a linearly ordered vertex type.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.2, Proposition 3.6 (enumeration of uprooted trees by root degree and total
    `(n - 1)^{n - 1}`): `IsUprootedTree`, `natCard_uprootedTrees_rootDegree`,
    `natCard_uprootedTrees`, `takacsForestCount_rec`, `takacsForestCount_cast_rat`,
    `natCard_rootedForest_fixedRoots`, `sum_choose_mul_takacsForestCount`.
  - Section 3.3, Definition 3.11 (surface inversions on uprooted trees):
    `IsTreeDescendant`, `IsSurfaceInversion`, `surfaceInversionCount`.
-/

public section

namespace Papers.arxiv_1806_04289

open SimpleGraph

/-! ### 1. Takács's Forest Count and Abel Identity -/

section TakacsForest

/-- Closed-form Takács forest count `F(n, s)`: `1` when `s = n ≥ 1`, `0` when `s = 0` or `s > n`,
and `s * n ^ (n - s - 1)` when `1 ≤ s < n`. This agrees with the rational formula
`s * n ^ (n - s - 1 : ℤ)` for all `1 ≤ s ≤ n` (including `s = n`, where `n * n⁻¹ = 1`). -/
@[expose] def takacsForestCount (n s : ℕ) : ℕ :=
  if s = 0 then 0
  else if s < n then s * n ^ (n - s - 1)
  else if s = n then 1
  else 0

/-- Definitional unfolding of `takacsForestCount`. -/
lemma takacsForestCount_def (n s : ℕ) :
    takacsForestCount n s =
      if s = 0 then 0
      else if s < n then s * n ^ (n - s - 1)
      else if s = n then 1
      else 0 := by rfl

@[simp]
lemma takacsForestCount_zero (n : ℕ) : takacsForestCount n 0 = 0 := by
  simp [takacsForestCount_def]

@[simp]
lemma takacsForestCount_self {n : ℕ} (hn : 1 ≤ n) : takacsForestCount n n = 1 := by
  have hne : n ≠ 0 := by omega
  simp [takacsForestCount_def, hne]

/-- Closed-form evaluation of `takacsForestCount` in the range `1 ≤ s < n`. -/
lemma takacsForestCount_of_lt {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    takacsForestCount n s = s * n ^ (n - s - 1) := by
  have hne : s ≠ 0 := by omega
  simp [takacsForestCount_def, hne, hsn]

/-- Vanishing of `takacsForestCount` when `n < s`. -/
lemma takacsForestCount_of_gt {n s : ℕ} (hns : n < s) : takacsForestCount n s = 0 := by
  have hne : s ≠ 0 := by omega
  have hnotlt : ¬ s < n := by omega
  have hnes : s ≠ n := by omega
  simp [takacsForestCount_def, hne, hnotlt, hnes]

/-- Rational closed form: for `1 ≤ s ≤ n`, `(takacsForestCount n s : ℚ) =
s * (n : ℚ) ^ (n - s - 1 : ℤ)`, matching `F(n, s) = s n^{n - s - 1}` uniformly across
`1 ≤ s ≤ n`. -/
theorem takacsForestCount_cast_rat {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (takacsForestCount n s : ℚ) = (s : ℚ) * (n : ℚ) ^ ((n : ℤ) - (s : ℤ) - 1) := by
  by_cases hlt : s < n
  · rw [takacsForestCount_of_lt hs hlt]
    have hexp : ((n : ℤ) - (s : ℤ) - 1) = ((n - s - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    push_cast
    rfl
  · have heq : s = n := by omega
    subst heq
    rw [takacsForestCount_self hs]
    have hne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (s : ℤ) - (s : ℤ) - 1 = -1 := by omega
    rw [hexp, zpow_neg_one, mul_inv_cancel₀ hne, Nat.cast_one]

/-- Natural-number identity `n * takacsForestCount n s = s * n ^ (n - s)` for `1 ≤ s ≤ n`. -/
theorem mul_takacsForestCount {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    n * takacsForestCount n s = s * n ^ (n - s) := by
  by_cases hlt : s < n
  · rw [takacsForestCount_of_lt hs hlt]
    have hexp : n - s = (n - s - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ]
    ring
  · have heq : s = n := by omega
    subst heq
    rw [takacsForestCount_self hs, Nat.sub_self, pow_zero, mul_one]

/-- Takács forest-count recursion: for `n ≥ 2` and `1 ≤ s ≤ n`,
`F(n, s) = ∑_{j=0}^{n-s} C(n - s, j) F(n - 1, s + j - 1)`. -/
theorem takacsForestCount_rec {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n) :
    takacsForestCount n s =
      ∑ j ∈ Finset.range (n - s + 1),
        (n - s).choose j * takacsForestCount (n - 1) (s + j - 1) := by
  by_cases heq : s = n
  · subst heq
    rw [Nat.sub_self, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, one_mul,
      add_zero, takacsForestCount_self (by omega), takacsForestCount_self (by omega)]
  · have hlt : s < n := by omega
    set m := n - s with hm_def
    have hm1 : 1 ≤ m := by omega
    have hn1_pos : 0 < n - 1 := by omega
    refine Nat.eq_of_mul_eq_mul_left hn1_pos ?_
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (n - 1) * (m.choose j * takacsForestCount (n - 1) (s + j - 1)) =
          m.choose j * (s + j - 1) * (n - 1) ^ (m - j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases h0 : s + j - 1 = 0
      · rw [h0, takacsForestCount_zero]
        ring
      · have h1 : 1 ≤ s + j - 1 := by omega
        have h2 : s + j - 1 ≤ n - 1 := by omega
        have hsub : (n - 1) - (s + j - 1) = m - j := by omega
        calc
          (n - 1) * (m.choose j * takacsForestCount (n - 1) (s + j - 1))
              = m.choose j * ((n - 1) * takacsForestCount (n - 1) (s + j - 1)) := by ring
          _ = m.choose j * ((s + j - 1) * (n - 1) ^ ((n - 1) - (s + j - 1))) := by
              rw [mul_takacsForestCount h1 h2]
          _ = m.choose j * (s + j - 1) * (n - 1) ^ (m - j) := by rw [hsub]; ring
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        ∑ j ∈ Finset.range (m + 1), m.choose j * (s + j - 1) * (n - 1) ^ (m - j) =
          (s - 1) * (∑ j ∈ Finset.range (m + 1), m.choose j * (n - 1) ^ (m - j)) +
            ∑ j ∈ Finset.range (m + 1), m.choose j * j * (n - 1) ^ (m - j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsj : s + j - 1 = (s - 1) + j := by omega
      rw [hsj]
      ring
    rw [hsplit]
    have hbin1 :
        ∑ j ∈ Finset.range (m + 1), m.choose j * (n - 1) ^ (m - j) = n ^ m := by
      have h := add_pow (1 : ℕ) (n - 1) m
      rw [show 1 + (n - 1) = n by omega] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, one_mul, Nat.cast_id, mul_comm]
    have hbin2 :
        ∑ j ∈ Finset.range (m + 1), m.choose j * j * (n - 1) ^ (m - j) = m * n ^ (m - 1) := by
      rw [Finset.sum_range_succ']
      simp only [mul_zero, zero_mul, add_zero]
      have hshift :
          ∑ k ∈ Finset.range m, m.choose (k + 1) * (k + 1) * (n - 1) ^ (m - (k + 1)) =
            m * ∑ k ∈ Finset.range m, (m - 1).choose k * (n - 1) ^ ((m - 1) - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hch : m.choose (k + 1) * (k + 1) = m * (m - 1).choose k := by
          have hm_eq : m = (m - 1) + 1 := by omega
          have h3 := Nat.add_one_mul_choose_eq (m - 1) k
          rw [← hm_eq] at h3
          linarith
        have hexp : m - (k + 1) = (m - 1) - k := by omega
        rw [hch, hexp, mul_assoc]
      rw [hshift]
      have hsum :
          ∑ k ∈ Finset.range m, (m - 1).choose k * (n - 1) ^ ((m - 1) - k) = n ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have h := add_pow (1 : ℕ) (n - 1) (m - 1)
        rw [show 1 + (n - 1) = n by omega] at h
        rw [h]
        have hr : Finset.range m = Finset.range ((m - 1) + 1) := by rw [← hm_eq]
        rw [hr]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_pow, one_mul, Nat.cast_id, mul_comm]
      rw [hsum]
    rw [hbin1, hbin2, takacsForestCount_of_lt hs hlt]
    have hpow : n ^ m = n * n ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, mul_comm]
    rw [hpow]
    have hms : (s - 1) * n + m = (n - 1) * s := by
      have hm_eq : m = n - s := hm_def
      zify [hs, hlt.le, show 1 ≤ n by omega, show s ≤ n by omega]
      rw [hm_eq, Nat.cast_sub hlt.le]
      ring
    calc
      (n - 1) * (s * n ^ (m - 1)) = ((n - 1) * s) * n ^ (m - 1) := by ring
      _ = ((s - 1) * n + m) * n ^ (m - 1) := by rw [hms]
      _ = (s - 1) * (n * n ^ (m - 1)) + m * n ^ (m - 1) := by ring

/-- Chauve–Dulucq–Guibert root-degree identity: for every `n ≥ 1`,
`∑_{s = 1}^n C(n + 1, s + 1) * takacsForestCount n s = n ^ n`. -/
theorem sum_choose_mul_takacsForestCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ Finset.Icc 1 n, (n + 1).choose (s + 1) * takacsForestCount n s = n ^ n := by
  have hn_pos : 0 < n := by omega
  refine Nat.eq_of_mul_eq_mul_left hn_pos ?_
  refine Nat.eq_of_mul_eq_mul_left hn_pos ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 :
      ∑ s ∈ Finset.Icc 1 n, n * (n * ((n + 1).choose (s + 1) * takacsForestCount n s)) =
        ∑ s ∈ Finset.range (n + 1), (n + 1).choose (s + 1) * s * n ^ (n + 1 - s) := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsn : s ≤ n := (Finset.mem_Icc.mp hs).2
    have hexp : n + 1 - s = (n - s) + 1 := by omega
    calc
      n * (n * ((n + 1).choose (s + 1) * takacsForestCount n s))
          = n * ((n + 1).choose (s + 1) * (n * takacsForestCount n s)) := by ring
      _ = n * ((n + 1).choose (s + 1) * (s * n ^ (n - s))) := by
          rw [mul_takacsForestCount hs1 hsn]
      _ = (n + 1).choose (s + 1) * s * (n ^ (n - s) * n) := by ring
      _ = (n + 1).choose (s + 1) * s * n ^ (n + 1 - s) := by rw [hexp, pow_succ]
  rw [h1]
  set B := ∑ s ∈ Finset.range (n + 1), (n + 1).choose (s + 1) * n ^ (n + 1 - s)
  have hLHS_add_B :
      (∑ s ∈ Finset.range (n + 1), (n + 1).choose (s + 1) * s * n ^ (n + 1 - s)) + B =
        n * (n + 1) ^ (n + 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ s ∈ Finset.range (n + 1),
        (n + 1).choose (s + 1) * s * n ^ (n + 1 - s) +
            (n + 1).choose (s + 1) * n ^ (n + 1 - s) =
          n * (n + 1) * (n.choose s * n ^ (n - s)) := by
      intro s hs
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hch : (n + 1).choose (s + 1) * (s + 1) = (n + 1) * n.choose s := by
        have := Nat.add_one_mul_choose_eq n s
        linarith
      have hexp : n + 1 - s = (n - s) + 1 := by omega
      calc
        (n + 1).choose (s + 1) * s * n ^ (n + 1 - s) +
            (n + 1).choose (s + 1) * n ^ (n + 1 - s)
            = ((n + 1).choose (s + 1) * (s + 1)) * n ^ (n + 1 - s) := by ring
        _ = ((n + 1) * n.choose s) * (n ^ (n - s) * n) := by rw [hch, hexp, pow_succ]
        _ = n * (n + 1) * (n.choose s * n ^ (n - s)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ s ∈ Finset.range (n + 1), n.choose s * n ^ (n - s) = (n + 1) ^ n := by
      have h := add_pow (1 : ℕ) n n
      rw [show 1 + n = n + 1 by omega] at h
      rw [h]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [one_pow, one_mul, Nat.cast_id, mul_comm]
    rw [hbin, pow_succ]
    ring
  have hB_add : B + n * n ^ (n + 1) = n * (n + 1) ^ (n + 1) := by
    have hbin := add_pow (1 : ℕ) n (n + 1)
    rw [show 1 + n = n + 1 by omega] at hbin
    rw [Finset.sum_range_succ'] at hbin
    simp only [Nat.cast_id, one_pow, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one] at hbin
    have hB_eq : B = n * ∑ s ∈ Finset.range (n + 1), (n + 1).choose (s + 1) * n ^ (n - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hexp : n + 1 - s = (n - s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hsum_eq :
        ∑ s ∈ Finset.range (n + 1), (n + 1).choose (s + 1) * n ^ (n - s) =
          ∑ k ∈ Finset.range (n + 1), n ^ (n + 1 - (k + 1)) * (n + 1).choose (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega, mul_comm]
    rw [hB_eq, hsum_eq]
    calc
      n * (∑ k ∈ Finset.range (n + 1), n ^ (n + 1 - (k + 1)) * (n + 1).choose (k + 1)) +
          n * n ^ (n + 1)
          = n * ((∑ k ∈ Finset.range (n + 1),
              n ^ (n + 1 - (k + 1)) * (n + 1).choose (k + 1)) + n ^ (n + 1)) := by ring
      _ = n * (n + 1) ^ (n + 1) := by rw [← hbin]
  have heq :
      (∑ s ∈ Finset.range (n + 1), (n + 1).choose (s + 1) * s * n ^ (n + 1 - s)) + B =
        n * (n * n ^ n) + B := by
    have hpow : n * (n * n ^ n) = n * n ^ (n + 1) := by rw [pow_succ]; ring
    rw [hLHS_add_B, hpow]
    linarith [hB_add]
  exact Nat.add_right_cancel heq

end TakacsForest

/-! ### 2. Takács's Enumeration of Rooted Forests with Fixed Root Set -/

section FixedRootForest

variable {V : Type*}

private def forestOfDecorated {R : Finset V}
    (D : DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R}) : SimpleGraph V where
  Adj a b :=
    (∃ (ha : a ∉ R) (hb : b ∉ R), D.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (∃ (ha : a ∉ R) (hw : ⟨a, ha⟩ ∈ D.roots), (D.rootLabel ⟨⟨a, ha⟩, hw⟩).1 = b) ∨
    (∃ (hb : b ∉ R) (hw : ⟨b, hb⟩ ∈ D.roots), (D.rootLabel ⟨⟨b, hb⟩, hw⟩).1 = a)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hw, hlab⟩ | ⟨hb, hw, hlab⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨ha, hw, hlab⟩)
    · exact Or.inr (Or.inl ⟨hb, hw, hlab⟩)⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨ha, _, hab⟩ | ⟨ha, hw, hlab⟩ | ⟨ha, hw, hlab⟩
    · exact D.graph.loopless.irrefl ⟨a, ha⟩ hab
    · exact ha (hlab ▸ (D.rootLabel ⟨⟨a, ha⟩, hw⟩).2)
    · exact ha (hlab ▸ (D.rootLabel ⟨⟨a, ha⟩, hw⟩).2)⟩

private lemma forestOfDecorated_adj_W {R : Finset V}
    (D : DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R})
    (x y : {v : V // v ∉ R}) :
    (forestOfDecorated D).Adj x.1 y.1 ↔ D.graph.Adj x y := by
  constructor
  · rintro (⟨_, _, hxy⟩ | ⟨_, hw, hlab⟩ | ⟨_, hw, hlab⟩)
    · exact hxy
    · exact (y.2 (hlab ▸ (D.rootLabel ⟨_, hw⟩).2)).elim
    · exact (x.2 (hlab ▸ (D.rootLabel ⟨_, hw⟩).2)).elim
  · intro hxy
    exact Or.inl ⟨x.2, y.2, hxy⟩

private lemma forestOfDecorated_adj_R {R : Finset V}
    (D : DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R})
    (a : V) {r : V} (hr : r ∈ R) :
    (forestOfDecorated D).Adj a r ↔
      ∃ (ha : a ∉ R) (hw : ⟨a, ha⟩ ∈ D.roots), (D.rootLabel ⟨⟨a, ha⟩, hw⟩).1 = r := by
  constructor
  · rintro (⟨_, hnr, _⟩ | ⟨ha, hw, hlab⟩ | ⟨hnr, _, _⟩)
    · exact (hnr hr).elim
    · exact ⟨ha, hw, hlab⟩
    · exact (hnr hr).elim
  · exact fun h ↦ Or.inr (Or.inl h)

private lemma isRootedForest_forestOfDecorated {R : Finset V}
    (D : DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R}) :
    (forestOfDecorated D).IsRootedForest (R : Set V) := by
  classical
  let F := forestOfDecorated D
  let W := {v : V // v ∉ R}
  let hW_hom : D.graph →g F :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy ↦ Or.inl ⟨x.2, y.2, hxy⟩ }
  let targetRoot (v : V) : V :=
    if hv : v ∈ R then v
    else
      let u := D.isRootedForest.rootOf ⟨v, hv⟩
      (D.rootLabel ⟨u, D.isRootedForest.rootOf_mem_roots ⟨v, hv⟩⟩).1
  have htarget_mem : ∀ v, targetRoot v ∈ R := by
    intro v
    dsimp only [targetRoot]
    split_ifs with hv
    · exact hv
    · exact (D.rootLabel _).2
  have htarget_of_mem : ∀ {r}, r ∈ R → targetRoot r = r := by
    intro r hr
    simp [targetRoot, hr]
  have htarget_adj : ∀ {a b}, F.Adj a b → targetRoot a = targetRoot b := by
    intro a b hab
    rcases hab with ⟨ha, hb, hD⟩ | ⟨ha, hw, hlab⟩ | ⟨hb, hw, hlab⟩
    · dsimp only [targetRoot]
      rw [dite_eq_right ha, dite_eq_right hb]
      exact congrArg (fun x : D.roots ↦ (D.rootLabel x).1)
        (Subtype.ext (D.isRootedForest.rootOf_eq_of_adj hD))
    · subst hlab
      dsimp only [targetRoot]
      rw [dite_eq_right ha, dite_eq_left (D.rootLabel ⟨⟨a, ha⟩, hw⟩).2]
      exact congrArg (fun x : D.roots ↦ (D.rootLabel x).1)
        (Subtype.ext (D.isRootedForest.rootOf_eq_of_mem_roots hw))
    · subst hlab
      dsimp only [targetRoot]
      rw [dite_eq_left (D.rootLabel ⟨⟨b, hb⟩, hw⟩).2, dite_eq_right hb]
      exact (congrArg (fun x : D.roots ↦ (D.rootLabel x).1)
        (Subtype.ext (D.isRootedForest.rootOf_eq_of_mem_roots hw))).symm
  have htarget_reach : ∀ {a b}, F.Reachable a b → targetRoot a = targetRoot b := by
    intro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (htarget_adj hadj).trans ih
  have hreach_target : ∀ v : V, F.Reachable v (targetRoot v) := by
    intro v
    dsimp only [targetRoot]
    split_ifs with hv
    · exact Reachable.refl v
    · set u := D.isRootedForest.rootOf ⟨v, hv⟩
      have hu_mem : u ∈ D.roots := D.isRootedForest.rootOf_mem_roots ⟨v, hv⟩
      have h1 : F.Reachable v u.1 := (D.isRootedForest.reachable_rootOf ⟨v, hv⟩).map hW_hom
      have h2 : F.Adj u.1 (D.rootLabel ⟨u, hu_mem⟩).1 := Or.inr (Or.inl ⟨u.2, hu_mem, rfl⟩)
      exact h1.trans h2.reachable
  have hF_acyc : F.IsAcyclic := by
    intro v c hc
    by_cases hR_hit : ∃ r ∈ c.support, r ∈ R
    · obtain ⟨r, hr_supp, hr_R⟩ := hR_hit
      let c' := c.rotate r hr_supp
      have hc' := hc.rotate hr_supp
      have hnil := hc'.not_nil
      have hsnd_adj : F.Adj r c'.snd := c'.adj_snd hnil
      have hpen_adj : F.Adj c'.penultimate r := c'.adj_penultimate hnil
      obtain ⟨ha1, hw1, _⟩ := (forestOfDecorated_adj_R D c'.snd hr_R).mp hsnd_adj.symm
      obtain ⟨ha2, hw2, _⟩ := (forestOfDecorated_adj_R D c'.penultimate hr_R).mp hpen_adj
      have h3 : 3 ≤ c'.length := hc'.three_le_length
      have hpen : c'.tail.penultimate = c'.penultimate :=
        Walk.penultimate_tail_eq_penultimate (by omega)
      let q := c'.tail.dropLast
      have hconcat : q.concat (by rw [hpen]; exact hpen_adj) = c'.tail :=
        Walk.concat_dropLast (by rw [hpen]; exact hpen_adj)
      have hq_notR : ∀ z ∈ q.support, z ∉ R := by
        intro z hz hzR
        have hq_sub : z ∈ c'.tail.support := by
          rw [← hconcat, Walk.support_concat]
          exact List.mem_append_left _ hz
        have hcons : c'.support = r :: c'.tail.support := (c'.cons_support_tail hnil).symm
        have hz_c' : z ∈ c'.support := by rw [hcons]; exact List.mem_cons_of_mem _ hq_sub
        have hrz : F.Reachable r z := (c'.takeUntil z hz_c').reachable
        have hreq : r = z := by
          have h := htarget_reach hrz
          rw [htarget_of_mem hr_R, htarget_of_mem hzR] at h
          exact h
        subst hreq
        have hnd : c'.tail.support.Nodup := by
          have h1 := hc'.support_nodup
          rw [hcons, List.tail_cons] at h1
          exact h1
        rw [← hconcat, Walk.support_concat] at hnd
        exact (List.nodup_append.mp hnd).2.2 r hz r (List.mem_singleton_self r) rfl
      have hq_reach_D :
          ∀ {x y : V} (w : F.Walk x y) (hx : x ∉ R) (hy : y ∉ R),
            (∀ z ∈ w.support, z ∉ R) → D.graph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y w
        induction w with
        | @nil a => intro hx _ _; exact Reachable.refl (⟨a, hx⟩ : W)
        | @cons a b d hab rest ih =>
          intro ha hd hsupp
          have hb : b ∉ R := hsupp b (by simp)
          have hDab : D.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
            (forestOfDecorated_adj_W D ⟨a, ha⟩ ⟨b, hb⟩).mp hab
          exact hDab.reachable.trans (ih hb hd fun z hz ↦ hsupp z (List.mem_cons_of_mem _ hz))
      have hreach_D : D.graph.Reachable ⟨c'.snd, ha1⟩ ⟨c'.penultimate, ha2⟩ :=
        hq_reach_D (q.copy rfl hpen) ha1 ha2 (fun z hz ↦
          hq_notR z (Walk.support_copy _ _ _ ▸ hz))
      have hcomp_eq :
          D.graph.connectedComponentMk ⟨c'.snd, ha1⟩ =
            D.graph.connectedComponentMk ⟨c'.penultimate, ha2⟩ :=
        ConnectedComponent.sound hreach_D
      obtain ⟨_, _, huniq⟩ :=
        D.isRootedForest.2 (D.graph.connectedComponentMk ⟨c'.snd, ha1⟩)
      have heq_w : (⟨c'.snd, ha1⟩ : W) = ⟨c'.penultimate, ha2⟩ :=
        (huniq _ ⟨hw1, rfl⟩).trans (huniq _ ⟨hw2, hcomp_eq.symm⟩).symm
      exact hc'.snd_ne_penultimate (congrArg Subtype.val heq_w)
    · push Not at hR_hit
      have hW_iso : F.induce {x : V | x ∉ R} ≃g D.graph :=
        { toFun := id
          invFun := id
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {x y} ↦ (forestOfDecorated_adj_W D x y).symm }
      have hc_ind : (c.induce {x : V | x ∉ R} (fun z hz ↦ hR_hit z hz)).IsCycle := by
        rw [← Walk.isCycle_map_iff_of_injective
          (f := (Embedding.induce (G := F) {x : V | x ∉ R}).toHom)
          (Embedding.induce (G := F) {x : V | x ∉ R}).injective, Walk.map_induce]
        exact hc
      exact D.isRootedForest.isAcyclic _ (hc_ind.map (f := hW_iso.toHom) hW_iso.injective)
  refine ⟨hF_acyc, fun c ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Quot.exists_rep c
  refine ⟨targetRoot v, ⟨htarget_mem v, ConnectedComponent.sound (hreach_target v).symm⟩,
    fun r ⟨hr_R, hr_c⟩ ↦ ?_⟩
  have h := htarget_reach (ConnectedComponent.exact hr_c)
  rw [htarget_of_mem hr_R] at h
  exact h

private lemma forestParent_forestOfDecorated_of_mem {R : Finset V}
    (D : DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R})
    {w : {v : V // v ∉ R}} (hw : w ∈ D.roots) :
    (isRootedForest_forestOfDecorated D).forestParent w.1 = (D.rootLabel ⟨w, hw⟩).1 := by
  let hFD := isRootedForest_forestOfDecorated D
  set r := (D.rootLabel ⟨w, hw⟩).1
  have hrR : r ∈ R := (D.rootLabel ⟨w, hw⟩).2
  have hadj : (forestOfDecorated D).Adj w.1 r := Or.inr (Or.inl ⟨w.2, hw, rfl⟩)
  have hroot : hFD.rootOf w.1 = r := by
    have h1 := hFD.rootOf_eq_of_adj hadj
    rw [hFD.rootOf_eq_of_mem_roots hrR] at h1
    exact h1
  rw [hFD.forestParent_eq_iff]
  refine Or.inr ⟨fun heq ↦ w.2 (heq ▸ hroot.symm ▸ hrR), hadj, ?_⟩
  rw [hroot, dist_self]
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    rw [dist_eq_zero_iff_eq_or_not_reachable] at h0
    rcases h0 with hwr | hnr
    · exact hadj.ne hwr
    · exact hnr hadj.reachable

private lemma forestParent_forestOfDecorated_mem_iff {R : Finset V}
    (D : DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R})
    (w : {v : V // v ∉ R}) :
    (isRootedForest_forestOfDecorated D).forestParent w.1 ∈ R ↔ w ∈ D.roots := by
  constructor
  · intro hpR
    have hadj := (isRootedForest_forestOfDecorated D).adj_forestParent_of_notMem_roots w.2
    rcases hadj with ⟨_, hnr, _⟩ | ⟨_, hw, _⟩ | ⟨hnr, _, _⟩
    · exact (hnr hpR).elim
    · exact hw
    · exact (hnr hpR).elim
  · intro hw
    rw [forestParent_forestOfDecorated_of_mem D hw]
    exact (D.rootLabel ⟨w, hw⟩).2

private noncomputable def decoratedOfForest {R : Finset V}
    (F : SimpleGraph V) (hF : F.IsRootedForest (R : Set V)) :
    DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R} where
  graph := F.comap Subtype.val
  roots := {w : {v : V // v ∉ R} | hF.forestParent w.1 ∈ R}
  isRootedForest := by
    classical
    refine ⟨hF.isAcyclic.of_comap (Function.Embedding.subtype _), fun c ↦ ?_⟩
    obtain ⟨v₀, rfl⟩ := Quot.exists_rep c
    have hex_root : ∀ d : ℕ, ∀ w : {v : V // v ∉ R}, F.dist w.1 (hF.rootOf w.1) = d →
        ∃ u : {v : V // v ∉ R}, hF.forestParent u.1 ∈ R ∧ (F.comap Subtype.val).Reachable w u := by
      intro d
      induction d with
      | zero =>
        intro w hd
        have heq : w.1 = hF.rootOf w.1 := by
          rw [dist_eq_zero_iff_eq_or_not_reachable] at hd
          exact hd.elim id fun hnr ↦ (hnr (hF.reachable_rootOf w.1)).elim
        exact (w.2 (heq ▸ hF.rootOf_mem_roots w.1)).elim
      | succ d ih =>
        intro w hd
        by_cases hp : hF.forestParent w.1 ∈ R
        · exact ⟨w, hp, Reachable.refl w⟩
        · have hadj : F.Adj w.1 (hF.forestParent w.1) :=
            hF.adj_forestParent_of_notMem_roots w.2
          have hadj_c : (F.comap Subtype.val).Adj w ⟨hF.forestParent w.1, hp⟩ := hadj
          have hroot_eq : hF.rootOf (hF.forestParent w.1) = hF.rootOf w.1 :=
            (hF.rootOf_eq_of_adj hadj).symm
          have hdist : F.dist (hF.forestParent w.1) (hF.rootOf (hF.forestParent w.1)) = d := by
            rw [hroot_eq]
            have := hF.dist_forestParent_add_one w.2
            omega
          obtain ⟨u, hu_mem, hu_reach⟩ := ih ⟨hF.forestParent w.1, hp⟩ hdist
          exact ⟨u, hu_mem, hadj_c.reachable.trans hu_reach⟩
    obtain ⟨u, hu_mem, hu_reach⟩ := hex_root _ v₀ rfl
    refine ⟨u, ⟨hu_mem, ConnectedComponent.sound hu_reach.symm⟩, fun y ⟨hy_mem, hy_c⟩ ↦ ?_⟩
    by_contra hne
    have hreach_yu : (F.comap Subtype.val).Reachable y u :=
      (ConnectedComponent.exact hy_c).trans hu_reach
    obtain ⟨p, hp_path⟩ := hreach_yu.exists_isPath
    let emb : (F.comap (Subtype.val : {v : V // v ∉ R} → V)) ↪g F :=
      { toFun := Subtype.val
        inj' := Subtype.val_injective
        map_rel_iff' := Iff.rfl }
    let pF : F.Walk y.1 u.1 := p.map emb.toHom
    have hpF_path : pF.IsPath := hp_path.map emb.injective
    have hpF_notR : ∀ z ∈ pF.support, z ∉ R := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.2
    have hy_p_root : hF.forestParent y.1 = hF.rootOf y.1 := by
      have hadj := hF.adj_forestParent_of_notMem_roots y.2
      have hreq := hF.rootOf_eq_of_adj hadj
      rw [hreq, hF.rootOf_eq_of_mem_roots hy_mem]
    have hu_p_root : hF.forestParent u.1 = hF.rootOf u.1 := by
      have hadj := hF.adj_forestParent_of_notMem_roots u.2
      have hreq := hF.rootOf_eq_of_adj hadj
      rw [hreq, hF.rootOf_eq_of_mem_roots hu_mem]
    have hsame_root : hF.rootOf y.1 = hF.rootOf u.1 := by
      have hreachF : F.Reachable y.1 u.1 := ⟨pF⟩
      exact congrArg (fun c ↦ (hF.existsUnique_root c).choose)
        (ConnectedComponent.sound hreachF)
    set r := hF.rootOf y.1
    have hyr : F.Adj y.1 r := hy_p_root ▸ hF.adj_forestParent_of_notMem_roots y.2
    have hur : F.Adj u.1 r :=
      (hsame_root ▸ hu_p_root) ▸ hF.adj_forestParent_of_notMem_roots u.2
    have hr_mem : r ∈ R := hF.rootOf_mem_roots y.1
    have hr_not : r ∉ pF.support := fun hmem ↦ hpF_notR r hmem hr_mem
    let qF : F.Walk y.1 u.1 := Walk.cons hyr (Walk.cons hur.symm Walk.nil)
    have hqF_path : qF.IsPath := by
      rw [Walk.isPath_def]
      simp [qF, hyr.ne, hur.ne', Subtype.coe_ne_coe.mpr hne]
    have heq_path : pF = qF := Subtype.ext_iff.mp
      (hF.isAcyclic.subsingleton_path y.1 u.1 |>.elim ⟨pF, hpF_path⟩ ⟨qF, hqF_path⟩)
    apply hr_not
    rw [heq_path]
    simp [qF]
  edgeLabel := fun _ ↦ ()
  rootLabel := fun w ↦ ⟨hF.forestParent w.1.1, w.2⟩

private noncomputable def rootedForestFixedRootsEquivDecorated (R : Finset V) :
    {F : SimpleGraph V // F.IsRootedForest (R : Set V)} ≃
      DecoratedRootedForest {v : V // v ∉ R} Unit {r : V // r ∈ R} where
  toFun p := decoratedOfForest p.1 p.2
  invFun D := ⟨forestOfDecorated D, isRootedForest_forestOfDecorated D⟩
  left_inv := fun ⟨F, hF⟩ ↦ Subtype.ext <| by
    ext a b
    change (forestOfDecorated (decoratedOfForest F hF)).Adj a b ↔ F.Adj a b
    simp only [forestOfDecorated, decoratedOfForest, comap_adj, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, _, hab⟩ | ⟨ha, _, hlab⟩ | ⟨hb, _, hlab⟩)
      · exact hab
      · rw [← hlab]
        exact hF.adj_forestParent_of_notMem_roots ha
      · rw [← hlab]
        exact (hF.adj_forestParent_of_notMem_roots hb).symm
    · intro hab
      by_cases ha : a ∈ R
      · by_cases hb : b ∈ R
        · exfalso
          have hcomp : F.connectedComponentMk a = F.connectedComponentMk b :=
            ConnectedComponent.sound hab.reachable
          obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk a)
          exact hab.ne ((huniq a ⟨ha, rfl⟩).trans (huniq b ⟨hb, hcomp.symm⟩).symm)
        · have hroot_b : hF.rootOf b = a := by
            have h1 := hF.rootOf_eq_of_adj hab
            rw [hF.rootOf_eq_of_mem_roots ha] at h1
            exact h1.symm
          have hp_b : hF.forestParent b = a := by
            rw [hF.forestParent_eq_iff]
            refine Or.inr ⟨fun heq ↦ hb (heq ▸ hF.rootOf_mem_roots b), hab.symm, ?_⟩
            rw [hroot_b, dist_self]
            exact Nat.pos_of_ne_zero fun h0 ↦ by
              rw [dist_eq_zero_iff_eq_or_not_reachable] at h0
              rcases h0 with rfl | hnr
              · exact hab.ne rfl
              · exact hnr hab.symm.reachable
          exact Or.inr (Or.inr ⟨hb, hp_b.symm ▸ ha, hp_b⟩)
      · by_cases hb : b ∈ R
        · have hroot_a : hF.rootOf a = b := by
            have h1 := hF.rootOf_eq_of_adj hab
            rw [hF.rootOf_eq_of_mem_roots hb] at h1
            exact h1
          have hp_a : hF.forestParent a = b := by
            rw [hF.forestParent_eq_iff]
            refine Or.inr ⟨fun heq ↦ ha (heq ▸ hF.rootOf_mem_roots a), hab, ?_⟩
            rw [hroot_a, dist_self]
            exact Nat.pos_of_ne_zero fun h0 ↦ by
              rw [dist_eq_zero_iff_eq_or_not_reachable] at h0
              rcases h0 with rfl | hnr
              · exact hab.ne rfl
              · exact hnr hab.reachable
          exact Or.inr (Or.inl ⟨ha, hp_a.symm ▸ hb, hp_a⟩)
        · exact Or.inl ⟨ha, hb, hab⟩
  right_inv := fun D ↦ by
    have hgraph_eq : (decoratedOfForest (forestOfDecorated D)
        (isRootedForest_forestOfDecorated D)).graph = D.graph := by
      ext x y
      exact forestOfDecorated_adj_W D x y
    have hroots_eq : (decoratedOfForest (forestOfDecorated D)
        (isRootedForest_forestOfDecorated D)).roots = D.roots := by
      ext w
      exact forestParent_forestOfDecorated_mem_iff D w
    have hmem_val : ∀ {S₁ S₂ : Set {v : V // v ∉ R}} (h : S₁ = S₂)
        {a : S₁} {b : S₂}, HEq a b → a.1 = b.1 := by
      rintro S₁ _ rfl a b hab
      exact congrArg Subtype.val (eq_of_heq hab)
    refine DecoratedRootedForest.ext hgraph_eq hroots_eq ?_ ?_
    · refine Function.hfunext (by rw [hgraph_eq]) fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _)
    · refine Function.hfunext (by rw [hroots_eq]) fun w₁ w₂ hw_heq ↦ ?_
      have hval : w₁.1 = w₂.1 := hmem_val hroots_eq hw_heq
      refine heq_of_eq (Subtype.ext ?_)
      change (isRootedForest_forestOfDecorated D).forestParent w₁.1.1 = (D.rootLabel w₂).1
      rw [hval]
      exact forestParent_forestOfDecorated_of_mem D w₂.2

/-- **Takács's forest formula (1990) on `SimpleGraph`**: on a finite vertex type `V` with
`n = Fintype.card V`, for any nonempty root set `R : Finset V` of size `s = R.card`, the number of
rooted forests `(F, R)` on `V` equals `takacsForestCount n s` (`= s * n ^ (n - s - 1)` for `s < n`,
and `1` for `s = n`). -/
theorem natCard_rootedForest_fixedRoots [Fintype V] (R : Finset V) (hR : R.Nonempty) :
    Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      takacsForestCount (Fintype.card V) R.card := by
  classical
  by_cases hRuniv : R = Finset.univ
  · subst hRuniv
    have hcard_pos : 1 ≤ Fintype.card V := Nat.succ_le_of_lt (by simpa using Finset.card_pos.mpr hR)
    rw [Finset.card_univ, takacsForestCount_self hcard_pos]
    let _ : Unique {F : SimpleGraph V // F.IsRootedForest ((Finset.univ : Finset V) : Set V)} :=
      { default := ⟨⊥, isAcyclic_bot, fun c ↦ by
          obtain ⟨v, rfl⟩ := Quot.exists_rep c
          refine ⟨v, ⟨by simp, rfl⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
          obtain ⟨w⟩ := ConnectedComponent.exact hy
          cases w with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj⟩
        uniq := fun ⟨F, hF⟩ ↦ Subtype.ext <| by
          ext u v
          simp only [bot_adj, iff_false]
          intro huv
          have hcomp : F.connectedComponentMk u = F.connectedComponentMk v :=
            ConnectedComponent.sound huv.reachable
          obtain ⟨r, _, huniq⟩ := hF.2 (F.connectedComponentMk u)
          exact huv.ne ((huniq u ⟨by simp, rfl⟩).trans (huniq v ⟨by simp, hcomp.symm⟩).symm) }
    exact Nat.card_unique
  · let W := {v : V // v ∉ R}
    have hR_lt : R.card < Fintype.card V := by
      have hss : R ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hRuniv
      simpa using Finset.card_lt_card hss
    have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr hR
    have hW_card : Fintype.card W = Fintype.card V - R.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have _ : Nonempty W := by
      rw [← Fintype.card_pos_iff, hW_card]
      omega
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let _ : LinearOrder W := LinearOrder.lift' eW eW.injective
    rw [Nat.card_congr (rootedForestFixedRootsEquivDecorated R), Nat.card_eq_fintype_card,
      card_decoratedRootedForest W Unit {r : V // r ∈ R},
      Fintype.card_unit, mul_one, Fintype.card_coe, hW_card,
      Nat.sub_add_cancel hR_lt.le, takacsForestCount_of_lt hR_pos hR_lt, mul_comm]

end FixedRootForest

/-! ### 3. Uprooted Trees and Their Enumeration -/

section UprootedTrees

/-- A rooted tree `(T, r)` on `Fin n` is an *uprooted tree* if `T` is a tree and the root `r` is
strictly larger than all of its immediate descendants (i.e., every neighbor `v` of `r` satisfies
`v < r`). -/
@[expose] def IsUprootedTree {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  T.IsTree ∧ ∀ v : Fin n, T.Adj r v → v < r

/-- Definitional unfolding of `IsUprootedTree`. -/
lemma isUprootedTree_def {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) :
    IsUprootedTree T r = (T.IsTree ∧ ∀ v : Fin n, T.Adj r v → v < r) := by rfl

/-- Characterization of `IsUprootedTree`. -/
@[simp, grind =]
lemma isUprootedTree_iff {n : ℕ} {T : SimpleGraph (Fin n)} {r : Fin n} :
    IsUprootedTree T r ↔ T.IsTree ∧ ∀ v : Fin n, T.Adj r v → v < r := Iff.rfl

private def optionComplEquiv {n : ℕ} (r : Fin n) : Option {v : Fin n // v ≠ r} ≃ Fin n where
  toFun
    | none => r
    | some v => v.1
  invFun x := if hx : x = r then none else some ⟨x, hx⟩
  left_inv
    | none => by simp
    | some ⟨x, hx⟩ => by simp [hx]
  right_inv x := by by_cases hx : x = r <;> simp [hx]

private lemma map_equiv_adj {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) (a b : α) :
    (G.map e.toEmbedding).Adj (e a) (e b) ↔ G.Adj a b := by
  rw [map_adj]
  simp only [Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ e.injective ha ▸ e.injective hb ▸ hab,
    fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

/-- An uprooted tree `(T, r)` on `Fin n` with root degree `s ≥ 1` is uniquely determined by
choosing the `(s + 1)`-element subset `S = {r} ∪ N_T(r)` (whose maximum element is `r`) together
with a rooted forest on `Fin n \ {r}` with root set `S \ {r}`. Hence the number of uprooted trees
on `Fin n` with root degree `s` equals `n.choose (s + 1) * takacsForestCount (n - 1) s`. -/
theorem natCard_uprootedTrees_rootDegree {n s : ℕ} (hs : 1 ≤ s) :
    Nat.card {p : SimpleGraph (Fin n) × Fin n //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = s} =
      n.choose (s + 1) * takacsForestCount (n - 1) s := by
  classical
  let SubSet := {S : Finset (Fin n) // S.card = s + 1}
  let maxOf (S : SubSet) : Fin n := S.1.max' (Finset.card_pos.mp (by rw [S.2]; omega))
  let childSet (S : SubSet) : Finset {v : Fin n // v ≠ maxOf S} :=
    Finset.univ.filter fun v ↦ v.1 ∈ S.1
  have hchild_card : ∀ S : SubSet, (childSet S).card = s := by
    intro S
    have hbij : (childSet S).card = (S.1.erase (maxOf S)).card := by
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_erase.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hx).2⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.max'_mem S.1 _), S.2]
    omega
  have hchild_ne : ∀ S : SubSet, (childSet S).Nonempty := fun S ↦
    Finset.card_pos.mp (by rw [hchild_card S]; omega)
  let Fiber (S : SubSet) :=
    {F : SimpleGraph {v : Fin n // v ≠ maxOf S} // F.IsRootedForest (childSet S : Set _)}
  let mkTree (S : SubSet) (F : SimpleGraph {v : Fin n // v ≠ maxOf S}) : SimpleGraph (Fin n) :=
    (optionTreeOfForest F (childSet S : Set _)).map (optionComplEquiv (maxOf S)).toEmbedding
  have hmkTree_adj_r : ∀ (S : SubSet) (F : SimpleGraph {v : Fin n // v ≠ maxOf S}) (v : Fin n),
      (mkTree S F).Adj (maxOf S) v ↔ v ∈ S.1 ∧ v ≠ maxOf S := by
    intro S F v
    by_cases hvr : v = maxOf S
    · subst hvr
      simp
    · have h1 := map_equiv_adj (optionTreeOfForest F (childSet S : Set _))
        (optionComplEquiv (maxOf S)) none (some ⟨v, hvr⟩)
      change (mkTree S F).Adj (maxOf S) v ↔
        (optionTreeOfForest F (childSet S : Set _)).Adj none (some ⟨v, hvr⟩) at h1
      rw [h1, optionTreeOfForest_adj_none_some]
      simp [childSet, hvr]
  have hmkTree_adj_compl : ∀ (S : SubSet) (F : SimpleGraph {v : Fin n // v ≠ maxOf S})
      (u v : {v : Fin n // v ≠ maxOf S}),
      (mkTree S F).Adj u.1 v.1 ↔ F.Adj u v := by
    intro S F u v
    have h1 := map_equiv_adj (optionTreeOfForest F (childSet S : Set _))
      (optionComplEquiv (maxOf S)) (some u) (some v)
    exact h1
  let toUprooted : (Σ S : SubSet, Fiber S) →
      {p : SimpleGraph (Fin n) × Fin n //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = s} := fun ⟨S, F, hF⟩ ↦
    let T_opt := optionTreeOfForest F (childSet S : Set _)
    let e := optionComplEquiv (maxOf S)
    have hT_tree : (mkTree S F).IsTree := by
      have h1 : T_opt.IsTree := isTree_optionTreeOfForest hF
      let iso : T_opt ≃g mkTree S F :=
        { toEquiv := e
          map_rel_iff' := fun {a b} ↦ map_equiv_adj T_opt e a b }
      exact ⟨iso.connected_iff.mp h1.connected, fun v c hc ↦
        h1.isAcyclic _ (hc.map (f := iso.symm.toHom) iso.symm.injective)⟩
    have hT_uprooted : IsUprootedTree (mkTree S F) (maxOf S) := by
      refine ⟨hT_tree, fun v hv ↦ ?_⟩
      obtain ⟨hvS, hne⟩ := (hmkTree_adj_r S F v).mp hv
      exact lt_of_le_of_ne (Finset.le_max' S.1 v hvS) hne
    have hT_deg : ((mkTree S F).neighborSet (maxOf S)).ncard = s := by
      have hset : (mkTree S F).neighborSet (maxOf S) = ((S.1.erase (maxOf S)) : Set (Fin n)) := by
        ext v
        rw [mem_neighborSet, hmkTree_adj_r, Finset.mem_coe, Finset.mem_erase, and_comm]
      rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.max'_mem S.1 _), S.2]
      omega
    ⟨(mkTree S F, maxOf S), hT_uprooted, hT_deg⟩
  have hbij : Function.Bijective toUprooted := by
    constructor
    · rintro ⟨S₁, F₁, hF₁⟩ ⟨S₂, F₂, hF₂⟩ heq
      have hpair : (mkTree S₁ F₁, maxOf S₁) = (mkTree S₂ F₂, maxOf S₂) :=
        congrArg Subtype.val heq
      have hT_eq : mkTree S₁ F₁ = mkTree S₂ F₂ := congrArg Prod.fst hpair
      have hr_eq : maxOf S₁ = maxOf S₂ := congrArg Prod.snd hpair
      have hS_eq : S₁ = S₂ := Subtype.ext <| by
        ext v
        by_cases hvr : v = maxOf S₁
        · subst hvr
          have h1 : maxOf S₁ ∈ S₁.1 := Finset.max'_mem S₁.1 _
          have h2 : maxOf S₁ ∈ S₂.1 := hr_eq ▸ Finset.max'_mem S₂.1 _
          simp [h1, h2]
        · have hvr2 : v ≠ maxOf S₂ := hr_eq ▸ hvr
          have h1 := hmkTree_adj_r S₁ F₁ v
          have h2 := hmkTree_adj_r S₂ F₂ v
          rw [hT_eq, hr_eq] at h1
          have hiff : (v ∈ S₁.1 ∧ v ≠ maxOf S₂) ↔ (v ∈ S₂.1 ∧ v ≠ maxOf S₂) :=
            h1.symm.trans h2
          simpa [hvr2] using hiff
      subst hS_eq
      congr 1
      refine Subtype.ext <| by
        ext u v
        rw [← hmkTree_adj_compl S₁ F₁ u v, ← hmkTree_adj_compl S₁ F₂ u v, hT_eq]
    · rintro ⟨⟨T, r⟩, ⟨hT_tree, hT_lt⟩, hdeg⟩
      let N : Finset (Fin n) := T.neighborFinset r
      have hN_card : N.card = s := by simpa [N, T.ncard_neighborSet r] using hdeg
      have hr_notN : r ∉ N := by simp [N]
      let S : SubSet := ⟨insert r N, by rw [Finset.card_insert_of_notMem hr_notN, hN_card]⟩
      have hmax : maxOf S = r := by
        apply le_antisymm
        · refine Finset.max'_le S.1 _ r fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hxN
          · exact le_rfl
          · exact (hT_lt x ((T.mem_neighborFinset r x).mp hxN)).le
        · exact Finset.le_max' S.1 r (Finset.mem_insert_self r N)
      let e := optionComplEquiv (maxOf S)
      let T_opt : SimpleGraph (Option {v : Fin n // v ≠ maxOf S}) := T.comap e
      have hT_opt_tree : T_opt.IsTree := by
        let iso : T_opt ≃g T :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        exact ⟨iso.connected_iff.mpr hT_tree.connected, fun v c hc ↦
          hT_tree.isAcyclic _ (hc.map (f := iso.toHom) iso.injective)⟩
      have hF_raw := isRootedForest_of_optionTree hT_opt_tree
      have hroots_eq : {v : {v : Fin n // v ≠ maxOf S} | T_opt.Adj none (some v)} =
          (childSet S : Set {v : Fin n // v ≠ maxOf S}) := by
        ext v
        rw [Set.mem_ofPred_eq, Finset.mem_coe]
        have h1 : T_opt.Adj none (some v) ↔ T.Adj r v.1 := by
          change T.Adj (maxOf S) v.1 ↔ T.Adj r v.1
          exact congrArg (fun a ↦ T.Adj a v.1) hmax ▸ Iff.rfl
        have h2 : v ∈ childSet S ↔ v.1 ∈ S.1 := by simp [childSet]
        rw [h1, h2]
        simp only [S, Finset.mem_insert, N, mem_neighborFinset]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun heq ↦ (v.2 (heq.trans hmax.symm)).elim) id⟩
      rw [hroots_eq] at hF_raw
      refine ⟨⟨S, ⟨T_opt.comap Option.some, hF_raw⟩⟩, Subtype.ext (Prod.ext ?_ hmax)⟩
      ext x y
      change (mkTree S (T_opt.comap Option.some)).Adj x y ↔ T.Adj x y
      have hopt_eq : optionTreeOfForest (T_opt.comap Option.some) (childSet S : Set _) = T_opt := by
        ext (_ | u) (_ | v)
        · simp
        · rw [optionTreeOfForest_adj_none_some, ← hroots_eq]
          rfl
        · rw [optionTreeOfForest_adj_some_none, ← hroots_eq]
          exact adj_comm T_opt _ _
        · rfl
      have hmap : mkTree S (T_opt.comap Option.some) = T_opt.map e.toEmbedding := by
        simp only [mkTree, hopt_eq, e]
      rw [hmap, map_adj]
      simp only [Equiv.coe_toEmbedding, T_opt, comap_adj]
      exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab,
        fun hab ↦ ⟨e.symm x, e.symm y, by simpa using hab, e.apply_symm_apply x,
          e.apply_symm_apply y⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective toUprooted hbij), Nat.card_sigma]
  have hfiber : ∀ S : SubSet, Nat.card (Fiber S) = takacsForestCount (n - 1) s := fun S ↦ by
    have hcard_compl : Fintype.card {v : Fin n // v ≠ maxOf S} = n - 1 := by
      have hcard_eq : Fintype.card {v : Fin n // v = maxOf S} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, hcard_eq, Fintype.card_fin]
    rw [natCard_rootedForest_fixedRoots (childSet S) (hchild_ne S), hcard_compl, hchild_card S]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_sub : Fintype.card SubSet = n.choose (s + 1) := by
    have heq : SubSet ≃ Finset.powersetCard (s + 1) (Finset.univ : Finset (Fin n)) :=
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hcard_sub]

/-- **Chauve–Dulucq–Guibert theorem (2000)**: for every `n ≥ 1`, the number of uprooted trees on
`Fin n` equals `(n - 1) ^ (n - 1)`. -/
theorem natCard_uprootedTrees {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {p : SimpleGraph (Fin n) × Fin n // IsUprootedTree p.1 p.2} = (n - 1) ^ (n - 1) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, pow_zero]
    let _ : Unique {p : SimpleGraph (Fin 1) × Fin 1 // IsUprootedTree p.1 p.2} :=
      { default := ⟨(⊥, 0), ⟨⟨Connected.mk fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a,
          isAcyclic_bot⟩, fun _ h ↦ False.elim h⟩⟩
        uniq := fun ⟨⟨T, r⟩, _⟩ ↦ Subtype.ext (Prod.ext (by
          ext a b
          have hab : a = b := Subsingleton.elim a b
          subst hab
          simp) (Subsingleton.elim r 0)) }
    exact Nat.card_unique
  · have hn2 : 2 ≤ n := by omega
    have _ : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    let Fiber (d : ↥(Finset.Icc 1 (n - 1))) :=
      {p : SimpleGraph (Fin n) × Fin n //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = d.1}
    let split : (Σ d : ↥(Finset.Icc 1 (n - 1)), Fiber d) ≃
        {p : SimpleGraph (Fin n) × Fin n // IsUprootedTree p.1 p.2} :=
      { toFun := fun ⟨_, p, hp, _⟩ ↦ ⟨p, hp⟩
        invFun := fun ⟨p, hp⟩ ↦
          have hpos : 1 ≤ (p.1.neighborSet p.2).ncard := hp.1.pos_ncard_neighborSet p.2
          have hle : (p.1.neighborSet p.2).ncard ≤ n - 1 := by
            rw [p.1.ncard_neighborSet p.2]
            have hsub : p.1.neighborFinset p.2 ⊆ Finset.univ.erase p.2 := fun v hv ↦
              Finset.mem_erase.mpr
                ⟨((p.1.mem_neighborFinset p.2 v).mp hv).ne', Finset.mem_univ v⟩
            calc (p.1.neighborFinset p.2).card
                ≤ (Finset.univ.erase p.2).card := Finset.card_le_card hsub
              _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                    Fintype.card_fin]
          ⟨⟨(p.1.neighborSet p.2).ncard, Finset.mem_Icc.mpr ⟨hpos, hle⟩⟩, ⟨p, hp, rfl⟩⟩
        left_inv := fun ⟨d, ⟨p, hp, hdeg⟩⟩ ↦ by
          cases d with
          | mk s hs =>
            dsimp only at hdeg ⊢
            refine Sigma.ext (Subtype.ext hdeg) ?_
            cases hdeg
            rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr split, Nat.card_sigma]
    have hsum :
        ∑ d : ↥(Finset.Icc 1 (n - 1)), Nat.card (Fiber d) =
          ∑ s ∈ Finset.Icc 1 (n - 1), n.choose (s + 1) * takacsForestCount (n - 1) s := by
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (n - 1))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd := Finset.mem_Icc.mp d.2
      exact natCard_uprootedTrees_rootDegree hd.1
    rw [hsum]
    have hn' : (n - 1) + 1 = n := by omega
    conv_lhs => rw [← hn']
    exact sum_choose_mul_takacsForestCount (by omega)

end UprootedTrees

/-! ### 4. Surface Inversions on Rooted Trees -/

section SurfaceInversions

variable {V : Type*}

/-- In a tree `T` rooted at `r`, vertex `β` is a *descendant* of vertex `α` if iterating the parent
map `hT.rootParent r` starting from `β` reaches `α` (equivalently, `α` lies on the unique path from
`β` to `r`). -/
@[expose] def IsTreeDescendant {T : SimpleGraph V} (hT : T.IsTree) (r α β : V) : Prop :=
  ∃ k : ℕ, (hT.rootParent r)^[k] β = α

/-- Definitional unfolding of `IsDescendant`. -/
lemma isTreeDescendant_def {T : SimpleGraph V} (hT : T.IsTree) (r α β : V) :
    IsTreeDescendant hT r α β = ∃ k : ℕ, (hT.rootParent r)^[k] β = α := by rfl

/-- Characterization of `IsTree.IsDescendant`: `β` is a descendant of `α` iff
`(hT.rootParent r)^[k] β = α` for some `k ≤ T.dist β r`. -/
theorem isTreeDescendant_iff_exists_le_dist {T : SimpleGraph V} (hT : T.IsTree) (r α β : V) :
    IsTreeDescendant hT r α β ↔ ∃ k ≤ T.dist β r, (hT.rootParent r)^[k] β = α := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hle : k ≤ T.dist β r
    · exact ⟨k, hle, hk⟩
    · have hfix : ∀ m, (hT.rootParent r)^[m] r = r := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply, hT.rootParent_self, ih]
      have hαr : α = r := by
        rw [← hk, show k = (k - T.dist β r) + T.dist β r by omega, Function.iterate_add_apply,
          hT.iterate_rootParent_dist, hfix]
      exact ⟨T.dist β r, le_rfl, hαr ▸ hT.iterate_rootParent_dist r β⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- On a finite vertex type `V`, `β` is a descendant of `α` in `(T, r)` iff
`(hT.rootParent r)^[k] β = α` for some `k ≤ Fintype.card V`. -/
theorem isTreeDescendant_iff_exists_le_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r α β : V) :
    IsTreeDescendant hT r α β ↔ ∃ k ≤ Fintype.card V, (hT.rootParent r)^[k] β = α := by
  refine ⟨fun h ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  obtain ⟨k, hkd, hk⟩ := (isTreeDescendant_iff_exists_le_dist hT r α β).mp h
  obtain ⟨w, hw_path, hw_len⟩ := (hT.connected β r).exists_path_of_dist
  have hlen : w.length + 1 ≤ Fintype.card V := by
    simpa using hw_path.support_nodup.length_le_card
  exact ⟨k, by omega, hk⟩

/-- On a linearly ordered vertex type `V`, a pair `(α, β)` is a *surface inversion* of a rooted
tree `(T, r)` if both `α` and `β` are non-root vertices, `β` is a descendant of `α`, and `β < α`.
-/
@[expose] def IsSurfaceInversion [LT V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) (α β : V) :
    Prop :=
  α ≠ r ∧ β ≠ r ∧ IsTreeDescendant hT r α β ∧ β < α

/-- Definitional unfolding of `IsSurfaceInversion`. -/
lemma isSurfaceInversion_def [LT V] {T : SimpleGraph V} (hT : T.IsTree) (r α β : V) :
    IsSurfaceInversion hT r α β = (α ≠ r ∧ β ≠ r ∧ IsTreeDescendant hT r α β ∧ β < α) := by rfl

/-- The number of surface inversions of a rooted tree `(T, r)` on a finite linearly ordered vertex
type `V`. -/
@[expose] noncomputable def surfaceInversionCount [Fintype V] [LT V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : ℕ :=
  let _ := Classical.decPred (fun p : V × V ↦ IsSurfaceInversion hT r p.1 p.2)
  (Finset.univ.filter fun p : V × V ↦ IsSurfaceInversion hT r p.1 p.2).card

/-- Definitional unfolding of `surfaceInversionCount`. -/
lemma surfaceInversionCount_def [Fintype V] [LT V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    surfaceInversionCount hT r =
      let _ := Classical.decPred (fun p : V × V ↦ IsSurfaceInversion hT r p.1 p.2)
      (Finset.univ.filter fun p : V × V ↦ IsSurfaceInversion hT r p.1 p.2).card := by rfl

/-- `IsTree.surfaceInversionCount` equals `Nat.card {p : V × V // IsSurfaceInversion hT r p.1 p.2}`
(independent of any decidability instance). -/
theorem surfaceInversionCount_eq_natCard [Fintype V] [LT V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    surfaceInversionCount hT r =
      Nat.card {p : V × V // IsSurfaceInversion hT r p.1 p.2} := by
  let _ := Classical.decPred (fun p : V × V ↦ IsSurfaceInversion hT r p.1 p.2)
  rw [surfaceInversionCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `IsTree.surfaceInversionCount` equals the filtered cardinality for any `DecidablePred`
instance. -/
theorem surfaceInversionCount_eq_card_filter [Fintype V] [LT V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (P : V × V → Prop) [DecidablePred P]
    (hP : ∀ p : V × V, P p ↔ IsSurfaceInversion hT r p.1 p.2) :
    surfaceInversionCount hT r = (Finset.univ.filter P).card := by
  classical
  rw [surfaceInversionCount_def]
  exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ (hP p).symm)

/-- A parent-map tree `graphOfParentMap p` rooted at `r` is an uprooted tree iff every vertex `v`
with `p v = r` satisfies `v ≤ r`. -/
theorem isUprootedTree_graphOfParentMap_iff {n : ℕ} (r : Fin n) (p : Fin n → Fin n)
    (hp0 : p r = r) (hp : ∀ v, ∃ k, p^[k] v = r) :
    IsUprootedTree (graphOfParentMap p) r ↔ ∀ v : Fin n, p v = r → v ≤ r := by
  have hT := isTree_graphOfParentMap hp0 hp
  rw [isUprootedTree_iff]
  refine ⟨fun ⟨_, hlt⟩ v hv ↦ ?_, fun hle ↦ ⟨hT, fun v hadj ↦ ?_⟩⟩
  · by_cases hvr : v = r
    · exact hvr.le
    · exact (hlt v ((graphOfParentMap_adj p r v).mpr ⟨Ne.symm hvr, Or.inr hv⟩)).le
  · rw [graphOfParentMap_adj] at hadj
    rcases hadj with ⟨hne, hpr | hpv⟩
    · exact (hne (hp0.symm.trans hpr)).elim
    · exact lt_of_le_of_ne (hle v hpv) hne.symm

/-- For a parent-map tree `graphOfParentMap p` rooted at `r`, the parent map of `hT` at `r` equals
`p`. -/
theorem rootParent_graphOfParentMap {V : Type*} (r : V) (p : V → V)
    (hp0 : p r = r) (hp : ∀ v, ∃ k, p^[k] v = r) :
    (isTree_graphOfParentMap hp0 hp).rootParent r = p :=
  congrArg Subtype.val ((rootedTreeEquivParentMap r).right_inv ⟨p, hp0, hp⟩)

end SurfaceInversions

end Papers.arxiv_1806_04289

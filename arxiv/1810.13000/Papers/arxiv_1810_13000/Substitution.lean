module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mélodie Lapointe, "Number of Orbits of Discrete Interval Exchanges", arXiv:1810.13000
(DMTCS 21(3), #17, 2019; DOI: 10.23638/DMTCS-21-3-17), https://arxiv.org/abs/1810.13000.
Original paper copyright © 2019 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1810_13000.OrbitCounting

import Mathlib.Tactic.FinCases

/-!
# Substitution Morphism and Main Orbit-Counting Theorem (Section 3)

This module completes the formalization of Section 3 (, lines 205–466) of
Mélodie Lapointe, *Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`;
DMTCS **21**(3), 2019, #17) under standard Lean axioms:

1. **Word substitution morphism $\psi_t$ (, lines 319–331)**:
   `dietSubstCutoff`, `dietSubst`, and `dietSubst_isWordPartition`.
2. **Substitution identity $\psi_t(T_\lambda) = T_{\lambda + |s_t| e_t}$
   (, lines 342–434)**: `substPerm_dietPerm_dietSubst`.
3. **Orbit invariance under part addition/subtraction and boundary deletion
   (, lines 314–317, 438–443, 456–460)**:
   `orbitCount_dietPerm_addBlock`, `orbitCount_dietPerm_subBlock`, and
   `orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq`.
4. **Main orbit-counting algorithm and circularity characterization
   ( and Corollary, lines 446–466)**:
   `dietOrbitRec_eq_orbitCount` and `isCircular_iff_dietOrbitRec_eq_one`.
5. **Worked examples from Section 3**:
   - `card_filter_abs_transParam_le_comp2121`: $(2, 1, 2, 1)$ has exactly $2$ pivot indices
     (Remark, lines 205–207).
   - `orbitCount_dietPerm_comp3245`: $s_3 = 0$, $\gamma(T_{(3, 2, 5)}) = 1$, and
     $\gamma(T_{(3, 2, 4, 5)}) = 5$ (lines 258–259).
   - `substPerm_dietPerm_comp512`: $\psi_2(T_{(5, 1, 2)}) = T_{(5, 4, 2)}$ (lines 333–341).
   - `dietOrbitRec_comp3542`: $f(3, 5, 4, 2) = 3$ (Example and Table ,
     lines 221–242).

## Source correspondence

- `number_orbits_diet.tex`:
  - Remark (lines 205–207): `comp2121`, `card_filter_abs_transParam_le_comp2121`.
  - Example & Table  (lines 221–242): `dietOrbitRec_comp3542`.
  - Example after  (lines 258–259): `comp325`, `comp3245`,
    `transParam_comp3245_two`, `orbitCount_dietPerm_comp325`, `orbitCount_dietPerm_comp3245`.
  - Lemma  (lines 314–317, 438–443): `orbitCount_dietPerm_addBlock`,
    `orbitCount_dietPerm_subBlock`, `orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq`.
  - Definition  & Example (lines 319–341): `dietSubstCutoff`, `dietSubst`,
    `dietSubst_isWordPartition`, `comp512`, `comp542`, `substPerm_dietPerm_comp512`.
  - Lemma  (lines 342–434): `substPerm_dietPerm_dietSubst`.
  - Theorem  & Corollary (lines 446–466): `dietOrbitRec_eq_orbitCount`,
    `isCircular_iff_dietOrbitRec_eq_one`.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace Papers.arxiv_1810_13000

open Papers.arxiv_1810_13000.Equiv.Perm

section SubstHelpers

private lemma getElem_zero_of_eq_cons {α : Type*} {l : List α} {hl : 0 < l.length}
    {a : α} {tl : List α} (h : l = a :: tl) : l[0]'hl = a := by
  subst h
  rfl

private lemma substPerm_singleton {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) {a : α} {b : β} (h : φ a = [b]) :
    substPerm σ hφ b =
      (φ (σ a))[0]'(List.length_pos_of_ne_nil (hφ.nonempty (σ a))) := by
  have hb : (φ a)[(φ a).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (hφ.nonempty a)) Nat.zero_lt_one) = b := by
    have hlen : (φ a).length - 1 = 0 := by rw [h]; rfl
    have h0 : 0 < (φ a).length := List.length_pos_of_ne_nil (hφ.nonempty a)
    have hcongr : (φ a)[(φ a).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = (φ a)[0]'h0 := by
      congr 1
    rw [hcongr]
    exact getElem_zero_of_eq_cons h
  rw [← hb, substPerm_apply_last]

private lemma substPerm_pair_fst {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) {a : α} {b₁ b₂ : β} (h : φ a = [b₁, b₂]) :
    substPerm σ hφ b₁ = b₂ := by
  have hi : 0 + 1 < (φ a).length := by rw [h]; simp
  have hb₁ : (φ a)[0]'(Nat.lt_of_succ_lt hi) = b₁ := getElem_zero_of_eq_cons h
  have hb₂ : (φ a)[0 + 1]'hi = b₂ := by
    have hgen : ∀ {l : List β} {hl : 1 < l.length} (h' : l = [b₁, b₂]), l[1]'hl = b₂ := by
      intro l hl h'
      subst h'
      rfl
    exact hgen h
  rw [← hb₁, substPerm_apply_of_succ σ hφ a 0 hi, hb₂]

private lemma substPerm_pair_snd {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) {a : α} {b₁ b₂ : β} (h : φ a = [b₁, b₂]) :
    substPerm σ hφ b₂ =
      (φ (σ a))[0]'(List.length_pos_of_ne_nil (hφ.nonempty (σ a))) := by
  have hb₂ : (φ a)[(φ a).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (hφ.nonempty a)) Nat.zero_lt_one) = b₂ := by
    have hgen : ∀ {l : List β} {hl : l.length - 1 < l.length} (h' : l = [b₁, b₂]),
        l[l.length - 1]'hl = b₂ := by
      intro l hl h'
      subst h'
      rfl
    exact hgen h
  rw [← hb₂, substPerm_apply_last]

private lemma dietPerm_val_bounds {n : ℕ} (c : Composition n) (x : Fin n) :
    n - c.sizeUpTo ((c.index x).1 + 1) ≤ ((dietPerm c) x : ℕ) ∧
      ((dietPerm c) x : ℕ) < n - c.sizeUpTo (c.index x).1 := by
  set i := c.index x
  have hz := (dietPerm_apply_coe c) x
  rw [(transParam_eq_sub_sizeUpTo c) i] at hz
  have hge : c.sizeUpTo i.1 ≤ x.1 := c.sizeUpTo_index_le x
  have hlt : x.1 < c.sizeUpTo (i.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x
  have hle1 : c.sizeUpTo (i.1 + 1) ≤ n := c.sizeUpTo_le _
  have hle2 : c.sizeUpTo i.1 ≤ n := c.sizeUpTo_le _
  dsimp only [i] at hz hge hlt hle1 hle2 ⊢
  omega

private lemma permCongr_finCongr_dietPerm {n₁ n₂ : ℕ} {c₁ : Composition n₁}
    {c₂ : Composition n₂} (hn : n₁ = n₂) (hblocks : c₁.blocks = c₂.blocks) :
    (finCongr hn).permCongr (dietPerm c₁) = dietPerm c₂ := by
  subst hn
  rcases c₁ with ⟨b₁, hp₁, hs₁⟩
  rcases c₂ with ⟨b₂, hp₂, hs₂⟩
  dsimp only at hblocks
  subst hblocks
  ext y
  simp

private lemma orbitCount_dietPerm_eq_of_blocks_eq {n₁ n₂ : ℕ} {c₁ : Composition n₁}
    {c₂ : Composition n₂} (hblocks : c₁.blocks = c₂.blocks) :
    TauCeti.orbitCount (dietPerm c₁) = TauCeti.orbitCount (dietPerm c₂) := by
  have hn : n₁ = n₂ := by rw [← c₁.blocks_sum, ← c₂.blocks_sum, hblocks]
  rw [← Equiv.orbitCount_permCongr (finCongr hn), permCongr_finCongr_dietPerm hn hblocks]

end SubstHelpers

section DietSubstitution

/-- Cutoff index $k$ in the substitution morphism $\psi_t$: equal to $\sum_{j \le t} \lambda_j$
when $s_t \ge 0$, and $\sum_{j < t} \lambda_j - |s_t|$ when $s_t < 0$. -/
def dietSubstCutoff {n : ℕ} (c : Composition n) (t : Fin c.length) : ℕ :=
  if 0 ≤ (transParam c) t then c.sizeUpTo (t.1 + 1)
  else c.sizeUpTo t.1 - ((transParam c) t).natAbs

/-- Definitional expansion of `dietSubstCutoff`. -/
lemma dietSubstCutoff_def {n : ℕ} (c : Composition n) (t : Fin c.length) :
    dietSubstCutoff c t =
      if 0 ≤ (transParam c) t then c.sizeUpTo (t.1 + 1)
      else c.sizeUpTo t.1 - ((transParam c) t).natAbs := rfl

private lemma dietSubstCutoff_add_natAbs_eq {n : ℕ} (c : Composition n) (t : Fin c.length) :
    dietSubstCutoff c t + ((transParam c) t).natAbs =
      if 0 ≤ (transParam c) t then n - c.sizeUpTo t.1 else c.sizeUpTo t.1 := by
  rw [dietSubstCutoff_def]
  have htp := (transParam_eq_sub_sizeUpTo c) t
  have hle1 : c.sizeUpTo t.1 ≤ c.sizeUpTo (t.1 + 1) := c.monotone_sizeUpTo (Nat.le_succ _)
  have hle2 : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
  split_ifs with hs
  · have hnat : (((transParam c) t).natAbs : ℤ) = (transParam c) t := Int.natAbs_of_nonneg hs
    omega
  · have hs' : (transParam c) t < 0 := not_le.mp hs
    have hnat : (((transParam c) t).natAbs : ℤ) = -(transParam c) t :=
      Int.ofNat_natAbs_of_nonpos hs'.le
    omega

private lemma dietSubstCutoff_of_neg {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hs : (transParam c) t < 0) :
    dietSubstCutoff c t = n - c.sizeUpTo (t.1 + 1) := by
  have hsum := dietSubstCutoff_add_natAbs_eq c t
  rw [ite_eq_right_iff.mpr (by omega)] at hsum
  have htp := (transParam_eq_sub_sizeUpTo c) t
  have hle : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
  have hnat : (((transParam c) t).natAbs : ℤ) = -(transParam c) t :=
    Int.ofNat_natAbs_of_nonpos hs.le
  omega

private lemma dietSubstCutoff_add_natAbs_le {n : ℕ} (c : Composition n) (t : Fin c.length) :
    dietSubstCutoff c t + ((transParam c) t).natAbs ≤ n := by
  rw [dietSubstCutoff_add_natAbs_eq]
  have hle : c.sizeUpTo t.1 ≤ n := c.sizeUpTo_le _
  split_ifs <;> omega

/-- Non-erasing word substitution $\psi_t$ mapping each letter $x \in \mathrm{Fin}\, n$ to a
1- or 2-letter word over `Fin (n + ((transParam c) t).natAbs)`. -/
def dietSubst {n : ℕ} (c : Composition n) (t : Fin c.length) (x : Fin n) :
    List (Fin (n + ((transParam c) t).natAbs)) :=
  let s := (transParam c) t
  let m := s.natAbs
  let k := if 0 ≤ s then c.sizeUpTo (t.1 + 1) else c.sizeUpTo t.1 - m
  if x.1 < k then
    [⟨x.1, by omega⟩]
  else if k ≤ x.1 ∧ x.1 < k + m ∧ 0 < s then
    [⟨x.1, by omega⟩, ⟨x.1 + m, by omega⟩]
  else if k ≤ x.1 ∧ x.1 < k + m ∧ s < 0 then
    [⟨x.1 + m, by omega⟩, ⟨x.1, by omega⟩]
  else
    [⟨x.1 + m, by omega⟩]

/-- Piecewise formula for `dietSubst c t x` in terms of `dietSubstCutoff c t`. -/
lemma dietSubst_apply {n : ℕ} (c : Composition n) (t : Fin c.length) (x : Fin n) :
    dietSubst c t x =
      if x.1 < dietSubstCutoff c t then
        [⟨x.1, by omega⟩]
      else if dietSubstCutoff c t ≤ x.1 ∧
          x.1 < dietSubstCutoff c t + ((transParam c) t).natAbs ∧ 0 < (transParam c) t then
        [⟨x.1, by omega⟩, ⟨x.1 + ((transParam c) t).natAbs, by omega⟩]
      else if dietSubstCutoff c t ≤ x.1 ∧
          x.1 < dietSubstCutoff c t + ((transParam c) t).natAbs ∧ (transParam c) t < 0 then
        [⟨x.1 + ((transParam c) t).natAbs, by omega⟩, ⟨x.1, by omega⟩]
      else
        [⟨x.1 + ((transParam c) t).natAbs, by omega⟩] := rfl

private lemma mem_dietSubst_iff {n : ℕ} (c : Composition n) (t : Fin c.length)
    (x : Fin n) (y : Fin (n + ((transParam c) t).natAbs)) :
    y ∈ dietSubst c t x ↔
      (y.1 < dietSubstCutoff c t + ((transParam c) t).natAbs ∧ x.1 = y.1) ∨
        (dietSubstCutoff c t + ((transParam c) t).natAbs ≤ y.1 ∧
          x.1 + ((transParam c) t).natAbs = y.1) := by
  rw [dietSubst_apply]
  set s := (transParam c) t
  set m := s.natAbs
  set k := dietSubstCutoff c t
  split_ifs with h1 h2 h3
  · simp only [List.mem_singleton, Fin.ext_iff]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega
  · simp only [List.mem_singleton, Fin.ext_iff]
    have hkm : k + m ≤ x.1 := by
      by_contra hlt
      rcases lt_trichotomy s 0 with hneg | hzero | hpos
      · exact h3 ⟨by omega, by omega, hneg⟩
      · have hm0 : m = 0 := by simp [m, hzero]
        omega
      · exact h2 ⟨by omega, by omega, hpos⟩
    omega

/-- The substitution $\psi_t$ forms a non-erasing word partition of
`Fin (n + ((transParam c) t).natAbs)`. -/
theorem dietSubst_isWordPartition {n : ℕ} (c : Composition n) (t : Fin c.length) :
    IsWordPartition (dietSubst c t) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x₁ x₂ hne y hy₁ hy₂ ↦ ?_, fun y ↦ ?_⟩
  · rw [dietSubst_apply]
    split_ifs <;> simp
  · rw [dietSubst_apply]
    split_ifs with h1 h2 h3
    · simp
    · have hm : 0 < ((transParam c) t).natAbs := Int.natAbs_pos.mpr (by omega)
      rw [List.nodup_cons]
      simp only [List.mem_singleton, Fin.ext_iff, List.nodup_singleton, and_true]
      omega
    · have hm : 0 < ((transParam c) t).natAbs := Int.natAbs_pos.mpr (by omega)
      rw [List.nodup_cons]
      simp only [List.mem_singleton, Fin.ext_iff, List.nodup_singleton, and_true]
      omega
    · simp
  · rw [mem_dietSubst_iff] at hy₁ hy₂
    apply hne
    apply Fin.ext
    omega
  · have hle := dietSubstCutoff_add_natAbs_le c t
    have hy_lt := y.isLt
    by_cases hy : y.1 < dietSubstCutoff c t + ((transParam c) t).natAbs
    · refine ⟨⟨y.1, by omega⟩, ?_⟩
      rw [mem_dietSubst_iff]
      exact Or.inl ⟨hy, rfl⟩
    · refine ⟨⟨y.1 - ((transParam c) t).natAbs, by omega⟩, ?_⟩
      rw [mem_dietSubst_iff]
      exact Or.inr ⟨by omega, by dsimp only; omega⟩

private lemma dietSubst_head_val_of_nonneg {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hs : 0 ≤ (transParam c) t) (z : Fin n) :
    (((dietSubst c t z)[0]'(List.length_pos_of_ne_nil
      ((dietSubst_isWordPartition c t).nonempty z)) : Fin _) : ℕ) =
      if z.1 < n - c.sizeUpTo t.1 then z.1 else z.1 + ((transParam c) t).natAbs := by
  have hkm := dietSubstCutoff_add_natAbs_eq c t
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)] at hkm
  have hw := dietSubst_apply c t z
  split_ifs at hw with h1 h2 h3
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))).symm
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))).symm
  · omega
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    by_cases hlt : z.1 < n - c.sizeUpTo t.1
    · have hs0 : (transParam c) t = 0 := by
        by_contra hne0
        have hpos : 0 < (transParam c) t := lt_of_le_of_ne hs (Ne.symm hne0)
        exact h2 ⟨by omega, by omega, hpos⟩
      have hm0 : ((transParam c) t).natAbs = 0 := by simp [hs0]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hm0, add_zero]
    · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hlt).symm

private lemma dietSubst_head_val_of_neg {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hs : (transParam c) t < 0) (z : Fin n) :
    (((dietSubst c t z)[0]'(List.length_pos_of_ne_nil
      ((dietSubst_isWordPartition c t).nonempty z)) : Fin _) : ℕ) =
      if z.1 < n - c.sizeUpTo (t.1 + 1) then z.1 else z.1 + ((transParam c) t).natAbs := by
  have hk := dietSubstCutoff_of_neg c t hs
  have hw := dietSubst_apply c t z
  split_ifs at hw with h1 h2 h3
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))).symm
  · omega
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm

private lemma dietPerm_addBlock_val_lt {n : ℕ} (c : Composition n) (t : Fin c.length) (m : ℕ)
    {y : Fin (n + m)} (hy : y.1 < c.sizeUpTo t.1) :
    (((dietPerm ((addBlock c) t m)) y : ℕ) : ℤ) =
      (((dietPerm c) ⟨y.1, lt_of_lt_of_le hy (c.sizeUpTo_le _)⟩ : ℕ) : ℤ) + m := by
  set x : Fin n := ⟨y.1, lt_of_lt_of_le hy (c.sizeUpTo_le _)⟩
  set i := c.index x
  have hge : c.sizeUpTo i.1 ≤ x.1 := c.sizeUpTo_index_le x
  have hlt : x.1 < c.sizeUpTo (i.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x
  have hit : i.1 < t.1 := by
    by_contra hnot
    have hle : c.sizeUpTo t.1 ≤ c.sizeUpTo i.1 := c.monotone_sizeUpTo (by omega)
    exact absurd hy (by dsimp only [x] at hge; omega)
  have hi' : i.1 < ((addBlock c) t m).length := by
    rw [(addBlock_length c) t m]; exact i.isLt
  have hymem : y ∈ (dietBlock ((addBlock c) t m)) ⟨i.1, hi'⟩ := by
    rw [mem_dietBlock_iff_le_lt, (addBlock_sizeUpTo_le c) t m hit.le,
      (addBlock_sizeUpTo_le c) t m (by dsimp only; omega)]
    exact ⟨hge, hlt⟩
  rw [(dietPerm_apply_of_mem_dietBlock ((addBlock c) t m)) hymem,
    (transParam_addBlock c) t m ⟨i.1, hi'⟩,
    ite_eq_left_iff.mpr (fun h ↦ absurd hit h), (dietPerm_apply_coe c) x]
  have hfin : (⟨(⟨i.1, hi'⟩ : Fin _).1, _⟩ : Fin c.length) = i := Fin.ext rfl
  have hidx_x : c.index x = i := rfl
  rw [hfin, hidx_x]
  have hx_val : (x : ℤ) = (y : ℤ) := rfl
  rw [hx_val]
  omega

private lemma dietPerm_addBlock_val_mid {n : ℕ} (c : Composition n) (t : Fin c.length) (m : ℕ)
    {y : Fin (n + m)} (hy1 : c.sizeUpTo t.1 ≤ y.1) (hy2 : y.1 < c.sizeUpTo (t.1 + 1) + m) :
    (((dietPerm ((addBlock c) t m)) y : ℕ) : ℤ) = (y.1 : ℤ) + (transParam c) t := by
  have ht' : t.1 < ((addBlock c) t m).length := by
    rw [(addBlock_length c) t m]; exact t.isLt
  have hymem : y ∈ (dietBlock ((addBlock c) t m)) ⟨t.1, ht'⟩ := by
    rw [mem_dietBlock_iff_le_lt, (addBlock_sizeUpTo_le c) t m le_rfl,
      (addBlock_sizeUpTo_gt c) t m (Nat.lt_succ_self _)]
    exact ⟨hy1, hy2⟩
  rw [(dietPerm_apply_of_mem_dietBlock ((addBlock c) t m)) hymem,
    (transParam_addBlock c) t m ⟨t.1, ht'⟩]
  simp

private lemma dietPerm_addBlock_val_ge {n : ℕ} (c : Composition n) (t : Fin c.length) (m : ℕ)
    {y : Fin (n + m)} (hy : c.sizeUpTo (t.1 + 1) + m ≤ y.1) :
    (((dietPerm ((addBlock c) t m)) y : ℕ) : ℤ) =
      (((dietPerm c) ⟨y.1 - m, by have := y.isLt; omega⟩ : ℕ) : ℤ) := by
  set x : Fin n := ⟨y.1 - m, by have := y.isLt; omega⟩
  set i := c.index x
  have hge : c.sizeUpTo i.1 ≤ x.1 := c.sizeUpTo_index_le x
  have hlt : x.1 < c.sizeUpTo (i.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x
  have hti : t.1 < i.1 := by
    by_contra hnot
    have hle : c.sizeUpTo (i.1 + 1) ≤ c.sizeUpTo (t.1 + 1) := c.monotone_sizeUpTo (by omega)
    dsimp only [x] at hlt
    omega
  have hi' : i.1 < ((addBlock c) t m).length := by
    rw [(addBlock_length c) t m]; exact i.isLt
  have hymem : y ∈ (dietBlock ((addBlock c) t m)) ⟨i.1, hi'⟩ := by
    rw [mem_dietBlock_iff_le_lt, (addBlock_sizeUpTo_gt c) t m hti,
      (addBlock_sizeUpTo_gt c) t m (by dsimp only; omega)]
    dsimp only [x] at hge hlt ⊢
    omega
  rw [(dietPerm_apply_of_mem_dietBlock ((addBlock c) t m)) hymem,
    (transParam_addBlock c) t m ⟨i.1, hi'⟩,
    ite_eq_right_iff.mpr (by dsimp only; omega),
    ite_eq_right_iff.mpr (by dsimp only; omega), (dietPerm_apply_coe c) x]
  have hfin : (⟨(⟨i.1, hi'⟩ : Fin _).1, _⟩ : Fin c.length) = i := Fin.ext rfl
  have hidx_x : c.index x = i := rfl
  rw [hfin, hidx_x]
  have hx_val : (x : ℤ) = (y : ℤ) - m := by
    change ((y.1 - m : ℕ) : ℤ) = (y.1 : ℤ) - m
    rw [Nat.cast_sub (by omega)]
  rw [hx_val]
  omega

/-- Substituting $\psi_t$ into the cycles of $T_\lambda$ yields
$T_{(\lambda_1, \dots, \lambda_t + |s_t|, \dots, \lambda_r)}$. -/
theorem substPerm_dietPerm_dietSubst {n : ℕ} (c : Composition n) (t : Fin c.length) :
    substPerm (dietPerm c) (dietSubst_isWordPartition c t) =
      dietPerm ((addBlock c) t ((transParam c) t).natAbs) := by
  let hφ := dietSubst_isWordPartition c t
  let s := (transParam c) t
  let m := s.natAbs
  let k := dietSubstCutoff c t
  ext y
  obtain ⟨x, hy⟩ := hφ.cover y
  set z := (dietPerm c) x
  set i := c.index x
  have hzb : n - c.sizeUpTo (i.1 + 1) ≤ z.1 ∧ z.1 < n - c.sizeUpTo i.1 :=
    dietPerm_val_bounds c x
  have hle_t0 : c.sizeUpTo t.1 ≤ n := c.sizeUpTo_le _
  have hle_t1 : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
  have hle_i0 : c.sizeUpTo i.1 ≤ n := c.sizeUpTo_le _
  have hle_i1 : c.sizeUpTo (i.1 + 1) ≤ n := c.sizeUpTo_le _
  have hz_coe : ((z : ℕ) : ℤ) = (x : ℤ) + (transParam c) i := (dietPerm_apply_coe c) x
  have hx_ge : c.sizeUpTo i.1 ≤ x.1 := c.sizeUpTo_index_le x
  have hx_lt : x.1 < c.sizeUpTo (i.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x
  have hx_lt_n : x.1 < n := x.isLt
  apply Nat.cast_injective (R := ℤ)
  rcases le_or_gt 0 s with hs | hs
  · have hhead := dietSubst_head_val_of_nonneg c t hs z
    have hk_eq : k = c.sizeUpTo (t.1 + 1) := by
      change dietSubstCutoff c t = _
      rw [dietSubstCutoff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    have hkm_eq : k + m = n - c.sizeUpTo t.1 := by
      have h := dietSubstCutoff_add_natAbs_eq c t
      rwa [ite_eq_left_iff.mpr (fun h' ↦ absurd hs h')] at h
    have hm_int : (m : ℤ) = s := Int.natAbs_of_nonneg hs
    have hw := dietSubst_apply c t x
    change dietSubst c t x =
      if x.1 < k then [⟨x.1, _⟩]
      else if k ≤ x.1 ∧ x.1 < k + m ∧ 0 < s then [⟨x.1, _⟩, ⟨x.1 + m, _⟩]
      else if k ≤ x.1 ∧ x.1 < k + m ∧ s < 0 then [⟨x.1 + m, _⟩, ⟨x.1, _⟩]
      else [⟨x.1 + m, _⟩] at hw
    by_cases h1 : x.1 < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at hw
      rw [hw, List.mem_singleton] at hy
      subst hy
      rw [substPerm_singleton (dietPerm c) hφ hw, hhead]
      by_cases hxt : x.1 < c.sizeUpTo t.1
      · have hit : i.1 < t.1 := by
          by_contra hnot
          have := c.monotone_sizeUpTo (by omega : t.1 ≤ i.1)
          omega
        have hz_ge : n - c.sizeUpTo t.1 ≤ z.1 := by
          have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1)
          omega
        rw [ite_eq_right_iff.mpr (by omega), dietPerm_addBlock_val_lt c t m hxt]
        have hfx : (⟨x.1, lt_of_lt_of_le hxt (c.sizeUpTo_le _)⟩ : Fin n) = x := Fin.ext rfl
        rw [hfx, Nat.cast_add]
      · have hit_eq : i = t := by
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1); omega
          · have := c.monotone_sizeUpTo (by omega : t.1 + 1 ≤ i.1); omega
        have hz_lt : z.1 < n - c.sizeUpTo t.1 := by
          have : c.sizeUpTo t.1 ≤ c.sizeUpTo i.1 := by rw [hit_eq]
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h),
          dietPerm_addBlock_val_mid c t m (by dsimp only; omega) (by dsimp only; omega)]
        rw [hit_eq] at hz_coe
        dsimp only
        omega
    · by_cases h2 : k ≤ x.1 ∧ x.1 < k + m ∧ 0 < s
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hw
        have hti : t.1 < i.1 := by
          by_contra hnot
          have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1 + 1)
          omega
        have hz_lt : z.1 < n - c.sizeUpTo t.1 := by
          have := c.monotone_sizeUpTo (by omega : t.1 ≤ i.1)
          omega
        rw [hw] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [substPerm_pair_fst (dietPerm c) hφ hw,
            dietPerm_addBlock_val_mid c t m
              (by have := c.monotone_sizeUpTo (by omega : t.1 ≤ t.1 + 1); dsimp only; omega)
              (by dsimp only; omega)]
          dsimp only
          omega
        · rw [List.mem_singleton] at hy'
          subst hy'
          rw [substPerm_pair_snd (dietPerm c) hφ hw, hhead,
            ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h),
            dietPerm_addBlock_val_ge c t m (by dsimp only; omega)]
          have hfin : (⟨x.1 + m - m, by omega⟩ : Fin n) = x := Fin.ext (by simp)
          rw [hfin]
      · have hnot3 : ¬ (k ≤ x.1 ∧ x.1 < k + m ∧ s < 0) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3)] at hw
        have hkm_le : k + m ≤ x.1 := by
          by_contra hlt
          have hs0 : s = 0 := by omega
          have hm0 : m = 0 := by simp [m, hs0]
          omega
        have hti : t.1 < i.1 := by
          by_contra hnot
          have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1 + 1)
          omega
        have hz_lt : z.1 < n - c.sizeUpTo t.1 := by
          have := c.monotone_sizeUpTo (by omega : t.1 ≤ i.1)
          omega
        rw [hw, List.mem_singleton] at hy
        subst hy
        rw [substPerm_singleton (dietPerm c) hφ hw, hhead,
          ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h),
          dietPerm_addBlock_val_ge c t m (by dsimp only; omega)]
        have hfin : (⟨x.1 + m - m, by omega⟩ : Fin n) = x := Fin.ext (by simp)
        rw [hfin]
  · have hhead := dietSubst_head_val_of_neg c t hs z
    have hk_eq : k = n - c.sizeUpTo (t.1 + 1) := dietSubstCutoff_of_neg c t hs
    have hkm_eq : k + m = c.sizeUpTo t.1 := by
      have h := dietSubstCutoff_add_natAbs_eq c t
      rwa [ite_eq_right_iff.mpr (by omega)] at h
    have hm_int : (m : ℤ) = -s := Int.ofNat_natAbs_of_nonpos hs.le
    have hw := dietSubst_apply c t x
    change dietSubst c t x =
      if x.1 < k then [⟨x.1, _⟩]
      else if k ≤ x.1 ∧ x.1 < k + m ∧ 0 < s then [⟨x.1, _⟩, ⟨x.1 + m, _⟩]
      else if k ≤ x.1 ∧ x.1 < k + m ∧ s < 0 then [⟨x.1 + m, _⟩, ⟨x.1, _⟩]
      else [⟨x.1 + m, _⟩] at hw
    by_cases h1 : x.1 < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at hw
      have hxt : x.1 < c.sizeUpTo t.1 := by omega
      have hit : i.1 < t.1 := by
        by_contra hnot
        have := c.monotone_sizeUpTo (by omega : t.1 ≤ i.1)
        omega
      have hz_ge : n - c.sizeUpTo (t.1 + 1) ≤ z.1 := by
        have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1 + 1)
        omega
      rw [hw, List.mem_singleton] at hy
      subst hy
      rw [substPerm_singleton (dietPerm c) hφ hw, hhead,
        ite_eq_right_iff.mpr (by omega), dietPerm_addBlock_val_lt c t m hxt]
      have hfx : (⟨x.1, lt_of_lt_of_le hxt (c.sizeUpTo_le _)⟩ : Fin n) = x := Fin.ext rfl
      rw [hfx, Nat.cast_add]
    · by_cases h3 : k ≤ x.1 ∧ x.1 < k + m ∧ s < 0
      · have hnot2 : ¬ (k ≤ x.1 ∧ x.1 < k + m ∧ 0 < s) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
          ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)] at hw
        have hxt : x.1 < c.sizeUpTo t.1 := by omega
        have hit : i.1 < t.1 := by
          by_contra hnot
          have := c.monotone_sizeUpTo (by omega : t.1 ≤ i.1)
          omega
        have hz_ge : n - c.sizeUpTo (t.1 + 1) ≤ z.1 := by
          have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1 + 1)
          omega
        rw [hw] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [substPerm_pair_fst (dietPerm c) hφ hw,
            dietPerm_addBlock_val_mid c t m (by dsimp only; omega)
              (by have := c.monotone_sizeUpTo (by omega : t.1 ≤ t.1 + 1); dsimp only; omega)]
          dsimp only
          omega
        · rw [List.mem_singleton] at hy'
          subst hy'
          rw [substPerm_pair_snd (dietPerm c) hφ hw, hhead,
            ite_eq_right_iff.mpr (by omega), dietPerm_addBlock_val_lt c t m hxt]
          have hfx : (⟨x.1, lt_of_lt_of_le hxt (c.sizeUpTo_le _)⟩ : Fin n) = x := Fin.ext rfl
          rw [hfx, Nat.cast_add]
      · have hnot2 : ¬ (k ≤ x.1 ∧ x.1 < k + m ∧ 0 < s) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3)] at hw
        have hkm_le : k + m ≤ x.1 := by omega
        rw [hw, List.mem_singleton] at hy
        subst hy
        rw [substPerm_singleton (dietPerm c) hφ hw, hhead]
        by_cases hxt1 : x.1 < c.sizeUpTo (t.1 + 1)
        · have hit_eq : i = t := by
            apply Fin.ext
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1); omega
            · have := c.monotone_sizeUpTo (by omega : t.1 + 1 ≤ i.1); omega
          have hz_ge : n - c.sizeUpTo (t.1 + 1) ≤ z.1 := by
            rw [hit_eq] at hzb
            exact hzb.1
          rw [ite_eq_right_iff.mpr (by omega),
            dietPerm_addBlock_val_mid c t m (by dsimp only; omega) (by dsimp only; omega)]
          rw [hit_eq] at hz_coe
          dsimp only
          omega
        · have hti : t.1 < i.1 := by
            by_contra hnot
            have := c.monotone_sizeUpTo (by omega : i.1 + 1 ≤ t.1 + 1)
            omega
          have hz_lt : z.1 < n - c.sizeUpTo (t.1 + 1) := by
            have := c.monotone_sizeUpTo (by omega : t.1 + 1 ≤ i.1)
            omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h),
            dietPerm_addBlock_val_ge c t m (by dsimp only; omega)]
          have hfin : (⟨x.1 + m - m, by omega⟩ : Fin n) = x := Fin.ext (by simp)
          rw [hfin]

end DietSubstitution

section OrbitInvarianceAndDeletion

/-- $T_{(\lambda_1, \dots, \lambda_r)}$ and
$T_{(\lambda_1, \dots, \lambda_t + |s_t|, \dots, \lambda_r)}$ have the same number of orbits. -/
theorem orbitCount_dietPerm_addBlock {n : ℕ} (c : Composition n) (t : Fin c.length) :
    TauCeti.orbitCount (dietPerm ((addBlock c) t ((transParam c) t).natAbs)) =
      TauCeti.orbitCount (dietPerm c) := by
  rw [← substPerm_dietPerm_dietSubst c t, orbitCount_substPerm]

/-- If $|s_t| < \lambda_t$, subtracting $|s_t|$ from the $t$-th block preserves the number of
orbits of $T_\lambda$. -/
theorem orbitCount_dietPerm_subBlock {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hlt : ((transParam c) t).natAbs < c.blocksFun t) :
    TauCeti.orbitCount (dietPerm c) =
      TauCeti.orbitCount (dietPerm ((subBlock c) t ((transParam c) t).natAbs hlt)) := by
  let m := ((transParam c) t).natAbs
  let c₀ := (subBlock c) t m hlt
  let t₀ : Fin c₀.length := ⟨t.1, by rw [(subBlock_length c)]; exact t.isLt⟩
  have hblocks_add : ((addBlock c₀) t₀ m).blocks = c.blocks := by
    simp only [addBlock_blocks, c₀, subBlock_blocks]
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    rw [List.getElem_set, List.getElem_set]
    split_ifs with hj
    · subst hj
      have hbf : c₀.blocksFun t₀ = c.blocksFun t - m := by
        change (c.blocks.set t.1 (c.blocksFun t - m))[t.1]'(by simp) = _
        rw [List.getElem_set]
        simp
      rw [hbf]
      change c.blocks[t.1] - m + m = c.blocks[t.1]
      exact Nat.sub_add_cancel hlt.le
    · rfl
  have htp_eq : (transParam c₀) t₀ = (transParam c) t := by
    let c₁ := (addBlock c₀) t₀ m
    have hblocks_c1 : c₁.blocks = c.blocks := hblocks_add
    have ht₁ : t.1 < c₁.length := by
      rw [← c₁.blocks_length, hblocks_c1, c.blocks_length]; exact t.isLt
    have h1 : (transParam c₁) ⟨t.1, ht₁⟩ = (transParam c₀) t₀ := by
      rw [(transParam_addBlock c₀) t₀ m ⟨t.1, ht₁⟩]
      simp [t₀]
    have hn₁ : n - m + m = n := Nat.sub_add_cancel (hlt.le.trans (c.blocksFun_le t))
    have h2 : (transParam c₁) ⟨t.1, ht₁⟩ = (transParam c) t := by
      rw [(transParam_eq_sub_sizeUpTo c₁), (transParam_eq_sub_sizeUpTo c)]
      have hsz1 : c₁.sizeUpTo t.1 = c.sizeUpTo t.1 := by
        simp only [Composition.sizeUpTo]; rw [hblocks_c1]
      have hsz2 : c₁.sizeUpTo (t.1 + 1) = c.sizeUpTo (t.1 + 1) := by
        simp only [Composition.sizeUpTo]; rw [hblocks_c1]
      dsimp only at hsz1 hsz2 ⊢
      rw [hsz1, hsz2, hn₁]
    exact h1.symm.trans h2
  have hblocks_full : ((addBlock c₀) t₀ ((transParam c₀) t₀).natAbs).blocks = c.blocks := by
    rw [htp_eq]
    exact hblocks_add
  rw [orbitCount_dietPerm_eq_of_blocks_eq hblocks_full.symm, orbitCount_dietPerm_addBlock c₀ t₀]

private def eraseMidpointSubst {n : ℕ} (c : Composition n) (t : Fin c.length)
    (u : Fin (n - c.blocksFun t)) : List (Fin n) :=
  let p := c.sizeUpTo t.1
  let m := c.blocksFun t
  have hm_le : m ≤ n := c.blocksFun_le t
  have hu_lt : u.1 < n - m := u.isLt
  if u.1 < p then
    [⟨u.1, by omega⟩]
  else if u.1 < p + m then
    [⟨u.1, by omega⟩, ⟨u.1 + m, by omega⟩]
  else
    [⟨u.1 + m, by omega⟩]

private lemma eraseMidpointSubst_apply {n : ℕ} (c : Composition n) (t : Fin c.length)
    (u : Fin (n - c.blocksFun t)) :
    eraseMidpointSubst c t u =
      if u.1 < c.sizeUpTo t.1 then
        [⟨u.1, by have := c.blocksFun_le t; have := u.isLt; omega⟩]
      else if u.1 < c.sizeUpTo t.1 + c.blocksFun t then
        [⟨u.1, by have := c.blocksFun_le t; have := u.isLt; omega⟩,
          ⟨u.1 + c.blocksFun t, by have := c.blocksFun_le t; have := u.isLt; omega⟩]
      else
        [⟨u.1 + c.blocksFun t, by have := c.blocksFun_le t; have := u.isLt; omega⟩] := rfl

private lemma mem_eraseMidpointSubst_iff {n : ℕ} (c : Composition n) (t : Fin c.length)
    (u : Fin (n - c.blocksFun t)) (y : Fin n) :
    y ∈ eraseMidpointSubst c t u ↔
      (y.1 < c.sizeUpTo t.1 + c.blocksFun t ∧ u.1 = y.1) ∨
        (c.sizeUpTo t.1 + c.blocksFun t ≤ y.1 ∧ u.1 + c.blocksFun t = y.1) := by
  rw [eraseMidpointSubst_apply]
  split_ifs with h1 h2
  · simp only [List.mem_singleton, Fin.ext_iff]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega
  · simp only [List.mem_singleton, Fin.ext_iff]
    omega

private lemma eraseMidpointSubst_isWordPartition {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hs : (transParam c) t = (c.blocksFun t : ℤ)) :
    IsWordPartition (eraseMidpointSubst c t) := by
  have hmid : 2 * c.sizeUpTo (t.1 + 1) = n := ((transParam_eq_blocksFun_iff c) t).mp hs
  have hsz := (sizeUpTo_add_blocksFun c) t
  have hm_pos : 0 < c.blocksFun t := c.one_le_blocksFun t
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u₁ u₂ hne y hy₁ hy₂ ↦ ?_, fun y ↦ ?_⟩
  · rw [eraseMidpointSubst_apply]
    split_ifs <;> simp
  · rw [eraseMidpointSubst_apply]
    split_ifs with h1 h2
    · simp
    · rw [List.nodup_cons]
      simp only [List.mem_singleton, Fin.ext_iff, List.nodup_singleton, and_true]
      omega
    · simp
  · rw [mem_eraseMidpointSubst_iff] at hy₁ hy₂
    apply hne
    apply Fin.ext
    omega
  · have hy_lt := y.isLt
    by_cases hy : y.1 < c.sizeUpTo t.1 + c.blocksFun t
    · refine ⟨⟨y.1, by omega⟩, ?_⟩
      rw [mem_eraseMidpointSubst_iff]
      exact Or.inl ⟨hy, rfl⟩
    · refine ⟨⟨y.1 - c.blocksFun t, by omega⟩, ?_⟩
      rw [mem_eraseMidpointSubst_iff]
      exact Or.inr ⟨by omega, by dsimp only; omega⟩

private lemma eraseMidpointSubst_head_val {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hs : (transParam c) t = (c.blocksFun t : ℤ)) (z : Fin (n - c.blocksFun t)) :
    (((eraseMidpointSubst c t z)[0]'(List.length_pos_of_ne_nil
      ((eraseMidpointSubst_isWordPartition c t hs).nonempty z)) : Fin n) : ℕ) =
      if z.1 < c.sizeUpTo t.1 + c.blocksFun t then z.1 else z.1 + c.blocksFun t := by
  have hw := eraseMidpointSubst_apply c t z
  split_ifs at hw with h1 h2
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))).symm
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)).symm
  · rw [getElem_zero_of_eq_cons hw]
    dsimp only
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h h2).symm

private lemma substPerm_dietPerm_eraseBlock_pos {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hs : (transParam c) t = (c.blocksFun t : ℤ)) :
    substPerm (dietPerm ((eraseBlock c) t)) (eraseMidpointSubst_isWordPartition c t hs) =
      dietPerm c := by
  let c' := (eraseBlock c) t
  let hφ := eraseMidpointSubst_isWordPartition c t hs
  let p := c.sizeUpTo t.1
  let m := c.blocksFun t
  have hmid : 2 * c.sizeUpTo (t.1 + 1) = n := ((transParam_eq_blocksFun_iff c) t).mp hs
  have hsz : p + m = c.sizeUpTo (t.1 + 1) := (sizeUpTo_add_blocksFun c) t
  ext y
  obtain ⟨u, hy⟩ := hφ.cover y
  set z := (dietPerm c') u
  set i' := c'.index u
  have hzb : (n - m) - c'.sizeUpTo (i'.1 + 1) ≤ z.1 ∧ z.1 < (n - m) - c'.sizeUpTo i'.1 :=
    dietPerm_val_bounds c' u
  have hle_c'0 : c'.sizeUpTo i'.1 ≤ n - m := c'.sizeUpTo_le _
  have hle_c'1 : c'.sizeUpTo (i'.1 + 1) ≤ n - m := c'.sizeUpTo_le _
  have hz_coe : ((z : ℕ) : ℤ) = (u : ℤ) + (transParam c') i' := (dietPerm_apply_coe c') u
  have hu_ge : c'.sizeUpTo i'.1 ≤ u.1 := c'.sizeUpTo_index_le u
  have hu_lt : u.1 < c'.sizeUpTo (i'.1 + 1) := by
    simpa [Nat.succ_eq_add_one] using c'.lt_sizeUpTo_index_succ u
  have hhead : ((eraseMidpointSubst c t z)[0]'(List.length_pos_of_ne_nil (hφ.nonempty z))).1 =
      if z.1 < p + m then z.1 else z.1 + m :=
    eraseMidpointSubst_head_val c t hs z
  have hw := eraseMidpointSubst_apply c t u
  change eraseMidpointSubst c t u =
      if u.1 < p then [⟨u.1, _⟩]
      else if u.1 < p + m then [⟨u.1, _⟩, ⟨u.1 + m, _⟩]
      else [⟨u.1 + m, _⟩] at hw
  have hsz_t : c'.sizeUpTo t.1 = p := (eraseBlock_sizeUpTo_le c) t le_rfl
  apply Nat.cast_injective (R := ℤ)
  by_cases h1 : u.1 < p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at hw
    have hit : i'.1 < t.1 := by
      by_contra hnot
      have hge_t : c'.sizeUpTo t.1 ≤ c'.sizeUpTo i'.1 := c'.monotone_sizeUpTo (by omega)
      omega
    have hz_ge : p + m ≤ z.1 := by
      have hle_sz : c'.sizeUpTo (i'.1 + 1) ≤ c'.sizeUpTo t.1 := c'.monotone_sizeUpTo hit
      omega
    have hymem : (⟨u.1, by have := c.blocksFun_le t; have := u.isLt; omega⟩ : Fin n) ∈
        (dietBlock c) ⟨i'.1, Nat.lt_trans hit t.isLt⟩ := by
      rw [mem_dietBlock_iff_le_lt]
      have hsz1 : c'.sizeUpTo i'.1 = c.sizeUpTo i'.1 := (eraseBlock_sizeUpTo_le c) t hit.le
      have hsz2 : c'.sizeUpTo (i'.1 + 1) = c.sizeUpTo (i'.1 + 1) :=
        (eraseBlock_sizeUpTo_le c) t (by omega : i'.1 + 1 ≤ t.1)
      dsimp only
      omega
    rw [hw, List.mem_singleton] at hy
    subst hy
    rw [substPerm_singleton (dietPerm c') hφ hw, hhead, ite_eq_right_iff.mpr (by omega),
      (dietPerm_apply_of_mem_dietBlock c) hymem]
    have htp_lt : (transParam c') i' =
        (transParam c) ⟨i'.1, Nat.lt_trans hit t.isLt⟩ - (m : ℤ) :=
      (transParam_eraseBlock_lt c) t i' hit
    rw [htp_lt] at hz_coe
    dsimp only
    omega
  · have hti : t.1 ≤ i'.1 := by
      by_contra hlt
      have hle_sz : c'.sizeUpTo (i'.1 + 1) ≤ c'.sizeUpTo t.1 :=
        c'.monotone_sizeUpTo (by omega : i'.1 + 1 ≤ t.1)
      omega
    have hz_lt : z.1 < p + m := by
      have hge_sz : c'.sizeUpTo t.1 ≤ c'.sizeUpTo i'.1 := c'.monotone_sizeUpTo hti
      omega
    have hi_succ : i'.1 + 1 < c.length := by
      have hlen : c'.length = c.length - 1 := (eraseBlock_length c) t
      have := i'.isLt
      have := t.isLt
      omega
    have hum_mem :
        (⟨u.1 + m, by have := c.blocksFun_le t; have := u.isLt; omega⟩ : Fin n) ∈
          (dietBlock c) ⟨i'.1 + 1, hi_succ⟩ := by
      rw [mem_dietBlock_iff_le_lt]
      have hsz1 : c'.sizeUpTo i'.1 = c.sizeUpTo (i'.1 + 1) - m :=
        (eraseBlock_sizeUpTo_gt c) t hti
      have hsz2 : c'.sizeUpTo (i'.1 + 1) = c.sizeUpTo (i'.1 + 1 + 1) - m :=
        (eraseBlock_sizeUpTo_gt c) t (by omega : t.1 ≤ i'.1 + 1)
      have hm_le1 : m ≤ c.sizeUpTo (i'.1 + 1) := by
        have := c.monotone_sizeUpTo (by omega : t.1 + 1 ≤ i'.1 + 1)
        omega
      have hm_le2 : m ≤ c.sizeUpTo (i'.1 + 1 + 1) :=
        hm_le1.trans (c.monotone_sizeUpTo (by omega))
      dsimp only
      omega
    have hum_diet := (dietPerm_apply_of_mem_dietBlock c) hum_mem
    have htp_ge : (transParam c') i' = (transParam c) ⟨i'.1 + 1, hi_succ⟩ + (m : ℤ) :=
      (transParam_eraseBlock_ge c) t i' hti
    by_cases h2 : u.1 < p + m
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hw
      rw [hw] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hut_mem :
            (⟨u.1, by have := c.blocksFun_le t; have := u.isLt; omega⟩ : Fin n) ∈
              (dietBlock c) t := by
          rw [mem_dietBlock_iff_le_lt]
          dsimp only
          omega
        rw [substPerm_pair_fst (dietPerm c') hφ hw,
          (dietPerm_apply_of_mem_dietBlock c) hut_mem, hs]
        dsimp only
        omega
      · rw [List.mem_singleton] at hy'
        subst hy'
        rw [substPerm_pair_snd (dietPerm c') hφ hw, hhead,
          ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h), hum_diet]
        rw [htp_ge] at hz_coe
        dsimp only at hum_diet hz_coe ⊢
        omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hw
      rw [hw, List.mem_singleton] at hy
      subst hy
      rw [substPerm_singleton (dietPerm c') hφ hw, hhead,
        ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h), hum_diet]
      rw [htp_ge] at hz_coe
      dsimp only at hum_diet hz_coe ⊢
      omega

private lemma eraseIdx_reverse {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l.reverse.eraseIdx (l.length - 1 - k) = (l.eraseIdx k).reverse := by
  have hk_rev : l.length - 1 - k < l.reverse.length := by
    rw [List.length_reverse]; omega
  have hlen_lhs : (l.reverse.eraseIdx (l.length - 1 - k)).length = l.length - 1 := by
    rw [List.length_eraseIdx_of_lt hk_rev, List.length_reverse]
  have hlen_rhs : (l.eraseIdx k).reverse.length = l.length - 1 := by
    rw [List.length_reverse, List.length_eraseIdx_of_lt hk]
  apply List.ext_getElem (hlen_lhs.trans hlen_rhs.symm)
  intro j hj₁ hj₂
  have hj_lt : j < l.length - 1 := hlen_lhs ▸ hj₁
  rw [List.getElem_reverse]
  have hidx_er : (l.eraseIdx k).length - 1 - j = l.length - 2 - j := by
    rw [List.length_eraseIdx_of_lt hk]; omega
  simp only [hidx_er]
  by_cases hjk : j < l.length - 1 - k
  · rw [List.getElem_eraseIdx_of_lt hj₁ hjk, List.getElem_reverse,
      List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hk]; omega) (by omega)]
    congr 1
    omega
  · rw [List.getElem_eraseIdx_of_ge hj₁ (by omega), List.getElem_reverse,
      List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hk]; omega) (by omega)]
    congr 1
    omega

/-- Boundary case $|s_t| = \lambda_t$: deleting the $t$-th block preserves the number of orbits of
$T_\lambda$. -/
theorem orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq {n : ℕ} (c : Composition n)
    (t : Fin c.length) (heq : |(transParam c) t| = (c.blocksFun t : ℤ)) :
    TauCeti.orbitCount (dietPerm c) = TauCeti.orbitCount (dietPerm ((eraseBlock c) t)) := by
  rcases le_or_gt 0 ((transParam c) t) with hs | hs
  · rw [abs_of_nonneg hs] at heq
    rw [← substPerm_dietPerm_eraseBlock_pos c t heq, orbitCount_substPerm]
  · rw [abs_of_neg hs] at heq
    set t_rev : Fin c.reverse.length := Fin.cast c.length_reverse.symm (Fin.rev t)
    have ht_rev_val : t_rev.1 = c.length - 1 - t.1 := by
      simp only [t_rev, Fin.val_cast, Fin.val_rev]
      omega
    have ht_rev_lt : t_rev.1 < c.blocks.reverse.length := by
      rw [List.length_reverse, c.blocks_length]
      exact c.length_reverse ▸ t_rev.isLt
    have hbf_rev : c.reverse.blocksFun t_rev = c.blocksFun t := by
      change c.blocks.reverse[t_rev.1]'ht_rev_lt = c.blocks[t.1]
      rw [List.getElem_reverse]
      congr 1
      rw [ht_rev_val, c.blocks_length]
      have := t.isLt
      omega
    have htp_rev : (transParam c.reverse) t_rev = (c.reverse.blocksFun t_rev : ℤ) := by
      rw [(transParam_reverse c) t_rev]
      have hfin : Fin.rev (Fin.cast c.length_reverse t_rev) = t := by
        ext; simp [t_rev]
      rw [hfin, hbf_rev]
      omega
    have hblocks_er : ((eraseBlock c.reverse) t_rev).blocks =
        ((eraseBlock c) t).reverse.blocks := by
      change c.blocks.reverse.eraseIdx t_rev.1 = (c.blocks.eraseIdx t.1).reverse
      have her := eraseIdx_reverse c.blocks t.1 t.isLt
      rw [c.blocks_length] at her
      rwa [ht_rev_val]
    rw [← orbitCount_dietPerm_reverse c,
      ← substPerm_dietPerm_eraseBlock_pos c.reverse t_rev htp_rev, orbitCount_substPerm,
      orbitCount_dietPerm_eq_of_blocks_eq hblocks_er, orbitCount_dietPerm_reverse]

end OrbitInvarianceAndDeletion

section MainAlgorithm

/-- The recursive function `dietOrbitRec` counts the number of orbits of the symmetric discrete
interval exchange $T_\lambda$. -/
theorem dietOrbitRec_eq_orbitCount {n : ℕ} (c : Composition n) :
    dietOrbitRec ⟨n, c⟩ = TauCeti.orbitCount (dietPerm c) := by
  refine WellFounded.induction wellFounded_shortlexLT ⟨n, c⟩
    (C := fun a : Σ m, Composition m ↦ dietOrbitRec a = TauCeti.orbitCount (dietPerm a.2)) ?_
  rintro ⟨m, d⟩ ih
  dsimp only at ih ⊢
  by_cases hd0 : d.length = 0
  · have hm0 : m = 0 := by
      rcases d with ⟨blocks, hpos, hsum⟩
      cases blocks with
      | nil => simpa using hsum.symm
      | cons b bs => simp at hd0
    subst hm0
    rw [dietOrbitRec_zero, TauCeti.orbitCount_def]
    have hempty : IsEmpty (Quotient (SameCycle.setoid (dietPerm d))) :=
      ⟨fun q ↦ Quotient.inductionOn q fun x ↦ Fin.elim0 x⟩
    exact (@Nat.card_of_isEmpty _ hempty).symm
  · by_cases hd1 : d.length = 1
    · rw [dietOrbitRec_length_one d hd1]
      have hbf_eq : d.blocksFun ⟨0, by omega⟩ = m := by
        have h1 := d.sizeUpTo_succ (by omega : 0 < d.length)
        have h2 : d.sizeUpTo 1 = m := by
          rw [← hd1]
          exact d.sizeUpTo_length
        rw [d.sizeUpTo_zero] at h1
        simp only [zero_add] at h1
        exact h1.symm.trans h2
      have hdiet_one : dietPerm d = 1 := by
        ext x
        have hidx : d.index x = ⟨0, by omega⟩ := by
          ext
          have := (d.index x).isLt
          omega
        have htp0 : (transParam d) ⟨0, by omega⟩ = 0 := by
          rw [(transParam_eq_sub_sizeUpTo d)]
          have h2 : d.sizeUpTo 1 = m := by rw [← hd1]; exact d.sizeUpTo_length
          dsimp only
          rw [d.sizeUpTo_zero, h2]
          omega
        have hz := (dietPerm_apply_coe d) x
        rw [hidx, htp0, add_zero] at hz
        exact Int.ofNat.inj hz
      rw [hbf_eq, hdiet_one, TauCeti.orbitCount_one, Nat.card_fin]
    · have hd2 : 2 ≤ d.length := by omega
      set t := (pivotIndex d) (by omega)
      by_cases hs0 : (transParam d) t = 0
      · rw [dietOrbitRec_of_transParam_eq_zero d hd2 hs0,
          ih ⟨m - d.blocksFun t, (eraseBlock d) t⟩ (shortlexLT_eraseBlock d t),
          orbitCount_dietPerm_of_transParam_eq_zero d t hs0]
      · by_cases hseq : |(transParam d) t| = (d.blocksFun t : ℤ)
        · rw [dietOrbitRec_of_abs_eq d hd2 hs0 hseq,
            ih ⟨m - d.blocksFun t, (eraseBlock d) t⟩ (shortlexLT_eraseBlock d t),
            orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq d t hseq]
        · have hlt : ((transParam d) t).natAbs < d.blocksFun t :=
            natAbs_lt_of_abs_le_of_ne ((abs_transParam_pivotIndex_le d) (by omega)) hseq
          have hpos : 0 < ((transParam d) t).natAbs := Int.natAbs_pos.mpr hs0
          rw [dietOrbitRec_of_abs_lt d hd2 hs0 hlt,
            ih ⟨m - ((transParam d) t).natAbs, (subBlock d) t ((transParam d) t).natAbs hlt⟩
              (shortlexLT_subBlock d t hpos hlt),
            orbitCount_dietPerm_subBlock d t hlt]

/-- A symmetric discrete interval exchange is minimal (circular) if and only if
`dietOrbitRec ⟨n, c⟩ = 1`. -/
theorem isCircular_iff_dietOrbitRec_eq_one {n : ℕ} (c : Composition n) :
    IsCircular c ↔ dietOrbitRec ⟨n, c⟩ = 1 := by
  rw [isCircular_iff, dietOrbitRec_eq_orbitCount]

end MainAlgorithm

section WorkedExamples

/-- The composition $(2, 1, 2, 1)$ of $6$, witnessing two simultaneous pivot indices. -/
def comp2121 : Composition 6 where
  blocks := [2, 1, 2, 1]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- For $(2, 1, 2, 1)$, exactly two indices $t$ satisfy $|s_t| \le \lambda_t$ (namely $t = 1$ and
$t = 2$ in 0-indexed coordinates). -/
theorem card_filter_abs_transParam_le_comp2121 :
    (Finset.univ.filter
      fun t : Fin comp2121.length ↦
        |(transParam comp2121) t| ≤ (comp2121.blocksFun t : ℤ)).card = 2 := by
  have heq : (Finset.univ.filter
      fun t : Fin comp2121.length ↦
        |(transParam comp2121) t| ≤ (comp2121.blocksFun t : ℤ)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_transParam_le_iff_sizeUpTo,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    fin_cases t <;> simp [comp2121, Composition.sizeUpTo]
  rw [heq]
  decide

/-- The composition $(3, 2, 5)$ of $10$. -/
def comp325 : Composition 10 where
  blocks := [3, 2, 5]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- The composition $(3, 2, 4, 5)$ of $14$. -/
def comp3245 : Composition 14 where
  blocks := [3, 2, 4, 5]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- The third translation parameter (0-indexed $t = 2$) of $(3, 2, 4, 5)$ is $0$. -/
theorem transParam_comp3245_two : (transParam comp3245) ⟨2, by decide⟩ = 0 := by
  rw [transParam_eq_sub_sizeUpTo]
  simp [comp3245, Composition.sizeUpTo]

/-- $T_{(3, 2, 5)}$ has $1$ orbit (is circular). -/
theorem orbitCount_dietPerm_comp325 : TauCeti.orbitCount (dietPerm comp325) = 1 := by
  have hval : ∀ x : Fin 10, ((dietPerm comp325) x : ℕ) =
      if x.1 < 3 then x.1 + 7
      else if x.1 < 5 then x.1 + 2
      else x.1 - 5 := fun x ↦ by
    have hz := (dietPerm_apply_coe comp325) x
    split_ifs with h1 h2
    · have hi : comp325.index x = ⟨0, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp325, Composition.sizeUpTo]; omega
      have ht : (transParam comp325) ⟨0, by decide⟩ = 7 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp325, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
    · have hi : comp325.index x = ⟨1, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp325, Composition.sizeUpTo]; omega
      have ht : (transParam comp325) ⟨1, by decide⟩ = 2 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp325, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
    · have hi : comp325.index x = ⟨2, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp325, Composition.sizeUpTo]; omega
      have ht : (transParam comp325) ⟨2, by decide⟩ = -5 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp325, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
  have hnot : (dietPerm comp325).IsCycleNotation [[0, 7, 2, 9, 4, 6, 1, 8, 3, 5]] := by
    refine ⟨by decide, by decide, ?_⟩
    rw [List.map_singleton, List.prod_singleton]
    ext x
    rw [hval x]
    fin_cases x <;> decide
  have hparts := hnot.parts_partition_eq
  have hcard := Equiv.Perm.orbitCount_eq_card_parts_partition (dietPerm comp325)
  rw [hparts] at hcard
  simpa using hcard

/-- $T_{(3, 2, 4, 5)}$ has $5 = 4 + \gamma(T_{(3, 2, 5)})$ orbits. -/
theorem orbitCount_dietPerm_comp3245 : TauCeti.orbitCount (dietPerm comp3245) = 5 := by
  rw [orbitCount_dietPerm_of_transParam_eq_zero comp3245 ⟨2, by decide⟩ transParam_comp3245_two]
  have hbl : ((eraseBlock comp3245) ⟨2, by decide⟩).blocks = comp325.blocks := rfl
  have hbf : comp3245.blocksFun ⟨2, by decide⟩ = 4 := rfl
  rw [orbitCount_dietPerm_eq_of_blocks_eq hbl, orbitCount_dietPerm_comp325, hbf]

/-- The composition $(5, 1, 2)$ of $8$. -/
def comp512 : Composition 8 where
  blocks := [5, 1, 2]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- The composition $(5, 4, 2)$ of $11$. -/
def comp542 : Composition 11 where
  blocks := [5, 4, 2]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- For $(5, 1, 2)$ at index $t = 1$ (0-indexed), $s_t = -3$ and the cutoff is $k = 2$. -/
theorem transParam_and_cutoff_comp512 :
    (transParam comp512) ⟨1, by decide⟩ = -3 ∧
      dietSubstCutoff comp512 ⟨1, by decide⟩ = 2 := by
  have hs : (transParam comp512) ⟨1, by decide⟩ = -3 := by
    rw [transParam_eq_sub_sizeUpTo]
    simp [comp512, Composition.sizeUpTo]
  refine ⟨hs, ?_⟩
  rw [dietSubstCutoff_def, hs]
  simp [comp512, Composition.sizeUpTo]

/-- Cycle decomposition of $T_{(5, 1, 2)}$ (1-indexed $(1, 4, 7)(2, 5, 8)(3, 6)$, i.e.
0-indexed $(0, 3, 6)(1, 4, 7)(2, 5)$). -/
theorem isCycleNotation_dietPerm_comp512 :
    (dietPerm comp512).IsCycleNotation [[0, 3, 6], [1, 4, 7], [2, 5]] := by
  have hval : ∀ x : Fin 8, ((dietPerm comp512) x : ℕ) =
      if x.1 < 5 then x.1 + 3 else if x.1 < 6 then x.1 - 3 else x.1 - 6 := fun x ↦ by
    have hz := (dietPerm_apply_coe comp512) x
    split_ifs with h1 h2
    · have hi : comp512.index x = ⟨0, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp512, Composition.sizeUpTo]; omega
      have ht : (transParam comp512) ⟨0, by decide⟩ = 3 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp512, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
    · have hi : comp512.index x = ⟨1, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp512, Composition.sizeUpTo]; omega
      have ht : (transParam comp512) ⟨1, by decide⟩ = -3 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp512, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
    · have hi : comp512.index x = ⟨2, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp512, Composition.sizeUpTo]; omega
      have ht : (transParam comp512) ⟨2, by decide⟩ = -6 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp512, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
  refine ⟨by decide, by decide, ?_⟩
  rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
    List.prod_singleton]
  ext x
  rw [hval x]
  fin_cases x <;> decide

/-- Cycle decomposition of $T_{(5, 4, 2)}$ (1-indexed $(1, 7, 4, 10)(2, 8, 5, 11)(3, 9, 6)$, i.e.
0-indexed $(0, 6, 3, 9)(1, 7, 4, 10)(2, 8, 5)$). -/
theorem isCycleNotation_dietPerm_comp542 :
    (dietPerm comp542).IsCycleNotation [[0, 6, 3, 9], [1, 7, 4, 10], [2, 8, 5]] := by
  have hval : ∀ x : Fin 11, ((dietPerm comp542) x : ℕ) =
      if x.1 < 5 then x.1 + 6 else if x.1 < 9 then x.1 - 3 else x.1 - 9 := fun x ↦ by
    have hz := (dietPerm_apply_coe comp542) x
    split_ifs with h1 h2
    · have hi : comp542.index x = ⟨0, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp542, Composition.sizeUpTo]; omega
      have ht : (transParam comp542) ⟨0, by decide⟩ = 6 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp542, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
    · have hi : comp542.index x = ⟨1, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp542, Composition.sizeUpTo]; omega
      have ht : (transParam comp542) ⟨1, by decide⟩ = -3 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp542, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
    · have hi : comp542.index x = ⟨2, by decide⟩ := by
        rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
        simp [comp542, Composition.sizeUpTo]; omega
      have ht : (transParam comp542) ⟨2, by decide⟩ = -9 := by
        rw [transParam_eq_sub_sizeUpTo]; simp [comp542, Composition.sizeUpTo]
      rw [hi, ht] at hz; omega
  refine ⟨by decide, by decide, ?_⟩
  rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
    List.prod_singleton]
  ext x
  rw [hval x]
  fin_cases x <;> decide

/-- Applying $\psi_2$ (0-indexed $t = 1$) to $T_{(5, 1, 2)}$ yields $T_{(5, 4, 2)}$. -/
theorem substPerm_dietPerm_comp512 :
    (finCongr (by rw [transParam_and_cutoff_comp512.1]; rfl)).permCongr
        (substPerm (dietPerm comp512) (dietSubst_isWordPartition comp512 ⟨1, by decide⟩)) =
      dietPerm comp542 := by
  rw [substPerm_dietPerm_dietSubst]
  refine permCongr_finCongr_dietPerm _ ?_
  simp only [addBlock_blocks, transParam_and_cutoff_comp512.1]
  rfl

/-- Evaluating the recursive orbit-counting function $f$ on $(3, 5, 4, 2)$ gives $3$ orbits. -/
theorem dietOrbitRec_comp3542 : dietOrbitRec ⟨14, comp3542⟩ = 3 := by
  rw [dietOrbitRec_eq_orbitCount, orbitCount_dietPerm_comp3542]

end WorkedExamples

end Papers.arxiv_1810_13000

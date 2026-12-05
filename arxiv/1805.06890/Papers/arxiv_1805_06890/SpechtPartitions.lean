module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hales, "Walter Talbot's thesis",
   arXiv:1805.06890 (v1), https://arxiv.org/abs/1805.06890. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_06890.HermitianForms
public import TauCeti.RepresentationTheory.CharacterTable.Determined
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
public import TauCeti.RepresentationTheory.Symmetric.Standard

import TauCeti.CategoryTheory.Simple.Endomorphism
import TauCeti.RepresentationTheory.FDRep.Endomorphism
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Real Specht Modules, Partition Families, and the Standard Representation

This module formalizes the representation-theoretic core of Section 1 of Thomas Hales's synopsis
of Walter Talbot's 1934 thesis (`arXiv:1805.06890v1`, `talbot.tex:43-71`):

* Real Specht modules `spechtModuleℝ` (scalar extension of `TauCeti.spechtModule` to `ℝ`) together
  with the hook and Schreyer partition families `hookPartition` and `schreyerPartition`.
* Properties of the standard $(n - 1)$-dimensional complex representation
  $V = \{z \in \mathbb{C}^n \mid z_1 + \cdots + z_n = 0\}$ of $S_n$ and its real form
  $V_{\mathbb{R}} = \{x \in \mathbb{R}^n \mid x_1 + \cdots + x_n = 0\}$: dimensions, irreducibility
  for $n \ge 2$, equivalence with `TauCeti.standardRepresentation`, and identification of
  $V_{\mathbb{R}}$ with the real Specht module $S^{(n-1, 1)}_{\mathbb{R}}$.
* Decomposition of $\mathrm{Sym}^2(V_{\mathbb{R}})$, $\Lambda^2(V_{\mathbb{R}})$, and
  $\chi_{V_{\mathbb{R}}}^2$ for $n \ge 4$ via Young's rule:
  $$\mathrm{Sym}^2(V_{\mathbb{R}}) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{n-2, 2}, \qquad
    \Lambda^2(V_{\mathbb{R}}) \cong V_{n-2, 1, 1}.$$
* **Main Lemma (`hermitianFDRep_stdComplex_iso`, `talbot.tex:55-71`)**: for $n \ge 4$,
  $$\mathrm{Herm}(V) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{n-2, 2} \oplus V_{n-2, 1, 1}$$
  as real $S_n$-representations, together with the low-rank decompositions for $n = 2, 3$ and a
  non-vacuity dimension and simplicity witness at $n = 4$.

## Main declarations

* `Papers.arxiv_1805_06890.spechtModuleℝ`, `hookPartition`, `schreyerPartition`: real Specht
  modules and the partition families $(n - i, 1^i)$ and $(n - i, 2, 1^{i - 2})$.
* `Papers.arxiv_1805_06890.finrank_stdRealSubmodule`,
  `Papers.arxiv_1805_06890.finrank_stdComplexSubmodule`:
  $\dim V_{\mathbb{R}} = \dim V = n - 1$ for $n \ge 1$.
* `Papers.arxiv_1805_06890.stdComplexFDRep` and `Papers.arxiv_1805_06890.stdRealFDRep`:
  bundled `FDRep` objects for $V$ and $V_{\mathbb{R}}$.
* `Papers.arxiv_1805_06890.isRealForm_stdComplexRep`: `stdRealRep n` is a real form of
  `stdComplexRep n`.
* `Papers.arxiv_1805_06890.nonempty_equiv_stdRealRep_standardRepresentation`,
  `Papers.arxiv_1805_06890.isIrreducible_stdRealRep`,
  `Papers.arxiv_1805_06890.isIrreducible_stdComplexRep`, and
  `Papers.arxiv_1805_06890.nonempty_iso_stdRealFDRep_specht`: irreducibility and identification of
  $V_{\mathbb{R}}$ with $S^{(n-1, 1)}_{\mathbb{R}}$ for $n \ge 2$.
* `Papers.arxiv_1805_06890.hermitianStdComplexFDRep`,
  `Papers.arxiv_1805_06890.nonempty_iso_symBilin_stdReal`,
  `Papers.arxiv_1805_06890.nonempty_iso_altBilin_stdReal`, and
  `Papers.arxiv_1805_06890.hermitianFDRep_stdComplex_iso`: irreducible decompositions of
  $\mathrm{Sym}^2(V_{\mathbb{R}})$, $\Lambda^2(V_{\mathbb{R}})$, and $\mathrm{Herm}(V)$ for
  $n \ge 4$.
* `Papers.arxiv_1805_06890.hermitianFDRep_stdComplex_iso_two`,
  `Papers.arxiv_1805_06890.hermitianFDRep_stdComplex_iso_three`,
  `Papers.arxiv_1805_06890.finrank_hermitianFDRep_stdComplex_four`,
  `Papers.arxiv_1805_06890.finrank_specht_constituents_four`, and
  `Papers.arxiv_1805_06890.simple_specht_constituents_four`: low-rank boundary cases and $n = 4$
  non-vacuity witnesses.

## Source correspondence

* `talbot.tex:44-53`: `finrank_stdRealSubmodule`, `finrank_stdComplexSubmodule`,
  `stdComplexFDRep`, `stdRealFDRep`, `isRealForm_stdComplexRep`,
  `nonempty_equiv_stdRealRep_standardRepresentation`, `isIrreducible_stdRealRep`,
  `isIrreducible_stdComplexRep`, `nonempty_iso_stdRealFDRep_specht`.
* `talbot.tex:55-71`: `char_stdRealRep_sq_eq_sum_specht`, `char_altBilinRep_stdReal_eq_specht`,
  `char_symBilinRep_stdReal_eq_specht`, `nonempty_iso_symBilin_stdReal`,
  `nonempty_iso_altBilin_stdReal`, `hermitianFDRep_stdComplex_iso`.
-/

public section

namespace Papers.arxiv_1805_06890

open scoped TensorProduct BigOperators MonoidAlgebra Nat
open CategoryTheory CategoryTheory.Limits Module YoungDiagram

/-! ### Real Specht Modules, Hook Partitions, and Schreyer Partitions -/

section RealSpechtAndPartitions

/-- The real Specht module $\mathbb{R} \otimes_{\mathbb{Q}} S^\lambda$ associated to a partition
`lam` of `n`, defined as the scalar extension to `ℝ` of `TauCeti.spechtModule (R := ℚ) lam`. -/
noncomputable def spechtModuleℝ {n : ℕ} (lam : n.Partition) : FDRep ℝ (Equiv.Perm (Fin n)) :=
  FDRep.of (_root_.Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) lam).ρ)

/-- Unfolding equation for `spechtModuleℝ`. -/
theorem spechtModuleℝ_def {n : ℕ} (lam : n.Partition) :
    spechtModuleℝ lam =
      FDRep.of (_root_.Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) lam).ρ) :=
  (rfl)

/-- The character of `spechtModuleℝ lam` is the integer Specht character cast to `ℝ`. -/
@[simp]
theorem character_spechtModuleℝ_intCast {n : ℕ} (lam : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℝ lam).character σ = (TauCeti.spechtChar lam σ : ℝ) := by
  rw [spechtModuleℝ_def, ← FDRep.character_ρ]
  change (_root_.Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) lam).ρ).character σ = _
  rw [_root_.Representation.character_baseChange, FDRep.character_ρ, ← TauCeti.spechtChar_cast,
    eq_ratCast, Rat.cast_intCast]

/-- Scalar extension from `ℚ` to `ℝ` preserves the dimension of the Specht module. -/
@[simp]
theorem finrank_spechtModuleℝ {n : ℕ} (lam : n.Partition) :
    Module.finrank ℝ (spechtModuleℝ lam) =
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
  rw [spechtModuleℝ_def]
  exact Module.finrank_baseChange

/-- Every real Specht module `spechtModuleℝ lam` is simple in `FDRep ℝ (Equiv.Perm (Fin n))`. -/
instance instSimpleSpechtModuleℝ {n : ℕ} (lam : n.Partition) : Simple (spechtModuleℝ lam) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : ℝ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  apply CategoryTheory.simple_of_finrank_end_eq_one ℝ
  rw [← (End.linearEquiv (R := ℝ) (X := spechtModuleℝ lam)).finrank_eq,
    (spechtModuleℝ lam).endIntertwiningAlgEquiv.toLinearEquiv.finrank_eq,
    spechtModuleℝ_def,
    FDRep.of_ρ' (_root_.Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) lam).ρ),
    _root_.Representation.finrank_intertwiningMap_baseChange,
    (TauCeti.spechtModuleIntertwiningEndAlgEquiv lam).toLinearEquiv.finrank_eq,
    Module.finrank_self]

private theorem sort_replicate_one (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 :=
  List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ by
    rw [Multiset.mem_sort, Multiset.mem_replicate] at hx; exact hx.2⟩

private theorem filter_ne_zero_replicate_one (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).filter (· ≠ 0) = Multiset.replicate k 1 :=
  Multiset.filter_eq_self.mpr fun a ha ↦ by rw [Multiset.mem_replicate] at ha; omega

private theorem prod_Ico_sub_eq_factorial {a b : ℕ} (hab : a ≤ b) :
    ∏ x ∈ Finset.Ico a b, (b - x) = (b - a)! := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hr : ∀ n : ℕ, ∏ x ∈ Finset.range n, (n - x) = n ! := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm, ← ih]
      exact congrArg ((n + 1) * ·) (Finset.prod_congr rfl fun x _ ↦ by simp)
  have h := Finset.prod_Ico_add' (fun x ↦ a + k - x) 0 k a
  rw [zero_add, add_comm k a, ← Finset.range_eq_Ico] at h
  rw [Nat.add_sub_cancel_left, ← h, ← hr k]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [Finset.mem_range] at hx; omega

private theorem hookLength_ofPartition {d : ℕ} (lam : d.Partition) (r c : ℕ) :
    (ofPartition lam).hookLength (r, c) =
      ((ofPartition lam).rowLen r - c - 1) +
        ((ofPartition lam.conjugate).rowLen c - r - 1) + 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]

/-- The hook partition `(d - i, 1^i)` of `d` for `i < d`, falling back to `(1^d)` when `d ≤ i`. -/
def hookPartition (d i : ℕ) : d.Partition :=
  if h : i < d then Nat.Partition.ofSums d ((d - i) ::ₘ Multiset.replicate i 1) (by simp; omega)
  else TauCeti.Nat.Partition.ones d

/-- Unfolding equation for `hookPartition`. -/
theorem hookPartition_def (d i : ℕ) :
    hookPartition d i =
      if h : i < d then Nat.Partition.ofSums d ((d - i) ::ₘ Multiset.replicate i 1) (by simp; omega)
      else TauCeti.Nat.Partition.ones d := (rfl)

/-- Parts multiset of `hookPartition d i` for `i < d`. -/
theorem hookPartition_parts {d i : ℕ} (hi : i < d) :
    (hookPartition d i).parts = (d - i) ::ₘ Multiset.replicate i 1 := by
  rw [hookPartition_def, dite_eq_left hi, Nat.Partition.ofSums_parts, Multiset.filter_cons,
    ite_eq_left (by omega : d - i ≠ 0), filter_ne_zero_replicate_one, Multiset.singleton_add]

/-- `hookPartition d 1` equals `TauCeti.Nat.Partition.singletonSecondRow (d - 2)` for `2 ≤ d`. -/
theorem hookPartition_one {d : ℕ} (hd : 2 ≤ d) :
    hookPartition d 1 =
      Equiv.cast (congrArg Nat.Partition (by omega : d - 2 + 2 = d))
        (TauCeti.Nat.Partition.singletonSecondRow (d - 2)) := by
  apply Nat.Partition.ext
  rw [hookPartition_parts (by omega), TauCeti.parts_equivCast (by omega : d - 2 + 2 = d),
    TauCeti.Nat.Partition.singletonSecondRow_parts]
  simp only [Multiset.replicate_one, Multiset.insert_eq_cons]; congr 1; omega

/-- `hookPartition d (d - 1)` is the all-ones partition `(1^d)` for `1 ≤ d`. -/
theorem hookPartition_sub_one {d : ℕ} (hd : 1 ≤ d) :
    hookPartition d (d - 1) = TauCeti.Nat.Partition.ones d := by
  apply Nat.Partition.ext
  rw [hookPartition_parts (by omega), show d - (d - 1) = 1 by omega,
    TauCeti.Nat.Partition.ones_parts, ← Multiset.replicate_succ]; congr 1; omega

/-- Sorted parts list of `hookPartition d i` for `i < d`. -/
theorem sort_parts_hookPartition {d i : ℕ} (hi : i < d) :
    (hookPartition d i).parts.sort (· ≥ ·) = (d - i) :: List.replicate i 1 := by
  rw [hookPartition_parts hi, Multiset.sort_cons, sort_replicate_one]
  intro b hb; rw [Multiset.mem_replicate] at hb; omega

/-- Row `0` of `ofPartition (hookPartition d i)` has length `d - i` for `i < d`. -/
theorem rowLen_ofPartition_hookPartition_zero {d i : ℕ} (hi : i < d) :
    (ofPartition (hookPartition d i)).rowLen 0 = d - i := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_hookPartition hi]; rfl

/-- Row `r ≥ 1` of `ofPartition (hookPartition d i)` has length `1` if `r ≤ i` and `0` else. -/
theorem rowLen_ofPartition_hookPartition_of_pos {d i r : ℕ} (hi : i < d) (hr : 1 ≤ r) :
    (ofPartition (hookPartition d i)).rowLen r = if r ≤ i then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_hookPartition hi]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hr
  simp only [List.getD_cons_succ, Nat.add_one_le_iff]
  split_ifs with hk
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Column `0` of `ofPartition (hookPartition d i)` has length `i + 1` for `i < d`. -/
theorem colLen_zero_ofPartition_hookPartition {d i : ℕ} (hi : i < d) :
    (ofPartition (hookPartition d i)).colLen 0 = i + 1 := by
  rw [YoungDiagram.colLen_zero_ofPartition, hookPartition_parts hi, Multiset.card_cons,
    Multiset.card_replicate]

/-- Conjugating `hookPartition d i` gives `hookPartition d (d - 1 - i)` for `i < d`. -/
theorem conjugate_hookPartition {d i : ℕ} (hi : i < d) :
    (hookPartition d i).conjugate = hookPartition d (d - 1 - i) := by
  apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.ofPartition_conjugate]
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  have hdi : d - 1 - i < d := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr <;> rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [rowLen_ofPartition_hookPartition_zero hi, rowLen_ofPartition_hookPartition_zero hdi]; omega
  · rw [rowLen_ofPartition_hookPartition_of_pos hi hc, rowLen_ofPartition_hookPartition_zero hdi]
    split_ifs <;> omega
  · rw [rowLen_ofPartition_hookPartition_zero hi, rowLen_ofPartition_hookPartition_of_pos hdi hr]
    split_ifs <;> omega
  · rw [rowLen_ofPartition_hookPartition_of_pos hi hc,
      rowLen_ofPartition_hookPartition_of_pos hdi hr]; split_ifs <;> omega

/-- Conjugating `Nat.Partition.indiscrete d` gives `TauCeti.Nat.Partition.ones d`. -/
theorem conjugate_indiscrete {d : ℕ} :
    (Nat.Partition.indiscrete d).conjugate = TauCeti.Nat.Partition.ones d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have h0 : hookPartition d 0 = Nat.Partition.indiscrete d := by
      apply Nat.Partition.ext
      rw [hookPartition_parts hd, Nat.sub_zero, Multiset.replicate_zero,
        Nat.Partition.indiscrete_parts (by omega)]
      rfl
    rw [← h0, conjugate_hookPartition hd, Nat.sub_zero, hookPartition_sub_one hd]

/-- Dimension of the Specht module for `hookPartition d i`: $\binom{d - 1}{i}$ for `i < d`. -/
theorem finrank_spechtModule_hookPartition {d i : ℕ} (hi : i < d) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (hookPartition d i)) =
      Nat.choose (d - 1) i := by
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (hookPartition d i)
  have hconj := conjugate_hookPartition hi; have hdi : d - 1 - i < d := by omega
  have hcells : (ofPartition (hookPartition d i)).cells =
      insert (0, 0) (((Finset.Ico 1 (d - i)).image (0, ·)) ∪
        ((Finset.Ico 1 (i + 1)).image (·, 0))) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [rowLen_ofPartition_hookPartition_zero hi]; omega
    · by_cases hri : r ≤ i <;> simp [rowLen_ofPartition_hookPartition_of_pos hi hr, hri] <;> omega
  have hprod : ∏ c ∈ (ofPartition (hookPartition d i)).cells,
      (ofPartition (hookPartition d i)).hookLength c = d * (d - 1 - i)! * i ! := by
    rw [hcells, Finset.prod_insert (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      rintro (⟨_, ⟨_, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩) <;> omega),
      Finset.prod_union (Finset.disjoint_left.mpr fun ⟨r, c⟩ hx hy ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at hx hy; omega),
      Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      show (ofPartition (hookPartition d i)).hookLength (0, 0) = d by
        rw [hookLength_ofPartition, rowLen_ofPartition_hookPartition_zero hi, hconj,
          rowLen_ofPartition_hookPartition_zero hdi]; omega,
      Finset.prod_congr rfl (fun c hc ↦ show (ofPartition (hookPartition d i)).hookLength (0, c) =
        d - i - c by
        rw [Finset.mem_Ico] at hc; rw [hookLength_ofPartition,
          rowLen_ofPartition_hookPartition_zero hi, hconj,
          rowLen_ofPartition_hookPartition_of_pos hdi hc.1]; split_ifs <;> omega),
      Finset.prod_congr rfl (fun r hr ↦ show (ofPartition (hookPartition d i)).hookLength (r, 0) =
        i + 1 - r by
        rw [Finset.mem_Ico] at hr; rw [hookLength_ofPartition,
          rowLen_ofPartition_hookPartition_of_pos hi hr.1, hconj,
          rowLen_ofPartition_hookPartition_zero hdi, ite_eq_left (Nat.lt_succ_iff.mp hr.2)]; omega),
      prod_Ico_sub_eq_factorial (by omega), prod_Ico_sub_eq_factorial (by omega),
      congrArg Nat.factorial (by omega : d - i - 1 = d - 1 - i),
      congrArg Nat.factorial (by omega : i + 1 - 1 = i)]; ring
  have hdf : d ! = d * (d - 1)! := (Nat.mul_factorial_pred (by omega)).symm
  rw [hprod, hdf] at hmul
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ d - 1)
  have hpos : 0 < d * (d - 1 - i)! * i ! :=
    mul_pos (mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos (by
    calc _ = d * (d - 1)! := hmul
      _ = d * (Nat.choose (d - 1) i * i ! * (d - 1 - i)!) := by rw [← hch]
      _ = Nat.choose (d - 1) i * (d * (d - 1 - i)! * i !) := by ring)

/-- The Schreyer partition `(d - i, 2, 1^{i - 2})` of `d` for `2 ≤ i` and `i + 2 ≤ d`, with
`(d)` for `i = 0`, `(d - 1, 1)` for `i = 1`, and `(1^d)` otherwise. -/
def schreyerPartition (d i : ℕ) : d.Partition :=
  if i = 0 then Nat.Partition.indiscrete d
  else if i = 1 then
    if h2 : 2 ≤ d then Equiv.cast (congrArg Nat.Partition (by omega : d - 2 + 2 = d))
      (TauCeti.Nat.Partition.singletonSecondRow (d - 2))
    else TauCeti.Nat.Partition.ones d
  else if h : 2 ≤ i ∧ i + 2 ≤ d then
    Nat.Partition.ofSums d ((d - i) ::ₘ 2 ::ₘ Multiset.replicate (i - 2) 1) (by simp; omega)
  else TauCeti.Nat.Partition.ones d

/-- Unfolding equation for `schreyerPartition`. -/
theorem schreyerPartition_def (d i : ℕ) :
    schreyerPartition d i =
      if i = 0 then Nat.Partition.indiscrete d
      else if i = 1 then
        if h2 : 2 ≤ d then Equiv.cast (congrArg Nat.Partition (by omega : d - 2 + 2 = d))
          (TauCeti.Nat.Partition.singletonSecondRow (d - 2))
        else TauCeti.Nat.Partition.ones d
      else if h : 2 ≤ i ∧ i + 2 ≤ d then
        Nat.Partition.ofSums d ((d - i) ::ₘ 2 ::ₘ Multiset.replicate (i - 2) 1) (by simp; omega)
      else TauCeti.Nat.Partition.ones d := (rfl)

/-- Parts multiset of `schreyerPartition d i` in the middle range `2 ≤ i` and `i + 2 ≤ d`. -/
theorem schreyerPartition_parts {d i : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d) :
    (schreyerPartition d i).parts = (d - i) ::ₘ 2 ::ₘ Multiset.replicate (i - 2) 1 := by
  rw [schreyerPartition_def, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left ⟨hi, hid⟩, Nat.Partition.ofSums_parts, Multiset.filter_cons,
    ite_eq_left (by omega : d - i ≠ 0), Multiset.filter_cons, ite_eq_left (by omega : 2 ≠ 0),
    filter_ne_zero_replicate_one, Multiset.singleton_add, Multiset.singleton_add]

/-- Sorted parts list of `schreyerPartition d i` for `2 ≤ i` and `i + 2 ≤ d`. -/
theorem sort_parts_schreyerPartition {d i : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d) :
    (schreyerPartition d i).parts.sort (· ≥ ·) = (d - i) :: 2 :: List.replicate (i - 2) 1 := by
  rw [schreyerPartition_parts hi hid, Multiset.sort_cons, Multiset.sort_cons, sort_replicate_one]
  · intro b hb; rw [Multiset.mem_replicate] at hb; omega
  · intro b hb; rcases Multiset.mem_cons.mp hb with rfl | hb'
    · omega
    · rw [Multiset.mem_replicate] at hb'; omega

/-- Row `0` of `ofPartition (schreyerPartition d i)` has length `d - i`. -/
theorem rowLen_ofPartition_schreyerPartition_zero {d i : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d) :
    (ofPartition (schreyerPartition d i)).rowLen 0 = d - i := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_schreyerPartition hi hid]; rfl

/-- Row `1` of `ofPartition (schreyerPartition d i)` has length `2`. -/
theorem rowLen_ofPartition_schreyerPartition_one {d i : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d) :
    (ofPartition (schreyerPartition d i)).rowLen 1 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_schreyerPartition hi hid]; rfl

/-- Row `r ≥ 2` of `ofPartition (schreyerPartition d i)` has length `1` for `r < i` and `0` for
`i ≤ r`. -/
theorem rowLen_ofPartition_schreyerPartition_of_two_le {d i r : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d)
    (hr : 2 ≤ r) :
    (ofPartition (schreyerPartition d i)).rowLen r = if r < i then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_schreyerPartition hi hid]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  simp only [List.getD_cons_succ]
  split_ifs with hk
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Column `0` of `ofPartition (schreyerPartition d i)` has length `i`. -/
theorem colLen_zero_ofPartition_schreyerPartition {d i : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d) :
    (ofPartition (schreyerPartition d i)).colLen 0 = i := by
  rw [YoungDiagram.colLen_zero_ofPartition, schreyerPartition_parts hi hid, Multiset.card_cons,
    Multiset.card_cons, Multiset.card_replicate]; omega

/-- Conjugating `schreyerPartition d i` gives `schreyerPartition d (d - i)` for `2 ≤ i` and
`i + 2 ≤ d`. -/
theorem conjugate_schreyerPartition {d i : ℕ} (hi : 2 ≤ i) (hid : i + 2 ≤ d) :
    (schreyerPartition d i).conjugate = schreyerPartition d (d - i) := by
  have hrow : ∀ {k r : ℕ}, 2 ≤ k → k + 2 ≤ d → (ofPartition (schreyerPartition d k)).rowLen r =
      if r = 0 then d - k else if r = 1 then 2 else if r < k then 1 else 0 := by
    intro k r hk hkd
    rcases r with _ | _ | r
    · simp [rowLen_ofPartition_schreyerPartition_zero hk hkd]
    · simp [rowLen_ofPartition_schreyerPartition_one hk hkd]
    · rw [rowLen_ofPartition_schreyerPartition_of_two_le hk hkd (by omega)]; simp
  apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.ofPartition_conjugate]
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hrow hi hid, hrow (by omega) (by omega)]
  split_ifs <;> omega

/-- Dimension of the Specht module for `schreyerPartition d (i + 1)`. -/
theorem finrank_spechtModule_schreyerPartition_succ {d i : ℕ} (hi : 1 ≤ i) (hid : i + 3 ≤ d) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (schreyerPartition d (i + 1))) =
      d * (d - 2 - i) * Nat.choose (d - 2) (i - 1) / (i + 1) := by
  set k := i + 1
  have hk : 2 ≤ k := by omega
  have hkd : k + 2 ≤ d := by omega
  have h1 : 2 ≤ d - k := by omega
  have h2 : (d - k) + 2 ≤ d := by omega
  have hconj := conjugate_schreyerPartition hk hkd
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (schreyerPartition d k)
  have hcells : (ofPartition (schreyerPartition d k)).cells =
      {(0, 0), (0, 1), (1, 0), (1, 1)} ∪
        (((Finset.Ico 2 (d - k)).image (0, ·)) ∪ ((Finset.Ico 2 k).image (·, 0))) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    rcases r with _ | _ | r
    · simp [rowLen_ofPartition_schreyerPartition_zero hk hkd]; omega
    · rw [rowLen_ofPartition_schreyerPartition_one hk hkd]; omega
    · rw [rowLen_ofPartition_schreyerPartition_of_two_le hk hkd (by omega)]
      split_ifs <;> simp <;> omega
  have hprod : ∏ c ∈ (ofPartition (schreyerPartition d k)).cells,
      (ofPartition (schreyerPartition d k)).hookLength c =
      (d - 1) * (d - k) * (d - k - 2)! * k * (k - 2)! := by
    rw [hcells, Finset.prod_union (Finset.disjoint_left.mpr fun ⟨r, c⟩ hx hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image,
        Finset.mem_Ico, Prod.mk.injEq] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy with ⟨_, ⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩, _⟩ <;> omega),
      Finset.prod_union (Finset.disjoint_left.mpr fun ⟨r, c⟩ hx hy ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at hx hy; omega),
      Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_singleton,
      show (ofPartition (schreyerPartition d k)).hookLength (0, 0) = d - 1 by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_zero hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_zero h1 h2]; omega,
      show (ofPartition (schreyerPartition d k)).hookLength (0, 1) = d - k by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_zero hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_one h1 h2]; omega,
      show (ofPartition (schreyerPartition d k)).hookLength (1, 0) = k by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_one hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_zero h1 h2]; omega,
      show (ofPartition (schreyerPartition d k)).hookLength (1, 1) = 1 by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_one hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_one h1 h2],
      mul_one, Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.prod_congr rfl (fun c hc ↦ show (ofPartition (schreyerPartition d k)).hookLength
        (0, c) = d - k - c by
        rw [Finset.mem_Ico] at hc; rw [hookLength_ofPartition,
          rowLen_ofPartition_schreyerPartition_zero hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_of_two_le h1 h2 hc.1, ite_eq_left hc.2]; omega),
      Finset.prod_congr rfl (fun r hr ↦ show (ofPartition (schreyerPartition d k)).hookLength
        (r, 0) = k - r by
        rw [Finset.mem_Ico] at hr; rw [hookLength_ofPartition,
          rowLen_ofPartition_schreyerPartition_of_two_le hk hkd hr.1, hconj,
          rowLen_ofPartition_schreyerPartition_zero h1 h2, ite_eq_left hr.2]; omega),
      prod_Ico_sub_eq_factorial h1, prod_Ico_sub_eq_factorial hk]; ring
  rw [hprod] at hmul
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : i - 1 ≤ d - 2)
  have hdk_fac : (d - k)! = (d - k) * (d - k - 1) * (d - k - 2)! := by
    rw [← Nat.mul_factorial_pred (by omega), ← Nat.mul_factorial_pred (by omega),
      show d - k - 1 - 1 = d - k - 2 by omega]; ring
  have hd_fac : d ! = d * (d - 1) * (d - 2)! := by
    rw [← Nat.mul_factorial_pred (by omega), ← Nat.mul_factorial_pred (by omega),
      show d - 1 - 1 = d - 2 by omega]; ring
  have hpos : 0 < (d - 1) * (d - k) * (d - k - 2)! * (k - 2)! :=
    mul_pos (mul_pos (mul_pos (by omega) (by omega)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hdiv : k * Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (schreyerPartition d k)) =
      d * (d - 2 - i) * Nat.choose (d - 2) (i - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc _ = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (schreyerPartition d k)) *
            ((d - 1) * (d - k) * (d - k - 2)! * k * (k - 2)!) := by ring
      _ = d ! := hmul
      _ = d * (d - 1) * (Nat.choose (d - 2) (i - 1) * (i - 1)! * (d - 2 - (i - 1))!) := by
          rw [hd_fac, hch]
      _ = d * (d - 2 - i) * Nat.choose (d - 2) (i - 1) *
            ((d - 1) * (d - k) * (d - k - 2)! * (k - 2)!) := by
          rw [congrArg Nat.factorial (by omega : d - 2 - (i - 1) = d - k), hdk_fac,
            congrArg Nat.factorial (by omega : i - 1 = k - 2), show d - k - 1 = d - 2 - i by omega]
          ring
  exact Nat.eq_div_of_mul_eq_right (by omega) hdiv

end RealSpechtAndPartitions

private noncomputable instance (priority := 1100) instAddCommGroupSymBilin
    (U : Type*) [AddCommGroup U] [Module ℝ U] :
    AddCommGroup (symBilinSubmodule U) where
  toAddCommMonoid := (symBilinSubmodule U).addCommMonoid
  neg x := ⟨-x.1, (symBilinSubmodule U).neg_mem x.2⟩
  sub x y := ⟨x.1 - y.1, (symBilinSubmodule U).sub_mem x.2 y.2⟩
  zsmul n x := ⟨n • x.1, by
    rw [← Int.cast_smul_eq_zsmul ℝ n x.1]
    exact (symBilinSubmodule U).smul_mem (n : ℝ) x.2⟩
  sub_eq_add_neg x y := Subtype.ext (sub_eq_add_neg x.1 y.1)
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' n x := Subtype.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := Subtype.ext (SubNegMonoid.zsmul_neg' n x.1)
  neg_add_cancel x := Subtype.ext (by
    change (-x + x : symBilinSubmodule U).1 = (0 : symBilinSubmodule U).1
    simp)

private instance (priority := 1100) instModuleSymBilin (U : Type*) [AddCommGroup U] [Module ℝ U] :
    Module ℝ (symBilinSubmodule U) :=
  (symBilinSubmodule U).module

private noncomputable instance (priority := 1100) instAddCommGroupAltBilin
    (U : Type*) [AddCommGroup U] [Module ℝ U] :
    AddCommGroup (altBilinSubmodule U) where
  toAddCommMonoid := (altBilinSubmodule U).addCommMonoid
  neg x := ⟨-x.1, (altBilinSubmodule U).neg_mem x.2⟩
  sub x y := ⟨x.1 - y.1, (altBilinSubmodule U).sub_mem x.2 y.2⟩
  zsmul n x := ⟨n • x.1, by
    rw [← Int.cast_smul_eq_zsmul ℝ n x.1]
    exact (altBilinSubmodule U).smul_mem (n : ℝ) x.2⟩
  sub_eq_add_neg x y := Subtype.ext (sub_eq_add_neg x.1 y.1)
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' n x := Subtype.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := Subtype.ext (SubNegMonoid.zsmul_neg' n x.1)
  neg_add_cancel x := Subtype.ext (by
    change (-x + x : altBilinSubmodule U).1 = (0 : altBilinSubmodule U).1
    simp)

private instance (priority := 1100) instModuleAltBilin (U : Type*) [AddCommGroup U] [Module ℝ U] :
    Module ℝ (altBilinSubmodule U) :=
  (altBilinSubmodule U).module

private noncomputable instance (priority := 1100) instAddCommGroupHermitianForms
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    AddCommGroup (hermitianForms V) where
  toAddCommMonoid := (hermitianForms V).addCommMonoid
  neg x := ⟨-x.1, (hermitianForms V).neg_mem x.2⟩
  sub x y := ⟨x.1 - y.1, (hermitianForms V).sub_mem x.2 y.2⟩
  zsmul n x := ⟨n • x.1, by
    rw [← Int.cast_smul_eq_zsmul ℝ n x.1]
    exact (hermitianForms V).smul_mem (n : ℝ) x.2⟩
  sub_eq_add_neg x y := Subtype.ext (sub_eq_add_neg x.1 y.1)
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' n x := Subtype.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := Subtype.ext (SubNegMonoid.zsmul_neg' n x.1)
  neg_add_cancel x := Subtype.ext (by
    change (-x + x : hermitianForms V).1 = (0 : hermitianForms V).1
    simp)

private noncomputable instance (priority := 1100) instModuleHermitianForms
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ (hermitianForms V) :=
  (hermitianForms V).module

/-! ### Standard Representation Properties, Real Form, and Specht Identification -/

section StandardProperties

/-- Finite-dimensionality of `stdRealSubmodule n`. -/
instance instFiniteDimensionalStdRealSubmodule (n : ℕ) :
    FiniteDimensional ℝ (stdRealSubmodule n) :=
  inferInstance

/-- Finite-dimensionality of `stdComplexSubmodule n`. -/
instance instFiniteDimensionalStdComplexSubmodule (n : ℕ) :
    FiniteDimensional ℂ (stdComplexSubmodule n) :=
  inferInstance

/-- Coordinate-sum linear functional on `Fin n → K`. -/
private def coordSumMap (K : Type*) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ i : Fin n, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [← Finset.mul_sum]

/-- Rank-nullity dimension formula `finrank K (LinearMap.ker (coordSumMap K n)) = n - 1` for
`1 ≤ n`. -/
private theorem finrank_ker_coordSumMap {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (LinearMap.ker (coordSumMap K n)) = n - 1 := by
  have hrange : LinearMap.range (coordSumMap K n) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single ⟨0, by omega⟩ c, ?_⟩
    simp [coordSumMap]
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordSumMap K n)
  rw [hrange, finrank_top, Module.finrank_self K, Module.finrank_pi, Fintype.card_fin] at hrk
  omega

/-- For `1 ≤ n`, `stdRealSubmodule n` has real dimension `n - 1`. -/
theorem finrank_stdRealSubmodule {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (stdRealSubmodule n) = n - 1 := by
  have heq : stdRealSubmodule n = LinearMap.ker (coordSumMap ℝ n) := by
    ext x
    simp [mem_stdRealSubmodule_iff, coordSumMap]
  rw [heq]
  exact finrank_ker_coordSumMap (K := ℝ) hn

/-- For `1 ≤ n`, `stdComplexSubmodule n` has complex dimension `n - 1`. -/
theorem finrank_stdComplexSubmodule {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (stdComplexSubmodule n) = n - 1 := by
  have heq : stdComplexSubmodule n = LinearMap.ker (coordSumMap ℂ n) := by
    ext z
    simp [mem_stdComplexSubmodule_iff, coordSumMap]
  rw [heq]
  exact finrank_ker_coordSumMap (K := ℂ) hn

/-- Bundled `FDRep ℂ (Equiv.Perm (Fin n))` object for `stdComplexRep n`. -/
noncomputable def stdComplexFDRep (n : ℕ) : FDRep ℂ (Equiv.Perm (Fin n)) :=
  FDRep.of (stdComplexRep n)

/-- Unfolding equation for `stdComplexFDRep`. -/
theorem stdComplexFDRep_def (n : ℕ) : stdComplexFDRep n = FDRep.of (stdComplexRep n) :=
  (rfl)

/-- Bundled `FDRep ℝ (Equiv.Perm (Fin n))` object for `stdRealRep n`. -/
noncomputable def stdRealFDRep (n : ℕ) : FDRep ℝ (Equiv.Perm (Fin n)) :=
  FDRep.of (stdRealRep n)

/-- Unfolding equation for `stdRealFDRep`. -/
theorem stdRealFDRep_def (n : ℕ) : stdRealFDRep n = FDRep.of (stdRealRep n) :=
  (rfl)

/-- For `1 ≤ n`, `stdComplexFDRep n` has complex dimension `n - 1`. -/
theorem finrank_stdComplexFDRep {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (stdComplexFDRep n) = n - 1 :=
  finrank_stdComplexSubmodule hn

/-- For `1 ≤ n`, `stdRealFDRep n` has real dimension `n - 1`. -/
theorem finrank_stdRealFDRep {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (stdRealFDRep n) = n - 1 :=
  finrank_stdRealSubmodule hn

/-- Helper `ℝ`-bilinear map `(μ, x) ↦ μ • x` from `ℂ × stdRealSubmodule n` to
`stdComplexSubmodule n`. -/
private def complexifyStdRealBilin (n : ℕ) :
    ℂ →ₗ[ℝ] stdRealSubmodule n →ₗ[ℝ] stdComplexSubmodule n where
  toFun μ :=
    { toFun := fun x ↦
        ⟨fun i ↦ μ * (x.1 i : ℂ), by
          rw [mem_stdComplexSubmodule_iff, ← Finset.mul_sum]
          have hsum : ∑ i : Fin n, x.1 i = 0 := mem_stdRealSubmodule_iff.mp x.2
          have hx : ∑ i : Fin n, (x.1 i : ℂ) = 0 := by
            exact_mod_cast hsum
          rw [hx, mul_zero]⟩
      map_add' := fun x₁ x₂ ↦ by ext i; simp [mul_add]
      map_smul' := fun r x ↦ by
        ext i
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        ring }
  map_add' μ₁ μ₂ := by ext x i; simp [add_mul]
  map_smul' r μ := by
    ext x i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul, RingHom.id_apply,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
    ring

/-- Forward `ℂ`-linear map `ℂ ⊗[ℝ] stdRealSubmodule n →ₗ[ℂ] stdComplexSubmodule n`. -/
private noncomputable def complexifyStdRealLinear (n : ℕ) :
    (ℂ ⊗[ℝ] stdRealSubmodule n) →ₗ[ℂ] stdComplexSubmodule n :=
  let fℝ : (ℂ ⊗[ℝ] stdRealSubmodule n) →ₗ[ℝ] stdComplexSubmodule n :=
    TensorProduct.lift (complexifyStdRealBilin n)
  { toFun := fℝ
    map_add' := fℝ.map_add
    map_smul' := fun α t ↦ by
      refine TensorProduct.inductionOn (motive := fun z ↦ fℝ (α • z) = RingHom.id ℂ α • fℝ z) t
        ?_ ?_
      · intro μ x
        have hsmul : α • (μ ⊗ₜ[ℝ] x) = (α * μ) ⊗ₜ[ℝ] x := TensorProduct.smul_tmul' α μ x
        rw [hsmul]
        ext i
        simp only [fℝ, TensorProduct.lift.tmul, complexifyStdRealBilin, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
          smul_eq_mul]
        ring
      · intro a b ha hb
        simp [map_add, ha, hb] }

/-- Real part of `z : stdComplexSubmodule n` as an element of `stdRealSubmodule n`. -/
private def stdComplexRe (n : ℕ) (z : stdComplexSubmodule n) : stdRealSubmodule n :=
  ⟨fun i ↦ (z.1 i).re, by
    rw [mem_stdRealSubmodule_iff]
    have hz : ∑ i : Fin n, z.1 i = 0 := mem_stdComplexSubmodule_iff.mp z.2
    have hre := congrArg Complex.re hz
    simpa using hre⟩

/-- Imaginary part of `z : stdComplexSubmodule n` as an element of `stdRealSubmodule n`. -/
private def stdComplexIm (n : ℕ) (z : stdComplexSubmodule n) : stdRealSubmodule n :=
  ⟨fun i ↦ (z.1 i).im, by
    rw [mem_stdRealSubmodule_iff]
    have hz : ∑ i : Fin n, z.1 i = 0 := mem_stdComplexSubmodule_iff.mp z.2
    have him := congrArg Complex.im hz
    simpa using him⟩

/-- Inverse map `stdComplexSubmodule n → ℂ ⊗[ℝ] stdRealSubmodule n` splitting into real and
imaginary parts. -/
private noncomputable def splitStdComplexToTensor (n : ℕ) (z : stdComplexSubmodule n) :
    ℂ ⊗[ℝ] stdRealSubmodule n :=
  (1 : ℂ) ⊗ₜ[ℝ] stdComplexRe n z + Complex.I ⊗ₜ[ℝ] stdComplexIm n z

/-- `ℂ`-linear equivalence `ℂ ⊗[ℝ] stdRealSubmodule n ≃ₗ[ℂ] stdComplexSubmodule n`. -/
private noncomputable def complexifyStdRealEquiv (n : ℕ) :
    (ℂ ⊗[ℝ] stdRealSubmodule n) ≃ₗ[ℂ] stdComplexSubmodule n where
  toLinearMap := complexifyStdRealLinear n
  invFun := splitStdComplexToTensor n
  left_inv t := by
    refine TensorProduct.inductionOn (motive := fun z ↦
      splitStdComplexToTensor n (complexifyStdRealLinear n z) = z) t ?_ ?_
    · intro μ x
      have hre : stdComplexRe n (complexifyStdRealLinear n (μ ⊗ₜ[ℝ] x)) = μ.re • x := by
        ext i
        simp [stdComplexRe, complexifyStdRealLinear, complexifyStdRealBilin, smul_eq_mul]
      have him : stdComplexIm n (complexifyStdRealLinear n (μ ⊗ₜ[ℝ] x)) = μ.im • x := by
        ext i
        simp [stdComplexIm, complexifyStdRealLinear, complexifyStdRealBilin, smul_eq_mul]
      dsimp only [splitStdComplexToTensor]
      rw [hre, him, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      have hreim : (μ.re : ℂ) + (μ.im : ℂ) * Complex.I = μ := Complex.re_add_im μ
      calc
        μ.re • (1 : ℂ) + μ.im • Complex.I = (μ.re : ℂ) + (μ.im : ℂ) * Complex.I := by
          simp [Complex.real_smul]
        _ = μ := hreim
    · intro a b ha hb
      have hadd : splitStdComplexToTensor n (complexifyStdRealLinear n (a + b)) =
          splitStdComplexToTensor n (complexifyStdRealLinear n a) +
            splitStdComplexToTensor n (complexifyStdRealLinear n b) := by
        have hre : stdComplexRe n (complexifyStdRealLinear n (a + b)) =
            stdComplexRe n (complexifyStdRealLinear n a) +
              stdComplexRe n (complexifyStdRealLinear n b) := by
          ext i; simp [stdComplexRe]
        have him : stdComplexIm n (complexifyStdRealLinear n (a + b)) =
            stdComplexIm n (complexifyStdRealLinear n a) +
              stdComplexIm n (complexifyStdRealLinear n b) := by
          ext i; simp [stdComplexIm]
        dsimp only [splitStdComplexToTensor]
        rw [hre, him, TensorProduct.tmul_add, TensorProduct.tmul_add]
        abel
      rw [hadd, ha, hb]
  right_inv z := by
    ext i
    dsimp only [complexifyStdRealLinear, splitStdComplexToTensor, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_add, TensorProduct.lift.tmul, complexifyStdRealBilin, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.coe_add, Pi.add_apply, stdComplexRe, stdComplexIm, one_mul]
    calc
      ((z.1 i).re : ℂ) + Complex.I * ((z.1 i).im : ℂ) =
          ((z.1 i).re : ℂ) + ((z.1 i).im : ℂ) * Complex.I := by ring
      _ = z.1 i := Complex.re_add_im _

/-- The real standard representation `stdRealRep n` is a real form of `stdComplexRep n`. -/
theorem isRealForm_stdComplexRep (n : ℕ) :
    (stdComplexRep n).IsRealForm (stdRealRep n) := by
  rw [_root_.Representation.isRealForm_iff]
  refine ⟨complexifyStdRealEquiv n, fun g x ↦ ?_⟩
  ext i
  simp [complexifyStdRealEquiv, complexifyStdRealLinear, complexifyStdRealBilin,
    stdRealRep_apply_coe]

/-- Character of $\mathrm{Herm}(V)$ on $S_n$:
$\chi_{\mathrm{Herm}(V)}(g) = \chi_{V_{\mathbb{R}}}(g)^2$. -/
theorem char_hermitianRepresentation_stdComplex (n : ℕ) (g : Equiv.Perm (Fin n)) :
    (hermitianRepresentation (stdComplexRep n)).character g = (stdRealRep n).character g ^ 2 :=
  char_hermitianRepresentation_of_isRealForm (isRealForm_stdComplexRep n) g

/-- Helper: `sumCoords` on `MonoidAlgebra K (Fin n)` equals the sum of coefficients. -/
private theorem sumCoords_monoidAlgebra_eq_sum_coeff (K : Type*) [Semiring K] (n : ℕ)
    (v : MonoidAlgebra K (Fin n)) :
    (MonoidAlgebra.basis (Fin n) K).sumCoords v = ∑ i : Fin n, v.coeff i := by
  conv_lhs => rw [← (MonoidAlgebra.basis (Fin n) K).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, MonoidAlgebra.basis_repr]
  simp

/-- Explicit equivalence between `stdRealRep n` and `TauCeti.standardRepresentation ℝ (Fin n)`
for every `n : ℕ`. -/
noncomputable def stdRealRepEquivStandardRep (n : ℕ) :
    (stdRealRep n).Equiv (TauCeti.standardRepresentation ℝ (Fin n)) where
  toLinearEquiv :=
    { toFun := fun x ↦
        ⟨∑ i : Fin n, MonoidAlgebra.single i (x.1 i), by
          change (∑ i : Fin n, MonoidAlgebra.single i (x.1 i)) ∈
            TauCeti.augmentationSubrepresentation ℝ (Equiv.Perm (Fin n)) (Fin n)
          rw [TauCeti.mem_augmentationSubrepresentation_iff, sumCoords_monoidAlgebra_eq_sum_coeff]
          have hsum : ∑ i : Fin n, x.1 i = 0 := mem_stdRealSubmodule_iff.mp x.2
          simpa [Finsupp.single_apply] using hsum⟩
      map_add' := fun x₁ x₂ ↦ by
        ext i
        simp [Finsupp.single_apply, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext i
        simp [Finsupp.single_apply]
      invFun := fun v ↦
        ⟨v.1.coeff, by
          rw [mem_stdRealSubmodule_iff]
          have hv : (v : MonoidAlgebra ℝ (Fin n)) ∈
              TauCeti.augmentationSubrepresentation ℝ (Equiv.Perm (Fin n)) (Fin n) := v.2
          rwa [TauCeti.mem_augmentationSubrepresentation_iff,
            sumCoords_monoidAlgebra_eq_sum_coeff] at hv⟩
      left_inv := fun x ↦ by
        ext i
        simp [Finsupp.single_apply]
      right_inv := fun v ↦ by
        ext i
        simp }
  isIntertwining' g := by
    refine LinearMap.ext fun x ↦ Subtype.ext (by
      ext i
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [TauCeti.coe_standardRepresentation_apply]
      simp_rw [stdRealRep_apply_coe]
      simp only [Equiv.Perm.coe_inv, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
        Finsupp.coe_finsetSum, Finset.sum_apply, map_sum,
        _root_.Representation.ofMulAction_single, Equiv.Perm.smul_def,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single (g⁻¹ i)]
      · simp
      · intro j _ hj
        rw [ite_eq_right]
        intro hgj
        exact hj (g.injective (hgj.trans (g.apply_symm_apply i).symm))
      · intro h; exact absurd (Finset.mem_univ _) h)

/-- Explicit equivalence between `stdComplexRep n` and `TauCeti.standardRepresentation ℂ (Fin n)`
for every `n : ℕ`. -/
noncomputable def stdComplexRepEquivStandardRep (n : ℕ) :
    (stdComplexRep n).Equiv (TauCeti.standardRepresentation ℂ (Fin n)) where
  toLinearEquiv :=
    { toFun := fun z ↦
        ⟨∑ i : Fin n, MonoidAlgebra.single i (z.1 i), by
          change (∑ i : Fin n, MonoidAlgebra.single i (z.1 i)) ∈
            TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin n)) (Fin n)
          rw [TauCeti.mem_augmentationSubrepresentation_iff, sumCoords_monoidAlgebra_eq_sum_coeff]
          have hsum : ∑ i : Fin n, z.1 i = 0 := mem_stdComplexSubmodule_iff.mp z.2
          simpa [Finsupp.single_apply] using hsum⟩
      map_add' := fun z₁ z₂ ↦ by
        ext i
        simp [Finsupp.single_apply, Finset.sum_add_distrib]
      map_smul' := fun μ z ↦ by
        ext i
        simp [Finsupp.single_apply]
      invFun := fun v ↦
        ⟨v.1.coeff, by
          rw [mem_stdComplexSubmodule_iff]
          have hv : (v : MonoidAlgebra ℂ (Fin n)) ∈
              TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin n)) (Fin n) := v.2
          rwa [TauCeti.mem_augmentationSubrepresentation_iff,
            sumCoords_monoidAlgebra_eq_sum_coeff] at hv⟩
      left_inv := fun z ↦ by
        ext i
        simp [Finsupp.single_apply]
      right_inv := fun v ↦ by
        ext i
        simp }
  isIntertwining' g := by
    refine LinearMap.ext fun z ↦ Subtype.ext (by
      ext i
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [TauCeti.coe_standardRepresentation_apply]
      simp_rw [stdComplexRep_apply_coe]
      simp only [Equiv.Perm.coe_inv, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
        Finsupp.coe_finsetSum, Finset.sum_apply, map_sum,
        _root_.Representation.ofMulAction_single, Equiv.Perm.smul_def,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single (g⁻¹ i)]
      · simp
      · intro j _ hj
        rw [ite_eq_right]
        intro hgj
        exact hj (g.injective (hgj.trans (g.apply_symm_apply i).symm))
      · intro h; exact absurd (Finset.mem_univ _) h)

/-- `stdRealRep n` is equivalent to `TauCeti.standardRepresentation ℝ (Fin n)`. -/
theorem nonempty_equiv_stdRealRep_standardRepresentation (n : ℕ) :
    Nonempty ((stdRealRep n).Equiv (TauCeti.standardRepresentation ℝ (Fin n))) :=
  ⟨stdRealRepEquivStandardRep n⟩

/-- `stdComplexRep n` is equivalent to `TauCeti.standardRepresentation ℂ (Fin n)`. -/
theorem nonempty_equiv_stdComplexRep_standardRepresentation (n : ℕ) :
    Nonempty ((stdComplexRep n).Equiv (TauCeti.standardRepresentation ℂ (Fin n))) :=
  ⟨stdComplexRepEquivStandardRep n⟩

/-- For `2 ≤ n`, `stdRealRep n` is an irreducible real representation of $S_n$. -/
theorem isIrreducible_stdRealRep {n : ℕ} (hn : 2 ≤ n) :
    (stdRealRep n).IsIrreducible := by
  have hirr : (TauCeti.standardRepresentation ℝ (Fin n)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation (k := ℝ) (α := Fin n)
      (by simp [hn]) (Or.inr (by simp; omega))
  let e := (stdRealRepEquivStandardRep n).symm
  exact _root_.Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v) hirr

/-- For `2 ≤ n`, `stdComplexRep n` is an irreducible complex representation of $S_n$. -/
theorem isIrreducible_stdComplexRep {n : ℕ} (hn : 2 ≤ n) :
    (stdComplexRep n).IsIrreducible := by
  have hirr : (TauCeti.standardRepresentation ℂ (Fin n)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation (k := ℂ) (α := Fin n)
      (by simp [hn]) (Or.inr (by simp; omega))
  let e := (stdComplexRepEquivStandardRep n).symm
  exact _root_.Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v) hirr

/-- Helper: the permutation character of `Equiv.Perm (Fin n)` on `MonoidAlgebra K (Fin n)` equals
the number of fixed points. -/
theorem char_ofMulAction_fin_eq_card_fixed (K : Type*) [Field K] (n : ℕ)
    (g : Equiv.Perm (Fin n)) :
    (_root_.Representation.ofMulAction K (Equiv.Perm (Fin n)) (Fin n)).character g =
      ((Finset.univ.filter fun i : Fin n ↦ g i = i).card : K) := by
  let b := MonoidAlgebra.basis (Fin n) K
  rw [_root_.Representation.character, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  have hdiag : ∀ i : Fin n,
      (LinearMap.toMatrix b b
        (_root_.Representation.ofMulAction K (Equiv.Perm (Fin n)) (Fin n) g)) i i =
      if g i = i then (1 : K) else 0 := by
    intro i
    rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
      _root_.Representation.ofMulAction_single, Equiv.Perm.smul_def, ← MonoidAlgebra.basis_apply,
      Module.Basis.repr_self]
    by_cases hgi : g i = i
    · rw [hgi, ite_eq_left rfl, Finsupp.single_eq_same]
    · rw [ite_eq_right hgi, Finsupp.single_eq_of_ne (Ne.symm hgi)]
  simp_rw [Matrix.diag, hdiag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Helper: `spechtChar` commutes with `Equiv.cast` on partition size. -/
private theorem spechtChar_cast_eq {m n : ℕ} (h : m = n) (μ : m.Partition)
    (g : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar (Equiv.cast (congrArg Nat.Partition h) μ) g =
      TauCeti.spechtChar μ (Equiv.cast (congrArg (fun k ↦ Equiv.Perm (Fin k)) h.symm) g) := by
  subst h
  rfl

/-- Helper: applying a cast permutation to a cast `Fin` commutes with `Fin.cast`. -/
private theorem perm_cast_apply_fin_cast {m n : ℕ} (h : n = m) (g : Equiv.Perm (Fin n))
    (a : Fin n) :
    (Equiv.cast (congrArg (fun k ↦ Equiv.Perm (Fin k)) h) g) (Fin.cast h a) =
      Fin.cast h (g a) := by
  subst h
  rfl

/-- The integer Specht character of `(k + 1, 1)` counts fixed points minus `1`. -/
theorem spechtChar_singletonSecondRow (k : ℕ) (g : Equiv.Perm (Fin (k + 2))) :
    TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow k) g =
      ((Finset.univ.filter fun i : Fin (k + 2) ↦ g i = i).card : ℤ) - 1 := by
  have hq : (TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow k) g : ℚ) =
      (((Finset.univ.filter fun i : Fin (k + 2) ↦ g i = i).card : ℤ) - 1 : ℤ) := by
    rw [TauCeti.spechtChar_cast, ← FDRep.character_ρ,
      ← congrFun (_root_.Representation.char_iso
        (TauCeti.standardRepresentationEquivSpechtModuleSingletonSecondRow k)) g,
      TauCeti.char_standardRepresentation, char_ofMulAction_fin_eq_card_fixed]
    push_cast
    rfl
  exact Int.cast_injective (α := ℚ) hq

/-- For `2 ≤ n`, the character of `stdRealRep n` agrees with `TauCeti.spechtChar` for the
hook partition `(n - 1, 1)`. -/
theorem char_stdRealRep_eq_spechtChar_hookPartition_one {n : ℕ} (hn : 2 ≤ n)
    (g : Equiv.Perm (Fin n)) :
    (stdRealRep n).character g =
      (TauCeti.spechtChar (hookPartition n 1) g : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h2n : n - 2 + 2 = n := by omega
  have hn2 : n = n - 2 + 2 := h2n.symm
  have h1 : (stdRealRep n).character g =
      (TauCeti.standardRepresentation ℝ (Fin n)).character g :=
    congrFun (_root_.Representation.char_iso (stdRealRepEquivStandardRep n)) g
  rw [h1, TauCeti.char_standardRepresentation, char_ofMulAction_fin_eq_card_fixed]
  have hcast : TauCeti.spechtChar (hookPartition n 1) g =
      TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow (n - 2))
        (Equiv.cast (congrArg (fun m ↦ Equiv.Perm (Fin m)) hn2) g) := by
    rw [hookPartition_one hn, spechtChar_cast_eq h2n]
  rw [hcast, spechtChar_singletonSecondRow]
  have hcard : (Finset.univ.filter fun a : Fin n ↦ g a = a).card =
      (Finset.univ.filter fun i : Fin (n - 2 + 2) ↦
        (Equiv.cast (congrArg (fun m ↦ Equiv.Perm (Fin m)) hn2) g) i = i).card := by
    refine Finset.card_bij (fun a _ ↦ Fin.cast hn2 a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [perm_cast_apply_fin_cast, ha]
    · intro a₁ _ a₂ _ heq
      exact Fin.cast_injective _ heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨Fin.cast h2n i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hi' : (Equiv.cast (congrArg (fun m ↦ Equiv.Perm (Fin m)) hn2) g)
            (Fin.cast hn2 (Fin.cast h2n i)) = Fin.cast hn2 (Fin.cast h2n i) := by
          simpa using hi
        rw [perm_cast_apply_fin_cast] at hi'
        exact Fin.cast_injective _ hi'
      · ext; rfl
  rw [hcard]
  push_cast
  rfl

/-- For `2 ≤ n`, `stdRealFDRep n` is isomorphic in `FDRep ℝ (Equiv.Perm (Fin n))` to the real
Specht module `spechtModuleℝ (hookPartition n 1)`. -/
theorem nonempty_iso_stdRealFDRep_specht {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (stdRealFDRep n ≅ spechtModuleℝ (hookPartition n 1)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [stdRealFDRep_def, ← FDRep.character_ρ, FDRep.of_ρ',
    char_stdRealRep_eq_spechtChar_hookPartition_one hn g,
    character_spechtModuleℝ_intCast]

end StandardProperties

/-! ### Row-Length and Partition-Distinction Helpers -/

section PartitionRowHelpers

/-- Helper: row lengths of `hookPartition n 1` for `2 ≤ n`. -/
theorem rowLen_hookPartition_one {n r : ℕ} (hn : 2 ≤ n) :
    (ofPartition (hookPartition n 1)).rowLen r =
      if r = 0 then n - 1 else if r = 1 then 1 else 0 := by
  rcases r with _ | _ | r
  · rw [rowLen_ofPartition_hookPartition_zero (by omega)]; simp
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) (by omega)]
    simp [show ¬ r + 2 ≤ 1 by omega]

/-- Helper: row lengths of `indiscrete n` for `1 ≤ n`. -/
theorem rowLen_indiscrete_of_pos {n r : ℕ} (hn : 1 ≤ n) :
    (ofPartition (Nat.Partition.indiscrete n)).rowLen r = if r = 0 then n else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by omega),
    Multiset.sort_singleton]
  rcases r with _ | r <;> simp

/-- Helper: row lengths of `hookPartition n 2` for `3 ≤ n`. -/
theorem rowLen_hookPartition_two {n r : ℕ} (hn : 3 ≤ n) :
    (ofPartition (hookPartition n 2)).rowLen r =
      if r = 0 then n - 2 else if r = 1 ∨ r = 2 then 1 else 0 := by
  rcases r with _ | _ | _ | r
  · rw [rowLen_ofPartition_hookPartition_zero (by omega)]; simp
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) (by omega)]; simp
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) (by omega)]
    simp [show ¬ r + 3 ≤ 2 by omega]

/-- Helper: row lengths of `schreyerPartition n 2` for `4 ≤ n`. -/
theorem rowLen_schreyerPartition_two {n r : ℕ} (hn : 4 ≤ n) :
    (ofPartition (schreyerPartition n 2)).rowLen r =
      if r = 0 then n - 2 else if r = 1 then 2 else 0 := by
  rcases r with _ | _ | r
  · rw [rowLen_ofPartition_schreyerPartition_zero le_rfl hn]; simp
  · rw [rowLen_ofPartition_schreyerPartition_one le_rfl hn]; simp
  · rw [rowLen_ofPartition_schreyerPartition_of_two_le le_rfl hn (by omega)]
    simp [show ¬ r + 2 < 2 by omega]

/-- Helper: partitions with `colLen 0 ≤ 3` are uniquely determined by rows `0, 1, 2`. -/
theorem partition_ext_three_rows {n : ℕ} {κ ν : n.Partition}
    (hcolκ : (ofPartition κ).colLen 0 ≤ 3) (hcolν : (ofPartition ν).colLen 0 ≤ 3)
    (h0 : (ofPartition κ).rowLen 0 = (ofPartition ν).rowLen 0)
    (h1 : (ofPartition κ).rowLen 1 = (ofPartition ν).rowLen 1)
    (h2 : (ofPartition κ).rowLen 2 = (ofPartition ν).rowLen 2) : κ = ν := by
  apply YoungDiagram.ofPartition_injective
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  rcases r with _ | _ | _ | r
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcolκ.trans (by omega)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hcolν.trans (by omega))]

/-- Helper: the four constituents `(n)`, `(n-1, 1)`, `(n-2, 2)`, and `(n-2, 1, 1)` are pairwise
distinct for `4 ≤ n`. -/
theorem constituents_pairwise_ne {n : ℕ} (hn : 4 ≤ n) :
    Nat.Partition.indiscrete n ≠ hookPartition n 1 ∧
    Nat.Partition.indiscrete n ≠ schreyerPartition n 2 ∧
    Nat.Partition.indiscrete n ≠ hookPartition n 2 ∧
    hookPartition n 1 ≠ schreyerPartition n 2 ∧
    hookPartition n 1 ≠ hookPartition n 2 ∧
    schreyerPartition n 2 ≠ hookPartition n 2 := by
  have hne0 : ∀ {p q : n.Partition},
      (ofPartition p).rowLen 0 ≠ (ofPartition q).rowLen 0 → p ≠ q :=
    fun h heq ↦ h (congrArg (fun x : n.Partition ↦ (ofPartition x).rowLen 0) heq)
  have hne1 : ∀ {p q : n.Partition},
      (ofPartition p).rowLen 1 ≠ (ofPartition q).rowLen 1 → p ≠ q :=
    fun h heq ↦ h (congrArg (fun x : n.Partition ↦ (ofPartition x).rowLen 1) heq)
  refine ⟨hne0 ?_, hne0 ?_, hne0 ?_, hne0 ?_, hne0 ?_, hne1 ?_⟩
  · rw [rowLen_indiscrete_of_pos (by omega), rowLen_hookPartition_one (by omega)]; simp; omega
  · rw [rowLen_indiscrete_of_pos (by omega),
      rowLen_ofPartition_schreyerPartition_zero le_rfl (by omega)]; simp; omega
  · rw [rowLen_indiscrete_of_pos (by omega), rowLen_hookPartition_two (by omega)]; simp; omega
  · rw [rowLen_hookPartition_one (by omega),
      rowLen_ofPartition_schreyerPartition_zero le_rfl (by omega)]; simp; omega
  · rw [rowLen_hookPartition_one (by omega), rowLen_hookPartition_two (by omega)]; simp; omega
  · rw [rowLen_ofPartition_schreyerPartition_one le_rfl (by omega),
      rowLen_hookPartition_two (by omega)]; simp

/-- Helper: `Equiv.Perm (Fin n)` acts 2-transitively on ordered pairs of distinct elements. -/
theorem perm_exists_pair {n : ℕ} {a₀ b₀ a b : Fin n} (h₀ : a₀ ≠ b₀) (h : a ≠ b) :
    ∃ w : Equiv.Perm (Fin n), w a₀ = a ∧ w b₀ = b := by
  let w₁ : Equiv.Perm (Fin n) := Equiv.swap a₀ a
  have hb₁ : w₁ b₀ ≠ a := by
    intro heq
    exact h₀ (w₁.injective (by simp [w₁, heq]))
  let w₂ : Equiv.Perm (Fin n) := Equiv.swap (w₁ b₀) b
  refine ⟨w₂ * w₁, ?_, ?_⟩
  · simp [w₁, w₂, Equiv.swap_apply_of_ne_of_ne hb₁.symm h]
  · simp [w₂]

/-- Cells of `ofPartition (indiscrete n)` for `1 ≤ n`. -/
theorem cells_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    (ofPartition (Nat.Partition.indiscrete n)).cells = (Finset.range n).image (0, ·) := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_indiscrete_of_pos hn, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  rcases r with _ | r <;> simp

/-- Cells of `ofPartition (hookPartition n 1)` for `2 ≤ n`. -/
theorem cells_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    (ofPartition (hookPartition n 1)).cells =
      insert (1, 0) ((Finset.range (n - 1)).image (0, ·)) := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_hookPartition_one hn, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image,
    Finset.mem_range]
  rcases r with _ | _ | r <;> simp

/-- Cells of `ofPartition (schreyerPartition n 2)` for `4 ≤ n`. -/
theorem cells_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n) :
    (ofPartition (schreyerPartition n 2)).cells =
      insert (1, 0) (insert (1, 1) ((Finset.range (n - 2)).image (0, ·))) := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_schreyerPartition_two hn, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image,
    Finset.mem_range]
  rcases r with _ | _ | r
  · simp
  · simp; omega
  · simp

end PartitionRowHelpers

end Papers.arxiv_1805_06890

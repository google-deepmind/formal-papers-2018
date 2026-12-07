module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.MeasureTheory.Measure.Regular

/-!
# Symbolic Cantor Space and Carathéodory Cylinder Measure Extension

Formalization of the binary symbolic Cantor space $\{0, 1\}^{\mathbb{N}}$, its canonical
ultrametric, cylinder algebra, and Carathéodory extension from finitely additive cylinder weights
for Example 3.2 of Bilel Selmi, *Multifractal dimensions for projections of measures*
(`arXiv:1806.04636v2`, `main.tex`, lines 967–977), proved under
standard Lean axioms.

## Source correspondence

- `main.tex:967-977`: `CantorSeq`, `cantorShift`, `wordCyl`, `cantorCyl`, `wordsOfLength`,
  `CylinderWeight`, `measureOfCylinderWeight`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

/-! ### 1. Symbolic Cantor Space `CantorSeq` and Cylinder Geometry -/

section CantorSpace

/-- Infinite binary sequences $\{0, 1\}^{\mathbb{N}}$ with the ultrametric topology. -/
@[ext]
structure CantorSeq : Type where
  /-- The $n$-th binary coordinate of a sequence. -/
  toSeq : ℕ → Bool

instance : Inhabited CantorSeq := ⟨⟨fun _ ↦ false⟩⟩

noncomputable instance : MetricSpace CantorSeq :=
  MetricSpace.induced CantorSeq.toSeq (fun _ _ h ↦ CantorSeq.ext h)
    (PiNat.metricSpace (E := fun _ : ℕ ↦ Bool))

private def cantorHomeomorphPi : CantorSeq ≃ₜ (ℕ → Bool) where
  toFun := CantorSeq.toSeq
  invFun := CantorSeq.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace CantorSeq := cantorHomeomorphPi.symm.compactSpace

noncomputable instance : ProperSpace CantorSeq := inferInstance

instance : SecondCountableTopology CantorSeq := inferInstance

noncomputable instance : MeasurableSpace CantorSeq := borel CantorSeq

instance : BorelSpace CantorSeq := ⟨rfl⟩

/-- Nonarchimedean ultrametric triangle inequality on `CantorSeq`. -/
theorem dist_triangle_nonarch_cantor (x y z : CantorSeq) :
    dist x z ≤ max (dist x y) (dist y z) := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  exact PiNat.dist_triangle_nonarch x.toSeq y.toSeq z.toSeq

instance : IsUltrametricDist CantorSeq := ⟨dist_triangle_nonarch_cantor⟩

/-- Left shift on `CantorSeq`. -/
def cantorShift (x : CantorSeq) : CantorSeq := ⟨fun n ↦ x.toSeq (n + 1)⟩

/-- Definitional unfolding of `cantorShift`. -/
theorem cantorShift_def : cantorShift = fun x ↦ ⟨fun n ↦ x.toSeq (n + 1)⟩ := by rfl

/-- Coordinate formula for `cantorShift`. -/
@[simp]
theorem cantorShift_toSeq (x : CantorSeq) (n : ℕ) :
    (cantorShift x).toSeq n = x.toSeq (n + 1) := by rfl

/-- Coordinate formula for iterates of `cantorShift`. -/
@[simp]
theorem cantorShift_iterate_toSeq (k n : ℕ) (x : CantorSeq) :
    (cantorShift^[k] x).toSeq n = x.toSeq (k + n) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, cantorShift_toSeq]; congr 1; omega

/-- `cantorShift` is continuous on `CantorSeq`. -/
theorem continuous_cantorShift : Continuous cantorShift :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦
    (continuous_apply (n + 1)).comp continuous_induced_dom)

/-- `cantorShift` is Borel measurable on `CantorSeq`. -/
theorem measurable_cantorShift : Measurable cantorShift := continuous_cantorShift.measurable

/-- Cylinder set of sequences starting with a finite binary word `w`. -/
def wordCyl (w : List Bool) : Set CantorSeq :=
  {x | ∀ i : Fin w.length, x.toSeq i.1 = w[i]}

/-- Definitional unfolding of `wordCyl`. -/
theorem wordCyl_def (w : List Bool) :
    wordCyl w = {x | ∀ i : Fin w.length, x.toSeq i.1 = w[i]} := by rfl

/-- Membership characterization for `wordCyl`. -/
@[simp]
theorem mem_wordCyl_iff {x : CantorSeq} {w : List Bool} :
    x ∈ wordCyl w ↔ ∀ i : Fin w.length, x.toSeq i.1 = w[i] := Iff.rfl

/-- Characterization of cylinder membership via `List.ofFn`. -/
theorem mem_wordCyl_iff_ofFn {x : CantorSeq} {w : List Bool} :
    x ∈ wordCyl w ↔ List.ofFn (fun i : Fin w.length ↦ x.toSeq i.1) = w := by
  rw [mem_wordCyl_iff]
  refine ⟨fun h ↦ List.ext_getElem (by simp) fun i hi _ ↦ by
    simpa using h ⟨i, by simpa using hi⟩, fun h i ↦ ?_⟩
  have h1 := congrArg (fun l : List Bool ↦ l[i.1]?) h
  simpa [i.2] using h1

/-- Canonical extension of a finite word `w` by `false`. -/
def wordExtend (w : List Bool) : CantorSeq :=
  ⟨fun n ↦ if _ : n < w.length then w[n] else false⟩

/-- `wordExtend w` belongs to `wordCyl w`. -/
theorem wordExtend_mem_wordCyl (w : List Bool) : wordExtend w ∈ wordCyl w :=
  fun i ↦ by simp [wordExtend, i.2]

/-- Every `wordCyl w` is nonempty. -/
theorem wordCyl_nonempty (w : List Bool) : (wordCyl w).Nonempty :=
  ⟨wordExtend w, wordExtend_mem_wordCyl w⟩

/-- The unique cylinder of length `n` containing `x`. -/
def cantorCyl (x : CantorSeq) (n : ℕ) : Set CantorSeq :=
  wordCyl (List.ofFn fun i : Fin n ↦ x.toSeq i.1)

/-- Definitional unfolding of `cantorCyl`. -/
theorem cantorCyl_def (x : CantorSeq) (n : ℕ) :
    cantorCyl x n = wordCyl (List.ofFn fun i : Fin n ↦ x.toSeq i.1) := by rfl

/-- Membership characterization for `cantorCyl`. -/
@[simp]
theorem mem_cantorCyl_iff {x y : CantorSeq} {n : ℕ} :
    y ∈ cantorCyl x n ↔ ∀ i < n, y.toSeq i = x.toSeq i := by
  rw [cantorCyl_def, mem_wordCyl_iff]
  exact ⟨fun h i hi ↦ by simpa using h ⟨i, by simpa using hi⟩,
    fun h i ↦ have hi : i.1 < n := by simpa using i.2
      (h i.1 hi).trans (by simp)⟩

/-- Closed balls of radius $2^{-n}$ in `CantorSeq` coincide with $n$-cylinders. -/
theorem closedBall_pow_half_eq_cantorCyl (x : CantorSeq) (n : ℕ) :
    Metric.closedBall x ((1 / 2 : ℝ) ^ n) = cantorCyl x n := by
  ext y
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  change dist y.toSeq x.toSeq ≤ (1 / 2 : ℝ) ^ n ↔ y ∈ cantorCyl x n
  rw [← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff, mem_cantorCyl_iff]

@[simp]
theorem wordCyl_nil : wordCyl [] = Set.univ := by ext x; simp

/-- `wordCyl` is injective on finite words. -/
theorem wordCyl_injective : Function.Injective wordCyl := by
  intro u v huv
  wlog hle : u.length ≤ v.length generalizing u v
  · exact (this huv.symm (le_of_not_ge hle)).symm
  by_cases hlt : u.length < v.length
  · let x₀ : CantorSeq := ⟨fun n ↦ if _ : n < u.length then u[n] else true⟩
    let x₁ : CantorSeq := ⟨fun n ↦ if _ : n < u.length then u[n] else false⟩
    have hx₀ : x₀ ∈ wordCyl v := huv ▸ fun i ↦ by simp [x₀, i.2]
    have hx₁ : x₁ ∈ wordCyl v := huv ▸ fun i ↦ by simp [x₁, i.2]
    have h0 : v[u.length] = true := by simpa [x₀] using (hx₀ ⟨u.length, hlt⟩).symm
    have h1 : v[u.length] = false := by simpa [x₁] using (hx₁ ⟨u.length, hlt⟩).symm
    exact absurd (h1.symm.trans h0) Bool.false_ne_true
  · have heq : u.length = v.length := le_antisymm hle (le_of_not_gt hlt)
    have hmem : wordExtend u ∈ wordCyl v := huv ▸ wordExtend_mem_wordCyl u
    refine List.ext_getElem heq fun i hi _ ↦ ?_
    simpa [wordExtend, hi] using hmem ⟨i, heq ▸ hi⟩

/-- Concatenation of words corresponds to intersection with a shifted cylinder. -/
theorem wordCyl_append (u v : List Bool) :
    wordCyl (u ++ v) = wordCyl u ∩ cantorShift^[u.length] ⁻¹' wordCyl v := by
  ext x
  simp only [mem_wordCyl_iff, mem_inter_iff, mem_preimage, cantorShift_iterate_toSeq]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ i ↦ ?_⟩
  · have hi : i.1 < (u ++ v).length := by have := i.2; simp; omega
    simpa [List.getElem_append_left i.2] using h ⟨i.1, hi⟩
  · simpa [List.getElem_append_right] using h ⟨u.length + j.1, by simp⟩
  · by_cases hi : i.1 < u.length
    · simpa [List.getElem_append_left hi] using hu ⟨i.1, hi⟩
    · have hge : u.length ≤ i.1 := le_of_not_gt hi
      have h1 := hv ⟨i.1 - u.length, by have := i.2; simp at this; omega⟩
      rw [Nat.add_sub_cancel' hge] at h1
      simpa [List.getElem_append_right hge] using h1

theorem wordCyl_append_union (w : List Bool) :
    wordCyl (w ++ [false]) ∪ wordCyl (w ++ [true]) = wordCyl w := by
  ext x
  simp only [mem_union, mem_wordCyl_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : i.1 < (w ++ [false]).length := by have := i.2; simp
    have hi' : i.1 < (w ++ [true]).length := by have := i.2; simp
    rcases h with h0 | h1
    · simpa [List.getElem_append_left i.2] using h0 ⟨i.1, hi⟩
    · simpa [List.getElem_append_left i.2] using h1 ⟨i.1, hi'⟩
  · cases hx : x.toSeq w.length <;> [left; right] <;> intro i <;>
      by_cases hi : i.1 < w.length
    · simpa [List.getElem_append_left hi] using h ⟨i.1, hi⟩
    · have heq : i.1 = w.length := by have := i.2; simp at this; omega
      simp [heq, hx]
    · simpa [List.getElem_append_left hi] using h ⟨i.1, hi⟩
    · have heq : i.1 = w.length := by have := i.2; simp at this; omega
      simp [heq, hx]

theorem wordCyl_append_disjoint (w : List Bool) :
    Disjoint (wordCyl (w ++ [false])) (wordCyl (w ++ [true])) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    have c0 := h0 ⟨w.length, by simp⟩
    have c1 := h1 ⟨w.length, by simp⟩
    simp only [Fin.getElem_fin, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_singleton] at c0 c1
    exact Bool.false_ne_true (c0.symm.trans c1)

theorem cantorShift_preimage_wordCyl (v : List Bool) :
    cantorShift ⁻¹' wordCyl v = wordCyl (false :: v) ∪ wordCyl (true :: v) := by
  ext x
  simp only [mem_preimage, mem_union, mem_wordCyl_iff, cantorShift_toSeq]
  refine ⟨fun h ↦ ?_, fun h j ↦ h.elim (fun h ↦ by simpa using h j.succ)
    (fun h ↦ by simpa using h j.succ)⟩
  cases hx : x.toSeq 0 <;> [left; right] <;> intro i <;>
    cases i using Fin.cases <;> simp [hx, h]

theorem wordCyl_cons_disjoint (v : List Bool) :
    Disjoint (wordCyl (false :: v)) (wordCyl (true :: v)) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    have c0 := h0 ⟨0, by simp⟩
    have c1 := h1 ⟨0, by simp⟩
    dsimp only [Fin.getElem_fin] at c0 c1
    rw [List.getElem_cons_zero] at c0 c1
    exact Bool.false_ne_true (c0.symm.trans c1)

theorem wordCyl_inter_cases (u v : List Bool) :
    Disjoint (wordCyl u) (wordCyl v) ∨ wordCyl v ⊆ wordCyl u ∨
      ∃ r : List Bool, r ≠ [] ∧ v ++ r = u := by
  by_cases hd : Disjoint (wordCyl u) (wordCyl v)
  · exact Or.inl hd
  obtain ⟨x, hxu, hxv⟩ := Set.not_disjoint_iff.mp hd
  rcases le_or_gt u.length v.length with hle | hlt
  · refine Or.inr (Or.inl fun y hy i ↦
      (hy ⟨i.1, i.2.trans_le hle⟩).trans ((hxv ⟨i.1, i.2.trans_le hle⟩).symm.trans (hxu i)))
  · refine Or.inr (Or.inr ⟨u.drop v.length, by simp [hlt],
      List.ext_getElem (by simp [hlt.le]) fun i hi _ ↦ ?_⟩)
    by_cases hiv : i < v.length
    · rw [List.getElem_append_left hiv]
      exact (hxv ⟨i, hiv⟩).symm.trans (hxu ⟨i, hiv.trans hlt⟩)
    · have hge : v.length ≤ i := le_of_not_gt hiv
      rw [List.getElem_append_right hge, List.getElem_drop]; congr 1; omega

/-- Two cylinders are disjoint unless one word is a prefix of the other. -/
theorem wordCyl_disjoint_of_not_prefix {u v : List Bool} (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    Disjoint (wordCyl u) (wordCyl v) := by
  rcases wordCyl_inter_cases u v with hd | hsub | ⟨r, _, rfl⟩
  · exact hd
  · exfalso; apply huv
    obtain ⟨x, hxv⟩ := wordCyl_nonempty v
    have hxu : x ∈ wordCyl u := hsub hxv
    have hu_le : u.length ≤ v.length := by
      by_contra hlt; push Not at hlt
      let x₀ : CantorSeq := ⟨fun n ↦ if _ : n < v.length then v[n] else true⟩
      let x₁ : CantorSeq := ⟨fun n ↦ if _ : n < v.length then v[n] else false⟩
      have hx₀ : x₀ ∈ wordCyl v := fun j ↦ by simp [x₀, j.2]
      have hx₁ : x₁ ∈ wordCyl v := fun j ↦ by simp [x₁, j.2]
      have h0 : u[v.length] = true := by simpa [x₀] using (hsub hx₀ ⟨v.length, hlt⟩).symm
      have h1 : u[v.length] = false := by simpa [x₁] using (hsub hx₁ ⟨v.length, hlt⟩).symm
      exact Bool.false_ne_true (h1.symm.trans h0)
    refine ⟨v.drop u.length, List.ext_getElem (by simp [hu_le]) fun i hi _ ↦ ?_⟩
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]
      exact (hxu ⟨i, hiu⟩).symm.trans (hxv ⟨i, hiu.trans_le hu_le⟩)
    · have hge : u.length ≤ i := le_of_not_gt hiu
      rw [List.getElem_append_right hge, List.getElem_drop]
      congr 1; omega
  · exact (hvu ⟨r, rfl⟩).elim

/-- Every cylinder `wordCyl w` is open in `CantorSeq`. -/
theorem isOpen_wordCyl (w : List Bool) : IsOpen (wordCyl w) := by
  have heq : wordCyl w = ⋂ i : Fin w.length, (fun x : CantorSeq ↦ x.toSeq i.1) ⁻¹' {w[i]} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage
    ((continuous_apply i.1).comp continuous_induced_dom)

/-- Every cylinder `wordCyl w` is closed in `CantorSeq`. -/
theorem isClosed_wordCyl (w : List Bool) : IsClosed (wordCyl w) := by
  have heq : wordCyl w = ⋂ i : Fin w.length, (fun x : CantorSeq ↦ x.toSeq i.1) ⁻¹' {w[i]} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ (isClosed_discrete _).preimage
    ((continuous_apply i.1).comp continuous_induced_dom)

/-- Every cylinder `wordCyl w` is compact in `CantorSeq`. -/
theorem isCompact_wordCyl (w : List Bool) : IsCompact (wordCyl w) := (isClosed_wordCyl w).isCompact

/-- Every cylinder `wordCyl w` is Borel measurable in `CantorSeq`. -/
theorem measurableSet_wordCyl (w : List Bool) : MeasurableSet (wordCyl w) :=
  (isOpen_wordCyl w).measurableSet

/-- Finite set of all binary words of length `n`. -/
def wordsOfLength (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn (α := Bool) (n := n))

/-- Definitional unfolding of `wordsOfLength`. -/
theorem wordsOfLength_def (n : ℕ) :
    wordsOfLength n = Finset.univ.image (List.ofFn (α := Bool) (n := n)) := by rfl

@[simp]
theorem mem_wordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  rw [wordsOfLength_def, Finset.mem_image]
  exact ⟨by rintro ⟨f, _, rfl⟩; simp,
    by rintro rfl; exact ⟨fun i ↦ w[i], Finset.mem_univ _,
      List.ext_getElem (by simp) fun i hi _ ↦ by simp⟩⟩

theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  rw [wordsOfLength_def, Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem biUnion_wordsOfLength (n : ℕ) : (⋃ w ∈ wordsOfLength n, wordCyl w) = Set.univ := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
  exact ⟨List.ofFn (fun i : Fin n ↦ x.toSeq i.1), mem_wordsOfLength.mpr (by simp),
    mem_wordCyl_iff_ofFn.mpr (List.ext_getElem (by simp) fun i hi _ ↦ by simp)⟩

theorem pairwiseDisjoint_wordCyl (n : ℕ) :
    (wordsOfLength n : Set (List Bool)).PairwiseDisjoint wordCyl := by
  intro u hu v hv huv
  rw [Function.onFun, Set.disjoint_left]
  intro x hxu hxv
  have hu' : u.length = n := mem_wordsOfLength.mp (Finset.mem_coe.mp hu)
  have hv' : v.length = n := mem_wordsOfLength.mp (Finset.mem_coe.mp hv)
  apply huv
  rw [← mem_wordCyl_iff_ofFn.mp hxu, ← mem_wordCyl_iff_ofFn.mp hxv]
  refine List.ext_getElem (by simp [hu', hv']) fun i hi _ ↦ by simp

theorem sum_wordsOfLength_add {M : Type*} [AddCommMonoid M]
    (m n : ℕ) (f : List Bool → M) :
    ∑ w ∈ wordsOfLength (m + n), f w =
      ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, f (u ++ v) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun uv _ ↦ uv.1 ++ uv.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro ⟨u, v⟩ huv; simp only [Finset.mem_product, mem_wordsOfLength] at huv ⊢; simp [huv]
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.mem_product, mem_wordsOfLength] at h₁ h₂
    have h := List.append_inj heq (h₁.1.trans h₂.1.symm)
    exact Prod.ext h.1 h.2
  · intro w hw; rw [mem_wordsOfLength] at hw
    exact ⟨(w.take m, w.drop m), Finset.mem_product.mpr
      ⟨mem_wordsOfLength.mpr (by simp [hw]), mem_wordsOfLength.mpr (by simp [hw])⟩, by simp⟩

theorem sum_wordsOfLength_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List Bool → M) :
    ∑ w ∈ wordsOfLength (n + 1), f w =
      ∑ u ∈ wordsOfLength n, (f (u ++ [false]) + f (u ++ [true])) := by
  rw [sum_wordsOfLength_add n 1 f]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hw1 : wordsOfLength 1 = {[false], [true]} := by
    ext w
    simp only [mem_wordsOfLength, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
    cases w with
    | nil => simp at h
    | cons b t =>
      obtain rfl : t = [] := List.length_eq_zero_iff.mp (by simpa using h)
      cases b <;> simp
  rw [hw1, Finset.sum_pair (by decide)]

theorem measure_wordCyl_eq_sum_append (μ : Measure CantorSeq) (u : List Bool) (n : ℕ) :
    μ (wordCyl u) = ∑ v ∈ wordsOfLength n, μ (wordCyl (u ++ v)) := by
  have hsub : wordCyl u = ⋃ v ∈ wordsOfLength n, wordCyl (u ++ v) := by
    ext x
    simp only [wordCyl_append, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]
    refine ⟨fun hx ↦ ⟨List.ofFn (fun i : Fin n ↦ (cantorShift^[u.length] x).toSeq i.1),
      mem_wordsOfLength.mpr (by simp), hx,
      mem_wordCyl_iff_ofFn.mpr (List.ext_getElem (by simp) fun i hi _ ↦ by simp)⟩,
      by rintro ⟨_, _, hx, _⟩; exact hx⟩
  rw [hsub, measure_biUnion_finset]
  · intro v₁ hv₁ v₂ hv₂ hne
    refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
    simp only [wordCyl_append, mem_inter_iff, mem_preimage] at h1 h2
    exact (pairwiseDisjoint_wordCyl n hv₁ hv₂ hne).le_bot ⟨h1.2, h2.2⟩
  · intro v _; exact measurableSet_wordCyl _

theorem sum_real_wordCyl_eq_one (μ : Measure CantorSeq) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w ∈ wordsOfLength n, μ.real (wordCyl w) = 1 := by
  have h := congrArg ENNReal.toReal (measure_wordCyl_eq_sum_append μ [] n)
  simp only [wordCyl_nil, List.nil_append, measure_univ, ENNReal.toReal_one] at h
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] at h
  exact h.symm

theorem isOpen_eq_iUnion_wordCyl (U : Set CantorSeq) (hU : IsOpen U) :
    ∃ (F : ℕ → Finset (List Bool)),
      (∀ N, F N ⊆ wordsOfLength N) ∧
      (∀ N, (⋃ w ∈ F N, wordCyl w) ⊆ U) ∧
      Monotone (fun N ↦ ⋃ w ∈ F N, wordCyl w) ∧
      (⋃ N : ℕ, ⋃ w ∈ F N, wordCyl w) = U := by
  classical
  let F : ℕ → Finset (List Bool) := fun N ↦ (wordsOfLength N).filter (fun w ↦ wordCyl w ⊆ U)
  refine ⟨F, fun N ↦ Finset.filter_subset _ _, fun N x hx ↦ ?_, fun m n hmn x hx ↦ ?_, ?_⟩
  · simp only [F, mem_iUnion, Finset.mem_filter, exists_prop] at hx
    exact hx.choose_spec.1.2 hx.choose_spec.2
  · simp only [F, mem_iUnion, Finset.mem_filter, mem_wordsOfLength, exists_prop] at hx ⊢
    obtain ⟨u, ⟨hu, huU⟩, hxu⟩ := hx
    let w := List.ofFn (fun i : Fin n ↦ x.toSeq i.1)
    have hxw : x ∈ wordCyl w := mem_wordCyl_iff.mpr fun i ↦ by simp [w]
    have hwu : wordCyl w ⊆ wordCyl u := fun y hy i ↦ by
      have hin : i.1 < n := i.2.trans_le (hu ▸ hmn)
      have h1 : y.toSeq i.1 = x.toSeq i.1 := by simpa [w, hin] using hy ⟨i.1, by simp [w, hin]⟩
      exact h1.trans (hxu i)
    exact ⟨w, ⟨by simp [w], hwu.trans huU⟩, hxw⟩
  · ext x
    simp only [F, mem_iUnion, Finset.mem_filter, mem_wordsOfLength, exists_prop]
    refine ⟨by rintro ⟨N, w, ⟨-, hwU⟩, hxw⟩; exact hwU hxw, fun hx ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    let w := List.ofFn (fun i : Fin n ↦ x.toSeq i.1)
    have hwU : wordCyl w ⊆ U := fun y hy ↦ by
      have hy' : ∀ i < n, y.toSeq i = x.toSeq i := fun i hi ↦ by
        simpa [w, hi] using hy ⟨i, by simp [w, hi]⟩
      exact hball ((mem_closedBall.mp
        ((closedBall_pow_half_eq_cantorCyl x n).symm ▸ mem_cantorCyl_iff.mpr hy')).trans_lt hn)
    exact ⟨n, w, ⟨by simp [w], hwU⟩, mem_wordCyl_iff.mpr fun i ↦ by simp [w]⟩

private lemma borel_eq_generateFrom_wordCyl :
    (inferInstance : MeasurableSpace CantorSeq) =
      MeasurableSpace.generateFrom (Set.range wordCyl) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le
    (by rintro _ ⟨w, rfl⟩; exact measurableSet_wordCyl w))
  rw [BorelSpace.measurable_eq (α := CantorSeq), borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
  obtain ⟨F, -, -, -, hU⟩ := isOpen_eq_iUnion_wordCyl sᶜ hs.isOpen_compl
  rw [← compl_compl s, ← hU]
  exact (MeasurableSet.iUnion fun N ↦ MeasurableSet.biUnion (F N).countable_toSet fun w _ ↦
    MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self w)).compl

/-- Two finite Borel measures on `CantorSeq` agreeing on all `wordCyl` coincide. -/
theorem ext_of_wordCyl_eq {μ ν : Measure CantorSeq} [IsFiniteMeasure μ]
    (h : ∀ w : List Bool, μ (wordCyl w) = ν (wordCyl w)) : μ = ν := by
  refine ext_of_generate_finite (Set.range wordCyl) borel_eq_generateFrom_wordCyl ?_
    (by rintro _ ⟨w, rfl⟩; exact h w) (by simpa [wordCyl_nil] using h [])
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  rcases wordCyl_inter_cases u v with hd | hsub | ⟨r, _, rfl⟩
  · obtain ⟨x, hxu, hxv⟩ := hne
    exact (Set.disjoint_left.mp hd hxu hxv).elim
  · rw [Set.inter_eq_right.mpr hsub]; exact Set.mem_range_self v
  · rw [Set.inter_eq_left.mpr (by rw [wordCyl_append]; exact Set.inter_subset_left)]
    exact Set.mem_range_self (v ++ r)

end CantorSpace

/-! ### 2. Carathéodory Measure from Additive Cylinder Weights -/

section CaratheodoryCylinder

/-- Finitely additive cylinder weights on finite binary words. -/
structure CylinderWeight where
  /-- Mass assigned to each cylinder `wordCyl w`. -/
  weight : List Bool → ℝ≥0
  /-- Normalization on the empty word (`wordCyl [] = univ`). -/
  weight_nil : weight [] = 1
  /-- Binary splitting additivity. -/
  weight_add : ∀ w : List Bool, weight w = weight (w ++ [false]) + weight (w ++ [true])

private noncomputable def cylPreMeasure (w : CylinderWeight) (s : Set CantorSeq) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  if s = ∅ then 0 else ⨅ (u : List Bool) (_ : s = wordCyl u), (w.weight u : ℝ≥0∞)

private lemma cylPreMeasure_empty (w : CylinderWeight) : cylPreMeasure w ∅ = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma cylPreMeasure_wordCyl (w : CylinderWeight) (u : List Bool) :
    cylPreMeasure w (wordCyl u) = (w.weight u : ℝ≥0∞) := by
  simp only [cylPreMeasure, (wordCyl_nonempty u).ne_empty, ↓reduceIte]
  exact le_antisymm (le_trans (iInf_le _ u) (iInf_le _ rfl))
    (le_iInf₂ fun v hv ↦ by rw [wordCyl_injective hv])

private noncomputable def cylOuterMeasure (w : CylinderWeight) : OuterMeasure CantorSeq :=
  OuterMeasure.ofFunction (cylPreMeasure w) (cylPreMeasure_empty w)

private lemma cylOuterMeasure_wordCyl_diff_le (w : CylinderWeight) (v r : List Bool) :
    (w.weight (v ++ r) : ℝ≥0∞) + cylOuterMeasure w (wordCyl v \ wordCyl (v ++ r)) ≤
      (w.weight v : ℝ≥0∞) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r b ih =>
    have hsub : wordCyl v \ wordCyl (v ++ (r ++ [b])) ⊆
        (wordCyl v \ wordCyl (v ++ r)) ∪ wordCyl (v ++ r ++ [!b]) := fun x ⟨hxv, hxnot⟩ ↦ by
      by_cases hxr : x ∈ wordCyl (v ++ r)
      · right
        have hun : x ∈ wordCyl (v ++ r ++ [false]) ∪ wordCyl (v ++ r ++ [true]) := by
          rwa [wordCyl_append_union]
        cases b <;> rcases hun with h0 | h1
        · exact absurd (by simpa [List.append_assoc] using h0) hxnot
        · exact h1
        · exact h0
        · exact absurd (by simpa [List.append_assoc] using h1) hxnot
      · exact Or.inl ⟨hxv, hxr⟩
    have hm : cylOuterMeasure w (wordCyl v \ wordCyl (v ++ (r ++ [b]))) ≤
        cylOuterMeasure w (wordCyl v \ wordCyl (v ++ r)) + (w.weight (v ++ r ++ [!b]) : ℝ≥0∞) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl ((OuterMeasure.ofFunction_le _).trans_eq (cylPreMeasure_wordCyl w _))))
    have hadd : (w.weight (v ++ (r ++ [b])) : ℝ≥0∞) + (w.weight (v ++ r ++ [!b]) : ℝ≥0∞) =
        (w.weight (v ++ r) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← List.append_assoc, w.weight_add (v ++ r), ENNReal.coe_add]
      cases b
      · rfl
      · exact add_comm _ _
    calc (w.weight (v ++ (r ++ [b])) : ℝ≥0∞) +
          cylOuterMeasure w (wordCyl v \ wordCyl (v ++ (r ++ [b])))
      _ ≤ (w.weight (v ++ (r ++ [b])) : ℝ≥0∞) +
            (cylOuterMeasure w (wordCyl v \ wordCyl (v ++ r)) +
              (w.weight (v ++ r ++ [!b]) : ℝ≥0∞)) := add_le_add le_rfl hm
      _ = (w.weight (v ++ r) : ℝ≥0∞) + cylOuterMeasure w (wordCyl v \ wordCyl (v ++ r)) := by
          rw [← hadd]; ring
      _ ≤ (w.weight v : ℝ≥0∞) := ih

private lemma cylOuterMeasure_isCaratheodory_wordCyl (w : CylinderWeight) (u : List Bool) :
    (cylOuterMeasure w).IsCaratheodory (wordCyl u) := by
  classical
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro t
  conv_rhs =>
    rw [cylOuterMeasure, OuterMeasure.ofFunction_eq_iInf_mem _ _
      (P := fun s ↦ s = ∅ ∨ ∃ v, s = wordCyl v) fun s hs ↦ by
      by_cases h0 : s = ∅
      · exact (hs (Or.inl h0)).elim
      · simp only [cylPreMeasure, h0, ↓reduceIte, iInf_eq_top]
        intro v hv; exact (hs (Or.inr ⟨v, hv⟩)).elim]
  refine le_iInf fun f ↦ le_iInf fun hfP ↦ le_iInf fun hsub ↦ ?_
  have h1 : cylOuterMeasure w (t ∩ wordCyl u) ≤ ∑' i, cylOuterMeasure w (f i ∩ wordCyl u) :=
    (measure_mono ((Set.inter_subset_inter_left _ hsub).trans_eq (Set.iUnion_inter _ _))).trans
      (measure_iUnion_le _)
  have h2 : cylOuterMeasure w (t \ wordCyl u) ≤ ∑' i, cylOuterMeasure w (f i \ wordCyl u) :=
    (measure_mono ((Set.sdiff_subset_sdiff_left hsub).trans_eq (Set.iUnion_sdiff _ _))).trans
      (measure_iUnion_le _)
  refine (add_le_add h1 h2).trans ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  rcases hfP i with h0 | ⟨v, hv⟩
  · simp [h0, cylPreMeasure_empty]
  · rw [hv, cylPreMeasure_wordCyl]
    rcases wordCyl_inter_cases u v with hd | hvu | ⟨r, _, rfl⟩
    · rw [hd.symm.inter_eq, hd.symm.sdiff_eq_left, measure_empty, zero_add]
      exact (OuterMeasure.ofFunction_le _).trans_eq (cylPreMeasure_wordCyl w v)
    · rw [Set.inter_eq_left.mpr hvu, Set.sdiff_eq_empty.mpr hvu, measure_empty, add_zero]
      exact (OuterMeasure.ofFunction_le _).trans_eq (cylPreMeasure_wordCyl w v)
    · rw [Set.inter_eq_right.mpr (by rw [wordCyl_append]; exact Set.inter_subset_left)]
      exact (add_le_add ((OuterMeasure.ofFunction_le _).trans_eq (cylPreMeasure_wordCyl w _))
        le_rfl).trans (cylOuterMeasure_wordCyl_diff_le w v r)

private lemma measurableSpace_le_cylOuterMeasure_caratheodory (w : CylinderWeight) :
    (inferInstance : MeasurableSpace CantorSeq) ≤ (cylOuterMeasure w).caratheodory := by
  rw [borel_eq_generateFrom_wordCyl]
  exact MeasurableSpace.generateFrom_le
    (by rintro _ ⟨u, rfl⟩; exact cylOuterMeasure_isCaratheodory_wordCyl w u)

private lemma sum_extensions_weight (w : CylinderWeight) (u : List Bool) {N : ℕ}
    (hu : u.length ≤ N) :
    ∑ y ∈ wordsOfLength N,
      (wordCyl u).indicator (fun _ ↦ (w.weight y : ℝ≥0∞)) (wordExtend y) =
        (w.weight u : ℝ≥0∞) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  induction k with
  | zero =>
    rw [add_zero, Finset.sum_eq_single u]
    · simp [wordExtend_mem_wordCyl u]
    · intro y hy hyu
      rw [mem_wordsOfLength] at hy
      by_cases h : wordExtend y ∈ wordCyl u
      · have hu' : u.length = y.length := hy.symm
        exact (hyu (List.ext_getElem hy fun i hi _ ↦ by
          simpa [wordExtend, hu', hi] using h ⟨i, hu' ▸ hi⟩)).elim
      · simp [h]
    · intro hnu; exact (hnu (mem_wordsOfLength.mpr rfl)).elim
  | succ k ih =>
    rw [← add_assoc, sum_wordsOfLength_succ]
    have hsplit : ∀ z ∈ wordsOfLength (u.length + k),
        (wordCyl u).indicator (fun _ ↦ (w.weight (z ++ [false]) : ℝ≥0∞))
          (wordExtend (z ++ [false])) +
        (wordCyl u).indicator (fun _ ↦ (w.weight (z ++ [true]) : ℝ≥0∞))
          (wordExtend (z ++ [true])) =
        (wordCyl u).indicator (fun _ ↦ (w.weight z : ℝ≥0∞)) (wordExtend z) := by
      intro z hz
      rw [mem_wordsOfLength] at hz
      have hiff (b : Bool) : wordExtend (z ++ [b]) ∈ wordCyl u ↔ wordExtend z ∈ wordCyl u := by
        simp only [mem_wordCyl_iff, wordExtend]
        refine forall_congr' fun i ↦ ?_
        have hi : i.1 < z.length := i.2.trans_le (by omega)
        have hib : i.1 < (z ++ [b]).length := by simp; omega
        rw [dite_eq_left_of_eq_true (eq_true hib), dite_eq_left_of_eq_true (eq_true hi),
          List.getElem_append_left hi]
      by_cases hmem : wordExtend z ∈ wordCyl u
      · simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hiff _).mpr hmem)]
        simpa using (congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (w.weight_add z)).symm
      · simp only [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (mt (hiff _).mp hmem), add_zero]
    rw [Finset.sum_congr rfl hsplit]; exact ih (by omega)

private lemma cylOuterMeasure_wordCyl_eq (w : CylinderWeight) (u : List Bool) :
    cylOuterMeasure w (wordCyl u) = (w.weight u : ℝ≥0∞) := by
  classical
  refine le_antisymm ((OuterMeasure.ofFunction_le _).trans_eq (cylPreMeasure_wordCyl w u)) ?_
  rw [cylOuterMeasure, OuterMeasure.ofFunction_eq_iInf_mem _ _
    (P := fun s ↦ s = ∅ ∨ ∃ v, s = wordCyl v) fun s hs ↦ by
    by_cases h0 : s = ∅
    · exact (hs (Or.inl h0)).elim
    · simp only [cylPreMeasure, h0, ↓reduceIte, iInf_eq_top]
      intro v hv; exact (hs (Or.inr ⟨v, hv⟩)).elim]
  refine le_iInf fun f ↦ le_iInf fun hfP ↦ le_iInf fun hsub ↦ ?_
  obtain ⟨I, hI⟩ := (isCompact_wordCyl u).elim_finite_subcover f
    (fun i ↦ (hfP i).elim (fun h ↦ h ▸ isOpen_empty) (fun ⟨v, hv⟩ ↦ hv ▸ isOpen_wordCyl v)) hsub
  let lenOf : ℕ → ℕ := fun i ↦ if h : ∃ v, f i = wordCyl v then h.choose.length else 0
  let N : ℕ := max u.length (I.sup lenOf)
  calc (w.weight u : ℝ≥0∞)
    _ = ∑ y ∈ wordsOfLength N,
          (wordCyl u).indicator (fun _ ↦ (w.weight y : ℝ≥0∞)) (wordExtend y) :=
        (sum_extensions_weight w u (le_max_left _ _)).symm
    _ ≤ ∑ y ∈ wordsOfLength N,
          ∑ i ∈ I, (f i).indicator (fun _ ↦ (w.weight y : ℝ≥0∞)) (wordExtend y) :=
        Finset.sum_le_sum fun y _ ↦ by
          by_cases hy : wordExtend y ∈ wordCyl u
          · obtain ⟨i, hiI, hyi⟩ := mem_iUnion₂.mp (hI hy)
            simpa [Set.indicator_of_mem hy, Set.indicator_of_mem hyi] using Finset.single_le_sum
              (f := fun j ↦ (f j).indicator (fun _ ↦ (w.weight y : ℝ≥0∞)) (wordExtend y))
              (fun _ _ ↦ by positivity) hiI
          · simp [Set.indicator_of_notMem hy]
    _ = ∑ i ∈ I, ∑ y ∈ wordsOfLength N,
          (f i).indicator (fun _ ↦ (w.weight y : ℝ≥0∞)) (wordExtend y) := Finset.sum_comm
    _ ≤ ∑ i ∈ I, cylPreMeasure w (f i) := Finset.sum_le_sum fun i hi ↦ by
        rcases hfP i with h0 | ⟨v, hv⟩
        · simp [h0, cylPreMeasure_empty]
        · have hvlen : v.length ≤ N := by
            have hex : ∃ v', f i = wordCyl v' := ⟨v, hv⟩
            have hlen : lenOf i = v.length := by
              simp only [lenOf, dite_eq_left_of_eq_true (eq_true hex)]
              exact congrArg List.length (wordCyl_injective (hex.choose_spec.symm.trans hv))
            exact hlen ▸ (Finset.le_sup hi).trans (le_max_right _ _)
          rw [hv, cylPreMeasure_wordCyl, sum_extensions_weight w v hvlen]
    _ ≤ ∑' i, cylPreMeasure w (f i) := sum_le_tsum I

/-- Carathéodory Borel probability measure extending a `CylinderWeight`. -/
noncomputable def measureOfCylinderWeight (w : CylinderWeight) : Measure CantorSeq :=
  (cylOuterMeasure w).toMeasure (measurableSpace_le_cylOuterMeasure_caratheodory w)

/-- Evaluation of `measureOfCylinderWeight` on any cylinder `wordCyl u`. -/
@[simp]
theorem measureOfCylinderWeight_wordCyl (w : CylinderWeight) (u : List Bool) :
    measureOfCylinderWeight w (wordCyl u) = (w.weight u : ℝ≥0∞) :=
  (toMeasure_apply _ _ (measurableSet_wordCyl u)).trans (cylOuterMeasure_wordCyl_eq w u)

/-- Real-valued mass of `wordCyl u` under `measureOfCylinderWeight`. -/
@[simp]
theorem measureOfCylinderWeight_real_wordCyl (w : CylinderWeight) (u : List Bool) :
    (measureOfCylinderWeight w).real (wordCyl u) = (w.weight u : ℝ) := by
  simp [Measure.real, measureOfCylinderWeight_wordCyl w u]

instance isProbabilityMeasure_measureOfCylinderWeight (w : CylinderWeight) :
    IsProbabilityMeasure (measureOfCylinderWeight w) :=
  ⟨by rw [← wordCyl_nil, measureOfCylinderWeight_wordCyl, w.weight_nil, ENNReal.coe_one]⟩

end CaratheodoryCylinder

end Papers.arxiv_1806_04636

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import PaperLib.RingTheory.NovikovSeries.Closure
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.Field

/-!
# Isometric Embedding of Separable Ultrametric Spaces into Valued Fields

This module formalizes Theorem 3 (Schikhof, §A.10, Corollary) cited in Section 7 of
Robert Kenny, *"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Any separable ultrametric space `X : Type u` admits an isometric embedding into a separable
  (and complete) nonarchimedean normed field `K : Type u`.

The construction embeds a countable dense sequence `(d n)` inductively into the minimal real
Novikov field `TauCeti.NovikovSeries.minNovikovField ℚ`, takes the topological closure of the
generated countable subfield inside that complete ultrametric field, extends the isometry from the
dense image to all of `X`, and lifts the resulting separable complete nonarchimedean field to
universe `u`.

## Source correspondence

- `short5crev2.tex`, Section 7:
  - Theorem 3 (L3036–3039, Schikhof §A.10 Corollary):
    `exists_isometry_into_complete_separable_nonarchimedean_field`,
    `exists_isometry_into_separable_nonarchimedean_field`.
-/

public section

open scoped Topology
open Filter TopologicalSpace

namespace Papers.arxiv_1801_10280

universe u

/-! ### Countable Subfield Closures and Universe Lifting -/

section FieldConstruction

private theorem countable_subfield_closure {F : Type*} [Field F] {s : Set F}
    (hs : s.Countable) : Countable (Subfield.closure s) := by
  classical
  let step : ℕ → Set F := Nat.rec (s ∪ {0, 1}) fun _ T ↦
    T ∪ Set.image2 (· + ·) T T ∪ Set.image2 (· * ·) T T ∪ (Neg.neg '' T) ∪ (Inv.inv '' T)
  have hcount : ∀ n, (step n).Countable := by
    intro n
    induction n with
    | zero => exact hs.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ _ ih =>
      exact (((ih.union (ih.image2 ih _)).union (ih.image2 ih _)).union (ih.image _)).union
        (ih.image _)
  have hmono : ∀ n, step n ⊆ step (n + 1) := fun _ _ hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hmono_le : ∀ {m n}, m ≤ n → step m ⊆ step n := fun h ↦ by
    induction h with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let U : Set F := ⋃ n, step n
  have hU_count : U.Countable := Set.countable_iUnion hcount
  let K₀ : Subfield F :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inl (Or.inl (Or.inr
          ⟨a, hmono_le (le_max_left n m) hn, b, hmono_le (le_max_right n m) hm, rfl⟩)))⟩
      neg_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨a, hn, rfl⟩)⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inl (Or.inr
          ⟨a, hmono_le (le_max_left n m) hn, b, hmono_le (le_max_right n m) hm, rfl⟩))⟩
      inv_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩ }
  have hle : Subfield.closure s ≤ K₀ :=
    Subfield.closure_le.mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (hU_count.mono hle).to_subtype

private theorem separableSpace_topologicalClosure_of_countable {F : Type*} [NormedField F]
    {s : Set F} (hs : s.Countable) :
    SeparableSpace (Subfield.closure s).topologicalClosure := by
  let F₀ := Subfield.closure s
  let D : Set F₀.topologicalClosure := { x | (x : F) ∈ F₀ }
  have hF₀_count : (F₀ : Set F).Countable :=
    Set.countable_coe_iff.mp (countable_subfield_closure hs)
  have hD_count : D.Countable := hF₀_count.preimage Subtype.coe_injective
  have hD_dense : Dense D := by
    rw [Metric.dense_iff]
    intro x r hr
    have hx : (x : F) ∈ closure (F₀ : Set F) := x.2
    obtain ⟨y, hyF, hyd⟩ := Metric.mem_closure_iff.mp hx r hr
    refine ⟨⟨y, F₀.le_topologicalClosure hyF⟩, ?_, hyF⟩
    exact Metric.mem_ball.mpr (dist_comm (x : F) y ▸ hyd)
  exact ⟨⟨D, hD_count, hD_dense⟩⟩

private lemma exists_lift_of_type_zero {X : Type u} [MetricSpace X] (K₀ : Type)
    [NormedField K₀] [IsUltrametricDist K₀] [SeparableSpace K₀] [CompleteSpace K₀]
    (f₀ : X → K₀) (hf₀ : Isometry f₀) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K)
      (_ : SeparableSpace K) (_ : CompleteSpace K) (f : X → K), Isometry f := by
  let instNF : NormedField (ULift.{u} K₀) :=
    { toField := inferInstance
      toMetricSpace := inferInstance
      toNorm := inferInstance
      dist_eq x y := NormedField.dist_eq x.down y.down
      norm_mul a b := norm_mul a.down b.down }
  have instUltra : @IsUltrametricDist (ULift.{u} K₀) instNF.toDist :=
    ⟨fun x y z ↦ dist_triangle_max x.down y.down z.down⟩
  have instSep : @SeparableSpace (ULift.{u} K₀)
      instNF.toMetricSpace.toUniformSpace.toTopologicalSpace :=
    (Homeomorph.ulift.symm.surjective.denseRange).separableSpace
      Homeomorph.ulift.symm.continuous
  have instComp : @CompleteSpace (ULift.{u} K₀) instNF.toUniformSpace :=
    ULift.instCompleteSpace
  have hup : Isometry (ULift.up : K₀ → ULift.{u} K₀) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  exact ⟨ULift.{u} K₀, instNF, instUltra, instSep, instComp, ULift.up ∘ f₀, hup.comp hf₀⟩

end FieldConstruction

/-! ### Inductive Ultrametric Embedding into `minNovikovField ℚ` -/

section InductiveEmbedding

open TauCeti.NovikovSeries

private lemma exp_neg_le_norm_of_coeff_ne_zero {a : minNovikovField ℚ} {γ : ℝ}
    (h : a.coeff γ ≠ 0) : Real.exp (-γ) ≤ ‖a‖ := by
  have ha : a ≠ 0 := by
    intro ha0
    apply h
    simp [ha0]
  rw [norm_minNovikovField_eq, minNovikovNorm_of_ne_zero ha, Real.exp_le_exp, neg_le_neg_iff]
  exact order_le_of_coeff_ne_zero h

private lemma exists_next_novikov {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (d : ℕ → X) (n : ℕ) (prev : Fin (n + 1) → minNovikovField ℚ)
    (hprev : ∀ i j : Fin (n + 1), ‖prev i - prev j‖ = dist (d i.1) (d j.1)) :
    ∃ y : minNovikovField ℚ, ∀ j : Fin (n + 1), ‖y - prev j‖ = dist (d (n + 1)) (d j.1) := by
  classical
  by_cases hmem : ∃ i : Fin (n + 1), d (n + 1) = d i.1
  · obtain ⟨i, hi⟩ := hmem
    refine ⟨prev i, fun j ↦ ?_⟩
    rw [hprev i j, hi]
  · push Not at hmem
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin (n + 1) ↦ dist (d (n + 1)) (d i.1)) Finset.univ_nonempty
    set r : ℝ := dist (d (n + 1)) (d i₀.1)
    have hr_pos : 0 < r := dist_pos.mpr (hmem i₀)
    set γ : ℝ := -Real.log r
    let bad : Set ℚ := insert 0 (Set.range fun j : Fin (n + 1) ↦ (prev j - prev i₀).coeff γ)
    have hbad : bad.Finite := (Set.finite_range _).insert 0
    obtain ⟨c, -, hc_not⟩ := (Set.infinite_univ.sdiff hbad).nonempty
    have hc_ne : c ≠ 0 := fun h0 ↦ hc_not (h0 ▸ Set.mem_insert 0 _)
    have hc_diff : ∀ j : Fin (n + 1), c ≠ (prev j - prev i₀).coeff γ := fun j heq ↦
      hc_not (Set.mem_insert_of_mem 0 ⟨j, heq.symm⟩)
    let s : minNovikovField ℚ := single γ c
    have hs_norm : ‖s‖ = r := by
      rw [norm_minNovikovField_eq, minNovikovNorm_single γ hc_ne, neg_neg, Real.exp_log hr_pos]
    refine ⟨prev i₀ + s, fun j ↦ ?_⟩
    have hj_le : r ≤ dist (d (n + 1)) (d j.1) := hi₀ j (Finset.mem_univ j)
    have hsub_eq : prev i₀ + s - prev j = (prev i₀ - prev j) + s := by ring
    rcases le_or_gt (dist (d i₀.1) (d j.1)) r with hle | hgt
    · have hdist_eq : dist (d (n + 1)) (d j.1) = r := by
        apply le_antisymm _ hj_le
        exact (dist_triangle_max (d (n + 1)) (d i₀.1) (d j.1)).trans (max_le le_rfl hle)
      rw [hdist_eq]
      apply le_antisymm
      · rw [hsub_eq]
        refine (IsUltrametricDist.norm_add_le_max (prev i₀ - prev j) s).trans
          (max_le ?_ hs_norm.le)
        rw [hprev i₀ j]
        exact hle
      · have hcoeff_ne : (prev i₀ + s - prev j).coeff γ ≠ 0 := by
          have hsub' : prev i₀ + s - prev j = s - (prev j - prev i₀) := by ring
          rw [hsub', coeff_sub, coeff_single_same]
          exact sub_ne_zero.mpr (hc_diff j)
        have hexp := exp_neg_le_norm_of_coeff_ne_zero hcoeff_ne
        rwa [neg_neg, Real.exp_log hr_pos] at hexp
    · have hdist_eq : dist (d (n + 1)) (d j.1) = dist (d i₀.1) (d j.1) := by
        have hne : dist (d (n + 1)) (d i₀.1) ≠ dist (d i₀.1) (d j.1) := hgt.ne
        rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist (d (n + 1)) (d i₀.1) (d j.1) hne,
          max_eq_right hgt.le]
      have hnorm_ne : ‖prev i₀ - prev j‖ ≠ ‖s‖ := by
        rw [hprev i₀ j, hs_norm]
        exact hgt.ne'
      rw [hdist_eq, hsub_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm_ne,
        hprev i₀ j, hs_norm, max_eq_left hgt.le]

private noncomputable def extendPrefix {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (d : ℕ → X) : ∀ n : ℕ, { f : Fin (n + 1) → minNovikovField ℚ //
      ∀ i j : Fin (n + 1), ‖f i - f j‖ = dist (d i.1) (d j.1) }
  | 0 => ⟨fun _ ↦ 0, fun i j ↦ by
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi hj
      simp⟩
  | n + 1 =>
    let prev := extendPrefix d n
    let h := exists_next_novikov d n prev.1 prev.2
    ⟨Fin.snoc prev.1 h.choose, fun i j ↦ by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
          exact h.choose_spec j'
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          rw [norm_sub_rev, dist_comm]
          exact h.choose_spec i'
        | cast j' =>
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact prev.2 i' j'⟩

private lemma extendPrefix_agree {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (d : ℕ → X) (i k : ℕ) :
    (extendPrefix d (i + k)).1 ⟨i, by omega⟩ = (extendPrefix d i).1 (Fin.last i) := by
  induction k with
  | zero => congr 1
  | succ k ih =>
    have hlt : i < i + k + 1 := by omega
    have hstep : (extendPrefix d (i + k + 1)).1 ⟨i, by omega⟩ =
        (extendPrefix d (i + k)).1 ⟨i, hlt⟩ :=
      Fin.snoc_castSucc (α := fun _ ↦ minNovikovField ℚ) _ (extendPrefix d (i + k)).1 ⟨i, hlt⟩
    exact hstep.trans ih

private lemma exists_isometric_seq_into_minNovikov {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] (d : ℕ → X) :
    ∃ g : ℕ → minNovikovField ℚ, ∀ i j : ℕ, ‖g i - g j‖ = dist (d i) (d j) := by
  let g : ℕ → minNovikovField ℚ := fun n ↦ (extendPrefix d n).1 (Fin.last n)
  refine ⟨g, fun i j ↦ ?_⟩
  wlog hij : i ≤ j generalizing i j
  · rw [norm_sub_rev, dist_comm]
    exact this j i (le_of_not_ge hij)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hi_eq : g i = (extendPrefix d (i + k)).1 ⟨i, by omega⟩ :=
    (extendPrefix_agree d i k).symm
  have hj_eq : g (i + k) = (extendPrefix d (i + k)).1 ⟨i + k, by omega⟩ := by
    dsimp [g]
    congr 1
  rw [hi_eq, hj_eq]
  exact (extendPrefix d (i + k)).2 ⟨i, by omega⟩ ⟨i + k, by omega⟩

end InductiveEmbedding

/-! ### Main Embedding Theorem (Theorem 3) -/

section MainTheorems

/-- Complete-field refinement of the ultrametric embedding theorem: every separable ultrametric
space embeds isometrically into a complete separable nonarchimedean valued field. -/
theorem exists_isometry_into_complete_separable_nonarchimedean_field {X : Type u}
    [MetricSpace X] [IsUltrametricDist X] [SeparableSpace X] :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K)
      (_ : SeparableSpace K) (_ : CompleteSpace K) (f : X → K), Isometry f := by
  classical
  by_cases hX : IsEmpty X
  · let F₀ := (Subfield.closure (∅ : Set (TauCeti.NovikovSeries.minNovikovField ℚ)))
    let K₀ := F₀.topologicalClosure
    have _ : SeparableSpace K₀ := separableSpace_topologicalClosure_of_countable Set.countable_empty
    have _ : CompleteSpace K₀ := F₀.isClosed_topologicalClosure.completeSpace_coe
    exact exists_lift_of_type_zero K₀ (fun x ↦ (IsEmpty.false x).elim)
      (fun x ↦ (IsEmpty.false x).elim)
  · have hne : Nonempty X := not_isEmpty_iff.mp hX
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    obtain ⟨g, hg⟩ := exists_isometric_seq_into_minNovikov d
    let F₀ := Subfield.closure (Set.range g)
    let K₀ := F₀.topologicalClosure
    have _ : SeparableSpace K₀ :=
      separableSpace_topologicalClosure_of_countable (Set.countable_range g)
    have _ : CompleteSpace K₀ := F₀.isClosed_topologicalClosure.completeSpace_coe
    let g₀ : ℕ → K₀ := fun i ↦ ⟨g i, F₀.le_topologicalClosure (Subfield.subset_closure ⟨i, rfl⟩)⟩
    have hg₀ : ∀ i j : ℕ, dist (g₀ i) (g₀ j) = dist (d i) (d j) := fun i j ↦ by
      change dist (g i) (g j) = dist (d i) (d j)
      rw [dist_eq_norm, hg i j]
    let s : Set X := Set.range d
    have hs_dense : Dense s := dense_iff_closure_eq.mpr hd.closure_range
    let φ : s → K₀ := fun y ↦ g₀ y.2.choose
    have hφ_iso : Isometry φ := Isometry.of_dist_eq fun y z ↦ by
      dsimp [φ]
      rw [hg₀, y.2.choose_spec, z.2.choose_spec]
      rfl
    let f₀ : X → K₀ := hs_dense.extend φ
    have hf₀_cont : Continuous f₀ :=
      (hs_dense.uniformContinuous_extend hφ_iso.uniformContinuous).continuous
    have hf₀_s : ∀ y : s, f₀ y = φ y :=
      hs_dense.extend_of_ind hφ_iso.uniformContinuous
    have hf₀_left : ∀ (y : s) (x : X), dist (f₀ x) (f₀ y) = dist x y := fun y x ↦ by
      have h1 : Continuous fun z : X ↦ dist (f₀ z) (f₀ y) :=
        hf₀_cont.dist continuous_const
      have h2 : Continuous fun z : X ↦ dist z (y : X) :=
        continuous_id.dist continuous_const
      exact congr_fun (h1.ext_on hs_dense h2 fun z hz ↦ by
        let z' : s := ⟨z, hz⟩
        change dist (f₀ z') (f₀ y) = dist (z' : X) (y : X)
        rw [hf₀_s z', hf₀_s y]
        exact hφ_iso.dist_eq z' y) x
    have hf₀_iso : Isometry f₀ := Isometry.of_dist_eq fun x₁ x₂ ↦ by
      have h1 : Continuous fun z : X ↦ dist (f₀ x₁) (f₀ z) :=
        continuous_const.dist hf₀_cont
      have h2 : Continuous fun z : X ↦ dist x₁ z :=
        continuous_const.dist continuous_id
      exact congr_fun (h1.ext_on hs_dense h2 fun z hz ↦ by
        let z' : s := ⟨z, hz⟩
        change dist (f₀ x₁) (f₀ z') = dist x₁ (z' : X)
        exact hf₀_left z' x₁) x₂
    exact exists_lift_of_type_zero K₀ f₀ hf₀_iso

/-- Every separable ultrametric space admits an isometric embedding into a separable
nonarchimedean valued field. -/
theorem exists_isometry_into_separable_nonarchimedean_field {X : Type u}
    [MetricSpace X] [IsUltrametricDist X] [SeparableSpace X] :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K)
      (_ : SeparableSpace K) (f : X → K), Isometry f := by
  obtain ⟨K, instNF, instUltra, instSep, -, f, hf⟩ :=
    exists_isometry_into_complete_separable_nonarchimedean_field (X := X)
  exact ⟨K, instNF, instUltra, instSep, f, hf⟩

end MainTheorems

end Papers.arxiv_1801_10280

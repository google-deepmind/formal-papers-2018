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

public import Papers.arxiv_1801_10280.DugundjiSystem
public import Papers.arxiv_1801_10280.PadicComputability

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.PreimageOps

/-!
# Nonarchimedean Partitions of Unity, Generalized Retraction, and Cantor Schemes

Formalizes Section 5 (Definition 5, Eq. (6), L2649–2673; Remark 7, L2701–2722) of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`):
`RelCont.continuous_dom`, `IsNonarchimedeanPOU`, `nonarchimedeanRetract`, isolated-point
obstruction, Cantor-scheme homeomorphisms, and locally constant `p`-adic partitions of unity.
-/

public section

open scoped Topology NNReal ENNReal
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Continuity on the domain of Cauchy-continuous partial maps -/

section CauchyDomainContinuity

private lemma two_zpow_add (k : ℕ) :
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]; ring
private lemma mem_cauchyRep_of_approx_succ {Y : Type*} [MetricSpace Y]
    {MY : ComputableMetricSpace Y} {q : ℕ → ℕ} {y : Y}
    (hb : ∀ i : ℕ, dist y (MY.denseSeq (q i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :
    y ∈ MY.cauchyRep q := by
  rw [MY.mem_cauchyRep_iff, MY.isRapidCauchy_def, Metric.tendsto_atTop]
  refine ⟨fun i j ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle k (hk : min i j ≤ k) := (hb k).trans_le
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -((k + 1 : ℕ) : ℤ) ≤ -((min i j + 1 : ℕ) : ℤ)))
    have h1 := hle i (min_le_left i j); rw [dist_comm] at h1
    rw [← Nat.cast_min, ← two_zpow_add (min i j)]
    exact (dist_triangle _ y _).trans_lt (add_lt_add h1 (hle j (min_le_right i j)))
  · obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]; refine (hb n).trans (lt_of_le_of_lt ?_ hN)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn 1)
private lemma exists_rapid_cauchy_sub_two_pow {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (x : X) :
    ∃ p : ℕ → ℕ, ∀ i : ℕ, dist (M.denseSeq (p i)) x < (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) :=
  Classical.axiomOfChoice
    (r := fun i a ↦ dist (M.denseSeq a) x < (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ))) fun i ↦ by
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp
        (M.denseRange_denseSeq x) ((2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ))) (zpow_pos (by norm_num) _)
      exact ⟨a, by rwa [dist_comm]⟩

/-- Any `(M.cauchyRep, MY.cauchyRep)`-continuous map `f : X →. Y` is continuous on `f.Dom`. -/
theorem continuous_dom_of_isContinuousMap_cauchyRep {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {M : ComputableMetricSpace X} {MY : ComputableMetricSpace Y} {f : X →. Y}
    (hf : IsContinuousMap M.cauchyRep MY.cauchyRep f) :
    Continuous fun x : f.Dom ↦ (f x.1).get x.2 := by
  obtain ⟨F, hF_cont, hF_real⟩ := isContinuousMap_iff.mp hf; rw [Metric.continuous_iff]
  rintro ⟨x₀, hx₀⟩ ε hε
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
    (by norm_num)).const_mul (2 : ℝ)).eventually (by simpa using gt_mem_nhds hε)).exists
  obtain ⟨p₀, hp₀_b⟩ := exists_rapid_cauchy_sub_two_pow M x₀
  obtain ⟨q₀, hq₀_F, hq₀_y⟩ := isRealizer_iff.mp hF_real (mem_cauchyRep_of_approx_succ fun i ↦ by
    rw [dist_comm]; exact (hp₀_b i).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega)))
    (Part.get_mem hx₀)
  obtain ⟨m, hm⟩ := hF_cont.exists_cylinder_eq_of_mem hq₀_F (k + 1)
  refine ⟨(2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)), zpow_pos (by norm_num) _, fun {x} hxx₀ ↦ ?_⟩
  rw [Subtype.dist_eq] at hxx₀; obtain ⟨a, ha_b⟩ := exists_rapid_cauchy_sub_two_pow M x.1
  let p : ℕ → ℕ := fun i ↦ if i < m then p₀ i else a i
  have hp_b i : dist x.1 (M.denseSeq (p i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
    rw [dist_comm]; dsimp only [p]; split_ifs with hi
    · have htri := dist_triangle (M.denseSeq (p₀ i)) x₀ x.1; rw [dist_comm x₀ x.1] at htri
      have h2 := hxx₀.trans_le (zpow_le_zpow_right₀ (by norm_num)
        (by omega : -((m + 2 : ℕ) : ℤ) ≤ -((i + 2 : ℕ) : ℤ)))
      linarith [hp₀_b i, two_zpow_add (i + 1)]
    · exact (ha_b i).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨q, hq_F, hq_y⟩ := isRealizer_iff.mp hF_real (mem_cauchyRep_of_approx_succ hp_b)
    (Part.get_mem x.2)
  have d1 := MY.dist_denseSeq_le_of_mem_cauchyRep hq_y k
  have d2 := MY.dist_denseSeq_le_of_mem_cauchyRep hq₀_y k
  rw [hm p (PiNat.mem_cylinder_iff.mpr fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h)
    q hq_F k (Nat.lt_succ_self k), dist_comm (MY.denseSeq (q₀ k))] at d1
  have htri := dist_triangle ((f x.1).get x.2) (MY.denseSeq (q₀ k)) ((f x₀).get hx₀)
  have hpow : (2 : ℝ) * ((2 : ℝ)⁻¹) ^ k = (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; ring
  linarith

/-- Continuity on `f.1.Dom` for any `f : RelCont M.cauchyRep MY.cauchyRep Z`. -/
theorem RelCont.continuous_dom {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {M : ComputableMetricSpace X} {MY : ComputableMetricSpace Y} {Z : Set X → Prop}
    (f : RelCont M.cauchyRep MY.cauchyRep Z) : Continuous fun x : f.1.Dom ↦ (f.1 x.1).get x.2 :=
  continuous_dom_of_isContinuousMap_cauchyRep f.2.1

end CauchyDomainContinuity

/-! ### `p`-Adic Partitions of Unity -/

section NonarchimedeanPOU

/-- A `p`-adic partition of unity `(f_i)` subordinate to an open cover `(V_i)`. -/
structure IsNonarchimedeanPOU {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (V : ℕ → OpenSets X)
    (f : ℕ → RelCont M.cauchyRep (padicRep p) IsOpen) : Prop where
  /-- Domain equality `(f i).1.Dom = ⋃ j, (V j).1`. -/
  dom_eq : ∀ i : ℕ, (f i).1.Dom = ⋃ j : ℕ, (V j).1
  /-- Support `{x | f_i(x) ≠ 0} ⊆ V_i`. -/
  support_sub : ∀ i x (hx : x ∈ (f i).1.Dom), ((f i).1 x).get hx ≠ 0 → x ∈ (V i).1
  /-- Norm bound `‖f_i(x)‖ ≤ 1`. -/
  norm_le_one : ∀ i x (hx : x ∈ (f i).1.Dom), ‖((f i).1 x).get hx‖ ≤ 1
  /-- Partition sum `∑ i ∈ S, f_i(x) = 1` over any finite `S ⊇ {i | x ∈ V_i}`. -/
  sum_eq_one : ∀ x (hx : x ∈ ⋃ j : ℕ, (V j).1), ∀ S : Finset ℕ,
    (∀ i : ℕ, x ∈ (V i).1 → i ∈ S) →
    (∑ i ∈ S, ((f i).1 x).get (by change x ∈ (f i).1.Dom; rw [dom_eq i]; exact hx)) = 1

section POUAPI
variable {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime]
variable {V : ℕ → OpenSets X} {f : ℕ → RelCont M.cauchyRep (padicRep p) IsOpen}

/-- Domain membership helper for `IsNonarchimedeanPOU`. -/
theorem IsNonarchimedeanPOU.mem_dom (hf : IsNonarchimedeanPOU M p V f) (i : ℕ) {x : X}
    (hx : x ∈ ⋃ j : ℕ, (V j).1) : x ∈ (f i).1.Dom := hf.dom_eq i ▸ hx
/-- Vanishing outside `V_i` for `IsNonarchimedeanPOU`. -/
theorem IsNonarchimedeanPOU.apply_eq_zero_of_notMem (hf : IsNonarchimedeanPOU M p V f) (i : ℕ)
    {x : X} (hx : x ∈ (f i).1.Dom) (hxi : x ∉ (V i).1) : ((f i).1 x).get hx = 0 :=
  by_contra fun hne ↦ hxi (hf.support_sub i x hx hne)
/-- Non-dependent unfolding equivalence for `IsNonarchimedeanPOU`. -/
@[simp] theorem isNonarchimedeanPOU_iff :
    IsNonarchimedeanPOU M p V f ↔ (∀ i : ℕ, (f i).1.Dom = ⋃ j : ℕ, (V j).1) ∧
      (∀ i x (hx : x ∈ (f i).1.Dom), ((f i).1 x).get hx ≠ 0 → x ∈ (V i).1) ∧
      (∀ i x (hx : x ∈ (f i).1.Dom), ‖((f i).1 x).get hx‖ ≤ 1) ∧
      (∀ x (hx : ∀ i : ℕ, x ∈ (f i).1.Dom), ∀ S : Finset ℕ,
        (∀ i : ℕ, x ∈ (V i).1 → i ∈ S) → (∑ i ∈ S, ((f i).1 x).get (hx i)) = 1) :=
  ⟨fun hf ↦ ⟨hf.dom_eq, hf.support_sub, hf.norm_le_one,
      fun x hx S hS ↦ hf.sum_eq_one x (hf.dom_eq 0 ▸ hx 0) S hS⟩,
    fun ⟨hd, hs, hn, hu⟩ ↦ ⟨hd, hs, hn, fun x hx S hS ↦ hu x (fun i ↦ hd i ▸ hx) S hS⟩⟩
/-- Definitional characterization of `IsNonarchimedeanPOU`. -/
theorem isNonarchimedeanPOU_def :
    IsNonarchimedeanPOU M p V f = ((∀ i : ℕ, (f i).1.Dom = ⋃ j : ℕ, (V j).1) ∧
      (∀ i x (hx : x ∈ (f i).1.Dom), ((f i).1 x).get hx ≠ 0 → x ∈ (V i).1) ∧
      (∀ i x (hx : x ∈ (f i).1.Dom), ‖((f i).1 x).get hx‖ ≤ 1) ∧
      (∀ x (hx : ∀ i : ℕ, x ∈ (f i).1.Dom), ∀ S : Finset ℕ,
        (∀ i : ℕ, x ∈ (V i).1 → i ∈ S) → (∑ i ∈ S, ((f i).1 x).get (hx i)) = 1)) :=
  propext isNonarchimedeanPOU_iff
/-- Extending a finite superset `S ⊆ T` preserves `∑ i ∈ S, f_i(x) * g i`. -/
theorem IsNonarchimedeanPOU.sum_mul_eq_of_subset (hf : IsNonarchimedeanPOU M p V f) {x : X}
    (hx : x ∈ ⋃ j : ℕ, (V j).1) {S T : Finset ℕ} (hST : S ⊆ T) (hS : ∀ i : ℕ, x ∈ (V i).1 → i ∈ S)
    (g : ℕ → ℚ_[p]) : (∑ i ∈ S, ((f i).1 x).get (hf.mem_dom i hx) * g i) =
      ∑ i ∈ T, ((f i).1 x).get (hf.mem_dom i hx) * g i :=
  Finset.sum_subset hST fun i _ hiS ↦ by
    rw [hf.apply_eq_zero_of_notMem i (hf.mem_dom i hx) fun h ↦ hiS (hS i h), zero_mul]
/-- Any two finite sets covering `{i | x ∈ (V i).1}` give the same weighted sum. -/
theorem IsNonarchimedeanPOU.sum_mul_congr (hf : IsNonarchimedeanPOU M p V f) {x : X}
    (hx : x ∈ ⋃ j : ℕ, (V j).1) {S₁ S₂ : Finset ℕ} (hS₁ : ∀ i : ℕ, x ∈ (V i).1 → i ∈ S₁)
    (hS₂ : ∀ i : ℕ, x ∈ (V i).1 → i ∈ S₂) (g : ℕ → ℚ_[p]) :
    (∑ i ∈ S₁, ((f i).1 x).get (hf.mem_dom i hx) * g i) =
      ∑ i ∈ S₂, ((f i).1 x).get (hf.mem_dom i hx) * g i := by
  classical
  exact (hf.sum_mul_eq_of_subset hx Finset.subset_union_left hS₁ g).trans
    (hf.sum_mul_eq_of_subset hx Finset.subset_union_right hS₂ g).symm

end POUAPI

/-- Finite support existence at `x ∈ ⋃ j, V j` from `IsLFInUnion`. -/
theorem exists_finset_mem_of_isLFInUnion {X J : Type*} {α : ℕ → Set X} {V : J → Set X}
    (hlf : IsLFInUnion α V) {x : X} (hx : x ∈ ⋃ j : J, V j) :
    ∃ S : Finset J, ∀ i : J, x ∈ V i → i ∈ S := by
  rw [isLFInUnion_def] at hlf; obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_, S, hxa, hS⟩ := hlf x j hxj; exact ⟨S, fun i hxi ↦ hS i ⟨x, hxi, hxa⟩⟩

/-- Every `x ∈ ⋃ j, (V j).1` of a locally finite family has an open neighborhood
`U ⊆ ⋃ j, (V j).1` meeting only finitely many `V_j`. -/
theorem exists_open_nhds_finset_mem_of_locallyFinite {X : Type*} [TopologicalSpace X]
    {V : ℕ → OpenSets X} (hlf : ∀ x ∈ ⋃ j : ℕ, (V j).1, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      {j : ℕ | ((V j).1 ∩ U).Nonempty}.Finite) {x : X} (hx : x ∈ ⋃ j : ℕ, (V j).1) :
    ∃ U : Set X, ∃ S : Finset ℕ, IsOpen U ∧ x ∈ U ∧ U ⊆ ⋃ j : ℕ, (V j).1 ∧
      ∀ z ∈ U, ∀ j : ℕ, z ∈ (V j).1 → j ∈ S := by
  obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp hx; obtain ⟨W, hWo, hxW, hfin⟩ := hlf x hx
  exact ⟨W ∩ (V i₀).1, hfin.toFinset, hWo.inter (V i₀).2, ⟨hxW, hxi₀⟩,
    Set.inter_subset_right.trans (Set.subset_iUnion (fun j ↦ (V j).1) i₀),
    fun z ⟨hzW, _⟩ j hzj ↦ hfin.mem_toFinset.mpr ⟨z, hzj, hzW⟩⟩

end NonarchimedeanPOU

/-! ### Generalized Retraction and Isolated-Point Obstruction -/

section GeneralizedRetraction

/-- Ultrametrically convex `C` is closed under weighted sums with `‖α i‖ ≤ 1`, `∑ α i = 1`. -/
theorem IsUltrametricallyConvex.finset_sum_mem {K : Type*} [NormedField K] [IsUltrametricDist K]
    {C : Set K} (hC : IsUltrametricallyConvex C) (S : Finset ℕ) (w α : ℕ → K)
    (hw : ∀ i ∈ S, w i ∈ C) (hα : ∀ i ∈ S, ‖α i‖ ≤ 1) (hsum : ∑ i ∈ S, α i = 1) :
    (∑ i ∈ S, α i * w i) ∈ C := by
  have hSne : S.Nonempty := by_contra fun h ↦
    zero_ne_one (by rwa [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum)
  obtain ⟨a, _, hball⟩ := isUltrametricallyConvex_iff_exists_edist_ball.mp hC
  have heq : (∑ i ∈ S, α i * w i) - a = ∑ i ∈ S, α i * (w i - a) := by
    conv_lhs => rw [← one_mul a, ← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨i₀, hi₀, hle⟩ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hSne fun i ↦ α i * (w i - a)
  have hed : edist (∑ i ∈ S, α i * w i) a ≤ edist (w i₀) a := by
    rw [edist_dist, dist_eq_norm, heq, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (hle.trans (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα i₀ hi₀)))
  rcases hball with rfl | rfl; exacts [hed.trans (hw i₀ hi₀), hed.trans_lt (hw i₀ hi₀)]

private lemma exists_finset_of_dugundji_notMem {X : Type*} [MetricSpace X] {ε : ℝ}
    {A : Set X} {V : ℕ → OpenSets X} {y : ℕ → X} (hD : IsDugundjiSystem ε A V y) {x : X}
    (hx : x ∉ A) : ∃ S : Finset ℕ, ∀ i : ℕ, x ∈ (V i).1 → i ∈ S :=
  let ⟨_, S, _, hxU', _, hS⟩ := exists_open_nhds_finset_mem_of_locallyFinite
    hD.locallyFinite_union (hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx)
  ⟨S, fun i ↦ hS x hxU' i⟩

section RetractCore
variable {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime]
variable {ε : ℝ} {A : Set X} {V : ℕ → OpenSets X} {y : ℕ → X} (hD : IsDugundjiSystem ε A V y)
variable {f : ℕ → RelCont M.cauchyRep (padicRep p) IsOpen} (hf : IsNonarchimedeanPOU M p V f)
variable {C : Set ℚ_[p]} (hC : IsUltrametricallyConvex C) (hHom : A ≃ₜ C)

/-- Generalized retraction `r : X → X` (Eq. (6), L2665–2670) from a Dugundji system `(V, y)`,
a `p`-adic POU `f`, and `hHom : A ≃ₜ C` onto ultrametrically convex `C ⊆ ℚ_[p]`. -/
noncomputable def nonarchimedeanRetract (x : X) : X := by
  classical
  exact if hx : x ∈ A then x else
    let hxU : x ∈ ⋃ j : ℕ, (V j).1 := hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx
    let S := (exists_finset_of_dugundji_notMem hD hx).choose
    (hHom.symm ⟨∑ i ∈ S, ((f i).1 x).get (hf.mem_dom i hxU) * (hHom ⟨y i, hD.mem_A i⟩).1,
      hC.finset_sum_mem S (fun i ↦ (hHom ⟨y i, hD.mem_A i⟩).1)
        (fun i ↦ ((f i).1 x).get (hf.mem_dom i hxU)) (fun i _ ↦ (hHom ⟨y i, hD.mem_A i⟩).2)
        (fun i _ ↦ hf.norm_le_one i x _)
        (hf.sum_eq_one x hxU S (exists_finset_of_dugundji_notMem hD hx).choose_spec)⟩).1

/-- For `x ∈ A`, `nonarchimedeanRetract` fixes `x`. -/
@[simp] theorem nonarchimedeanRetract_of_mem {x : X} (hx : x ∈ A) :
    nonarchimedeanRetract M p hD hf hC hHom x = x := by rw [nonarchimedeanRetract]; split_ifs; rfl
/-- Formula for `nonarchimedeanRetract` at `x ∉ A` using any finite `S ⊇ {i | x ∈ V_i}`. -/
theorem nonarchimedeanRetract_eq_of_notMem {x : X} (hx : x ∉ A) {S : Finset ℕ}
    (hS : ∀ i : ℕ, x ∈ (V i).1 → i ∈ S)
    (hmem : (∑ i ∈ S, ((f i).1 x).get (hf.mem_dom i (hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx))
      * (hHom ⟨y i, hD.mem_A i⟩).1) ∈ C) :
    nonarchimedeanRetract M p hD hf hC hHom x =
      (hHom.symm ⟨∑ i ∈ S, ((f i).1 x).get
        (hf.mem_dom i (hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx)) *
        (hHom ⟨y i, hD.mem_A i⟩).1, hmem⟩).1 := by
  rw [nonarchimedeanRetract]; split_ifs; dsimp only; congr 1; apply congrArg hHom.symm
  exact Subtype.ext (hf.sum_mul_congr (hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx)
    (exists_finset_of_dugundji_notMem hD hx).choose_spec hS _)
/-- Every value `nonarchimedeanRetract ... x` lies in `A`. -/
theorem nonarchimedeanRetract_mem (x : X) : nonarchimedeanRetract M p hD hf hC hHom x ∈ A := by
  rw [nonarchimedeanRetract]; split_ifs with hx; exacts [hx, Subtype.coe_prop _]
/-- The range of `nonarchimedeanRetract` is `A`. -/
@[simp] theorem range_nonarchimedeanRetract :
    Set.range (nonarchimedeanRetract M p hD hf hC hHom) = A :=
  Set.ext fun x ↦ ⟨by rintro ⟨z, rfl⟩; exact nonarchimedeanRetract_mem M p hD hf hC hHom z,
    fun hx ↦ ⟨x, nonarchimedeanRetract_of_mem M p hD hf hC hHom hx⟩⟩

/-- Engelking ultrametric bound: for `x ∉ A` and `c : ℚ_[p]`, some `i` with `x ∈ V_i`
satisfies `dist (h(r x)) c ≤ dist (h(y_i)) c`. -/
theorem exists_index_dist_hHom_retract_le {x : X} (hx : x ∉ A) (c : ℚ_[p]) :
    ∃ i : ℕ, x ∈ (V i).1 ∧ dist (hHom ⟨nonarchimedeanRetract M p hD hf hC hHom x,
      nonarchimedeanRetract_mem M p hD hf hC hHom x⟩).1 c ≤ dist (hHom ⟨y i, hD.mem_A i⟩).1 c := by
  have hxU : x ∈ ⋃ j : ℕ, (V j).1 := hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx
  obtain ⟨S, hS⟩ := exists_finset_of_dugundji_notMem hD hx
  have hsum_one := hf.sum_eq_one x hxU S hS
  have hSne : S.Nonempty := by_contra fun h ↦
    zero_ne_one (by rwa [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum_one)
  let sumVal := ∑ i ∈ S, ((f i).1 x).get (hf.mem_dom i hxU) * (hHom ⟨y i, hD.mem_A i⟩).1
  have hmem : sumVal ∈ C := hC.finset_sum_mem S (fun i ↦ (hHom ⟨y i, hD.mem_A i⟩).1)
    (fun i ↦ ((f i).1 x).get (hf.mem_dom i hxU)) (fun i _ ↦ (hHom ⟨y i, hD.mem_A i⟩).2)
    (fun i _ ↦ hf.norm_le_one i x _) hsum_one
  have hr_eq : (hHom ⟨nonarchimedeanRetract M p hD hf hC hHom x,
      nonarchimedeanRetract_mem M p hD hf hC hHom x⟩).1 = sumVal := by
    rw [show (⟨nonarchimedeanRetract M p hD hf hC hHom x, _⟩ : A) = hHom.symm ⟨sumVal, hmem⟩ from
      Subtype.ext (nonarchimedeanRetract_eq_of_notMem M p hD hf hC hHom hx hS hmem),
      hHom.apply_symm_apply]
  have hdiff : sumVal - c =
      ∑ i ∈ S, ((f i).1 x).get (hf.mem_dom i hxU) * ((hHom ⟨y i, hD.mem_A i⟩).1 - c) := by
    dsimp only [sumVal]; conv_lhs => rw [← one_mul c, ← hsum_one]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨i₀, _, hi₀⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hSne fun i ↦
    ((f i).1 x).get (hf.mem_dom i hxU) * ((hHom ⟨y i, hD.mem_A i⟩).1 - c)
  rw [hr_eq, dist_eq_norm, hdiff]; by_cases hfi₀ : ((f i₀).1 x).get (hf.mem_dom i₀ hxU) = 0
  · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU; rw [hfi₀, zero_mul, norm_zero] at hi₀
    exact ⟨j, hxj, hi₀.trans dist_nonneg⟩
  · refine ⟨i₀, hf.support_sub i₀ x (hf.mem_dom i₀ hxU) hfi₀, hi₀.trans ?_⟩
    rw [norm_mul, ← dist_eq_norm]; exact mul_le_of_le_one_left dist_nonneg (hf.norm_le_one i₀ x _)

/-- The generalized retraction `nonarchimedeanRetract` is continuous on `X`. -/
theorem continuous_nonarchimedeanRetract :
    Continuous (nonarchimedeanRetract M p hD hf hC hHom) := by
  let r := nonarchimedeanRetract M p hD hf hC hHom; rw [continuous_iff_continuousAt]; intro x₀
  by_cases hx₀ : x₀ ∈ A
  · rw [Metric.continuousAt_iff]; intro ε_out hε_out
    obtain ⟨η, hη, hη_imp⟩ := Metric.continuousAt_iff.mp
      (hHom.symm.continuous.continuousAt (x := hHom ⟨x₀, hx₀⟩)) ε_out hε_out
    obtain ⟨ρ, hρ, hρ_imp⟩ := Metric.continuousAt_iff.mp
      (hHom.continuous.continuousAt (x := ⟨x₀, hx₀⟩)) η hη
    have h2ε : 0 < 2 + ε := by linarith [hD.pos_eps]
    refine ⟨min ε_out (ρ / (2 + ε)), lt_min hε_out (div_pos hρ h2ε), fun {x} hxx₀ ↦ ?_⟩
    rw [nonarchimedeanRetract_of_mem M p hD hf hC hHom hx₀]; by_cases hx : x ∈ A
    · rw [nonarchimedeanRetract_of_mem M p hD hf hC hHom hx]; exact hxx₀.trans_le (min_le_left _ _)
    · obtain ⟨i, hxi, hdist_c⟩ :=
        exists_index_dist_hHom_retract_le M p hD hf hC hHom hx (hHom ⟨x₀, hx₀⟩).1
      have hdy : dist (y i) x₀ < ρ := by
        have h1 := hD.dist_le i x hxi; have h2 := Metric.infDist_le_dist_of_mem (x := x) hx₀
        have h3 := dist_triangle (y i) x x₀; rw [dist_comm (y i) x] at h3
        have hbound : dist (y i) x₀ ≤ (2 + ε) * dist x x₀ := by
          nlinarith [hD.pos_eps, Metric.infDist_nonneg (x := x) (s := A)]
        exact hbound.trans_lt ((mul_lt_mul_of_pos_left
          (hxx₀.trans_le (min_le_right _ _)) h2ε).trans_eq (mul_div_cancel₀ ρ h2ε.ne'))
      have hr_C : dist (hHom ⟨r x, nonarchimedeanRetract_mem M p hD hf hC hHom x⟩)
          (hHom ⟨x₀, hx₀⟩) < η := by
        rw [Subtype.dist_eq]; exact hdist_c.trans_lt (hρ_imp (by simpa [Subtype.dist_eq] using hdy))
      simpa [Subtype.dist_eq] using hη_imp hr_C
  · obtain ⟨U, S, hUo, hx₀U', hUsub, hUS⟩ := exists_open_nhds_finset_mem_of_locallyFinite
      hD.locallyFinite_union (hD.iUnion_eq_compl.symm ▸ Set.mem_compl hx₀)
    let g : U → ℚ_[p] := fun z ↦
      ∑ i ∈ S, ((f i).1 z.1).get (hf.mem_dom i (hUsub z.2)) * (hHom ⟨y i, hD.mem_A i⟩).1
    have hg_cont : Continuous g := by
      have : ∀ i, Continuous fun z : U ↦
          ((f i).1 z.1).get (hf.mem_dom i (hUsub z.2)) * (hHom ⟨y i, hD.mem_A i⟩).1 := fun i ↦
        ((f i).continuous_dom.comp (continuous_subtype_val.subtype_mk
          fun z ↦ hf.mem_dom i (hUsub z.2))).mul continuous_const
      fun_prop
    have hg_mem : ∀ z : U, g z ∈ C := fun z ↦
      hC.finset_sum_mem S (fun i ↦ (hHom ⟨y i, hD.mem_A i⟩).1)
      (fun i ↦ ((f i).1 z.1).get (hf.mem_dom i (hUsub z.2))) (fun i _ ↦ (hHom ⟨y i, hD.mem_A i⟩).2)
      (fun i _ ↦ hf.norm_le_one i z.1 _) (hf.sum_eq_one z.1 (hUsub z.2) S (hUS z.1 z.2))
    have hfun : U.domRestrict r = fun z ↦ (hHom.symm ⟨g z, hg_mem z⟩).1 := funext fun z ↦
      nonarchimedeanRetract_eq_of_notMem M p hD hf hC hHom
        (fun hzA ↦ (hD.iUnion_eq_compl ▸ hUsub z.2) hzA) (hUS z.1 z.2) (hg_mem z)
    exact (continuousOn_iff_continuous_domRestrict.mpr (hfun ▸ continuous_subtype_val.comp
      (hHom.symm.continuous.comp (hg_cont.subtype_mk hg_mem)))).continuousAt (hUo.mem_nhds hx₀U')

end RetractCore

/-- Every ultrametrically convex subset `C ⊆ ℚ_[p]` is either a subsingleton or has no isolated
points (`Filter.NeBot (𝓝[≠] c)` for all `c : C`). -/
theorem IsUltrametricallyConvex.subsingleton_or_forall_neBot_nhdsWithin_ne (p : ℕ) [Fact p.Prime]
    {C : Set ℚ_[p]} (hC : IsUltrametricallyConvex C) :
    Subsingleton C ∨ ∀ c : C, Filter.NeBot (𝓝[≠] c) := by
  by_cases hsub : Subsingleton C; · exact Or.inl hsub
  refine Or.inr fun c ↦ Filter.neBot_iff.mpr fun hbot ↦ ?_
  rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨d, hdc⟩ := exists_ne c
  obtain ⟨ε, hε, hsub_empty⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.empty_mem_iff_bot.mpr hbot)
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp_gt)).mul tendsto_const_nhds).eventually
    (by simpa using gt_mem_nhds hε)).exists
  let lam : ℚ_[p] := (p : ℚ_[p]) ^ n; let c' : ℚ_[p] := lam * d.1 + (1 - lam) * c.1
  have hlam_norm : ‖lam‖ ≤ 1 := by
    dsimp only [lam]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp_gt.le)
  have hc'C : c' ∈ C := (isUltrametricallyConvex_iff.mp hC) d.1 d.2 c.1 c.2
    (mem_ultraSegment_iff_exists_norm_le_one.mpr ⟨lam, hlam_norm, rfl⟩)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc'_ne : (⟨c', hc'C⟩ : C) ≠ c := fun heq ↦ by
    have hmul : lam * (d.1 - c.1) = 0 := by
      simpa [c', show lam * d.1 + (1 - lam) * c.1 - c.1 = lam * (d.1 - c.1) by ring] using
        sub_eq_zero.mpr (congrArg Subtype.val heq)
    exact (mul_eq_zero.mp hmul).elim (pow_ne_zero n hp0) fun h ↦
      hdc (Subtype.ext (sub_eq_zero.mp h))
  have hc'_dist : dist (⟨c', hc'C⟩ : C) c < ε := by
    rw [Subtype.dist_eq, dist_eq_norm, show c' - c.1 = lam * (d.1 - c.1) by dsimp [c']; ring,
      norm_mul, ← dist_eq_norm]
    dsimp only [lam]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow]; exact hn
  exact hsub_empty ⟨hc'_dist, hc'_ne⟩

/-- If `A` is homeomorphic to ultrametrically convex `C ⊆ ℚ_[p]`, then `A` is either a
subsingleton or has no isolated points. -/
theorem subsingleton_or_no_isolated_points_of_homeomorph_ultrametricallyConvex
    {X : Type*} [TopologicalSpace X] (p : ℕ) [Fact p.Prime] {A : Set X} {C : Set ℚ_[p]}
    (hC : IsUltrametricallyConvex C) (hHom : A ≃ₜ C) :
    Subsingleton A ∨ ∀ a : A, Filter.NeBot (𝓝[≠] a) := by
  rcases hC.subsingleton_or_forall_neBot_nhdsWithin_ne p with hsub | hno
  · exact Or.inl (hHom.toEquiv.subsingleton_congr.mpr hsub)
  · refine Or.inr fun a ↦ Filter.neBot_iff.mpr fun hbot ↦ ?_
    obtain ⟨U, hUo, haU, hUsub⟩ := mem_nhdsWithin.mp (Filter.empty_mem_iff_bot.mpr hbot)
    obtain ⟨c', hc'ne, hc'V⟩ := (hno (hHom a)).nonempty_of_mem (inter_mem_nhdsWithin ({hHom a}ᶜ)
      ((hUo.preimage hHom.symm.continuous).mem_nhds (by simpa using haU)))
    exact hUsub ⟨hc'V, fun heq ↦ hc'ne (hHom.symm.injective (by simpa using heq))⟩

/-- Closure characterization of isolated-point-freeness for sets homeomorphic to an
ultrametrically convex subset `C ⊆ ℚ_[p]`. -/
theorem subsingleton_or_forall_mem_closure_diff_singleton_of_homeomorph_ultrametricallyConvex
    {X : Type*} [TopologicalSpace X] (p : ℕ) [Fact p.Prime] {A : Set X} {C : Set ℚ_[p]}
    (hC : IsUltrametricallyConvex C) (hHom : A ≃ₜ C) :
    Subsingleton A ∨ ∀ a ∈ A, a ∈ closure (A \ {a}) := by
  rcases subsingleton_or_no_isolated_points_of_homeomorph_ultrametricallyConvex p hC hHom with
    hsub | hno
  · exact Or.inl hsub
  · refine Or.inr fun a ha ↦ mem_closure_iff.mpr fun U hUo haU ↦ ?_
    obtain ⟨b, hbne, hbU⟩ := (hno ⟨a, ha⟩).nonempty_of_mem
      (inter_mem_nhdsWithin ({⟨a, ha⟩}ᶜ) ((hUo.preimage continuous_subtype_val).mem_nhds haU))
    exact ⟨b.1, hbU, b.2, fun heq ↦ hbne (Subtype.ext heq)⟩

end GeneralizedRetraction

/-! ### Shared Staged Search and Ball-Hit Helpers -/

section StagedEvalHelpers

private lemma exists_s_smn_of_prod {A X Y : Type*} {δA : Representation A}
    {δX : Representation X} {δY : Representation Y} {f : A × X →. Y}
    (hf : IsComputableMap (δA.prod δX) δY f) :
    ∃ S : (ℕ → ℕ) → ℕ → ℕ, IsType2Computable (S : (ℕ → ℕ) →. (ℕ → ℕ)) ∧
      ∀ ⦃w a⦄, a ∈ δA w → IsRealizer δX δY (fun x ↦ f (a, x)) (eta (S w)).1 := by
  obtain ⟨G, hG_comp, hG_real⟩ := isComputableMap_iff.mp hf
  obtain ⟨S, hS_comp, hS_eq⟩ := exists_smn_eta ⟨G, isBaireContGDelta_iff_isType2Continuous.mpr
    hG_comp.isType2Continuous⟩ hG_comp
  refine ⟨S, hS_comp, fun w a ha ↦ isRealizer_iff.mpr fun p x y hx hy ↦ ?_⟩; rw [hS_eq w p]
  exact isRealizer_iff.mp hG_real (Representation.mem_prod_iff.mpr
    ⟨by simpa only [evenSubseq_interleaveSeq] using ha,
     by simpa only [oddSubseq_interleaveSeq] using hx⟩) hy

private lemma isContinuousMap_slice_of_prod {A X Y : Type*} {δA : Representation A}
    {δX : Representation X} {δY : Representation Y} {f : A × X →. Y}
    (hf : IsComputableMap (δA.prod δX) δY f) (a : A) :
    IsContinuousMap δX δY (fun x ↦ f (a, x)) :=
  let ⟨S, _, hS⟩ := exists_s_smn_of_prod hf; let ⟨_, hw⟩ := δA.exists_mem a
  isContinuousMap_iff.mpr ⟨_, isBaireContGDelta_iff_isType2Continuous.mp (eta (S _)).2, hS hw⟩

private lemma isComputableMap_relCont_of_eval {A X Y : Type*} {δA : Representation A}
    {δX : Representation X} {δY : Representation Y} {Z : Set X → Prop}
    {δZ : Representation {S : Set X // Z S}} {evalFn : A × X →. Y}
    (hEval : IsComputableMap (δA.prod δX) δY evalFn) (relFn : A → RelCont δX δY Z)
    (hval : ∀ a : A, (relFn a).1 = fun x ↦ evalFn (a, x))
    {domFn : A → {S : Set X // Z S}} (hdom_eq : ∀ a : A, (relFn a).1.Dom = (domFn a).1)
    {domName : (ℕ → ℕ) → ℕ → ℕ} (hdom_comp : IsType2Computable (fun w ↦ Part.some (domName w)))
    (hdom_real : ∀ ⦃w a⦄, a ∈ δA w → domFn a ∈ δZ (domName w)) :
    IsComputableMap δA (relContRep δX δY δZ) (relFn : A →. RelCont δX δY Z) := by
  obtain ⟨S, hS_comp, hS_real⟩ := exists_s_smn_of_prod hEval
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_interleave hS_comp hdom_comp,
    isRealizer_lift_iff.mpr fun w a ha ↦ ⟨_, Part.mem_some _, mem_relContRep_iff.mpr ?_⟩⟩
  rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  exact ⟨(hval a).symm ▸ hS_real ha, (show (⟨(relFn a).1.Dom, (relFn a).2.2⟩ :
    {S : Set X // Z S}) = domFn a from Subtype.ext (hdom_eq a)) ▸ hdom_real ha⟩

private lemma comp_listGet {α : Type*} [Primcodable α] {l : α → List ℕ} {i : α → ℕ}
    (hl : Computable l) (hi : Computable i) : Computable fun a ↦ listGetNat (l a) (i a) :=
  primrec_listGetNat.to_comp.comp hl hi

private def hitPred (pred : List ℕ → ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (m : ℕ) : Bool :=
  pred (wk.1.take (m + 1)) wk.2 m
private def hitStep (pred : List ℕ → ℕ → ℕ → Bool) (ext : List ℕ → ℕ → ℕ → ℕ)
    (w : List ℕ) (n : ℕ) : Option ℕ :=
  (firstHit (hitPred pred) (w, n) w.length).map fun m ↦ ext (w.take (m + 1)) n m

private lemma evalWordMachine_hitStep_realizer {pred : List ℕ → ℕ → ℕ → Bool}
    {ext : List ℕ → ℕ → ℕ → ℕ}
    (hpred : Computable fun p : (List ℕ × ℕ) × ℕ ↦ pred p.1.1 p.1.2 p.2)
    (hext : Computable fun p : (List ℕ × ℕ) × ℕ ↦ ext p.1.1 p.1.2 p.2) :
    IsType2Computable (evalWordMachine (wordMachineOfStep (hitStep pred ext))) ∧
      ∀ {w : ℕ → ℕ}, (∀ n : ℕ, ∃ m : ℕ, pred (prefixWord w (m + 1)) n m = true) →
        ∃ q ∈ evalWordMachine (wordMachineOfStep (hitStep pred ext)) w,
          ∀ n : ℕ, ∃ m : ℕ, pred (prefixWord w (m + 1)) n m = true ∧
            q n = ext (prefixWord w (m + 1)) n m := by
  have harg : Computable fun p : (List ℕ × ℕ) × ℕ ↦ ((p.1.1.take (p.2 + 1), p.1.2), p.2) :=
    ((Primrec.list_take.to_comp.comp (Computable.succ.comp Computable.snd)
      (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  have hstep : Computable₂ (hitStep pred ext) := Computable₂.mk <| (Computable.option_map
    (computable_firstHit (hpred.comp harg).to₂ (Computable.list_length.comp Computable.fst))
    (hext.comp harg).to₂).of_eq fun _ ↦ rfl
  have hcons : IsPrefixConsistent (hitStep pred ext) := isPrefixConsistent_iff.mpr <| by
    rintro u _ ⟨t, rfl⟩ n b hb; dsimp only [hitStep] at hb ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hmlt, hmt, hmmin⟩ := ((firstHit_spec (hitPred pred) (u, n) u.length).2 m).mp hm
    have hag j (hj : j ≤ m) : hitPred pred (u ++ t, n) j = hitPred pred (u, n) j := by
      dsimp only [hitPred]; rw [List.take_append_of_le_length (by omega)]
    rw [((firstHit_spec (hitPred pred) (u ++ t, n) (u ++ t).length).2 m).mpr
        ⟨by simp; omega, (hag m le_rfl).trans hmt, fun j hj ↦ (hag j hj.le).trans (hmmin j hj)⟩,
      Option.map_some, List.take_append_of_le_length (by omega)]
  refine ⟨IsType2Computable.of_step hstep hcons
    fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff, fun {w} hex ↦ ?_⟩
  classical
  refine ⟨fun n ↦ ext (prefixWord w (Nat.find (hex n) + 1)) n (Nat.find (hex n)),
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ⟨Nat.find (hex n) + 1, ?_⟩,
    fun n ↦ ⟨Nat.find (hex n), Nat.find_spec (hex n), rfl⟩⟩
  let m₀ := Nat.find (hex n)
  have htpw j (hj : j ≤ m₀) : (prefixWord w (m₀ + 1)).take (j + 1) = prefixWord w (j + 1) :=
    List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [getElem_prefixWord]
  have hhit : firstHit (hitPred pred) (prefixWord w (m₀ + 1), n)
      (prefixWord w (m₀ + 1)).length = some m₀ := by
    rw [length_prefixWord]
    refine ((firstHit_spec (hitPred pred) (prefixWord w (m₀ + 1), n) (m₀ + 1)).2 m₀).mpr
      ⟨Nat.lt_succ_self m₀, ?_, fun j hj ↦ ?_⟩
    · dsimp only [hitPred]; rw [htpw m₀ le_rfl]; exact Nat.find_spec (hex n)
    · dsimp only [hitPred]; rw [htpw j hj.le]
      exact Bool.eq_false_iff.mpr (Nat.find_min (hex n) hj)
  dsimp only [hitStep]; rw [hhit, Option.map_some, htpw m₀ le_rfl]

private def ballHit (μM : ℕ → ℕ → ℚ) (cx b i : ℕ) : Bool :=
  decide (μM (Nat.pair cx b.unpair.1) i + (2 : ℚ) / 2 ^ i < posRatNum b.unpair.2)

private lemma computable_ballHit {μM : ℕ → ℕ → ℚ} (hμM : Computable₂ μM) :
    Computable fun q : (ℕ × ℕ) × ℕ ↦ ballHit μM q.1.1 q.1.2 q.2 :=
  (computable_rat_lt_decide.comp ((computable_rat_add.comp (hμM.comp
    (comp_npair (Computable.fst.comp Computable.fst)
      (computable_unpair1.comp (Computable.snd.comp Computable.fst))) Computable.snd)
    (computable_rat_div.comp (Computable.const (2 : ℚ))
      (computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd))).pair
    (computable_posRatNum.comp
      (computable_unpair2.comp (Computable.snd.comp Computable.fst))))).of_eq fun _ ↦ rfl

private lemma ballHit_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM_bnd : ∀ a i : ℕ,
      |dist (M.denseSeq a.unpair.1) (M.denseSeq a.unpair.2) - (μM a i : ℝ)| ≤ (2 : ℝ) ^ (-(i : ℤ)))
    {p_x : ℕ → ℕ} {x : X} (hpx : x ∈ M.cauchyRep p_x) {b i : ℕ}
    (hhit : ballHit μM (p_x i) b i = true) : x ∈ M.stdBallNum b := by
  rw [M.stdBallNum_apply, Metric.mem_ball]
  have hpow : ((2 : ℝ) ^ i)⁻¹ = (2 : ℝ) ^ (-(i : ℤ)) := by rw [zpow_neg, zpow_natCast]
  have hdx := M.dist_denseSeq_le_of_mem_cauchyRep hpx i
  have hm_err := hμM_bnd (Nat.pair (p_x i) b.unpair.1) i
  simp only [Nat.unpair_pair, ← hpow] at hm_err
  have htri := dist_triangle x (M.denseSeq (p_x i)) (M.denseSeq b.unpair.1)
  rw [dist_comm x (M.denseSeq (p_x i))] at htri
  have hreal : ((μM (Nat.pair (p_x i) b.unpair.1) i + (2 : ℚ) / 2 ^ i : ℚ) : ℝ) <
      (posRatNum b.unpair.2 : ℝ) := by exact_mod_cast of_decide_eq_true hhit
  push_cast at hreal; rw [div_eq_mul_inv, hpow] at hreal; linarith [(abs_le.mp hm_err).2, hpow]

private lemma ballHit_complete {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM_bnd : ∀ a i : ℕ,
      |dist (M.denseSeq a.unpair.1) (M.denseSeq a.unpair.2) - (μM a i : ℝ)| ≤ (2 : ℝ) ^ (-(i : ℤ)))
    {p_x : ℕ → ℕ} {x : X} (hpx : x ∈ M.cauchyRep p_x) {b : ℕ} (hx : x ∈ M.stdBallNum b) :
    ∃ i : ℕ, ballHit μM (p_x i) b i = true := by
  rw [M.stdBallNum_apply, Metric.mem_ball] at hx
  obtain ⟨i, hi⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
    (by norm_num)).const_mul (4 : ℝ)).eventually
    (by simpa using gt_mem_nhds (sub_pos.mpr hx))).exists
  have htwo : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ)⁻¹) ^ i := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hdx := M.dist_denseSeq_le_of_mem_cauchyRep hpx i; rw [htwo] at hdx
  have hm_err := hμM_bnd (Nat.pair (p_x i) b.unpair.1) i
  simp only [Nat.unpair_pair, htwo] at hm_err
  have htri := dist_triangle (M.denseSeq (p_x i)) x (M.denseSeq b.unpair.1)
  have hreal : ((μM (Nat.pair (p_x i) b.unpair.1) i + (2 : ℚ) / 2 ^ i : ℚ) : ℝ) <
      (posRatNum b.unpair.2 : ℝ) := by
    push_cast; rw [div_eq_mul_inv, ← inv_pow]; linarith [(abs_le.mp hm_err).1]
  exact ⟨i, decide_eq_true (by exact_mod_cast hreal)⟩

private def openBallHit (μM : ℕ → ℕ → ℚ) (wPref : List ℕ) (i1 i2 i : ℕ) : Bool :=
  let c := listGetNat wPref i1
  decide (i1 < wPref.length) && decide (i2 < wPref.length) &&
    decide (1 ≤ c) && ballHit μM (listGetNat wPref i2) (c - 1) i

private lemma computable_openBallHit {α : Type*} [Primcodable α] {μM : ℕ → ℕ → ℚ}
    (hμM : Computable₂ μM) {w : α → List ℕ} {i1 i2 i : α → ℕ} (hw : Computable w)
    (h1 : Computable i1) (h2 : Computable i2) (hi : Computable i) :
    Computable fun a ↦ openBallHit μM (w a) (i1 a) (i2 a) (i a) := by
  have hc := comp_listGet hw h1; have hlen := Computable.list_length.comp hw
  refine (comp_and (comp_and (comp_and (comp_lt h1 hlen) (comp_lt h2 hlen))
    (comp_le (Computable.const 1) hc)) ((computable_ballHit hμM).comp
    (((comp_listGet hw h2).pair (Computable.pred.comp hc)).pair hi))).of_eq fun _ ↦ ?_
  dsimp only [openBallHit]; simp [Nat.pred_eq_sub_one]

end StagedEvalHelpers

/-! ### Cantor-Scheme Homeomorphisms (Remark 7, L2701–2718) -/

section CantorSchemeHomeomorphism

/-- A Cantor scheme `(sets u)_{u : List Bool}` on a subset `S` of a metric space `Y`. -/
structure CantorScheme {Y : Type*} [MetricSpace Y] (S : Set Y) (sets : List Bool → Set Y) :
    Prop where
  /-- Root equality `sets [] = S`. -/
  root_eq : sets [] = S
  /-- Binary splitting union `sets (u ++ [false]) ∪ sets (u ++ [true]) = sets u`. -/
  union_eq : ∀ u : List Bool, sets (u ++ [false]) ∪ sets (u ++ [true]) = sets u
  /-- Sibling disjointness `Disjoint (sets (u ++ [false])) (sets (u ++ [true]))`. -/
  disjoint : ∀ u : List Bool, Disjoint (sets (u ++ [false])) (sets (u ++ [true]))
  /-- Nonemptiness of every node `sets u`. -/
  nonempty : ∀ u : List Bool, (sets u).Nonempty
  /-- Closedness of every node `sets u`. -/
  isClosed : ∀ u : List Bool, IsClosed (sets u)
  /-- Branch diameters tend to `0` along every infinite binary path. -/
  tendsto_ediam : ∀ α : ℕ → Bool,
    Filter.Tendsto (fun d ↦ Metric.ediam (sets (List.ofFn fun i : Fin d ↦ α i)))
      Filter.atTop (𝓝 0)

/-- Construct a `CantorScheme` on compact `S` when every `sets u` is relatively open in `S`. -/
theorem CantorScheme.ofRelOpen {Y : Type*} [MetricSpace Y] {S : Set Y} (hS : IsCompact S)
    {sets : List Bool → Set Y} (hRoot : sets [] = S)
    (hUnion : ∀ u : List Bool, sets (u ++ [false]) ∪ sets (u ++ [true]) = sets u)
    (hDisj : ∀ u : List Bool, Disjoint (sets (u ++ [false])) (sets (u ++ [true])))
    (hNe : ∀ u : List Bool, (sets u).Nonempty)
    (hOpen : ∀ u : List Bool, IsOpen ((Subtype.val : S → Y) ⁻¹' sets u))
    (hDiam : ∀ α : ℕ → Bool, Filter.Tendsto
      (fun d ↦ Metric.ediam (sets (List.ofFn fun i : Fin d ↦ α i))) Filter.atTop (𝓝 0)) :
    CantorScheme S sets := by
  have hAux : ∀ u : List Bool, sets u ⊆ S ∧ IsClosed (sets u) := fun u ↦ by
    induction u using List.reverseRecOn with
    | nil => exact ⟨hRoot.symm ▸ Set.Subset.rfl, hRoot.symm ▸ hS.isClosed⟩
    | append_singleton u b ih =>
      have hb : sets (u ++ [b]) ⊆ sets u := by
        rw [← hUnion u]; cases b; exacts [Set.subset_union_left, Set.subset_union_right]
      have hsub := hb.trans ih.1
      have hpre : ((Subtype.val : S → Y) ⁻¹' sets (u ++ [b])) =
          (Subtype.val ⁻¹' sets u) \ (Subtype.val ⁻¹' sets (u ++ [!b])) := by
        ext ⟨x, _⟩; simp only [Set.mem_preimage, Set.mem_sdiff]
        have hu := Set.ext_iff.mp (hUnion u) x; have hd := hDisj u
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> constructor <;> intro hx
        · exact ⟨hu.mp (Or.inl hx), fun h' ↦ hd.le_bot ⟨hx, h'⟩⟩
        · exact (hu.mpr hx.1).elim id fun h' ↦ False.elim (hx.2 h')
        · exact ⟨hu.mp (Or.inr hx), fun h' ↦ hd.le_bot ⟨h', hx⟩⟩
        · exact (hu.mpr hx.1).elim (fun h' ↦ False.elim (hx.2 h')) id
      have hcl : IsClosed ((Subtype.val : S → Y) ⁻¹' sets (u ++ [b])) :=
        hpre ▸ (ih.2.preimage continuous_subtype_val).sdiff (hOpen (u ++ [!b]))
      have himg : Subtype.val '' ((Subtype.val : S → Y) ⁻¹' sets (u ++ [b])) = sets (u ++ [b]) :=
        Set.image_preimage_eq_iff.mpr (by simpa using hsub)
      exact ⟨hsub, himg ▸
        (hS.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hcl⟩
  exact ⟨hRoot, hUnion, hDisj, hNe, fun u ↦ (hAux u).2, hDiam⟩

private lemma CantorScheme.subset_append {Y : Type*} [MetricSpace Y] {S : Set Y}
    {sets : List Bool → Set Y} (h : CantorScheme S sets) (u t : List Bool) :
    sets (u ++ t) ⊆ sets u := by
  induction t generalizing u with
  | nil => simp
  | cons b t ih =>
    have hb : sets (u ++ [b]) ⊆ sets u := by
      rw [← h.union_eq u]; cases b; exacts [Set.subset_union_left, Set.subset_union_right]
    simpa [List.append_assoc] using (ih (u ++ [b])).trans hb

private lemma CantorScheme.subset_root {Y : Type*} [MetricSpace Y] {S : Set Y}
    {sets : List Bool → Set Y} (h : CantorScheme S sets) (u : List Bool) : sets u ⊆ S :=
  h.root_eq ▸ h.subset_append [] u

private lemma CantorScheme.disjoint_of_length_eq {Y : Type*} [MetricSpace Y] {S : Set Y}
    {sets : List Bool → Set Y} (h : CantorScheme S sets) :
    ∀ {k : ℕ} {u v : List Bool}, u.length = k → v.length = k → u ≠ v → Disjoint (sets u) (sets v)
  | 0, u, v, hu, hv, hne => by cases u <;> cases v <;> simp_all
  | k + 1, u, v, hu, hv, hne => by
    rcases List.eq_nil_or_concat u with rfl | ⟨u', a, hu'⟩; · simp at hu
    rcases List.eq_nil_or_concat v with rfl | ⟨v', b, hv'⟩; · simp at hv
    rw [List.concat_eq_append] at hu' hv'; subst hu' hv'
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hu hv
    by_cases huv : u' = v'
    · subst huv; cases a <;> cases b <;> simp_all [h.disjoint, (h.disjoint _).symm]
    · exact (h.disjoint_of_length_eq hu hv huv).mono (h.subset_append u' [a])
        (h.subset_append v' [b])

private lemma CantorScheme.exists_mem_of_length {Y : Type*} [MetricSpace Y] {S : Set Y}
    {sets : List Bool → Set Y} (h : CantorScheme S sets) {x : Y} (hx : x ∈ S) :
    ∀ d : ℕ, ∃ u : List Bool, u.length = d ∧ x ∈ sets u
  | 0 => ⟨[], rfl, h.root_eq ▸ hx⟩
  | d + 1 => by
    obtain ⟨u, hlen, hxu⟩ := h.exists_mem_of_length hx d; rw [← h.union_eq u] at hxu
    exact hxu.elim (fun h0 ↦ ⟨u ++ [false], by simp [hlen], h0⟩)
      fun h1 ↦ ⟨u ++ [true], by simp [hlen], h1⟩

private lemma CantorScheme.nested_nonempty {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hS : IsCompact S) {sets : List Bool → Set Y} (h : CantorScheme S sets) (α : ℕ → Bool) :
    (⋂ d : ℕ, sets (List.ofFn fun i : Fin d ↦ α i)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun d ↦ by rw [List.ofFn_succ', List.concat_eq_append]; exact h.subset_append _ _)
    (fun _ ↦ h.nonempty _) (by simpa [h.root_eq] using hS) (fun _ ↦ h.isClosed _)

private noncomputable def CantorScheme.toFun {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hS : IsCompact S) {sets : List Bool → Set Y} (h : CantorScheme S sets) (α : ℕ → Bool) : S :=
  ⟨(h.nested_nonempty hS α).choose, by
    simpa [h.root_eq] using Set.mem_iInter.mp (h.nested_nonempty hS α).choose_spec 0⟩

private lemma CantorScheme.toFun_mem {Y : Type*} [MetricSpace Y] {S : Set Y} (hS : IsCompact S)
    {sets : List Bool → Set Y} (h : CantorScheme S sets) (α : ℕ → Bool) (d : ℕ) :
    (h.toFun hS α).1 ∈ sets (List.ofFn fun i : Fin d ↦ α i) :=
  Set.mem_iInter.mp (h.nested_nonempty hS α).choose_spec d

private lemma CantorScheme.toFun_mem_iff {Y : Type*} [MetricSpace Y] {S : Set Y} (hS : IsCompact S)
    {sets : List Bool → Set Y} (h : CantorScheme S sets) (α : ℕ → Bool) (u : List Bool) :
    (h.toFun hS α).1 ∈ sets u ↔ (List.ofFn fun i : Fin u.length ↦ α i) = u :=
  ⟨fun hx ↦ by_contra fun hne ↦
    (h.disjoint_of_length_eq List.length_ofFn rfl hne).le_bot ⟨h.toFun_mem hS α u.length, hx⟩,
    fun heq ↦ heq ▸ h.toFun_mem hS α u.length⟩

private lemma CantorScheme.continuous_toFun {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hS : IsCompact S) {sets : List Bool → Set Y} (h : CantorScheme S sets) :
    Continuous (h.toFun hS) := by
  rw [continuous_iff_continuousAt]; intro α; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨d, hd⟩ := ((h.tendsto_ediam α).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  filter_upwards [(PiNat.isOpen_cylinder (fun _ ↦ Bool) α d).mem_nhds
    (PiNat.self_mem_cylinder α d)] with β hβ
  have heq : (List.ofFn fun i : Fin d ↦ β i) = List.ofFn fun i : Fin d ↦ α i :=
    List.ofFn_inj.mpr (funext fun i ↦ PiNat.mem_cylinder_iff.mp hβ i.1 i.2)
  have hed : edist (h.toFun hS β) (h.toFun hS α) < ENNReal.ofReal ε :=
    (Metric.edist_le_ediam_of_mem (heq ▸ h.toFun_mem hS β d) (h.toFun_mem hS α d)).trans_lt hd
  rwa [Subtype.dist_eq, ← ENNReal.ofReal_lt_ofReal_iff hε, ← edist_dist]

private lemma CantorScheme.bijective_toFun {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hS : IsCompact S) {sets : List Bool → Set Y} (h : CantorScheme S sets) :
    Function.Bijective (h.toFun hS) := by
  refine ⟨fun α β heq ↦ funext fun i ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hget := congrArg (fun l : List Bool ↦ l[i]?)
      ((h.toFun_mem_iff hS β _).mp (heq ▸ h.toFun_mem hS α (i + 1)))
    simp only [List.getElem?_ofFn, List.length_ofFn, Nat.lt_succ_self, ↓reduceDIte,
      Option.some.injEq] at hget; exact hget.symm
  · classical
    let u : ℕ → List Bool := fun d ↦ (h.exists_mem_of_length hx d).choose
    have hu_len : ∀ d, (u d).length = d := fun d ↦ (h.exists_mem_of_length hx d).choose_spec.1
    have hu_mem : ∀ d, x ∈ sets (u d) := fun d ↦ (h.exists_mem_of_length hx d).choose_spec.2
    let α : ℕ → Bool := fun i ↦ (u (i + 1))[i]'(by rw [hu_len]; omega)
    have hpref : ∀ d, (List.ofFn fun i : Fin d ↦ α i) = u d := fun d ↦ by
      induction d with
      | zero => have h0 := hu_len 0; cases hu : u 0 <;> simp_all
      | succ d ih =>
        rcases List.eq_nil_or_concat (u (d + 1)) with he | ⟨u', b, heq⟩
        · have h1 := hu_len (d + 1); rw [he] at h1; simp at h1
        · rw [List.concat_eq_append] at heq
          have hu'_len : u'.length = d := by
            have := congrArg List.length heq; rw [hu_len, List.length_append,
              List.length_singleton] at this; omega
          have hu'_eq : u' = u d := by_contra fun hne ↦
            (h.disjoint_of_length_eq hu'_len (hu_len d) hne).le_bot
              ⟨h.subset_append u' [b] (heq ▸ hu_mem (d + 1)), hu_mem d⟩
          have hb_eq : b = α d := by
            have hidx : (u (d + 1))[d]'(by rw [hu_len]; omega) =
                (u' ++ [b])[d]'(by simp [hu'_len]) := by simp [heq]
            exact (List.getElem_concat_length hu'_len.symm _).symm.trans hidx.symm
          rw [List.ofFn_succ', List.concat_eq_append]
          change (List.ofFn fun i : Fin d ↦ α i) ++ [α d] = u (d + 1)
          rw [ih, ← hu'_eq, ← hb_eq, ← heq]
    exact ⟨α, Subtype.ext (edist_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds (h.tendsto_ediam α)
        (Filter.Eventually.of_forall fun d ↦ Metric.edist_le_ediam_of_mem
          (h.toFun_mem hS α d) ((hpref d).symm ▸ hu_mem d))) bot_le))⟩

/-- Homeomorphism `(ℕ → Bool) ≃ₜ S` induced by a `CantorScheme` on compact `S`. -/
noncomputable def cantorSchemeEquiv {Y : Type*} [MetricSpace Y] {S : Set Y} (hS : IsCompact S)
    {sets : List Bool → Set Y} (h : CantorScheme S sets) : (ℕ → Bool) ≃ₜ S :=
  let e : (ℕ → Bool) ≃ S := Equiv.ofBijective (h.toFun hS) (h.bijective_toFun hS)
  { toEquiv := e, continuous_toFun := h.continuous_toFun hS,
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e)
      (h.continuous_toFun hS) }

/-- Membership characterization for `cantorSchemeEquiv`. -/
@[simp] theorem cantorSchemeEquiv_mem_iff {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hS : IsCompact S) {sets : List Bool → Set Y} (h : CantorScheme S sets) (α : ℕ → Bool)
    (u : List Bool) :
    (cantorSchemeEquiv hS h α).1 ∈ sets u ↔ (List.ofFn fun i : Fin u.length ↦ α i) = u :=
  h.toFun_mem_iff hS α u

/-- Input bundle for uniformly computable Cantor-scheme homeomorphisms `h : A ≃ₜ C`
(Remark 7, L2711–2718). -/
structure CantorSchemeHomeoInput {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] where
  /-- Compact domain `A ⊆ X`. -/
  A : CompactSets X
  /-- Cantor scheme `(A_u)` decomposing `A`. -/
  Au : List Bool → Set X
  /-- Cantor scheme `(B_u)` decomposing compact `C := B_[] ⊆ ℚ_[p]`. -/
  Bu : List Bool → CompactSets ℚ_[p]
  /-- `Au` is a Cantor scheme on `A`. -/
  hA_sch : CantorScheme A.1 Au
  /-- Each `A_u` is relatively open in `A`. -/
  hAu_open : ∀ u : List Bool, IsOpen ((Subtype.val : A.1 → X) ⁻¹' Au u)
  /-- `Bu` is a Cantor scheme on `C = (Bu []).1`. -/
  hB_sch : CantorScheme (Bu []).1 (fun u ↦ (Bu u).1)

private def IsCantorInputName {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (z : CantorSchemeHomeoInput M p) (qAu qBu qA : ℕ → ℕ) : Prop :=
  (fun n ↦ (⟨Subtype.val ⁻¹' z.Au (binaryWordEquiv n), z.hAu_open _⟩ : OpenSets z.A.1)) ∈
      (openSetRep (inducedBasisNum M.stdBallNum z.A.1)).seqRep qAu ∧
    (fun n ↦ z.Bu (binaryWordEquiv n)) ∈ (padicComputableMetricSpace p).minCoverRep.seqRep qBu ∧
    (⟨z.A.1, z.A.2.isClosed⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum qA

private lemma isCantorInputName_unique {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] {z₁ z₂ : CantorSchemeHomeoInput M p} {qAu qBu qA : ℕ → ℕ}
    (h1 : IsCantorInputName M p z₁ qAu qBu qA) (h2 : IsCantorInputName M p z₂ qAu qBu qA) :
    z₁ = z₂ := by
  have hA_eq : z₁.A = z₂.A :=
    Subtype.ext (congrArg (Subtype.val : ClosedSets X → Set X) (Part.mem_unique h1.2.2 h2.2.2))
  rcases z₁ with ⟨A₁, Au₁, Bu₁, hA₁, hO₁, hB₁⟩; rcases z₂ with ⟨A₂, Au₂, Bu₂, hA₂, hO₂, hB₂⟩
  dsimp only at hA_eq; subst hA_eq
  have hAu_eq : Au₁ = Au₂ := funext fun u ↦ by
    have hsub := Set.ext_iff.mp (congrArg Subtype.val (Part.mem_unique
      (Representation.mem_seqRep_iff.mp h1.1 (binaryWordEquiv.symm u))
      (Representation.mem_seqRep_iff.mp h2.1 (binaryWordEquiv.symm u))))
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h := hsub ⟨x, hA₁.subset_root u hx⟩
      dsimp only [Set.mem_preimage] at h; rw [binaryWordEquiv.apply_symm_apply] at h; exact h.mp hx
    · have h := hsub ⟨x, hA₂.subset_root u hx⟩
      dsimp only [Set.mem_preimage] at h; rw [binaryWordEquiv.apply_symm_apply] at h; exact h.mpr hx
  have hBu_eq : Bu₁ = Bu₂ := funext fun u ↦ by
    simpa using Part.mem_unique (Representation.mem_seqRep_iff.mp h1.2.1 (binaryWordEquiv.symm u))
      (Representation.mem_seqRep_iff.mp h2.2.1 (binaryWordEquiv.symm u))
  subst hAu_eq; subst hBu_eq; rfl

/-- Representation of `CantorSchemeHomeoInput M p` bundling `(A_u)` in
`[ν_{0,1}^* → δ_{Σ⁰₁(A)}]`, `(B_u)` in `[ν_{0,1}^* → δ_{min-cover}^K]`, and `A` in `δ_{Π⁰₁(X)}`
(Remark 7, L2716–2718). -/
noncomputable def cantorSchemeInputRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] : Representation (CantorSchemeHomeoInput M p) where
  toPFun w := ⟨∃ z : CantorSchemeHomeoInput M p, IsCantorInputName M p z (evenSubseq w)
    (evenSubseq (oddSubseq w)) (oddSubseq (oddSubseq w)), fun h ↦ Classical.choose h⟩
  surjective z := by
    obtain ⟨qAu, hqAu⟩ := (openSetRep (inducedBasisNum M.stdBallNum z.A.1)).seqRep.exists_mem _
    obtain ⟨qBu, hqBu⟩ := (padicComputableMetricSpace p).minCoverRep.seqRep.exists_mem _
    obtain ⟨qA, hqA⟩ := (closedSetRep M.stdBallNum).exists_mem ⟨z.A.1, z.A.2.isClosed⟩
    let w := interleaveSeq qAu (interleaveSeq qBu qA)
    have hname : IsCantorInputName M p z (evenSubseq w) (evenSubseq (oddSubseq w))
        (oddSubseq (oddSubseq w)) := by simpa [w] using ⟨hqAu, hqBu, hqA⟩
    have hdom : ∃ z' : CantorSchemeHomeoInput M p, IsCantorInputName M p z' (evenSubseq w)
        (evenSubseq (oddSubseq w)) (oddSubseq (oddSubseq w)) := ⟨z, hname⟩
    exact ⟨w, hdom, isCantorInputName_unique (Classical.choose_spec hdom) hname⟩

/-- Membership characterization for `cantorSchemeInputRep`. -/
@[simp] theorem mem_cantorSchemeInputRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {w : ℕ → ℕ}
    {z : CantorSchemeHomeoInput M p} :
    z ∈ cantorSchemeInputRep M p w ↔
      (fun n ↦ (⟨Subtype.val ⁻¹' z.Au (binaryWordEquiv n), z.hAu_open _⟩ : OpenSets z.A.1)) ∈
          (openSetRep (inducedBasisNum M.stdBallNum z.A.1)).seqRep (evenSubseq w) ∧
        (fun n ↦ z.Bu (binaryWordEquiv n)) ∈
          (padicComputableMetricSpace p).minCoverRep.seqRep (evenSubseq (oddSubseq w)) ∧
        (⟨z.A.1, z.A.2.isClosed⟩ : ClosedSets X) ∈
          closedSetRep M.stdBallNum (oddSubseq (oddSubseq w)) := by
  change (∃ h : ∃ z' : CantorSchemeHomeoInput M p, IsCantorInputName M p z' (evenSubseq w)
      (evenSubseq (oddSubseq w)) (oddSubseq (oddSubseq w)), Classical.choose h = z) ↔ _
  refine ⟨by rintro ⟨h, rfl⟩; exact Classical.choose_spec h, fun hz ↦ ?_⟩
  have hdom : ∃ z' : CantorSchemeHomeoInput M p, IsCantorInputName M p z' (evenSubseq w)
      (evenSubseq (oddSubseq w)) (oddSubseq (oddSubseq w)) := ⟨z, hz⟩
  exact ⟨hdom, isCantorInputName_unique (Classical.choose_spec hdom) hz⟩

/-- The induced homeomorphism `h := f' ∘ f⁻¹ : z.A.1 ≃ₜ (z.Bu []).1` (Remark 7, L2714–2715). -/
noncomputable def cantorSchemeHomeo {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : CantorSchemeHomeoInput M p) : z.A.1 ≃ₜ (z.Bu []).1 :=
  (cantorSchemeEquiv z.A.2 z.hA_sch).symm.trans (cantorSchemeEquiv (z.Bu []).2 z.hB_sch)

private lemma equivBitIndices_two_pow (b : ℕ) : Finset.equivBitIndices (2 ^ b) = {b} := by
  rw [← Finset.sum_singleton (fun t ↦ 2 ^ t) b, ← Finset.equivBitIndices_symm_apply,
    Finset.equivBitIndices.apply_symm_apply]

private def cantorPred (μM : ℕ → ℕ → ℚ) (wPref : List ℕ) (k m : ℕ) : Bool :=
  let r := m.unpair.2; let n := epField 0 r; let l := epField 1 r
  let i := epField 2 r; let s := epField 3 r; let b₀ := Nat.pair (epField 4 r) (epField 5 r)
  let i1 := 2 * (2 * Nat.pair n l); let i2 := 2 * i + 1
  let i3 := 2 * (2 * (2 * Nat.pair n s) + 1); let c := listGetNat wPref i1
  decide (i1 < wPref.length) && decide (i2 < wPref.length) && decide (i3 < wPref.length) &&
    decide (1 ≤ c) && ballHit μM (listGetNat wPref i2) (c - 1) i &&
    decide (listGetNat wPref i3 = 2 ^ b₀) &&
    decide (posRatNum (epField 5 r) < (1 : ℚ) / 2 ^ (k + 1))

private lemma computable_cantorPred {μM : ℕ → ℕ → ℚ} (hμM : Computable₂ μM) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ cantorPred μM q.1.1 q.1.2 q.2 := by
  have hwp : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hr := computable_unpair2.comp (Computable.snd : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2)
  let f (k : ℕ) : Computable fun q : (List ℕ × ℕ) × ℕ ↦ epField k q.2.unpair.2 :=
    (computable_epField k).comp hr
  have hi1 := comp_mul (Computable.const 2) (comp_mul (Computable.const 2) (comp_npair (f 0) (f 1)))
  have hi2 := comp_add (comp_mul (Computable.const 2) (f 2)) (Computable.const 1)
  have hi3 := comp_mul (Computable.const 2) (comp_add (comp_mul (Computable.const 2)
    (comp_mul (Computable.const 2) (comp_npair (f 0) (f 3)))) (Computable.const 1))
  have hlen := Computable.list_length.comp hwp; have hc := comp_listGet hwp hi1
  have h1 := comp_and (comp_and (comp_lt hi1 hlen) (comp_lt hi2 hlen)) (comp_lt hi3 hlen)
  have h2 := comp_and (comp_and h1 (comp_le (Computable.const 1) hc))
    ((computable_ballHit hμM).comp
      (((comp_listGet hwp hi2).pair (Computable.pred.comp hc)).pair (f 2)))
  have h3 := comp_and h2 (comp_eq (comp_listGet hwp hi3)
    (Primrec.nat_pow.to_comp.comp (Computable.const 2) (comp_npair (f 4) (f 5))))
  have h4 := computable_rat_lt_decide.comp ((computable_posRatNum.comp (f 5)).pair
    (computable_rat_div.comp (Computable.const (1 : ℚ)) (computable_rat_pow.comp
      (Computable.const (2 : ℚ))
      (comp_add (Computable.snd.comp Computable.fst) (Computable.const 1)))))
  refine (comp_and h3 h4).of_eq fun _ ↦ ?_; dsimp only [cantorPred]; simp only [Nat.pred_eq_sub_one]

/-- Uniform computability of evaluating `(z, x) ↦ (cantorSchemeHomeo z ⟨x, hx⟩).1`. -/
theorem isComputableMap_cantorSchemeEval {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((cantorSchemeInputRep M p).prod M.cauchyRep) (padicRep p)
      (fun zx : CantorSchemeHomeoInput M p × X ↦
        ⟨zx.2 ∈ zx.1.A.1, fun hx ↦ (cantorSchemeHomeo zx.1 ⟨zx.2, hx⟩).1⟩) := by
  obtain ⟨μM, hμM_comp, hμM_bnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  let ext : List ℕ → ℕ → ℕ → ℕ := fun _ _ m ↦ epField 4 m.unpair.2
  have hext : Computable fun q : (List ℕ × ℕ) × ℕ ↦ ext q.1.1 q.1.2 q.2 :=
    (computable_epField 4).comp (computable_unpair2.comp Computable.snd)
  obtain ⟨hF_comp, hF_real⟩ :=
    evalWordMachine_hitStep_realizer (pred := cantorPred μM) (ext := ext)
      (computable_cantorPred hμM_comp) hext
  refine isComputableMap_iff.mpr ⟨_, hF_comp, isRealizer_iff.mpr fun w ⟨z, x⟩ y hw hy ↦ ?_⟩
  obtain ⟨hz, hx⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨hAu, hBu, _⟩ := mem_cantorSchemeInputRep_iff.mp hz; obtain ⟨hxA, rfl⟩ := hy
  let α := (cantorSchemeEquiv z.A.2 z.hA_sch).symm ⟨x, hxA⟩
  let y₀ := (cantorSchemeEquiv (z.Bu []).2 z.hB_sch α).1
  have hmem_iff : ∀ u : List Bool, x ∈ z.Au u ↔ y₀ ∈ (z.Bu u).1 := fun u ↦ by
    have hx_eq : (cantorSchemeEquiv z.A.2 z.hA_sch α).1 = x :=
      congrArg Subtype.val ((cantorSchemeEquiv z.A.2 z.hA_sch).apply_symm_apply ⟨x, hxA⟩)
    rw [← hx_eq, cantorSchemeEquiv_mem_iff, ← cantorSchemeEquiv_mem_iff (z.Bu []).2 z.hB_sch α u]
  have hex : ∀ k : ℕ, ∃ m : ℕ, cantorPred μM (prefixWord w (m + 1)) k m = true := fun k ↦ by
    let qRat : ℚ := (1 : ℚ) / 2 ^ (k + 2); have hq_pos : (0 : ℚ) < qRat := by positivity
    have hq_lt : qRat < (1 : ℚ) / 2 ^ (k + 1) := by
      dsimp only [qRat]; rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp
      ((padicComputableMetricSpace p).denseRange_denseSeq y₀) ((qRat : ℝ) / 2) (by positivity)
    obtain ⟨d, hd⟩ := ((z.hB_sch.tendsto_ediam α).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < (qRat : ℝ) / 2 by positivity)))).exists
    let u := List.ofFn fun j : Fin d ↦ α j; let n := binaryWordEquiv.symm u
    have hxu : x ∈ z.Au u := (hmem_iff u).mpr
      ((cantorSchemeEquiv_mem_iff (z.Bu []).2 z.hB_sch α u).mpr (by simp [u]))
    have hAu_n := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hAu n)
    rw [binaryWordEquiv.apply_symm_apply] at hAu_n
    obtain ⟨l, hl, hxl⟩ :=
      mem_openSetOfName_iff.mp ((Set.ext_iff.mp hAu_n (⟨x, hxA⟩ : z.A.1)).mp hxu)
    rw [inducedBasisNum_apply, Set.mem_preimage] at hxl
    obtain ⟨i, hi⟩ := ballHit_complete hμM_bnd hx hxl
    let b₀ := Nat.pair a (posRatCode qRat)
    have hB_cov : IsMinIdealCover (padicComputableMetricSpace p).stdBallNum.toFun (z.Bu u).1
        (2 ^ b₀) := by
      rw [isMinIdealCover_def, isIdealCover_def, equivBitIndices_two_pow]
      refine ⟨fun z' hz' ↦ Set.mem_iUnion₂.mpr ⟨b₀, Finset.mem_singleton_self _, ?_⟩, fun b hb ↦ ?_⟩
      · dsimp only [b₀]; rw [ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair,
          posRatNum_posRatCode hq_pos, Metric.mem_ball]; dsimp only
        have hed := (Metric.edist_le_ediam_of_mem hz' ((hmem_iff u).mp hxu)).trans_lt hd
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hed
        have := dist_triangle z' y₀ ((padicComputableMetricSpace p).denseSeq a)
        linarith [(by exact_mod_cast hq_pos : (0 : ℝ) < (qRat : ℝ))]
      · rw [Finset.mem_singleton] at hb; subst hb; refine ⟨y₀, (hmem_iff u).mp hxu, ?_⟩
        dsimp only [b₀]; rw [ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair,
          posRatNum_posRatCode hq_pos, Metric.mem_ball]; dsimp only
        linarith [(by exact_mod_cast hq_pos : (0 : ℝ) < (qRat : ℝ))]
    have hBu_n := (padicComputableMetricSpace p).mem_minCoverRep_iff.mp
      (Representation.mem_seqRep_iff.mp hBu n) (2 ^ b₀)
    rw [binaryWordEquiv.apply_symm_apply] at hBu_n; obtain ⟨s, hs⟩ := hBu_n.mp hB_cov
    let L := max (2 * (2 * Nat.pair n l))
      (max (2 * i + 1) (2 * (2 * (2 * Nat.pair n s) + 1))) + 1
    let pack := Encodable.encode [n, l, i, s, a, posRatCode qRat]; refine ⟨Nat.pair L pack, ?_⟩
    have h1 : 2 * (2 * Nat.pair n l) < Nat.pair L pack + 1 :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (Nat.le_succ _))
        (Nat.lt_succ_of_le (Nat.left_le_pair _ _))
    have h2 : 2 * i + 1 < Nat.pair L pack + 1 :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _))
        (Nat.lt_succ_of_le (Nat.left_le_pair _ _))
    have h3 : 2 * (2 * (2 * Nat.pair n s) + 1) < Nat.pair L pack + 1 :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _))
        (Nat.lt_succ_of_le (Nat.left_le_pair _ _))
    have hw1 : listGetNat (prefixWord w (Nat.pair L pack + 1)) (2 * (2 * Nat.pair n l)) =
        unpairSeq (evenSubseq (evenSubseq w)) n l := by rw [listGetNat_prefixWord h1]; rfl
    have hw2 : listGetNat (prefixWord w (Nat.pair L pack + 1)) (2 * i + 1) = oddSubseq w i := by
      rw [listGetNat_prefixWord h2]; rfl
    have hw3 : listGetNat (prefixWord w (Nat.pair L pack + 1))
        (2 * (2 * (2 * Nat.pair n s) + 1)) =
        unpairSeq (evenSubseq (oddSubseq (evenSubseq w))) n s := by
      rw [listGetNat_prefixWord h3]; rfl
    dsimp only [cantorPred, pack]; dsimp only [pack] at h1 h2 h3 hw1 hw2 hw3
    simp only [Nat.unpair_pair, epField_apply, decList_encode, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hw1, hw2, hw3,
      Bool.and_eq_true, decide_eq_true_eq, length_prefixWord]
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hl⟩, hi⟩, hs⟩, ?_⟩
    rw [posRatNum_posRatCode hq_pos]; exact hq_lt
  obtain ⟨q, hq_eval, hq_spec⟩ := hF_real hex
  refine ⟨q, hq_eval, mem_cauchyRep_of_approx_succ fun k ↦ ?_⟩
  obtain ⟨m, hm_pred, hm_ext⟩ := hq_spec k
  dsimp only [cantorPred] at hm_pred; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_pred
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hc⟩, hball⟩, hcB⟩, hrad⟩ := hm_pred
  set r := m.unpair.2; set n := epField 0 r; set l := epField 1 r; set s := epField 3 r
  set b₀ := Nat.pair (epField 4 r) (epField 5 r)
  rw [length_prefixWord] at h1 h2 h3
  rw [listGetNat_prefixWord h1] at hc hball; rw [listGetNat_prefixWord h2] at hball
  rw [listGetNat_prefixWord h3] at hcB
  have hAu_n := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hAu n)
  have hxu : x ∈ z.Au (binaryWordEquiv n) := (Set.ext_iff.mp hAu_n (⟨x, hxA⟩ : z.A.1)).mpr
    (mem_openSetOfName_iff.mpr ⟨l, hc, by
      simpa [inducedBasisNum_apply] using ballHit_sound hμM_bnd hx hball⟩)
  have hyu : y₀ ∈ (z.Bu (binaryWordEquiv n)).1 := (hmem_iff (binaryWordEquiv n)).mp hxu
  have hcov : IsMinIdealCover (padicComputableMetricSpace p).stdBallNum.toFun
      (z.Bu (binaryWordEquiv n)).1 (2 ^ b₀) :=
    ((padicComputableMetricSpace p).mem_minCoverRep_iff.mp
      (Representation.mem_seqRep_iff.mp hBu n) (2 ^ b₀)).mpr ⟨s, hcB⟩
  rw [isMinIdealCover_def, isIdealCover_def, equivBitIndices_two_pow] at hcov
  obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp (hcov.1 hyu); rw [Finset.mem_singleton] at hb; subst hb
  rw [ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair, Metric.mem_ball] at hyb
  have hq_r : ((posRatNum (epField 5 r) : ℚ) : ℝ) < (((1 : ℚ) / 2 ^ (k + 1) : ℚ) : ℝ) := by
    exact_mod_cast hrad
  push_cast at hq_r; rw [one_div, ← zpow_natCast, ← zpow_neg] at hq_r
  exact hm_ext ▸ hyb.trans hq_r

/-- Partial map in `RelCont M.cauchyRep (padicRep p) IsClosed` induced by `cantorSchemeHomeo`. -/
noncomputable def cantorSchemeHomeoRel {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (z : CantorSchemeHomeoInput M p) :
    RelCont M.cauchyRep (padicRep p) IsClosed :=
  ⟨fun x ↦ ⟨x ∈ z.A.1, fun hx ↦ (cantorSchemeHomeo z ⟨x, hx⟩).1⟩,
    isContinuousMap_slice_of_prod (isComputableMap_cantorSchemeEval M p) z, z.A.2.isClosed⟩

/-- Uniform computability of `cantorSchemeHomeoRel` into
`relContRep M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum)` (Remark 7, L2715–2718). -/
theorem isComputableMap_cantorSchemeHomeoRel {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    IsComputableMap (cantorSchemeInputRep M p)
      (relContRep M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum))
      (cantorSchemeHomeoRel M p :
        CantorSchemeHomeoInput M p →. RelCont M.cauchyRep (padicRep p) IsClosed) :=
  isComputableMap_relCont_of_eval (isComputableMap_cantorSchemeEval M p)
    (cantorSchemeHomeoRel M p) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by have heq : (fun w : ℕ → ℕ ↦ Part.some (oddSubseq (oddSubseq w))) = fun w ↦
            (Part.some (sndStream w)).bind fun u ↦ Part.some (sndStream u) :=
          funext fun w ↦ by simp [sndStream_eq_oddSubseq]
        rw [heq]; exact isType2Computable_sndStream.comp isType2Computable_sndStream)
    fun _ z hz ↦ (mem_cantorSchemeInputRep_iff.mp hz).2.2

end CantorSchemeHomeomorphism

/-! ### Locally Constant `p`-Adic Partitions of Unity (Remark 7, L2720–2721) -/

section LocallyConstantPOU

/-- Partial map on `⋃ j, (U j).1` taking constant value `c j` on `(U j).1`. -/
noncomputable def piecewiseConstMap {X Y : Type*} [TopologicalSpace X] (U : ℕ → OpenSets X)
    (c : ℕ → Y) : X →. Y :=
  fun x ↦ ⟨x ∈ ⋃ j : ℕ, (U j).1, fun hx ↦ by
    classical
    exact c (Nat.find (Set.mem_iUnion.mp hx))⟩

/-- Domain characterization for `piecewiseConstMap`. -/
@[simp] theorem piecewiseConstMap_dom {X Y : Type*} [TopologicalSpace X] (U : ℕ → OpenSets X)
    (c : ℕ → Y) : (piecewiseConstMap U c).Dom = ⋃ j : ℕ, (U j).1 := by
  ext x; change (piecewiseConstMap U c x).Dom ↔ _; rw [piecewiseConstMap]

/-- Evaluation of `piecewiseConstMap` on `(U j).1` when `(U j)` are pairwise disjoint. -/
theorem piecewiseConstMap_get_eq {X Y : Type*} [TopologicalSpace X] {U : ℕ → OpenSets X}
    (hDisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁).1 (U j₂).1) (c : ℕ → Y) {x : X}
    (hx : x ∈ (piecewiseConstMap U c).Dom) {j : ℕ} (hxj : x ∈ (U j).1) :
    ((piecewiseConstMap U c) x).get hx = c j := by
  classical
  change c (Nat.find (Set.mem_iUnion.mp hx)) = c j
  by_cases heq : Nat.find (Set.mem_iUnion.mp hx) = j
  · exact congrArg c heq
  · exact False.elim ((hDisj heq).le_bot ⟨Nat.find_spec (Set.mem_iUnion.mp hx), hxj⟩)

/-- Pairwise-disjoint open sequence paired with constant `ℚ_[p]` values. -/
abbrev DisjointOpenConstInput {X : Type*} [TopologicalSpace X] (p : ℕ) [Fact p.Prime] : Type _ :=
  {Uc : (ℕ → OpenSets X) × (ℕ → ℚ_[p]) // Pairwise fun j₁ j₂ ↦ Disjoint (Uc.1 j₁).1 (Uc.1 j₂).1}

/-- Representation on `DisjointOpenConstInput` induced from
`openSetRep.seqRep.prod padicRep.seqRep`. -/
noncomputable def disjointOpenConstRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] : Representation (DisjointOpenConstInput (X := X) p) :=
  ((openSetRep M.stdBallNum).seqRep.prod (padicRep p).seqRep).subtype _

/-- Membership characterization for `disjointOpenConstRep`. -/
@[simp] theorem mem_disjointOpenConstRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {w : ℕ → ℕ}
    {Uc : DisjointOpenConstInput (X := X) p} :
    Uc ∈ disjointOpenConstRep M p w ↔ Uc.1.1 ∈ (openSetRep M.stdBallNum).seqRep (evenSubseq w) ∧
      Uc.1.2 ∈ (padicRep p).seqRep (oddSubseq w) := by
  rw [disjointOpenConstRep, Representation.mem_subtype_iff, Representation.mem_prod_iff]

private def pwConstPred (μM : ℕ → ℕ → ℚ) (wPref : List ℕ) (k m : ℕ) : Bool :=
  let r := m.unpair.2; let j := r.unpair.1; let i := r.unpair.2.unpair.2
  let i1 := 2 * (2 * Nat.pair j r.unpair.2.unpair.1)
  let i2 := 2 * i + 1; let i3 := 2 * (2 * Nat.pair j (k + 2) + 1); let c := listGetNat wPref i1
  decide (i1 < wPref.length) && decide (i2 < wPref.length) && decide (i3 < wPref.length) &&
    decide (1 ≤ c) && ballHit μM (listGetNat wPref i2) (c - 1) i

private lemma computable_pwConstPred {μM : ℕ → ℕ → ℚ} (hμM : Computable₂ μM) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ pwConstPred μM q.1.1 q.1.2 q.2 := by
  have hm : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2 := Computable.snd
  have hwp : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hk : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hr := computable_unpair2.comp hm; have hj := computable_unpair1.comp hr
  have hi := computable_unpair22.comp hr
  have hi1 := comp_mul (Computable.const 2) (comp_mul (Computable.const 2)
    (comp_npair hj (computable_unpair21.comp hr)))
  have hi2 := comp_add (comp_mul (Computable.const 2) hi) (Computable.const 1)
  have hi3 := comp_mul (Computable.const 2) (comp_add (comp_mul (Computable.const 2)
    (comp_npair hj (comp_add hk (Computable.const 2)))) (Computable.const 1))
  have hlen := Computable.list_length.comp hwp; have hc := comp_listGet hwp hi1
  have h1 := comp_and (comp_and (comp_lt hi1 hlen) (comp_lt hi2 hlen)) (comp_lt hi3 hlen)
  have h2 := comp_and h1 (comp_le (Computable.const 1) hc)
  refine (comp_and h2 ((computable_ballHit hμM).comp
    (((comp_listGet hwp hi2).pair (Computable.pred.comp hc)).pair hi))).of_eq fun _ ↦ ?_
  dsimp only [pwConstPred]; simp only [Nat.pred_eq_sub_one]

/-- Uniform computability of evaluating `piecewiseConstMap`. -/
theorem isComputableMap_piecewiseConstEval {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((disjointOpenConstRep M p).prod M.cauchyRep) (padicRep p)
      (fun Ucx : DisjointOpenConstInput (X := X) p × X ↦
        piecewiseConstMap Ucx.1.1.1 Ucx.1.1.2 Ucx.2) := by
  obtain ⟨μM, hμM_comp, hμM_bnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  let ext : List ℕ → ℕ → ℕ → ℕ := fun wPref k m ↦
    listGetNat wPref (2 * (2 * Nat.pair m.unpair.2.unpair.1 (k + 2) + 1))
  have hext : Computable fun q : (List ℕ × ℕ) × ℕ ↦ ext q.1.1 q.1.2 q.2 :=
    (comp_listGet (Computable.fst.comp Computable.fst) (comp_mul (Computable.const 2) (comp_add
      (comp_mul (Computable.const 2) (comp_npair (computable_unpair1.comp
        (computable_unpair2.comp Computable.snd))
        (comp_add (Computable.snd.comp Computable.fst) (Computable.const 2))))
      (Computable.const 1)))).of_eq fun _ ↦ rfl
  obtain ⟨hF_comp, hF_real⟩ :=
    evalWordMachine_hitStep_realizer (computable_pwConstPred hμM_comp) hext
  refine isComputableMap_iff.mpr ⟨_, hF_comp, isRealizer_iff.mpr fun w ⟨Uc, x⟩ y hw hy ↦ ?_⟩
  obtain ⟨hUc, hx⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨hU, hc⟩ := mem_disjointOpenConstRep_iff.mp hUc
  have hxDom : x ∈ (piecewiseConstMap Uc.1.1 Uc.1.2).Dom := Part.dom_iff_mem.mpr ⟨y, hy⟩
  have hy_eq : y = ((piecewiseConstMap Uc.1.1 Uc.1.2) x).get hxDom :=
    Part.mem_unique hy (Part.get_mem hxDom)
  have hex : ∀ k : ℕ, ∃ m : ℕ, pwConstPred μM (prefixWord w (m + 1)) k m = true := fun k ↦ by
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxDom
    have hUj := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hU j)
    obtain ⟨l, hl, hxl⟩ := mem_openSetOfName_iff.mp (hUj ▸ hxj)
    obtain ⟨i, hi⟩ := ballHit_complete hμM_bnd hx hxl
    let L := max (2 * (2 * Nat.pair j l)) (max (2 * i + 1) (2 * (2 * Nat.pair j (k + 2) + 1))) + 1
    let pack := Nat.pair j (Nat.pair l i); refine ⟨Nat.pair L pack, ?_⟩
    have build : ∀ m : ℕ, L ≤ m → m.unpair.2 = pack →
        pwConstPred μM (prefixWord w (m + 1)) k m = true := fun m hLm hr_eq ↦ by
      have h1 : 2 * (2 * Nat.pair j l) < m + 1 := by omega
      have h2 : 2 * i + 1 < m + 1 := by omega
      have h3 : 2 * (2 * Nat.pair j (k + 2) + 1) < m + 1 := by omega
      have hw1 : listGetNat (prefixWord w (m + 1)) (2 * (2 * Nat.pair j l)) =
          unpairSeq (evenSubseq (evenSubseq w)) j l := by rw [listGetNat_prefixWord h1]; rfl
      have hw2 : listGetNat (prefixWord w (m + 1)) (2 * i + 1) = oddSubseq w i := by
        rw [listGetNat_prefixWord h2]; rfl
      dsimp only [pwConstPred]; rw [hr_eq]
      simp only [pack, Nat.unpair_pair, hw1, hw2, Bool.and_eq_true, decide_eq_true_eq,
        length_prefixWord]; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, hl⟩, hi⟩
    exact build _ (Nat.left_le_pair _ _) (congrArg Prod.snd (Nat.unpair_pair _ _))
  obtain ⟨q, hq_eval, hq_spec⟩ := hF_real hex
  refine ⟨q, hq_eval, mem_cauchyRep_of_approx_succ fun k ↦ ?_⟩
  obtain ⟨m, hm_pred, hm_ext⟩ := hq_spec k
  dsimp only [pwConstPred] at hm_pred; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_pred
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hcU⟩, hball⟩ := hm_pred
  set j := m.unpair.2.unpair.1; set l := m.unpair.2.unpair.2.unpair.1
  rw [length_prefixWord] at h1 h2 h3
  rw [listGetNat_prefixWord h1] at hcU hball; rw [listGetNat_prefixWord h2] at hball
  have hUj := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hU j)
  have hxj : x ∈ (Uc.1.1 j).1 :=
    hUj.symm ▸ mem_openSetOfName_iff.mpr ⟨l, hcU, ballHit_sound hμM_bnd hx hball⟩
  have hval : ((piecewiseConstMap Uc.1.1 Uc.1.2) x).get hxDom = Uc.1.2 j :=
    piecewiseConstMap_get_eq Uc.2 Uc.1.2 hxDom hxj
  have hqk : q k = unpairSeq (oddSubseq (evenSubseq w)) j (k + 2) := by
    rw [hm_ext]; dsimp only [ext]; rw [listGetNat_prefixWord h3]; rfl
  have hd := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep
    (Representation.mem_seqRep_iff.mp hc j) (k + 2)
  rw [hy_eq, hval, hqk, dist_comm]
  exact hd.trans_lt (zpow_lt_zpow_right₀ (by norm_num)
    (by omega : -((k + 2 : ℕ) : ℤ) < -((k + 1 : ℕ) : ℤ)))

/-- Relative-continuity object in `RelCont M.cauchyRep (padicRep p) IsOpen` from
`piecewiseConstMap`. -/
noncomputable def piecewiseConstRel {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (Uc : DisjointOpenConstInput (X := X) p) :
    RelCont M.cauchyRep (padicRep p) IsOpen :=
  ⟨piecewiseConstMap Uc.1.1 Uc.1.2,
    isContinuousMap_slice_of_prod (isComputableMap_piecewiseConstEval M p) Uc,
    isOpen_iUnion fun j ↦ (Uc.1.1 j).2⟩

/-- Uniform computability of `piecewiseConstRel`. -/
theorem isComputableMap_piecewiseConstRel {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    IsComputableMap (disjointOpenConstRep M p)
      (relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum))
      (piecewiseConstRel M p :
        DisjointOpenConstInput (X := X) p →. RelCont M.cauchyRep (padicRep p) IsOpen) :=
  isComputableMap_relCont_of_eval (isComputableMap_piecewiseConstEval M p)
    (piecewiseConstRel M p) (fun _ ↦ rfl)
    (domFn := fun Uc ↦ ⟨⋃ j : ℕ, (Uc.1.1 j).1, isOpen_iUnion fun j ↦ (Uc.1.1 j).2⟩)
    (fun _ ↦ rfl)
    (by have heq : (fun w : ℕ → ℕ ↦ Part.some (evenSubseq w)) = fun w ↦ Part.some (fstStream w) :=
          funext fun w ↦ by simp [fstStream_eq_evenSubseq]
        rw [heq]; exact isType2Computable_fstStream)
    (fun w Uc hUc ↦ by
      have hU := (mem_disjointOpenConstRep_iff.mp hUc).1
      refine mem_openSetRep_iff.mpr (Set.ext fun x ↦ ?_)
      simp only [Set.mem_iUnion, mem_openSetOfName_iff]; constructor
      · rintro ⟨j, hj⟩; have hUj := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hU j)
        obtain ⟨l, hl, hxl⟩ := mem_openSetOfName_iff.mp (hUj ▸ hj); exact ⟨Nat.pair j l, hl, hxl⟩
      · rintro ⟨n, hn, hxn⟩
        have hUj := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hU n.unpair.1)
        exact ⟨n.unpair.1, hUj.symm ▸ mem_openSetOfName_iff.mpr ⟨n.unpair.2,
          by simpa [unpairSeq_apply, Nat.pair_unpair] using hn,
          by simpa [unpairSeq_apply, Nat.pair_unpair] using hxn⟩⟩)

/-- Pairwise-disjoint open decomposition `(W_k)` paired with coefficients `c : ℕ → ℕ → ℚ_[p]`
(Remark 7, L2720–2721). -/
abbrev DisjointSubCoverPOUInput {X : Type*} [TopologicalSpace X] (p : ℕ) [Fact p.Prime] : Type _ :=
  {Wc : (ℕ → OpenSets X) × (ℕ → ℕ → ℚ_[p]) // Pairwise fun k₁ k₂ ↦ Disjoint (Wc.1 k₁).1 (Wc.1 k₂).1}

/-- Representation on `DisjointSubCoverPOUInput`. -/
noncomputable def disjointSubCoverPOURep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] : Representation (DisjointSubCoverPOUInput (X := X) p) :=
  ((openSetRep M.stdBallNum).seqRep.prod (padicRep p).seqRep.seqRep).subtype _

/-- Membership characterization for `disjointSubCoverPOURep`. -/
@[simp] theorem mem_disjointSubCoverPOURep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {w : ℕ → ℕ}
    {Wc : DisjointSubCoverPOUInput (X := X) p} :
    Wc ∈ disjointSubCoverPOURep M p w ↔ Wc.1.1 ∈ (openSetRep M.stdBallNum).seqRep (evenSubseq w) ∧
      Wc.1.2 ∈ (padicRep p).seqRep.seqRep (oddSubseq w) := by
  rw [disjointSubCoverPOURep, Representation.mem_subtype_iff, Representation.mem_prod_iff]

/-- Sequence of locally constant maps `f_i` taking constant value `c i k` on `(W.1 k).1`. -/
noncomputable def pairwiseDisjointSubCoverPOU {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime]
    (W : {W : ℕ → OpenSets X // Pairwise fun k₁ k₂ ↦ Disjoint (W k₁).1 (W k₂).1})
    (c : ℕ → ℕ → ℚ_[p]) (i : ℕ) : RelCont M.cauchyRep (padicRep p) IsOpen :=
  piecewiseConstRel M p ⟨(W.1, c i), W.2⟩

/-- Locally constant `p`-adic POU theorem (Remark 7, L2720–2721): a pairwise-disjoint refinement
`(W_k)`
covering `⋃ j, (V j).1` with subordinate norm-`≤ 1` coefficients summing to `1` on each
nonempty piece induces an `IsNonarchimedeanPOU`. -/
theorem isNonarchimedeanPOU_pairwiseDisjointSubCoverPOU {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] (V : ℕ → OpenSets X)
    (W : {W : ℕ → OpenSets X // Pairwise fun k₁ k₂ ↦ Disjoint (W k₁).1 (W k₂).1})
    (c : ℕ → ℕ → ℚ_[p]) (hUnion : (⋃ k : ℕ, (W.1 k).1) = ⋃ j : ℕ, (V j).1)
    (hSupp : ∀ i k : ℕ, c i k ≠ 0 → (W.1 k).1 ⊆ (V i).1) (hNorm : ∀ i k : ℕ, ‖c i k‖ ≤ 1)
    (hSum : ∀ k : ℕ, (W.1 k).1.Nonempty → ∀ S : Finset ℕ,
      (∀ i : ℕ, (W.1 k).1 ⊆ (V i).1 → i ∈ S) → (∑ i ∈ S, c i k) = 1) :
    IsNonarchimedeanPOU M p V (pairwiseDisjointSubCoverPOU M p W c) := by
  refine ⟨fun _ ↦ hUnion, fun i x hx hne ↦ ?_, fun i x hx ↦ ?_, fun x hx S hS ↦ ?_⟩
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ k, (W.1 k).1 from hx)
    exact hSupp i k ((piecewiseConstMap_get_eq W.2 (c i) hx hxk) ▸ hne) hxk
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ k, (W.1 k).1 from hx)
    rw [show ((pairwiseDisjointSubCoverPOU M p W c i).1 x).get hx = c i k from
      piecewiseConstMap_get_eq W.2 (c i) hx hxk]; exact hNorm i k
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hUnion ▸ hx)
    have hcongr : ∀ i ∈ S, ((pairwiseDisjointSubCoverPOU M p W c i).1 x).get
        (by change x ∈ (piecewiseConstMap W.1 (c i)).Dom; rw [piecewiseConstMap_dom, hUnion]
            exact hx) = c i k := fun i _ ↦ piecewiseConstMap_get_eq W.2 (c i) _ hxk
    rw [Finset.sum_congr rfl hcongr]; exact hSum k ⟨x, hxk⟩ S fun i hiV ↦ hS i (hiV hxk)

private def seqLiftIdx (i t : ℕ) : ℕ :=
  bif t.bodd then 2 * Nat.pair i t.div2 + 1 else 2 * t.div2

private lemma computable_seqLiftIdx : Computable₂ seqLiftIdx :=
  Computable₂.mk <| (Computable.cond (Computable.nat_bodd.comp Computable.snd)
    (comp_add (comp_mul (Computable.const 2) (comp_npair Computable.fst
      (Computable.nat_div2.comp Computable.snd))) (Computable.const 1))
    (comp_mul (Computable.const 2) (Computable.nat_div2.comp Computable.snd))).of_eq fun _ ↦ rfl

private def availLen (n i : ℕ) : ℕ :=
  boundedMinBool (fun p t ↦ decide (p.2 ≤ seqLiftIdx p.1 t)) (i, n) n

private lemma computable_availLen : Computable₂ availLen :=
  Computable₂.mk <| ((computable_boundedMinBool (comp_le (Computable.snd.comp Computable.fst)
    (computable_seqLiftIdx.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂).comp
      (Computable.snd.pair Computable.fst) Computable.fst).of_eq fun _ ↦ rfl

private lemma availLen_le (n i : ℕ) : availLen n i ≤ n := by
  rw [availLen, boundedMinBool_def]; exact Nat.boundedMinZero_le _ _

private lemma seqLiftIdx_lt_of_lt_availLen {n i t : ℕ} (ht : t < availLen n i) :
    seqLiftIdx i t < n := by
  by_contra! hle
  have hlt : availLen n i < n := boundedMinBool_lt_iff.mpr
    ⟨t, lt_of_lt_of_le ht (availLen_le n i), decide_eq_true hle⟩
  exact absurd ((boundedMinBool_spec hlt).2 t ht) (by simp [hle])

private lemma availLen_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i : ℕ) : availLen n₁ i ≤ availLen n₂ i := by
  by_contra! hlt
  have hspec := (boundedMinBool_spec (lt_of_lt_of_le hlt ((availLen_le n₁ i).trans hn))).1
  exact absurd (seqLiftIdx_lt_of_lt_availLen hlt) (not_lt.mpr (hn.trans (of_decide_eq_true hspec)))

private lemma exists_le_availLen (N i : ℕ) : ∃ n : ℕ, N ≤ availLen n i := by
  let n := max N (maxRange N (seqLiftIdx i) + 1); refine ⟨n, ?_⟩; by_contra! hlt
  have hspec := (boundedMinBool_spec (lt_of_lt_of_le hlt (le_max_left _ _))).1
  have h1 : seqLiftIdx i (availLen n i) ≤ maxRange N (seqLiftIdx i) := le_maxRange _ hlt
  have h2 : n ≤ seqLiftIdx i (availLen n i) := of_decide_eq_true hspec
  omega

private def seqLiftList (wPref : List ℕ) (i : ℕ) : List ℕ :=
  (List.range (availLen wPref.length i)).map fun t ↦ wPref.getD (seqLiftIdx i t) 0

private lemma computable_seqLiftList : Computable₂ seqLiftList :=
  Computable₂.mk <| (Computable.list_map (Primrec.list_range.to_comp.comp
    (computable_availLen.comp (Computable.list_length.comp Computable.fst) Computable.snd))
    (comp_getD 0 (Computable.fst.comp Computable.fst) (computable_seqLiftIdx.comp
      (Computable.snd.comp Computable.fst) Computable.snd)).to₂).of_eq fun _ ↦ rfl

private lemma seqLiftList_prefix {u v : List ℕ} (huv : u <+: v) (i : ℕ) :
    seqLiftList u i <+: seqLiftList v i := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [seqLiftList, availLen_mono huv.length_le i]) fun t ht _ ↦ ?_
  simp only [seqLiftList, List.length_map, List.length_range] at ht
  simp only [seqLiftList, List.getElem_take, List.getElem_map, List.getElem_range]
  exact (getD_prefixWord_of_lt_le huv (seqLiftIdx_lt_of_lt_availLen ht)).symm

private lemma seqLiftList_prefixWord (w : ℕ → ℕ) (n i : ℕ) :
    seqLiftList (prefixWord w n) i = prefixWord (fun t ↦ w (seqLiftIdx i t)) (availLen n i) := by
  refine List.ext_getElem (by simp [seqLiftList, length_prefixWord]) fun t ht _ ↦ ?_
  simp only [seqLiftList, List.length_map, List.length_range, length_prefixWord] at ht
  simp only [seqLiftList, List.getElem_map, List.getElem_range, getElem_prefixWord]
  exact getD_prefixWord w (seqLiftIdx_lt_of_lt_availLen ht) 0

private lemma seqLiftIdx_eq_interleaveSeq (w : ℕ → ℕ) (i : ℕ) :
    (fun t ↦ w (seqLiftIdx i t)) = interleaveSeq (evenSubseq w) (unpairSeq (oddSubseq w) i) := by
  funext t; rw [← pairStream_eq_interleaveSeq, pairStream_apply]
  dsimp only [seqLiftIdx]; simp only [evenSubseq_apply, oddSubseq_apply, unpairSeq_apply]
  cases t.bodd <;> rfl

/-- Uniform computability of constructing the locally constant `p`-adic POU
`pairwiseDisjointSubCoverPOU` (Remark 7, L2720–2721). -/
theorem isComputableMap_pairwiseDisjointSubCoverPOU {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    IsComputableMap (disjointSubCoverPOURep M p)
      (relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum)).seqRep
      (fun Wc : DisjointSubCoverPOUInput (X := X) p ↦
        pairwiseDisjointSubCoverPOU M p ⟨Wc.1.1, Wc.2⟩ Wc.1.2 :
        DisjointSubCoverPOUInput (X := X) p →. (ℕ → RelCont M.cauchyRep (padicRep p) IsOpen)) := by
  obtain ⟨G, hG_comp, hG_real⟩ := isComputableMap_iff.mp (isComputableMap_piecewiseConstRel M p)
  obtain ⟨φS, hφS_comp, hφS_mono, rfl⟩ := isType2Computable_iff.mp hG_comp
  let step : List ℕ → ℕ → Option ℕ := fun wPref k ↦
    (φS (seqLiftList wPref k.unpair.1))[k.unpair.2]?
  have hstep_comp : Computable₂ step := Computable₂.mk <| (Primrec.list_getElem?.to_comp.comp
    (hφS_comp.comp (computable_seqLiftList.comp Computable.fst
      (computable_unpair1.comp Computable.snd)))
    (computable_unpair2.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    exact hφS_mono.getElem?_eq_some (seqLiftList_prefix huv k.unpair.1) hb
  have hF_comp : IsType2Computable (evalWordMachine (wordMachineOfStep step)) :=
    IsType2Computable.of_step hstep_comp hstep_cons fun _ _ ↦
      hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff
  refine isComputableMap_iff.mpr ⟨_, hF_comp, isRealizer_lift_iff.mpr fun w Wc hWc ↦ ?_⟩
  obtain ⟨hW, hc⟩ := mem_disjointSubCoverPOURep_iff.mp hWc
  have hEach : ∀ i : ℕ, ∃ qi ∈ evalWordMachine φS (fun t ↦ w (seqLiftIdx i t)),
      pairwiseDisjointSubCoverPOU M p ⟨Wc.1.1, Wc.2⟩ Wc.1.2 i ∈
        relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum) qi := fun i ↦ by
    have hwi : (⟨(Wc.1.1, Wc.1.2 i), Wc.2⟩ : DisjointOpenConstInput (X := X) p) ∈
        disjointOpenConstRep M p (fun t ↦ w (seqLiftIdx i t)) := by
      rw [seqLiftIdx_eq_interleaveSeq, mem_disjointOpenConstRep_iff, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq]; exact ⟨hW, Representation.mem_seqRep_iff.mp hc i⟩
    simpa [pairwiseDisjointSubCoverPOU] using isRealizer_lift_iff.mp hG_real hwi
  obtain ⟨qi, hqi⟩ := Classical.axiomOfChoice hEach
  refine ⟨pairSeq qi, ?_, Representation.mem_seqRep_iff.mpr fun i ↦ by
      simpa [unpairSeq_pairSeq] using (hqi i).2⟩
  rw [hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff]; intro k
  obtain ⟨N, hN⟩ := hφS_mono.mem_evalWordMachine_iff_exists_getElem?.mp
    (hqi k.unpair.1).1 k.unpair.2
  obtain ⟨n, hn⟩ := exists_le_availLen N k.unpair.1
  refine ⟨n, ?_⟩; dsimp only [step]
  rw [seqLiftList_prefixWord, hφS_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr hn) hN,
    pairSeq_apply]

end LocallyConstantPOU

end Papers.arxiv_1801_10280

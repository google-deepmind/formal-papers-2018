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

public import Papers.arxiv_1801_10280.DugundjiConstruction
public import PaperLib.Topology.Dimension.ZeroDimensional
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.LocallyConstant.Basic

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.PreimageOps
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dugundji Closed-Set Representations and Section 7 Lower-Semicomputability
Formalizes `δ_4 = δ_Dugundji`, Proposition 3, nowhere-dense real closed sets (Sec. 3),
and Sec. 7 lower-semicomputability for indicators, step functions, and finite Borel measures
(`arXiv:1801.10280v5`), under standard Lean axioms (`short5crev2.tex` L1108–1112,
L1789–1821, L3070–3099, L3115–3135).
-/

public section
open scoped Topology ENNReal
open Weihrauch Computability TopologicalSpace MeasureTheory
namespace Papers.arxiv_1801_10280
private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b
private lemma c1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.1 := Computable.fst
private lemma c2 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.2 := Computable.snd
private lemma cU1 : Computable fun n : ℕ ↦ n.unpair.1 := computable_unpair1
private lemma cU2 : Computable fun n : ℕ ↦ n.unpair.2 := computable_unpair2
private lemma cMA {α : Type*} [Primcodable α] (a b : ℕ) {f : α → ℕ} (hf : Computable f) :
    Computable fun x ↦ a * f x + b := comp_add (comp_mul (cK a) hf) (cK b)
private lemma isType2Computable_affineShift (a b c : ℕ) :
    IsType2Computable (fun w : ℕ → ℕ ↦ Part.some fun j ↦ w (a * j + b) + c) :=
  isType2Computable_of_fixed_req (req := fun j ↦ a * j + b + 1)
    (out := fun u j ↦ u.getD (a * j + b) 0 + c) (comp_add (cMA a b Computable.id) (cK 1))
    (comp_add (comp_getD 0 c1 (cMA a b c2)) (cK c)).to₂
    (fun _ _ _ h _ ↦ congrArg (· + c) (getD_prefixWord_of_lt_le h (by omega)))
    (fun p _ ↦ congrArg (· + c) (getD_prefixWord p (by omega) 0))
private lemma isType2Continuous_of_req {G : (ℕ → ℕ) → ℕ → ℕ} (req : ℕ → ℕ)
    (hreq : ∀ p p' j, (∀ i < req j, p' i = p i) → G p' j = G p j) :
    IsType2Continuous (fun p ↦ Part.some (G p)) :=
  isType2Continuous_lift_iff_continuous.mpr (continuous_pi fun j ↦ continuous_iff_continuousAt.mpr
    fun p ↦ tendsto_const_nhds.congr' (Filter.Eventually.mono ((PiNat.isOpen_cylinder _ p
      (req j)).mem_nhds (PiNat.self_mem_cylinder p _)) fun _ hp' ↦ (hreq p _ j hp').symm))

/-! ### `δ_4 = δ_Dugundji`, Proposition 3, and nowhere-dense sets -/
/-- Representation `δ_4 = δ_Dugundji` of `{A : ClosedSets X // A.1.Nonempty}` (L1108–1110). -/
noncomputable def ComputableMetricSpace.dugundjiClosedRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation {A : ClosedSets X // A.1.Nonempty} where
  toPFun w := (M.dugundjiSysRep w).map dugundjiProj
  surjective A := let ⟨D, hDA, _⟩ :=
    exists_dugundjiSystem_subset_of_dense M A.1.2 A.2 Set.Subset.rfl subset_closure
    let ⟨w, hw⟩ := M.dugundjiSysRep.exists_mem D
    ⟨w, Subtype.ext (Subtype.ext hDA) ▸ Part.mem_map dugundjiProj hw⟩
/-- Definitional equality for `M.dugundjiClosedRep`. -/
theorem ComputableMetricSpace.dugundjiClosedRep_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (w : ℕ → ℕ) :
    M.dugundjiClosedRep w = (M.dugundjiSysRep w).map dugundjiProj := by rfl
/-- Membership characterization for `M.dugundjiClosedRep` (`δ_4`). -/
@[simp] theorem ComputableMetricSpace.mem_dugundjiClosedRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {A : {A : ClosedSets X // A.1.Nonempty}} :
    A ∈ M.dugundjiClosedRep w ↔ ∃ D : DugundjiSys X,
      D ∈ M.dugundjiSysRep w ∧ dugundjiProj D = A := by
  rw [M.dugundjiClosedRep_def]; exact Part.mem_map_iff dugundjiProj
/-- Inverse projection problem `π⁻¹ : A(X) \ {∅} ⇉ D(X)` (Section 3, L1789–1791). -/
noncomputable def dugundjiProjInvProblem {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Problem {A : ClosedSets X // A.1.Nonempty} (DugundjiSys X) :=
  ⟨M.dugundjiClosedRep, M.dugundjiSysRep, ⟨fun A ↦ {D : DugundjiSys X | dugundjiProj D = A}⟩⟩
/-- Definitional equality for `dugundjiProjInvProblem`. -/
theorem dugundjiProjInvProblem_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    dugundjiProjInvProblem M = ⟨M.dugundjiClosedRep, M.dugundjiSysRep,
      ⟨fun A ↦ {D : DugundjiSys X | dugundjiProj D = A}⟩⟩ := by rfl
/-- `π⁻¹ : A(X) \ {∅} ⇉ D(X)` is `(δ_4, δ_3)`-computable by definition (L1790–1791). -/
theorem isComputableProblem_dugundjiProjInv {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsComputableProblem (dugundjiProjInvProblem M) :=
  isComputableProblem_iff.mpr ⟨PFun.id _, IsType2Computable.id, Problem.isPartialRealizer_iff.mpr
    fun w _ hw _ ↦ let ⟨D, hDw, hDA⟩ := M.mem_dugundjiClosedRep_iff.mp hw
      ⟨w, Part.mem_some w, D, hDw, hDA⟩⟩
/-- Proper nonempty closed subsets `A' = A(X) \ {∅, X}` (Section 3, L1111–1112 & L1798). -/
abbrev ProperClosed (X : Type*) [TopologicalSpace X] :=
  {A : ClosedSets X // A.1.Nonempty ∧ A.1 ≠ Set.univ}
/-- Direct bridge on `ProperClosed X` from `rangeDistRep` into `dugundjiClosedRep`. -/
theorem isComputableMap_properClosed_rangeDist_to_dugundjiClosed {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsComputableMap
      (M.rangeDistRep.subtype fun A : ClosedSets X ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ)
      M.dugundjiClosedRep ((fun A : ProperClosed X ↦ (⟨A.1, A.2.1⟩ :
        {A : ClosedSets X // A.1.Nonempty})) : ProperClosed X →. _) := by
  obtain ⟨F, hFc, hFr⟩ := isComputableProblem_iff.mp (isComputableProblem_dugundjiSystemOneOp M)
  refine isComputableMap_iff.mpr ⟨F, hFc, isRealizer_lift_iff.mpr fun w A hw ↦ ?_⟩
  rw [Representation.mem_subtype_iff] at hw
  obtain ⟨wD, hwD, D, hDr, hpr⟩ := Problem.isPartialRealizer_iff.mp hFr
    (by rwa [dugundjiSystemOneOp_ρX, Representation.mem_subtype_iff])
    (Problem.dom_eq _ ▸ (dugundjiSystemOneOp_dom M).symm ▸ Set.mem_univ A)
  exact ⟨wD, hwD, M.mem_dugundjiClosedRep_iff.mpr ⟨D, dugundjiSystemOneOp_ρY M ▸ hDr,
    Subtype.ext (mem_dugundjiSystemOneOp_iff.mp hpr)⟩⟩
/-- Proposition 3, part 1 (L1799–1805): `δ_range ⊓ δ_dist^> ≤ δ_4` on `A'`. -/
theorem repLe_rangeDistRep_dugundjiClosedRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    RepLe ((M.rangeDistRep.subtype fun A : ClosedSets X ↦ A.1.Nonempty).subtype
        fun A ↦ A.1.1 ≠ Set.univ) (M.dugundjiClosedRep.subtype fun A ↦ A.1.1 ≠ Set.univ) :=
  let ⟨F, hFc, hFr⟩ := isComputableMap_iff.mp
    (isComputableMap_properClosed_rangeDist_to_dugundjiClosed M)
  repLe_iff_exists_realizer.mpr ⟨F, hFc, fun _ A hw ↦ by
    rw [Representation.mem_subtype_iff, Representation.mem_subtype_iff] at hw
    obtain ⟨wD, hwD, hAD⟩ := isRealizer_lift_iff.mp hFr
      (x := (⟨A.1.1, A.1.2, A.2⟩ : ProperClosed X)) (Representation.mem_subtype_iff.mpr hw)
    exact ⟨wD, hwD, Representation.mem_subtype_iff.mpr hAD⟩⟩
/-- Proposition 3, part 2 (L1799–1811): `δ_4 ≤ δ_8` on nonempty closed sets. -/
theorem repLe_dugundjiClosedRep_boundaryRangeRep_all {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : RepLe M.dugundjiClosedRep M.boundaryRangeRep := by
  let f1 (w : ℕ → ℕ) (j : ℕ) := w (2 * j + 1) + 1; let f2 (w : ℕ → ℕ) (j : ℕ) := w (8 * j + 2)
  refine repLe_iff_exists_realizer.mpr ⟨_, isType2Computable_interleave
    (isType2Computable_affineShift 2 1 1) (isType2Computable_affineShift 8 2 0), fun w A hw ↦ ?_⟩
  obtain ⟨D, hDw, rfl⟩ := M.mem_dugundjiClosedRep_iff.mp hw
  obtain ⟨hV, hy⟩ := M.mem_dugundjiSysRep_iff.mp hDw
  obtain ⟨-, hVeq, -⟩ := mem_lfRep2_iff.mp hV; rw [Representation.mem_seqRep_iff] at hy
  have hdec i : decStream (unpairSeq (f1 w) i) = unpairSeq (oddSubseq w) i := funext fun k ↦ by
    rw [decStream_apply, unpairSeq_apply, unpairSeq_apply, oddSubseq_apply]; rfl
  refine ⟨interleaveSeq (f1 w) (f2 w), Part.mem_some _, M.mem_boundaryRangeRep_iff.mpr ⟨?_, ?_⟩⟩
  · refine ⟨⟨closure (Set.range D.1.2), isClosed_closure⟩, ?_,
      (dugundjiProj D).1.2.closure_subset_iff.mpr fun _ ⟨i, h⟩ ↦
        h ▸ dugundjiProj_val_val D ▸ D.2.mem_A i, ?_⟩
    · simpa [dugundjiProj_val_val] using
        frontier_subset_closure_range_of_isDugundjiSystem one_pos D.2.isClosed_A D.2
    rw [M.mem_rangeRep_iff, M.isRangeName_def, evenSubseq_interleaveSeq]
    refine ⟨isClosed_closure, Or.inr ⟨⟨D.1.2 0, subset_closure ⟨0, rfl⟩⟩, fun i ↦
      ⟨fun _ ↦ Nat.le_add_left 1 _, D.1.2 i, subset_closure ⟨i, rfl⟩, hdec i ▸ hy i⟩, ?_⟩⟩
    intro _ hx U hU hxU; obtain ⟨_, hzU, ⟨i, rfl⟩⟩ := mem_closure_iff.mp hx U hU hxU
    exact ⟨i, D.1.2 i, subset_closure ⟨i, rfl⟩, hdec i ▸ hy i, hzU⟩
  · have hf2eq : f2 w = evenSubseq (oddSubseq (evenSubseq w)) := funext fun j ↦ by
      simp only [f2, evenSubseq_apply, oddSubseq_apply]; exact congrArg w (by ring)
    rw [mem_closedSetRep_iff, oddSubseq_interleaveSeq, dugundjiProj_val_val, hf2eq,
      openSetOfName_def]; congr 1; rw [hVeq]; exact congrArg Set.iUnion (funext fun i ↦ by
        cases evenSubseq (oddSubseq (evenSubseq w)) i <;> simp only [BasisNumbering.shift_zero,
          shiftNum_zero, BasisNumbering.shift_succ, shiftNum_succ])
/-- Proposition 3, part 2 on `A'` (L1799–1811): `δ_4|_{A'} ≤ δ_8|_{A'}`. -/
theorem repLe_dugundjiClosedRep_boundaryRangeRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    RepLe (M.dugundjiClosedRep.subtype fun A ↦ A.1.1 ≠ Set.univ)
      (M.boundaryRangeRep.subtype fun A ↦ A.1.1 ≠ Set.univ) :=
  let ⟨F, hFc, hFr⟩ := repLe_iff_exists_realizer.mp
    (repLe_dugundjiClosedRep_boundaryRangeRep_all M)
  repLe_iff_exists_realizer.mpr ⟨F, hFc, fun _ _ hw ↦
    let ⟨q, hq, hAq⟩ := hFr (Representation.mem_subtype_iff.mp hw)
    ⟨q, hq, Representation.mem_subtype_iff.mpr hAq⟩⟩

/-! ### Nowhere-dense closed sets and real closed zero-dimensionality (L1813–1821) -/
/-- A closed set `A` equals its frontier iff its interior is empty (L1814). -/
theorem frontier_eq_self_iff_interior_eq_empty {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) : frontier A = A ↔ interior A = ∅ := by
  rw [frontier, hA.closure_eq]; exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    (h.symm ▸ interior_subset hx).2 hx, fun h ↦ by rw [h, Set.sdiff_empty]⟩
/-- On `N \ {∅}`, `δ_8` is computably equivalent to `δ_range ⊓ δ_{Π⁰₁}` (L1813–1817). -/
theorem computablyEquiv_boundaryRangeRep_nowhereDense {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    (M.boundaryRangeRep.subtype fun A ↦ interior A.1.1 = ∅).ComputablyEquiv
      (((repInf M.rangeRep (closedSetRep M.stdBallNum)).subtype
        fun A : ClosedSets X ↦ A.1.Nonempty).subtype fun A ↦ interior A.1.1 = ∅) := by
  rw [Representation.computablyEquiv_iff]
  refine ⟨isComputableMap_iff.mpr ⟨PFun.id _, IsType2Computable.id, isRealizer_lift_iff.mpr
    fun w A hw ↦ ?_⟩, isComputableMap_iff.mpr ⟨PFun.id _, IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w A hw ↦ ?_⟩⟩
  · rw [Representation.mem_subtype_iff, M.mem_boundaryRangeRep_iff] at hw
    obtain ⟨⟨B, hfr, hBA, hBr⟩, hAc⟩ := hw
    have hBA_eq : B = A.1.1 := Subtype.ext (Set.Subset.antisymm hBA
      (((frontier_eq_self_iff_interior_eq_empty A.1.1.2).mpr A.2) ▸ hfr))
    exact ⟨w, Part.mem_some w, by rw [Representation.mem_subtype_iff,
      Representation.mem_subtype_iff, mem_repInf_iff]; exact ⟨hBA_eq ▸ hBr, hAc⟩⟩
  · rw [Representation.mem_subtype_iff, Representation.mem_subtype_iff, mem_repInf_iff] at hw
    exact ⟨w, Part.mem_some w, Representation.mem_subtype_iff.mpr (M.mem_boundaryRangeRep_iff.mpr
      ⟨⟨A.1.1, A.1.1.2.frontier_subset, Set.Subset.rfl, hw.1⟩, hw.2⟩)⟩
/-- For closed `A ⊆ ℝ`, nowhere-denseness, total disconnectedness, & zero-dim agree (L1819–1821). -/
theorem closed_real_nowhereDense_tfae {A : Set ℝ} (hA : IsClosed A) :
    List.TFAE [interior A = ∅, TotallyDisconnectedSpace A, ZeroDimensionalSpace A] := by
  tfae_have 1 → 2 := fun hint ↦ ⟨fun s _ hs x hx y hy ↦ by_contra fun hne ↦ hne (Subtype.ext
    ((isTotallyDisconnected_iff_lt.mpr fun a _ b _ hab ↦ by_contra fun hsub ↦ by
      push Not at hsub; exact (hint ▸ interior_maximal (fun z hz ↦ by_contra fun hzA ↦
        hsub z hzA hz) isOpen_Ioo ⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ (∅ : Set ℝ))) _
      (Subtype.coe_image_subset A s) (hs.image _ continuous_subtype_val.continuousOn)
      (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)))⟩
  tfae_have 2 → 3 := fun _ ↦ have : LocallyCompactSpace A := hA.locallyCompactSpace
    (zeroDimensionalSpace_iff_totallyDisconnectedSpace (X := A)).mpr inferInstance
  tfae_have 3 → 1 := fun _ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hpre : IsPreconnected (Subtype.val ⁻¹' Metric.ball x r : Set A) := by
      rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        Set.image_preimage_eq_iff.mpr fun z hz ↦ ⟨⟨z, hball hz⟩, rfl⟩]
      exact (convex_ball x r).isPreconnected
    have hx2 : x + r / 2 ∈ Metric.ball x r := by simp [Metric.mem_ball, abs_of_pos hr]; linarith
    linarith [hr, congrArg Subtype.val ((inferInstance : TotallyDisconnectedSpace
      A).isTotallyDisconnected_univ _ (Set.subset_univ _) hpre (Metric.mem_ball_self hr :
      (⟨x, hball (Metric.mem_ball_self hr)⟩ : A) ∈ _) (hx2 : (⟨x + r / 2, hball hx2⟩ : A) ∈ _))]
  tfae_finish

/-! ### Lower-semicomputable step functions and finite Borel measures (Section 7) -/
private def ratLtBool (a b : ℚ) : Bool := decide (a < b)
private lemma computable₂_ratLtBool : Computable₂ ratLtBool := computable_rat_lt_decide.to₂
private lemma getD_ofFn {α : Type*} (d : α) {n : ℕ} (f : Fin n → α) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by simp [List.getD_eq_getElem?_getD, hi]
private lemma mem_realLowerRep_of_iff {f : ℕ → ℕ} {x : ℝ}
    (h : ∀ n : ℕ, (Denumerable.ofNat ℚ n : ℝ) < x ↔ ∃ i : ℕ, 1 ≤ f i ∧ f i - 1 = n) :
    x ∈ realLowerRep f :=
  mem_realLowerRep_iff.mpr (mem_erealLowerRep_iff.mpr fun n ↦ EReal.coe_lt_coe_iff.trans (h n))
private lemma mem_realLowerRep_nat {f : ℕ → ℕ} {x : ℝ} (hf : x ∈ realLowerRep f) (n : ℕ) :
    (Denumerable.ofNat ℚ n : ℝ) < x ↔ ∃ i : ℕ, 1 ≤ f i ∧ f i - 1 = n :=
  (EReal.coe_lt_coe_iff (x := Denumerable.ofNat ℚ n)).symm.trans
    (mem_erealLowerRep_iff.mp (mem_realLowerRep_iff.mp hf) n)
private lemma mem_realLowerRep_indicator {f : ℕ → ℕ} {x : ℝ} {P : ℕ → Prop} (c : ℕ → Bool)
    (hc : ∀ k, c k = true ↔ P k) (hx01 : x = 0 ∨ x = 1) (hx1 : x = 1 ↔ ∃ k, P k)
    (hf : ∀ j : ℕ, f j = bif ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 0 ||
      (ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 1 && c j.unpair.2) then
      j.unpair.1 + 1 else 0) : x ∈ realLowerRep f := by
  refine mem_realLowerRep_of_iff fun n ↦ ⟨fun hlt ↦ ?_, fun ⟨j, hge, heq⟩ ↦ ?_⟩
  · rcases hx01 with rfl | rfl
    · refine ⟨Nat.pair n 0, ?_, ?_⟩ <;> rw [hf, Nat.unpair_pair, ratLtBool,
        decide_eq_true (Rat.cast_lt_zero.mp hlt)] <;> simp only [Bool.true_or, Bool.cond_true] <;>
        omega
    · obtain ⟨k, hk⟩ := hx1.mp rfl
      refine ⟨Nat.pair n k, ?_, ?_⟩ <;> simp only [hf, Nat.unpair_pair, ratLtBool,
        decide_eq_true (by exact_mod_cast hlt : _ < (1 : ℚ)), (hc k).mpr hk, Bool.and_self,
        Bool.or_true, Bool.cond_true] <;> omega
  · rw [hf j] at hge heq; cases hcond : ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 0 ||
        (ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 1 && c j.unpair.2) <;>
      simp only [hcond, Bool.cond_false, Bool.cond_true] at hge heq
    · omega
    · rw [← (by omega : j.unpair.1 = n)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, ratLtBool, decide_eq_true_eq, hc] at hcond
      exact hcond.elim
        (fun h ↦ (Rat.cast_lt_zero.mpr h).trans_le (hx01.elim (·.ge) fun h ↦ h ▸ zero_le_one))
        fun ⟨h1, hk⟩ ↦ by rw [hx1.mpr ⟨_, hk⟩]; exact_mod_cast h1
/-- Indicator `χ_U` of open `U` is `(δ_X, ρ_<)`-continuous (Sec. 7, L3071–3072). -/
theorem isContinuousMap_indicator_realLowerRep {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) {U : Set X} (hU : IsOpen U) :
    IsContinuousMap (stdUnpaddedRep α) realLowerRep
      (((U.indicator (fun _ ↦ (1 : ℝ)) : X → ℝ)) : X →. ℝ) := by
  classical
  let G (p : ℕ → ℕ) (j : ℕ) := bif ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 0 ||
    (ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 1 && decide (α (p j.unpair.2) ⊆ U)) then
    j.unpair.1 + 1 else 0
  refine isContinuousMap_iff.mpr ⟨fun p ↦ Part.some (G p),
    isType2Continuous_of_req (fun j ↦ j.unpair.2 + 1) fun p p' j hp' ↦ by
      dsimp only [G]; rw [hp' j.unpair.2 (Nat.lt_succ_self _)],
    isRealizer_lift_iff.mpr fun p x hxp ↦ ⟨G p, Part.mem_some _, mem_realLowerRep_indicator
      (fun k ↦ decide (α (p k) ⊆ U)) (fun _ ↦ decide_eq_true_iff)
      (by by_cases hx : x ∈ U <;> simp [hx]) ?_ fun _ ↦ rfl⟩⟩
  rw [mem_stdUnpaddedRep_iff] at hxp; by_cases hx : x ∈ U
  · obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := α.isTopologicalBasis_range.exists_subset_of_mem_open hx hU
    simpa [Set.indicator_of_mem hx] using ((hxp a).mp hxa).imp fun _ hk ↦ hk ▸ haU
  · simp only [Set.indicator_of_notMem hx, zero_ne_one, false_iff, not_exists]
    exact fun k hk ↦ hx (hk ((hxp _).mpr ⟨k, rfl⟩))
private def indStep (u : List ℕ) (j : ℕ) : ℕ :=
  bif ratLtBool (Denumerable.ofNat ℚ j.unpair.1) 0 || (ratLtBool (Denumerable.ofNat ℚ j.unpair.1)
    1 && decide (u.getD (2 * j.unpair.2 + 1) 0 = u.getD 0 0)) then j.unpair.1 + 1 else 0
private lemma computable₂_indStep : Computable₂ indStep :=
  have hn := cU1.comp (c2 (α := List ℕ) (β := ℕ)); have hq := (Computable.ofNat ℚ).comp hn
  (Computable.cond (comp_or (computable₂_ratLtBool.comp hq (cK (0 : ℚ))) (comp_and
    (computable₂_ratLtBool.comp hq (cK (1 : ℚ))) (comp_eq (comp_getD 0 c1 (cMA 2 1
    (cU2.comp c2))) (comp_getD 0 c1 (cK 0))))) (Computable.succ.comp hn) (cK 0)).to₂
/-- Uniform indicator `(i, x) ↦ χ_{α i} x` is `(natRep × δ_X, ρ_<)`-computable (L3072–3073). -/
theorem isComputableMap_indicator_basis_realLowerRep {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) : IsComputableMap (Representation.natRep.prod (stdUnpaddedRep α))
      realLowerRep (((fun ix : ℕ × X ↦ (α ix.1).indicator (fun _ ↦ (1 : ℝ)) ix.2) :
        ℕ × X → ℝ) : ℕ × X →. ℝ) := by
  let F (w : ℕ → ℕ) (j : ℕ) := indStep (prefixWord w (2 * j.unpair.2 + 2)) j
  refine isComputableMap_iff.mpr ⟨fun w ↦ Part.some (F w), isType2Computable_of_prefixRead
    (cMA 2 2 cU2) computable₂_indStep (fun _ _ ↦ rfl), isRealizer_lift_iff.mpr fun w ix hwx ↦ ?_⟩
  obtain ⟨hi, hx⟩ := Representation.mem_prod_iff.mp hwx
  rw [Representation.mem_natRep_iff, evenSubseq_apply, Nat.mul_zero] at hi
  rw [mem_stdUnpaddedRep_iff] at hx
  refine ⟨F w, Part.mem_some _, mem_realLowerRep_indicator (fun k ↦ decide (oddSubseq w k = ix.1))
    (fun _ ↦ decide_eq_true_iff) (by by_cases hmem : ix.2 ∈ α ix.1 <;> simp [hmem]) ?_ fun j ↦
    (by dsimp only [F, indStep]; rw [getD_prefixWord _ (by omega) 0, getD_prefixWord _ (by omega)
      0, ← hi, oddSubseq_apply])⟩
  by_cases hmem : ix.2 ∈ α ix.1
  · simpa [Set.indicator_of_mem hmem] using (hx ix.1).mp hmem
  · simp only [Set.indicator_of_notMem hmem, zero_ne_one, false_iff, not_exists]
    exact fun k hk ↦ hmem ((hx ix.1).mpr ⟨k, hk⟩)
/-- Canonical value extracted from a `realLowerRep` stream (defaulting to `0` off-domain). -/
noncomputable def lowerRealVal (q : ℕ → ℕ) : ℝ := by
  classical exact if h : (realLowerRep q).Dom then (realLowerRep q).get h else 0
/-- Definitional equality for `lowerRealVal`. -/
theorem lowerRealVal_def (q : ℕ → ℕ) : lowerRealVal q =
    by classical exact if h : (realLowerRep q).Dom then (realLowerRep q).get h else 0 := by rfl
/-- If `c ∈ realLowerRep q`, then `lowerRealVal q = c`. -/
theorem lowerRealVal_eq_of_mem {q : ℕ → ℕ} {c : ℝ} (hc : c ∈ realLowerRep q) :
    lowerRealVal q = c := by
  have hd := Part.dom_iff_mem.mpr ⟨c, hc⟩; simp only [lowerRealVal, hd, ↓reduceDIte]
  exact Part.mem_unique (Part.get_mem hd) hc
/-- Domain condition for `stepFnOp` (Sec. 7, L3083): `ps i ∈ realLowerRep⁻¹ [0, ∞)` (`i < N`). -/
def stepFnDom (N : ℕ) (ps : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < N, ∃ c : ℝ, 0 ≤ c ∧ c ∈ realLowerRep (ps i)
/-- Definitional equality for `stepFnDom`. -/
theorem stepFnDom_def (N : ℕ) (ps : ℕ → ℕ → ℕ) :
    stepFnDom N ps = ∀ i < N, ∃ c : ℝ, 0 ≤ c ∧ c ∈ realLowerRep (ps i) := by rfl
/-- Total step function `∑ i < N, c_i χ_{α'(p_i)}(x)` (Section 7, L3080–3081). -/
noncomputable def stepFnFun {X : Type*} (α : ℕ → Set X) (N : ℕ) (p : ℕ → ℕ)
    (ps : ℕ → ℕ → ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range N, (shiftNum α (p i)).indicator (fun _ ↦ lowerRealVal (ps i)) x
/-- Definitional equality for `stepFnFun`. -/
theorem stepFnFun_def {X : Type*} (α : ℕ → Set X) (N : ℕ) (p : ℕ → ℕ) (ps : ℕ → ℕ → ℕ) :
    stepFnFun α N p ps = fun x ↦ ∑ i ∈ Finset.range N,
      (shiftNum α (p i)).indicator (fun _ ↦ lowerRealVal (ps i)) x := by rfl
private def ratSumPrefix (N : ℕ) (t : List ℕ) : ℚ :=
  Nat.rec (0 : ℚ) (fun i acc ↦ acc + Denumerable.ofNat ℚ (t.getD i 0).unpair.1) N
private lemma ratSumPrefix_cast (N : ℕ) (t : List ℕ) : (ratSumPrefix N t : ℝ) =
    ∑ i ∈ Finset.range N, (Denumerable.ofNat ℚ (t.getD i 0).unpair.1 : ℝ) := by
  induction N with | zero => simp [ratSumPrefix] | succ N ih =>
    dsimp only [ratSumPrefix] at ih ⊢; rw [Finset.sum_range_succ, Rat.cast_add, ih]
private lemma computable₂_ratSumPrefix : Computable₂ ratSumPrefix :=
  have hq := (Computable.ofNat ℚ).comp (cU1.comp (comp_getD 0 (c2.comp
    (c1 : Computable fun p : (ℕ × List ℕ) × (ℕ × ℚ) ↦ p.1)) (c1.comp c2)))
  (Computable.nat_rec c1 (cK (0 : ℚ))
    (Computability.computable_rat_add.comp (c2.comp c2) hq).to₂).to₂
private def stepItemBool (p : ℕ → ℕ) (ps : ℕ → ℕ → ℕ) (r : ℕ → ℕ) (t : List ℕ) (i : ℕ) : Bool :=
  let c := t.getD i 0
  ratLtBool (Denumerable.ofNat ℚ c.unpair.1) 0 || (decide (1 ≤ p i) &&
    decide (r c.unpair.2.unpair.1 = p i - 1) && decide (1 ≤ ps i c.unpair.2.unpair.2) &&
    decide (ps i c.unpair.2.unpair.2 - 1 = c.unpair.1))
private lemma stepItemBool_eq_true {p : ℕ → ℕ} {ps : ℕ → ℕ → ℕ} {r : ℕ → ℕ} {t : List ℕ} {i : ℕ} :
    stepItemBool p ps r t i = true ↔ let c := t.getD i 0; Denumerable.ofNat ℚ c.unpair.1 < 0 ∨
      (1 ≤ p i ∧ r c.unpair.2.unpair.1 = p i - 1 ∧ 1 ≤ ps i c.unpair.2.unpair.2 ∧
        ps i c.unpair.2.unpair.2 - 1 = c.unpair.1) := by
  simp only [stepItemBool, ratLtBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]
private lemma stepFn_lt_iff {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} {N : ℕ} {p : ℕ → ℕ} {ps : ℕ → ℕ → ℕ} {r : ℕ → ℕ} {x : X}
    (hdom : stepFnDom N ps) (hxr : x ∈ stdUnpaddedRep α r) (q : ℚ) : (q : ℝ) <
      stepFnFun α N p ps x ↔ ∃ t : List ℕ, q < ratSumPrefix N t ∧
        allLt N (stepItemBool p ps r t) = true := by
  classical
  rw [mem_stdUnpaddedRep_iff] at hxr; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [stepFnFun, Finset.range_zero, Finset.sum_empty, ratSumPrefix, allLt_eq_true_iff,
      Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun hq ↦ ⟨[], by exact_mod_cast hq⟩, fun ⟨_, hq⟩ ↦ by exact_mod_cast hq⟩
  · constructor
    · intro hlt; set δ : ℝ := stepFnFun α N p ps x - q; have hδ : 0 < δ := sub_pos.mpr hlt
      have hδN : 0 < δ / (2 * N) := by positivity
      have hex_i (i : ℕ) (hi : i < N) : ∃ c : ℕ, (shiftNum α (p i)).indicator
          (fun _ ↦ lowerRealVal (ps i)) x - δ / (2 * N) < (Denumerable.ofNat ℚ c.unpair.1 : ℝ) ∧
          (Denumerable.ofNat ℚ c.unpair.1 < 0 ∨ (1 ≤ p i ∧ r c.unpair.2.unpair.1 = p i - 1 ∧
            1 ≤ ps i c.unpair.2.unpair.2 ∧ ps i c.unpair.2.unpair.2 - 1 = c.unpair.1)) := by
        obtain ⟨ci, hci0, hci_mem⟩ := hdom i hi; rw [lowerRealVal_eq_of_mem hci_mem]
        by_cases hpos : x ∈ shiftNum α (p i) ∧ 0 < ci
        · rw [Set.indicator_of_mem hpos.1]
          obtain ⟨qi, hqlo, hqhi⟩ := exists_rat_btwn (sub_lt_self ci hδN)
          obtain ⟨li, hli1, hlieq⟩ := (mem_realLowerRep_nat hci_mem (encodeRat qi)).mp
            (by rw [ofNat_encodeRat]; exact hqhi)
          cases hpi : p i with
          | zero => rw [hpi, shiftNum_zero] at hpos; exact False.elim hpos.1
          | succ m =>
            obtain ⟨ki, hki⟩ := (hxr m).mp (by simpa [hpi] using hpos.1)
            exact ⟨Nat.pair (encodeRat qi) (Nat.pair ki li), by
              rw [Nat.unpair_pair, ofNat_encodeRat]; exact hqlo,
              Or.inr (by simp only [Nat.unpair_pair]; exact ⟨by omega, hki, hli1, hlieq⟩)⟩
        · rw [Set.indicator_apply_eq_zero.mpr fun hm ↦
            le_antisymm (not_lt.mp fun h ↦ hpos ⟨hm, h⟩) hci0]
          obtain ⟨qi, hqlo, hqhi⟩ := exists_rat_btwn (neg_lt_zero.mpr hδN)
          exact ⟨Nat.pair (encodeRat qi) 0,
            by rw [Nat.unpair_pair, ofNat_encodeRat, zero_sub]; exact hqlo,
            Or.inl (by rw [Nat.unpair_pair, ofNat_encodeRat]; exact_mod_cast hqhi)⟩
      choose c hc_lo hc_cond using hex_i; let t := List.ofFn fun i : Fin N ↦ c i.1 i.2
      refine ⟨t, ?_, allLt_eq_true_iff.mpr fun i hi ↦ stepItemBool_eq_true.mpr (by
        dsimp only; rw [getD_ofFn 0 _ hi]; exact hc_cond i hi)⟩
      have h1 : ∑ i ∈ Finset.range N, ((shiftNum α (p i)).indicator (fun _ ↦
          lowerRealVal (ps i)) x - δ / (2 * N)) < (ratSumPrefix N t : ℝ) := by
        rw [ratSumPrefix_cast]; exact Finset.sum_lt_sum (fun i hi ↦ by
          rw [getD_ofFn 0 _ (Finset.mem_range.mp hi)]; exact (hc_lo i _).le)
          ⟨0, Finset.mem_range.mpr hN, by rw [getD_ofFn 0 _ hN]; exact hc_lo 0 hN⟩
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show (N : ℝ) * (δ / (2 * N)) = δ / 2 by field_simp, ← stepFnFun] at h1
      exact_mod_cast (by linarith : (q : ℝ) < (ratSumPrefix N t : ℝ))
    · rintro ⟨t, hqt, hall⟩
      have hlt_i i (hi : i < N) : (Denumerable.ofNat ℚ (t.getD i 0).unpair.1 : ℝ) <
          (shiftNum α (p i)).indicator (fun _ ↦ lowerRealVal (ps i)) x := by
        obtain ⟨ci, hci0, hci_mem⟩ := hdom i hi; rw [lowerRealVal_eq_of_mem hci_mem]
        rcases stepItemBool_eq_true.mp (allLt_eq_true_iff.mp hall i hi) with
          hqn | ⟨_, hki, hli1, hqeq⟩
        · exact (Rat.cast_lt_zero.mpr hqn).trans_le (Set.indicator_nonneg (fun _ _ ↦ hci0) _)
        · cases hpi : p i with
          | zero => omega
          | succ m =>
            rw [shiftNum_succ, Set.indicator_of_mem ((hxr m).mpr ⟨_, by simpa [hpi] using hki⟩)]
            exact hqeq ▸ (mem_realLowerRep_nat hci_mem (ps i _ - 1)).mpr ⟨_, hli1, rfl⟩
      exact (Rat.cast_lt.mpr hqt).trans ((ratSumPrefix_cast N t).symm ▸
        Finset.sum_lt_sum (fun i hi ↦ (hlt_i i (Finset.mem_range.mp hi)).le)
          ⟨0, Finset.mem_range.mpr hN, hlt_i 0 hN⟩)
private def stepCheckItem (wr t : List ℕ) (i : ℕ) : Bool :=
  let c := t.getD i 0; let pi := wr.getD (2 * (4 * i + 1)) 0
  let psili := wr.getD (2 * (4 * Nat.pair i c.unpair.2.unpair.2 + 3)) 0
  ratLtBool (Denumerable.ofNat ℚ c.unpair.1) 0 || (decide (1 ≤ pi) &&
    decide (wr.getD (2 * c.unpair.2.unpair.1 + 1) 0 = pi - 1) && decide (1 ≤ psili) &&
    decide (psili - 1 = c.unpair.1))
private def stepBound (N m : ℕ) : ℕ := let t := decList m.unpair.2
  2 * (max (4 * N + 2) (max (maxRange N fun i ↦ 2 * (t.getD i 0).unpair.2.unpair.1 + 2)
    (maxRange N fun i ↦ 4 * Nat.pair i (t.getD i 0).unpair.2.unpair.2 + 4))) + 2
private def stepFnStep (wr : List ℕ) (m : ℕ) : ℕ := let t := decList m.unpair.2
  bif ratLtBool (Denumerable.ofNat ℚ m.unpair.1) (ratSumPrefix (wr.getD 0 0) t) &&
    allLt (wr.getD 0 0) (stepCheckItem wr t) then m.unpair.1 + 1 else 0
private lemma computable_stepCheckItem :
    Computable fun x : (List ℕ × List ℕ) × ℕ ↦ stepCheckItem x.1.1 x.1.2 x.2 :=
  have hwr := c1.comp (c1 (β := ℕ)); have hc := comp_getD 0 (c2.comp c1) c2
  have hei := cU1.comp hc; have hpi := comp_getD 0 hwr (cMA 2 0 (cMA 4 1 c2))
  have hpsili := comp_getD 0 hwr (cMA 2 0 (cMA 4 3 (comp_npair c2 (computable_unpair22.comp hc))))
  comp_or (computable₂_ratLtBool.comp ((Computable.ofNat ℚ).comp hei) (cK (0 : ℚ))) (comp_and
    (comp_and (comp_and (comp_le (cK 1) hpi) (comp_eq (comp_getD 0 hwr (cMA 2 1
    (computable_unpair21.comp hc))) (Primrec.pred.to_comp.comp hpi))) (comp_le (cK 1) hpsili))
    (comp_eq (Primrec.pred.to_comp.comp hpsili) hei))
private lemma computable₂_stepBound : Computable₂ stepBound :=
  have hc := comp_getD 0 (computable_decList.comp (cU2.comp (c2.comp (c1 (β := ℕ))))) c2
  (cMA 2 2 (Primrec.nat_max.to_comp.comp (cMA 4 2 c1) (Primrec.nat_max.to_comp.comp
    (computable_maxRange c1 (cMA 2 2 (computable_unpair21.comp hc)).to₂)
    (computable_maxRange c1 (cMA 4 4 (comp_npair c2 (computable_unpair22.comp hc))).to₂)))).to₂
private lemma computable₂_stepFnStep : Computable₂ stepFnStep :=
  have hN := comp_getD 0 (c1 (β := ℕ)) (cK 0); have ht := computable_decList.comp (cU2.comp c2)
  (Computable.cond (comp_and (computable₂_ratLtBool.comp ((Computable.ofNat ℚ).comp (cU1.comp c2))
    (computable₂_ratSumPrefix.comp hN ht)) (computable_allLt hN (computable_stepCheckItem.comp
    (((c1.comp c1).pair (ht.comp c1)).pair c2)).to₂)) (Computable.succ.comp (cU1.comp c2))
    (cK 0)).to₂
private lemma isType2Computable_stepFn_curry {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) : ∃ S : (ℕ → ℕ) → ℕ → ℕ, IsType2Computable (S : (ℕ → ℕ) →. (ℕ → ℕ)) ∧
      ∀ (w : ℕ → ℕ) (N : ℕ) (p : ℕ → ℕ) (ps : ℕ → ℕ → ℕ), N = w 0 →
        (∀ i, p i = w (4 * i + 1)) → (∀ i l, ps i l = w (4 * Nat.pair i l + 3)) →
        stepFnDom N ps → IsRealizer (stdUnpaddedRep α) realLowerRep
          ((stepFnFun α N p ps : X → ℝ) : X →. ℝ) (eta (S w)).1 := by
  let L (wr : ℕ → ℕ) (m : ℕ) := stepFnStep (prefixWord wr (max 1 (stepBound (wr 0) m))) m
  have hLcomp : IsType2Computable (fun wr ↦ Part.some (L wr)) := isType2Computable_of_twoStageRead
    (cK 0) computable₂_stepBound computable₂_stepFnStep fun _ _ ↦ rfl
  obtain ⟨S, hScomp, hSeq⟩ := exists_smn_eta ⟨fun wr ↦ Part.some (L wr),
    isBaireContGDelta_iff_isType2Continuous.mpr hLcomp.isType2Continuous⟩ hLcomp
  refine ⟨S, hScomp, fun w N p ps hN hp hps hdom ↦ isRealizer_lift_iff.mpr fun r x hxr ↦
    ⟨L (interleaveSeq w r), by rw [hSeq w r]; exact Part.mem_some _,
      mem_realLowerRep_of_iff fun e ↦ ?_⟩⟩
  rw [stepFn_lt_iff hdom hxr]
  have hL_eq (m : ℕ) : L (interleaveSeq w r) m = bif ratLtBool (Denumerable.ofNat ℚ m.unpair.1)
      (ratSumPrefix N (decList m.unpair.2)) &&
      allLt N (stepItemBool p ps r (decList m.unpair.2)) then m.unpair.1 + 1 else 0 := by
    dsimp only [L, stepFnStep]
    have hw0 : interleaveSeq w r 0 = N := (interleaveSeq_even w r 0).trans hN.symm
    set bnd := max 1 (stepBound (interleaveSeq w r 0) m)
    rw [getD_prefixWord _ (by omega : 0 < bnd) 0, hw0]; congr 2; refine allLt_congr fun i hi ↦ ?_
    let t := decList m.unpair.2
    have hm1 := le_maxRange (fun i ↦ 2 * (t.getD i 0).unpair.2.unpair.1 + 2) hi
    have hm2 := le_maxRange (fun i ↦ 4 * Nat.pair i (t.getD i 0).unpair.2.unpair.2 + 4) hi
    have ⟨h1, h2, h3⟩ : 2 * (4 * i + 1) < bnd ∧ 2 * (t.getD i 0).unpair.2.unpair.1 + 1 < bnd ∧
        2 * (4 * Nat.pair i (t.getD i 0).unpair.2.unpair.2 + 3) < bnd := by
      dsimp only [bnd, stepBound, t] at *; rw [hw0] at *; omega
    dsimp only [stepCheckItem, stepItemBool]; rw [getD_prefixWord _ h1 0, getD_prefixWord _ h2 0,
      getD_prefixWord _ h3 0, interleaveSeq_even, interleaveSeq_odd, interleaveSeq_even, ← hp i,
      ← hps i _]
  refine ⟨fun ⟨t, het, h2⟩ ↦ ?_, fun ⟨m, hge, heq⟩ ↦ ?_⟩
  · refine ⟨Nat.pair e (Encodable.encode t), ?_, ?_⟩ <;> simp only [hL_eq, Nat.unpair_pair,
      decList_encode, h2, ratLtBool, decide_eq_true het, Bool.true_and, Bool.cond_true] <;> omega
  · rw [hL_eq m] at hge heq
    cases hchk : ratLtBool (Denumerable.ofNat ℚ m.unpair.1) (ratSumPrefix N (decList m.unpair.2))
        && allLt N (stepItemBool p ps r (decList m.unpair.2)) <;>
      simp only [hchk, Bool.cond_false, Bool.cond_true] at hge heq
    · omega
    · rw [(by omega : m.unpair.1 = e)] at hchk
      simp only [Bool.and_eq_true, ratLtBool, decide_eq_true_eq] at hchk
      exact ⟨decList m.unpair.2, hchk.1, hchk.2⟩
private lemma stepFn_unpack {w : ℕ → ℕ} {t : ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ)}
    (hwt : t ∈ (Representation.natRep.prod (Representation.idBaire.prod
      Representation.idBaire.seqRep)) w) : t.1 = w 0 ∧ (∀ i, t.2.1 i = w (4 * i + 1)) ∧
      (∀ i l, t.2.2 i l = w (4 * Nat.pair i l + 3)) := by
  obtain ⟨hwt1, hwt2⟩ := Representation.mem_prod_iff.mp hwt
  obtain ⟨hp1, hp2⟩ := Representation.mem_prod_iff.mp hwt2
  rw [Representation.mem_natRep_iff, evenSubseq_apply, Nat.mul_zero] at hwt1
  rw [Representation.mem_idBaire_iff] at hp1; rw [Representation.mem_seqRep_iff] at hp2
  refine ⟨hwt1, fun i ↦ (congrFun hp1 i).trans ?_, fun i l ↦ ?_⟩
  · rw [evenSubseq_apply, oddSubseq_apply]; exact congrArg w (by ring)
  · have h := congrFun (Representation.mem_idBaire_iff.mp (hp2 i)) l
    rw [unpairSeq_apply, oddSubseq_apply, oddSubseq_apply] at h
    exact h.trans (congrArg w (by ring))

/-- Step-function operator `s` (Section 7, L3079–3084), defined on `stepFnDom`. -/
noncomputable def stepFnOp {X : Type*} [TopologicalSpace X] [T0Space X] (α : BasisNumbering X) :
    (ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ)) →. RelCont (stdUnpaddedRep α) realLowerRep IsOpen :=
  fun t ↦ ⟨stepFnDom t.1 t.2.2, fun hdom ↦
    ⟨fun x ↦ ⟨x ∈ openSetOfName α t.2.1, fun _ ↦ stepFnFun α t.1 t.2.1 t.2.2 x⟩, by
      obtain ⟨w, hw⟩ := (Representation.natRep.prod (Representation.idBaire.prod
        Representation.idBaire.seqRep)).exists_mem t
      obtain ⟨h1, h2, h3⟩ := stepFn_unpack hw; obtain ⟨S, -, hr⟩ := isType2Computable_stepFn_curry α
      refine isContinuousMap_iff.mpr ⟨(eta (S w)).1, isBaireContGDelta_iff_isType2Continuous.mp
        (eta (S w)).2, isRealizer_iff.mpr fun r x y hxr hy ↦ ?_⟩
      obtain ⟨q, hq, hqy⟩ := isRealizer_lift_iff.mp (hr w t.1 t.2.1 t.2.2 h1 h2 h3 hdom) hxr
      exact ⟨q, hq, (Part.mem_mk_iff.mp hy).2 ▸ hqy⟩, isOpen_openSetOfName α t.2.1⟩⟩
/-- Domain characterization for `stepFnOp`. -/
@[simp] theorem mem_stepFnOp_dom_iff {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} {t : ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ)} :
    (stepFnOp α t).Dom ↔ stepFnDom t.1 t.2.2 := by rfl
/-- Domain of the partial function `f ∈ stepFnOp α t`. -/
theorem stepFnOp_val_dom {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} {t : ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ)}
    {f : RelCont (stdUnpaddedRep α) realLowerRep IsOpen} (hf : f ∈ stepFnOp α t) :
    f.1.Dom = openSetOfName α t.2.1 := by obtain ⟨_, rfl⟩ := Part.mem_mk_iff.mp hf; rfl
/-- Pointwise evaluation of `f ∈ stepFnOp α t` on `openSetOfName α t.2.1`. -/
theorem stepFnOp_apply_mem {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} {t : ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ)}
    {f : RelCont (stdUnpaddedRep α) realLowerRep IsOpen} (hf : f ∈ stepFnOp α t)
    {x : X} (hx : x ∈ openSetOfName α t.2.1) : stepFnFun α t.1 t.2.1 t.2.2 x ∈ f.1 x := by
  obtain ⟨_, rfl⟩ := Part.mem_mk_iff.mp hf; exact Part.mem_mk_iff.mpr ⟨hx, rfl⟩
/-- Section 7 step-function computability (L3079–3084): `stepFnOp α` is computable. -/
theorem isComputableMap_stepFnOp {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) : IsComputableMap
      (Representation.natRep.prod (Representation.idBaire.prod Representation.idBaire.seqRep))
      (relContRep (stdUnpaddedRep α) realLowerRep (openSetRep α)) (stepFnOp α) := by
  obtain ⟨S, hScomp, hSreal⟩ := isType2Computable_stepFn_curry α
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_interleave hScomp
    (isType2Computable_affineShift 4 1 0), isRealizer_iff.mpr fun w t f hwt hf ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := stepFn_unpack hwt
  refine ⟨interleaveSeq (S w) (fun j ↦ w (4 * j + 1)), Part.mem_some _, ?_⟩
  rw [mem_relContRep_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq, mem_openSetRep_iff]
  refine ⟨isRealizer_iff.mpr fun r x y hxr hy ↦ ?_,
    (stepFnOp_val_dom hf).trans (congrArg (openSetOfName α) (funext h2))⟩
  obtain ⟨q, hq, hqy⟩ := isRealizer_lift_iff.mp (hSreal w t.1 t.2.1 t.2.2 h1 h2 h3
    (mem_stepFnOp_dom_iff.mp (Part.dom_iff_mem.mpr ⟨f, hf⟩))) hxr
  exact ⟨q, hq, Part.mem_unique (stepFnOp_apply_mem hf
    ((stepFnOp_val_dom hf) ▸ Part.dom_iff_mem.mpr ⟨y, hy⟩)) hy ▸ hqy⟩
/-- Any `stepFnFun α N p ps` is locally constant when `img α ⊆ Δ⁰₁(X)` (Sec. 7, L3088–3089). -/
theorem isLocallyConstant_stepFnFun {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) (hcl : ∀ i : ℕ, IsClopen (α i)) (N : ℕ) (p : ℕ → ℕ)
    (ps : ℕ → ℕ → ℕ) : IsLocallyConstant (stepFnFun α N p ps) := by
  induction N with
  | zero => simpa [stepFnFun_def, Function.const_def] using IsLocallyConstant.const (0 : ℝ)
  | succ N ih =>
    rw [show stepFnFun α (N + 1) p ps = fun x ↦ stepFnFun α N p ps x + (shiftNum α
      (p N)).indicator (fun _ ↦ lowerRealVal (ps N)) x from funext fun _ ↦
      Finset.sum_range_succ _ N]
    refine ih.add ((IsLocallyConstant.iff_exists_open _).mpr fun x ↦ ?_)
    have hclN : IsClopen (shiftNum α (p N)) := by
      cases p N <;> [exact shiftNum_zero _ ▸ isClopen_empty; exact shiftNum_succ _ _ ▸ hcl _]
    by_cases hx : x ∈ shiftNum α (p N)
    · exact ⟨_, hclN.isOpen, hx,
        fun _ h ↦ by rw [Set.indicator_of_mem hx, Set.indicator_of_mem h]⟩
    · exact ⟨_, hclN.isClosed.isOpen_compl, hx,
        fun _ h ↦ by rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem h]⟩
/-- Every `f ∈ stepFnOp α t` is locally constant when `img α ⊆ Δ⁰₁(X)` (Sec. 7, L3088–3089). -/
theorem isLocallyConstant_stepFnOp {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} (hcl : ∀ i : ℕ, IsClopen (α i)) {t : ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ)}
    {f : RelCont (stdUnpaddedRep α) realLowerRep IsOpen} (hf : f ∈ stepFnOp α t) :
    IsLocallyConstant fun x : f.1.Dom ↦ (f.1 x.1).get x.2 := by
  rw [show (fun x : f.1.Dom ↦ (f.1 x.1).get x.2) = fun x : f.1.Dom ↦ stepFnFun α t.1 t.2.1
    t.2.2 x.1 from funext fun x ↦ Part.mem_unique (Part.get_mem x.2)
      (stepFnOp_apply_mem hf ((stepFnOp_val_dom hf) ▸ x.2))]
  exact (isLocallyConstant_stepFnFun α hcl t.1 t.2.1 t.2.2).comp_continuous continuous_subtype_val

/-! ### Finite Borel measures and `δ_{ℳ(X)}` (Section 7, L3115–3125) -/
local instance instIsFiniteMeasureSubtype {X : Type*} [MeasurableSpace X]
    (μ : {μ : Measure X // IsFiniteMeasure μ}) : IsFiniteMeasure μ.1 := μ.2
/-- Restriction `g_μ : OpenSets X → ℝ` mapping `U ↦ (μ U.1).toReal` (Section 7, L3120). -/
noncomputable def openMeasureFn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (U : OpenSets X) : ℝ := (μ U.1).toReal
/-- Definitional equality for `openMeasureFn`. -/
theorem openMeasureFn_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) :
    openMeasureFn μ = fun U : OpenSets X ↦ (μ U.1).toReal := by rfl
/-- Evaluation of `openMeasureFn μ` at `U : OpenSets X`. -/
@[simp] theorem openMeasureFn_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (U : OpenSets X) : openMeasureFn μ U = (μ U.1).toReal := by rfl
/-- Finite Borel measures are determined by `openMeasureFn` (L3122). -/
theorem measure_eq_of_forall_isOpen_toReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ U : OpenSets X, openMeasureFn μ U = openMeasureFn ν U) : μ = ν :=
  MeasureTheory.ext_of_generate_finite {U : Set X | IsOpen U} BorelSpace.measurable_eq
    isPiSystem_isOpen (fun U hU ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ U)
      (measure_ne_top ν U)).mp (h ⟨U, hU⟩)) ((ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top μ Set.univ) (measure_ne_top ν Set.univ)).mp (h ⟨Set.univ, isOpen_univ⟩))
private lemma tendsto_measure_prefixUnion {X : Type*} [MeasurableSpace X]
    (α : ℕ → Set X) (μ : Measure X) [IsFiniteMeasure μ] {p : ℕ → ℕ} {U : Set X}
    (hU : U = openSetOfName α p) : Filter.Tendsto (fun k ↦ (μ (⋃ i ∈ Finset.range k,
      shiftNum α (p i))).toReal) Filter.atTop (𝓝 (μ U).toReal) := by
  have heq : (⋃ k, ⋃ i ∈ Finset.range k, shiftNum α (p i)) = U := by
    rw [hU, openSetOfName_def]; ext x; simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, h⟩⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp (heq ▸ tendsto_measure_iUnion_atTop
    fun _ _ hab _ hx ↦ let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hab), hxi⟩)
/-- For finite `μ`, `openMeasureFn μ` is `(δ_{Σ⁰₁(X)}, ρ_<)`-continuous (L3120–3125). -/
theorem isContinuousMap_openMeasureFn {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (M : ComputableMetricSpace X) (μ : Measure X) [IsFiniteMeasure μ] :
    IsContinuousMap (openSetRep M.stdBallNum) realLowerRep
      ((openMeasureFn μ : OpenSets X → ℝ) : OpenSets X →. ℝ) := by
  let pU (p : ℕ → ℕ) (k : ℕ) := ⋃ i ∈ Finset.range k, shiftNum M.stdBallNum (p i)
  let G (p : ℕ → ℕ) (j : ℕ) := if (Denumerable.ofNat ℚ j.unpair.1 : ℝ) <
    (μ (pU p j.unpair.2)).toReal then j.unpair.1 + 1 else 0
  refine isContinuousMap_iff.mpr ⟨fun p ↦ Part.some (G p),
    isType2Continuous_of_req (fun j ↦ j.unpair.2) fun p p' j hp' ↦ by
      dsimp only [G]; rw [show pU p' j.unpair.2 = pU p j.unpair.2 from Set.iUnion_congr fun i ↦
        Set.iUnion_congr fun hi ↦ by rw [hp' i (Finset.mem_range.mp hi)]],
    isRealizer_lift_iff.mpr fun p U hUp ↦ ⟨G p, Part.mem_some _, mem_realLowerRep_of_iff fun n ↦
      ?_⟩⟩
  rw [mem_openSetRep_iff] at hUp; rw [openMeasureFn_apply]
  refine ⟨fun hlt ↦ ?_, fun ⟨j, hge, heq⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ((tendsto_measure_prefixUnion M.stdBallNum μ hUp).eventually
      (lt_mem_nhds hlt)).exists
    refine ⟨Nat.pair n k, ?_, ?_⟩ <;> simp only [G, pU, Nat.unpair_pair,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h] <;> omega
  · dsimp only [G] at hge heq; split_ifs at hge heq with hlt; swap; · omega
    rw [← (by omega : j.unpair.1 = n)]
    exact hlt.trans_le (ENNReal.toReal_mono (measure_ne_top μ U.1) (measure_mono (hUp ▸
      openSetOfName_def M.stdBallNum p ▸ Set.iUnion₂_subset fun i _ ↦
        Set.subset_iUnion (fun i ↦ shiftNum M.stdBallNum (p i)) i)))
private noncomputable def measTC {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (M : ComputableMetricSpace X) (μ : Measure X) [IsFiniteMeasure μ] :=
  TotCont.ofTotal (openMeasureFn μ) (isContinuousMap_openMeasureFn M μ)
private lemma measure_eq_of_mem_totContRep {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {M : ComputableMetricSpace X} {w : ℕ → ℕ}
    {μ ν : {μ : Measure X // IsFiniteMeasure μ}}
    (hμ : measTC M μ.1 ∈ totContRep (openSetRep M.stdBallNum) realLowerRep w)
    (hν : measTC M ν.1 ∈ totContRep (openSetRep M.stdBallNum) realLowerRep w) : μ = ν := by
  refine Subtype.ext (measure_eq_of_forall_isOpen_toReal fun U ↦ ?_)
  simpa [measTC, TotCont.apply_ofTotal] using
    congrArg (TotCont.apply · U) (Part.mem_unique hμ hν)
/-- Representation `δ_{ℳ(X)}` of finite Borel measures (Section 7, L3122–3125). -/
noncomputable def ComputableMetricSpace.finiteMeasureRep {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (M : ComputableMetricSpace X) :
    Representation {μ : Measure X // IsFiniteMeasure μ} where
  toPFun w := ⟨∃ μ : {μ : Measure X // IsFiniteMeasure μ},
    TotCont.ofTotal (openMeasureFn μ.1) (isContinuousMap_openMeasureFn M μ.1) ∈
      totContRep (openSetRep M.stdBallNum) realLowerRep w, fun h ↦ Classical.choose h⟩
  surjective μ :=
    let ⟨w, hw⟩ := (totContRep _ _).exists_mem (measTC M μ.1)
    let hdom : ∃ ν : {ν : Measure X // IsFiniteMeasure ν}, measTC M ν.1 ∈ _ := ⟨μ, hw⟩
    ⟨w, hdom, measure_eq_of_mem_totContRep (Classical.choose_spec hdom) hw⟩
/-- Definitional equality for `M.finiteMeasureRep`. -/
theorem ComputableMetricSpace.finiteMeasureRep_def {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (M : ComputableMetricSpace X) (w : ℕ → ℕ) :
    M.finiteMeasureRep w = ⟨∃ μ : {μ : Measure X // IsFiniteMeasure μ},
      TotCont.ofTotal (openMeasureFn μ.1) (isContinuousMap_openMeasureFn M μ.1) ∈
        totContRep (openSetRep M.stdBallNum) realLowerRep w, fun h ↦ Classical.choose h⟩ := by rfl
/-- Membership characterization for `M.finiteMeasureRep` (`δ_{ℳ(X)}`, L3124). -/
@[simp] theorem ComputableMetricSpace.mem_finiteMeasureRep_iff {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {M : ComputableMetricSpace X} {w : ℕ → ℕ}
    {μ : {μ : Measure X // IsFiniteMeasure μ}} : μ ∈ M.finiteMeasureRep w ↔
      TotCont.ofTotal (openMeasureFn μ.1) (isContinuousMap_openMeasureFn M μ.1) ∈
        totContRep (openSetRep M.stdBallNum) realLowerRep w := by
  rw [M.finiteMeasureRep_def, Part.mem_mk_iff]
  exact ⟨fun ⟨h, heq⟩ ↦ heq ▸ Classical.choose_spec h, fun hμ ↦
    let hdom : ∃ ν : {ν : Measure X // IsFiniteMeasure ν}, measTC M ν.1 ∈ _ := ⟨μ, hμ⟩
    ⟨hdom, measure_eq_of_mem_totContRep (Classical.choose_spec hdom) hμ⟩⟩
private def openPrefixList (u : List ℕ) (N : ℕ) : List ℕ :=
  Nat.rec [] (fun i acc ↦ bif decide (1 ≤ u.getD i 0) then (u.getD i 0 - 1) :: acc else acc) N
private lemma computable₂_openPrefixList : Computable₂ openPrefixList :=
  have hget := comp_getD 0 (c1.comp (c1 (β := ℕ × List ℕ))) (c1.comp c2)
  (Computable.nat_rec c2 (cK ([] : List ℕ)) (Computable.cond (comp_le (cK 1) hget)
    (Primrec.list_cons.to_comp.comp (Primrec.pred.to_comp.comp hget) (c2.comp c2))
    (c2.comp c2)).to₂).to₂
private lemma iUnion_openPrefixList {X : Type*} (α : ℕ → Set X) (p : ℕ → ℕ) (N : ℕ) :
    (⋃ i ∈ openPrefixList (prefixWord p N) N, α i) = ⋃ i ∈ Finset.range N, shiftNum α (p i) := by
  have hgen (u : List ℕ) (n : ℕ) :
      (⋃ i ∈ openPrefixList u n, α i) = ⋃ i ∈ Finset.range n, shiftNum α (u.getD i 0) := by
    induction n with | zero => simp [openPrefixList] | succ n ih =>
      dsimp only [openPrefixList]; rw [Finset.range_add_one, Finset.set_biUnion_insert, ← ih]
      cases u.getD n 0
      · simp [openPrefixList, shiftNum_zero]
      · ext x; simp [openPrefixList, shiftNum_succ]
  rw [hgen]
  exact Set.iUnion₂_congr fun i hi ↦ by rw [getD_prefixWord p (Finset.mem_range.mp hi) 0]
/-- Section 7 measure-computability equivalence (L3116–3121): `List ℕ` vs `OpenSets`. -/
theorem computable_listUnion_measure_iff_computable_openMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (M : ComputableMetricSpace X) (μ : Measure X) [IsFiniteMeasure μ] :
    IsComputableMap (Representation.ofDenumerable (List ℕ)) realLowerRep
      (((fun w : List ℕ ↦ (μ (⋃ i ∈ w, M.stdBallNum i)).toReal) : List ℕ → ℝ) : List ℕ →. ℝ) ↔
    IsComputableMap (openSetRep M.stdBallNum) realLowerRep
      ((openMeasureFn μ : OpenSets X → ℝ) : OpenSets X →. ℝ) := by
  refine ⟨fun hlist ↦ ?_, fun hopen ↦ ?_⟩
  · have hdn : IsComputableMap Representation.natRep (Representation.ofDenumerable (List ℕ))
        ((Denumerable.ofNat (List ℕ) : ℕ → List ℕ) : ℕ →. List ℕ) := isComputableMap_iff.mpr
      ⟨PFun.id _, IsType2Computable.id, isRealizer_lift_iff.mpr fun p _ hk ↦ ⟨p, Part.mem_some p,
        Representation.mem_ofDenumerable_iff.mpr ((Representation.mem_natRep_iff.mp hk) ▸ rfl)⟩⟩
    obtain ⟨ψ, hψ, hψmem⟩ := isComputableMap_natRep_iff.mp (hlist.comp_total hdn)
    let step (u : List ℕ) (m : ℕ) := bif decide (ψ (Encodable.encode (openPrefixList u
      m.unpair.2.unpair.1)) m.unpair.2.unpair.2 = m.unpair.1 + 1) then m.unpair.1 + 1 else 0
    have hstep : Computable₂ step := have he := cU1.comp (c2 (α := List ℕ))
      (Computable.cond (comp_eq (hψ.comp (Computable.encode.comp (computable₂_openPrefixList.comp
        c1 (computable_unpair21.comp c2))) (computable_unpair22.comp c2))
        (Computable.succ.comp he)) (Computable.succ.comp he) (cK 0)).to₂
    let F (p : ℕ → ℕ) (m : ℕ) := step (prefixWord p m.unpair.2.unpair.1) m
    refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (F p), isType2Computable_of_prefixRead
      computable_unpair21 hstep (fun _ _ ↦ rfl), isRealizer_lift_iff.mpr fun p U hUp ↦
      ⟨F p, Part.mem_some _, mem_realLowerRep_of_iff fun e ↦ ?_⟩⟩
    rw [mem_openSetRep_iff] at hUp
    have htend : Filter.Tendsto (fun N ↦ (μ (⋃ i ∈ openPrefixList (prefixWord p N) N,
        M.stdBallNum i)).toReal) Filter.atTop (𝓝 (μ U.1).toReal) :=
      (tendsto_measure_prefixUnion M.stdBallNum μ hUp).congr fun N ↦ by rw [iUnion_openPrefixList]
    have hL N : (μ (⋃ i ∈ openPrefixList (prefixWord p N) N, M.stdBallNum i)).toReal ∈
        realLowerRep (ψ (Encodable.encode (openPrefixList (prefixWord p N) N))) := by
      simpa only [Function.comp_apply, Denumerable.ofNat_encode] using
        hψmem (Encodable.encode (openPrefixList (prefixWord p N) N))
    rw [openMeasureFn_apply]; refine ⟨fun hlt ↦ ?_, fun ⟨m, hge, heq⟩ ↦ ?_⟩
    · obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
      obtain ⟨j, _, _⟩ := (mem_realLowerRep_nat (hL N) e).mp hN
      have hψj : ψ (Encodable.encode (openPrefixList (prefixWord p N) N)) j = e + 1 := by omega
      refine ⟨Nat.pair e (Nat.pair N j), ?_, ?_⟩ <;> simp only [F, step, Nat.unpair_pair,
        hψj, decide_true, Bool.cond_true] <;> omega
    · dsimp only [F, step] at hge heq; set N := m.unpair.2.unpair.1
      cases hchk : decide (ψ (Encodable.encode (openPrefixList (prefixWord p N) N))
          m.unpair.2.unpair.2 = m.unpair.1 + 1)
      · rw [hchk, Bool.cond_false] at hge; omega
      · rw [hchk, Bool.cond_true] at heq
        have hψeq := of_decide_eq_true ((by omega : m.unpair.1 = e) ▸ hchk)
        refine ((mem_realLowerRep_nat (hL N) e).mpr
          ⟨m.unpair.2.unpair.2, by omega, by omega⟩).trans_le
          (ENNReal.toReal_mono (measure_ne_top μ U.1) (measure_mono ?_))
        rw [iUnion_openPrefixList, hUp, openSetOfName_def]
        exact Set.iUnion₂_subset fun i _ ↦
          Set.subset_iUnion (fun i ↦ shiftNum M.stdBallNum (p i)) i
  · let stepU (u : List ℕ) (j : ℕ) : ℕ :=
      Option.casesOn ((Denumerable.ofNat (List ℕ) (u.getD 0 0))[j]?) 0 Nat.succ
    have hstepU : Computable₂ stepU := (Computable.option_casesOn (Computable.list_getElem?.comp
      ((Computable.ofNat (List ℕ)).comp (comp_getD 0 c1 (cK 0))) c2) (cK 0)
      (Computable.succ.comp (c2 (α := List ℕ × ℕ))).to₂).to₂
    refine hopen.comp_total (isComputableMap_iff.mpr ⟨fun p ↦ Part.some fun j ↦
      stepU (prefixWord p 1) j, isType2Computable_of_prefixRead (cK 1) hstepU (fun _ _ ↦ rfl),
      isRealizer_lift_iff.mpr fun p w hw ↦ ⟨_, Part.mem_some _, mem_openSetRep_iff.mpr ?_⟩⟩ :
      IsComputableMap (Representation.ofDenumerable (List ℕ)) (openSetRep M.stdBallNum)
        (((fun w : List ℕ ↦ ⟨⋃ i ∈ w, M.stdBallNum i, isOpen_iUnion fun i ↦ isOpen_iUnion
          fun _ ↦ M.stdBallNum.isOpen_apply i⟩) : List ℕ → OpenSets X) : List ℕ →. OpenSets X))
    rw [Representation.mem_ofDenumerable_iff] at hw; ext x
    simp only [Set.mem_iUnion, mem_openSetOfName_iff, stepU, getD_prefixWord p Nat.one_pos 0,
      ← hw]
    refine ⟨fun ⟨i, hiw, hxi⟩ ↦ let ⟨j, hj⟩ := List.mem_iff_getElem?.mp hiw
      ⟨j, by rw [hj]; exact Nat.le_add_left 1 i, by rw [hj]; exact hxi⟩,
      fun ⟨j, hge, hxi⟩ ↦ ?_⟩
    cases hopt : w[j]? with | none => simp [hopt] at hge | some i =>
      rw [hopt] at hge hxi; exact ⟨i, List.mem_iff_getElem?.mpr ⟨j, hopt⟩, hxi⟩
end Papers.arxiv_1801_10280

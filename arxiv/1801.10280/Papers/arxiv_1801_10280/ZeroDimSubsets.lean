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

public import PaperLib.Topology.Dimension.ZeroDimensional
public import Papers.arxiv_1801_10280.LocallyFinite

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Zero-Dimensional Subsets: Operations and Domain Characterizations

This module defines the six natural zero-dimensionality operations (`N`, `N_0`, `M`, `B`,
`\tilde{S}`, `S`) and characterizes their domains under `ZeroDimensionalSpace` from Section 4
(Remark 3) and Section 6 of Robert Kenny, *"Dugundji systems and a retract
characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- Auxiliary representations `cePairSetRep` and `closedSetSubtypeRep`
  (`\delta_{\Pi^0_1}|^{\mathcal{Y}}`).
- Operations `zdNormalityOp` (`N`), `zdRelNormalityOp` (`N_0`), `zdMinSepOp` (`M`),
  `zdClopenBasisOp` (`B`), `zdCoverShrinkOp` (`\tilde{S}`), `zdShrinkOp` (`S`), and
  `UniformlyEffectivelyZeroDim`.
- Classical domain nonemptiness and exact domain characterizations for all six operations.

## Source correspondence

- `short5crev2.tex`:
  - Section 4 (Proposition 4, L1866–1886; Remark 3, L1887–1906): `zdCoverShrinkOp`,
    `UniformlyEffectivelyZeroDim`.
  - Section 4 (Proposition 5, L2344–2443): `zdMinSepOp`.
  - Section 6 (L2914–3015): `zdRelNormalityOp`, `zdNormalityOp`, `zdShrinkOp`,
    `zdClopenBasisOp`, and domain characterizations.
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Auxiliary representations for c.e. pair relations and closed subset classes -/

section AuxReps

private theorem cePairSetRep_surj :
    Function.Surjective
      (fun e : ℕ → ℕ ↦ {(m, c) : ℕ × ℕ | ∃ l : ℕ, e l = Nat.pair m c + 1}) := by
  intro R; classical
  let e : ℕ → ℕ := fun k ↦ if k.unpair ∈ R then k + 1 else 0
  refine ⟨e, Set.ext fun ⟨m, c⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun hmc ↦ ⟨Nat.pair m c, ?_⟩⟩
  · dsimp only [e] at hl; split_ifs at hl with hmem
    have hle : l = Nat.pair m c := by omega
    simpa [hle] using hmem
  · dsimp only [e]; rw [Nat.unpair_pair, ite_eq_left_iff.mpr fun h ↦ (h hmc).elim]

/-- Standard enumeration representation of subsets of `ℕ × ℕ`: `e` names `R` iff
`(m, c) ∈ R ↔ ∃ l, e l = Nat.pair m c + 1`. -/
def cePairSetRep : Representation (Set (ℕ × ℕ)) :=
  Representation.ofTotal
    (fun e ↦ {(m, c) : ℕ × ℕ | ∃ l : ℕ, e l = Nat.pair m c + 1}) cePairSetRep_surj

/-- Membership characterization for `cePairSetRep`. -/
@[simp] theorem mem_cePairSetRep_iff {e : ℕ → ℕ} {R : Set (ℕ × ℕ)} :
    R ∈ cePairSetRep e ↔ ∀ m c : ℕ, (m, c) ∈ R ↔ ∃ l : ℕ, e l = Nat.pair m c + 1 := by
  have h : cePairSetRep.IsName e R ↔
      {(m, c) : ℕ × ℕ | ∃ l : ℕ, e l = Nat.pair m c + 1} = R :=
    Representation.isName_ofTotal_iff _ _
  exact h.trans ⟨fun heq m c ↦ by rw [← heq]; rfl,
    fun hiff ↦ Set.ext fun ⟨m, c⟩ ↦ (hiff m c).symm⟩

/-- Definitional equality for `cePairSetRep`. -/
theorem cePairSetRep_def :
    cePairSetRep =
      Representation.ofTotal
        (fun e ↦ {(m, c) : ℕ × ℕ | ∃ l : ℕ, e l = Nat.pair m c + 1})
        (fun R ↦ let ⟨e, he⟩ := cePairSetRep.exists_mem R
          ⟨e, Set.ext fun ⟨m, c⟩ ↦ (mem_cePairSetRep_iff.mp he m c).symm⟩) := by rfl

/-- Restriction of the negative closed-set representation `closedSetRep M.stdBallNum` to a class
`Yset` of closed subsets of `X`. -/
noncomputable def closedSetSubtypeRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Yset : Set (Set X))
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) : Representation {Y : Set X // Y ∈ Yset} where
  toPFun p :=
    ⟨∃ Y : {Y : Set X // Y ∈ Yset},
      (⟨Y.1, hclosed Y.1 Y.2⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum p,
      fun h ↦ Classical.choose h⟩
  surjective Y := by
    obtain ⟨p, hp⟩ := (closedSetRep M.stdBallNum).exists_mem ⟨Y.1, hclosed Y.1 Y.2⟩
    have hdom : ∃ Y' : {Y : Set X // Y ∈ Yset},
        (⟨Y'.1, hclosed Y'.1 Y'.2⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum p := ⟨Y, hp⟩
    exact ⟨p, hdom, Subtype.ext (congrArg (Subtype.val : ClosedSets X → Set X)
      (Part.mem_unique (Classical.choose_spec hdom) hp))⟩

/-- Definitional equality for `closedSetSubtypeRep`. -/
theorem closedSetSubtypeRep_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Yset : Set (Set X))
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (p : ℕ → ℕ) :
    closedSetSubtypeRep M Yset hclosed p =
      ⟨∃ Y : {Y : Set X // Y ∈ Yset},
        (⟨Y.1, hclosed Y.1 Y.2⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum p,
        fun h ↦ Classical.choose h⟩ := by rfl

/-- Membership characterization for `closedSetSubtypeRep`. -/
@[simp] theorem mem_closedSetSubtypeRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)} {hclosed : ∀ Y ∈ Yset, IsClosed Y}
    {p : ℕ → ℕ} {Y : {Y : Set X // Y ∈ Yset}} :
    Y ∈ closedSetSubtypeRep M Yset hclosed p ↔
      (⟨Y.1, hclosed Y.1 Y.2⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum p := by
  rw [closedSetSubtypeRep_def, Part.mem_mk_iff]
  refine ⟨fun ⟨h, heq⟩ ↦ heq ▸ Classical.choose_spec h, fun hp ↦ ?_⟩
  have hdom : ∃ Y' : {Y : Set X // Y ∈ Yset},
      (⟨Y'.1, hclosed Y'.1 Y'.2⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum p := ⟨Y, hp⟩
  exact ⟨hdom, Subtype.ext (congrArg (Subtype.val : ClosedSets X → Set X)
    (Part.mem_unique (Classical.choose_spec hdom) hp))⟩

/-- `RepLe δY (closedSetSubtypeRep M Yset hclosed)` is equivalent to computability of the coercion
`{Y // Y ∈ Yset} → ClosedSets X` into `closedSetRep M.stdBallNum`. -/
theorem repLe_closedSetSubtypeRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}} (hclosed : ∀ Y ∈ Yset, IsClosed Y) :
    RepLe δY (closedSetSubtypeRep M Yset hclosed) ↔
      IsComputableMap δY (closedSetRep M.stdBallNum)
        (PFun.lift fun Y : {Y : Set X // Y ∈ Yset} ↦ (⟨Y.1, hclosed Y.1 Y.2⟩ : ClosedSets X)) := by
  rw [repLe_iff_exists_realizer, isComputableMap_iff]
  refine ⟨fun ⟨F, hF, hreal⟩ ↦ ⟨F, hF, isRealizer_lift_iff.mpr fun p Y hYp ↦ ?_⟩,
      fun ⟨F, hF, hreal⟩ ↦ ⟨F, hF, fun p Y hYp ↦ ?_⟩⟩
  · obtain ⟨q, hqp, hYq⟩ := hreal hYp
    exact ⟨q, hqp, mem_closedSetSubtypeRep_iff.mp hYq⟩
  · obtain ⟨q, hqp, hYq⟩ := isRealizer_lift_iff.mp hreal hYp
    exact ⟨q, hqp, mem_closedSetSubtypeRep_iff.mpr hYq⟩

end AuxReps

/-! ### The six natural zero-dimensionality operations -/

section SixOperations

/-- The normality separation operation `N` for a represented class `Yset`: given disjoint closed
sets `A, B` and `Y ∈ Yset`, find disjoint open sets `U, V` with `A ⊆ U`, `B ⊆ V`, and
`Y ⊆ U ∪ V`. -/
def zdNormalityOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem ((ClosedSets X × ClosedSets X) × {Y : Set X // Y ∈ Yset})
      (OpenSets X × OpenSets X) where
  ρX := ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY
  ρY := (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)
  toMultifunction := ⟨fun ⟨⟨A, B⟩, Y⟩ ↦
    {UV : OpenSets X × OpenSets X | Disjoint A.1 B.1 ∧ A.1 ⊆ UV.1.1 ∧ B.1 ⊆ UV.2.1 ∧
      Y.1 ⊆ UV.1.1 ∪ UV.2.1 ∧ Disjoint UV.1.1 UV.2.1}⟩

/-- Definitional equality for `zdNormalityOp`. -/
theorem zdNormalityOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    zdNormalityOp M δY =
      ⟨((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY,
        (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum),
        ⟨fun ⟨⟨A, B⟩, Y⟩ ↦ {UV | Disjoint A.1 B.1 ∧ A.1 ⊆ UV.1.1 ∧ B.1 ⊆ UV.2.1 ∧
          Y.1 ⊆ UV.1.1 ∪ UV.2.1 ∧ Disjoint UV.1.1 UV.2.1}⟩⟩ := by rfl

/-- Input representation of `zdNormalityOp`. -/
@[simp] theorem zdNormalityOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdNormalityOp M δY).ρX =
      ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY := by
  rw [zdNormalityOp_def]

/-- Output representation of `zdNormalityOp`. -/
@[simp] theorem zdNormalityOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdNormalityOp M δY).ρY = (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum) := by
  rw [zdNormalityOp_def]

/-- Membership characterization for `zdNormalityOp`. -/
@[simp] theorem mem_zdNormalityOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {A B : ClosedSets X} {Y : {Y : Set X // Y ∈ Yset}} {U V : OpenSets X} :
    (U, V) ∈ (zdNormalityOp M δY).toMultifunction ((A, B), Y) ↔
      Disjoint A.1 B.1 ∧ A.1 ⊆ U.1 ∧ B.1 ⊆ V.1 ∧ Y.1 ⊆ U.1 ∪ V.1 ∧ Disjoint U.1 V.1 := Iff.rfl

/-- The relative normality separation operation `N₀` for a represented class `Yset`: given closed
sets `A, B` with `A ∩ B ∩ Y = ∅`, find open sets `U, V` with `A ∩ Y ⊆ U`, `B ∩ Y ⊆ V`,
`Disjoint (U ∩ Y) (V ∩ Y)`, and `Y ⊆ U ∪ V`. -/
def zdRelNormalityOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem ((ClosedSets X × ClosedSets X) × {Y : Set X // Y ∈ Yset})
      (OpenSets X × OpenSets X) where
  ρX := ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY
  ρY := (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)
  toMultifunction := ⟨fun ⟨⟨A, B⟩, Y⟩ ↦
    {UV : OpenSets X × OpenSets X | Disjoint (A.1 ∩ Y.1) (B.1 ∩ Y.1) ∧ A.1 ∩ Y.1 ⊆ UV.1.1 ∧
      B.1 ∩ Y.1 ⊆ UV.2.1 ∧ Disjoint (UV.1.1 ∩ Y.1) (UV.2.1 ∩ Y.1) ∧ Y.1 ⊆ UV.1.1 ∪ UV.2.1}⟩

/-- Definitional equality for `zdRelNormalityOp`. -/
theorem zdRelNormalityOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    zdRelNormalityOp M δY =
      ⟨((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY,
        (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum),
        ⟨fun ⟨⟨A, B⟩, Y⟩ ↦ {UV | Disjoint (A.1 ∩ Y.1) (B.1 ∩ Y.1) ∧ A.1 ∩ Y.1 ⊆ UV.1.1 ∧
          B.1 ∩ Y.1 ⊆ UV.2.1 ∧ Disjoint (UV.1.1 ∩ Y.1) (UV.2.1 ∩ Y.1) ∧
          Y.1 ⊆ UV.1.1 ∪ UV.2.1}⟩⟩ := by rfl

/-- Input representation of `zdRelNormalityOp`. -/
@[simp] theorem zdRelNormalityOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdRelNormalityOp M δY).ρX =
      ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY := by
  rw [zdRelNormalityOp_def]

/-- Output representation of `zdRelNormalityOp`. -/
@[simp] theorem zdRelNormalityOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdRelNormalityOp M δY).ρY = (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum) := by
  rw [zdRelNormalityOp_def]

/-- Membership characterization for `zdRelNormalityOp`. -/
@[simp] theorem mem_zdRelNormalityOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {A B : ClosedSets X} {Y : {Y : Set X // Y ∈ Yset}} {U V : OpenSets X} :
    (U, V) ∈ (zdRelNormalityOp M δY).toMultifunction ((A, B), Y) ↔
      Disjoint (A.1 ∩ Y.1) (B.1 ∩ Y.1) ∧ A.1 ∩ Y.1 ⊆ U.1 ∧ B.1 ∩ Y.1 ⊆ V.1 ∧
        Disjoint (U.1 ∩ Y.1) (V.1 ∩ Y.1) ∧ Y.1 ⊆ U.1 ∪ V.1 := Iff.rfl

/-- The small-inductive separation operation `M` for a represented class `Yset`: given a point
`x ∈ U` with `U` open and `Y ∈ Yset`, find disjoint open sets `V, W` with `x ∈ V ⊆ U` and
`Y ⊆ V ∪ W`. -/
noncomputable def zdMinSepOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem ((X × OpenSets X) × {Y : Set X // Y ∈ Yset}) (OpenSets X × OpenSets X) where
  ρX := (M.cauchyRep.prod (openSetRep M.stdBallNum)).prod δY
  ρY := (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)
  toMultifunction := ⟨fun ⟨⟨x, U⟩, Y⟩ ↦
    {VW : OpenSets X × OpenSets X |
      x ∈ U.1 ∧ x ∈ VW.1.1 ∧ VW.1.1 ⊆ U.1 ∧ Y.1 ⊆ VW.1.1 ∪ VW.2.1 ∧ Disjoint VW.1.1 VW.2.1}⟩

/-- Definitional equality for `zdMinSepOp`. -/
theorem zdMinSepOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    zdMinSepOp M δY =
      ⟨(M.cauchyRep.prod (openSetRep M.stdBallNum)).prod δY,
        (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum),
        ⟨fun ⟨⟨x, U⟩, Y⟩ ↦ {VW | x ∈ U.1 ∧ x ∈ VW.1.1 ∧ VW.1.1 ⊆ U.1 ∧
          Y.1 ⊆ VW.1.1 ∪ VW.2.1 ∧ Disjoint VW.1.1 VW.2.1}⟩⟩ := by rfl

/-- Input representation of `zdMinSepOp`. -/
@[simp] theorem zdMinSepOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdMinSepOp M δY).ρX = (M.cauchyRep.prod (openSetRep M.stdBallNum)).prod δY := by
  rw [zdMinSepOp_def]

/-- Output representation of `zdMinSepOp`. -/
@[simp] theorem zdMinSepOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdMinSepOp M δY).ρY = (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum) := by
  rw [zdMinSepOp_def]

/-- Membership characterization for `zdMinSepOp`. -/
@[simp] theorem mem_zdMinSepOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {x : X} {U : OpenSets X} {Y : {Y : Set X // Y ∈ Yset}} {V W : OpenSets X} :
    (V, W) ∈ (zdMinSepOp M δY).toMultifunction ((x, U), Y) ↔
      x ∈ U.1 ∧ x ∈ V.1 ∧ V.1 ⊆ U.1 ∧ Y.1 ⊆ V.1 ∪ W.1 ∧ Disjoint V.1 W.1 := Iff.rfl

/-- The clopen-basis operation `B` for a represented class `Yset`: given `Y ∈ Yset`, find a
sequence of disjoint open pairs `(U_m, V_m)` covering `Y` together with a c.e. refined inclusion
`R ⊆ ℕ × ℕ` of `(U_m)_m` with respect to `M.stdBallNum` on `Y`. -/
def zdClopenBasisOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem {Y : Set X // Y ∈ Yset} ((ℕ → OpenSets X × OpenSets X) × Set (ℕ × ℕ)) where
  ρX := δY
  ρY := ((openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)).seqRep.prod cePairSetRep
  toMultifunction := ⟨fun Y ↦
    {P : (ℕ → OpenSets X × OpenSets X) × Set (ℕ × ℕ) |
      (∀ m : ℕ, Disjoint (P.1 m).1.1 (P.1 m).2.1 ∧ Y.1 ⊆ (P.1 m).1.1 ∪ (P.1 m).2.1) ∧
      (∀ m c : ℕ, (m, c) ∈ P.2 → (P.1 m).1.1 ⊆ M.stdBallNum c) ∧
      (∀ c : ℕ, ∀ y ∈ Y.1, y ∈ M.stdBallNum c → ∃ m : ℕ, y ∈ (P.1 m).1.1 ∧ (m, c) ∈ P.2)}⟩

/-- Definitional equality for `zdClopenBasisOp`. -/
theorem zdClopenBasisOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    zdClopenBasisOp M δY =
      ⟨δY, ((openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)).seqRep.prod cePairSetRep,
        ⟨fun Y ↦ {P |
          (∀ m : ℕ, Disjoint (P.1 m).1.1 (P.1 m).2.1 ∧ Y.1 ⊆ (P.1 m).1.1 ∪ (P.1 m).2.1) ∧
          (∀ m c : ℕ, (m, c) ∈ P.2 → (P.1 m).1.1 ⊆ M.stdBallNum c) ∧
          (∀ c : ℕ, ∀ y ∈ Y.1, y ∈ M.stdBallNum c → ∃ m : ℕ, y ∈ (P.1 m).1.1 ∧ (m, c) ∈ P.2)}⟩⟩ :=
  by rfl

/-- Input representation of `zdClopenBasisOp`. -/
@[simp] theorem zdClopenBasisOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdClopenBasisOp M δY).ρX = δY := by rw [zdClopenBasisOp_def]

/-- Output representation of `zdClopenBasisOp`. -/
@[simp] theorem zdClopenBasisOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdClopenBasisOp M δY).ρY =
      ((openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)).seqRep.prod cePairSetRep := by
  rw [zdClopenBasisOp_def]

/-- Membership characterization for `zdClopenBasisOp`. -/
@[simp] theorem mem_zdClopenBasisOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {Y : {Y : Set X // Y ∈ Yset}} {UV : ℕ → OpenSets X × OpenSets X} {R : Set (ℕ × ℕ)} :
    (UV, R) ∈ (zdClopenBasisOp M δY).toMultifunction Y ↔
      (∀ m : ℕ, Disjoint (UV m).1.1 (UV m).2.1 ∧ Y.1 ⊆ (UV m).1.1 ∪ (UV m).2.1) ∧
      (∀ m c : ℕ, (m, c) ∈ R → (UV m).1.1 ⊆ M.stdBallNum c) ∧
      (∀ c : ℕ, ∀ y ∈ Y.1, y ∈ M.stdBallNum c → ∃ m : ℕ, y ∈ (UV m).1.1 ∧ (m, c) ∈ R) := Iff.rfl

/-- The union-preserving open-reduction operation `\tilde{S}`: given any sequence `(V_i)_i` of
open sets and `Y ∈ Yset`, find pairwise disjoint open sets `(W_i)_i` with `W_i ⊆ V_i` and
`(⋃ i, W_i) ∩ Y = (⋃ i, V_i) ∩ Y`. -/
def zdCoverShrinkOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem ((ℕ → OpenSets X) × {Y : Set X // Y ∈ Yset}) (ℕ → OpenSets X) where
  ρX := (openSetRep M.stdBallNum).seqRep.prod δY
  ρY := (openSetRep M.stdBallNum).seqRep
  toMultifunction := ⟨fun ⟨V, Y⟩ ↦ {W : ℕ → OpenSets X | (∀ i : ℕ, (W i).1 ⊆ (V i).1) ∧
    (⋃ i : ℕ, (W i).1) ∩ Y.1 = (⋃ i : ℕ, (V i).1) ∩ Y.1 ∧
    Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1)}⟩

/-- Definitional equality for `zdCoverShrinkOp`. -/
theorem zdCoverShrinkOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    zdCoverShrinkOp M δY =
      ⟨(openSetRep M.stdBallNum).seqRep.prod δY, (openSetRep M.stdBallNum).seqRep,
        ⟨fun ⟨V, Y⟩ ↦ {W | (∀ i : ℕ, (W i).1 ⊆ (V i).1) ∧
          (⋃ i : ℕ, (W i).1) ∩ Y.1 = (⋃ i : ℕ, (V i).1) ∩ Y.1 ∧
          Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1)}⟩⟩ := by rfl

/-- Input representation of `zdCoverShrinkOp`. -/
@[simp] theorem zdCoverShrinkOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdCoverShrinkOp M δY).ρX = (openSetRep M.stdBallNum).seqRep.prod δY := by
  rw [zdCoverShrinkOp_def]

/-- Output representation of `zdCoverShrinkOp`. -/
@[simp] theorem zdCoverShrinkOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdCoverShrinkOp M δY).ρY = (openSetRep M.stdBallNum).seqRep := by
  rw [zdCoverShrinkOp_def]

/-- Membership characterization for `zdCoverShrinkOp`. -/
@[simp] theorem mem_zdCoverShrinkOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {V W : ℕ → OpenSets X} {Y : {Y : Set X // Y ∈ Yset}} :
    W ∈ (zdCoverShrinkOp M δY).toMultifunction (V, Y) ↔
      (∀ i : ℕ, (W i).1 ⊆ (V i).1) ∧
      (⋃ i : ℕ, (W i).1) ∩ Y.1 = (⋃ i : ℕ, (V i).1) ∩ Y.1 ∧
      Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) := Iff.rfl

/-- The open-cover reduction operation `S`: given an open cover `(V_i)_i` of `Y ∈ Yset`, find
pairwise disjoint open sets `(W_i)_i` with `W_i ⊆ V_i` and `Y ⊆ ⋃ i, W_i`. -/
def zdShrinkOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem ((ℕ → OpenSets X) × {Y : Set X // Y ∈ Yset}) (ℕ → OpenSets X) where
  ρX := (openSetRep M.stdBallNum).seqRep.prod δY
  ρY := (openSetRep M.stdBallNum).seqRep
  toMultifunction := ⟨fun ⟨V, Y⟩ ↦ {W : ℕ → OpenSets X | Y.1 ⊆ (⋃ i : ℕ, (V i).1) ∧
    (∀ i : ℕ, (W i).1 ⊆ (V i).1) ∧ Y.1 ⊆ (⋃ i : ℕ, (W i).1) ∧
    Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1)}⟩

/-- Definitional equality for `zdShrinkOp`. -/
theorem zdShrinkOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    zdShrinkOp M δY =
      ⟨(openSetRep M.stdBallNum).seqRep.prod δY, (openSetRep M.stdBallNum).seqRep,
        ⟨fun ⟨V, Y⟩ ↦ {W | Y.1 ⊆ (⋃ i : ℕ, (V i).1) ∧ (∀ i : ℕ, (W i).1 ⊆ (V i).1) ∧
          Y.1 ⊆ (⋃ i : ℕ, (W i).1) ∧ Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1)}⟩⟩ := by rfl

/-- Input representation of `zdShrinkOp`. -/
@[simp] theorem zdShrinkOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdShrinkOp M δY).ρX = (openSetRep M.stdBallNum).seqRep.prod δY := by
  rw [zdShrinkOp_def]

/-- Output representation of `zdShrinkOp`. -/
@[simp] theorem zdShrinkOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (zdShrinkOp M δY).ρY = (openSetRep M.stdBallNum).seqRep := by
  rw [zdShrinkOp_def]

/-- Membership characterization for `zdShrinkOp`. -/
@[simp] theorem mem_zdShrinkOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {V W : ℕ → OpenSets X} {Y : {Y : Set X // Y ∈ Yset}} :
    W ∈ (zdShrinkOp M δY).toMultifunction (V, Y) ↔
      Y.1 ⊆ (⋃ i : ℕ, (V i).1) ∧ (∀ i : ℕ, (W i).1 ⊆ (V i).1) ∧
      Y.1 ⊆ (⋃ i : ℕ, (W i).1) ∧ Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) := Iff.rfl

/-- A represented class `(Yset, δY)` of subsets of a computable metric space `X` is *uniformly
effectively zero-dimensional* (Remark 3, L1887–1906) if every `Y ∈ Yset` has
`ZeroDimensionalSpace Y` and
`zdShrinkOp M δY` is computable. -/
def UniformlyEffectivelyZeroDim {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) : Prop :=
  (∀ Y ∈ Yset, ZeroDimensionalSpace Y) ∧ IsComputableProblem (zdShrinkOp M δY)

/-- Definitional equality for `UniformlyEffectivelyZeroDim`. -/
theorem uniformlyEffectivelyZeroDim_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset}) :
    UniformlyEffectivelyZeroDim M δY =
      ((∀ Y ∈ Yset, ZeroDimensionalSpace Y) ∧ IsComputableProblem (zdShrinkOp M δY)) := by rfl

/-- Unfolding equivalence for `UniformlyEffectivelyZeroDim`. -/
@[simp] theorem uniformlyEffectivelyZeroDim_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}} :
    UniformlyEffectivelyZeroDim M δY ↔
      (∀ Y ∈ Yset, ZeroDimensionalSpace Y) ∧ IsComputableProblem (zdShrinkOp M δY) := Iff.rfl

/-- Under the standing hypothesis `∀ Y ∈ Yset, ZeroDimensionalSpace Y`, uniform effective
zero-dimensionality reduces to computability of `zdShrinkOp`. -/
theorem uniformlyEffectivelyZeroDim_iff_isComputableProblem_zdShrinkOp {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}} (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y) :
    UniformlyEffectivelyZeroDim M δY ↔ IsComputableProblem (zdShrinkOp M δY) :=
  and_iff_right hdim

end SixOperations

/-! ### Classical zero-dimensionality domain characterizations -/

section DomainNonemptiness

private theorem metric_exists_disjoint_open_of_separated {X : Type*} [MetricSpace X]
    {A B : Set X} (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  classical
  have hrad : ∀ {S T : Set X}, Disjoint S (closure T) →
      ∀ x ∈ S, ∃ r > (0 : ℝ), Disjoint (Metric.ball x r) T := by
    intro S T hST x hx
    have hxT : x ∉ closure T := fun h ↦ Set.disjoint_left.mp hST hx h
    rw [Metric.mem_closure_iff] at hxT; push Not at hxT
    obtain ⟨r, hr, hdisj⟩ := hxT
    exact ⟨r, hr, Set.disjoint_left.mpr fun z hzT hzb ↦
      not_lt.mpr (hdisj z hzb) (by rwa [Metric.mem_ball, dist_comm] at hzT)⟩
  choose rA hrA_pos hA_disj using fun x : A ↦ hrad hBA x.1 x.2
  choose rB hrB_pos hB_disj using fun y : B ↦ hrad hAB.symm y.1 y.2
  refine ⟨⋃ x : A, Metric.ball x.1 (rA x / 2), ⋃ y : B, Metric.ball y.1 (rB y / 2),
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball, isOpen_iUnion fun _ ↦ Metric.isOpen_ball,
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrA_pos ⟨x, hx⟩))⟩,
    fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hrB_pos ⟨y, hy⟩))⟩,
    Set.disjoint_left.mpr fun z hzU hzV ↦ ?_⟩
  obtain ⟨x, hzx⟩ := Set.mem_iUnion.mp hzU
  obtain ⟨y, hzy⟩ := Set.mem_iUnion.mp hzV
  rw [Metric.mem_ball] at hzx hzy
  rcases le_total (rA x) (rB y) with hle | hle
  · exact Set.disjoint_left.mp (hB_disj y) (Metric.mem_ball.mpr
      (by have := dist_triangle x.1 z y.1; rw [dist_comm z x.1] at hzx; linarith)) x.2
  · exact Set.disjoint_left.mp (hA_disj x) (Metric.mem_ball.mpr
      (by have := dist_triangle y.1 z x.1; rw [dist_comm z y.1] at hzy; linarith)) y.2

private theorem metric_separated_of_disjoint_clopen_subspace {X : Type*} [MetricSpace X]
    {Y : Set X} {C : Set Y} (hC : IsClopen C) :
    Disjoint (closure ((Subtype.val : Y → X) '' C)) ((Subtype.val : Y → X) '' Cᶜ) ∧
      Disjoint ((Subtype.val : Y → X) '' C) (closure ((Subtype.val : Y → X) '' Cᶜ)) := by
  have him : ∀ {S : Set Y}, IsClosed S →
      Disjoint (closure ((Subtype.val : Y → X) '' S)) ((Subtype.val : Y → X) '' Sᶜ) := by
    intro S hSc; obtain ⟨F, hFc, hFeq⟩ := isClosed_induced_iff.mp hSc
    have hSF : (Subtype.val : Y → X) '' S ⊆ F := by
      rintro _ ⟨w, hw, rfl⟩; rw [← hFeq] at hw; exact hw
    refine Set.disjoint_left.mpr ?_; rintro _ hxcl ⟨y, hy, rfl⟩
    have hyF : y.1 ∈ F := closure_minimal hSF hFc hxcl
    exact hy (hFeq ▸ (hyF : y ∈ (Subtype.val : Y → X) ⁻¹' F))
  have hCc := him hC.compl.isClosed; rw [compl_compl] at hCc
  exact ⟨him hC.isClosed, hCc.symm⟩

private theorem ultranormal_of_zeroDim_separable {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Y : Set X} (hY : ZeroDimensionalSpace Y) :
    UltranormalSpace Y := by
  have : SeparableSpace X := M.separableSpace
  have : SecondCountableTopology X := inferInstance
  have : SecondCountableTopology Y := inferInstance
  have : LindelofSpace Y := inferInstance
  exact ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace

/-- Domain characterization of `zdNormalityOp` under `∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem mem_zdNormalityOp_dom_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    {A B : ClosedSets X} {Y : {Y : Set X // Y ∈ Yset}} :
    ((A, B), Y) ∈ (zdNormalityOp M δY).dom ↔ Disjoint A.1 B.1 := by
  refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hAB ↦ ?_⟩
  have : UltranormalSpace Y.1 := ultranormal_of_zeroDim_separable M (hdim Y.1 Y.2)
  have : NormalSpace X := inferInstance
  obtain ⟨U₀, V₀, hU₀o, hV₀o, hAU₀, hBV₀, hUV₀⟩ := normal_separation A.2 B.2 hAB
  obtain ⟨U₁, hU₁o, hAU₁, hU₁cl⟩ := normal_exists_closure_subset A.2 hU₀o hAU₀
  obtain ⟨V₁, hV₁o, hBV₁, hV₁cl⟩ := normal_exists_closure_subset B.2 hV₀o hBV₀
  let A_Y : Set Y.1 := (Subtype.val : Y.1 → X) ⁻¹' closure U₁
  let B_Y : Set Y.1 := (Subtype.val : Y.1 → X) ⁻¹' closure V₁
  obtain ⟨C, hCc, hAC, hCB⟩ := UltranormalSpace.exists_isClopen_of_disjoint
    (isClosed_closure.preimage continuous_subtype_val : IsClosed A_Y)
    (isClosed_closure.preimage continuous_subtype_val : IsClosed B_Y)
    (Set.disjoint_left.mpr fun y hyA hyB ↦ Set.disjoint_left.mp (hUV₀.mono hU₁cl hV₁cl) hyA hyB)
  have hsep := metric_separated_of_disjoint_clopen_subspace hCc
  let C_X : Set X := (Subtype.val : Y.1 → X) '' C
  let D_X : Set X := (Subtype.val : Y.1 → X) '' Cᶜ
  have hCV : C_X ⊆ V₁ᶜ := by
    rintro _ ⟨y, hyC, rfl⟩ hyV₁; exact Set.disjoint_left.mp hCB hyC (subset_closure hyV₁)
  have hDU : D_X ⊆ U₁ᶜ := by
    rintro _ ⟨y, hyC, rfl⟩ hyU₁; exact hyC (hAC (subset_closure hyU₁))
  have hC_V₁ : Disjoint (closure C_X) B.1 := Set.disjoint_left.mpr fun x hxcl hxB ↦
    closure_minimal hCV hV₁o.isClosed_compl hxcl (hBV₁ hxB)
  have hD_U₁ : Disjoint A.1 (closure D_X) := Set.disjoint_left.mpr fun x hxA hxcl ↦
    closure_minimal hDU hU₁o.isClosed_compl hxcl (hAU₁ hxA)
  have hA_D : Disjoint A.1 D_X := Set.disjoint_left.mpr fun _ hxA ⟨_, hyC, hyx⟩ ↦
    hyC (hAC (subset_closure (hAU₁ (hyx.symm ▸ hxA))))
  have hC_B : Disjoint C_X B.1 := Set.disjoint_left.mpr fun _ ⟨_, hyC, hyx⟩ hxB ↦
    Set.disjoint_left.mp hCB hyC (subset_closure (hBV₁ (hyx ▸ hxB)))
  have hsep₁ : Disjoint (closure (A.1 ∪ C_X)) (B.1 ∪ D_X) := by
    rw [closure_union, A.2.closure_eq, Set.disjoint_union_left, Set.disjoint_union_right,
      Set.disjoint_union_right]
    exact ⟨⟨hAB, hA_D⟩, ⟨hC_V₁, hsep.1⟩⟩
  have hsep₂ : Disjoint (A.1 ∪ C_X) (closure (B.1 ∪ D_X)) := by
    rw [closure_union, B.2.closure_eq, Set.disjoint_union_right, Set.disjoint_union_left,
      Set.disjoint_union_left]
    exact ⟨⟨hAB, hC_B⟩, ⟨hD_U₁, hsep.2⟩⟩
  obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
    metric_exists_disjoint_open_of_separated hsep₁ hsep₂
  refine ⟨(⟨U, hUo⟩, ⟨V, hVo⟩), hAB, Set.Subset.trans Set.subset_union_left hAU,
    Set.Subset.trans Set.subset_union_left hBV, fun y hy ↦ ?_, hUV⟩
  by_cases hyC : (⟨y, hy⟩ : Y.1) ∈ C
  · exact Or.inl (hAU (Or.inr ⟨⟨y, hy⟩, hyC, rfl⟩))
  · exact Or.inr (hBV (Or.inr ⟨⟨y, hy⟩, hyC, rfl⟩))

/-- Domain characterization of `zdRelNormalityOp` under `∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem mem_zdRelNormalityOp_dom_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    {A B : ClosedSets X} {Y : {Y : Set X // Y ∈ Yset}} :
    ((A, B), Y) ∈ (zdRelNormalityOp M δY).dom ↔ Disjoint (A.1 ∩ Y.1) (B.1 ∩ Y.1) := by
  refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hAB ↦ ?_⟩
  have : UltranormalSpace Y.1 := ultranormal_of_zeroDim_separable M (hdim Y.1 Y.2)
  obtain ⟨C, hCc, hAC, hCB⟩ := UltranormalSpace.exists_isClopen_of_disjoint
    (A.2.preimage continuous_subtype_val) (B.2.preimage continuous_subtype_val)
    (Set.disjoint_left.mpr fun y hyA hyB ↦ Set.disjoint_left.mp hAB ⟨hyA, y.2⟩ ⟨hyB, y.2⟩)
  have hsep := metric_separated_of_disjoint_clopen_subspace hCc
  obtain ⟨U, V, hUo, hVo, hCU, hDV, hUV⟩ :=
    metric_exists_disjoint_open_of_separated hsep.1 hsep.2
  refine ⟨(⟨U, hUo⟩, ⟨V, hVo⟩), hAB, fun x ⟨hxA, hxY⟩ ↦ hCU ⟨⟨x, hxY⟩, hAC hxA, rfl⟩,
    fun x ⟨hxB, hxY⟩ ↦ hDV ⟨⟨x, hxY⟩, Set.disjoint_left.mp hCB.symm hxB, rfl⟩,
    hUV.mono Set.inter_subset_left Set.inter_subset_left, fun y hy ↦ ?_⟩
  by_cases hyC : (⟨y, hy⟩ : Y.1) ∈ C
  · exact Or.inl (hCU ⟨⟨y, hy⟩, hyC, rfl⟩)
  · exact Or.inr (hDV ⟨⟨y, hy⟩, hyC, rfl⟩)

/-- Domain characterization of `zdMinSepOp` under `∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem mem_zdMinSepOp_dom_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    {x : X} {U : OpenSets X} {Y : {Y : Set X // Y ∈ Yset}} :
    ((x, U), Y) ∈ (zdMinSepOp M δY).dom ↔ x ∈ U.1 := by
  refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hxU ↦ ?_⟩
  have : UltranormalSpace Y.1 := ultranormal_of_zeroDim_separable M (hdim Y.1 Y.2)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp U.2 x hxU
  obtain ⟨C, hCc, hAC, hCB⟩ := UltranormalSpace.exists_isClopen_of_disjoint
    (Metric.isClosed_closedBall.preimage continuous_subtype_val :
      IsClosed ((Subtype.val : Y.1 → X) ⁻¹' Metric.closedBall x (r / 2)))
    (Metric.isOpen_ball.isClosed_compl.preimage continuous_subtype_val :
      IsClosed ((Subtype.val : Y.1 → X) ⁻¹' (Metric.ball x r)ᶜ))
    (Set.disjoint_left.mpr fun _ hyA hyB ↦ hyB (Metric.closedBall_subset_ball (by linarith) hyA))
  have hsep := metric_separated_of_disjoint_clopen_subspace hCc
  let C_X : Set X := (Subtype.val : Y.1 → X) '' C
  let D_X : Set X := (Subtype.val : Y.1 → X) '' Cᶜ
  have hDB : D_X ⊆ (Metric.ball x (r / 2))ᶜ := by
    rintro _ ⟨_, hyC, rfl⟩ hz; exact hyC (hAC (Metric.ball_subset_closedBall hz))
  have hx_not_D : x ∉ closure D_X := fun hxcl ↦
    closure_minimal hDB Metric.isOpen_ball.isClosed_compl hxcl (Metric.mem_ball_self (half_pos hr))
  have hCx₁ : Disjoint (closure (insert x C_X)) D_X := by
    rw [Set.insert_eq, closure_union, isClosed_singleton.closure_eq, Set.disjoint_union_left]
    exact ⟨Set.disjoint_singleton_left.mpr fun h ↦ hx_not_D (subset_closure h), hsep.1⟩
  have hCx₂ : Disjoint (insert x C_X) (closure D_X) := by
    rw [Set.insert_eq, Set.disjoint_union_left]
    exact ⟨Set.disjoint_singleton_left.mpr hx_not_D, hsep.2⟩
  obtain ⟨V₀, W, hV₀o, hWo, hCV₀, hDW, hVW⟩ := metric_exists_disjoint_open_of_separated hCx₁ hCx₂
  refine ⟨(⟨V₀ ∩ U.1, hV₀o.inter U.2⟩, ⟨W, hWo⟩), hxU, ⟨hCV₀ (Set.mem_insert x C_X), hxU⟩,
    Set.inter_subset_right, fun y hy ↦ ?_, hVW.mono Set.inter_subset_left Set.Subset.rfl⟩
  by_cases hyC : (⟨y, hy⟩ : Y.1) ∈ C
  · exact Or.inl ⟨hCV₀ (Or.inr ⟨⟨y, hy⟩, hyC, rfl⟩),
      hrU (by by_contra h; exact Set.disjoint_left.mp hCB hyC h)⟩
  · exact Or.inr (hDW ⟨⟨y, hy⟩, hyC, rfl⟩)

/-- Every `Y ∈ Yset` with `ZeroDimensionalSpace Y` belongs to `(zdClopenBasisOp M δY).dom`. -/
theorem mem_zdClopenBasisOp_dom {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (Y : {Y : Set X // Y ∈ Yset}) : Y ∈ (zdClopenBasisOp M δY).dom := by
  classical
  have : UltranormalSpace Y.1 := ultranormal_of_zeroDim_separable M (hdim Y.1 Y.2)
  have hpair : ∀ p : ℕ × ℕ, ∃ UV : OpenSets X × OpenSets X,
      Disjoint UV.1.1 UV.2.1 ∧ Y.1 ⊆ UV.1.1 ∪ UV.2.1 ∧
      (M.stdBallFormalIncl p.1 p.2 →
        M.stdBallNum p.1 ∩ Y.1 ⊆ UV.1.1 ∧ UV.1.1 ⊆ M.stdBallNum p.2) := by
    rintro ⟨k, c⟩; by_cases hkc : M.stdBallFormalIncl k c
    · obtain ⟨C, hCc, hAC, hCB⟩ := UltranormalSpace.exists_isClopen_of_disjoint
        (by rw [M.stdClosedBallNum_def]
            exact Metric.isClosed_closedBall.preimage continuous_subtype_val :
          IsClosed ((Subtype.val : Y.1 → X) ⁻¹' M.stdClosedBallNum k))
        ((M.stdBallNum.isOpen_apply c).isClosed_compl.preimage continuous_subtype_val :
          IsClosed ((Subtype.val : Y.1 → X) ⁻¹' (M.stdBallNum c)ᶜ))
        (Set.disjoint_left.mpr fun _ hyA hyB ↦ hyB (M.stdClosedBall_subset_of_formalIncl hkc hyA))
      have hsep := metric_separated_of_disjoint_clopen_subspace hCc
      obtain ⟨U₀, V, hU₀o, hVo, hCU, hDV, hUV⟩ :=
        metric_exists_disjoint_open_of_separated hsep.1 hsep.2
      refine ⟨(⟨U₀ ∩ M.stdBallNum c, hU₀o.inter (M.stdBallNum.isOpen_apply c)⟩, ⟨V, hVo⟩),
        hUV.mono Set.inter_subset_left Set.Subset.rfl, fun y hy ↦ ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · by_cases hyC : (⟨y, hy⟩ : Y.1) ∈ C
        · exact Or.inl ⟨hCU ⟨⟨y, hy⟩, hyC, rfl⟩,
            by by_contra h; exact Set.disjoint_left.mp hCB hyC h⟩
        · exact Or.inr (hDV ⟨⟨y, hy⟩, hyC, rfl⟩)
      · rintro y ⟨hyk, hyY⟩
        have hyA : (⟨y, hyY⟩ : Y.1) ∈ (Subtype.val : Y.1 → X) ⁻¹' M.stdClosedBallNum k := by
          rw [Set.mem_preimage, M.stdClosedBallNum_def]; rw [M.stdBallNum_apply] at hyk
          exact Metric.ball_subset_closedBall hyk
        exact ⟨hCU ⟨⟨y, hyY⟩, hAC hyA, rfl⟩,
          isFormalInclusion_iff.mp M.isFormalInclusion_stdBall hkc hyk⟩
      · exact Set.inter_subset_right
    · exact ⟨(⟨∅, isOpen_empty⟩, ⟨Set.univ, isOpen_univ⟩), Set.empty_disjoint _,
        fun _ _ ↦ Or.inr trivial, fun h ↦ (hkc h).elim⟩
  choose UV hUV using fun m : ℕ ↦ hpair m.unpair
  refine ⟨(UV, {(m, c) | m.unpair.2 = c ∧ M.stdBallFormalIncl m.unpair.1 c}),
    fun m ↦ ⟨(hUV m).1, (hUV m).2.1⟩,
    fun m c ⟨hc, hinc⟩ ↦ hc ▸ ((hUV m).2.2 (hc.symm ▸ hinc)).2, fun c y hyY hyc ↦ ?_⟩
  obtain ⟨k, hyk, hkc⟩ := formalInclAx1_iff.mp M.formalInclAx3_stdBall.ax1 c y hyc
  refine ⟨Nat.pair k c, ((hUV (Nat.pair k c)).2.2 (by simpa using hkc)).1 ⟨by simpa using hyk, hyY⟩,
    by simp [hkc]⟩

/-- Total domain theorem for `zdCoverShrinkOp` under `∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem zdCoverShrinkOp_dom_eq_univ {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y) :
    (zdCoverShrinkOp M δY).dom = Set.univ := by
  classical
  rw [Set.eq_univ_iff_forall]; rintro ⟨V, Y⟩
  let Z : Set X := (⋃ i : ℕ, (V i).1) ∩ Y.1
  have hZdim : ZeroDimensionalSpace Z := by
    have : ZeroDimensionalSpace Y.1 := hdim Y.1 Y.2
    rw [zeroDimensionalSpace_iff_forall_isOpen]
    intro z O hOo hzO; obtain ⟨O_X, hO_Xo, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨C, hCc, hzC, hCO⟩ := exists_isClopen_mem_of_isOpen
      (hO_Xo.preimage continuous_subtype_val) (hzO : (⟨z.1, z.2.2⟩ : Y.1) ∈ _ ⁻¹' O_X)
    let f : Z → Y.1 := fun w ↦ ⟨w.1, w.2.2⟩
    exact ⟨f ⁻¹' C, ⟨hCc.isClosed.preimage (continuous_subtype_val.subtype_mk _),
      hCc.isOpen.preimage (continuous_subtype_val.subtype_mk _)⟩, hzC, fun _ hw ↦ hCO hw⟩
  have : UltranormalSpace Z := ultranormal_of_zeroDim_separable M hZdim
  have hex_cl : ∀ z : Z, ∃ C : Set Z, ∃ i : ℕ,
      IsClopen C ∧ z ∈ C ∧ C ⊆ (Subtype.val : Z → X) ⁻¹' (V i).1 := fun z ↦ by
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp z.2.1
    obtain ⟨C, hCc, hzC, hCV⟩ := exists_isClopen_mem_of_isOpen
      ((V i).2.preimage continuous_subtype_val) hzi
    exact ⟨C, i, hCc, hzC, hCV⟩
  choose C idx hCc hzC hCV using hex_cl
  have : SeparableSpace X := M.separableSpace
  have : SecondCountableTopology Z := inferInstance
  obtain ⟨t, ht_cnt, ht_cov⟩ := isLindelof_univ.elim_countable_subcover C
    (fun z ↦ (hCc z).isOpen) fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzC z⟩
  have hex_WZ : ∃ W_Z : ℕ → Set Z,
      (∀ i : ℕ, IsClopen (W_Z i) ∧ W_Z i ⊆ (Subtype.val : Z → X) ⁻¹' (V i).1) ∧
      (⋃ i : ℕ, W_Z i) = Set.univ ∧ Pairwise (fun i j ↦ Disjoint (W_Z i) (W_Z j)) := by
    by_cases hte : t.Nonempty
    · have : Countable t := ht_cnt.to_subtype; have : Nonempty t := hte.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat t
      let D : ℕ → Set Z := fun n ↦ C (enum n).1 \ ⋃ j < n, C (enum j).1
      let W_Z : ℕ → Set Z := fun i ↦ ⋃ (n : ℕ) (_ : idx (enum n).1 = i), D n
      have hDc : ∀ n, IsClopen (D n) := fun n ↦
        (hCc (enum n).1).diff ((Set.finite_lt_nat n).isClopen_biUnion fun j _ ↦ hCc (enum j).1)
      have hDcov : ∀ z : Z, ∃ n : ℕ, z ∈ D n := fun z ↦ by
        obtain ⟨y, hy, hzCy⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ z))
        obtain ⟨m, hm⟩ := henum ⟨y, hy⟩
        have hex' : ∃ m, z ∈ C (enum m).1 := ⟨m, by simpa [hm] using hzCy⟩
        exact ⟨Nat.find hex', Nat.find_spec hex', fun hlt ↦
          let ⟨j, hjn, hzj⟩ := Set.mem_iUnion₂.mp hlt; Nat.find_min hex' hjn hzj⟩
      have hDdisj : ∀ {m n : ℕ}, m ≠ n → Disjoint (D m) (D n) := fun {m n} hmn ↦
        (lt_or_gt_of_ne hmn).elim
          (fun h ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hn.2 (Set.mem_iUnion₂.mpr ⟨m, h, hm.1⟩))
          (fun h ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hm.2 (Set.mem_iUnion₂.mpr ⟨n, h, hn.1⟩))
      have hW_compl : ∀ i : ℕ, (W_Z i)ᶜ = ⋃ (n : ℕ) (_ : idx (enum n).1 ≠ i), D n := fun i ↦ by
        ext z; rw [Set.mem_compl_iff]; dsimp only [W_Z]; rw [Set.mem_iUnion₂]
        obtain ⟨n₀, hn₀⟩ := hDcov z
        refine ⟨fun hnot ↦ Set.mem_iUnion₂.mpr ⟨n₀, fun heq ↦ hnot ⟨n₀, heq, hn₀⟩, hn₀⟩,
          fun hne ⟨n, heq, hn⟩ ↦ ?_⟩
        obtain ⟨m, hne', hm⟩ := Set.mem_iUnion₂.mp hne
        obtain rfl : m = n := by by_contra hmn; exact Set.disjoint_left.mp (hDdisj hmn) hm hn
        exact hne' heq
      refine ⟨W_Z, fun i ↦ ⟨⟨isOpen_compl_iff.mp (hW_compl i ▸ isOpen_iUnion fun n ↦
          isOpen_iUnion fun _ ↦ (hDc n).isOpen),
          isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ (hDc n).isOpen⟩, fun z hz ↦ ?_⟩, ?_, ?_⟩
      · obtain ⟨n, rfl, hn⟩ := Set.mem_iUnion₂.mp hz; exact hCV (enum n).1 hn.1
      · refine Set.eq_univ_of_forall fun z ↦ ?_; obtain ⟨n, hn⟩ := hDcov z
        exact Set.mem_iUnion.mpr ⟨idx (enum n).1, Set.mem_iUnion₂.mpr ⟨n, rfl, hn⟩⟩
      · intro i j hij; refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
        obtain ⟨n₁, rfl, hn₁⟩ := Set.mem_iUnion₂.mp hzi
        obtain ⟨n₂, heq₂, hn₂⟩ := Set.mem_iUnion₂.mp hzj
        exact Set.disjoint_left.mp (hDdisj (m := n₁) (n := n₂) fun h ↦ hij (h ▸ heq₂)) hn₁ hn₂
    · have hZe : IsEmpty Z := ⟨fun z ↦ by
        have := ht_cov (Set.mem_univ z); rw [Set.not_nonempty_iff_eq_empty.mp hte] at this
        simp at this⟩
      exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClopen_empty, fun z _ ↦ hZe.elim z⟩,
        Set.eq_univ_of_forall fun z ↦ hZe.elim z, fun _ _ _ ↦ Set.empty_disjoint _⟩
  obtain ⟨W_Z, hWZ_props⟩ := hex_WZ
  have hr : ∀ i : ℕ, ∀ z : Z, z ∈ W_Z i → ∃ r > (0 : ℝ), Metric.ball z.1 r ⊆ (V i).1 ∧
      ∀ j ≠ i, ∀ w : Z, w ∈ W_Z j → w.1 ∉ Metric.ball z.1 r := fun i z hzi ↦ by
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp (hWZ_props.1 i).1.isOpen
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hOo.inter (V i).2) z.1
      ⟨(hOeq.symm ▸ hzi : z ∈ Subtype.val ⁻¹' O), (hWZ_props.1 i).2 hzi⟩
    exact ⟨r, hr_pos, fun _ hx ↦ (hball hx).2, fun j hij w hwj hwb ↦
      Set.disjoint_left.mp (hWZ_props.2.2 hij.symm) (hOeq ▸ (hball hwb).1) hwj⟩
  let rad (i : ℕ) (z : Z) : ℝ := if h : z ∈ W_Z i then (hr i z h).choose else 0
  have hrad_pos : ∀ i (z : Z) (hz : z ∈ W_Z i), 0 < rad i z := fun i z hz ↦ by
    dsimp only [rad]; rw [dite_eq_left hz]; exact (hr i z hz).choose_spec.1
  have hrad_sub : ∀ i (z : Z) (hz : z ∈ W_Z i), Metric.ball z.1 (rad i z) ⊆ (V i).1 :=
    fun i z hz ↦ by dsimp only [rad]; rw [dite_eq_left hz]; exact (hr i z hz).choose_spec.2.1
  have hrad_disj : ∀ i (z : Z) (hz : z ∈ W_Z i),
      ∀ j ≠ i, ∀ w : Z, w ∈ W_Z j → w.1 ∉ Metric.ball z.1 (rad i z) := fun i z hz ↦ by
    dsimp only [rad]; rw [dite_eq_left hz]; exact (hr i z hz).choose_spec.2.2
  let W : ℕ → OpenSets X := fun i ↦
    ⟨⋃ z ∈ W_Z i, Metric.ball z.1 (rad i z / 2),
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball⟩
  refine ⟨W, fun i ↦ Set.iUnion₂_subset fun z hz ↦
    (Metric.ball_subset_ball (by linarith [hrad_pos i z hz])).trans (hrad_sub i z hz), ?_,
    fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨hxW, hxY⟩; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxW
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hxi
      exact ⟨Set.mem_iUnion.mpr ⟨i, (Metric.ball_subset_ball
        (by linarith [hrad_pos i z hz])).trans (hrad_sub i z hz) hxz⟩, hxY⟩
    · intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hWZ_props.2.1 ▸ Set.mem_univ (⟨x, hx⟩ : Z))
      exact ⟨Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨⟨x, hx⟩, hxi,
        Metric.mem_ball_self (half_pos (hrad_pos i ⟨x, hx⟩ hxi))⟩⟩, hx.2⟩
  · obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hxi; obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hxj
    rw [Metric.mem_ball] at hxz hxw
    rcases le_total (rad i z) (rad j w) with hle | hle
    · exact hrad_disj j w hw i hij z hz (Metric.mem_ball.mpr
        (by have := dist_triangle z.1 x w.1; rw [dist_comm x z.1] at hxz; linarith))
    · exact hrad_disj i z hz j hij.symm w hw (Metric.mem_ball.mpr
        (by have := dist_triangle w.1 x z.1; rw [dist_comm x w.1] at hxw; linarith))

/-- Domain characterization of `zdShrinkOp` under `∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem mem_zdShrinkOp_dom_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    {V : ℕ → OpenSets X} {Y : {Y : Set X // Y ∈ Yset}} :
    (V, Y) ∈ (zdShrinkOp M δY).dom ↔ Y.1 ⊆ ⋃ i : ℕ, (V i).1 := by
  refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hcov ↦ ?_⟩
  obtain ⟨W, hWsub, hWeq, hWdisj⟩ :=
    (zdCoverShrinkOp_dom_eq_univ (M := M) (δY := δY) hdim).symm ▸ Set.mem_univ (V, Y)
  refine ⟨W, hcov, hWsub, fun y hy ↦ ?_, hWdisj⟩
  have hy' : y ∈ (⋃ i : ℕ, (V i).1) ∩ Y.1 := ⟨hcov hy, hy⟩
  rw [← hWeq] at hy'; exact hy'.1

end DomainNonemptiness

end Papers.arxiv_1801_10280

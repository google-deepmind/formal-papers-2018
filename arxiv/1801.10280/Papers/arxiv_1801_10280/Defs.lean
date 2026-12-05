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

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.WeihrauchDegree.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Computability.Primrec.FiniteSet

import Mathlib.Topology.MetricSpace.PiNat

/-!
# Core Definitions for Dugundji Systems and Effective Zero-Dimensionality

This module formalizes the foundational definitions of Section 2 of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`):

- Computable reducibility `RepLe`, representation meet `repInf`, and multi-valued problem
  computability `IsComputableProblem` on canonical `Weihrauch.Representation` and
  `Weihrauch.Problem`.
- Basis numberings `BasisNumbering`, formal inclusions (Definition 1, axioms 1–3), refined
  inclusions, computable topological spaces `ComputableTopSpace`, standard unpadded point
  representations `stdUnpaddedRep`, and open/closed/clopen hyperspace representations
  (`openSetRep`, `closedSetRep`, `clopenSetRep`).
- Computable metric spaces `ComputableMetricSpace`, Cauchy representation `cauchyRep`,
  positive-rational numbering `posRatNum` / `posRatCode`, standard open/closed ball numberings
  `stdBallNum` / `stdClosedBallNum`, standard ball formal inclusion `stdBallFormalIncl`,
  range representation `rangeRep`, extended lower-real representation `erealLowerRep`,
  lower-real representation `realLowerRep`, and compact-set cover representations
  `coverRep` (`δ_cover`) and `minCoverRep` (`δ_{min-cover}`).

## Source correspondence

- `short5crev2.tex`, Section 2:
  - Definition 1 (L479–498): `BasisNumbering`, `IsFormalInclusion`, `FormalInclAx1`,
    `FormalInclAx2`, `FormalInclAx3`, `IsRefinedInclusion`, `ComputableTopSpace`.
  - L499–685: `ComputableMetricSpace`, `cauchyRep`, `posRatNum`, `posRatCode`, `stdBallNum`,
    `stdClosedBallNum`, `stdBallFormalIncl`, `openSetRep`, `closedSetRep`, `clopenSetRep`,
    `inducedBasisNum`, `rangeRep`, `erealLowerRep`, `realLowerRep`, `setDistEReal`,
    `coverRep`, `minCoverRep`.
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Computable reducibility and multi-valued computability -/

section ReducibilityAndMulti

/-- Computable reducibility `δ₁ ≤ δ₂` between representations of the same type `X`:
there exists a Type-2 computable realizer of `id_X` from `δ₁` to `δ₂`. -/
def RepLe {X : Type*} (δ₁ δ₂ : Representation X) : Prop :=
  IsComputableMap δ₁ δ₂ (PFun.id X)

/-- Definitional equality for `RepLe`. -/
theorem repLe_def {X : Type*} (δ₁ δ₂ : Representation X) :
    RepLe δ₁ δ₂ = IsComputableMap δ₁ δ₂ (PFun.id X) := by rfl

/-- Unfolding equivalence for `RepLe`. -/
@[simp] theorem repLe_iff {X : Type*} {δ₁ δ₂ : Representation X} :
    RepLe δ₁ δ₂ ↔ IsComputableMap δ₁ δ₂ (PFun.id X) := Iff.rfl

/-- Reflexivity of `RepLe`. -/
theorem RepLe.refl {X : Type*} (δ : Representation X) : RepLe δ δ :=
  IsComputableMap.id δ

/-- Transitivity of `RepLe`. -/
theorem RepLe.trans {X : Type*} {δ₁ δ₂ δ₃ : Representation X}
    (h₁ : RepLe δ₁ δ₂) (h₂ : RepLe δ₂ δ₃) : RepLe δ₁ δ₃ := by
  have h := h₂.comp h₁
  rwa [PFun.id_comp] at h

/-- Pointwise realizer characterization of `RepLe δ₁ δ₂`. -/
theorem repLe_iff_exists_realizer {X : Type*} {δ₁ δ₂ : Representation X} :
    RepLe δ₁ δ₂ ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
        ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ δ₁ p → ∃ q ∈ F p, x ∈ δ₂ q := by
  simp only [repLe_iff, isComputableMap_iff, isRealizer_iff, PFun.id_apply, Part.mem_some_iff]
  constructor
  · rintro ⟨F, hF, hreal⟩
    exact ⟨F, hF, fun p x hxp ↦ hreal hxp rfl⟩
  · rintro ⟨F, hF, hreal⟩
    exact ⟨F, hF, fun p x y hxp hy ↦ hy ▸ hreal hxp⟩

/-- Computable meet (conjunction) `δ₁ ⊓ δ₂` of two representations of `X`, naming `x` by
interleaving a `δ₁`-name and a `δ₂`-name of `x`. -/
noncomputable def repInf {X : Type*} (δ₁ δ₂ : Representation X) : Representation X where
  toPFun w :=
    ⟨∃ x : X, x ∈ δ₁ (evenSubseq w) ∧ x ∈ δ₂ (oddSubseq w),
      fun h ↦ Classical.choose h⟩
  surjective x := by
    obtain ⟨u, hu⟩ := δ₁.exists_mem x
    obtain ⟨v, hv⟩ := δ₂.exists_mem x
    have hdom : ∃ x', x' ∈ δ₁ (evenSubseq (interleaveSeq u v)) ∧
        x' ∈ δ₂ (oddSubseq (interleaveSeq u v)) := ⟨x, by simpa using hu, by simpa using hv⟩
    exact ⟨interleaveSeq u v, hdom,
      Part.mem_unique (Classical.choose_spec hdom).1 (by simpa using hu)⟩

/-- Definitional equality for `repInf`. -/
theorem repInf_apply_def {X : Type*} (δ₁ δ₂ : Representation X) (w : ℕ → ℕ) :
    repInf δ₁ δ₂ w =
      ⟨∃ x : X, x ∈ δ₁ (evenSubseq w) ∧ x ∈ δ₂ (oddSubseq w),
        fun h ↦ Classical.choose h⟩ := by rfl

/-- Membership characterization for `repInf δ₁ δ₂`. -/
@[simp] theorem mem_repInf_iff {X : Type*} {δ₁ δ₂ : Representation X}
    {w : ℕ → ℕ} {x : X} :
    x ∈ repInf δ₁ δ₂ w ↔ x ∈ δ₁ (evenSubseq w) ∧ x ∈ δ₂ (oddSubseq w) := by
  rw [repInf_apply_def, Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · rintro ⟨h₁, h₂⟩
    have hdom : ∃ x', x' ∈ δ₁ (evenSubseq w) ∧ x' ∈ δ₂ (oddSubseq w) := ⟨x, h₁, h₂⟩
    exact ⟨hdom, Part.mem_unique (Classical.choose_spec hdom).1 h₁⟩

/-- A multi-valued computational problem `P : Problem X Y` is computable if it admits a Type-2
computable partial realizer. -/
def IsComputableProblem {X Y : Type*} (P : Problem X Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ P.IsPartialRealizer F

/-- Definitional equality for `IsComputableProblem`. -/
theorem isComputableProblem_def {X Y : Type*} (P : Problem X Y) :
    IsComputableProblem P =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ P.IsPartialRealizer F := by rfl

/-- Unfolding equivalence for `IsComputableProblem`. -/
@[simp] theorem isComputableProblem_iff {X Y : Type*} {P : Problem X Y} :
    IsComputableProblem P ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ P.IsPartialRealizer F := Iff.rfl

/-- For a partial function `f : X →. Y`, `IsComputableProblem (Problem.ofPFun δX δY f)` coincides
with `IsComputableMap δX δY f`. -/
theorem isComputableProblem_ofPFun_iff {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} :
    IsComputableProblem (Problem.ofPFun δX δY f) ↔ IsComputableMap δX δY f := by
  simp only [isComputableProblem_iff, Problem.isPartialRealizer_ofPFun_iff, isComputableMap_iff]

/-- If `f ≤_W g` and `g` is computable, then `f` is computable. -/
theorem IsComputableProblem.of_weihrauchReducible {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V}
    (hred : WeihrauchReducible f g) (hg : IsComputableProblem g) :
    IsComputableProblem f := by
  obtain ⟨H, K, hH, hK, hHK⟩ := hred
  obtain ⟨G, hG, hrealG⟩ := hg
  have hrealF := hHK G hrealG
  have hGH : IsType2Computable (fun p ↦ (H p).bind G) := hG.comp hH
  have hpair : IsType2Computable
      (fun p ↦ (PFun.id (ℕ → ℕ) p).bind fun q₁ ↦
        ((H p).bind G).map fun q₂ ↦ pairStream q₁ q₂) :=
    IsType2Computable.pair IsType2Computable.id hGH
  have hfinal := hK.comp hpair
  have heq : (fun p ↦ ((PFun.id (ℕ → ℕ) p).bind fun q₁ ↦
      ((H p).bind G).map fun q₂ ↦ pairStream q₁ q₂).bind K) =
      (fun p ↦ (H p).bind fun hp ↦ (G hp).bind fun r ↦ K (pairStream p r)) := by
    funext p
    refine Part.ext fun q ↦ ?_
    constructor
    · intro hq
      obtain ⟨w, hw, hqw⟩ := Part.mem_bind_iff.mp hq
      obtain ⟨p', hp', hwp⟩ := Part.mem_bind_iff.mp hw
      obtain rfl : p' = p := Part.mem_some_iff.mp hp'
      obtain ⟨r, hr, rfl⟩ := (Part.mem_map_iff _).mp hwp
      obtain ⟨hp, hhp, hgr⟩ := Part.mem_bind_iff.mp hr
      exact Part.mem_bind_iff.mpr ⟨hp, hhp, Part.mem_bind_iff.mpr ⟨r, hgr, hqw⟩⟩
    · intro hq
      obtain ⟨hp, hhp, hq1⟩ := Part.mem_bind_iff.mp hq
      obtain ⟨r, hgr, hqr⟩ := Part.mem_bind_iff.mp hq1
      exact Part.mem_bind_iff.mpr ⟨pairStream p r,
        Part.mem_bind_iff.mpr ⟨p, Part.mem_some p,
          (Part.mem_map_iff _).mpr ⟨r, Part.mem_bind_iff.mpr ⟨hp, hhp, hgr⟩, rfl⟩⟩, hqr⟩
  rw [heq] at hfinal
  exact ⟨_, hfinal, hrealF⟩

/-- If `f ≤_{sW} g` and `g` is computable, then `f` is computable. -/
theorem IsComputableProblem.of_strongWeihrauchReducible {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V}
    (hred : StrongWeihrauchReducible f g) (hg : IsComputableProblem g) :
    IsComputableProblem f :=
  hg.of_weihrauchReducible hred.weihrauchReducible

end ReducibilityAndMulti

/-! ### Basis numberings and formal inclusions (Section 2, Definition 1) -/

section BasisAndFormalInclusion

/-- A total numbering `α : ℕ → Set X` of a countable basis for a topological space `(X, T)`. -/
structure BasisNumbering (X : Type*) [TopologicalSpace X] where
  /-- The basis numbering `α : ℕ → Set X`. -/
  toFun : ℕ → Set X
  /-- Every numbered set is open. -/
  isOpen_apply : ∀ n, IsOpen (toFun n)
  /-- The image of `α` is a topological basis of `X`. -/
  isTopologicalBasis_range : TopologicalSpace.IsTopologicalBasis (Set.range toFun)

instance {X : Type*} [TopologicalSpace X] : CoeFun (BasisNumbering X) (fun _ ↦ ℕ → Set X) :=
  ⟨BasisNumbering.toFun⟩

/-- Formal inclusion `rel ⊆ ℕ × ℕ` of basis numbering `α` with respect to `β`:
`a ⊏ b → α a ⊆ β b` (Definition 1). -/
def IsFormalInclusion {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃a b : ℕ⦄, rel a b → α a ⊆ β b

/-- Definitional equality for `IsFormalInclusion`. -/
theorem isFormalInclusion_def {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) :
    IsFormalInclusion α β rel = ∀ ⦃a b : ℕ⦄, rel a b → α a ⊆ β b := by rfl

/-- Unfolding equivalence for `IsFormalInclusion`. -/
@[simp] theorem isFormalInclusion_iff {X : Type*} {α β : ℕ → Set X} {rel : ℕ → ℕ → Prop} :
    IsFormalInclusion α β rel ↔ ∀ ⦃a b : ℕ⦄, rel a b → α a ⊆ β b := Iff.rfl

/-- Axiom (1) of Definition 1 (Axiom 1, L483–484):
every `x ∈ β b` lies in `α a` for some `a ⊏ b`. -/
def FormalInclAx1 {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) : Prop :=
  ∀ b : ℕ, ∀ x : X, x ∈ β b → ∃ a : ℕ, x ∈ α a ∧ rel a b

/-- Definitional equality for `FormalInclAx1`. -/
theorem formalInclAx1_def {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) :
    FormalInclAx1 α β rel = ∀ b : ℕ, ∀ x : X, x ∈ β b → ∃ a : ℕ, x ∈ α a ∧ rel a b := by rfl

/-- Unfolding equivalence for `FormalInclAx1`. -/
@[simp] theorem formalInclAx1_iff {X : Type*} {α β : ℕ → Set X} {rel : ℕ → ℕ → Prop} :
    FormalInclAx1 α β rel ↔ ∀ b : ℕ, ∀ x : X, x ∈ β b → ∃ a : ℕ, x ∈ α a ∧ rel a b := Iff.rfl

/-- Axiom (2) of Definition 1 (Axiom 2, L485–487):
for every open `U` and `x ∈ β b ∩ U`, there exists `a ⊏ b` with `x ∈ α a ⊆ U`. -/
def FormalInclAx2 {X : Type*} [TopologicalSpace X] (α β : ℕ → Set X)
    (rel : ℕ → ℕ → Prop) : Prop :=
  ∀ b : ℕ, ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ β b ∩ U →
    ∃ a : ℕ, x ∈ α a ∧ α a ⊆ U ∧ rel a b

/-- Definitional equality for `FormalInclAx2`. -/
theorem formalInclAx2_def {X : Type*} [TopologicalSpace X] (α β : ℕ → Set X)
    (rel : ℕ → ℕ → Prop) :
    FormalInclAx2 α β rel =
      ∀ b : ℕ, ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ β b ∩ U →
        ∃ a : ℕ, x ∈ α a ∧ α a ⊆ U ∧ rel a b := by rfl

/-- Axiom (3) of Definition 1 (Axiom 3, L488–490):
every `x ∈ β a ∩ β b` lies in `α c` for some `c` with `c ⊏ a` and `c ⊏ b`. -/
def FormalInclAx3 {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) : Prop :=
  ∀ a b : ℕ, ∀ x : X, x ∈ β a ∩ β b → ∃ c : ℕ, x ∈ α c ∧ rel c a ∧ rel c b

/-- Definitional equality for `FormalInclAx3`. -/
theorem formalInclAx3_def {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) :
    FormalInclAx3 α β rel =
      ∀ a b : ℕ, ∀ x : X, x ∈ β a ∩ β b → ∃ c : ℕ, x ∈ α c ∧ rel c a ∧ rel c b := by rfl

/-- Unfolding equivalence for `FormalInclAx3`. -/
@[simp] theorem formalInclAx3_iff {X : Type*} {α β : ℕ → Set X} {rel : ℕ → ℕ → Prop} :
    FormalInclAx3 α β rel ↔
      ∀ a b : ℕ, ∀ x : X, x ∈ β a ∩ β b → ∃ c : ℕ, x ∈ α c ∧ rel c a ∧ rel c b := Iff.rfl

/-- A formal inclusion satisfying Axiom (1) is a *refined inclusion* (Definition 1). -/
def IsRefinedInclusion {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) : Prop :=
  IsFormalInclusion α β rel ∧ FormalInclAx1 α β rel

/-- Definitional equality for `IsRefinedInclusion`. -/
theorem isRefinedInclusion_def {X : Type*} (α β : ℕ → Set X) (rel : ℕ → ℕ → Prop) :
    IsRefinedInclusion α β rel = (IsFormalInclusion α β rel ∧ FormalInclAx1 α β rel) := by rfl

/-- Unfolding equivalence for `IsRefinedInclusion`. -/
@[simp] theorem isRefinedInclusion_iff {X : Type*} {α β : ℕ → Set X} {rel : ℕ → ℕ → Prop} :
    IsRefinedInclusion α β rel ↔ IsFormalInclusion α β rel ∧ FormalInclAx1 α β rel := Iff.rfl

/-- Axiom (3) implies Axiom (1) for any `α, β, rel`. -/
theorem FormalInclAx3.ax1 {X : Type*} {α β : ℕ → Set X} {rel : ℕ → ℕ → Prop}
    (h : FormalInclAx3 α β rel) : FormalInclAx1 α β rel := by
  intro b x hx
  obtain ⟨c, hxc, hc, _⟩ := h b b x ⟨hx, hx⟩
  exact ⟨c, hxc, hc⟩

/-- Axiom (2) implies Axiom (1) for any `α, β, rel`. -/
theorem FormalInclAx2.ax1 {X : Type*} [TopologicalSpace X] {α β : ℕ → Set X}
    {rel : ℕ → ℕ → Prop} (h : FormalInclAx2 α β rel) : FormalInclAx1 α β rel := by
  intro b x hx
  obtain ⟨a, hxa, _, hab⟩ := h b x Set.univ isOpen_univ ⟨hx, trivial⟩
  exact ⟨a, hxa, hab⟩

/-- Axiom (3) implies Axiom (2) when `β` is a basis numbering and `rel` is a formal inclusion. -/
theorem FormalInclAx3.ax2 {X : Type*} [TopologicalSpace X] {α : ℕ → Set X}
    {β : BasisNumbering X} {rel : ℕ → ℕ → Prop}
    (hform : IsFormalInclusion α β rel) (h3 : FormalInclAx3 α β rel) :
    FormalInclAx2 α β rel := by
  intro b x U hU ⟨hxb, hxU⟩
  obtain ⟨V, ⟨b', rfl⟩, hxb', hb'U⟩ := β.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
  obtain ⟨c, hxc, hcb, hcb'⟩ := h3 b b' x ⟨hxb, hxb'⟩
  exact ⟨c, hxc, (hform hcb').trans hb'U, hcb⟩

/-- A binary relation `rel : ℕ → ℕ → Prop` is c.e. when its uncurried predicate is `REPred`. -/
def IsCERel (rel : ℕ → ℕ → Prop) : Prop :=
  REPred fun p : ℕ × ℕ ↦ rel p.1 p.2

/-- Definitional equality for `IsCERel`. -/
theorem isCERel_def (rel : ℕ → ℕ → Prop) :
    IsCERel rel = REPred fun p : ℕ × ℕ ↦ rel p.1 p.2 := by rfl

/-- Unfolding equivalence for `IsCERel`. -/
@[simp] theorem isCERel_iff {rel : ℕ → ℕ → Prop} :
    IsCERel rel ↔ REPred fun p : ℕ × ℕ ↦ rel p.1 p.2 := Iff.rfl

/-- A *computable topological space* `(X, T, α)` (Definition 1): a `T₀` space with a
basis numbering `α` admitting a c.e. formal inclusion `sqsubset` of `α` w.r.t. `α` satisfying
Axiom (3). -/
structure ComputableTopSpace (X : Type*) [TopologicalSpace X] [T0Space X] where
  /-- The basis numbering `α : ℕ → Set X`. -/
  basis : BasisNumbering X
  /-- The c.e. formal inclusion `⊏` of `basis` with respect to itself. -/
  sqsubset : ℕ → ℕ → Prop
  /-- `sqsubset` is computably enumerable. -/
  isCE_sqsubset : IsCERel sqsubset
  /-- `sqsubset` is a formal inclusion of `basis` with respect to itself. -/
  isFormalIncl : IsFormalInclusion basis basis sqsubset
  /-- `sqsubset` satisfies Axiom (3). -/
  ax3 : FormalInclAx3 basis basis sqsubset

/-- The standard unpadded point representation `δ_X` of a `T₀` space `(X, T)` induced by a basis
numbering `α`: `p` names `x` iff `{p i | i ∈ ℕ} = {a | x ∈ α a}`. -/
noncomputable def stdUnpaddedRep {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) : Representation X where
  toPFun p :=
    ⟨∃ x : X, ∀ a : ℕ, x ∈ α a ↔ a ∈ Set.range p,
      fun h ↦ Classical.choose h⟩
  surjective x := by
    classical
    obtain ⟨U, ⟨a₀, rfl⟩, ha₀, _⟩ :=
      α.isTopologicalBasis_range.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let p : ℕ → ℕ := fun n ↦ if x ∈ α n then n else a₀
    have hrange : ∀ a : ℕ, x ∈ α a ↔ a ∈ Set.range p := by
      intro a
      constructor
      · intro hxa; exact ⟨a, by simp [p, hxa]⟩
      · rintro ⟨n, rfl⟩; dsimp only [p]; split_ifs with hxn
        · exact hxn
        · exact ha₀
    have hdom : ∃ y : X, ∀ a : ℕ, y ∈ α a ↔ a ∈ Set.range p := ⟨x, hrange⟩
    refine ⟨p, hdom, ?_⟩
    apply Inseparable.eq
    rw [inseparable_iff_forall_isOpen]
    intro V hV
    have hy := Classical.choose_spec hdom
    constructor <;> intro hmem
    · obtain ⟨W, ⟨a, rfl⟩, hya, haV⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hmem hV
      exact haV ((hrange a).mpr ((hy a).mp hya))
    · obtain ⟨W, ⟨a, rfl⟩, hxa, haV⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hmem hV
      exact haV ((hy a).mpr ((hrange a).mp hxa))

/-- Characterization of `x ∈ stdUnpaddedRep α p`: the range of `p` is `{a | x ∈ α a}`. -/
@[simp] theorem mem_stdUnpaddedRep_iff {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} {p : ℕ → ℕ} {x : X} :
    x ∈ stdUnpaddedRep α p ↔ ∀ a : ℕ, x ∈ α a ↔ a ∈ Set.range p := by
  change (∃ h : ∃ y : X, ∀ a, y ∈ α a ↔ a ∈ Set.range p, Classical.choose h = x) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hx
    have hdom : ∃ y : X, ∀ a, y ∈ α a ↔ a ∈ Set.range p := ⟨x, hx⟩
    refine ⟨hdom, ?_⟩
    apply Inseparable.eq
    rw [inseparable_iff_forall_isOpen]
    intro V hV
    have hy := Classical.choose_spec hdom
    constructor <;> intro hmem
    · obtain ⟨W, ⟨a, rfl⟩, hya, haV⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hmem hV
      exact haV ((hx a).mpr ((hy a).mp hya))
    · obtain ⟨W, ⟨a, rfl⟩, hxa, haV⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hmem hV
      exact haV ((hy a).mpr ((hx a).mp hxa))

/-- Shift of a numbering `α : ℕ → Set X`: `α' 0 = ∅` and `α' (n + 1) = α n`
(Section 3, L1058–1060). -/
def shiftNum {X : Type*} (α : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => α n

/-- Value of `shiftNum α` at `0`. -/
@[simp] theorem shiftNum_zero {X : Type*} (α : ℕ → Set X) : shiftNum α 0 = ∅ := by
  rfl

/-- Value of `shiftNum α` at `n + 1`. -/
@[simp] theorem shiftNum_succ {X : Type*} (α : ℕ → Set X) (n : ℕ) :
    shiftNum α (n + 1) = α n := by
  rfl

/-- The open subset encoded by a stream `p : ℕ → ℕ` under basis numbering `α`:
`⋃ {α (p i - 1) | p i ≥ 1} = ⋃ i, shiftNum α (p i)`. -/
def openSetOfName {X : Type*} (α : ℕ → Set X) (p : ℕ → ℕ) : Set X :=
  ⋃ i : ℕ, shiftNum α (p i)

/-- Definitional equality for `openSetOfName`. -/
theorem openSetOfName_def {X : Type*} (α : ℕ → Set X) (p : ℕ → ℕ) :
    openSetOfName α p = ⋃ i : ℕ, shiftNum α (p i) := by rfl

/-- Pointwise membership in `openSetOfName α p`. -/
@[simp] theorem mem_openSetOfName_iff {X : Type*} {α : ℕ → Set X} {p : ℕ → ℕ} {x : X} :
    x ∈ openSetOfName α p ↔ ∃ i : ℕ, 1 ≤ p i ∧ x ∈ α (p i - 1) := by
  simp only [openSetOfName, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    cases hpi : p i with
    | zero => rw [hpi, shiftNum_zero] at hi; exact False.elim hi
    | succ k =>
      rw [hpi, shiftNum_succ] at hi
      refine ⟨i, by omega, ?_⟩
      simpa [hpi] using hi
  · rintro ⟨i, hge, hx⟩
    refine ⟨i, ?_⟩
    cases hpi : p i with
    | zero => omega
    | succ k =>
      rw [hpi] at hx
      simpa [shiftNum_succ] using hx

/-- `openSetOfName α p` is open whenever every `α n` is open. -/
theorem isOpen_openSetOfName {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (p : ℕ → ℕ) : IsOpen (openSetOfName α p) := by
  refine isOpen_iUnion fun i ↦ ?_
  cases p i with
  | zero => exact isOpen_empty
  | succ k => exact α.isOpen_apply k

/-- The hyperspace of open subsets `Σ⁰₁(X)` (`{U : Set X // IsOpen U}`). -/
abbrev OpenSets (X : Type*) [TopologicalSpace X] := {U : Set X // IsOpen U}

/-- The hyperspace of closed subsets `Π⁰₁(X)` = `A(X)` (`{A : Set X // IsClosed A}`). -/
abbrev ClosedSets (X : Type*) [TopologicalSpace X] := {A : Set X // IsClosed A}

/-- The hyperspace of clopen subsets `Δ⁰₁(X)` (`{U : Set X // IsClopen U}`). -/
abbrev ClopenSets (X : Type*) [TopologicalSpace X] := {U : Set X // IsClopen U}

/-- The hyperspace of compact subsets `K(X)` (`{K : Set X // IsCompact K}`). -/
abbrev CompactSets (X : Type*) [TopologicalSpace X] := {K : Set X // IsCompact K}

/-- The representation `δ_{Σ⁰₁}` of `OpenSets X` induced by a basis numbering `α`:
`p ↦ ⋃ {α (p i - 1) | p i ≥ 1}` (Section 2, L540). -/
def openSetRep {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    Representation (OpenSets X) :=
  Representation.ofTotal (fun p ↦ ⟨openSetOfName α p, isOpen_openSetOfName α p⟩) fun ⟨U, hU⟩ ↦ by
    classical
    let p : ℕ → ℕ := fun n ↦ if α n ⊆ U then n + 1 else 0
    refine ⟨p, Subtype.ext ?_⟩
    ext x
    simp only [mem_openSetOfName_iff]
    constructor
    · rintro ⟨i, hge, hxi⟩
      dsimp only [p] at hge hxi
      split_ifs at hge hxi with hsub
      · exact hsub hxi
      · omega
    · intro hxU
      obtain ⟨V, ⟨a, rfl⟩, hxa, haU⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
      exact ⟨a, by simp [p, haU], by simpa [p, haU] using hxa⟩

/-- Membership characterization for `openSetRep α`. -/
@[simp] theorem mem_openSetRep_iff {X : Type*} [TopologicalSpace X] {α : BasisNumbering X}
    {p : ℕ → ℕ} {U : OpenSets X} :
    U ∈ openSetRep α p ↔ U.1 = openSetOfName α p := by
  have h : (openSetRep α).IsName p U ↔
      (⟨openSetOfName α p, isOpen_openSetOfName α p⟩ : OpenSets X) = U :=
    Representation.isName_ofTotal_iff _ _
  exact h.trans (eq_comm.trans Subtype.ext_iff)

/-- The negative representation `δ_{Π⁰₁}` of `ClosedSets X` induced by `α`:
`p` names closed `A` iff `p` is an `openSetRep α`-name of `Aᶜ` (Section 2, L642). -/
def closedSetRep {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    Representation (ClosedSets X) :=
  Representation.ofTotal (fun p ↦ ⟨(openSetOfName α p)ᶜ, (isOpen_openSetOfName α p).isClosed_compl⟩)
    fun ⟨A, hA⟩ ↦ by
      obtain ⟨p, hp⟩ := (openSetRep α).exists_mem ⟨Aᶜ, hA.isOpen_compl⟩
      rw [mem_openSetRep_iff] at hp
      refine ⟨p, Subtype.ext ?_⟩
      change (openSetOfName α p)ᶜ = A
      rw [← hp, compl_compl]

/-- Membership characterization for `closedSetRep α`. -/
@[simp] theorem mem_closedSetRep_iff {X : Type*} [TopologicalSpace X] {α : BasisNumbering X}
    {p : ℕ → ℕ} {A : ClosedSets X} :
    A ∈ closedSetRep α p ↔ A.1 = (openSetOfName α p)ᶜ := by
  have h : (closedSetRep α).IsName p A ↔
      (⟨(openSetOfName α p)ᶜ, (isOpen_openSetOfName α p).isClosed_compl⟩ : ClosedSets X) = A :=
    Representation.isName_ofTotal_iff _ _
  exact h.trans (eq_comm.trans Subtype.ext_iff)

/-- Representation `δ_{Δ⁰₁}` of clopen sets `ClopenSets X` naming `U` by interleaving an
`openSetRep α`-name of `U` and a `closedSetRep α`-name of `U`. -/
def clopenSetRep {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    Representation (ClopenSets X) where
  toPFun w :=
    ⟨openSetOfName α (evenSubseq w) = (openSetOfName α (oddSubseq w))ᶜ,
      fun h ↦ ⟨openSetOfName α (evenSubseq w),
        ⟨h ▸ (isOpen_openSetOfName α (oddSubseq w)).isClosed_compl,
          isOpen_openSetOfName α (evenSubseq w)⟩⟩⟩
  surjective := fun ⟨U, hU⟩ ↦ by
    obtain ⟨p, hp⟩ := (openSetRep α).exists_mem ⟨U, hU.isOpen⟩
    obtain ⟨q, hq⟩ := (closedSetRep α).exists_mem ⟨U, hU.isClosed⟩
    rw [mem_openSetRep_iff] at hp
    rw [mem_closedSetRep_iff] at hq
    refine ⟨interleaveSeq p q, ?_, ?_⟩
    · simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact hp.symm.trans hq
    · ext x
      simp only [evenSubseq_interleaveSeq]
      rw [← hp]

/-- Membership characterization for `clopenSetRep α`. -/
@[simp] theorem mem_clopenSetRep_iff {X : Type*} [TopologicalSpace X] {α : BasisNumbering X}
    {w : ℕ → ℕ} {U : ClopenSets X} :
    U ∈ clopenSetRep α w ↔
      U.1 = openSetOfName α (evenSubseq w) ∧ U.1 = (openSetOfName α (oddSubseq w))ᶜ := by
  change (∃ h : openSetOfName α (evenSubseq w) = (openSetOfName α (oddSubseq w))ᶜ,
    (⟨openSetOfName α (evenSubseq w), _⟩ : ClopenSets X) = U) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁.symm.trans h₂, Subtype.ext h₁.symm⟩

/-- Induced basis numbering `α_Y a = α a ∩ Y` on a subset `Y ⊆ X` (Section 2, L586). -/
def inducedBasisNum {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) (Y : Set X) :
    BasisNumbering Y where
  toFun a := (Subtype.val : Y → X) ⁻¹' α a
  isOpen_apply a := (α.isOpen_apply a).preimage continuous_subtype_val
  isTopologicalBasis_range := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨a, rfl⟩; exact (α.isOpen_apply a).preimage continuous_subtype_val
    · intro y U hyU hU
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨W, ⟨a, rfl⟩, hya, haV⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hyU hV
      exact ⟨(Subtype.val : Y → X) ⁻¹' α a, ⟨a, rfl⟩, hya, fun z hz ↦ haV hz⟩

/-- Evaluation of `inducedBasisNum` at `a`. -/
@[simp] theorem inducedBasisNum_apply {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) (Y : Set X) (a : ℕ) :
    inducedBasisNum α Y a = (Subtype.val : Y → X) ⁻¹' α a := by rfl

end BasisAndFormalInclusion

/-! ### Computable metric spaces, standard balls, and hyperspaces (Section 2) -/

section ComputableMetricSpaces

/-- Standard total numbering `ν_{ℚ⁺} : ℕ → ℚ` of the positive rationals `ℚ⁺ = {q : ℚ | 0 < q}`,
defined by `n ↦ (n.unpair.1 + 1 : ℚ) / (n.unpair.2 + 1 : ℚ)`. -/
def posRatNum (n : ℕ) : ℚ :=
  ((n.unpair.1 + 1 : ℕ) : ℚ) / ((n.unpair.2 + 1 : ℕ) : ℚ)

/-- Definitional equality for `posRatNum`. -/
theorem posRatNum_def (n : ℕ) :
    posRatNum n = ((n.unpair.1 + 1 : ℕ) : ℚ) / ((n.unpair.2 + 1 : ℕ) : ℚ) := by rfl

/-- Every value of `posRatNum` is strictly positive. -/
theorem posRatNum_pos (n : ℕ) : (0 : ℚ) < posRatNum n := by
  unfold posRatNum
  positivity

/-- Computable right-inverse `posRatCode : ℚ → ℕ` sending positive `q = num/den` to
`Nat.pair (q.num.natAbs - 1) (q.den - 1)`. -/
def posRatCode (q : ℚ) : ℕ :=
  Nat.pair (q.num.natAbs - 1) (q.den - 1)

/-- Definitional equality for `posRatCode`. -/
theorem posRatCode_def (q : ℚ) : posRatCode q = Nat.pair (q.num.natAbs - 1) (q.den - 1) := by rfl

/-- `posRatCode` is a right inverse to `posRatNum` on positive rationals. -/
@[simp] theorem posRatNum_posRatCode {q : ℚ} (hq : 0 < q) : posRatNum (posRatCode q) = q := by
  unfold posRatNum posRatCode
  rw [Nat.unpair_pair]
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_pos : 0 < q.den := q.den_pos
  have hnat_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  rw [Nat.sub_add_cancel hnat_pos, Nat.sub_add_cancel hden_pos]
  have hcast : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hqcast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, hcast]
  rw [hqcast]
  exact Rat.num_div_den q

/-- Surjectivity of `posRatNum` onto `{q : ℚ | 0 < q}`. -/
theorem exists_posRatNum_eq {q : ℚ} (hq : 0 < q) : ∃ n : ℕ, posRatNum n = q :=
  ⟨posRatCode q, posRatNum_posRatCode hq⟩

/-- `posRatNum` is computable as a function `ℕ → ℚ`. -/
theorem computable_posRatNum : Computable posRatNum := by
  have h1 : Computable fun n : ℕ ↦ ((n.unpair.1 + 1 : ℕ) : ℚ) :=
    computable_rat_ofNat.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)).to_comp
  have h2 : Computable fun n : ℕ ↦ ((n.unpair.2 + 1 : ℕ) : ℚ) :=
    computable_rat_ofNat.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)).to_comp
  exact (computable_rat_div.comp h1 h2).of_eq fun _ ↦ rfl

/-- `posRatCode` is computable as a function `ℚ → ℕ`. -/
theorem computable_posRatCode : Computable posRatCode := by
  have h1 : Computable fun q : ℚ ↦ q.num.natAbs - 1 :=
    Primrec.pred.to_comp.comp (primrec_int_natAbs.to_comp.comp computable_rat_num)
  have h2 : Computable fun q : ℚ ↦ q.den - 1 :=
    Primrec.pred.to_comp.comp computable_rat_den
  have hpair : Computable fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2 :=
    (Primrec.encode (α := ℕ × ℕ)).to_comp
  exact (hpair.comp (h1.pair h2)).of_eq fun _ ↦ rfl

/-- A *computable metric space* `(X, d, ν)` (Section 2, L506–510): a nonempty metric space equipped
with a dense sequence `ν : ℕ → X` such that `(i, j) ↦ d (ν i) (ν j)` is computable into
`(ℝ, cauchyRepReal)`. -/
structure ComputableMetricSpace (X : Type*) [MetricSpace X] where
  /-- Dense total sequence `ν : ℕ → X`. -/
  denseSeq : ℕ → X
  /-- `denseSeq` has dense range in `X`. -/
  denseRange_denseSeq : DenseRange denseSeq
  /-- The distance matrix `(i, j) ↦ d (ν i) (ν j)` is computable. -/
  computable_dist : IsComputableMap (Representation.natRep.prod Representation.natRep)
    cauchyRepReal ((fun p : ℕ × ℕ ↦ dist (denseSeq p.1) (denseSeq p.2)) : ℕ × ℕ →. ℝ)

/-- Every `ComputableMetricSpace X` is `Nonempty` (since `ν 0 ∈ X`). -/
theorem ComputableMetricSpace.nonempty {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Nonempty X := ⟨M.denseSeq 0⟩

/-- Every `ComputableMetricSpace X` is separable. -/
theorem ComputableMetricSpace.separableSpace {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : SeparableSpace X :=
  ⟨⟨Set.range M.denseSeq, Set.countable_range M.denseSeq, M.denseRange_denseSeq⟩⟩

/-- The *cylindrification* of `ν : ℕ → X` is `⟨k, l⟩ ↦ ν k` (Section 3, L1491–1492). -/
def ComputableMetricSpace.cylindrify {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : ComputableMetricSpace X where
  denseSeq n := M.denseSeq n.unpair.1
  denseRange_denseSeq := by
    intro x
    have hsub : Set.range M.denseSeq ⊆ Set.range (fun n : ℕ ↦ M.denseSeq n.unpair.1) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨Nat.pair k 0, by simp⟩
    exact (closure_mono hsub) (M.denseRange_denseSeq x)
  computable_dist := by
    let proj : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1.unpair.1, p.2.unpair.1)
    have hproj : IsComputableMap (Representation.natRep.prod Representation.natRep)
        (Representation.natRep.prod Representation.natRep) (proj : ℕ × ℕ →. ℕ × ℕ) := by
      rw [isComputableMap_iff]
      have hget : Primrec₂ fun (u : List ℕ) (i : ℕ) ↦ (u[i]?).getD 0 :=
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
          (Primrec.const 0)).to₂
      have hF1 : IsType2Computable (fun w : ℕ → ℕ ↦
          Part.some (fun _ : ℕ ↦ (evenSubseq w 0).unpair.1)) := by
        refine IsType2Computable.of_req_out (req := fun _ _ ↦ 1)
          (out := fun u _ ↦ ((u[0]?).getD 0).unpair.1) (Computable.const 1).to₂
          ((Primrec.fst.comp Primrec.unpair).comp
            (hget.comp Primrec.fst (Primrec.const 0))).to_comp.to₂
          (fun _ _ _ _ _ ↦ rfl)
          (fun u v _ huv hlen ↦ by
            have h0 : 0 < u.length := by omega
            rw [List.getElem?_eq_getElem h0,
              List.getElem?_eq_getElem (lt_of_lt_of_le h0 huv.length_le), huv.getElem h0])
          fun w _ ↦ ⟨1, le_rfl, by
            rw [List.getElem?_eq_getElem (by simp), getElem_prefixWord]; rfl⟩
      have hF2 : IsType2Computable (fun w : ℕ → ℕ ↦
          Part.some (fun _ : ℕ ↦ (oddSubseq w 0).unpair.1)) := by
        refine IsType2Computable.of_req_out (req := fun _ _ ↦ 2)
          (out := fun u _ ↦ ((u[1]?).getD 0).unpair.1) (Computable.const 2).to₂
          ((Primrec.fst.comp Primrec.unpair).comp
            (hget.comp Primrec.fst (Primrec.const 1))).to_comp.to₂
          (fun _ _ _ _ _ ↦ rfl)
          (fun u v _ huv hlen ↦ by
            have h1 : 1 < u.length := by omega
            rw [List.getElem?_eq_getElem h1,
              List.getElem?_eq_getElem (lt_of_lt_of_le h1 huv.length_le), huv.getElem h1])
          fun w _ ↦ ⟨2, le_rfl, by
            rw [List.getElem?_eq_getElem (by simp), getElem_prefixWord]; rfl⟩
      have hp := IsType2Computable.pair hF1 hF2
      have hpeq : (fun w : ℕ → ℕ ↦
          (Part.some (fun _ : ℕ ↦ (evenSubseq w 0).unpair.1)).bind fun q₁ ↦
            (Part.some (fun _ : ℕ ↦ (oddSubseq w 0).unpair.1)).map fun q₂ ↦ pairStream q₁ q₂) =
          (fun w : ℕ → ℕ ↦ Part.some (interleaveSeq (fun _ ↦ (evenSubseq w 0).unpair.1)
            (fun _ ↦ (oddSubseq w 0).unpair.1))) := by
        funext w; simp [pairStream_eq_interleaveSeq]
      rw [hpeq] at hp
      refine ⟨_, hp, isRealizer_lift_iff.mpr fun w x hwx ↦ ?_⟩
      rw [Representation.mem_prod_iff, Representation.mem_natRep_iff,
        Representation.mem_natRep_iff] at hwx
      refine ⟨_, Part.mem_some _, ?_⟩
      rw [Representation.mem_prod_iff, Representation.mem_natRep_iff,
        Representation.mem_natRep_iff]
      rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨congrArg (fun n ↦ n.unpair.1) hwx.1, congrArg (fun n ↦ n.unpair.1) hwx.2⟩
    have hcomp := M.computable_dist.comp_total hproj
    exact hcomp

/-- Rapid Cauchy sequence predicate for a computable metric space `(X, d, ν)` (Section 2, L514):
`∀ i j, dist (ν (p i)) (ν (p j)) < 2 ^ (- (min i j : ℤ))`. -/
def ComputableMetricSpace.IsRapidCauchy {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, dist (M.denseSeq (p i)) (M.denseSeq (p j)) < (2 : ℝ) ^ (-(min i j : ℤ))

/-- Definitional equality for `IsRapidCauchy`. -/
theorem ComputableMetricSpace.isRapidCauchy_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ → ℕ) :
    M.IsRapidCauchy p =
      ∀ i j : ℕ, dist (M.denseSeq (p i)) (M.denseSeq (p j)) < (2 : ℝ) ^ (-(min i j : ℤ)) := by rfl

/-- Constant streams satisfy `IsRapidCauchy`. -/
theorem ComputableMetricSpace.isRapidCauchy_const {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (a : ℕ) : M.IsRapidCauchy (fun _ ↦ a) := by
  intro i j
  rw [dist_self]
  exact zpow_pos (by norm_num) _

/-- The Cauchy representation `ρ_ν` of `(X, d, ν)` (Section 2, L511–517):
`p` names `x` iff `p` is rapid Cauchy and `ν (p i) → x`. -/
noncomputable def ComputableMetricSpace.cauchyRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation X where
  toPFun p :=
    ⟨M.IsRapidCauchy p ∧ ∃ x : X, Filter.Tendsto (fun i ↦ M.denseSeq (p i)) Filter.atTop (𝓝 x),
      fun h ↦ Classical.choose h.2⟩
  surjective x := by
    classical
    have hex : ∀ i : ℕ, ∃ a : ℕ, dist (M.denseSeq a) x < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      intro i
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
      obtain ⟨y, ⟨a, rfl⟩, hya⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) _ hpos
      exact ⟨a, by rwa [dist_comm]⟩
    choose p hp using hex
    have hrc : M.IsRapidCauchy p := by
      intro i j
      have hi : (min i j : ℤ) ≤ i := by exact_mod_cast min_le_left i j
      have hj : (min i j : ℤ) ≤ j := by exact_mod_cast min_le_right i j
      have h1 : dist (M.denseSeq (p i)) x < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) :=
        (hp i).trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have h2 : dist x (M.denseSeq (p j)) < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) := by
        rw [dist_comm]
        exact (hp j).trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
      calc dist (M.denseSeq (p i)) (M.denseSeq (p j))
          ≤ dist (M.denseSeq (p i)) x + dist x (M.denseSeq (p j)) := dist_triangle _ _ _
        _ < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) :=
            add_lt_add h1 h2
        _ = (2 : ℝ) ^ (-(min i j : ℤ)) := by
            rw [show (-((min i j + 1 : ℕ) : ℤ)) = -(min i j : ℤ) - 1 by omega,
              zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
            ring
    have htend : Filter.Tendsto (fun i ↦ M.denseSeq (p i)) Filter.atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) Filter.atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      refine (hp n).trans ?_
      have hle : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ ((2 : ℝ)⁻¹) ^ (N + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn 1)
      exact hle.trans_lt hN
    have hdom : M.IsRapidCauchy p ∧
        ∃ y : X, Filter.Tendsto (fun i ↦ M.denseSeq (p i)) Filter.atTop (𝓝 y) :=
      ⟨hrc, x, htend⟩
    exact ⟨p, hdom, tendsto_nhds_unique (Classical.choose_spec hdom.2) htend⟩

/-- Membership characterization for `M.cauchyRep`. -/
@[simp] theorem ComputableMetricSpace.mem_cauchyRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ → ℕ} {x : X} :
    x ∈ M.cauchyRep p ↔
      M.IsRapidCauchy p ∧ Filter.Tendsto (fun i ↦ M.denseSeq (p i)) Filter.atTop (𝓝 x) := by
  change (∃ h : M.IsRapidCauchy p ∧
    ∃ y : X, Filter.Tendsto (fun i ↦ M.denseSeq (p i)) Filter.atTop (𝓝 y),
    Classical.choose h.2 = x) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h.1, Classical.choose_spec h.2⟩
  · rintro ⟨hrc, htend⟩
    have hex : ∃ y : X, Filter.Tendsto (fun i ↦ M.denseSeq (p i)) Filter.atTop (𝓝 y) := ⟨x, htend⟩
    exact ⟨⟨hrc, hex⟩, tendsto_nhds_unique (Classical.choose_spec hex) htend⟩

/-- Error bound for Cauchy names: if `x ∈ M.cauchyRep p`, then `dist (ν (p i)) x ≤ 2 ^ (-i)`. -/
theorem ComputableMetricSpace.dist_denseSeq_le_of_mem_cauchyRep {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ → ℕ} {x : X} (hx : x ∈ M.cauchyRep p) (i : ℕ) :
    dist (M.denseSeq (p i)) x ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
  obtain ⟨hrc, htend⟩ := M.mem_cauchyRep_iff.mp hx
  have hlim : Filter.Tendsto (fun j ↦ dist (M.denseSeq (p i)) (M.denseSeq (p j)))
      Filter.atTop (𝓝 (dist (M.denseSeq (p i)) x)) :=
    tendsto_const_nhds.dist htend
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop i] with j hij
  have hlt := hrc i j
  have hmin : (min i j : ℤ) = (i : ℤ) := by exact_mod_cast min_eq_left hij
  simpa [hmin] using hlt.le

/-- Strict ball containment for Cauchy names: `x ∈ Metric.ball (ν (p i)) (2 ^ (-(i : ℤ) + 1))`. -/
theorem ComputableMetricSpace.mem_ball_two_zpow_of_mem_cauchyRep {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ → ℕ} {x : X} (hx : x ∈ M.cauchyRep p) (i : ℕ) :
    x ∈ Metric.ball (M.denseSeq (p i)) ((2 : ℝ) ^ (-(i : ℤ) + 1)) := by
  rw [Metric.mem_ball, dist_comm]
  refine (M.dist_denseSeq_le_of_mem_cauchyRep hx i).trans_lt ?_
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

/-- Constant stream `fun _ ↦ a` is a `cauchyRep`-name of `M.denseSeq a`. -/
theorem ComputableMetricSpace.mem_cauchyRep_const {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (a : ℕ) :
    M.denseSeq a ∈ M.cauchyRep (fun _ ↦ a) :=
  M.mem_cauchyRep_iff.mpr ⟨M.isRapidCauchy_const a, tendsto_const_nhds⟩

/-- Standard ideal open ball numbering `α : ℕ → Set X` (Section 2, L524–525):
`⟨a, r⟩ ↦ Metric.ball (ν a) (ν_{ℚ⁺} r)`. -/
def ComputableMetricSpace.stdBallNum {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : BasisNumbering X where
  toFun n := Metric.ball (M.denseSeq n.unpair.1) (posRatNum n.unpair.2 : ℝ)
  isOpen_apply _ := Metric.isOpen_ball
  isTopologicalBasis_range := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨n, rfl⟩; exact Metric.isOpen_ball
    · intro x U hxU hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
      have hq_rat_pos : (0 : ℚ) < q := by exact_mod_cast hq_pos
      obtain ⟨y, ⟨a, rfl⟩, hya⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) q hq_pos
      refine ⟨Metric.ball (M.denseSeq a) (q : ℝ),
        ⟨Nat.pair a (posRatCode q), by simp [posRatNum_posRatCode hq_rat_pos]⟩,
        by rwa [Metric.mem_ball], fun z hz ↦ hball ?_⟩
      rw [Metric.mem_ball] at hz ⊢
      have h1 : dist z x ≤ dist z (M.denseSeq a) + dist (M.denseSeq a) x := dist_triangle _ _ _
      rw [dist_comm (M.denseSeq a) x] at h1
      linarith

/-- Evaluation of `M.stdBallNum` at `n`. -/
@[simp] theorem ComputableMetricSpace.stdBallNum_apply {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (n : ℕ) :
    M.stdBallNum n = Metric.ball (M.denseSeq n.unpair.1) (posRatNum n.unpair.2 : ℝ) := by rfl

/-- Standard ideal closed ball numbering `α̂ : ℕ → Set X` (Section 2, L526–527):
`⟨a, r⟩ ↦ Metric.closedBall (ν a) (ν_{ℚ⁺} r)`. -/
def ComputableMetricSpace.stdClosedBallNum {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (n : ℕ) : Set X :=
  Metric.closedBall (M.denseSeq n.unpair.1) (posRatNum n.unpair.2 : ℝ)

/-- Definitional equality for `stdClosedBallNum`. -/
theorem ComputableMetricSpace.stdClosedBallNum_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (n : ℕ) :
    M.stdClosedBallNum n = Metric.closedBall (M.denseSeq n.unpair.1) (posRatNum n.unpair.2 : ℝ) :=
  by rfl

/-- Standard formal inclusion `⊏` on ideal balls (Section 2, L532–533):
`⟨a, r⟩ ⊏ ⟨b, q⟩ ↔ d (ν a) (ν b) + ν_{ℚ⁺} r < ν_{ℚ⁺} q`. -/
def ComputableMetricSpace.stdBallFormalIncl {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (c d : ℕ) : Prop :=
  dist (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1) + (posRatNum c.unpair.2 : ℝ) <
    (posRatNum d.unpair.2 : ℝ)

/-- Definitional equality for `stdBallFormalIncl`. -/
theorem ComputableMetricSpace.stdBallFormalIncl_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (c d : ℕ) :
    M.stdBallFormalIncl c d =
      (dist (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1) + (posRatNum c.unpair.2 : ℝ) <
        (posRatNum d.unpair.2 : ℝ)) := by rfl

/-- Formal inclusion property: `c ⊏ d` implies `α̂ c ⊆ α d` (Section 2, L534). -/
theorem ComputableMetricSpace.stdClosedBall_subset_of_formalIncl {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {c d : ℕ} (h : M.stdBallFormalIncl c d) :
    M.stdClosedBallNum c ⊆ M.stdBallNum d := by
  intro x hx
  rw [stdClosedBallNum, Metric.mem_closedBall] at hx
  rw [stdBallNum_apply, Metric.mem_ball]
  have htri := dist_triangle x (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1)
  have hlt : dist (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1) + (posRatNum c.unpair.2 : ℝ) <
      (posRatNum d.unpair.2 : ℝ) := h
  linarith

/-- `stdBallFormalIncl` is a formal inclusion of `stdBallNum` w.r.t. itself. -/
theorem ComputableMetricSpace.isFormalInclusion_stdBall {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsFormalInclusion M.stdBallNum M.stdBallNum M.stdBallFormalIncl :=
  fun _ _ h ↦ Metric.ball_subset_closedBall.trans (M.stdClosedBall_subset_of_formalIncl h)

/-- `stdBallFormalIncl` satisfies Axiom (3) of Definition 1. -/
theorem ComputableMetricSpace.formalInclAx3_stdBall {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    FormalInclAx3 M.stdBallNum M.stdBallNum M.stdBallFormalIncl := by
  intro a b x ⟨hxa, hxb⟩
  rw [stdBallNum_apply, Metric.mem_ball] at hxa hxb
  set δ := min ((posRatNum a.unpair.2 : ℝ) - dist x (M.denseSeq a.unpair.1))
      ((posRatNum b.unpair.2 : ℝ) - dist x (M.denseSeq b.unpair.1))
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  obtain ⟨y, ⟨k, rfl⟩, hxk⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) q hq_pos
  refine ⟨Nat.pair k (posRatCode q), ?_, ?_, ?_⟩
  · rw [stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode hq_rat, Metric.mem_ball]
    exact hxk
  · rw [stdBallFormalIncl, Nat.unpair_pair, posRatNum_posRatCode hq_rat]
    have htri : dist (M.denseSeq k) (M.denseSeq a.unpair.1) ≤
        dist (M.denseSeq k) x + dist x (M.denseSeq a.unpair.1) := dist_triangle _ _ _
    rw [dist_comm (M.denseSeq k) x] at htri
    have hδa : δ ≤ (posRatNum a.unpair.2 : ℝ) - dist x (M.denseSeq a.unpair.1) := min_le_left _ _
    linarith
  · rw [stdBallFormalIncl, Nat.unpair_pair, posRatNum_posRatCode hq_rat]
    have htri : dist (M.denseSeq k) (M.denseSeq b.unpair.1) ≤
        dist (M.denseSeq k) x + dist x (M.denseSeq b.unpair.1) := dist_triangle _ _ _
    rw [dist_comm (M.denseSeq k) x] at htri
    have hδb : δ ≤ (posRatNum b.unpair.2 : ℝ) - dist x (M.denseSeq b.unpair.1) := min_le_right _ _
    linarith

/-- Stream decrement `P(p)_i = p_i - 1` used in `δ_range` (Section 2, L648–649). -/
def decStream (p : ℕ → ℕ) : ℕ → ℕ := fun i ↦ p i - 1

/-- Definitional equality for `decStream`. -/
theorem decStream_def (p : ℕ → ℕ) : decStream p = fun i ↦ p i - 1 := by rfl

/-- Evaluation of `decStream`. -/
@[simp] theorem decStream_apply (p : ℕ → ℕ) (i : ℕ) : decStream p i = p i - 1 := by rfl

/-- Predicate that a stream `w` is a `δ_range`-name of a closed set `A` (Section 2, L643–646). -/
def ComputableMetricSpace.IsRangeName {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (w : ℕ → ℕ) (A : Set X) : Prop :=
  IsClosed A ∧
    ((A = ∅ ∧ ∀ i, unpairSeq w i = fun _ ↦ 0) ∨
      (A.Nonempty ∧
        (∀ i, (∀ k, 1 ≤ unpairSeq w i k) ∧
          ∃ y ∈ A, y ∈ M.cauchyRep (decStream (unpairSeq w i))) ∧
        ∀ x ∈ A, ∀ U : Set X, IsOpen U → x ∈ U →
          ∃ i, ∃ y ∈ A, y ∈ M.cauchyRep (decStream (unpairSeq w i)) ∧ y ∈ U))

/-- Definitional equality for `IsRangeName`. -/
theorem ComputableMetricSpace.isRangeName_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (w : ℕ → ℕ) (A : Set X) :
    M.IsRangeName w A = (IsClosed A ∧
      ((A = ∅ ∧ ∀ i, unpairSeq w i = fun _ ↦ 0) ∨
        (A.Nonempty ∧
          (∀ i, (∀ k, 1 ≤ unpairSeq w i k) ∧
            ∃ y ∈ A, y ∈ M.cauchyRep (decStream (unpairSeq w i))) ∧
          ∀ x ∈ A, ∀ U : Set X, IsOpen U → x ∈ U →
            ∃ i, ∃ y ∈ A, y ∈ M.cauchyRep (decStream (unpairSeq w i)) ∧ y ∈ U))) := by rfl

/-- A `δ_range`-name uniquely determines its closed set `A`. -/
theorem ComputableMetricSpace.IsRangeName.unique {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {A B : Set X}
    (hA : M.IsRangeName w A) (hB : M.IsRangeName w B) : A = B := by
  rcases hA.2 with ⟨rfl, h0⟩ | ⟨hAne, hAall, hAdense⟩
  · rcases hB.2 with ⟨rfl, _⟩ | ⟨_, hBall, _⟩
    · rfl
    · have h1 := (hBall 0).1 0
      rw [h0 0] at h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
  · rcases hB.2 with ⟨rfl, h0⟩ | ⟨hBne, hBall, hBdense⟩
    · have h1 := (hAall 0).1 0
      rw [h0 0] at h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
    · ext x
      constructor
      · intro hxA
        rw [← hB.1.closure_eq, mem_closure_iff]
        intro U hU hxU
        obtain ⟨i, y, _, hyA, hyU⟩ := hAdense x hxA U hU hxU
        obtain ⟨_, z, hzB, hzrep⟩ := hBall i
        have hyz : y = z := Part.mem_unique hyA hzrep
        exact ⟨y, hyU, hyz ▸ hzB⟩
      · intro hxB
        rw [← hA.1.closure_eq, mem_closure_iff]
        intro U hU hxU
        obtain ⟨i, y, _, hyB, hyU⟩ := hBdense x hxB U hU hxU
        obtain ⟨_, z, hzA, hzrep⟩ := hAall i
        have hyz : y = z := Part.mem_unique hyB hzrep
        exact ⟨y, hyU, hyz ▸ hzA⟩

/-- The positive closed-set representation `δ_range` of `ClosedSets X` (Section 2, L643–646). -/
noncomputable def ComputableMetricSpace.rangeRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (ClosedSets X) where
  toPFun w :=
    ⟨∃ A : ClosedSets X, M.IsRangeName w A.1, fun h ↦ Classical.choose h⟩
  surjective := fun ⟨A, hA⟩ ↦ by
    classical
    by_cases hne : A.Nonempty
    · have : SeparableSpace X := M.separableSpace
      have : SeparableSpace A := inferInstance
      have : Nonempty A := hne.to_subtype
      obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq A
      choose p hp using fun i ↦ M.cauchyRep.exists_mem (d i).1
      let w := pairSeq fun i k ↦ p i k + 1
      have hname : M.IsRangeName w A := by
        refine ⟨hA, Or.inr ⟨hne, fun i ↦ ?_, fun x hx U hU hxU ↦ ?_⟩⟩
        · refine ⟨fun k ↦ by simp [w], (d i).1, (d i).2, ?_⟩
          have hdec : decStream (unpairSeq w i) = p i := by ext k; simp [w, decStream]
          simpa [hdec] using hp i
        · have hUsub : IsOpen ((Subtype.val : A → X) ⁻¹' U) :=
            hU.preimage continuous_subtype_val
          obtain ⟨y, hyU, ⟨i, hi⟩⟩ :=
            mem_closure_iff.mp (hd ⟨x, hx⟩) _ hUsub hxU
          refine ⟨i, (d i).1, (d i).2, ?_, ?_⟩
          · have hdec : decStream (unpairSeq w i) = p i := by ext k; simp [w, decStream]
            simpa [hdec] using hp i
          · rw [hi]; exact hyU
      have hdom : ∃ B : ClosedSets X, M.IsRangeName w B.1 := ⟨⟨A, hA⟩, hname⟩
      exact ⟨w, hdom, Subtype.ext ((Classical.choose_spec hdom).unique hname)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      let w : ℕ → ℕ := fun _ ↦ 0
      have hname : M.IsRangeName w A := ⟨hA, Or.inl ⟨hne, fun _ ↦ rfl⟩⟩
      have hdom : ∃ B : ClosedSets X, M.IsRangeName w B.1 := ⟨⟨A, hA⟩, hname⟩
      exact ⟨w, hdom, Subtype.ext ((Classical.choose_spec hdom).unique hname)⟩

/-- Membership characterization for `M.rangeRep`. -/
@[simp] theorem ComputableMetricSpace.mem_rangeRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {A : ClosedSets X} :
    A ∈ M.rangeRep w ↔ M.IsRangeName w A.1 := by
  change (∃ h : ∃ B : ClosedSets X, M.IsRangeName w B.1, Classical.choose h = A) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hA
    have hdom : ∃ B : ClosedSets X, M.IsRangeName w B.1 := ⟨A, hA⟩
    exact ⟨hdom, Subtype.ext ((Classical.choose_spec hdom).unique hA)⟩

/-- Extended lower-real representation `ρ̄_<` of `EReal` (Section 2, L655–658):
`p` names `t : EReal` iff `{n | (ν_ℚ n : EReal) < t} = {p i - 1 | p i ≥ 1}`. -/
noncomputable def erealLowerRep : Representation EReal where
  toPFun p :=
    ⟨∃ t : EReal, ∀ n : ℕ, ((Denumerable.ofNat ℚ n : ℝ) : EReal) < t ↔
        ∃ i : ℕ, 1 ≤ p i ∧ p i - 1 = n,
      fun h ↦ Classical.choose h⟩
  surjective t := by
    classical
    let p : ℕ → ℕ := fun n ↦ if ((Denumerable.ofNat ℚ n : ℝ) : EReal) < t then n + 1 else 0
    have hp : ∀ n : ℕ, ((Denumerable.ofNat ℚ n : ℝ) : EReal) < t ↔
        ∃ i : ℕ, 1 ≤ p i ∧ p i - 1 = n := by
      intro n
      constructor
      · intro hlt
        refine ⟨n, ?_, ?_⟩
        · dsimp only [p]; split_ifs; omega
        · dsimp only [p]; split_ifs; omega
      · rintro ⟨i, hge, heq⟩
        dsimp only [p] at hge heq
        split_ifs at hge heq with hlt
        · have : i = n := by omega
          rwa [← this]
        · omega
    have hdom : ∃ s : EReal, ∀ n, ((Denumerable.ofNat ℚ n : ℝ) : EReal) < s ↔
        ∃ i, 1 ≤ p i ∧ p i - 1 = n := ⟨t, hp⟩
    refine ⟨p, hdom, ?_⟩
    have hspec := Classical.choose_spec hdom
    have hiff : ∀ q : ℚ, ((q : ℝ) : EReal) < Classical.choose hdom ↔ ((q : ℝ) : EReal) < t := by
      intro q
      let e := @Encodable.encode ℚ Primcodable.toEncodable q
      have he : Denumerable.ofNat ℚ e = q := Denumerable.ofNat_encode q
      have h0 := (hspec e).trans (hp e).symm
      rwa [he] at h0
    refine le_antisymm ?_ ?_
    · by_contra hnot; push Not at hnot
      obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt hnot
      exact lt_irrefl t (hq₁.trans (by simpa using (hiff q).mp (by simpa using hq₂)))
    · by_contra hnot; push Not at hnot
      obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt hnot
      exact lt_irrefl _ (hq₁.trans (by simpa using (hiff q).mpr (by simpa using hq₂)))

/-- Membership characterization for `erealLowerRep`. -/
@[simp] theorem mem_erealLowerRep_iff {p : ℕ → ℕ} {t : EReal} :
    t ∈ erealLowerRep p ↔
      ∀ n : ℕ, ((Denumerable.ofNat ℚ n : ℝ) : EReal) < t ↔ ∃ i : ℕ, 1 ≤ p i ∧ p i - 1 = n := by
  change (∃ h : ∃ s : EReal, ∀ n, ((Denumerable.ofNat ℚ n : ℝ) : EReal) < s ↔
      ∃ i, 1 ≤ p i ∧ p i - 1 = n, Classical.choose h = t) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro ht
    have hdom : ∃ s : EReal, ∀ n, ((Denumerable.ofNat ℚ n : ℝ) : EReal) < s ↔
        ∃ i, 1 ≤ p i ∧ p i - 1 = n := ⟨t, ht⟩
    refine ⟨hdom, ?_⟩
    have hspec := Classical.choose_spec hdom
    have hiff : ∀ q : ℚ, ((q : ℝ) : EReal) < Classical.choose hdom ↔ ((q : ℝ) : EReal) < t := by
      intro q
      let e := @Encodable.encode ℚ Primcodable.toEncodable q
      have he : Denumerable.ofNat ℚ e = q := Denumerable.ofNat_encode q
      have h0 := (hspec e).trans (ht e).symm
      rwa [he] at h0
    refine le_antisymm ?_ ?_
    · by_contra hnot; push Not at hnot
      obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt hnot
      exact lt_irrefl t (hq₁.trans (by simpa using (hiff q).mp (by simpa using hq₂)))
    · by_contra hnot; push Not at hnot
      obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt hnot
      exact lt_irrefl _ (hq₁.trans (by simpa using (hiff q).mpr (by simpa using hq₂)))

/-- Lower-real representation `ρ_<` on `ℝ` obtained by restricting `erealLowerRep` to finite
reals. -/
noncomputable def realLowerRep : Representation ℝ where
  toPFun p :=
    ⟨∃ x : ℝ, (x : EReal) ∈ erealLowerRep p, fun h ↦ Classical.choose h⟩
  surjective x := by
    obtain ⟨p, hp⟩ := erealLowerRep.exists_mem (x : EReal)
    have hdom : ∃ y : ℝ, (y : EReal) ∈ erealLowerRep p := ⟨x, hp⟩
    refine ⟨p, hdom, ?_⟩
    exact EReal.coe_injective (Part.mem_unique (Classical.choose_spec hdom) hp)

/-- Membership characterization for `realLowerRep`. -/
@[simp] theorem mem_realLowerRep_iff {p : ℕ → ℕ} {x : ℝ} :
    x ∈ realLowerRep p ↔ (x : EReal) ∈ erealLowerRep p := by
  change (∃ h : ∃ y : ℝ, (y : EReal) ∈ erealLowerRep p, Classical.choose h = x) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hx
    have hdom : ∃ y : ℝ, (y : EReal) ∈ erealLowerRep p := ⟨x, hx⟩
    exact ⟨hdom, EReal.coe_injective (Part.mem_unique (Classical.choose_spec hdom) hx)⟩

/-- Extended distance to a set `d_A : X → EReal`: `Metric.infDist x A` when `A.Nonempty`, and
`⊤` (`+∞`) when `A = ∅` (Section 2, L639 & L651–652). -/
noncomputable def setDistEReal {X : Type*} [MetricSpace X] (A : Set X) (x : X) : EReal := by
  classical
  exact if A.Nonempty then (Metric.infDist x A : EReal) else ⊤

/-- Definitional equality for `setDistEReal`. -/
theorem setDistEReal_def {X : Type*} [MetricSpace X] (A : Set X) (x : X) :
    setDistEReal A x = by classical exact if A.Nonempty then (Metric.infDist x A : EReal) else ⊤ :=
  by rfl

/-- On nonempty `A`, `setDistEReal A x = (Metric.infDist x A : EReal)`. -/
@[simp] theorem setDistEReal_of_nonempty {X : Type*} [MetricSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) : setDistEReal A x = (Metric.infDist x A : EReal) := by
  classical
  simp [setDistEReal, hA]

/-- On empty `A`, `setDistEReal ∅ x = ⊤`. -/
@[simp] theorem setDistEReal_empty {X : Type*} [MetricSpace X] (x : X) :
    setDistEReal (∅ : Set X) x = ⊤ := by
  classical
  simp [setDistEReal]

/-- Ideal finite open cover encoded by a binary finite-set code `k : ℕ`:
`K ⊆ ⋃ a ∈ Finset.equivBitIndices k, α a`. -/
def IsIdealCover {X : Type*} (α : ℕ → Set X) (K : Set X) (k : ℕ) : Prop :=
  K ⊆ ⋃ a ∈ Finset.equivBitIndices k, α a

/-- Definitional equality for `IsIdealCover`. -/
theorem isIdealCover_def {X : Type*} (α : ℕ → Set X) (K : Set X) (k : ℕ) :
    IsIdealCover α K k = (K ⊆ ⋃ a ∈ Finset.equivBitIndices k, α a) := by rfl

/-- Irredundant (minimal) ideal cover: `K` is covered by the balls in `k`, and every ball in `k`
meets `K` (Section 2, L680–682). -/
def IsMinIdealCover {X : Type*} (α : ℕ → Set X) (K : Set X) (k : ℕ) : Prop :=
  IsIdealCover α K k ∧ ∀ a ∈ Finset.equivBitIndices k, (K ∩ α a).Nonempty

/-- Definitional equality for `IsMinIdealCover`. -/
theorem isMinIdealCover_def {X : Type*} (α : ℕ → Set X) (K : Set X) (k : ℕ) :
    IsMinIdealCover α K k =
      (IsIdealCover α K k ∧ ∀ a ∈ Finset.equivBitIndices k, (K ∩ α a).Nonempty) := by rfl

private theorem eq_of_isIdealCover_iff {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {K L : CompactSets X}
    (hiff : ∀ k, IsIdealCover M.stdBallNum L.1 k ↔ IsIdealCover M.stdBallNum K.1 k) : L = K := by
  classical
  have hsub : ∀ {A B : CompactSets X},
      (∀ k, IsIdealCover M.stdBallNum B.1 k → IsIdealCover M.stdBallNum A.1 k) → A.1 ⊆ B.1 := by
    intro A B himp x hxA
    by_contra hxB
    have hBcov : B.1 ⊆ ⋃ b : {b : ℕ // x ∉ M.stdBallNum b}, M.stdBallNum b.1 := by
      intro y hyB
      have hyx : y ≠ x := fun h ↦ hxB (h ▸ hyB)
      obtain ⟨W, ⟨b, rfl⟩, hyb, hbsub⟩ :=
        M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
          (show y ∈ ({x}ᶜ : Set X) from hyx) isClosed_singleton.isOpen_compl
      exact Set.mem_iUnion.mpr ⟨⟨b, fun hxb ↦ hbsub hxb rfl⟩, hyb⟩
    obtain ⟨s, hs⟩ := B.2.elim_finite_subcover (fun b : {b : ℕ // x ∉ M.stdBallNum b} ↦
      M.stdBallNum b.1) (fun b ↦ M.stdBallNum.isOpen_apply b.1) hBcov
    let t : Finset ℕ := s.image Subtype.val
    have hcovB : IsIdealCover M.stdBallNum B.1 (Finset.equivBitIndices.symm t) := by
      intro y hy
      rw [Finset.equivBitIndices.apply_symm_apply]
      obtain ⟨b, hbs, hyb⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_image.mpr ⟨b, hbs, rfl⟩, hyb⟩
    have hxA' := himp _ hcovB hxA
    rw [Finset.equivBitIndices.apply_symm_apply] at hxA'
    obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp hxA'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hat
    exact b.2 hxa
  exact Subtype.ext (Set.Subset.antisymm (hsub fun k hk ↦ (hiff k).mpr hk)
    (hsub fun k hk ↦ (hiff k).mp hk))

private theorem isIdealCover_iff_of_isMinIdealCover_iff {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {K L : CompactSets X}
    (hiff : ∀ k, IsMinIdealCover M.stdBallNum L.1 k ↔ IsMinIdealCover M.stdBallNum K.1 k) :
    ∀ k, IsIdealCover M.stdBallNum L.1 k ↔ IsIdealCover M.stdBallNum K.1 k := by
  classical
  have himp : ∀ {A B : CompactSets X},
      (∀ k, IsMinIdealCover M.stdBallNum A.1 k → IsMinIdealCover M.stdBallNum B.1 k) →
      ∀ k, IsIdealCover M.stdBallNum A.1 k → IsIdealCover M.stdBallNum B.1 k := by
    intro A B hmin k hcov
    let s := (Finset.equivBitIndices k).filter fun a ↦ (A.1 ∩ M.stdBallNum a).Nonempty
    have hminA : IsMinIdealCover M.stdBallNum A.1 (Finset.equivBitIndices.symm s) := by
      refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
      · rw [Finset.equivBitIndices.apply_symm_apply]
        obtain ⟨a, hak, hxa⟩ := Set.mem_iUnion₂.mp (hcov hx)
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨hak, x, hx, hxa⟩, hxa⟩
      · rw [Finset.equivBitIndices.apply_symm_apply] at ha
        exact (Finset.mem_filter.mp ha).2
    have hminB := hmin _ hminA
    intro x hx
    obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hminB.1 hx)
    rw [Finset.equivBitIndices.apply_symm_apply] at has
    exact Set.mem_iUnion₂.mpr ⟨a, (Finset.mem_filter.mp has).1, hxa⟩
  exact fun k ↦ ⟨himp (fun j hj ↦ (hiff j).mp hj) k, himp (fun j hj ↦ (hiff j).mpr hj) k⟩

/-- Compact-set cover representation `δ_cover` (Section 2, L677–684): `p` names compact `K` iff
`Set.range p = {k | IsIdealCover M.stdBallNum K k}`. -/
noncomputable def ComputableMetricSpace.coverRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (CompactSets X) where
  toPFun p :=
    ⟨∃ K : CompactSets X, ∀ k : ℕ, IsIdealCover M.stdBallNum K.1 k ↔ k ∈ Set.range p,
      fun h ↦ Classical.choose h⟩
  surjective := fun ⟨K, hK⟩ ↦ by
    classical
    have hcov : K ⊆ ⋃ a : ℕ, M.stdBallNum a := fun x _ ↦ by
      obtain ⟨V, ⟨a, rfl⟩, hxa, _⟩ :=
        M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
          (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨a, hxa⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover M.stdBallNum M.stdBallNum.isOpen_apply hcov
    let k₀ := Finset.equivBitIndices.symm s
    have hk₀ : IsIdealCover M.stdBallNum K k₀ := by
      intro x hx; rw [Finset.equivBitIndices.apply_symm_apply]; exact hs hx
    let p : ℕ → ℕ := fun k ↦ if IsIdealCover M.stdBallNum K k then k else k₀
    have hp : ∀ k : ℕ, IsIdealCover M.stdBallNum K k ↔ k ∈ Set.range p := by
      intro k
      constructor
      · intro hk; exact ⟨k, by simp [p, hk]⟩
      · rintro ⟨m, rfl⟩; dsimp only [p]; split_ifs with hm
        · exact hm
        · exact hk₀
    have hdom : ∃ L : CompactSets X, ∀ k, IsIdealCover M.stdBallNum L.1 k ↔ k ∈ Set.range p :=
      ⟨⟨K, hK⟩, hp⟩
    exact ⟨p, hdom, eq_of_isIdealCover_iff M
      fun k ↦ (Classical.choose_spec hdom k).trans (hp k).symm⟩

/-- Membership characterization for `M.coverRep`. -/
@[simp] theorem ComputableMetricSpace.mem_coverRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ → ℕ} {K : CompactSets X} :
    K ∈ M.coverRep p ↔ ∀ k : ℕ, IsIdealCover M.stdBallNum K.1 k ↔ k ∈ Set.range p := by
  change (∃ h : ∃ L : CompactSets X, ∀ k, IsIdealCover M.stdBallNum L.1 k ↔ k ∈ Set.range p,
    Classical.choose h = K) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hK
    have hdom : ∃ L : CompactSets X, ∀ k, IsIdealCover M.stdBallNum L.1 k ↔ k ∈ Set.range p :=
      ⟨K, hK⟩
    exact ⟨hdom, eq_of_isIdealCover_iff M fun k ↦ (Classical.choose_spec hdom k).trans (hK k).symm⟩

/-- Compact-set irredundant-cover representation `δ_{min-cover}` (Section 2, L677–684): `p` names
compact `K` iff `Set.range p = {k | IsMinIdealCover M.stdBallNum K k}`. -/
noncomputable def ComputableMetricSpace.minCoverRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (CompactSets X) where
  toPFun p :=
    ⟨∃ K : CompactSets X, ∀ k : ℕ, IsMinIdealCover M.stdBallNum K.1 k ↔ k ∈ Set.range p,
      fun h ↦ Classical.choose h⟩
  surjective := fun ⟨K, hK⟩ ↦ by
    classical
    have hcov : K ⊆ ⋃ a : ℕ, M.stdBallNum a := fun x _ ↦ by
      obtain ⟨V, ⟨a, rfl⟩, hxa, _⟩ :=
        M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
          (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨a, hxa⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover M.stdBallNum M.stdBallNum.isOpen_apply hcov
    let s' := s.filter fun a ↦ (K ∩ M.stdBallNum a).Nonempty
    let k₀ := Finset.equivBitIndices.symm s'
    have hk₀ : IsMinIdealCover M.stdBallNum K k₀ := by
      refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
      · rw [Finset.equivBitIndices.apply_symm_apply]
        obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨has, x, hx, hxa⟩, hxa⟩
      · rw [Finset.equivBitIndices.apply_symm_apply] at ha
        exact (Finset.mem_filter.mp ha).2
    let p : ℕ → ℕ := fun k ↦ if IsMinIdealCover M.stdBallNum K k then k else k₀
    have hp : ∀ k : ℕ, IsMinIdealCover M.stdBallNum K k ↔ k ∈ Set.range p := by
      intro k
      constructor
      · intro hk; exact ⟨k, by simp [p, hk]⟩
      · rintro ⟨m, rfl⟩; dsimp only [p]; split_ifs with hm
        · exact hm
        · exact hk₀
    have hdom : ∃ L : CompactSets X, ∀ k, IsMinIdealCover M.stdBallNum L.1 k ↔ k ∈ Set.range p :=
      ⟨⟨K, hK⟩, hp⟩
    exact ⟨p, hdom, eq_of_isIdealCover_iff M (isIdealCover_iff_of_isMinIdealCover_iff M
      fun k ↦ (Classical.choose_spec hdom k).trans (hp k).symm)⟩

/-- Membership characterization for `M.minCoverRep`. -/
@[simp] theorem ComputableMetricSpace.mem_minCoverRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ → ℕ} {K : CompactSets X} :
    K ∈ M.minCoverRep p ↔ ∀ k : ℕ, IsMinIdealCover M.stdBallNum K.1 k ↔ k ∈ Set.range p := by
  change (∃ h : ∃ L : CompactSets X, ∀ k, IsMinIdealCover M.stdBallNum L.1 k ↔ k ∈ Set.range p,
    Classical.choose h = K) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hK
    have hdom : ∃ L : CompactSets X, ∀ k, IsMinIdealCover M.stdBallNum L.1 k ↔ k ∈ Set.range p :=
      ⟨K, hK⟩
    exact ⟨hdom, eq_of_isIdealCover_iff M (isIdealCover_iff_of_isMinIdealCover_iff M
      fun k ↦ (Classical.choose_spec hdom k).trans (hK k).symm)⟩

end ComputableMetricSpaces

end Papers.arxiv_1801_10280

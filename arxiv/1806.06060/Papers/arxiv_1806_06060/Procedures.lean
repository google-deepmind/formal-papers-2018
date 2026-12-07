module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Papers.arxiv_1806_06060.InjectiveHull

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Linear and Nonlinear Operator Ideals and Hull / Dual Procedures

General theory of linear operator ideals over a scalar field $\mathbb{K}$ (Section 1) and
nonlinear operator ideals between pointed metric spaces and real Banach spaces, $p$-normed and
Banach nonlinear ideals, and the closure (`clos`), dual (`dual`), and injective (`inj`) Lipschitz
procedures (Section 3).

## Main declarations

- `OperatorIdeal`, `finiteRankLinearIdeal`,
  `approximableLinearIdeal`, `OperatorIdeal.IsClosedIdeal`: Section 1 linear operator ideals over
  a generic scalar field `𝕜`.
- `NonlinearIdeal`, `PNormedNonlinearIdeal`,
  `CompletePNormedNonlinearIdeal`, `NormedNonlinearIdeal`,
  `BanachNonlinearIdeal`: algebraic, $p$-normed, normed, and complete nonlinear
  operator ideals (Definition 1, Remark 2, Proposition 4,
  and `norm_le_pnorm` for Proposition 5).
- `LipProcedure`, `LipSemiProcedure`,
  `IsHullProcedure`: monotone, strongly monotone, idempotent, and hull Lipschitz
  (semi-)procedures (Remark 3).
- `NonlinearIdeal.clos`, `finiteRankNonlinearIdeal`,
  `approximableNonlinearIdeal`: closed nonlinear ideals and minimality of
  $\mathfrak{G}^L$ among closed nonlinear ideals (Propositions 6–8, Definition 2).
- `OperatorIdeal.dual`: Lipschitz dual semi-procedure
  $\mathfrak{A}^L_{\mathrm{dual}}$ (Proposition 9, Proposition 10,
  and Proposition 11).
- `NonlinearIdeal.inj`, `PNormedNonlinearIdeal.inj`: injective hull
  $\mathfrak{A}^L_{\mathrm{inj}}$ (Proposition 12, Proposition 13, Lemma 3,
  Proposition 14, and Proposition 19).

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Section 1 (operator ideal axioms `(OI_0)`–`(OI_2)`,
  lines 88–99) and Section 3 (Definition 1 at line 312, Remark 2
  at line 336, Propositions 4–14, Remark 3, Definition 2, Lemma 3
  at line 636, and Proposition 19 at line 730).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Linear operator ideals over a scalar field `𝕜` -/

/-- A Pietsch operator ideal $\mathfrak{A}$ assigning to every pair of `𝕜`-Banach spaces $(E, F)$
a subset $\mathfrak{A}(E, F) \subseteq \mathfrak{L}(E, F)$ satisfying `(OI_0)`, `(OI_1)`, and
`(OI_2)` (`main.tex:88-96`). -/
@[ext]
structure OperatorIdeal (𝕜 : Type) [NontriviallyNormedField 𝕜] where
  /-- Component subset $\mathfrak{A}(E, F) \subseteq \mathfrak{L}(E, F)$. -/
  memSet : ∀ {E F : BanachSpace 𝕜}, Set (E →L[𝕜] F)
  /-- `(OI_0)`: every rank-one operator $a^* \otimes e$ belongs to $\mathfrak{A}(E, F)$. -/
  rankOne_mem : ∀ {E F : BanachSpace 𝕜} (a : StrongDual 𝕜 E) (e : F), a.smulRight e ∈ memSet
  /-- `(OI_1)`: closure under addition. -/
  add_mem : ∀ {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F}, S ∈ memSet → T ∈ memSet → S + T ∈ memSet
  /-- `(OI_2)`: two-sided ideal property $B \circ T \circ A \in \mathfrak{A}(E_0, F_0)$. -/
  comp_mem : ∀ {E₀ E F F₀ : BanachSpace 𝕜} (B : F →L[𝕜] F₀) {T : E →L[𝕜] F}
    (A : E₀ →L[𝕜] E), T ∈ memSet → B.comp (T.comp A) ∈ memSet

namespace OperatorIdeal

section Field

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Membership predicate for a linear operator ideal component $\mathfrak{A}(E, F)$. -/
@[expose]
def mem (A : OperatorIdeal 𝕜) {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : Prop :=
  T ∈ A.memSet

instance : PartialOrder (OperatorIdeal 𝕜) where
  le A B := ∀ {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}, A.mem T → B.mem T
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := OperatorIdeal.ext (funext fun _ ↦ funext fun _ ↦
    Set.ext fun _ ↦ ⟨h₁, h₂⟩)

theorem le_iff {A B : OperatorIdeal 𝕜} :
    A ≤ B ↔ ∀ {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}, A.mem T → B.mem T := Iff.rfl

/-- Scalar multiples belong to any operator ideal. -/
theorem smul_mem (A : OperatorIdeal 𝕜) {E F : BanachSpace 𝕜} (c : 𝕜) {T : E →L[𝕜] F}
    (hT : A.mem T) : A.mem (c • T) := by
  have h := A.comp_mem (c • ContinuousLinearMap.id 𝕜 F) (ContinuousLinearMap.id 𝕜 E) hT
  have heq :
      (c • ContinuousLinearMap.id 𝕜 F).comp (T.comp (ContinuousLinearMap.id 𝕜 E)) = c • T := by
    ext x; simp
  rwa [heq] at h

/-- The zero operator belongs to every operator ideal. -/
theorem zero_mem (A : OperatorIdeal 𝕜) (E F : BanachSpace 𝕜) : A.mem (0 : E →L[𝕜] F) := by
  simpa [OperatorIdeal.mem] using A.rankOne_mem (0 : StrongDual 𝕜 E) (0 : F)

/-- Every operator ideal contains a nonzero operator (`(OI_0)` consequence, `main.tex:98`). -/
theorem exists_ne_zero [CompleteSpace 𝕜] (A : OperatorIdeal 𝕜) :
    ∃ T : scalarBanach 𝕜 →L[𝕜] scalarBanach 𝕜, A.mem T ∧ T ≠ 0 := by
  refine ⟨(ContinuousLinearMap.id 𝕜 𝕜 : StrongDual 𝕜 (scalarBanach 𝕜)).smulRight
      (1 : scalarBanach 𝕜),
    A.rankOne_mem _ _, fun h0 ↦ ?_⟩
  have h1 := DFunLike.congr_fun h0 (1 : scalarBanach 𝕜)
  simp at h1

/-- Negation preserves membership in an operator ideal. -/
theorem neg_mem (A : OperatorIdeal 𝕜) {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : A.mem T) :
    A.mem (-T) := by
  simpa using A.smul_mem (-1 : 𝕜) hT

/-- Subtraction preserves membership in an operator ideal. -/
theorem sub_mem (A : OperatorIdeal 𝕜) {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F}
    (hS : A.mem S) (hT : A.mem T) : A.mem (S - T) := by
  rw [sub_eq_add_neg]
  exact A.add_mem hS (A.neg_mem hT)

/-- Finite sums belong to an operator ideal. -/
theorem sum_mem (A : OperatorIdeal 𝕜) {E F : BanachSpace 𝕜} {ι : Type*} (s : Finset ι)
    {f : ι → E →L[𝕜] F} (hf : ∀ i ∈ s, A.mem (f i)) : A.mem (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using A.zero_mem E F
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact A.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Each component $\mathfrak{A}(E, F)$ as a `𝕜`-`Submodule` of `E →L[𝕜] F`. -/
@[expose]
def submodule (A : OperatorIdeal 𝕜) (E F : BanachSpace 𝕜) : Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {T | A.mem T}
  zero_mem' := A.zero_mem E F
  add_mem' hS hT := A.add_mem hS hT
  smul_mem' c _ hT := A.smul_mem c hT

/-- An operator ideal is closed if every component $\mathfrak{A}(E, F)$ is norm-closed. -/
@[expose]
def IsClosedIdeal (A : OperatorIdeal 𝕜) : Prop :=
  ∀ E F : BanachSpace 𝕜, IsClosed {T : E →L[𝕜] F | A.mem T}

end Field

end OperatorIdeal

/-- Finite-rank linear operators represented as finite sums of rank-one tensors $a^* \otimes e$. -/
@[expose]
def IsFiniteRankLinear {𝕜 : Type} [NontriviallyNormedField 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  ∃ (m : ℕ) (a : Fin m → StrongDual 𝕜 E) (e : Fin m → F),
    T = ∑ j : Fin m, (a j).smulRight (e j)

/-- Equivalence between finite-rank representation $\sum_{j=1}^m a_j^* \otimes e_j$ and
`LinearMap.HasFiniteRange`. -/
theorem isFiniteRankLinear_iff_hasFiniteRange {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsFiniteRankLinear T ↔ T.toLinearMap.HasFiniteRange := by
  constructor
  · rintro ⟨m, a, e, rfl⟩
    have hsub : LinearMap.range (∑ j : Fin m, (a j).smulRight (e j)).toLinearMap ≤
        Submodule.span 𝕜 (Set.range e) := by
      rintro _ ⟨x, rfl⟩
      change (∑ j : Fin m, (a j).smulRight (e j)) x ∈ Submodule.span 𝕜 (Set.range e)
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      change a j x • e j ∈ Submodule.span 𝕜 (Set.range e)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range e)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
    have : Module.Finite 𝕜 (LinearMap.range (∑ j : Fin m, (a j).smulRight (e j)).toLinearMap) :=
      Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    exact Module.Finite.iff_fg.mp inferInstance
  · intro hfin
    have : Module.Finite 𝕜 T.toLinearMap.range := Module.Finite.iff_fg.mpr hfin
    let n := Module.finrank 𝕜 T.toLinearMap.range
    let b := Module.finBasis 𝕜 T.toLinearMap.range
    let f : Fin n → StrongDual 𝕜 E :=
      fun j ↦ (LinearMap.toContinuousLinearMap (b.coord j)).comp T.rangeRestrict
    refine ⟨n, f, fun j ↦ (b j).1, ?_⟩
    ext x
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, f, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, ContinuousLinearMap.coe_codRestrict_apply]
      using (congrArg Subtype.val (b.sum_repr (T.rangeRestrict x))).symm

/-- The smallest linear operator ideal $\mathfrak{F}$ of finite-rank operators. -/
@[expose]
def finiteRankLinearIdeal (𝕜 : Type) [NontriviallyNormedField 𝕜] : OperatorIdeal 𝕜 where
  memSet := {T | IsFiniteRankLinear T}
  rankOne_mem a e := ⟨1, fun _ ↦ a, fun _ ↦ e, by simp⟩
  add_mem := by
    rintro E F S T ⟨m, a, e, rfl⟩ ⟨n, b, f, rfl⟩
    refine ⟨m + n, Fin.append a b, Fin.append e f, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  comp_mem := by
    rintro E₀ E F F₀ B T A ⟨m, a, e, rfl⟩
    refine ⟨m, fun j ↦ (a j).comp A, fun j ↦ B (e j), ?_⟩
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_sum, Finset.sum_apply, map_sum,
      FunLike.coe_sum, Finset.sum_apply]
    simp [map_smul]

/-- Membership in $\mathfrak{F}$ is characterized by `IsFiniteRankLinear`. -/
@[simp]
theorem mem_finiteRankLinearIdeal_iff {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    (finiteRankLinearIdeal 𝕜).mem T ↔ IsFiniteRankLinear T :=
  Iff.rfl

/-- $\mathfrak{F}$ is contained in every linear operator ideal. -/
theorem finiteRankLinearIdeal_le {𝕜 : Type} [NontriviallyNormedField 𝕜] (A : OperatorIdeal 𝕜) :
    finiteRankLinearIdeal 𝕜 ≤ A := by
  rintro E F T ⟨m, a, e, rfl⟩
  exact A.sum_mem Finset.univ fun j _ ↦ A.rankOne_mem (a j) (e j)

/-- The closed operator ideal $\mathfrak{G}$ of approximable bounded linear operators. -/
@[expose]
def approximableLinearIdeal (𝕜 : Type) [NontriviallyNormedField 𝕜] : OperatorIdeal 𝕜 where
  memSet {E F} := closure {S : E →L[𝕜] F | (finiteRankLinearIdeal 𝕜).mem S}
  rankOne_mem a e := subset_closure ((finiteRankLinearIdeal 𝕜).rankOne_mem a e)
  add_mem {E F S T} hS hT := by
    have hsub : {U : E →L[𝕜] F | (finiteRankLinearIdeal 𝕜).mem U} =
        ((finiteRankLinearIdeal 𝕜).submodule E F : Set (E →L[𝕜] F)) := rfl
    rw [hsub, ← Submodule.topologicalClosure_coe] at hS hT ⊢
    exact ((finiteRankLinearIdeal 𝕜).submodule E F).topologicalClosure.add_mem hS hT
  comp_mem {E₀ E F F₀} B {T} A hT := by
    let Φ : (E →L[𝕜] F) →L[𝕜] (E₀ →L[𝕜] F₀) :=
      LinearMap.mkContinuous
        { toFun := fun S ↦ B.comp (S.comp A)
          map_add' := fun _ _ ↦ by ext x; simp
          map_smul' := fun _ _ ↦ by ext x; simp }
        (‖B‖ * ‖A‖)
        fun S ↦ by
          calc
            ‖B.comp (S.comp A)‖ ≤ ‖B‖ * ‖S.comp A‖ := ContinuousLinearMap.opNorm_comp_le B _
            _ ≤ ‖B‖ * (‖S‖ * ‖A‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le S A) (norm_nonneg B)
            _ = ‖B‖ * ‖A‖ * ‖S‖ := by ring
    have hmap : Φ '' closure {S : E →L[𝕜] F | (finiteRankLinearIdeal 𝕜).mem S} ⊆
        closure {S : E₀ →L[𝕜] F₀ | (finiteRankLinearIdeal 𝕜).mem S} :=
      (image_closure_subset_closure_image Φ.continuous).trans <|
        closure_mono <| by
          rintro _ ⟨S, hS, rfl⟩
          exact (finiteRankLinearIdeal 𝕜).comp_mem B A hS
    exact hmap ⟨T, hT, rfl⟩

/-- Sequential characterization of membership in $\mathfrak{G}(E, F)$. -/
theorem mem_approximableLinearIdeal_iff_seq {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    (approximableLinearIdeal 𝕜).mem T ↔
      ∃ u : ℕ → E →L[𝕜] F,
        (∀ n, (finiteRankLinearIdeal 𝕜).mem (u n)) ∧ Tendsto u atTop (𝓝 T) :=
  mem_closure_iff_seq_limit

/-- $\mathfrak{G}$ is a closed linear operator ideal. -/
theorem isClosedIdeal_approximableLinearIdeal (𝕜 : Type) [NontriviallyNormedField 𝕜] :
    (approximableLinearIdeal 𝕜).IsClosedIdeal :=
  fun _ _ ↦ isClosed_closure

/-- Every closed linear operator ideal contains $\mathfrak{G}$. -/
theorem approximableLinearIdeal_le_of_isClosed {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {A : OperatorIdeal 𝕜} (hA : A.IsClosedIdeal) :
    approximableLinearIdeal 𝕜 ≤ A :=
  fun {E F _} hT ↦
    closure_minimal (fun _ hS ↦ finiteRankLinearIdeal_le A hS) (hA E F) hT

/-! ### 2. Nonlinear operator ideals and $p$-normed / Banach nonlinear ideals -/

/-- A nonlinear operator ideal $\mathfrak{A}^L$ between pointed metric spaces $X$ and real Banach
spaces $F$ (Definition 1, `main.tex:312-332`, algebraic axioms). -/
@[ext]
structure NonlinearIdeal where
  /-- Component subset $\mathfrak{A}^L(X, F) \subseteq \mathrm{Lip}_0(X, F)$. -/
  memSet : ∀ {X : PointedMetricSpace} {F : RealBanachSpace}, Set (LipOp X F)
  /-- $(\widetilde{PNOI_0})$: elementary rank-one operators $g \boxdot e$ belong to
  $\mathfrak{A}^L(X, F)$. -/
  rankOne_mem : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F),
    rankOne g e ∈ memSet
  /-- $(\widetilde{PNOI_1})$: closure under addition. -/
  add_mem : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {S T : LipOp X F},
    S ∈ memSet → T ∈ memSet → S + T ∈ memSet
  /-- $(\widetilde{PNOI_2})$: nonlinear ideal composition $B \circ T \circ A \in
  \mathfrak{A}^L(X_0, F_0)$ for $A \in \mathrm{Lip}_0(X_0, X)$, $T \in \mathfrak{A}^L(X, F)$, and
  $B \in \mathfrak{L}(F, F_0)$. -/
  comp_mem : ∀ {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace} (B : F →L[ℝ] F₀)
    {T : LipOp X F} (A : LipMap X₀ X), T ∈ memSet → LipOp.comp B T A ∈ memSet

namespace NonlinearIdeal

/-- Membership predicate for a nonlinear ideal component $\mathfrak{A}^L(X, F)$. -/
@[expose]
def mem (A : NonlinearIdeal) {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) : Prop :=
  T ∈ A.memSet

instance : PartialOrder NonlinearIdeal where
  le A B := ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}, A.mem T → B.mem T
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := NonlinearIdeal.ext (funext fun _ ↦ funext fun _ ↦
    Set.ext fun _ ↦ ⟨h₁, h₂⟩)

theorem le_iff {A B : NonlinearIdeal} :
    A ≤ B ↔ ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F},
      A.mem T → B.mem T := Iff.rfl

/-- Proposition 4 (`main.tex:347-353`, scalar closure): if
$T \in \mathfrak{A}^L(X, F)$ and $\lambda \in \mathbb{R}$, then
$\lambda \cdot T \in \mathfrak{A}^L(X, F)$. -/
theorem smul_mem (A : NonlinearIdeal) {X : PointedMetricSpace} {F : RealBanachSpace}
    (c : ℝ) {T : LipOp X F} (hT : A.mem T) : A.mem (c • T) := by
  rw [LipOp.smul_eq_comp_id c T]
  exact A.comp_mem (c • ContinuousLinearMap.id ℝ F) (LipMap.id X) hT

/-- Left composition with a bounded linear map preserves membership. -/
theorem compLeft_mem (A : NonlinearIdeal) {X : PointedMetricSpace} {F F₀ : RealBanachSpace}
    (B : F →L[ℝ] F₀) {T : LipOp X F} (hT : A.mem T) : A.mem (T.compLeft B) := by
  have heq : T.compLeft B = LipOp.comp B T (LipMap.id X) := by ext x; rfl
  rw [heq]
  exact A.comp_mem B (LipMap.id X) hT

/-- Right composition with a pointed Lipschitz map preserves membership. -/
theorem compRight_mem (A : NonlinearIdeal) {X₀ X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} (C : LipMap X₀ X) (hT : A.mem T) : A.mem (T.compRight C) := by
  have heq : T.compRight C = LipOp.comp (ContinuousLinearMap.id ℝ F) T C := by ext x; rfl
  rw [heq]
  exact A.comp_mem (ContinuousLinearMap.id ℝ F) C hT

/-- The zero Lipschitz map belongs to every nonlinear ideal. -/
theorem zero_mem (A : NonlinearIdeal) (X : PointedMetricSpace) (F : RealBanachSpace) :
    A.mem (0 : LipOp X F) := by
  have h := A.rankOne_mem (0 : LipDual X) (0 : F)
  have heq : rankOne (0 : LipDual X) (0 : F) = 0 := by ext x; simp
  rwa [heq] at h

/-- Negation preserves membership in a nonlinear ideal. -/
theorem neg_mem (A : NonlinearIdeal) {X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} (hT : A.mem T) : A.mem (-T) := by
  simpa using A.smul_mem (-1 : ℝ) hT

/-- Subtraction preserves membership in a nonlinear ideal. -/
theorem sub_mem (A : NonlinearIdeal) {X : PointedMetricSpace} {F : RealBanachSpace}
    {S T : LipOp X F} (hS : A.mem S) (hT : A.mem T) : A.mem (S - T) := by
  rw [sub_eq_add_neg]
  exact A.add_mem hS (A.neg_mem hT)

/-- Finite sums belong to a nonlinear ideal. -/
theorem sum_mem (A : NonlinearIdeal) {X : PointedMetricSpace} {F : RealBanachSpace}
    {ι : Type*} (s : Finset ι) {f : ι → LipOp X F}
    (hf : ∀ i ∈ s, A.mem (f i)) : A.mem (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using A.zero_mem X F
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact A.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Proposition 4 (`main.tex:347-353`): every component $\mathfrak{A}^L(X, F)$ of
a nonlinear ideal is a linear subspace (`Submodule ℝ`) of `LipOp X F`. -/
def componentSubmodule (A : NonlinearIdeal) (X : PointedMetricSpace) (F : RealBanachSpace) :
    Submodule ℝ (LipOp X F) where
  carrier := {T | A.mem T}
  zero_mem' := A.zero_mem X F
  add_mem' hS hT := A.add_mem hS hT
  smul_mem' c _ hT := A.smul_mem c hT

@[simp, grind =]
theorem mem_componentSubmodule_iff (A : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    T ∈ A.componentSubmodule X F ↔ A.mem T := by rfl

/-- Remark 2 (2) (`main.tex:336-344`), algebraic part: for every nonlinear ideal
$\mathfrak{A}^L$, $\mathfrak{A}^L(X, \mathbb{R}) = X^\#$. -/
theorem mem_realBanach (A : NonlinearIdeal) {X : PointedMetricSpace} (g : LipDual X) :
    A.mem g := by
  have h := A.rankOne_mem g (1 : realBanach)
  have heq : rankOne g (1 : realBanach) = g := by ext x; change g x * 1 = g x; ring
  rwa [heq] at h

end NonlinearIdeal

/-- A $p$-normed nonlinear operator ideal $[\mathfrak{A}^L, \mathbf{A}^L]$ for $0 < p \le 1$
(Definition 1, `main.tex:312-332`, conditions
$(\widetilde{PNOI_0})$–$(\widetilde{PNOI_2})$). -/
structure PNormedNonlinearIdeal (p : ℝ) extends NonlinearIdeal where
  /-- Exponent $p$ satisfies $0 < p$. -/
  hp_pos : 0 < p
  /-- Exponent $p$ satisfies $p \le 1$. -/
  hp_le_one : p ≤ 1
  /-- The Lipschitz $p$-norm $\mathbf{A}^L : \mathfrak{A}^L(X, F) \to [0, \infty)$. -/
  pnorm : ∀ {X : PointedMetricSpace} {F : RealBanachSpace}, LipOp X F → ℝ
  /-- Nonnegativity of $\mathbf{A}^L(T)$ on $\mathfrak{A}^L$. -/
  pnorm_nonneg : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F},
    toNonlinearIdeal.mem T → 0 ≤ pnorm T
  /-- $(\widetilde{PNOI_0})$: $\mathbf{A}^L(g \boxdot e) = \mathrm{Lip}(g) \cdot \|e\|$. -/
  pnorm_rankOne : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F),
    pnorm (rankOne g e) = ‖g‖ * ‖e‖
  /-- $(\widetilde{PNOI_1})$: the $p$-triangle inequality
  $\mathbf{A}^L(S + T)^p \le \mathbf{A}^L(S)^p + \mathbf{A}^L(T)^p$. -/
  pnorm_add_rpow_le : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {S T : LipOp X F},
    toNonlinearIdeal.mem S → toNonlinearIdeal.mem T →
      pnorm (S + T) ^ p ≤ pnorm S ^ p + pnorm T ^ p
  /-- $(\widetilde{PNOI_2})$: ideal norm inequality
  $\mathbf{A}^L(B \circ T \circ A) \le \|B\| \mathbf{A}^L(T) \mathrm{Lip}(A)$. -/
  pnorm_comp_le : ∀ {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace} (B : F →L[ℝ] F₀)
    {T : LipOp X F} (A : LipMap X₀ X),
    toNonlinearIdeal.mem T →
      pnorm (LipOp.comp B T A) ≤ ‖B‖ * pnorm T * A.lipConst

namespace PNormedNonlinearIdeal

variable {p : ℝ} (A : PNormedNonlinearIdeal p)

/-- Remark 2 (2) (`main.tex:336-344`): on scalar-valued maps $g \in X^\#$,
$\mathbf{A}^L(g) = \mathrm{Lip}(g)$. -/
theorem pnorm_realBanach {X : PointedMetricSpace} (g : LipDual X) :
    A.pnorm g = ‖g‖ := by
  have heq : rankOne g (1 : realBanach) = g := by ext x; change g x * 1 = g x; ring
  have h := A.pnorm_rankOne g (1 : realBanach)
  rw [heq] at h
  have h1 : ‖(1 : realBanach)‖ = 1 := norm_one
  rw [h1, mul_one] at h
  exact h

/-- Left composition bound $\mathbf{A}^L(B \circ T) \le \|B\| \mathbf{A}^L(T)$. -/
theorem pnorm_compLeft_le {X : PointedMetricSpace} {F F₀ : RealBanachSpace}
    (B : F →L[ℝ] F₀) {T : LipOp X F} (hT : A.mem T) :
    A.pnorm (T.compLeft B) ≤ ‖B‖ * A.pnorm T := by
  have heq : T.compLeft B = LipOp.comp B T (LipMap.id X) := by ext x; rfl
  rw [heq]
  calc
    A.pnorm (LipOp.comp B T (LipMap.id X))
      ≤ ‖B‖ * A.pnorm T * (LipMap.id X).lipConst := A.pnorm_comp_le B (LipMap.id X) hT
    _ ≤ ‖B‖ * A.pnorm T * 1 :=
      mul_le_mul_of_nonneg_left (LipMap.lipConst_id_le X)
        (mul_nonneg (norm_nonneg B) (A.pnorm_nonneg hT))
    _ = ‖B‖ * A.pnorm T := mul_one _

/-- Right composition bound $\mathbf{A}^L(T \circ C) \le \mathbf{A}^L(T) \mathrm{Lip}(C)$. -/
theorem pnorm_compRight_le {X₀ X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} (C : LipMap X₀ X) (hT : A.mem T) :
    A.pnorm (T.compRight C) ≤ A.pnorm T * C.lipConst := by
  have heq : T.compRight C = LipOp.comp (ContinuousLinearMap.id ℝ F) T C := by ext x; rfl
  rw [heq]
  calc
    A.pnorm (LipOp.comp (ContinuousLinearMap.id ℝ F) T C)
      ≤ ‖ContinuousLinearMap.id ℝ F‖ * A.pnorm T * C.lipConst := A.pnorm_comp_le _ C hT
    _ ≤ 1 * A.pnorm T * C.lipConst :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (A.pnorm_nonneg hT))
        C.lipConst_nonneg
    _ = A.pnorm T * C.lipConst := by ring

/-- Absolute homogeneity $\mathbf{A}^L(c \cdot T) = |c| \cdot \mathbf{A}^L(T)$ on
$\mathfrak{A}^L(X, F)$. -/
theorem pnorm_smul {X : PointedMetricSpace} {F : RealBanachSpace} (c : ℝ)
    {T : LipOp X F} (hT : A.mem T) : A.pnorm (c • T) = |c| * A.pnorm T := by
  have hle : ∀ (a : ℝ) {U : LipOp X F}, A.mem U → A.pnorm (a • U) ≤ |a| * A.pnorm U := by
    intro a U hU
    rw [LipOp.smul_eq_comp_id a U]
    have h1 : ‖a • ContinuousLinearMap.id ℝ F‖ ≤ |a| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg a) ContinuousLinearMap.norm_id_le
    calc
      A.pnorm (LipOp.comp (a • ContinuousLinearMap.id ℝ F) U (LipMap.id X))
        ≤ ‖a • ContinuousLinearMap.id ℝ F‖ * A.pnorm U * (LipMap.id X).lipConst :=
          A.pnorm_comp_le _ _ hU
      _ ≤ ‖a • ContinuousLinearMap.id ℝ F‖ * A.pnorm U * 1 :=
          mul_le_mul_of_nonneg_left (LipMap.lipConst_id_le X)
            (mul_nonneg (norm_nonneg _) (A.pnorm_nonneg hU))
      _ ≤ |a| * A.pnorm U * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (A.pnorm_nonneg hU)) zero_le_one
      _ = |a| * A.pnorm U := mul_one _
  by_cases hc : c = 0
  · subst hc
    have h0 := hle 0 hT
    simp only [zero_smul, abs_zero, zero_mul] at h0 ⊢
    exact le_antisymm h0 (A.pnorm_nonneg (A.zero_mem X F))
  · refine le_antisymm (hle c hT) ?_
    have hpos : 0 < |c| := abs_pos.2 hc
    have hmul := mul_le_mul_of_nonneg_left (hle c⁻¹ (A.smul_mem c hT)) hpos.le
    rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

@[simp]
theorem pnorm_zero (X : PointedMetricSpace) (F : RealBanachSpace) :
    A.pnorm (0 : LipOp X F) = 0 := by
  have h := A.pnorm_rankOne (0 : LipDual X) (0 : F)
  have heq : rankOne (0 : LipDual X) (0 : F) = 0 := by ext x; simp
  simpa [heq] using h

theorem pnorm_neg {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : A.mem T) : A.pnorm (-T) = A.pnorm T := by
  simpa using A.pnorm_smul (-1 : ℝ) hT

/-- Proposition 5 (`main.tex:358-369`): for every $p$-normed (and in particular normed) nonlinear
ideal $[\mathfrak{A}^L, \mathbf{A}^L]$, $\mathrm{Lip}(T) \le \mathbf{A}^L(T)$ for all
$T \in \mathfrak{A}^L(X, F)$. -/
theorem norm_le_pnorm {X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} (hT : A.mem T) : ‖T‖ ≤ A.pnorm T := by
  rw [← norm_lipTranspose]
  refine (lipTranspose T).opNorm_le_bound (A.pnorm_nonneg hT) fun b ↦ ?_
  have hb_eq : lipTranspose T b = T.compLeft (F₀ := realBanach) b := by ext x; rfl
  rw [hb_eq, ← A.pnorm_realBanach]
  simpa [mul_comm] using A.pnorm_compLeft_le (F₀ := realBanach) b hT

end PNormedNonlinearIdeal

/-- Completeness predicate $(\widetilde{PNOI_3})$ for a $p$-normed nonlinear ideal: every Cauchy
sequence in $(\mathfrak{A}^L(X, F), \mathbf{A}^L)$ converges in $\mathbf{A}^L$ to an element of
$\mathfrak{A}^L(X, F)$. -/
@[expose]
def PNormedNonlinearIdeal.IsComplete {p : ℝ} (A : PNormedNonlinearIdeal p) : Prop :=
  ∀ (X : PointedMetricSpace) (F : RealBanachSpace) (u : ℕ → LipOp X F),
    (∀ n, A.mem (u n)) →
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, A.pnorm (u m - u n) < ε) →
    ∃ T : LipOp X F, A.mem T ∧ Tendsto (fun n ↦ A.pnorm (T - u n)) atTop (𝓝 0)

/-- A complete $p$-normed nonlinear ideal (Definition 1, `main.tex:312-332`). -/
structure CompletePNormedNonlinearIdeal (p : ℝ) extends PNormedNonlinearIdeal p where
  /-- $(\widetilde{PNOI_3})$: completeness of every component $\mathfrak{A}^L(X, F)$. -/
  isComplete : toPNormedNonlinearIdeal.IsComplete

/-- A normed nonlinear ideal ($p = 1$ specialization of `PNormedNonlinearIdeal`,
Remark 2 (1), `main.tex:336-344`). -/
abbrev NormedNonlinearIdeal := PNormedNonlinearIdeal 1

/-- Construct a `NormedNonlinearIdeal` from `1`-triangle inequality hypotheses. -/
@[expose]
def NormedNonlinearIdeal.mkOfNorm (I : NonlinearIdeal)
    (inorm : ∀ {X : PointedMetricSpace} {F : RealBanachSpace}, LipOp X F → ℝ)
    (hnonneg : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F},
      I.mem T → 0 ≤ inorm T)
    (hrankOne : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F),
      inorm (rankOne g e) = ‖g‖ * ‖e‖)
    (hadd : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} {S T : LipOp X F},
      I.mem S → I.mem T → inorm (S + T) ≤ inorm S + inorm T)
    (hcomp : ∀ {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace} (B : F →L[ℝ] F₀)
      {T : LipOp X F} (A : LipMap X₀ X),
      I.mem T → inorm (LipOp.comp B T A) ≤ ‖B‖ * inorm T * A.lipConst) :
    NormedNonlinearIdeal where
  toNonlinearIdeal := I
  hp_pos := zero_lt_one
  hp_le_one := le_rfl
  pnorm := inorm
  pnorm_nonneg := hnonneg
  pnorm_rankOne := hrankOne
  pnorm_add_rpow_le hS hT := by simpa using hadd hS hT
  pnorm_comp_le := hcomp

/-- Triangle inequality for a `NormedNonlinearIdeal`. -/
theorem NormedNonlinearIdeal.norm_add_le (A : NormedNonlinearIdeal)
    {X : PointedMetricSpace} {F : RealBanachSpace} {S T : LipOp X F}
    (hS : A.mem S) (hT : A.mem T) : A.pnorm (S + T) ≤ A.pnorm S + A.pnorm T := by
  simpa using A.pnorm_add_rpow_le hS hT

/-- Finite-sum triangle inequality for a `NormedNonlinearIdeal`. -/
theorem NormedNonlinearIdeal.norm_sum_le (A : NormedNonlinearIdeal)
    {X : PointedMetricSpace} {F : RealBanachSpace} {ι : Type*} (s : Finset ι)
    {f : ι → LipOp X F} (hf : ∀ i ∈ s, A.mem (f i)) :
    A.pnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, A.pnorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (A.norm_add_le (hf a (Finset.mem_insert_self a s))
      (A.sum_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

/-- A Banach nonlinear ideal (Remark 2 (1), `main.tex:336-344`: complete
`1`-normed nonlinear ideal). -/
abbrev BanachNonlinearIdeal := CompletePNormedNonlinearIdeal 1

/-- Every component `A.Component X F` of a `NormedNonlinearIdeal` carries a genuine
`NormedAddCommGroup` structure with norm `A.pnorm`, and is a `CompleteSpace` when `A.IsComplete`. -/
@[ext]
structure NormedNonlinearIdeal.Component (A : NormedNonlinearIdeal) (X : PointedMetricSpace)
    (F : RealBanachSpace) where
  /-- The underlying Lipschitz operator. -/
  val : LipOp X F
  /-- Proof of ideal membership. -/
  property : A.mem val

namespace NormedNonlinearIdeal.Component

variable {A : NormedNonlinearIdeal} {X : PointedMetricSpace} {F : RealBanachSpace}

instance : Zero (A.Component X F) := ⟨⟨0, A.zero_mem X F⟩⟩
instance : Add (A.Component X F) := ⟨fun S T ↦ ⟨S.val + T.val, A.add_mem S.property T.property⟩⟩
instance : Neg (A.Component X F) := ⟨fun T ↦ ⟨-T.val, A.neg_mem T.property⟩⟩
instance : Sub (A.Component X F) := ⟨fun S T ↦ ⟨S.val - T.val, A.sub_mem S.property T.property⟩⟩
instance : SMul ℝ (A.Component X F) := ⟨fun c T ↦ ⟨c • T.val, A.smul_mem c T.property⟩⟩

instance : AddCommGroup (A.Component X F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a.val x) (b.val x) (c.val x)
  zero_add a := by ext x; exact zero_add (a.val x)
  add_zero a := by ext x; exact add_zero (a.val x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a.val x)
  add_comm a b := by ext x; exact add_comm (a.val x) (b.val x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a.val x) (b.val x)

instance : Module ℝ (A.Component X F) where
  one_smul a := by ext x; exact one_smul ℝ (a.val x)
  mul_smul c d a := by ext x; exact mul_smul c d (a.val x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a.val x) (b.val x)
  add_smul c d a := by ext x; exact add_smul c d (a.val x)
  zero_smul a := by ext x; exact zero_smul ℝ (a.val x)

instance : NormedAddCommGroup (A.Component X F) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun T ↦ A.pnorm T.val
      map_zero' := A.pnorm_zero X F
      add_le' := fun S T ↦ A.norm_add_le S.property T.property
      neg' := fun T ↦ A.pnorm_neg T.property
      eq_zero_of_map_eq_zero' := fun T h0 ↦ by
        apply Component.ext
        have hlip : ‖T.val‖ ≤ 0 := h0 ▸ A.norm_le_pnorm T.property
        exact norm_le_zero_iff.1 hlip }

theorem norm_def (T : A.Component X F) : ‖T‖ = A.pnorm T.val := rfl

instance : NormedSpace ℝ (A.Component X F) where
  norm_smul_le c T := by
    rw [norm_def, norm_def, Real.norm_eq_abs]
    exact (A.pnorm_smul c T.property).le

theorem completeSpace_of_isComplete (hA : A.IsComplete) : CompleteSpace (A.Component X F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨T, hT, hlim⟩ := hA X F (fun n ↦ (u n).val) (fun n ↦ (u n).property) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm, norm_def] at hmn
    exact hmn
  refine ⟨⟨T, hT⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (A.pnorm_nonneg (A.sub_mem hT (u n).property))] at h
  rw [dist_eq_norm, norm_def]
  change A.pnorm ((u n).val - T) < ε
  have hrev : A.pnorm ((u n).val - T) = A.pnorm (T - (u n).val) := by
    rw [← neg_sub, A.pnorm_neg (A.sub_mem hT (u n).property)]
  rwa [hrev]

end NormedNonlinearIdeal.Component

/-- Absolute series convergence in a `BanachNonlinearIdeal`: if `∑' n, A.pnorm (f n) < ∞` with
`A.mem (f n)`, then `f` converges in `LipOp X F` to `T ∈ A` with
`A.pnorm T ≤ ∑' n, A.pnorm (f n)`. -/
theorem BanachNonlinearIdeal.exists_hasSum_of_summable (A : BanachNonlinearIdeal)
    {X : PointedMetricSpace} {F : RealBanachSpace} (f : ℕ → LipOp X F)
    (hf_mem : ∀ n, A.mem (f n)) (hf_sum : Summable (fun n ↦ A.pnorm (f n))) :
    ∃ T : LipOp X F, A.mem T ∧ HasSum f T ∧
      Tendsto (fun N ↦ A.pnorm (T - ∑ n ∈ Finset.range N, f n)) atTop (𝓝 0) ∧
      A.pnorm T ≤ ∑' n, A.pnorm (f n) := by
  let part : ℕ → LipOp X F := fun N ↦ ∑ n ∈ Finset.range N, f n
  have hpart_mem : ∀ N, A.mem (part N) := fun N ↦ A.sum_mem _ fun n _ ↦ hf_mem n
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, A.pnorm (part m - part n) < ε := by
    intro ε hε
    have htail := tendsto_sum_nat_add (fun n ↦ A.pnorm (f n))
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N, hN⟩ := htail ε hε
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → A.pnorm (part b - part a) < ε := by
      intro a b ha hab
      have hdiff : part b - part a = ∑ k ∈ Finset.Ico a b, f k :=
        (Finset.sum_Ico_eq_sub _ hab).symm
      rw [hdiff]
      have h1 : A.pnorm (∑ k ∈ Finset.Ico a b, f k) ≤ ∑ k ∈ Finset.Ico a b, A.pnorm (f k) :=
        NormedNonlinearIdeal.norm_sum_le A.toPNormedNonlinearIdeal _ fun k _ ↦ hf_mem k
      have heq : ∑ k ∈ Finset.Ico a b, A.pnorm (f k) =
          ∑ j ∈ Finset.range (b - a), A.pnorm (f (j + a)) := by
        refine Finset.sum_bij (fun k _ ↦ k - a) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + a, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk
          have hka : k - a + a = k := Nat.sub_add_cancel hk.1
          rw [hka]
      have h2 : ∑ k ∈ Finset.Ico a b, A.pnorm (f k) ≤ ∑' j, A.pnorm (f (j + a)) := by
        rw [heq]
        exact Summable.sum_le_tsum _ (fun j _ ↦ A.pnorm_nonneg (hf_mem (j + a)))
          ((summable_nat_add_iff a).2 hf_sum)
      have h3 := hN a ha
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun j ↦ A.pnorm_nonneg (hf_mem (j + a)))] at h3
      exact (h1.trans h2).trans_lt h3
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · exact hbound n m hn hnm
    · have hrev : part m - part n = -(part n - part m) := by abel
      rw [hrev, A.pnorm_neg (A.sub_mem (hpart_mem n) (hpart_mem m))]
      exact hbound m n hm hmn
  obtain ⟨T, hT_mem, hT_lim⟩ := A.isComplete X F part hpart_mem hcauchy
  have hLip_sum : Summable (fun n ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ A.norm_le_pnorm (hf_mem n)) hf_sum
  have hT_lip_lim : Tendsto part atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hT_lim
    obtain ⟨N, hN⟩ := hT_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have h := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (A.pnorm_nonneg (A.sub_mem hT_mem (hpart_mem n)))] at h
    exact (A.norm_le_pnorm (A.sub_mem hT_mem (hpart_mem n))).trans_lt h
  have hhasSum : HasSum f T :=
    (hasSum_iff_tendsto_nat_of_summable_norm hLip_sum).2 hT_lip_lim
  have hnorm_le : A.pnorm T ≤ ∑' n, A.pnorm (f n) := by
    have hlim : Tendsto
        (fun N : ℕ ↦ A.pnorm (T - part N) + ∑ n ∈ Finset.range N, A.pnorm (f n))
        atTop (𝓝 (∑' n, A.pnorm (f n))) := by
      simpa [zero_add] using hT_lim.add hf_sum.hasSum.tendsto_sum_nat
    refine ge_of_tendsto' hlim fun N ↦ ?_
    calc
      A.pnorm T = A.pnorm ((T - part N) + part N) := by abel_nf
      _ ≤ A.pnorm (T - part N) + A.pnorm (part N) :=
        NormedNonlinearIdeal.norm_add_le A.toPNormedNonlinearIdeal
          (A.sub_mem hT_mem (hpart_mem N)) (hpart_mem N)
      _ ≤ A.pnorm (T - part N) + ∑ n ∈ Finset.range N, A.pnorm (f n) :=
        add_le_add_right
          (NormedNonlinearIdeal.norm_sum_le A.toPNormedNonlinearIdeal _ fun n _ ↦ hf_mem n) _
  exact ⟨T, hT_mem, hhasSum, hT_lim, hnorm_le⟩

/-! ### 3. Lipschitz procedures and semi-procedures (Subsection 3.1) -/

/-- A Lipschitz procedure mapping nonlinear ideals to nonlinear ideals (Remark 3,
`main.tex:429-445`). -/
abbrev LipProcedure := NonlinearIdeal → NonlinearIdeal

/-- A Lipschitz semi-procedure mapping real linear operator ideals to nonlinear ideals
(Remark 3, `main.tex:429-445`). -/
abbrev LipSemiProcedure := OperatorIdeal ℝ → NonlinearIdeal

/-- Strong monotony `(M')` of a Lipschitz procedure: $\mathfrak{A}^L \le \mathfrak{B}^L \implies
\mathfrak{A}^L_{\mathrm{new}} \le \mathfrak{B}^L_{\mathrm{new}}$ (Remark 3,
`main.tex:429-445`). -/
@[expose]
def IsStronglyMonotone (P : LipProcedure) : Prop := Monotone P

/-- Monotony `(M'')` of a Lipschitz semi-procedure: $\mathfrak{A} \le \mathfrak{B} \implies
\mathfrak{A}^L_{\mathrm{new}} \le \mathfrak{B}^L_{\mathrm{new}}$ (Remark 3,
`main.tex:429-445`). -/
@[expose]
def IsMonotoneSemiProcedure (P : LipSemiProcedure) : Prop := Monotone P

/-- Idempotence `(I)` of a Lipschitz procedure: $(P(A))_{\mathrm{new}} = P(A)$ (Remark 3,
`main.tex:429-445`). -/
@[expose]
def IsIdempotentProcedure (P : LipProcedure) : Prop := ∀ A : NonlinearIdeal, P (P A) = P A

/-- A Lipschitz hull procedure: strongly monotone, idempotent, and extensive
($\mathfrak{A}^L \subseteq \mathfrak{A}^L_{\mathrm{new}}$, Remark 3, `main.tex:429-445`). -/
structure IsHullProcedure (P : LipProcedure) : Prop where
  /-- Strong monotony `(M')`. -/
  monotone : Monotone P
  /-- Idempotence `(I)`. -/
  idempotent : ∀ A : NonlinearIdeal, P (P A) = P A
  /-- Extensivity $\mathfrak{A}^L \le P(\mathfrak{A}^L)$. -/
  le_self : ∀ A : NonlinearIdeal, A ≤ P A

/-! ### 4. Closed nonlinear ideals (Subsubsection 3.1.2) and Lipschitz finite/approximable ideals -/

/-- The closure $\mathfrak{A}^L_{\mathrm{clos}}$ of a nonlinear ideal in the Lipschitz norm
topology (Proposition 6, `main.tex:451-453`). -/
@[expose]
def NonlinearIdeal.clos (A : NonlinearIdeal) : NonlinearIdeal where
  memSet {X F} := closure {S : LipOp X F | A.mem S}
  rankOne_mem g e := subset_closure (A.rankOne_mem g e)
  add_mem {X F S T} hS hT := by
    have hsub : {U : LipOp X F | A.mem U} = (A.componentSubmodule X F : Set (LipOp X F)) := rfl
    rw [hsub, ← Submodule.topologicalClosure_coe] at hS hT ⊢
    exact (A.componentSubmodule X F).topologicalClosure.add_mem hS hT
  comp_mem {X₀ X F F₀} B {T} C hT := by
    let Φ : LipOp X F →L[ℝ] LipOp X₀ F₀ :=
      LinearMap.mkContinuous
        { toFun := fun S ↦ LipOp.comp B S C
          map_add' := fun S₁ S₂ ↦ LipOp.comp_add B S₁ S₂ C
          map_smul' := fun c S ↦ LipOp.comp_smul B c S C }
        (‖B‖ * C.lipConst)
        fun S ↦ by
          calc
            ‖LipOp.comp B S C‖ ≤ ‖B‖ * ‖S‖ * C.lipConst := LipOp.norm_comp_le B S C
            _ = (‖B‖ * C.lipConst) * ‖S‖ := by ring
    have hmap : Φ '' closure {S : LipOp X F | A.mem S} ⊆
        closure {S : LipOp X₀ F₀ | A.mem S} :=
      (image_closure_subset_closure_image Φ.continuous).trans <|
        closure_mono <| by rintro _ ⟨S, hS, rfl⟩; exact A.comp_mem B C hS
    exact hmap ⟨T, hT, rfl⟩

/-- Sequential characterization of `NonlinearIdeal.clos` matching `main.tex` line 448
($\lim_n \mathrm{Lip}(T - T_n) = 0$). -/
theorem NonlinearIdeal.mem_clos_iff_seq (A : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    A.clos.mem T ↔ ∃ u : ℕ → LipOp X F, (∀ n, A.mem (u n)) ∧ Tendsto u atTop (𝓝 T) :=
  mem_closure_iff_seq_limit (s := {S : LipOp X F | A.mem S})

/-- Proposition 7 (`main.tex:459-462`): `clos` is a hull Lipschitz procedure. -/
theorem isHullProcedure_clos : IsHullProcedure NonlinearIdeal.clos where
  monotone _ _ hAB _ _ _ hT := closure_mono (fun _ hS ↦ hAB hS) hT
  idempotent A := by
    refine le_antisymm (fun {_ _ _} hT ↦ ?_) (fun {_ _ _} hT ↦ subset_closure hT)
    simpa [NonlinearIdeal.clos, NonlinearIdeal.mem] using hT
  le_self _ _ _ _ hT := subset_closure hT

/-- Definition 2 (`main.tex:464-466`): a nonlinear ideal $\mathfrak{A}^L$ is closed if
$\mathfrak{A}^L = \mathfrak{A}^L_{\mathrm{clos}}$. -/
@[expose]
def NonlinearIdeal.IsClosed (A : NonlinearIdeal) : Prop :=
  A = A.clos

theorem NonlinearIdeal.isClosed_iff_clos_le (A : NonlinearIdeal) :
    A.IsClosed ↔ A.clos ≤ A := by
  constructor
  · intro h X F T hT; exact h ▸ hT
  · intro h
    exact le_antisymm (fun {_ _ _} hT ↦ isHullProcedure_clos.le_self A hT) h

/-- Lipschitz finite-rank operators $\mathfrak{F}^L(X, F)$: finite sums
$\sum_{j=1}^m g_j \boxdot e_j$. -/
@[expose]
def IsFiniteRankLip {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  ∃ (m : ℕ) (g : Fin m → LipDual X) (e : Fin m → F),
    T = ∑ j : Fin m, rankOne (g j) (e j)

/-- The smallest nonlinear operator ideal $\mathfrak{F}^L$ of Lipschitz finite-rank operators. -/
@[expose]
def finiteRankNonlinearIdeal : NonlinearIdeal where
  memSet := {T | IsFiniteRankLip T}
  rankOne_mem g e := ⟨1, fun _ ↦ g, fun _ ↦ e, by simp⟩
  add_mem := by
    rintro X F S T ⟨m, g, e, rfl⟩ ⟨n, h, f, rfl⟩
    refine ⟨m + n, Fin.append g h, Fin.append e f, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  comp_mem := by
    rintro X₀ X F F₀ B T A ⟨m, g, e, rfl⟩
    refine ⟨m, fun j ↦ (g j).compRight A, fun j ↦ B (e j), ?_⟩
    ext x
    simp [LipOp.finsetSum_apply, map_sum, map_smul]

/-- Membership in $\mathfrak{F}^L$ is characterized by `IsFiniteRankLip`. -/
@[simp]
theorem mem_finiteRankNonlinearIdeal_iff {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    finiteRankNonlinearIdeal.mem T ↔ IsFiniteRankLip T :=
  Iff.rfl

/-- $\mathfrak{F}^L$ is contained in every nonlinear operator ideal. -/
theorem finiteRankNonlinearIdeal_le (A : NonlinearIdeal) : finiteRankNonlinearIdeal ≤ A := by
  rintro X F T ⟨m, g, e, rfl⟩
  exact A.sum_mem Finset.univ fun j _ ↦ A.rankOne_mem (g j) (e j)

/-- The Lipschitz approximable nonlinear ideal
$\mathfrak{G}^L := \mathfrak{F}^L_{\mathrm{clos}}$. -/
@[expose]
def approximableNonlinearIdeal : NonlinearIdeal :=
  finiteRankNonlinearIdeal.clos

/-- Sequential characterization of membership in $\mathfrak{G}^L(X, F)$. -/
theorem mem_approximableNonlinearIdeal_iff_seq {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    approximableNonlinearIdeal.mem T ↔
      ∃ u : ℕ → LipOp X F, (∀ n, finiteRankNonlinearIdeal.mem (u n)) ∧ Tendsto u atTop (𝓝 T) :=
  finiteRankNonlinearIdeal.mem_clos_iff_seq T

/-- Proposition 8 (`main.tex:468-477`): $\mathfrak{G}^L$ is closed. -/
theorem isClosed_approximableNonlinearIdeal : approximableNonlinearIdeal.IsClosed :=
  (isHullProcedure_clos.idempotent finiteRankNonlinearIdeal).symm

/-- Proposition 8 (`main.tex:468-477`): $\mathfrak{G}^L$ is the smallest closed nonlinear
ideal. -/
theorem approximableNonlinearIdeal_le_of_isClosed {A : NonlinearIdeal} (hA : A.IsClosed) :
    approximableNonlinearIdeal ≤ A := by
  calc
    approximableNonlinearIdeal = finiteRankNonlinearIdeal.clos := rfl
    _ ≤ A.clos := isHullProcedure_clos.monotone (finiteRankNonlinearIdeal_le A)
    _ = A := hA.symm

/-- Every nonlinear ideal equipped with the ordinary Lipschitz norm is a normed nonlinear ideal. -/
@[expose]
def NonlinearIdeal.withLipNorm (A : NonlinearIdeal) : NormedNonlinearIdeal :=
  NormedNonlinearIdeal.mkOfNorm A
    (fun T ↦ ‖T‖)
    (fun _ ↦ norm_nonneg _)
    (fun g e ↦ norm_rankOne g e)
    (fun _ _ ↦ norm_add_le _ _)
    (fun B _ C _ ↦ LipOp.norm_comp_le B _ C)

/-- Membership in `A.withLipNorm` coincides with membership in `A`. -/
@[simp]
theorem NonlinearIdeal.withLipNorm_mem_iff (A : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    A.withLipNorm.mem T ↔ A.mem T := by rfl

/-- The norm of `A.withLipNorm` is the ordinary Lipschitz norm `‖T‖`. -/
@[simp]
theorem NonlinearIdeal.withLipNorm_pnorm (A : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    A.withLipNorm.pnorm T = ‖T‖ :=
  rfl

/-- Every closed nonlinear ideal equipped with the ordinary Lipschitz norm is a Banach nonlinear
ideal. In particular, $[\mathfrak{G}^L, \mathrm{Lip}]$ is a Banach nonlinear ideal. -/
@[expose]
def NonlinearIdeal.toBanachOfIsClosed (A : NonlinearIdeal) (hA : A.IsClosed) :
    BanachNonlinearIdeal where
  toPNormedNonlinearIdeal := A.withLipNorm
  isComplete X F u hu hcauchy := by
    have hcs : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm n hn ↦ by
        simpa [NonlinearIdeal.withLipNorm, NormedNonlinearIdeal.mkOfNorm, dist_eq_norm]
          using hN m hm n hn⟩
    obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hcs
    have hT_clos : A.clos.mem T := (A.mem_clos_iff_seq T).2 ⟨u, hu, hT_lim⟩
    have hT_mem : A.withLipNorm.mem T := hA.symm ▸ hT_clos
    refine ⟨T, hT_mem, ?_⟩
    rw [Metric.tendsto_atTop] at hT_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hT_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [dist_eq_norm, norm_sub_rev] at h
    simpa [NonlinearIdeal.withLipNorm, NormedNonlinearIdeal.mkOfNorm, Real.dist_eq,
      abs_of_nonneg (norm_nonneg _)] using h

/-! ### 5. Dual nonlinear ideals (Subsubsection 3.1.3) -/

/-- Proposition 9 (`main.tex:517-523`): for any real linear operator ideal
$\mathfrak{A}$, the Lipschitz dual $\mathfrak{A}^L_{\mathrm{dual}}$ defined by
$T^\#|_{F^*} \in \mathfrak{A}(F^*, X^\#)$ is a nonlinear operator ideal. -/
@[expose]
def OperatorIdeal.dual (A : OperatorIdeal ℝ) : NonlinearIdeal where
  memSet {X F} := {T | A.mem (E := F.dual) (F := LipDualSpace X) (lipTranspose T)}
  rankOne_mem {X F} g e := by
    change A.mem (E := F.dual) (F := LipDualSpace X) (lipTranspose (rankOne g e))
    rw [lipTranspose_rankOne]
    exact A.rankOne_mem (E := F.dual) (F := LipDualSpace X)
      (NormedSpace.inclusionInDoubleDual ℝ F e) g
  add_mem {X F S T} hS hT := by
    change A.mem (E := F.dual) (F := LipDualSpace X) (lipTranspose (S + T))
    rw [lipTranspose_add]
    exact A.add_mem hS hT
  comp_mem {X₀ X F F₀} B {T} C hT := by
    change A.mem (E := F₀.dual) (F := LipDualSpace X₀) (lipTranspose (LipOp.comp B T C))
    rw [lipTranspose_comp]
    exact A.comp_mem (E₀ := F₀.dual) (E := F.dual) (F := LipDualSpace X) (F₀ := LipDualSpace X₀)
      (precompLipDual C) (dualAdj B) hT

/-- Proposition 10 (`main.tex:526-529`): `OperatorIdeal.dual` is a monotone
Lipschitz semi-procedure. -/
theorem isMonotoneSemiProcedure_dual : IsMonotoneSemiProcedure OperatorIdeal.dual :=
  fun _ _ hAB _ _ _ hT ↦ hAB hT

/-- Proposition 11 (`main.tex:535-548`): the Lipschitz finite-rank nonlinear
ideal $\mathfrak{F}^L$ coincides with the Lipschitz dual $(\mathfrak{F})^L_{\mathrm{dual}}$ of
the linear finite-rank operator ideal $\mathfrak{F}$. -/
theorem finiteRankNonlinearIdeal_eq_dual :
    finiteRankNonlinearIdeal = (finiteRankLinearIdeal ℝ).dual := by
  refine le_antisymm ?_ ?_
  · rintro X F T ⟨m, g, e, rfl⟩
    refine ⟨m, fun j ↦ NormedSpace.inclusionInDoubleDual ℝ F (e j), g, ?_⟩
    exact lipTranspose_finsetSum_rankOne Finset.univ g e
  · rintro X F T ⟨m, Φ, g, hT⟩
    let W : Submodule ℝ F := Submodule.span ℝ (Set.range T)
    let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ F)) := Submodule.span ℝ (Set.range Φ)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
    let J := NormedSpace.inclusionInDoubleDualLi ℝ (E := (F : Type))
    have hJV : ∀ w : W, J w.1 ∈ V := by
      rintro ⟨y, hy⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨x, rfl⟩
        have heq : J (T x) = ∑ j : Fin m, g j x • Φ j := by
          ext b
          have hb := congrArg (fun L : StrongDual ℝ F →L[ℝ] LipDual X ↦ L b x) hT
          rw [lipTranspose_apply, FunLike.coe_sum, Finset.sum_apply] at hb
          simp only [ContinuousLinearMap.smulRight_apply, LipOp.finsetSum_apply,
            LipOp.smul_apply] at hb
          change b (T x) = (∑ j : Fin m, g j x • Φ j) b
          rw [FunLike.coe_sum, Finset.sum_apply, hb]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change Φ j b * g j x = g j x * Φ j b
          ring
        rw [heq]
        exact Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V (g j x)
          (Submodule.subset_span ⟨j, rfl⟩)
      · rw [map_zero]; exact V.zero_mem
      · intro u v _ _ hu hv; rw [map_add]; exact V.add_mem hu hv
      · intro c u _ hu; rw [map_smul]; exact V.smul_mem c hu
    let Jres : W →ₗ[ℝ] V :=
      { toFun := fun w ↦ ⟨J w.1, hJV w⟩
        map_add' := fun u v ↦ Subtype.ext (map_add J u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul J c u.1) }
    have hJinj : Function.Injective Jres := fun u v huv ↦
      Subtype.ext (J.injective (congrArg Subtype.val huv))
    have : FiniteDimensional ℝ W := FiniteDimensional.of_injective Jres hJinj
    let k := Module.finrank ℝ W
    let bw := Module.finBasis ℝ W
    have hcoord : ∀ i : Fin k, ∃ b : StrongDual ℝ F, ∀ w : W, b w.1 = bw.coord i w := by
      intro i
      obtain ⟨b, hb, -⟩ := exists_extension_norm_eq W (LinearMap.toContinuousLinearMap (bw.coord i))
      exact ⟨b, fun w ↦ hb w⟩
    choose b hb using hcoord
    refine ⟨k, fun i ↦ lipTranspose T (b i), fun i ↦ (bw i).1, ?_⟩
    ext x
    have hxW : T x ∈ W := Submodule.subset_span ⟨x, rfl⟩
    have hval : T x = ∑ i : Fin k, (bw.repr ⟨T x, hxW⟩ i) • (bw i).1 := by
      have h1 := (congrArg Subtype.val (bw.sum_repr ⟨T x, hxW⟩)).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
    rw [LipOp.finsetSum_apply, hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rankOne_apply, lipTranspose_apply, hb i ⟨T x, hxW⟩, Module.Basis.coord_apply]

/-! ### 6. Injective nonlinear ideals (Proposition 12, Lemma 3, Propositions 13–14) -/

/-- Proposition 12 (`main.tex:609-623`): the injective hull
$\mathfrak{A}^L_{\mathrm{inj}}$ of a nonlinear ideal $\mathfrak{A}^L$, defined by
$J_F \circ T \in \mathfrak{A}^L(X, F^{\mathrm{inj}})$, is a nonlinear ideal. -/
@[expose]
def NonlinearIdeal.inj (A : NonlinearIdeal) : NonlinearIdeal where
  memSet {X F} := {T | A.mem (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap)}
  rankOne_mem {X F} g e :=
    A.compLeft_mem (F₀ := banachInj F) (injEmb F).toContinuousLinearMap (A.rankOne_mem g e)
  add_mem {X F S T} hS hT := by
    change A.mem ((S + T).compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap)
    rw [LipOp.compLeft_add]
    exact A.add_mem hS hT
  comp_mem {X₀ X F F₀} B {T} C hT := by
    obtain ⟨Binj, hcomp, -⟩ := exists_banachInj_extension B
    have heq : (LipOp.comp B T C).compLeft (F₀ := banachInj F₀) (injEmb F₀).toContinuousLinearMap =
        LipOp.comp Binj (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) C := by
      apply LipOp.ext
      intro x
      exact (DFunLike.congr_fun hcomp (T (C x))).symm
    change A.mem ((LipOp.comp B T C).compLeft (F₀ := banachInj F₀)
      (injEmb F₀).toContinuousLinearMap)
    rw [heq]
    exact A.comp_mem Binj C hT

/-- Membership in the injective hull $\mathfrak{A}^L_{\mathrm{inj}}$. -/
@[simp]
theorem NonlinearIdeal.mem_inj_iff (A : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    A.inj.mem T ↔ A.mem (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) := by
  exact (Iff.rfl : T ∈ A.inj.memSet ↔ _ ∈ A.memSet)

/-- Lemma 3 (`main.tex:636-642`): if a Banach space $F$ possesses the metric
extension property, then $\mathfrak{A}^L(X, F) = \mathfrak{A}^L_{\mathrm{inj}}(X, F)$. -/
theorem NonlinearIdeal.inj_mem_iff_of_hasExtensionProperty (A : NonlinearIdeal)
    {X : PointedMetricSpace} {F : RealBanachSpace} (hF : HasExtensionProperty F)
    (T : LipOp X F) :
    A.inj.mem T ↔ A.mem T := by
  constructor
  · intro hT
    obtain ⟨B, hB, -⟩ := hF F (banachInj F) (injEmb F) (ContinuousLinearMap.id ℝ F)
    have h := A.compLeft_mem B hT
    have heq :
        (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap).compLeft B = T := by
      apply LipOp.ext
      intro x
      exact DFunLike.congr_fun hB (T x)
    rwa [heq] at h
  · intro hT
    exact A.compLeft_mem (F₀ := banachInj F) (injEmb F).toContinuousLinearMap hT

/-- Proposition 13 (`main.tex:627-634`) and Proposition 14 (`main.tex:645-652`):
`inj` is a hull Lipschitz procedure. -/
theorem isHullProcedure_inj : IsHullProcedure NonlinearIdeal.inj where
  monotone _ _ hAB _ _ _ hT := hAB hT
  idempotent A := by
    refine le_antisymm (fun {X F T} hT ↦ ?_) (fun {X F T} hT ↦ ?_)
    · change A.inj.mem (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) at hT
      exact (A.inj_mem_iff_of_hasExtensionProperty (hasExtensionProperty_banachInj F) _).1 hT
    · change A.inj.mem (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap)
      exact (A.inj_mem_iff_of_hasExtensionProperty (hasExtensionProperty_banachInj F) _).2 hT
  le_self A _ F _ hT :=
    A.compLeft_mem (F₀ := banachInj F) (injEmb F).toContinuousLinearMap hT

/-- A nonlinear ideal $\mathfrak{A}^L$ is injective if
$\mathfrak{A}^L = \mathfrak{A}^L_{\mathrm{inj}}$. -/
@[expose]
def NonlinearIdeal.IsInjective (A : NonlinearIdeal) : Prop :=
  A = A.inj

/-- Proposition 19 (`main.tex:730-748`): if $[\mathfrak{A}^L, \mathbf{A}^L]$ is a $p$-normed
nonlinear ideal, then $[\mathfrak{A}^L_{\mathrm{inj}}, \mathbf{A}^L_{\mathrm{inj}}]$ with
$\mathbf{A}^L_{\mathrm{inj}}(T) := \mathbf{A}^L(J_F \circ T)$ is a $p$-normed nonlinear ideal. -/
@[expose]
def PNormedNonlinearIdeal.inj {p : ℝ} (A : PNormedNonlinearIdeal p) :
    PNormedNonlinearIdeal p where
  toNonlinearIdeal := A.toNonlinearIdeal.inj
  hp_pos := A.hp_pos
  hp_le_one := A.hp_le_one
  pnorm {X F} T := A.pnorm (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap)
  pnorm_nonneg hT := A.pnorm_nonneg hT
  pnorm_rankOne {X F} g e := by
    rw [compLeft_rankOne, A.pnorm_rankOne]
    simp [(injEmb F).norm_map e]
  pnorm_add_rpow_le hS hT := by
    rw [LipOp.compLeft_add]
    exact A.pnorm_add_rpow_le hS hT
  pnorm_comp_le {X₀ X F F₀} B {T} C hT := by
    obtain ⟨Binj, hcomp, hnorm⟩ := exists_banachInj_extension B
    have heq : (LipOp.comp B T C).compLeft (F₀ := banachInj F₀) (injEmb F₀).toContinuousLinearMap =
        LipOp.comp Binj (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) C := by
      apply LipOp.ext
      intro x
      exact (DFunLike.congr_fun hcomp (T (C x))).symm
    rw [heq]
    calc
      A.pnorm (LipOp.comp Binj (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) C)
        ≤ ‖Binj‖ * A.pnorm (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) *
            C.lipConst := A.pnorm_comp_le Binj C hT
      _ = ‖B‖ * A.pnorm (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) *
            C.lipConst := by rw [hnorm]

/-- The $p$-norm on the injective hull is
$\mathbf{A}^L_{\mathrm{inj}}(T) = \mathbf{A}^L(J_F \circ T)$. -/
@[simp]
theorem PNormedNonlinearIdeal.inj_pnorm_eq {p : ℝ} (A : PNormedNonlinearIdeal p)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    A.inj.pnorm T = A.pnorm (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) :=
  (rfl : A.inj.pnorm T = _)

/-- If $F$ possesses the metric extension property, then $\mathbf{A}^L_{\mathrm{inj}}(T) =
\mathbf{A}^L(T)$ on $\mathfrak{A}^L(X, F)$. -/
theorem PNormedNonlinearIdeal.inj_pnorm_eq_of_hasExtensionProperty {p : ℝ}
    (A : PNormedNonlinearIdeal p) {X : PointedMetricSpace} {F : RealBanachSpace}
    (hF : HasExtensionProperty F) {T : LipOp X F} (hT : A.mem T) :
    A.inj.pnorm T = A.pnorm T := by
  refine le_antisymm ?_ ?_
  · change A.pnorm (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) ≤ A.pnorm T
    calc
      A.pnorm (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap)
        ≤ ‖(injEmb F).toContinuousLinearMap‖ * A.pnorm T := A.pnorm_compLeft_le _ hT
      _ ≤ 1 * A.pnorm T :=
        mul_le_mul_of_nonneg_right (LinearIsometry.norm_toContinuousLinearMap_le (injEmb F))
          (A.pnorm_nonneg hT)
      _ = A.pnorm T := one_mul _
  · obtain ⟨B, hB, hBnorm⟩ := hF F (banachInj F) (injEmb F) (ContinuousLinearMap.id ℝ F)
    have heq :
        (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap).compLeft B = T := by
      apply LipOp.ext
      intro x; exact DFunLike.congr_fun hB (T x)
    have hJT : A.mem (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) :=
      A.compLeft_mem (F₀ := banachInj F) (injEmb F).toContinuousLinearMap hT
    calc
      A.pnorm T = A.pnorm
          ((T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap).compLeft B) := by
          rw [heq]
      _ ≤ ‖B‖ * A.inj.pnorm T := A.pnorm_compLeft_le B hJT
      _ ≤ 1 * A.inj.pnorm T := by
          rw [hBnorm]
          exact mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (A.pnorm_nonneg hJT)
      _ = A.inj.pnorm T := one_mul _

/-- Completeness transfers to the injective hull $[\mathfrak{A}^L_{\mathrm{inj}},
\mathbf{A}^L_{\mathrm{inj}}]$. -/
theorem PNormedNonlinearIdeal.isComplete_inj {p : ℝ} {A : PNormedNonlinearIdeal p}
    (hA : A.IsComplete) : A.inj.IsComplete := by
  intro X F u hu hcauchy
  let J : F →L[ℝ] banachInj F := (injEmb F).toContinuousLinearMap
  have hJnorm_eq : ∀ V : LipOp X F, ‖V.compLeft (F₀ := banachInj F) J‖ = ‖V‖ := fun V ↦ by
    refine le_antisymm ?_ ?_
    · calc
        ‖V.compLeft (F₀ := banachInj F) J‖ ≤ ‖J‖ * ‖V‖ := V.norm_compLeft_le J
        _ ≤ 1 * ‖V‖ :=
          mul_le_mul_of_nonneg_right (LinearIsometry.norm_toContinuousLinearMap_le (injEmb F))
            (norm_nonneg V)
        _ = ‖V‖ := one_mul _
    · refine (V.norm_le_iff (norm_nonneg _)).2 fun x y ↦ ?_
      have h := (V.compLeft (F₀ := banachInj F) J).norm_sub_le_norm_mul_dist x y
      simpa [J, ← map_sub, (injEmb F).norm_map] using h
  have hJu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      A.pnorm ((u m).compLeft (F₀ := banachInj F) J -
        (u n).compLeft (F₀ := banachInj F) J) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← LipOp.compLeft_sub]
    exact hN m hm n hn
  obtain ⟨S, hS, hSlim⟩ :=
    hA X (banachInj F) (fun n ↦ (u n).compLeft (F₀ := banachInj F) J) hu hJu_cauchy
  have hu_lip_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← hJnorm_eq (u m - u n)]
    exact (A.norm_le_pnorm (A.inj.sub_mem (hu m) (hu n))).trans_lt (hN m hm n hn)
  obtain ⟨T, hTlim⟩ := cauchySeq_tendsto_of_complete hu_lip_cauchy
  have hJT : T.compLeft (F₀ := banachInj F) J = S := by
    have h1 : Tendsto (fun n ↦ (u n).compLeft (F₀ := banachInj F) J) atTop
        (𝓝 (T.compLeft (F₀ := banachInj F) J)) := by
      rw [Metric.tendsto_atTop] at hTlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hTlim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← LipOp.compLeft_sub, hJnorm_eq]
      simpa [dist_eq_norm] using hN n hn
    have h2 : Tendsto (fun n ↦ (u n).compLeft (F₀ := banachInj F) J) atTop (𝓝 S) := by
      rw [Metric.tendsto_atTop] at hSlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hSlim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (A.pnorm_nonneg (A.sub_mem hS (hu n)))] at h
      exact (A.norm_le_pnorm (A.sub_mem hS (hu n))).trans_lt h
    exact tendsto_nhds_unique h1 h2
  have hT_mem : A.inj.mem T := by
    change A.mem (T.compLeft (F₀ := banachInj F) J)
    rwa [hJT]
  refine ⟨T, hT_mem, ?_⟩
  have heq : (fun n ↦ A.inj.pnorm (T - u n)) =
      fun n ↦ A.pnorm (S - (u n).compLeft (F₀ := banachInj F) J) := by
    ext n
    change A.pnorm ((T - u n).compLeft (F₀ := banachInj F) J) = _
    rw [LipOp.compLeft_sub, hJT]
  rwa [heq]

end Papers.arxiv_1806_06060

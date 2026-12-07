module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pointed Metric Spaces, Banach Spaces, and Pointed Lipschitz Operators

Foundational carriers and Banach-space structure for Banach spaces over a scalar field
$\mathbb{K}$ (`BanachSpace 𝕜`), real Banach spaces (`RealBanachSpace`), and basepoint-preserving
Lipschitz maps and operators acting between pointed metric spaces and real Banach spaces.

## Main declarations

- `PointedMetricSpace`: bundled pointed metric spaces `(X, d, o)` (`main.tex:56`).
- `BanachSpace`: bundled Banach spaces `(E, ‖·‖)` over a scalar field `𝕜` with
  `scalarBanach`, `BanachSpace.dual`, `BanachSpace.bidual`, and `BanachSpace.toPointed`
  (`main.tex:56`).
- `RealBanachSpace`: `BanachSpace ℝ`, with canonical pointed coercion `RealBanachSpace.toPointed`,
  scalar space `realBanach`, `RealBanachSpace.dual`, and `RealBanachSpace.bidual`.
- `LipMap`: basepoint-preserving Lipschitz maps between pointed metric spaces with optimal
  Lipschitz constant `LipMap.lipConst`, identity, composition, and `toLipMap`.
- `LipOp`: Banach space of pointed Lipschitz operators `X → F` (with `‖T‖ = T.lipConst`),
  linear coercion `ofLinear`, bundled space `lipSpace`, and Lipschitz dual `LipDual` /
  `LipDualSpace`.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Section 1 (lines 53–99) and
  Section 3 (lines 228–310): notations for $(X, d, o)$, $\mathbb{K}$, $\mathrm{Lip}_0(X, Y)$,
  $\mathrm{Lip}_0(X, F)$, $X^\#$, $E^*$, and $E^{**}$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Pointed metric spaces and Banach spaces -/

/-- A metric space equipped with a distinguished basepoint (`main.tex:56`). -/
structure PointedMetricSpace where
  /-- The underlying type of the metric space. -/
  carrier : Type
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- The distinguished basepoint. -/
  basepoint : carrier

instance : CoeSort PointedMetricSpace Type := ⟨PointedMetricSpace.carrier⟩

instance (X : PointedMetricSpace) : MetricSpace X := X.metricSpace

/-- Construct a `PointedMetricSpace` from a metric space and a basepoint. -/
abbrev PointedMetricSpace.of (X : Type) [MetricSpace X] (o : X) : PointedMetricSpace :=
  ⟨X, o⟩

/-- A Banach space over a scalar field `𝕜` bundled for quantification across operator ideals
(`main.tex:56`). -/
structure BanachSpace (𝕜 : Type) [NontriviallyNormedField 𝕜] where
  /-- The underlying vector space. -/
  carrier : Type
  /-- The normed additive group structure. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- The normed vector space structure over `𝕜`. -/
  [normedSpace : NormedSpace 𝕜 carrier]
  /-- Completeness of the norm metric. -/
  [completeSpace : CompleteSpace carrier]

instance (𝕜 : Type) [NontriviallyNormedField 𝕜] : CoeSort (BanachSpace 𝕜) Type :=
  ⟨BanachSpace.carrier⟩

instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (E : BanachSpace 𝕜) :
    NormedAddCommGroup E :=
  E.normedAddCommGroup

instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (E : BanachSpace 𝕜) : NormedSpace 𝕜 E :=
  E.normedSpace

instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (E : BanachSpace 𝕜) : CompleteSpace E :=
  E.completeSpace

/-- Construct a `BanachSpace 𝕜` from a complete normed `𝕜`-vector space. -/
abbrev BanachSpace.of (𝕜 : Type) [NontriviallyNormedField 𝕜] (E : Type)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] : BanachSpace 𝕜 :=
  ⟨E⟩

/-- View a Banach space as a pointed metric space with basepoint `0`. -/
abbrev BanachSpace.toPointed {𝕜 : Type} [NontriviallyNormedField 𝕜] (E : BanachSpace 𝕜) :
    PointedMetricSpace :=
  ⟨E, 0⟩

/-- The scalar field `𝕜` as a `BanachSpace 𝕜` (when complete, e.g. `[RCLike 𝕜]`). -/
abbrev scalarBanach (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] : BanachSpace 𝕜 :=
  ⟨𝕜⟩

/-- The strong dual `StrongDual 𝕜 E` of a Banach space over `𝕜` (`main.tex:56`). -/
abbrev BanachSpace.dual {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (E : BanachSpace 𝕜) : BanachSpace 𝕜 :=
  ⟨StrongDual 𝕜 E⟩

/-- The double dual `StrongDual 𝕜 (StrongDual 𝕜 E)` of a Banach space over `𝕜`
(`main.tex:56`). -/
abbrev BanachSpace.bidual {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (E : BanachSpace 𝕜) : BanachSpace 𝕜 :=
  ⟨StrongDual 𝕜 (StrongDual 𝕜 E)⟩

/-- A real Banach space bundled for quantification across nonlinear operator ideals. -/
abbrev RealBanachSpace := BanachSpace ℝ

/-- Construct a `RealBanachSpace` from a complete real normed space. -/
abbrev RealBanachSpace.of (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    RealBanachSpace :=
  BanachSpace.of ℝ E

/-- View a real Banach space as a pointed metric space with basepoint `0`. -/
abbrev RealBanachSpace.toPointed (E : RealBanachSpace) : PointedMetricSpace :=
  BanachSpace.toPointed E

/-- The real scalar field `ℝ` as a `RealBanachSpace`. -/
abbrev realBanach : RealBanachSpace := scalarBanach ℝ

/-- The strong dual `StrongDual ℝ E` of a real Banach space as a `RealBanachSpace`. -/
abbrev RealBanachSpace.dual (E : RealBanachSpace) : RealBanachSpace :=
  BanachSpace.dual E

/-- The double dual `StrongDual ℝ (StrongDual ℝ E)` of a real Banach space. -/
abbrev RealBanachSpace.bidual (E : RealBanachSpace) : RealBanachSpace :=
  BanachSpace.bidual E

/-! ### 2. Basepoint-preserving Lipschitz maps `LipMap X Y` -/

/-- A basepoint-preserving Lipschitz map between pointed metric spaces. -/
@[ext]
structure LipMap (X Y : PointedMetricSpace) where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Existence of a finite Lipschitz constant. -/
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K toFun
  /-- Preservation of the basepoint. -/
  map_basepoint : toFun X.basepoint = Y.basepoint

namespace LipMap

section General

variable {X Y Z W : PointedMetricSpace}

instance instFunLike : FunLike (LipMap X Y) X Y where
  coe := LipMap.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : X → Y) (hlip : ∃ K : ℝ≥0, LipschitzWith K f)
    (h0 : f X.basepoint = Y.basepoint) :
    ((⟨f, hlip, h0⟩ : LipMap X Y) : X → Y) = f := rfl

@[simp, grind =]
theorem apply_basepoint (T : LipMap X Y) : T X.basepoint = Y.basepoint :=
  T.map_basepoint

/-- The optimal Lipschitz constant $\mathrm{Lip}(T)$ of a pointed Lipschitz map. -/
@[expose] def lipConst (T : LipMap X Y) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (T x) (T y) ≤ C * dist x y}

/-- Definitional unfolding of `LipMap.lipConst`. -/
theorem lipConst_def (T : LipMap X Y) :
    T.lipConst = sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (T x) (T y) ≤ C * dist x y} := rfl

private theorem lipSet_nonempty (T : LipMap X Y) :
    {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (T x) (T y) ≤ C * dist x y}.Nonempty :=
  let ⟨K, hK⟩ := T.lipschitz
  ⟨K, K.coe_nonneg, fun x y ↦ hK.dist_le_mul x y⟩

/-- The optimal Lipschitz constant is nonnegative. -/
theorem lipConst_nonneg (T : LipMap X Y) : 0 ≤ T.lipConst :=
  le_csInf (lipSet_nonempty T) fun _ hC ↦ hC.1

/-- Every pointed Lipschitz map attains its optimal Lipschitz constant. -/
theorem dist_le_lipConst_mul_dist (T : LipMap X Y) (x y : X) :
    dist (T x) (T y) ≤ T.lipConst * dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hd : 0 < dist x y := dist_pos.2 hxy
  rw [← div_le_iff₀ hd]
  exact le_csInf (lipSet_nonempty T) fun _ hC ↦ (div_le_iff₀ hd).2 (hC.2 x y)

/-- Characterization of upper bounds on `LipMap.lipConst`. -/
theorem lipConst_le_iff (T : LipMap X Y) {C : ℝ} (hC : 0 ≤ C) :
    T.lipConst ≤ C ↔ ∀ x y : X, dist (T x) (T y) ≤ C * dist x y :=
  ⟨fun h x y ↦ (T.dist_le_lipConst_mul_dist x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg),
   fun h ↦ csInf_le ⟨0, fun _ hc ↦ hc.1⟩ ⟨hC, h⟩⟩

/-- Bundled `LipschitzWith` witness at the optimal constant `T.lipConst`. -/
theorem lipschitzWith_lipConst (T : LipMap X Y) :
    LipschitzWith ⟨T.lipConst, T.lipConst_nonneg⟩ T :=
  LipschitzWith.of_dist_le_mul T.dist_le_lipConst_mul_dist

/-- A pointed Lipschitz map has Lipschitz constant zero iff it sends every point to the target
basepoint. -/
theorem lipConst_eq_zero_iff (T : LipMap X Y) :
    T.lipConst = 0 ↔ ∀ x : X, T x = Y.basepoint := by
  constructor
  · intro h x
    have hx := T.dist_le_lipConst_mul_dist x X.basepoint
    rw [h, zero_mul, T.apply_basepoint] at hx
    exact dist_le_zero.1 hx
  · intro h
    refine le_antisymm ((T.lipConst_le_iff le_rfl).2 fun x y ↦ ?_) T.lipConst_nonneg
    simp [h x, h y]

/-- The identity map on a pointed metric space. -/
@[expose] def id (X : PointedMetricSpace) : LipMap X X where
  toFun x := x
  lipschitz := ⟨1, LipschitzWith.id⟩
  map_basepoint := rfl

@[simp, grind =]
theorem id_apply (X : PointedMetricSpace) (x : X) : LipMap.id X x = x := rfl

/-- The identity map has Lipschitz constant at most `1`. -/
theorem lipConst_id_le (X : PointedMetricSpace) : (LipMap.id X).lipConst ≤ 1 :=
  ((LipMap.id X).lipConst_le_iff zero_le_one).2 fun x y ↦ by simp

/-- On a nontrivial pointed metric space, the identity map has Lipschitz constant `1`. -/
theorem lipConst_id (X : PointedMetricSpace) [Nontrivial X] : (LipMap.id X).lipConst = 1 := by
  refine le_antisymm (lipConst_id_le X) ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd : 0 < dist x y := dist_pos.2 hxy
  have h := (LipMap.id X).dist_le_lipConst_mul_dist x y
  simp only [id_apply] at h
  nlinarith

/-- Composition of pointed Lipschitz maps. -/
@[expose] def comp (B : LipMap Y Z) (A : LipMap X Y) : LipMap X Z where
  toFun x := B (A x)
  lipschitz :=
    let ⟨KB, hB⟩ := B.lipschitz
    let ⟨KA, hA⟩ := A.lipschitz
    ⟨KB * KA, hB.comp hA⟩
  map_basepoint := by simp

@[simp, grind =]
theorem comp_apply (B : LipMap Y Z) (A : LipMap X Y) (x : X) : (B.comp A) x = B (A x) := rfl

@[simp]
theorem comp_id (T : LipMap X Y) : T.comp (LipMap.id X) = T := rfl

@[simp]
theorem id_comp (T : LipMap X Y) : (LipMap.id Y).comp T = T := rfl

theorem comp_assoc (C : LipMap Z W) (B : LipMap Y Z) (A : LipMap X Y) :
    (C.comp B).comp A = C.comp (B.comp A) := rfl

/-- Submultiplicativity of the Lipschitz constant under composition. -/
theorem lipConst_comp_le (B : LipMap Y Z) (A : LipMap X Y) :
    (B.comp A).lipConst ≤ B.lipConst * A.lipConst :=
  ((B.comp A).lipConst_le_iff (mul_nonneg B.lipConst_nonneg A.lipConst_nonneg)).2 fun x y ↦
    calc
      dist (B (A x)) (B (A y)) ≤ B.lipConst * dist (A x) (A y) :=
        B.dist_le_lipConst_mul_dist (A x) (A y)
      _ ≤ B.lipConst * (A.lipConst * dist x y) :=
        mul_le_mul_of_nonneg_left (A.dist_le_lipConst_mul_dist x y) B.lipConst_nonneg
      _ = B.lipConst * A.lipConst * dist x y := (mul_assoc _ _ _).symm

/-- The constant basepoint map `X → Y`. -/
@[expose] def constBase (X Y : PointedMetricSpace) : LipMap X Y where
  toFun _ := Y.basepoint
  lipschitz := ⟨0, LipschitzWith.const Y.basepoint⟩
  map_basepoint := rfl

@[simp]
theorem constBase_apply (X Y : PointedMetricSpace) (x : X) :
    constBase X Y x = Y.basepoint := rfl

@[simp]
theorem lipConst_constBase (X Y : PointedMetricSpace) : (constBase X Y).lipConst = 0 :=
  (lipConst_eq_zero_iff _).2 fun _ ↦ rfl

end General

end LipMap

/-- View a bounded linear operator `B : E →L[ℝ] F` as a pointed Lipschitz map. -/
@[expose]
def toLipMap {E F : RealBanachSpace} (B : E →L[ℝ] F) : LipMap E.toPointed F.toPointed where
  toFun x := B x
  lipschitz := ⟨‖B‖₊, B.lipschitzWith⟩
  map_basepoint := map_zero B

@[simp, grind =]
theorem toLipMap_apply {E F : RealBanachSpace} (B : E →L[ℝ] F) (x : E) :
    (toLipMap B x : F) = B x := rfl

@[simp]
theorem toLipMap_id (E : RealBanachSpace) :
    toLipMap (ContinuousLinearMap.id ℝ E) = LipMap.id E.toPointed := by ext x; rfl

theorem toLipMap_comp {E F G : RealBanachSpace} (B : F →L[ℝ] G) (A : E →L[ℝ] F) :
    toLipMap (B.comp A) = (toLipMap B).comp (toLipMap A) := by ext x; rfl

/-- The Lipschitz constant of a bounded linear operator equals its operator norm. -/
@[simp]
theorem lipConst_toLipMap {E F : RealBanachSpace} (B : E →L[ℝ] F) :
    (toLipMap B).lipConst = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · exact ((toLipMap B).lipConst_le_iff (norm_nonneg B)).2 fun x y ↦ by
      change dist (B x) (B y) ≤ ‖B‖ * dist x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact B.le_opNorm (x - y)
  · exact B.opNorm_le_bound (toLipMap B).lipConst_nonneg fun x ↦ by
      have h := (toLipMap B).dist_le_lipConst_mul_dist x (0 : E)
      change dist (B x) (B 0) ≤ (toLipMap B).lipConst * dist x (0 : E) at h
      simpa [dist_eq_norm] using h

/-! ### 3. Banach space `LipOp X F` of pointed Lipschitz operators `X → F` -/

/-- A basepoint-preserving Lipschitz operator from a pointed metric space `X` into a real Banach
space `F` ($\mathrm{Lip}_0(X, F)$). -/
structure LipOp (X : PointedMetricSpace) (F : RealBanachSpace) where
  /-- The underlying pointed Lipschitz map `X → F.toPointed`. -/
  toLipMap : LipMap X F.toPointed

namespace LipOp

section Basic

variable {X X₀ : PointedMetricSpace} {F F₀ : RealBanachSpace}

instance instFunLike : FunLike (LipOp X F) X F where
  coe T := T.toLipMap.toFun
  coe_injective S T h := by
    cases S with | mk s =>
    cases T with | mk t =>
    congr 1
    exact DFunLike.coe_injective h

@[ext]
theorem ext {S T : LipOp X F} (h : ∀ x : X, S x = T x) : S = T :=
  DFunLike.ext S T h

@[simp]
theorem coe_mk (T : LipMap X F.toPointed) (x : X) : (⟨T⟩ : LipOp X F) x = T x := rfl

@[simp]
theorem toLipMap_apply_eq (T : LipOp X F) (x : X) : (T.toLipMap x : F) = T x := rfl

@[simp, grind =]
theorem apply_basepoint (T : LipOp X F) : T X.basepoint = 0 := T.toLipMap.map_basepoint

/-- Construct a `LipOp X F` directly from a function, Lipschitz witness, and basepoint vanishing. -/
@[expose] def mkOfFun (f : X → F) (hlip : ∃ K : ℝ≥0, LipschitzWith K f) (h0 : f X.basepoint = 0) :
    LipOp X F :=
  ⟨⟨f, hlip, h0⟩⟩

@[simp]
theorem mkOfFun_apply (f : X → F) (hlip : ∃ K : ℝ≥0, LipschitzWith K f)
    (h0 : f X.basepoint = 0) (x : X) :
    mkOfFun f hlip h0 x = f x := rfl

/-- Optimal Lipschitz constant $\mathrm{Lip}(T)$ of $T \in \mathrm{Lip}_0(X, F)$. -/
@[expose] def lipConst (T : LipOp X F) : ℝ := T.toLipMap.lipConst

@[simp]
theorem toLipMap_lipConst (T : LipOp X F) : T.toLipMap.lipConst = T.lipConst := rfl

theorem lipConst_nonneg (T : LipOp X F) : 0 ≤ T.lipConst := T.toLipMap.lipConst_nonneg

theorem norm_sub_le_lipConst_mul_dist (T : LipOp X F) (x y : X) :
    ‖T x - T y‖ ≤ T.lipConst * dist x y := by
  have h := T.toLipMap.dist_le_lipConst_mul_dist x y
  change dist (T x) (T y) ≤ T.lipConst * dist x y at h
  rwa [dist_eq_norm] at h

theorem lipConst_le_iff (T : LipOp X F) {C : ℝ} (hC : 0 ≤ C) :
    T.lipConst ≤ C ↔ ∀ x y : X, ‖T x - T y‖ ≤ C * dist x y := by
  rw [lipConst, T.toLipMap.lipConst_le_iff hC]
  exact forall₂_congr fun x y ↦ by change dist (T x) (T y) ≤ _ ↔ _; rw [dist_eq_norm]

instance instZero : Zero (LipOp X F) :=
  ⟨mkOfFun (fun _ ↦ 0) ⟨0, LipschitzWith.const 0⟩ rfl⟩

instance instAdd : Add (LipOp X F) :=
  ⟨fun S T ↦ mkOfFun (fun x ↦ S x + T x)
    (let ⟨KS, hS⟩ := S.toLipMap.lipschitz
     let ⟨KT, hT⟩ := T.toLipMap.lipschitz
     ⟨KS + KT, hS.add hT⟩)
    (by simp)⟩

instance instNeg : Neg (LipOp X F) :=
  ⟨fun T ↦ mkOfFun (fun x ↦ -T x)
    (let ⟨K, hT⟩ := T.toLipMap.lipschitz
     ⟨K, hT.neg⟩)
    (by simp)⟩

instance instSub : Sub (LipOp X F) :=
  ⟨fun S T ↦ mkOfFun (fun x ↦ S x - T x)
    (let ⟨KS, hS⟩ := S.toLipMap.lipschitz
     let ⟨KT, hT⟩ := T.toLipMap.lipschitz
     ⟨KS + KT, hS.sub hT⟩)
    (by simp)⟩

instance instSMul : SMul ℝ (LipOp X F) :=
  ⟨fun c T ↦ mkOfFun (fun x ↦ c • T x)
    (by
      obtain ⟨K, hT⟩ := T.toLipMap.lipschitz
      let c₀ : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
      refine ⟨c₀ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, NNReal.coe_mul, mul_assoc]
      have hxy : ‖T x - T y‖ ≤ K * dist x y := by
        change ‖T.toLipMap.toFun x - T.toLipMap.toFun y‖ ≤ K * dist x y
        simpa [dist_eq_norm] using hT.dist_le_mul x y
      exact mul_le_mul_of_nonneg_left hxy (abs_nonneg c))
    (by simp)⟩

@[simp, grind =] theorem zero_apply (x : X) : (0 : LipOp X F) x = 0 := rfl
@[simp, grind =] theorem add_apply (S T : LipOp X F) (x : X) : (S + T) x = S x + T x := rfl
@[simp, grind =] theorem neg_apply (T : LipOp X F) (x : X) : (-T) x = -T x := rfl
@[simp, grind =] theorem sub_apply (S T : LipOp X F) (x : X) : (S - T) x = S x - T x := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (T : LipOp X F) (x : X) : (c • T) x = c • T x := rfl

instance instAddCommGroup : AddCommGroup (LipOp X F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

instance instModule : Module ℝ (LipOp X F) where
  one_smul a := by ext x; exact one_smul ℝ (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_smul c d (a x)
  zero_smul a := by ext x; exact zero_smul ℝ (a x)

@[simp]
theorem finsetSum_apply {ι : Type*} (s : Finset ι) (f : ι → LipOp X F) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

theorem lipConst_zero : (0 : LipOp X F).lipConst = 0 :=
  (LipMap.lipConst_eq_zero_iff _).2 fun _ ↦ rfl

theorem lipConst_add_le (S T : LipOp X F) : (S + T).lipConst ≤ S.lipConst + T.lipConst :=
  ((S + T).lipConst_le_iff (add_nonneg S.lipConst_nonneg T.lipConst_nonneg)).2 fun x y ↦ by
    rw [add_apply, add_apply, show S x + T x - (S y + T y) = (S x - S y) + (T x - T y) by abel,
      add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (S.norm_sub_le_lipConst_mul_dist x y) (T.norm_sub_le_lipConst_mul_dist x y))

theorem lipConst_smul (c : ℝ) (T : LipOp X F) : (c • T).lipConst = |c| * T.lipConst := by
  have hle (a : ℝ) (U : LipOp X F) : (a • U).lipConst ≤ |a| * U.lipConst :=
    ((a • U).lipConst_le_iff (mul_nonneg (abs_nonneg a) U.lipConst_nonneg)).2 fun x y ↦ by
      rw [smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (U.norm_sub_le_lipConst_mul_dist x y) (abs_nonneg a)
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, abs_zero, zero_mul, lipConst_zero]
  refine le_antisymm (hle c T) ?_
  have hpos : 0 < |c| := abs_pos.2 hc
  have hmul := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • T)) hpos.le
  rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

theorem lipConst_neg (T : LipOp X F) : (-T).lipConst = T.lipConst := by
  simpa using lipConst_smul (-1 : ℝ) T

theorem eq_zero_of_lipConst_eq_zero {T : LipOp X F} (h : T.lipConst = 0) : T = 0 := by
  ext x
  exact (LipMap.lipConst_eq_zero_iff T.toLipMap).1 h x

/-- Normed additive commutative group structure on `LipOp X F`, with `‖T‖ = Lip(T)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LipOp X F) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := lipConst
      map_zero' := lipConst_zero
      add_le' := lipConst_add_le
      neg' := lipConst_neg
      eq_zero_of_map_eq_zero' := fun _ ↦ eq_zero_of_lipConst_eq_zero }

theorem norm_def (T : LipOp X F) : ‖T‖ = T.lipConst := rfl

@[simp]
theorem lipConst_eq_norm (T : LipOp X F) : T.lipConst = ‖T‖ := rfl

instance instNormedSpace : NormedSpace ℝ (LipOp X F) where
  norm_smul_le c T := by
    rw [norm_def, norm_def, Real.norm_eq_abs, lipConst_smul]

theorem norm_sub_le_norm_mul_dist (T : LipOp X F) (x y : X) :
    ‖T x - T y‖ ≤ ‖T‖ * dist x y :=
  T.norm_sub_le_lipConst_mul_dist x y

theorem norm_apply_le_norm_mul_dist (T : LipOp X F) (x : X) :
    ‖T x‖ ≤ ‖T‖ * dist x X.basepoint := by
  simpa using T.norm_sub_le_norm_mul_dist x X.basepoint

theorem norm_le_iff (T : LipOp X F) {C : ℝ} (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ x y : X, ‖T x - T y‖ ≤ C * dist x y :=
  T.lipConst_le_iff hC

/-- Completeness of `LipOp X F` for every real Banach space `F`. -/
instance instCompleteSpace : CompleteSpace (LipOp X F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : X, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    by_cases hdx : dist x X.basepoint = 0
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      have hx : x = X.basepoint := dist_eq_zero.1 hdx
      subst hx
      simpa using hε
    · have hdpos : 0 < dist x X.basepoint := lt_of_le_of_ne dist_nonneg (Ne.symm hdx)
      obtain ⟨N, hN⟩ := hu (ε / dist x X.basepoint) (div_pos hε hdpos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn ⊢
      calc
        ‖u m x - u n x‖ = ‖(u m - u n) x‖ := rfl
        _ ≤ ‖u m - u n‖ * dist x X.basepoint := (u m - u n).norm_apply_le_norm_mul_dist x
        _ < (ε / dist x X.basepoint) * dist x X.basepoint :=
          mul_lt_mul_of_pos_right hmn hdpos
        _ = ε := div_mul_cancel₀ ε hdpos.ne'
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  have hg0 : g X.basepoint = 0 := by
    have h0 : Tendsto (fun n ↦ u n X.basepoint) atTop (𝓝 (0 : F)) := by
      simp only [apply_basepoint]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hg X.basepoint) h0
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X,
      ‖(g x - u n x) - (g y - u n y)‖ ≤ ε * dist x y := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn x y ↦ ?_⟩
    have htend : Tendsto (fun m ↦ ‖(u m x - u n x) - (u m y - u n y)‖) atTop
        (𝓝 ‖(g x - u n x) - (g y - u n y)‖) :=
      (((hg x).sub tendsto_const_nhds).sub ((hg y).sub tendsto_const_nhds)).norm
    refine le_of_tendsto htend (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    have hmn : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hN m hm n hn
    calc
      ‖(u m x - u n x) - (u m y - u n y)‖ = ‖(u m - u n) x - (u m - u n) y‖ := rfl
      _ ≤ ‖u m - u n‖ * dist x y := (u m - u n).norm_sub_le_norm_mul_dist x y
      _ ≤ ε * dist x y := mul_le_mul_of_nonneg_right hmn.le dist_nonneg
  obtain ⟨N₁, hN₁⟩ := htail 1 zero_lt_one
  have hg_lip : ∃ K : ℝ≥0, LipschitzWith K g := by
    refine ⟨⟨‖u N₁‖ + 1, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hN₁ N₁ le_rfl x y
    have h2 := (u N₁).norm_sub_le_norm_mul_dist x y
    have htri : g x - g y = ((g x - u N₁ x) - (g y - u N₁ y)) + (u N₁ x - u N₁ y) := by abel
    rw [htri]
    calc
      ‖((g x - u N₁ x) - (g y - u N₁ y)) + (u N₁ x - u N₁ y)‖
        ≤ ‖(g x - u N₁ x) - (g y - u N₁ y)‖ + ‖u N₁ x - u N₁ y‖ := norm_add_le _ _
      _ ≤ 1 * dist x y + ‖u N₁‖ * dist x y := add_le_add h1 h2
      _ = (‖u N₁‖ + 1) * dist x y := by ring
  let T : LipOp X F := mkOfFun g hg_lip hg0
  refine ⟨T, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖T - u n‖ ≤ ε / 2 := ((T - u n).norm_le_iff (half_pos hε).le).2 (hN n hn)
  linarith

/-- Postcompose `T : LipOp X F` with a bounded linear map `B : F →L[ℝ] F₀`. -/
@[expose] def compLeft (B : F →L[ℝ] F₀) (T : LipOp X F) : LipOp X F₀ :=
  ⟨(Papers.arxiv_1806_06060.toLipMap B).comp T.toLipMap⟩

/-- Precompose `T : LipOp X F` with a pointed Lipschitz map `A : LipMap X₀ X`. -/
@[expose] def compRight (T : LipOp X F) (A : LipMap X₀ X) : LipOp X₀ F :=
  ⟨T.toLipMap.comp A⟩

/-- Two-sided composition $B \circ T \circ A$ for `B : F →L[ℝ] F₀`, `T : LipOp X F`, and
`A : LipMap X₀ X`. -/
@[expose] def comp (B : F →L[ℝ] F₀) (T : LipOp X F) (A : LipMap X₀ X) : LipOp X₀ F₀ :=
  ⟨(Papers.arxiv_1806_06060.toLipMap B).comp (T.toLipMap.comp A)⟩

@[simp, grind =]
theorem compLeft_apply (B : F →L[ℝ] F₀) (T : LipOp X F) (x : X) :
    T.compLeft B x = B (T x) := rfl

@[simp, grind =]
theorem compRight_apply (T : LipOp X F) (A : LipMap X₀ X) (x : X₀) :
    T.compRight A x = T (A x) := rfl

@[simp, grind =]
theorem comp_apply (B : F →L[ℝ] F₀) (T : LipOp X F) (A : LipMap X₀ X) (x : X₀) :
    comp B T A x = B (T (A x)) := rfl

@[simp]
theorem comp_id (T : LipOp X F) : comp (ContinuousLinearMap.id ℝ F) T (LipMap.id X) = T := by
  ext x; rfl

theorem comp_add (B : F →L[ℝ] F₀) (S T : LipOp X F) (A : LipMap X₀ X) :
    comp B (S + T) A = comp B S A + comp B T A := by
  ext x; exact map_add B (S (A x)) (T (A x))

theorem comp_smul (B : F →L[ℝ] F₀) (c : ℝ) (T : LipOp X F) (A : LipMap X₀ X) :
    comp B (c • T) A = c • comp B T A := by
  ext x; exact map_smul B c (T (A x))

theorem compLeft_add (B : F →L[ℝ] F₀) (S T : LipOp X F) :
    (S + T).compLeft B = S.compLeft B + T.compLeft B := by
  ext x; exact map_add B (S x) (T x)

theorem compLeft_sub (B : F →L[ℝ] F₀) (S T : LipOp X F) :
    (S - T).compLeft B = S.compLeft B - T.compLeft B := by
  ext x; exact map_sub B (S x) (T x)

theorem compLeft_smul (B : F →L[ℝ] F₀) (c : ℝ) (T : LipOp X F) :
    (c • T).compLeft B = c • T.compLeft B := by
  ext x; exact map_smul B c (T x)

theorem norm_comp_le (B : F →L[ℝ] F₀) (T : LipOp X F) (A : LipMap X₀ X) :
    ‖comp B T A‖ ≤ ‖B‖ * ‖T‖ * A.lipConst := by
  refine ((comp B T A).norm_le_iff
    (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg T)) A.lipConst_nonneg)).2 fun x y ↦ ?_
  calc
    ‖B (T (A x)) - B (T (A y))‖ = ‖B (T (A x) - T (A y))‖ := by rw [map_sub]
    _ ≤ ‖B‖ * ‖T (A x) - T (A y)‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (‖T‖ * dist (A x) (A y)) :=
      mul_le_mul_of_nonneg_left (T.norm_sub_le_norm_mul_dist _ _) (norm_nonneg B)
    _ ≤ ‖B‖ * (‖T‖ * (A.lipConst * dist x y)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (A.dist_le_lipConst_mul_dist x y) (norm_nonneg T))
        (norm_nonneg B)
    _ = ‖B‖ * ‖T‖ * A.lipConst * dist x y := by ring

theorem norm_compLeft_le (B : F →L[ℝ] F₀) (T : LipOp X F) :
    ‖T.compLeft B‖ ≤ ‖B‖ * ‖T‖ := by
  have heq : T.compLeft B = comp B T (LipMap.id X) := by ext x; rfl
  rw [heq]
  calc
    ‖comp B T (LipMap.id X)‖ ≤ ‖B‖ * ‖T‖ * (LipMap.id X).lipConst := norm_comp_le B T (LipMap.id X)
    _ ≤ ‖B‖ * ‖T‖ * 1 :=
      mul_le_mul_of_nonneg_left (LipMap.lipConst_id_le X)
        (mul_nonneg (norm_nonneg B) (norm_nonneg T))
    _ = ‖B‖ * ‖T‖ := mul_one _

theorem smul_eq_comp_id (c : ℝ) (T : LipOp X F) :
    c • T = comp (c • ContinuousLinearMap.id ℝ F) T (LipMap.id X) := by
  ext x; simp

end Basic

end LipOp

/-- View a bounded linear operator `B : E →L[ℝ] F` as an element of `LipOp E.toPointed F`. -/
@[expose] def ofLinear {E F : RealBanachSpace} (B : E →L[ℝ] F) : LipOp E.toPointed F :=
  ⟨toLipMap B⟩

@[simp, grind =]
theorem ofLinear_apply {E F : RealBanachSpace} (B : E →L[ℝ] F) (x : E) :
    ofLinear B x = B x := rfl

@[simp]
theorem norm_ofLinear {E F : RealBanachSpace} (B : E →L[ℝ] F) : ‖ofLinear B‖ = ‖B‖ := by
  rw [LipOp.norm_def, LipOp.lipConst, ofLinear, lipConst_toLipMap]

/-- Bundled `RealBanachSpace` of pointed Lipschitz operators `X → F`. -/
abbrev lipSpace (X : PointedMetricSpace) (F : RealBanachSpace) : RealBanachSpace :=
  ⟨LipOp X F⟩

/-- Type of pointed scalar-valued Lipschitz functions $X^\# = \mathrm{Lip}_0(X, \mathbb{R})$. -/
abbrev LipDual (X : PointedMetricSpace) : Type :=
  LipOp X realBanach

/-- The Lipschitz dual $X^\# = \mathrm{Lip}_0(X, \mathbb{R})$ bundled as a `RealBanachSpace`. -/
abbrev LipDualSpace (X : PointedMetricSpace) : RealBanachSpace :=
  ⟨LipDual X⟩


end Papers.arxiv_1806_06060

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Zhang, "Reduction of wide
   subcategories and recollements", arXiv:1801.04410 (v3), https://arxiv.org/abs/1801.04410v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Representation

/-!
# The `A₁`, `A₃`, and `A₂` Quivers and Explicit Representation API (arXiv:1801.04410v3, Ex. 3.9)

This module defines the three quivers used in Example 3.9 of Yingying Zhang's
*Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`) and provides explicit
representation constructors and morphism/isomorphism extensionality.

## Main declarations

* `Q1Vertex`, `Q1Arrow`, `q1TotalPathEquivUnit`: the one-vertex quiver `1`.
* `Q3Vertex`, `Q3Arrow`, `isAcyclic_q3Vertex`, `q3TotalPathEquivFin5`: the `A₃` quiver
  `1 ←α 2 →β 3`.
* `Q2`: the `A₂` subquiver `2 → 3`, instantiated via `TauCeti.Quiver.Kronecker Unit`.
* `q1Rep`, `q1Hom`, `q1Iso`, `q3Rep`, `q3Hom`, `q3Iso`: explicit representation, morphism, and
  isomorphism constructors.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 (`487-493`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category TauCeti

universe u t

/-! ### 1. Quivers `Q1Vertex`, `Q3Vertex`, and `Q2` -/

section Quivers

/-- The single vertex of the `A₁` quiver corresponding to vertex `1`. -/
inductive Q1Vertex : Type
  | v1
  deriving DecidableEq

/-- Empty arrow type on `Q1Vertex`. -/
inductive Q1Arrow : Q1Vertex → Q1Vertex → Type

instance instQuiverQ1Vertex : _root_.Quiver.{0} Q1Vertex := ⟨Q1Arrow⟩

instance instUniqueQ1Vertex : Unique Q1Vertex where
  default := .v1
  uniq | .v1 => rfl

instance instFintypeQ1Vertex : Fintype Q1Vertex := Unique.fintype

instance instIsEmptyQ1Arrow (a b : Q1Vertex) : IsEmpty (a ⟶ b) :=
  ⟨fun e ↦ nomatch e⟩

instance instUniqueQ1Path (a b : Q1Vertex) : Unique (_root_.Quiver.Path a b) where
  default := by cases a; cases b; exact .nil
  uniq p := by
    induction p with
    | nil => rfl
    | cons _ e _ => exact isEmptyElim e

/-- Equivalence `TauCeti.Quiver.TotalPath Q1Vertex ≃ Unit`. -/
def q1TotalPathEquivUnit : TauCeti.Quiver.TotalPath Q1Vertex ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.v1, .v1, .nil⟩
  left_inv | ⟨.v1, .v1, p⟩ => by cases Subsingleton.elim p .nil; rfl
  right_inv | () => rfl

instance instFiniteQ1TotalPath : Finite (TauCeti.Quiver.TotalPath Q1Vertex) :=
  Finite.of_equiv Unit q1TotalPathEquivUnit.symm

/-- The three vertices `1, 2, 3` of the `A₃` quiver `1 ←α 2 →β 3`. -/
inductive Q3Vertex : Type
  | v1
  | v2
  | v3
  deriving DecidableEq

/-- The arrows of `1 ←α 2 →β 3`. -/
inductive Q3Arrow : Q3Vertex → Q3Vertex → Type
  | alpha : Q3Arrow .v2 .v1
  | beta : Q3Arrow .v2 .v3
  deriving DecidableEq

instance instQuiverQ3Vertex : _root_.Quiver.{0} Q3Vertex := ⟨Q3Arrow⟩

/-- The arrow `α : 2 ⟶ 1` in `Q3Vertex`. -/
abbrev Q3Arrow.alphaHom : Q3Vertex.v2 ⟶ Q3Vertex.v1 := Q3Arrow.alpha

/-- The arrow `β : 2 ⟶ 3` in `Q3Vertex`. -/
abbrev Q3Arrow.betaHom : Q3Vertex.v2 ⟶ Q3Vertex.v3 := Q3Arrow.beta

/-- The length-one path of `α : 2 ⟶ 1`. -/
@[expose]
def Q3Arrow.alphaPath : _root_.Quiver.Path Q3Vertex.v2 Q3Vertex.v1 :=
  _root_.Quiver.Hom.toPath Q3Arrow.alphaHom

/-- The length-one path of `β : 2 ⟶ 3`. -/
@[expose]
def Q3Arrow.betaPath : _root_.Quiver.Path Q3Vertex.v2 Q3Vertex.v3 :=
  _root_.Quiver.Hom.toPath Q3Arrow.betaHom

/-- Equivalence `Q3Vertex ≃ Fin 3`. -/
@[expose]
def q3VertexEquivFin3 : Q3Vertex ≃ Fin 3 where
  toFun
    | .v1 => 0
    | .v2 => 1
    | .v3 => 2
  invFun
    | 0 => .v1
    | 1 => .v2
    | 2 => .v3
  left_inv | .v1 => rfl | .v2 => rfl | .v3 => rfl
  right_inv | 0 => rfl | 1 => rfl | 2 => rfl

@[simp]
theorem q3VertexEquivFin3_v1 : q3VertexEquivFin3 .v1 = 0 := rfl

@[simp]
theorem q3VertexEquivFin3_v2 : q3VertexEquivFin3 .v2 = 1 := rfl

@[simp]
theorem q3VertexEquivFin3_v3 : q3VertexEquivFin3 .v3 = 2 := rfl

@[simp]
theorem q3VertexEquivFin3_symm_zero : q3VertexEquivFin3.symm 0 = .v1 := rfl

@[simp]
theorem q3VertexEquivFin3_symm_one : q3VertexEquivFin3.symm 1 = .v2 := rfl

@[simp]
theorem q3VertexEquivFin3_symm_two : q3VertexEquivFin3.symm 2 = .v3 := rfl

instance instFintypeQ3Vertex : Fintype Q3Vertex :=
  Fintype.ofEquiv (Fin 3) q3VertexEquivFin3.symm

/-- Sum over `Q3Vertex` for any `Fintype Q3Vertex` instance. -/
theorem sum_q3Vertex {M : Type*} [AddCommMonoid M] (inst : Fintype Q3Vertex)
    (f : Q3Vertex → M) :
    @Finset.sum Q3Vertex M _ (@Finset.univ Q3Vertex inst) f = f .v1 + f .v2 + f .v3 := by
  have h1 : @Finset.sum Q3Vertex M _ (@Finset.univ Q3Vertex inst) f =
      ∑ i : Fin 3, f (q3VertexEquivFin3.symm i) :=
    @Fintype.sum_equiv Q3Vertex (Fin 3) M inst _ _ q3VertexEquivFin3 f
      (fun i ↦ f (q3VertexEquivFin3.symm i)) (fun v ↦ by cases v <;> rfl)
  rw [h1, Fin.sum_univ_three]
  rfl

/-- Any path out of vertex `1` ends at `1` and is trivial. -/
theorem q3Path_from_v1 {b : Q3Vertex} (p : _root_.Quiver.Path Q3Vertex.v1 b) :
    b = .v1 ∧ HEq p (_root_.Quiver.Path.nil : _root_.Quiver.Path Q3Vertex.v1 .v1) := by
  induction p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons _ e ih =>
    obtain ⟨rfl, _⟩ := ih
    cases e

/-- Any path out of vertex `3` ends at `3` and is trivial. -/
theorem q3Path_from_v3 {b : Q3Vertex} (p : _root_.Quiver.Path Q3Vertex.v3 b) :
    b = .v3 ∧ HEq p (_root_.Quiver.Path.nil : _root_.Quiver.Path Q3Vertex.v3 .v3) := by
  induction p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons _ e ih =>
    obtain ⟨rfl, _⟩ := ih
    cases e

/-- The only closed path at vertex `2` is `nil`. -/
theorem q3Path_v2_v2 (p : _root_.Quiver.Path Q3Vertex.v2 .v2) : p = .nil := by
  cases p with
  | nil => rfl
  | cons _ e => cases e

/-- The unique path from `2` to `1` is `α`. -/
theorem q3Path_v2_v1 (p : _root_.Quiver.Path Q3Vertex.v2 .v1) : p = Q3Arrow.alphaPath := by
  cases p with
  | cons q e =>
    cases e
    rw [q3Path_v2_v2 q]
    rfl

/-- The unique path from `2` to `3` is `β`. -/
theorem q3Path_v2_v3 (p : _root_.Quiver.Path Q3Vertex.v2 .v3) : p = Q3Arrow.betaPath := by
  cases p with
  | cons q e =>
    cases e
    rw [q3Path_v2_v2 q]
    rfl

/-- `Q3Vertex` is an acyclic quiver. -/
theorem isAcyclic_q3Vertex : TauCeti.Quiver.IsAcyclic Q3Vertex := by
  rw [TauCeti.Quiver.isAcyclic_def]
  intro a p
  cases a with
  | v1 => exact eq_of_heq (q3Path_from_v1 p).2
  | v2 => exact q3Path_v2_v2 p
  | v3 => exact eq_of_heq (q3Path_from_v3 p).2

/-- Enumeration of the five paths in `1 ←α 2 →β 3`. -/
def q3TotalPathEquivFin5 : TauCeti.Quiver.TotalPath Q3Vertex ≃ Fin 5 where
  toFun
    | ⟨.v1, .v1, _⟩ => 0
    | ⟨.v2, .v2, _⟩ => 1
    | ⟨.v3, .v3, _⟩ => 2
    | ⟨.v2, .v1, _⟩ => 3
    | ⟨.v2, .v3, _⟩ => 4
    | ⟨.v1, .v2, p⟩ => absurd (q3Path_from_v1 p).1 (by decide)
    | ⟨.v1, .v3, p⟩ => absurd (q3Path_from_v1 p).1 (by decide)
    | ⟨.v3, .v1, p⟩ => absurd (q3Path_from_v3 p).1 (by decide)
    | ⟨.v3, .v2, p⟩ => absurd (q3Path_from_v3 p).1 (by decide)
  invFun
    | 0 => ⟨.v1, .v1, .nil⟩
    | 1 => ⟨.v2, .v2, .nil⟩
    | 2 => ⟨.v3, .v3, .nil⟩
    | 3 => ⟨.v2, .v1, Q3Arrow.alphaPath⟩
    | 4 => ⟨.v2, .v3, Q3Arrow.betaPath⟩
  left_inv x := by
    rcases x with ⟨a, b, p⟩
    cases a <;> cases b
    · have := (q3Path_from_v1 p).2; simp [eq_of_heq this]
    · exact absurd (q3Path_from_v1 p).1 (by decide)
    · exact absurd (q3Path_from_v1 p).1 (by decide)
    · rw [q3Path_v2_v1 p]
    · rw [q3Path_v2_v2 p]
    · rw [q3Path_v2_v3 p]
    · exact absurd (q3Path_from_v3 p).1 (by decide)
    · exact absurd (q3Path_from_v3 p).1 (by decide)
    · have := (q3Path_from_v3 p).2; simp [eq_of_heq this]
  right_inv | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

instance instFiniteQ3TotalPath : Finite (TauCeti.Quiver.TotalPath Q3Vertex) :=
  Finite.of_equiv (Fin 5) q3TotalPathEquivFin5.symm

instance instFintypeQ3Arrow (a b : Q3Vertex) : Fintype (a ⟶ b) :=
  match a, b with
  | .v2, .v1 => ⟨{.alpha}, fun e ↦ by cases e; simp⟩
  | .v2, .v3 => ⟨{.beta}, fun e ↦ by cases e; simp⟩
  | .v1, .v1 | .v1, .v2 | .v1, .v3 | .v2, .v2 | .v3, .v1 | .v3, .v2 | .v3, .v3 =>
    ⟨∅, fun e ↦ by cases e⟩

/-- The subquiver `2 → 3` of type `A₂`, instantiated via `TauCeti.Quiver.Kronecker Unit`. -/
abbrev Q2 : Type := _root_.TauCeti.Quiver.Kronecker Unit

end Quivers

/-! ### 2. Explicit Representation Constructors and Morphisms for `Q1Vertex` and `Q3Vertex` -/

section RepConstructors

variable {K : Type u} [Field K]

/-- Build a representation of `Q1Vertex` from a `K`-module. -/
@[expose]
def q1Rep (M₁ : ModuleCat.{t} K) : QuiverRep.{u, 0, 0, t} K Q1Vertex :=
  Paths.lift
    { obj := fun _ ↦ M₁
      map := fun e ↦ isEmptyElim e }

@[simp]
theorem q1Rep_obj (M₁ : ModuleCat.{t} K) (v : Paths Q1Vertex) :
    (q1Rep M₁).obj v = M₁ := rfl

@[ext]
theorem q1Rep_hom_ext {ρ σ : QuiverRep.{u, 0, 0, t} K Q1Vertex} {e e' : ρ ⟶ σ}
    (hv1 : e.app (Q1Vertex.v1 : Paths Q1Vertex) = e'.app (Q1Vertex.v1 : Paths Q1Vertex)) :
    e = e' := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  cases v
  exact hv1

/-- Construct a morphism `ρ ⟶ σ` in `QuiverRep K Q1Vertex` from a morphism at `v1`. -/
def q1Hom {ρ σ : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    (p₁ : ρ.obj (Q1Vertex.v1 : Paths Q1Vertex) ⟶ σ.obj (Q1Vertex.v1 : Paths Q1Vertex)) :
    ρ ⟶ σ :=
  Paths.liftNatTrans (fun v ↦ match v with | .v1 => p₁) fun e ↦ isEmptyElim e

@[simp]
theorem q1Hom_app {ρ σ : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    (p₁ : ρ.obj (Q1Vertex.v1 : Paths Q1Vertex) ⟶ σ.obj (Q1Vertex.v1 : Paths Q1Vertex)) :
    (q1Hom p₁).app (Q1Vertex.v1 : Paths Q1Vertex) = p₁ := (rfl)

/-- Construct an isomorphism `ρ ≅ σ` in `QuiverRep K Q1Vertex` from an isomorphism at `v1`. -/
def q1Iso {ρ σ : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    (e₁ : ρ.obj (Q1Vertex.v1 : Paths Q1Vertex) ≅ σ.obj (Q1Vertex.v1 : Paths Q1Vertex)) :
    ρ ≅ σ :=
  Paths.liftNatIso (fun v ↦ match v with | .v1 => e₁) fun e ↦ isEmptyElim e

/-- Build a representation `(M₁ ←fα M₂ →fβ M₃)` of `Q3Vertex`. -/
@[expose]
def q3Rep (M₁ M₂ M₃ : ModuleCat.{t} K) (fα : M₂ ⟶ M₁) (fβ : M₂ ⟶ M₃) :
    QuiverRep.{u, 0, 0, t} K Q3Vertex :=
  Paths.lift
    { obj := fun v ↦ match v with
        | .v1 => M₁
        | .v2 => M₂
        | .v3 => M₃
      map := fun {a b} e ↦ match a, b, e with
        | .v2, .v1, .alpha => fα
        | .v2, .v3, .beta => fβ }

section Q3Simp

variable (M₁ M₂ M₃ : ModuleCat.{t} K) (fα : M₂ ⟶ M₁) (fβ : M₂ ⟶ M₃)

@[simp]
theorem q3Rep_obj_v1 : (q3Rep M₁ M₂ M₃ fα fβ).obj (Q3Vertex.v1 : Paths Q3Vertex) = M₁ := rfl

@[simp]
theorem q3Rep_obj_v2 : (q3Rep M₁ M₂ M₃ fα fβ).obj (Q3Vertex.v2 : Paths Q3Vertex) = M₂ := rfl

@[simp]
theorem q3Rep_obj_v3 : (q3Rep M₁ M₂ M₃ fα fβ).obj (Q3Vertex.v3 : Paths Q3Vertex) = M₃ := rfl

@[simp]
theorem q3Rep_map_alpha :
    (q3Rep M₁ M₂ M₃ fα fβ).map Q3Arrow.alphaPath = fα :=
  Paths.lift_toPath
    ({ obj := fun v ↦ match v with | .v1 => M₁ | .v2 => M₂ | .v3 => M₃
       map := fun {a b} e ↦ match a, b, e with
         | .v2, .v1, .alpha => fα
         | .v2, .v3, .beta => fβ } : Prefunctor Q3Vertex (ModuleCat.{t} K))
    Q3Arrow.alphaHom

@[simp]
theorem q3Rep_map_beta :
    (q3Rep M₁ M₂ M₃ fα fβ).map Q3Arrow.betaPath = fβ :=
  Paths.lift_toPath
    ({ obj := fun v ↦ match v with | .v1 => M₁ | .v2 => M₂ | .v3 => M₃
       map := fun {a b} e ↦ match a, b, e with
         | .v2, .v1, .alpha => fα
         | .v2, .v3, .beta => fβ } : Prefunctor Q3Vertex (ModuleCat.{t} K))
    Q3Arrow.betaHom

end Q3Simp

@[ext]
theorem q3Rep_hom_ext {ρ σ : QuiverRep.{u, 0, 0, t} K Q3Vertex} {e e' : ρ ⟶ σ}
    (hv1 : e.app (Q3Vertex.v1 : Paths Q3Vertex) = e'.app (Q3Vertex.v1 : Paths Q3Vertex))
    (hv2 : e.app (Q3Vertex.v2 : Paths Q3Vertex) = e'.app (Q3Vertex.v2 : Paths Q3Vertex))
    (hv3 : e.app (Q3Vertex.v3 : Paths Q3Vertex) = e'.app (Q3Vertex.v3 : Paths Q3Vertex)) :
    e = e' := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  cases v
  · exact hv1
  · exact hv2
  · exact hv3

/-- Construct a morphism `ρ ⟶ σ` in `QuiverRep K Q3Vertex` from vertex maps commuting with `α`
and `β`. -/
def q3Hom {ρ σ : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    (p₁ : ρ.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v1 : Paths Q3Vertex))
    (p₂ : ρ.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v2 : Paths Q3Vertex))
    (p₃ : ρ.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v3 : Paths Q3Vertex))
    (wα : ρ.map Q3Arrow.alphaPath ≫ p₁ = p₂ ≫ σ.map Q3Arrow.alphaPath)
    (wβ : ρ.map Q3Arrow.betaPath ≫ p₃ = p₂ ≫ σ.map Q3Arrow.betaPath) :
    ρ ⟶ σ :=
  Paths.liftNatTrans
    (fun v ↦ match v with
      | .v1 => p₁
      | .v2 => p₂
      | .v3 => p₃)
    fun {a b} e ↦ match a, b, e with
      | .v2, .v1, .alpha => wα
      | .v2, .v3, .beta => wβ

@[simp]
theorem q3Hom_app_v1 {ρ σ : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    (p₁ : ρ.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v1 : Paths Q3Vertex))
    (p₂ : ρ.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v2 : Paths Q3Vertex))
    (p₃ : ρ.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v3 : Paths Q3Vertex))
    (wα : ρ.map Q3Arrow.alphaPath ≫ p₁ = p₂ ≫ σ.map Q3Arrow.alphaPath)
    (wβ : ρ.map Q3Arrow.betaPath ≫ p₃ = p₂ ≫ σ.map Q3Arrow.betaPath) :
    (q3Hom p₁ p₂ p₃ wα wβ).app (Q3Vertex.v1 : Paths Q3Vertex) = p₁ := (rfl)

@[simp]
theorem q3Hom_app_v2 {ρ σ : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    (p₁ : ρ.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v1 : Paths Q3Vertex))
    (p₂ : ρ.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v2 : Paths Q3Vertex))
    (p₃ : ρ.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v3 : Paths Q3Vertex))
    (wα : ρ.map Q3Arrow.alphaPath ≫ p₁ = p₂ ≫ σ.map Q3Arrow.alphaPath)
    (wβ : ρ.map Q3Arrow.betaPath ≫ p₃ = p₂ ≫ σ.map Q3Arrow.betaPath) :
    (q3Hom p₁ p₂ p₃ wα wβ).app (Q3Vertex.v2 : Paths Q3Vertex) = p₂ := (rfl)

@[simp]
theorem q3Hom_app_v3 {ρ σ : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    (p₁ : ρ.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v1 : Paths Q3Vertex))
    (p₂ : ρ.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v2 : Paths Q3Vertex))
    (p₃ : ρ.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ σ.obj (Q3Vertex.v3 : Paths Q3Vertex))
    (wα : ρ.map Q3Arrow.alphaPath ≫ p₁ = p₂ ≫ σ.map Q3Arrow.alphaPath)
    (wβ : ρ.map Q3Arrow.betaPath ≫ p₃ = p₂ ≫ σ.map Q3Arrow.betaPath) :
    (q3Hom p₁ p₂ p₃ wα wβ).app (Q3Vertex.v3 : Paths Q3Vertex) = p₃ := (rfl)

/-- Construct an isomorphism `ρ ≅ σ` in `QuiverRep K Q3Vertex` from vertex isomorphisms. -/
def q3Iso {ρ σ : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    (e₁ : ρ.obj (Q3Vertex.v1 : Paths Q3Vertex) ≅ σ.obj (Q3Vertex.v1 : Paths Q3Vertex))
    (e₂ : ρ.obj (Q3Vertex.v2 : Paths Q3Vertex) ≅ σ.obj (Q3Vertex.v2 : Paths Q3Vertex))
    (e₃ : ρ.obj (Q3Vertex.v3 : Paths Q3Vertex) ≅ σ.obj (Q3Vertex.v3 : Paths Q3Vertex))
    (wα : ρ.map Q3Arrow.alphaPath ≫ e₁.hom = e₂.hom ≫ σ.map Q3Arrow.alphaPath)
    (wβ : ρ.map Q3Arrow.betaPath ≫ e₃.hom = e₂.hom ≫ σ.map Q3Arrow.betaPath) :
    ρ ≅ σ :=
  Paths.liftNatIso
    (fun v ↦ match v with
      | .v1 => e₁
      | .v2 => e₂
      | .v3 => e₃)
    fun {a b} e ↦ match a, b, e with
      | .v2, .v1, .alpha => wα
      | .v2, .v3, .beta => wβ

end RepConstructors

end Papers.arxiv_1801_04410

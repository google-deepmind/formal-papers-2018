module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Spiwack, "Circuits via topoi",
   arXiv:1807.07159, https://arxiv.org/abs/1807.07159. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Traced Monoidal Categories and Hasegawa's Theorem

This module formalizes traced symmetric monoidal categories (Joyal–Street–Verity 1996),
Conway parameterized fixed-point operators on Cartesian monoidal categories, and Hasegawa's
correspondence (Hasegawa 1997, Theorem 3.1) as cited and used in Section 1.2 (`main.tex:221-243`)
and Section 2.3 (`main.tex:398-414`) of Arnaud Spiwack, *Circuits via topoi* (`arXiv:1807.07159`).

## Main definitions

- `TracedMonoidalCategory`: a symmetric monoidal category equipped with a trace operator
  `trace : (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)` satisfying tightening (left/right), sliding (dinaturality),
  vanishing (unit and tensor), superposing, and yanking.
- `ConwayFixedPointCategory`: a Cartesian monoidal category equipped with a parameterized
  fixed-point operator `fix : (A ⊗ X ⟶ X) → (A ⟶ X)` satisfying the fixed-point equation,
  naturality in `A`, naturality (dinaturality) in `X`, and Bekič's identity.
- `TracedMonoidalCategory.ofConwayFixedPoint`: Hasegawa's construction turning a parameterized
  fixed-point operator into a trace.
- `ConwayFixedPointCategory.ofTracedMonoidal`: the reciprocal construction turning a trace in a
  Cartesian category into a parameterized fixed-point operator.

## Main results

- `TracedMonoidalCategory.superposing_tensorHom`: general two-sided superposing law.
- `hasegawaEquiv`: bijection between `ConwayFixedPointCategory C` and `TracedMonoidalCategory C`
  on any Cartesian monoidal category `C` (`main.tex:221, 243`).
-/

public section

namespace Papers.arxiv_1807_07159

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidedCategory

universe u v

/-- A traced symmetric monoidal category (Joyal–Street–Verity 1996, `main.tex:225`). -/
@[ext]
class TracedMonoidalCategory (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  /-- The trace operator feedback-wiring the right tensor factor `X`. -/
  trace {A B X : C} : (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)
  /-- Left tightening (naturality in `A`). -/
  tightening_left {A' A B X : C} (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) :
    trace ((g ▷ X) ≫ f) = g ≫ trace f
  /-- Right tightening (naturality in `B`). -/
  tightening_right {A B B' X : C} (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B') :
    trace (f ≫ (h ▷ X)) = trace f ≫ h
  /-- Sliding (dinaturality in `X`). -/
  sliding {A B X Y : C} (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X) :
    trace (f ≫ (B ◁ g)) = trace ((A ◁ g) ≫ f)
  /-- Vanishing I (trace over the monoidal unit). -/
  vanishing_unit {A B : C} (f : A ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C) :
    trace f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom
  /-- Vanishing II (trace over a tensor product). -/
  vanishing_tensor {A B X Y : C} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    trace f = trace (trace ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  /-- Superposing (tensoring on the left with an identity wire `D`). -/
  superposing {A B X : C} (D : C) (f : A ⊗ X ⟶ B ⊗ X) :
    trace ((α_ D A X).hom ≫ (D ◁ f) ≫ (α_ D B X).inv) = D ◁ trace f
  /-- Yanking (trace of the symmetry braiding is the identity). -/
  yanking (X : C) :
    trace (β_ X X).hom = 𝟙 X

/-- General superposing law for `g ⊗ₘ f` derived from `superposing` and tightening. -/
theorem TracedMonoidalCategory.superposing_tensorHom {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [TracedMonoidalCategory C]
    {A B D E X : C} (g : D ⟶ E) (f : A ⊗ X ⟶ B ⊗ X) :
    trace ((α_ D A X).hom ≫ (g ⊗ₘ f) ≫ (α_ E B X).inv) = g ⊗ₘ trace f := by
  have h1 : (α_ D A X).hom ≫ (g ⊗ₘ f) ≫ (α_ E B X).inv =
      ((g ▷ A) ▷ X) ≫ ((α_ E A X).hom ≫ (E ◁ f) ≫ (α_ E B X).inv) := by
    rw [tensorHom_def, Category.assoc, associator_naturality_left_assoc]
  rw [h1, tightening_left, superposing, ← tensorHom_def]

/-- A Conway parameterized fixed-point operator on a Cartesian monoidal category, axiomatized by
the four properties of Section 1.2 (`main.tex:229-275`). -/
@[ext]
class ConwayFixedPointCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] where
  /-- Parameterized fixed-point operator `μ : (A × X → X) → (A → X)`. -/
  fix {A X : C} : (A ⊗ X ⟶ X) → (A ⟶ X)
  /-- Fixed-point property: `μ(f) = ⟨id_A, μ(f)⟩ ≫ f`. -/
  fix_eq {A X : C} (f : A ⊗ X ⟶ X) :
    fix f = lift (𝟙 A) (fix f) ≫ f
  /-- Naturality in the parameter `A`: `μ((g × id_X) ≫ f) = g ≫ μ(f)`. -/
  fix_natural_left {A B X : C} (f : A ⊗ X ⟶ X) (g : B ⟶ A) :
    fix ((g ▷ X) ≫ f) = g ≫ fix f
  /-- Naturality (dinaturality) in `X`: `μ(f ≫ g) = μ((id_A × g) ≫ f) ≫ g`. -/
  fix_dinatural {A X Y : C} (f : A ⊗ X ⟶ Y) (g : Y ⟶ X) :
    fix (f ≫ g) = fix ((A ◁ g) ≫ f) ≫ g
  /-- Bekič's lemma for simultaneous fixed points on `X × Y`. -/
  fix_bekic {A X Y : C} (f : (A ⊗ X) ⊗ Y ⟶ X) (g : (A ⊗ X) ⊗ Y ⟶ Y) :
    let h : A ⟶ X := fix (lift (𝟙 (A ⊗ X)) (fix g) ≫ f)
    fix ((α_ A X Y).inv ≫ lift f g) = lift h (lift (𝟙 A) h ≫ fix g)

section HasegawaForward

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Hasegawa's trace formula from a parameterized fixed-point operator (`main.tex:221`). -/
@[expose]
def traceOfConway [ConwayFixedPointCategory C] {A B X : C} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  lift (𝟙 A) (ConwayFixedPointCategory.fix (f ≫ snd B X)) ≫ f ≫ fst B X

/-- **Hasegawa's Theorem 3.1 (forward direction, `main.tex:221, 243`)**: Every Cartesian monoidal
category equipped with a `ConwayFixedPointCategory` structure is a `TracedMonoidalCategory`. -/
@[instance_reducible]
def TracedMonoidalCategory.ofConwayFixedPoint [ConwayFixedPointCategory C] :
    TracedMonoidalCategory C where
  trace := traceOfConway
  tightening_left g f := by
    dsimp only [traceOfConway]
    rw [Category.assoc, ConwayFixedPointCategory.fix_natural_left]
    have h : lift (𝟙 _) (g ≫ ConwayFixedPointCategory.fix (f ≫ snd _ _)) ≫ (g ▷ _) =
        g ≫ lift (𝟙 _) (ConwayFixedPointCategory.fix (f ≫ snd _ _)) := by
      apply hom_ext <;> simp
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc]
  tightening_right f h := by
    dsimp only [traceOfConway]
    simp only [Category.assoc, whiskerRight_snd, whiskerRight_fst]
  sliding {A B X Y} f g := by
    dsimp only [traceOfConway]
    simp only [Category.assoc, whiskerLeft_snd, whiskerLeft_fst]
    have hdin := ConwayFixedPointCategory.fix_dinatural (f ≫ snd B Y) g
    rw [Category.assoc] at hdin
    rw [hdin]
    have h : lift (𝟙 A) (ConwayFixedPointCategory.fix ((A ◁ g) ≫ f ≫ snd B Y) ≫ g) =
        lift (𝟙 A) (ConwayFixedPointCategory.fix ((A ◁ g) ≫ f ≫ snd B Y)) ≫ (A ◁ g) := by
      apply hom_ext <;> simp
    rw [h, Category.assoc]
  vanishing_unit f := by
    dsimp only [traceOfConway]
    have h1 : lift (𝟙 _) (ConwayFixedPointCategory.fix (f ≫ snd _ _)) = (ρ_ _).inv := by
      apply hom_ext
      · simp
      · exact toUnit_unique _ _
    rw [h1, rightUnitor_hom]
  vanishing_tensor {A B X Y} f := by
    dsimp only [traceOfConway]
    let fB : (A ⊗ X) ⊗ Y ⟶ B := (α_ A X Y).hom ≫ f ≫ fst B (X ⊗ Y)
    let fX : (A ⊗ X) ⊗ Y ⟶ X := (α_ A X Y).hom ≫ f ≫ snd B (X ⊗ Y) ≫ fst X Y
    let fY : (A ⊗ X) ⊗ Y ⟶ Y := (α_ A X Y).hom ≫ f ≫ snd B (X ⊗ Y) ≫ snd X Y
    have hfY : ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) ≫ snd (B ⊗ X) Y = fY := by
      simp [fY]
    have hfBX_fst : ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) ≫ fst (B ⊗ X) Y ≫ fst B X = fB := by
      simp [fB]
    have hfBX_snd : ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) ≫ fst (B ⊗ X) Y ≫ snd B X = fX := by
      simp [fX]
    have hbek := ConwayFixedPointCategory.fix_bekic fX fY
    have hlift : (α_ A X Y).inv ≫ lift fX fY = f ≫ snd B (X ⊗ Y) := by
      apply hom_ext
      · simp [fX]
      · simp [fY]
    rw [hlift] at hbek
    rw [hfY]
    simp only [Category.assoc]
    have hstep1 :
        ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) ≫ fst (B ⊗ X) Y ≫ snd B X = fX := hfBX_snd
    have hstep2 :
        ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) ≫ fst (B ⊗ X) Y ≫ fst B X = fB := hfBX_fst
    simp only [Category.assoc] at hstep1 hstep2
    rw [hstep1, hstep2, hbek]
    let hX : A ⟶ X :=
      ConwayFixedPointCategory.fix (lift (𝟙 (A ⊗ X)) (ConwayFixedPointCategory.fix fY) ≫ fX)
    have hcomp :
        lift (𝟙 A) (lift hX (lift (𝟙 A) hX ≫ ConwayFixedPointCategory.fix fY)) =
        lift (𝟙 A) hX ≫ lift (𝟙 (A ⊗ X)) (ConwayFixedPointCategory.fix fY) ≫ (α_ A X Y).hom := by
      apply hom_ext
      · simp
      · apply hom_ext <;> simp
    change lift (𝟙 A) (lift hX (lift (𝟙 A) hX ≫ ConwayFixedPointCategory.fix fY)) ≫
        f ≫ fst B (X ⊗ Y) =
      lift (𝟙 A) hX ≫ lift (𝟙 (A ⊗ X)) (ConwayFixedPointCategory.fix fY) ≫ fB
    rw [hcomp]
    simp [fB]
  superposing {A B X} D f := by
    dsimp only [traceOfConway]
    have hassoc_snd : (α_ D A X).hom ≫ snd D (A ⊗ X) = snd D A ▷ X := by
      apply hom_ext <;> simp
    have hsnd : ((α_ D A X).hom ≫ (D ◁ f) ≫ (α_ D B X).inv) ≫ snd (D ⊗ B) X =
        (snd D A ▷ X) ≫ (f ≫ snd B X) := by
      simp only [Category.assoc, associator_inv_snd, whiskerLeft_snd_assoc]
      simpa only [Category.assoc] using congrArg (· ≫ f ≫ snd B X) hassoc_snd
    rw [hsnd, ConwayFixedPointCategory.fix_natural_left]
    apply hom_ext
    · simp
    · simp only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd]
      have h2 :
          lift (𝟙 (D ⊗ A)) (snd D A ≫ ConwayFixedPointCategory.fix (f ≫ snd B X)) ≫
            (α_ D A X).hom ≫ snd D (A ⊗ X) =
          snd D A ≫ lift (𝟙 A) (ConwayFixedPointCategory.fix (f ≫ snd B X)) := by
        apply hom_ext <;> simp
      have hcomp := congrArg (· ≫ f ≫ fst B X) h2
      have hstep :
          (D ◁ f) ≫ snd D (B ⊗ X) ≫ fst B X = snd D (A ⊗ X) ≫ f ≫ fst B X := by
        rw [whiskerLeft_snd_assoc]
      rw [hstep]
      simpa only [Category.assoc] using hcomp
  yanking X := by
    dsimp only [traceOfConway]
    have hfix : ConwayFixedPointCategory.fix ((β_ X X).hom ≫ snd X X) = 𝟙 X := by
      have heq := ConwayFixedPointCategory.fix_eq ((β_ X X).hom ≫ snd X X)
      simpa using heq
    rw [hfix]
    simp

/-- Evaluation of the trace induced by a Conway fixed-point operator. -/
theorem TracedMonoidalCategory.trace_ofConwayFixedPoint [ConwayFixedPointCategory C]
    {A B X : C} (f : A ⊗ X ⟶ B ⊗ X) :
    @TracedMonoidalCategory.trace C _ _ _ TracedMonoidalCategory.ofConwayFixedPoint A B X f =
      lift (𝟙 A) (ConwayFixedPointCategory.fix (f ≫ snd B X)) ≫ f ≫ fst B X := by rfl

end HasegawaForward

section HasegawaConverse

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Hasegawa's fixed-point formula from a trace operator (`main.tex:243`):
`μ(f) = Tr^X(f ≫ Δ_X)`. -/
@[expose]
def fixOfTraced [TracedMonoidalCategory C] {A X : C} (f : A ⊗ X ⟶ X) : A ⟶ X :=
  TracedMonoidalCategory.trace (f ≫ lift (𝟙 X) (𝟙 X))

/-- Key Hasegawa recovery identity: in a traced Cartesian category, any trace `Tr^X(f)` is
recovered from the induced fixed-point operator `fixOfTraced`. -/
theorem trace_eq_traceOfConway_fixOfTraced [TracedMonoidalCategory C]
    {A B X : C} (f : A ⊗ X ⟶ B ⊗ X) :
    TracedMonoidalCategory.trace f =
      lift (𝟙 A) (fixOfTraced (f ≫ snd B X)) ≫ f ≫ fst B X := by
  let ψ : A ⊗ (X ⊗ X) ⟶ B ⊗ X :=
    lift (lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ fst X X) ≫ f ≫ fst B X)
      (lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ snd X X) ≫ f ≫ snd B X)
  have hdiag : (A ◁ lift (𝟙 X) (𝟙 X)) ≫ ψ = f := by
    have hfst_id :
        (A ◁ lift (𝟙 X) (𝟙 X)) ≫ lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ fst X X) =
          𝟙 (A ⊗ X) := by
      apply hom_ext <;> simp
    have hsnd_id :
        (A ◁ lift (𝟙 X) (𝟙 X)) ≫ lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ snd X X) =
          𝟙 (A ⊗ X) := by
      apply hom_ext <;> simp
    apply hom_ext
    · simp only [ψ, lift_fst, Category.assoc]
      rw [← Category.assoc, hfst_id, Category.id_comp]
    · simp only [ψ, lift_snd, Category.assoc]
      rw [← Category.assoc, hsnd_id, Category.id_comp]
  have hslide :
      TracedMonoidalCategory.trace f =
        TracedMonoidalCategory.trace (ψ ≫ (B ◁ lift (𝟙 X) (𝟙 X))) := by
    rw [← hdiag, ← TracedMonoidalCategory.sliding]
  rw [hslide, TracedMonoidalCategory.vanishing_tensor]
  -- Evaluate the inner trace over the second copy of `X`
  let p : A ⊗ X ⟶ B ⊗ A := lift (f ≫ fst B X) (fst A X)
  have hassoc_fst :
      (α_ A X X).hom ≫ lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ fst X X) = fst (A ⊗ X) X := by
    apply hom_ext <;> simp
  have hassoc_snd :
      (α_ A X X).hom ≫ lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ snd X X) = fst A X ▷ X := by
    apply hom_ext <;> simp
  have hinner_eq :
      (α_ A X X).hom ≫ (ψ ≫ (B ◁ lift (𝟙 X) (𝟙 X))) ≫ (α_ B X X).inv =
        (p ▷ X) ≫ (α_ B A X).hom ≫ (B ◁ (f ≫ snd B X ≫ lift (𝟙 X) (𝟙 X))) ≫
          (α_ B X X).inv := by
    have hp_snd : (p ▷ X) ≫ (α_ B A X).hom ≫ snd B (A ⊗ X) = fst A X ▷ X := by
      apply hom_ext <;> simp [p]
    apply hom_ext
    · apply hom_ext
      · have hl := congrArg (· ≫ f ≫ fst B X) hassoc_fst
        have hr : p ▷ X ≫ (α_ B A X).hom ≫ fst B (A ⊗ X) = fst (A ⊗ X) X ≫ f ≫ fst B X := by
          simp [p]
        simp only [Category.assoc, associator_inv_fst_fst, whiskerLeft_fst, ψ, lift_fst]
        rw [hr]
        simpa only [Category.assoc] using hl
      · have hl := congrArg (· ≫ f ≫ snd B X) hassoc_snd
        have hr := congrArg (· ≫ f ≫ snd B X) hp_snd
        simp only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd_assoc,
          ψ, lift_snd_assoc, lift_fst]
        simpa only [Category.assoc, Category.comp_id] using hl.trans hr.symm
    · have hl := congrArg (· ≫ f ≫ snd B X) hassoc_snd
      have hr := congrArg (· ≫ f ≫ snd B X) hp_snd
      simp only [Category.assoc, associator_inv_snd, whiskerLeft_snd_assoc,
        ψ, lift_snd_assoc, lift_snd]
      simpa only [Category.assoc, Category.comp_id] using hl.trans hr.symm
  rw [hinner_eq, TracedMonoidalCategory.tightening_left, TracedMonoidalCategory.superposing]
  -- Evaluate the outer trace over the first copy of `X` using yanking
  let t : A ⟶ X := fixOfTraced (f ≫ snd B X)
  have ht_eq : TracedMonoidalCategory.trace (f ≫ snd B X ≫ lift (𝟙 X) (𝟙 X)) = t := by
    simp [t, fixOfTraced]
  rw [ht_eq]
  have houter_eq :
      p ≫ (B ◁ t) =
        ((lift (𝟙 A) t) ▷ X) ≫
          ((α_ A X X).hom ≫ (A ◁ (β_ X X).hom) ≫ (α_ A X X).inv) ≫
            ((f ≫ fst B X) ▷ X) := by
    have hbraid_fst :
        ((lift (𝟙 A) t) ▷ X) ≫ (α_ A X X).hom ≫ (A ◁ (β_ X X).hom) ≫ (α_ A X X).inv ≫
          fst (A ⊗ X) X = 𝟙 (A ⊗ X) := by
      apply hom_ext <;> simp
    apply hom_ext
    · have hr := congrArg (· ≫ f ≫ fst B X) hbraid_fst
      simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst, p, lift_fst]
      simpa only [Category.assoc, Category.id_comp] using hr.symm
    · simp [p]
  rw [houter_eq, TracedMonoidalCategory.tightening_left,
    TracedMonoidalCategory.tightening_right, TracedMonoidalCategory.superposing,
    TracedMonoidalCategory.yanking]
  have hid : A ◁ 𝟙 X = 𝟙 (A ⊗ X) := MonoidalCategory.whiskerLeft_id A X
  rw [hid, Category.id_comp]

/-- **Hasegawa's Theorem 3.1 (converse direction, `main.tex:243`)**: Every trace on a Cartesian
monoidal category induces a Conway parameterized fixed-point operator `μ(f) = Tr^X(f ≫ Δ_X)`. -/
@[instance_reducible]
def ConwayFixedPointCategory.ofTracedMonoidal [TracedMonoidalCategory C] :
    ConwayFixedPointCategory C where
  fix := fixOfTraced
  fix_eq f := by
    have h := trace_eq_traceOfConway_fixOfTraced (f ≫ lift (𝟙 _) (𝟙 _))
    simpa [fixOfTraced] using h
  fix_natural_left f g := by
    dsimp only [fixOfTraced]
    rw [Category.assoc, TracedMonoidalCategory.tightening_left]
  fix_dinatural {A X Y} f g := by
    dsimp only [fixOfTraced]
    have h1 : (f ≫ g) ≫ lift (𝟙 X) (𝟙 X) = (f ≫ lift g (𝟙 Y)) ≫ (X ◁ g) := by
      apply hom_ext <;> simp
    have h2 :
        ((A ◁ g) ≫ f) ≫ lift g (𝟙 Y) = (((A ◁ g) ≫ f) ≫ lift (𝟙 Y) (𝟙 Y)) ≫ (g ▷ Y) := by
      apply hom_ext <;> simp
    rw [h1, TracedMonoidalCategory.sliding, ← Category.assoc, h2,
      TracedMonoidalCategory.tightening_right]
  fix_bekic {A X Y} f g := by
    dsimp only [fixOfTraced]
    have hfix_self : ∀ {D Z : C} (k : D ⊗ Z ⟶ Z),
        lift (𝟙 D) (fixOfTraced k) ≫ k = fixOfTraced k := by
      intro D Z k
      have h := trace_eq_traceOfConway_fixOfTraced (k ≫ lift (𝟙 Z) (𝟙 Z))
      simpa [fixOfTraced] using h.symm
    let k : A ⊗ (X ⊗ Y) ⟶ (X ⊗ Y) ⊗ (X ⊗ Y) :=
      ((α_ A X Y).inv ≫ lift f g) ≫ lift (𝟙 (X ⊗ Y)) (𝟙 (X ⊗ Y))
    change TracedMonoidalCategory.trace k = _
    rw [TracedMonoidalCategory.vanishing_tensor]
    -- Apply recovery identity to the inner trace over `Y`
    rw [trace_eq_traceOfConway_fixOfTraced ((α_ A X Y).hom ≫ k ≫ (α_ (X ⊗ Y) X Y).inv)]
    have hinner_snd :
        ((α_ A X Y).hom ≫ k ≫ (α_ (X ⊗ Y) X Y).inv) ≫ snd ((X ⊗ Y) ⊗ X) Y = g := by
      simp [k]
    have hinner_fst :
        ((α_ A X Y).hom ≫ k ≫ (α_ (X ⊗ Y) X Y).inv) ≫ fst ((X ⊗ Y) ⊗ X) Y =
          lift (lift f g) f := by
      apply hom_ext
      · apply hom_ext <;> simp [k]
      · simp [k]
    rw [hinner_snd]
    have hinner_assoc :
        lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫
            ((α_ A X Y).hom ≫ k ≫ (α_ (X ⊗ Y) X Y).inv) ≫ fst ((X ⊗ Y) ⊗ X) Y =
          lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift (lift f g) f := by
      rw [hinner_fst]
    simp only [Category.assoc] at hinner_assoc ⊢
    rw [hinner_assoc]
    -- Apply recovery identity to the outer trace over `X`
    rw [trace_eq_traceOfConway_fixOfTraced
      (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift (lift f g) f)]
    have houter_snd :
        (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift (lift f g) f) ≫ snd (X ⊗ Y) X =
          lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ f := by
      simp
    have houter_fst :
        (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift (lift f g) f) ≫ fst (X ⊗ Y) X =
          lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift f g := by
      simp
    rw [houter_snd]
    have houter_assoc :
        lift (𝟙 A) (fixOfTraced (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ f)) ≫
            (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift (lift f g) f) ≫ fst (X ⊗ Y) X =
          lift (𝟙 A) (fixOfTraced (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ f)) ≫
            lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ lift f g := by
      rw [houter_fst]
    simp only [Category.assoc] at houter_assoc ⊢
    rw [houter_assoc]
    apply hom_ext
    · have hf := hfix_self (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ f)
      simpa only [lift_fst, Category.assoc, fixOfTraced] using hf
    · have hg := congrArg
        (lift (𝟙 A) (fixOfTraced (lift (𝟙 (A ⊗ X)) (fixOfTraced g) ≫ f)) ≫ ·) (hfix_self g)
      simpa only [lift_snd, Category.assoc, fixOfTraced] using hg

/-- Round-trip: converting a Conway fixed-point operator to a trace and back yields the original
operator (`main.tex:243`). -/
theorem ofTracedMonoidal_ofConwayFixedPoint [h : ConwayFixedPointCategory C] :
    @ConwayFixedPointCategory.ofTracedMonoidal C _ _ _
      (@TracedMonoidalCategory.ofConwayFixedPoint C _ _ _ h) = h := by
  ext A X f
  change lift (𝟙 A) (ConwayFixedPointCategory.fix ((f ≫ lift (𝟙 X) (𝟙 X)) ≫ snd X X)) ≫
      (f ≫ lift (𝟙 X) (𝟙 X)) ≫ fst X X = ConwayFixedPointCategory.fix f
  simp only [Category.assoc, lift_snd, lift_fst, Category.comp_id]
  exact (ConwayFixedPointCategory.fix_eq f).symm

/-- Round-trip: converting a trace to a Conway fixed-point operator and back yields the original
trace (`main.tex:243`). -/
theorem ofConwayFixedPoint_ofTracedMonoidal [h : TracedMonoidalCategory C] :
    @TracedMonoidalCategory.ofConwayFixedPoint C _ _ _
      (@ConwayFixedPointCategory.ofTracedMonoidal C _ _ _ h) = h := by
  ext A B X f
  exact (trace_eq_traceOfConway_fixOfTraced f).symm

end HasegawaConverse

/-- **Hasegawa's Theorem 3.1 (bijection, `main.tex:221, 243`)**: In any Cartesian monoidal
category, Conway parameterized fixed-point operators are in one-to-one correspondence with
traced symmetric monoidal structures. -/
def hasegawaEquiv (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [BraidedCategory C] :
    ConwayFixedPointCategory C ≃ TracedMonoidalCategory C where
  toFun h := @TracedMonoidalCategory.ofConwayFixedPoint C _ _ _ h
  invFun h := @ConwayFixedPointCategory.ofTracedMonoidal C _ _ _ h
  left_inv h := @ofTracedMonoidal_ofConwayFixedPoint C _ _ _ h
  right_inv h := @ofConwayFixedPoint_ofTracedMonoidal C _ _ _ h

end Papers.arxiv_1807_07159

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Chyzak, Karen Yeats, "Bijections
   Between Łukasiewicz Walks and Generalized Tandem Walks", arXiv:1810.04117,
   https://arxiv.org/abs/1810.04117. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz

/-!
# Walk Alphabets, Lattice Steps, and Walk Languages (`arXiv:1810.04117`, Section 1.1)

Formalizes the step alphabets, 2D lattice step interpretations, word/walk languages, and canonical
equivalences from Section 1.1 of Frédéric Chyzak and Karen Yeats,
*Bijections Between Łukasiewicz Walks and Generalized Tandem Walks* (`arXiv:1810.04117`).

We reuse `LukasiewiczPath` and `MotzkinPath` from
`PaperLib.Combinatorics.Enumerative.Lukasiewicz` and build explicit equivalences connecting
the paper's word classes (`IsMotzkinWord`, `IsLukasiewiczWord`) with canonical lattice paths.

## Main declarations

- **Step alphabets and 2D step embeddings**:
  - `MotzkinStep` ($\Sigma_1 = \{-1, 0, +1\}$), `TandemStep` ($S_1$),
    `YamanouchiDigit` ($\{1,2,3\}$)
  - `SymTandemStep` ($S_{1,\mathrm{sym}}$), `BicolMotzkinStep` ($\Sigma_{1,\mathrm{bicol}}$),
    `StepColour` (`solid`, `striped`)
  - `LukasiewiczStep p` ($\Sigma_p = \{-1, 0, \dots, p\}$), `PTandemStep p` ($S_p$),
    `StackLetter p` ($A_p = \{a_{\ell,m} : 0 \le \ell + m \le p - 1\}$)
- **Walk languages**:
  - `IsMotzkinWord` ($\mathcal{M}$), `IsTandemWord` ($\mathcal{Q}$),
    `IsHalfPlaneTandemWord` ($\mathcal{H}$), `IsYamanouchiWord` ($\mathcal{Y}_3$)
  - `IsSymTandemWord` ($\mathcal{Q}^{\mathrm{sym}}$),
    `IsBicolMotzkinWord` ($\mathcal{M}^{\mathrm{bicol}}$)
  - `IsLukasiewiczWord p` ($\mathcal{L}_p$), `IsPTandemWord p` ($\mathcal{T}_p$)
- **Canonical identifications**:
  - `motzkinWordEquivHalfPlaneTandemWord` ($\mathcal{M} \simeq \mathcal{H}$)
  - `yamanouchiWordEquivTandemWord` ($\mathcal{Y}_3 \simeq \mathcal{Q}$)
  - `lukasiewiczWordOneEquivMotzkinWord` ($\mathcal{L}_1 \simeq \mathcal{M}$)
  - `pTandemWordOneEquivTandemWord` ($\mathcal{T}_1 \simeq \mathcal{Q}$)
  - `bicolMotzkinWordEquivProd`
    ($\mathcal{M}^{\mathrm{bicol}}(n) \simeq
    \mathcal{M}(n) \times \mathrm{Finset}(\mathrm{Fin}\,n)$)
  - `lukasiewiczWordEquivLukasiewiczPath`
    ($\mathcal{L}_p(n) \simeq
    \{w : \mathrm{LukasiewiczPath}\;n // \forall i, w.\mathrm{steps}\;i \le p\}$)
  - `motzkinWordEquivMotzkinPath` ($\mathcal{M}(n) \simeq \mathrm{MotzkinPath}\;n$)

## Source correspondence

- `sixsteps.tex`, Section 1.1 (lines 605–716) and Section 3.1 ($A_p$, line 1283).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Alphabets for p = 1 and general p -/

/-- Steps in $\Sigma_1 = \{-1, 0, +1\}$, the alphabet of Motzkin walks. -/
inductive MotzkinStep : Type
  | up : MotzkinStep
  | level : MotzkinStep
  | down : MotzkinStep
  deriving DecidableEq, Repr

namespace MotzkinStep

/-- Finite enumeration of `MotzkinStep`. -/
instance instFintype : Fintype MotzkinStep where
  elems := ⟨[MotzkinStep.up, MotzkinStep.level, MotzkinStep.down], by decide⟩
  complete s := by cases s <;> simp

/-- Vertical displacement $\mu \in \{-1, 0, +1\}$ of a Motzkin step. -/
def toInt : MotzkinStep → ℤ
  | .up => 1
  | .level => 0
  | .down => -1

@[simp, grind =] theorem toInt_up : toInt .up = 1 := rfl
@[simp, grind =] theorem toInt_level : toInt .level = 0 := rfl
@[simp, grind =] theorem toInt_down : toInt .down = -1 := rfl

theorem toInt_ge (s : MotzkinStep) : -1 ≤ s.toInt := by cases s <;> decide
theorem toInt_le (s : MotzkinStep) : s.toInt ≤ 1 := by cases s <;> decide

theorem toInt_injective : Function.Injective toInt := by
  intro a b h; cases a <;> cases b <;> simp_all

end MotzkinStep

/-- Steps in $S_1 = \{(0, 1), (-1, 0), (1, -1)\}$ (north, west, south-east). -/
inductive TandemStep : Type
  | north : TandemStep
  | west : TandemStep
  | southEast : TandemStep
  deriving DecidableEq, Repr

namespace TandemStep

/-- Finite enumeration of `TandemStep`. -/
instance instFintype : Fintype TandemStep where
  elems := ⟨[TandemStep.north, TandemStep.west, TandemStep.southEast], by decide⟩
  complete s := by cases s <;> simp

/-- 2D lattice vector `(dx, dy) ∈ ℤ × ℤ` of a `TandemStep`. -/
def toVec : TandemStep → ℤ × ℤ
  | .north => (0, 1)
  | .west => (-1, 0)
  | .southEast => (1, -1)

@[simp, grind =] theorem toVec_north : toVec .north = (0, 1) := rfl
@[simp, grind =] theorem toVec_west : toVec .west = (-1, 0) := rfl
@[simp, grind =] theorem toVec_southEast : toVec .southEast = (1, -1) := rfl

theorem toVec_injective : Function.Injective toVec := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Canonical bijection $\Sigma_1 \simeq S_1$ mapping $+1 \mapsto N$, $0 \mapsto W$,
$-1 \mapsto SE$. -/
def equivMotzkinStep : TandemStep ≃ MotzkinStep where
  toFun
    | .north => .up
    | .west => .level
    | .southEast => .down
  invFun
    | .up => .north
    | .level => .west
    | .down => .southEast
  left_inv a := by cases a <;> rfl
  right_inv m := by cases m <;> rfl

@[simp, grind =] theorem equivMotzkinStep_north : equivMotzkinStep .north = .up := rfl
@[simp, grind =] theorem equivMotzkinStep_west : equivMotzkinStep .west = .level := rfl
@[simp, grind =] theorem equivMotzkinStep_southEast : equivMotzkinStep .southEast = .down := rfl
@[simp, grind =] theorem equivMotzkinStep_symm_up : equivMotzkinStep.symm .up = .north := rfl
@[simp, grind =] theorem equivMotzkinStep_symm_level : equivMotzkinStep.symm .level = .west := rfl
@[simp, grind =] theorem equivMotzkinStep_symm_down :
    equivMotzkinStep.symm .down = .southEast := rfl

@[simp] theorem toVec_snd_eq_equivMotzkinStep (a : TandemStep) :
    a.toVec.2 = (equivMotzkinStep a).toInt := by
  cases a <;> rfl

end TandemStep

/-- Digits $\{1, 2, 3\}$ for restricted Yamanouchi words $\mathcal{Y}_3$. -/
inductive YamanouchiDigit : Type
  | one : YamanouchiDigit
  | two : YamanouchiDigit
  | three : YamanouchiDigit
  deriving DecidableEq, Repr

namespace YamanouchiDigit

/-- Finite enumeration of `YamanouchiDigit`. -/
instance instFintype : Fintype YamanouchiDigit where
  elems := ⟨[YamanouchiDigit.one, YamanouchiDigit.two, YamanouchiDigit.three], by decide⟩
  complete s := by cases s <;> simp

/-- Numeric label in `{1, 2, 3}`. -/
def toNat : YamanouchiDigit → ℕ
  | .one => 1
  | .two => 2
  | .three => 3

@[simp, grind =] theorem toNat_one : toNat .one = 1 := rfl
@[simp, grind =] theorem toNat_two : toNat .two = 2 := rfl
@[simp, grind =] theorem toNat_three : toNat .three = 3 := rfl

/-- Canonical bijection $S_1 \simeq \{1, 2, 3\}$ sending $N \mapsto 1$, $SE \mapsto 2$,
$W \mapsto 3$. -/
def equivTandemStep : YamanouchiDigit ≃ TandemStep where
  toFun
    | .one => .north
    | .two => .southEast
    | .three => .west
  invFun
    | .north => .one
    | .southEast => .two
    | .west => .three
  left_inv d := by cases d <;> rfl
  right_inv a := by cases a <;> rfl

@[simp, grind =] theorem equivTandemStep_one : equivTandemStep .one = .north := rfl
@[simp, grind =] theorem equivTandemStep_two : equivTandemStep .two = .southEast := rfl
@[simp, grind =] theorem equivTandemStep_three : equivTandemStep .three = .west := rfl
@[simp, grind =] theorem equivTandemStep_symm_north :
    equivTandemStep.symm .north = .one := rfl
@[simp, grind =] theorem equivTandemStep_symm_southEast :
    equivTandemStep.symm .southEast = .two := rfl
@[simp, grind =] theorem equivTandemStep_symm_west :
    equivTandemStep.symm .west = .three := rfl

end YamanouchiDigit

/-! ### Symmetrized 6-step and bicoloured Motzkin alphabets -/

/-- The two colours ("solid" and "striped") for bicoloured Motzkin steps. -/
inductive StepColour : Type
  | solid : StepColour
  | striped : StepColour
  deriving DecidableEq, Repr

namespace StepColour

/-- Finite enumeration of `StepColour`. -/
instance instFintype : Fintype StepColour where
  elems := ⟨[StepColour.solid, StepColour.striped], by decide⟩
  complete c := by cases c <;> simp

@[simp] theorem card_eq_two : Fintype.card StepColour = 2 := by decide

/-- Swap `solid ↔ striped`. -/
def swap : StepColour → StepColour
  | .solid => .striped
  | .striped => .solid

@[simp, grind =] theorem swap_solid : swap .solid = .striped := rfl
@[simp, grind =] theorem swap_striped : swap .striped = .solid := rfl
@[simp, grind =] theorem swap_swap (c : StepColour) : c.swap.swap = c := by cases c <;> rfl

end StepColour

/-- Bicoloured Motzkin alphabet $\Sigma_{1,\mathrm{bicol}}$ as pairs of a `MotzkinStep`
and a `StepColour`. -/
@[ext]
structure BicolMotzkinStep : Type where
  /-- Underlying Motzkin step in $\{-1, 0, +1\}$. -/
  step : MotzkinStep
  /-- Colour (`solid` or `striped`). -/
  colour : StepColour
  deriving DecidableEq, Repr

namespace BicolMotzkinStep

instance instFintype : Fintype BicolMotzkinStep :=
  Fintype.ofEquiv (MotzkinStep × StepColour)
    { toFun := fun ⟨s, c⟩ => ⟨s, c⟩
      invFun := fun b => (b.step, b.colour)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Vertical displacement of a bicoloured Motzkin step. -/
def toInt (b : BicolMotzkinStep) : ℤ := b.step.toInt

@[simp, grind =] theorem toInt_mk (s : MotzkinStep) (c : StepColour) :
    (⟨s, c⟩ : BicolMotzkinStep).toInt = s.toInt := rfl

/-- Equivalence `BicolMotzkinStep ≃ MotzkinStep × StepColour`. -/
def equivProd : BicolMotzkinStep ≃ MotzkinStep × StepColour where
  toFun b := (b.step, b.colour)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (b : BicolMotzkinStep) :
    equivProd b = (b.step, b.colour) := rfl
@[simp, grind =] theorem equivProd_symm_apply (x : MotzkinStep × StepColour) :
    equivProd.symm x = ⟨x.1, x.2⟩ := rfl

end BicolMotzkinStep

/-- Steps in $S_{1,\mathrm{sym}} = \{(0,1), (-1,0), (1,-1), (0,-1), (1,0), (-1,1)\}$. -/
inductive SymTandemStep : Type
  | north : SymTandemStep
  | west : SymTandemStep
  | southEast : SymTandemStep
  | south : SymTandemStep
  | east : SymTandemStep
  | northWest : SymTandemStep
  deriving DecidableEq, Repr

namespace SymTandemStep

/-- Finite enumeration of `SymTandemStep`. -/
instance instFintype : Fintype SymTandemStep where
  elems := ⟨[SymTandemStep.north, SymTandemStep.west, SymTandemStep.southEast,
    SymTandemStep.south, SymTandemStep.east, SymTandemStep.northWest], by decide⟩
  complete s := by cases s <;> simp

/-- 2D lattice displacement `(dx, dy)` in $S_{1,\mathrm{sym}}$. -/
def toVec : SymTandemStep → ℤ × ℤ
  | .north => (0, 1)
  | .west => (-1, 0)
  | .southEast => (1, -1)
  | .south => (0, -1)
  | .east => (1, 0)
  | .northWest => (-1, 1)

@[simp, grind =] theorem toVec_north : toVec .north = (0, 1) := rfl
@[simp, grind =] theorem toVec_west : toVec .west = (-1, 0) := rfl
@[simp, grind =] theorem toVec_southEast : toVec .southEast = (1, -1) := rfl
@[simp, grind =] theorem toVec_south : toVec .south = (0, -1) := rfl
@[simp, grind =] theorem toVec_east : toVec .east = (1, 0) := rfl
@[simp, grind =] theorem toVec_northWest : toVec .northWest = (-1, 1) := rfl

theorem toVec_injective : Function.Injective toVec := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Embedding $S_1 \hookrightarrow S_{1,\mathrm{sym}}$. -/
def ofTandemStep : TandemStep → SymTandemStep
  | .north => .north
  | .west => .west
  | .southEast => .southEast

@[simp, grind =] theorem ofTandemStep_north : ofTandemStep .north = .north := rfl
@[simp, grind =] theorem ofTandemStep_west : ofTandemStep .west = .west := rfl
@[simp, grind =] theorem ofTandemStep_southEast : ofTandemStep .southEast = .southEast := rfl

theorem ofTandemStep_injective : Function.Injective ofTandemStep := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Reflection across the main diagonal $x = y$, swapping `north ↔ east`, `west ↔ south`,
`southEast ↔ northWest`. -/
def reflect : SymTandemStep → SymTandemStep
  | .north => .east
  | .east => .north
  | .west => .south
  | .south => .west
  | .southEast => .northWest
  | .northWest => .southEast

@[simp, grind =] theorem reflect_north : reflect .north = .east := rfl
@[simp, grind =] theorem reflect_east : reflect .east = .north := rfl
@[simp, grind =] theorem reflect_west : reflect .west = .south := rfl
@[simp, grind =] theorem reflect_south : reflect .south = .west := rfl
@[simp, grind =] theorem reflect_southEast : reflect .southEast = .northWest := rfl
@[simp, grind =] theorem reflect_northWest : reflect .northWest = .southEast := rfl
@[simp, grind =] theorem reflect_reflect (s : SymTandemStep) : s.reflect.reflect = s := by
  cases s <;> rfl

theorem toVec_reflect (s : SymTandemStep) : s.reflect.toVec = (s.toVec.2, s.toVec.1) := by
  cases s <;> rfl

/-- Colour of a step in $S_{1,\mathrm{sym}}$: `solid` for $S_1$, `striped` for its reflection. -/
def colour : SymTandemStep → StepColour
  | .north => .solid
  | .west => .solid
  | .southEast => .solid
  | .east => .striped
  | .south => .striped
  | .northWest => .striped

@[simp, grind =] theorem colour_ofTandemStep (s : TandemStep) :
    (ofTandemStep s).colour = .solid := by cases s <;> rfl

@[simp, grind =] theorem colour_reflect (s : SymTandemStep) :
    s.reflect.colour = s.colour.swap := by cases s <;> rfl

theorem colour_eq_solid_iff (s : SymTandemStep) :
    s.colour = .solid ↔ ∃ t : TandemStep, s = ofTandemStep t := by
  cases s with
  | north => exact ⟨fun _ => ⟨.north, rfl⟩, fun _ => rfl⟩
  | west => exact ⟨fun _ => ⟨.west, rfl⟩, fun _ => rfl⟩
  | southEast => exact ⟨fun _ => ⟨.southEast, rfl⟩, fun _ => rfl⟩
  | south => exact ⟨by decide, fun ⟨t, ht⟩ => by cases t <;> cases ht⟩
  | east => exact ⟨by decide, fun ⟨t, ht⟩ => by cases t <;> cases ht⟩
  | northWest => exact ⟨by decide, fun ⟨t, ht⟩ => by cases t <;> cases ht⟩

theorem colour_eq_striped_iff (s : SymTandemStep) :
    s.colour = .striped ↔ ∃ t : TandemStep, s = (ofTandemStep t).reflect := by
  cases s with
  | east => exact ⟨fun _ => ⟨.north, rfl⟩, fun _ => rfl⟩
  | south => exact ⟨fun _ => ⟨.west, rfl⟩, fun _ => rfl⟩
  | northWest => exact ⟨fun _ => ⟨.southEast, rfl⟩, fun _ => rfl⟩
  | north => exact ⟨by decide, fun ⟨t, ht⟩ => by cases t <;> cases ht⟩
  | west => exact ⟨by decide, fun ⟨t, ht⟩ => by cases t <;> cases ht⟩
  | southEast => exact ⟨by decide, fun ⟨t, ht⟩ => by cases t <;> cases ht⟩

end SymTandemStep

/-! ### Alphabets for general p ≥ 1: Σ_p, S_p, A_p -/

/-- Steps in $\Sigma_p = \{-1, 0, 1, \dots, p\}$, represented canonically as
`{ z : ℤ // -1 ≤ z ∧ z ≤ p }`. -/
abbrev LukasiewiczStep (p : ℕ) : Type := { z : ℤ // -1 ≤ z ∧ z ≤ (p : ℤ) }

namespace LukasiewiczStep

/-- Cast a `LukasiewiczStep p` to its integer vertical displacement in $\{-1, 0, \dots, p\}$. -/
def toInt {p : ℕ} (μ : LukasiewiczStep p) : ℤ := μ.1

@[simp, grind =] theorem toInt_coe {p : ℕ} (μ : LukasiewiczStep p) : μ.toInt = μ.1 := rfl

theorem toInt_ge {p : ℕ} (μ : LukasiewiczStep p) : -1 ≤ μ.toInt := μ.2.1
theorem toInt_le {p : ℕ} (μ : LukasiewiczStep p) : μ.toInt ≤ (p : ℤ) := μ.2.2

/-- The down step `-1 ∈ Σ_p`. -/
def down (p : ℕ) : LukasiewiczStep p := ⟨-1, le_rfl, by omega⟩

/-- The maximal up step `p ∈ Σ_p`. -/
def top (p : ℕ) : LukasiewiczStep p := ⟨(p : ℤ), by omega, le_rfl⟩

/-- A nonnegative step `q ∈ {0, ..., p}` in `Σ_p`. -/
def ofNatLe {p : ℕ} (q : ℕ) (hq : q ≤ p) : LukasiewiczStep p :=
  ⟨(q : ℤ), by omega, by omega⟩

@[simp, grind =] theorem val_down (p : ℕ) : (down p).1 = -1 := rfl
@[simp, grind =] theorem val_top (p : ℕ) : (top p).1 = (p : ℤ) := rfl
@[simp, grind =] theorem val_ofNatLe {p : ℕ} (q : ℕ) (hq : q ≤ p) :
    (ofNatLe q hq).1 = (q : ℤ) := rfl

/-- Equivalence `LukasiewiczStep 1 ≃ MotzkinStep`. -/
def equivMotzkinStep : LukasiewiczStep 1 ≃ MotzkinStep where
  toFun μ :=
    if μ.1 = 1 then .up
    else if μ.1 = 0 then .level
    else .down
  invFun
    | .up => ⟨1, by omega, by omega⟩
    | .level => ⟨0, by omega, by omega⟩
    | .down => ⟨-1, by omega, by omega⟩
  left_inv μ := by
    rcases μ with ⟨z, hz1, hz2⟩
    have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  right_inv m := by cases m <;> rfl

@[simp, grind =] theorem equivMotzkinStep_one :
    equivMotzkinStep (⟨1, by omega, by omega⟩ : LukasiewiczStep 1) = .up := rfl
@[simp, grind =] theorem equivMotzkinStep_zero :
    equivMotzkinStep (⟨0, by omega, by omega⟩ : LukasiewiczStep 1) = .level := rfl
@[simp, grind =] theorem equivMotzkinStep_neg_one :
    equivMotzkinStep (⟨-1, by omega, by omega⟩ : LukasiewiczStep 1) = .down := rfl
@[simp, grind =] theorem equivMotzkinStep_symm_up :
    equivMotzkinStep.symm .up = (⟨1, by omega, by omega⟩ : LukasiewiczStep 1) := rfl
@[simp, grind =] theorem equivMotzkinStep_symm_level :
    equivMotzkinStep.symm .level = (⟨0, by omega, by omega⟩ : LukasiewiczStep 1) := rfl
@[simp, grind =] theorem equivMotzkinStep_symm_down :
    equivMotzkinStep.symm .down = (⟨-1, by omega, by omega⟩ : LukasiewiczStep 1) := rfl

@[simp] theorem toInt_equivMotzkinStep (μ : LukasiewiczStep 1) :
    (equivMotzkinStep μ).toInt = μ.toInt := by
  rcases μ with ⟨z, hz1, hz2⟩
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

end LukasiewiczStep

/-- Steps in $S_p = \{(-j, p - j) : 0 \le j \le p\} \cup \{(1, -1)\}$. -/
inductive PTandemStep (p : ℕ) : Type
  | up (j : Fin (p + 1)) : PTandemStep p
  | southEast : PTandemStep p
  deriving DecidableEq, Repr

namespace PTandemStep

/-- Fintype instance on `PTandemStep p`. -/
instance instFintype (p : ℕ) : Fintype (PTandemStep p) :=
  Fintype.ofEquiv (Option (Fin (p + 1)))
    { toFun
        | some j => .up j
        | none => .southEast
      invFun
        | .up j => some j
        | .southEast => none
      left_inv x := by cases x <;> rfl
      right_inv x := by cases x <;> rfl }

/-- 2D lattice vector `(dx, dy) ∈ ℤ × ℤ` of a `PTandemStep p`:
`(-j, p - j)` for `up j`, and `(1, -1)` for `southEast`. -/
def toVec {p : ℕ} : PTandemStep p → ℤ × ℤ
  | .up j => (-(j.1 : ℤ), (p : ℤ) - (j.1 : ℤ))
  | .southEast => (1, -1)

@[simp, grind =] theorem toVec_up {p : ℕ} (j : Fin (p + 1)) :
    (up j : PTandemStep p).toVec = (-(j.1 : ℤ), (p : ℤ) - (j.1 : ℤ)) := rfl
@[simp, grind =] theorem toVec_southEast (p : ℕ) :
    (southEast : PTandemStep p).toVec = (1, -1) := rfl

theorem toVec_injective {p : ℕ} : Function.Injective (@toVec p) := by
  intro a b h
  cases a with
  | up j =>
    cases b with
    | up k =>
      simp only [toVec, Prod.mk.injEq, neg_inj, Nat.cast_inj] at h
      exact congrArg up (Fin.ext h.1)
    | southEast =>
      simp only [toVec, Prod.mk.injEq] at h
      omega
  | southEast =>
    cases b with
    | up k =>
      simp only [toVec, Prod.mk.injEq] at h
      omega
    | southEast => rfl

/-- The vertical displacement $\bar\mu \in \Sigma_p$ corresponding to a `PTandemStep p`:
`p - j` for `up j` and `-1` for `southEast`. -/
def yStep {p : ℕ} (a : PTandemStep p) : LukasiewiczStep p :=
  ⟨a.toVec.2,
    by cases a with | up j => simp; omega | southEast => simp,
    by cases a with | up j => simp | southEast => simp⟩

@[simp, grind =] theorem yStep_up {p : ℕ} (j : Fin (p + 1)) :
    ((up j : PTandemStep p).yStep).1 = (p : ℤ) - (j.1 : ℤ) := rfl
@[simp, grind =] theorem yStep_southEast (p : ℕ) :
    ((southEast : PTandemStep p).yStep).1 = -1 := rfl

/-- Canonical equivalence `PTandemStep p ≃ LukasiewiczStep p` via vertical coordinate. -/
def equivYStep (p : ℕ) : PTandemStep p ≃ LukasiewiczStep p where
  toFun := yStep
  invFun μ :=
    if 0 ≤ μ.1 then
      .up ⟨(p : ℕ) - μ.1.toNat, by have := μ.2.2; omega⟩
    else
      .southEast
  left_inv a := by
    cases a with
    | up j =>
      have hge : (0 : ℤ) ≤ (p : ℤ) - (j.1 : ℤ) := by omega
      simp only [yStep, toVec_up, hge, ↓reduceIte]
      congr 1; ext; dsimp; omega
    | southEast =>
      simp only [yStep, toVec_southEast, show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte]
  right_inv μ := by
    ext
    dsimp only
    split_ifs with h
    · simp only [yStep, toVec_up]
      have := μ.2.2; omega
    · simp only [yStep, toVec_southEast]
      have := μ.2.1; omega

/-- Canonical equivalence `PTandemStep 1 ≃ TandemStep`. -/
def equivTandemStep : PTandemStep 1 ≃ TandemStep where
  toFun
    | .up ⟨0, _⟩ => .north
    | .up ⟨1, _⟩ => .west
    | .southEast => .southEast
  invFun
    | .north => .up ⟨0, by omega⟩
    | .west => .up ⟨1, by omega⟩
    | .southEast => .southEast
  left_inv a := by
    cases a with
    | up j => fin_cases j <;> rfl
    | southEast => rfl
  right_inv t := by cases t <;> rfl

@[simp, grind =] theorem equivTandemStep_up_zero :
    equivTandemStep (.up 0) = .north := rfl
@[simp, grind =] theorem equivTandemStep_up_one :
    equivTandemStep (.up 1) = .west := rfl
@[simp, grind =] theorem equivTandemStep_southEast :
    equivTandemStep .southEast = .southEast := rfl
@[simp, grind =] theorem equivTandemStep_symm_north :
    equivTandemStep.symm .north = .up 0 := rfl
@[simp, grind =] theorem equivTandemStep_symm_west :
    equivTandemStep.symm .west = .up 1 := rfl
@[simp, grind =] theorem equivTandemStep_symm_southEast :
    equivTandemStep.symm .southEast = .southEast := rfl

@[simp] theorem toVec_equivTandemStep (a : PTandemStep 1) :
    (equivTandemStep a).toVec = a.toVec := by
  cases a with
  | up j => fin_cases j <;> rfl
  | southEast => rfl

end PTandemStep

/-- Letters in the stack alphabet $A_p = \{ a_{\ell, m} : \ell, m \in \mathbb{N},\;
\ell + m \le p - 1 \}$ (`l + m < p`). -/
@[ext]
structure StackLetter (p : ℕ) : Type where
  /-- First index $\ell \in \mathbb{N}$. -/
  l : ℕ
  /-- Second index $m \in \mathbb{N}$. -/
  m : ℕ
  /-- Constraint $\ell + m < p$ (equivalently $\ell + m \le p - 1$ for $p \ge 1$,
  and uninhabited for $p = 0$). -/
  sum_lt : l + m < p
  deriving DecidableEq, Repr

namespace StackLetter

/-- Fintype instance on `StackLetter p`. -/
instance instFintype (p : ℕ) : Fintype (StackLetter p) :=
  Fintype.ofEquiv { x : Fin p × Fin p // x.1.1 + x.2.1 < p }
    { toFun x := ⟨x.1.1.1, x.1.2.1, x.2⟩
      invFun a := ⟨(⟨a.l, by have := a.sum_lt; omega⟩, ⟨a.m, by have := a.sum_lt; omega⟩), a.sum_lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Equivalence `StackLetter 1 ≃ Unit` (a singleton `{a_{0,0}}` when `p = 1`). -/
def equivUnit : StackLetter 1 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, 0, by omega⟩
  left_inv a := by
    have hlt := a.sum_lt
    ext <;> dsimp <;> omega
  right_inv _ := rfl

instance instUniqueOne : Unique (StackLetter 1) :=
  Equiv.unique equivUnit

/-- Exact cardinality $|A_p| = \frac{p(p+1)}{2}$ of `StackLetter p` (`0 ≤ l + m ≤ p - 1`). -/
theorem card_eq (p : ℕ) : Fintype.card (StackLetter p) = p * (p + 1) / 2 := by
  let e : StackLetter p ≃ Σ l : Fin p, Fin (p - l.1) :=
    { toFun a := ⟨⟨a.l, by have := a.sum_lt; omega⟩,
        ⟨a.m, by dsimp; have := a.sum_lt; omega⟩⟩
      invFun x := ⟨x.1.1, x.2.1, by have := x.1.isLt; have := x.2.isLt; omega⟩
      left_inv a := by ext <;> rfl
      right_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun l => p - l)]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [add_comm, ih]
    rcases Nat.even_mul_succ_self p with ⟨k, hk⟩
    have h1 : p * (p + 1) / 2 = k := by
      rw [hk, show k + k = 2 * k by omega, Nat.mul_div_right _ (by omega)]
    have h2 : (p + 1) * (p + 1 + 1) = 2 * (k + p + 1) := by nlinarith [hk]
    rw [h1, h2, Nat.mul_div_right _ (by omega)]
    omega

/-- Witness that $|A_1| = 1 \neq 1(1-1)/2 = 0$. -/
theorem card_one_ne_zero :
    Fintype.card (StackLetter 1) = 1 ∧ Fintype.card (StackLetter 1) ≠ 1 * (1 - 1) / 2 := by
  decide

/-- Witness that $|A_2| = 3 \neq 2(2-1)/2 = 1$. -/
theorem card_two_ne_one :
    Fintype.card (StackLetter 2) = 3 ∧ Fintype.card (StackLetter 2) ≠ 2 * (2 - 1) / 2 := by
  decide

end StackLetter

/-! ### Word operations: counts, prefixes, coordinates, and walk languages -/

section WalkLanguages

/-- Count of occurrences of letter `a` in word `w : List α`. -/
def letterCount {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℕ := w.count a

theorem letterCount_def {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    letterCount w a = w.count a := rfl

@[simp, grind =] theorem letterCount_nil {α : Type*} [DecidableEq α] (a : α) :
    letterCount ([] : List α) a = 0 := rfl

@[simp, grind =] theorem letterCount_cons {α : Type*} [DecidableEq α]
    (x : α) (w : List α) (a : α) :
    letterCount (x :: w) a = letterCount w a + if x = a then 1 else 0 := by
  unfold letterCount
  rw [List.count_cons]
  by_cases h : x = a
  · simp [h]
  · simp [h, beq_false_of_ne h]

@[simp, grind =] theorem letterCount_append {α : Type*} [DecidableEq α]
    (w₁ w₂ : List α) (a : α) :
    letterCount (w₁ ++ w₂) a = letterCount w₁ a + letterCount w₂ a :=
  List.count_append

/-- Total 2D displacement of a word with step embedding `vec : α → ℤ × ℤ`. -/
def wordDisp {α : Type*} (vec : α → ℤ × ℤ) (w : List α) : ℤ × ℤ :=
  (w.map (fun a => (vec a).1) |>.sum, w.map (fun a => (vec a).2) |>.sum)

theorem wordDisp_def {α : Type*} (vec : α → ℤ × ℤ) (w : List α) :
    wordDisp vec w = (w.map (fun a => (vec a).1) |>.sum, w.map (fun a => (vec a).2) |>.sum) :=
  rfl

@[simp, grind =] theorem wordDisp_nil {α : Type*} (vec : α → ℤ × ℤ) :
    wordDisp vec [] = (0, 0) := rfl

@[simp, grind =] theorem wordDisp_cons {α : Type*} (vec : α → ℤ × ℤ) (a : α) (w : List α) :
    wordDisp vec (a :: w) = ((vec a).1 + (wordDisp vec w).1, (vec a).2 + (wordDisp vec w).2) := by
  simp [wordDisp]

@[simp, grind =] theorem wordDisp_append {α : Type*} (vec : α → ℤ × ℤ) (w₁ w₂ : List α) :
    wordDisp vec (w₁ ++ w₂) =
      ((wordDisp vec w₁).1 + (wordDisp vec w₂).1, (wordDisp vec w₁).2 + (wordDisp vec w₂).2) := by
  simp [wordDisp, List.sum_append]

/-- Total 1D displacement (height change) of a word with step height `ht : α → ℤ`. -/
def wordHeight {α : Type*} (ht : α → ℤ) (w : List α) : ℤ :=
  (w.map ht).sum

theorem wordHeight_def {α : Type*} (ht : α → ℤ) (w : List α) :
    wordHeight ht w = (w.map ht).sum := rfl

@[simp, grind =] theorem wordHeight_nil {α : Type*} (ht : α → ℤ) : wordHeight ht [] = 0 := rfl

@[simp, grind =] theorem wordHeight_cons {α : Type*} (ht : α → ℤ) (a : α) (w : List α) :
    wordHeight ht (a :: w) = ht a + wordHeight ht w := by simp [wordHeight]

@[simp, grind =] theorem wordHeight_append {α : Type*} (ht : α → ℤ) (w₁ w₂ : List α) :
    wordHeight ht (w₁ ++ w₂) = wordHeight ht w₁ + wordHeight ht w₂ := by
  simp [wordHeight, List.sum_append]

/-- Prefix characterization helper: a predicate holds on every prefix `w' <+: w` iff it holds
on `w.take k` for all `k ≤ w.length`. -/
theorem forall_isPrefix_iff_forall_take {α : Type*} (P : List α → Prop) (w : List α) :
    (∀ w', w' <+: w → P w') ↔ ∀ k ≤ w.length, P (w.take k) := by
  constructor
  · intro h k _
    exact h (w.take k) (List.take_prefix k w)
  · intro h w' hw'
    rw [List.prefix_iff_eq_take.mp hw']
    exact h w'.length hw'.length_le

/-- $\mathcal{M}$: Motzkin words on $\Sigma_1$: every prefix has $|w'|_{+1} \ge |w'|_{-1}$,
and total $|w|_{+1} = |w|_{-1}$. -/
def IsMotzkinWord (w : List MotzkinStep) : Prop :=
  letterCount w .up = letterCount w .down ∧
    ∀ w', w' <+: w → letterCount w' .down ≤ letterCount w' .up

theorem isMotzkinWord_iff (w : List MotzkinStep) :
    IsMotzkinWord w ↔
      letterCount w .up = letterCount w .down ∧
        ∀ w', w' <+: w → letterCount w' .down ≤ letterCount w' .up := Iff.rfl

/-- $\mathcal{Q}$: classical tandem words on $S_1$: every prefix satisfies
$|w'|_N \ge |w'|_{SE} \ge |w'|_W$. -/
def IsTandemWord (w : List TandemStep) : Prop :=
  ∀ w', w' <+: w →
    letterCount w' .west ≤ letterCount w' .southEast ∧
      letterCount w' .southEast ≤ letterCount w' .north

theorem isTandemWord_iff (w : List TandemStep) :
    IsTandemWord w ↔
      ∀ w', w' <+: w →
        letterCount w' .west ≤ letterCount w' .southEast ∧
          letterCount w' .southEast ≤ letterCount w' .north := Iff.rfl

/-- $\mathcal{H}$: half-plane 1-tandem words on $S_1$: $|w|_N = |w|_{SE}$ and every prefix satisfies
$|w'|_N \ge |w'|_{SE}$. -/
def IsHalfPlaneTandemWord (w : List TandemStep) : Prop :=
  letterCount w .north = letterCount w .southEast ∧
    ∀ w', w' <+: w → letterCount w' .southEast ≤ letterCount w' .north

theorem isHalfPlaneTandemWord_iff (w : List TandemStep) :
    IsHalfPlaneTandemWord w ↔
      letterCount w .north = letterCount w .southEast ∧
        ∀ w', w' <+: w → letterCount w' .southEast ≤ letterCount w' .north := Iff.rfl

/-- $\mathcal{Y}_3$: Yamanouchi words on $\{1, 2, 3\}$: every prefix satisfies
$|w'|_1 \ge |w'|_2 \ge |w'|_3$. -/
def IsYamanouchiWord (w : List YamanouchiDigit) : Prop :=
  ∀ w', w' <+: w →
    letterCount w' .three ≤ letterCount w' .two ∧
      letterCount w' .two ≤ letterCount w' .one

theorem isYamanouchiWord_iff (w : List YamanouchiDigit) :
    IsYamanouchiWord w ↔
      ∀ w', w' <+: w →
        letterCount w' .three ≤ letterCount w' .two ∧
          letterCount w' .two ≤ letterCount w' .one := Iff.rfl

/-- $\mathcal{Q}^{\mathrm{sym}}$: 6-step quarter-plane walks on $S_{1,\mathrm{sym}}$:
every prefix stays in the first quadrant (`x ≥ 0` and `y ≥ 0`). -/
def IsSymTandemWord (w : List SymTandemStep) : Prop :=
  ∀ w', w' <+: w →
    letterCount w' .southEast + letterCount w' .south ≤
      letterCount w' .north + letterCount w' .northWest ∧
    letterCount w' .west + letterCount w' .northWest ≤
      letterCount w' .southEast + letterCount w' .east

theorem isSymTandemWord_iff (w : List SymTandemStep) :
    IsSymTandemWord w ↔
      ∀ w', w' <+: w →
        letterCount w' .southEast + letterCount w' .south ≤
          letterCount w' .north + letterCount w' .northWest ∧
        letterCount w' .west + letterCount w' .northWest ≤
          letterCount w' .southEast + letterCount w' .east := Iff.rfl

/-- $\mathcal{M}^{\mathrm{bicol}}$: bicoloured Motzkin words on $\Sigma_{1,\mathrm{bicol}}$. -/
def IsBicolMotzkinWord (w : List BicolMotzkinStep) : Prop :=
  letterCount w ⟨.up, .solid⟩ + letterCount w ⟨.up, .striped⟩ =
    letterCount w ⟨.down, .solid⟩ + letterCount w ⟨.down, .striped⟩ ∧
  ∀ w', w' <+: w →
    letterCount w' ⟨.down, .solid⟩ + letterCount w' ⟨.down, .striped⟩ ≤
      letterCount w' ⟨.up, .solid⟩ + letterCount w' ⟨.up, .striped⟩

theorem isBicolMotzkinWord_iff (w : List BicolMotzkinStep) :
    IsBicolMotzkinWord w ↔
      letterCount w ⟨.up, .solid⟩ + letterCount w ⟨.up, .striped⟩ =
        letterCount w ⟨.down, .solid⟩ + letterCount w ⟨.down, .striped⟩ ∧
      ∀ w', w' <+: w →
        letterCount w' ⟨.down, .solid⟩ + letterCount w' ⟨.down, .striped⟩ ≤
          letterCount w' ⟨.up, .solid⟩ + letterCount w' ⟨.up, .striped⟩ := Iff.rfl

/-- $\mathcal{L}_p$: $p$-Łukasiewicz words on $\Sigma_p$: weighted up-steps equal down-steps,
and exceed or equal down-steps on every prefix (equivalently total `wordHeight = 0` and every
prefix `wordHeight ≥ 0`). -/
def IsLukasiewiczWord {p : ℕ} (w : List (LukasiewiczStep p)) : Prop :=
  wordHeight LukasiewiczStep.toInt w = 0 ∧
    ∀ w', w' <+: w → 0 ≤ wordHeight LukasiewiczStep.toInt w'

theorem isLukasiewiczWord_iff {p : ℕ} (w : List (LukasiewiczStep p)) :
    IsLukasiewiczWord w ↔
      wordHeight LukasiewiczStep.toInt w = 0 ∧
        ∀ w', w' <+: w → 0 ≤ wordHeight LukasiewiczStep.toInt w' := Iff.rfl

/-- $\mathcal{T}_p$: quarter-plane $p$-tandem words on $S_p$: every prefix remains in the
first quadrant (`x ≥ 0` and `y ≥ 0`), matching
$\sum_{j=0}^p (p-j)|w'|_{(-j, p-j)} \ge |w'|_{(1,-1)} \ge \sum_{j=0}^p j|w'|_{(-j, p-j)}$. -/
def IsPTandemWord {p : ℕ} (w : List (PTandemStep p)) : Prop :=
  ∀ w', w' <+: w →
    (wordDisp PTandemStep.toVec w').1 ≥ 0 ∧ (wordDisp PTandemStep.toVec w').2 ≥ 0

theorem isPTandemWord_iff {p : ℕ} (w : List (PTandemStep p)) :
    IsPTandemWord w ↔
      ∀ w', w' <+: w →
        (wordDisp PTandemStep.toVec w').1 ≥ 0 ∧ (wordDisp PTandemStep.toVec w').2 ≥ 0 := Iff.rfl

@[simp] theorem isMotzkinWord_nil : IsMotzkinWord [] := ⟨rfl, fun _ h => by
  obtain rfl := List.prefix_nil.mp h; exact le_rfl⟩
@[simp] theorem isTandemWord_nil : IsTandemWord [] := fun _ h => by
  obtain rfl := List.prefix_nil.mp h; exact ⟨le_rfl, le_rfl⟩
@[simp] theorem isHalfPlaneTandemWord_nil : IsHalfPlaneTandemWord [] := ⟨rfl, fun _ h => by
  obtain rfl := List.prefix_nil.mp h; exact le_rfl⟩
@[simp] theorem isYamanouchiWord_nil : IsYamanouchiWord [] := fun _ h => by
  obtain rfl := List.prefix_nil.mp h; exact ⟨le_rfl, le_rfl⟩
@[simp] theorem isSymTandemWord_nil : IsSymTandemWord [] := fun _ h => by
  obtain rfl := List.prefix_nil.mp h; exact ⟨le_rfl, le_rfl⟩
@[simp] theorem isBicolMotzkinWord_nil : IsBicolMotzkinWord [] := ⟨rfl, fun _ h => by
  obtain rfl := List.prefix_nil.mp h; exact le_rfl⟩
@[simp] theorem isLukasiewiczWord_nil (p : ℕ) :
    IsLukasiewiczWord ([] : List (LukasiewiczStep p)) :=
  ⟨rfl, fun _ h => by obtain rfl := List.prefix_nil.mp h; exact le_rfl⟩
@[simp] theorem isPTandemWord_nil (p : ℕ) : IsPTandemWord ([] : List (PTandemStep p)) :=
  fun _ h => by obtain rfl := List.prefix_nil.mp h; exact ⟨le_rfl, le_rfl⟩

end WalkLanguages

/-! ### Equivalence of count-based and coordinate-based formulations -/

section Characterizations

theorem letterCount_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : List α) (b : β) :
    letterCount (w.map e) b = letterCount w (e.symm b) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, letterCount_cons, ih]
    congr 1
    by_cases h : a = e.symm b
    · subst h; simp
    · have hne : e a ≠ b := fun he => h (e.symm_apply_apply a ▸ congrArg e.symm he)
      simp [h, hne]

theorem isPrefix_map_iff {α β : Type*} (e : α ≃ β) (w : List α) (u : List β) :
    u <+: w.map e ↔ ∃ w', w' <+: w ∧ u = w'.map e := by
  constructor
  · intro hu
    refine ⟨w.take u.length, List.take_prefix u.length w, ?_⟩
    rw [List.map_take]
    exact List.prefix_iff_eq_take.mp hu
  · rintro ⟨w', ⟨t, rfl⟩, rfl⟩
    exact ⟨t.map e, by simp [List.map_append]⟩

/-- Coordinate form of `IsMotzkinWord`: total height is `0` and all prefix heights are `≥ 0`. -/
theorem isMotzkinWord_iff_wordHeight (w : List MotzkinStep) :
    IsMotzkinWord w ↔
      wordHeight MotzkinStep.toInt w = 0 ∧
        ∀ w', w' <+: w → 0 ≤ wordHeight MotzkinStep.toInt w' := by
  have hsum : ∀ u : List MotzkinStep,
      wordHeight MotzkinStep.toInt u =
        (letterCount u .up : ℤ) - (letterCount u .down : ℤ) := by
    intro u
    induction u with
    | nil => simp
    | cons s u ih =>
      cases s <;> simp [ih] <;> omega
  simp only [IsMotzkinWord, hsum]
  constructor
  · rintro ⟨htot, hpref⟩
    exact ⟨by omega, fun w' hw' => by have := hpref w' hw'; omega⟩
  · rintro ⟨htot, hpref⟩
    exact ⟨by omega, fun w' hw' => by have := hpref w' hw'; omega⟩

/-- Coordinate form of `IsTandemWord`: every prefix satisfies `x ≥ 0` and `y ≥ 0`. -/
theorem isTandemWord_iff_wordDisp (w : List TandemStep) :
    IsTandemWord w ↔
      ∀ w', w' <+: w →
        0 ≤ (wordDisp TandemStep.toVec w').1 ∧ 0 ≤ (wordDisp TandemStep.toVec w').2 := by
  have hdisp : ∀ u : List TandemStep,
      (wordDisp TandemStep.toVec u).1 =
        (letterCount u .southEast : ℤ) - (letterCount u .west : ℤ) ∧
      (wordDisp TandemStep.toVec u).2 =
        (letterCount u .north : ℤ) - (letterCount u .southEast : ℤ) := by
    intro u
    induction u with
    | nil => simp
    | cons s u ih =>
      cases s <;> simp [ih.1, ih.2] <;> omega
  constructor
  · intro h w' hw'
    have ⟨h1, h2⟩ := h w' hw'
    have ⟨d1, d2⟩ := hdisp w'
    omega
  · intro h w' hw'
    have ⟨h1, h2⟩ := h w' hw'
    have ⟨d1, d2⟩ := hdisp w'
    omega

/-- Coordinate form of `IsSymTandemWord`: every prefix stays in the quarter plane. -/
theorem isSymTandemWord_iff_wordDisp (w : List SymTandemStep) :
    IsSymTandemWord w ↔
      ∀ w', w' <+: w →
        0 ≤ (wordDisp SymTandemStep.toVec w').1 ∧ 0 ≤ (wordDisp SymTandemStep.toVec w').2 := by
  have hdisp : ∀ u : List SymTandemStep,
      (wordDisp SymTandemStep.toVec u).1 =
        ((letterCount u .southEast + letterCount u .east : ℕ) : ℤ) -
          ((letterCount u .west + letterCount u .northWest : ℕ) : ℤ) ∧
      (wordDisp SymTandemStep.toVec u).2 =
        ((letterCount u .north + letterCount u .northWest : ℕ) : ℤ) -
          ((letterCount u .southEast + letterCount u .south : ℕ) : ℤ) := by
    intro u
    induction u with
    | nil => simp
    | cons s u ih =>
      cases s <;> simp [ih.1, ih.2] <;> omega
  constructor
  · intro h w' hw'
    have ⟨hy, hx⟩ := h w' hw'
    have ⟨d1, d2⟩ := hdisp w'
    omega
  · intro h w' hw'
    have ⟨hx, hy⟩ := h w' hw'
    have ⟨d1, d2⟩ := hdisp w'
    omega

/-- Equivalence $\mathcal{M} \simeq \mathcal{H}$ (`IsMotzkinWord` to `IsHalfPlaneTandemWord`). -/
def motzkinWordEquivHalfPlaneTandemWord :
    { w : List MotzkinStep // IsMotzkinWord w } ≃
      { w : List TandemStep // IsHalfPlaneTandemWord w } where
  toFun w :=
    ⟨w.1.map TandemStep.equivMotzkinStep.symm, by
      rcases w.2 with ⟨htot, hpref⟩
      refine ⟨?_, fun u hu => ?_⟩
      · simpa [letterCount_map_equiv] using htot
      · obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff TandemStep.equivMotzkinStep.symm w.1 u).mp hu
        simpa [letterCount_map_equiv] using hpref w' hw'⟩
  invFun w :=
    ⟨w.1.map TandemStep.equivMotzkinStep, by
      rcases w.2 with ⟨htot, hpref⟩
      refine ⟨?_, fun u hu => ?_⟩
      · simpa [letterCount_map_equiv] using htot
      · obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff TandemStep.equivMotzkinStep w.1 u).mp hu
        simpa [letterCount_map_equiv] using hpref w' hw'⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp

/-- Equivalence $\mathcal{Y}_3 \simeq \mathcal{Q}$ (`IsYamanouchiWord` to `IsTandemWord`). -/
def yamanouchiWordEquivTandemWord :
    { w : List YamanouchiDigit // IsYamanouchiWord w } ≃
      { w : List TandemStep // IsTandemWord w } where
  toFun w :=
    ⟨w.1.map YamanouchiDigit.equivTandemStep, fun u hu => by
      obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff YamanouchiDigit.equivTandemStep w.1 u).mp hu
      simpa [letterCount_map_equiv] using w.2 w' hw'⟩
  invFun w :=
    ⟨w.1.map YamanouchiDigit.equivTandemStep.symm, fun u hu => by
      obtain ⟨w', hw', rfl⟩ :=
        (isPrefix_map_iff YamanouchiDigit.equivTandemStep.symm w.1 u).mp hu
      simpa [letterCount_map_equiv] using w.2 w' hw'⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp

/-- Equivalence $\mathcal{L}_1 \simeq \mathcal{M}$. -/
def lukasiewiczWordOneEquivMotzkinWord :
    { w : List (LukasiewiczStep 1) // IsLukasiewiczWord w } ≃
      { w : List MotzkinStep // IsMotzkinWord w } where
  toFun w :=
    ⟨w.1.map LukasiewiczStep.equivMotzkinStep, (isMotzkinWord_iff_wordHeight _).mpr <| by
      have hht : ∀ u : List (LukasiewiczStep 1),
          wordHeight MotzkinStep.toInt (u.map LukasiewiczStep.equivMotzkinStep) =
            wordHeight LukasiewiczStep.toInt u := by
        intro u; simp [wordHeight, List.map_map, Function.comp_def]
      refine ⟨(hht w.1).trans w.2.1, fun u hu => ?_⟩
      obtain ⟨w', hw', rfl⟩ :=
        (isPrefix_map_iff LukasiewiczStep.equivMotzkinStep w.1 u).mp hu
      rw [hht w']
      exact w.2.2 w' hw'⟩
  invFun w :=
    ⟨w.1.map LukasiewiczStep.equivMotzkinStep.symm, by
      have hht : ∀ u : List MotzkinStep,
          wordHeight LukasiewiczStep.toInt (u.map LukasiewiczStep.equivMotzkinStep.symm) =
            wordHeight MotzkinStep.toInt u := by
        intro u
        induction u with
        | nil => simp
        | cons s u ih =>
          simp only [List.map_cons, wordHeight_cons, ih]
          have := LukasiewiczStep.toInt_equivMotzkinStep (LukasiewiczStep.equivMotzkinStep.symm s)
          simp only [Equiv.apply_symm_apply] at this
          rw [this]
      have hm := (isMotzkinWord_iff_wordHeight w.1).mp w.2
      refine ⟨(hht w.1).trans hm.1, fun u hu => ?_⟩
      obtain ⟨w', hw', rfl⟩ :=
        (isPrefix_map_iff LukasiewiczStep.equivMotzkinStep.symm w.1 u).mp hu
      rw [hht w']
      exact hm.2 w' hw'⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp

/-- Equivalence $\mathcal{T}_1 \simeq \mathcal{Q}$. -/
def pTandemWordOneEquivTandemWord :
    { w : List (PTandemStep 1) // IsPTandemWord w } ≃
      { w : List TandemStep // IsTandemWord w } where
  toFun w :=
    ⟨w.1.map PTandemStep.equivTandemStep, (isTandemWord_iff_wordDisp _).mpr fun u hu => by
      have hdisp : ∀ v : List (PTandemStep 1),
          wordDisp TandemStep.toVec (v.map PTandemStep.equivTandemStep) =
            wordDisp PTandemStep.toVec v := by
        intro v
        induction v with
        | nil => simp
        | cons a v ih => simp [ih]
      obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff PTandemStep.equivTandemStep w.1 u).mp hu
      rw [hdisp w']
      exact w.2 w' hw'⟩
  invFun w :=
    ⟨w.1.map PTandemStep.equivTandemStep.symm, fun u hu => by
      have hdisp : ∀ v : List TandemStep,
          wordDisp PTandemStep.toVec (v.map PTandemStep.equivTandemStep.symm) =
            wordDisp TandemStep.toVec v := by
        intro v
        induction v with
        | nil => simp
        | cons a v ih =>
          simp only [List.map_cons, wordDisp_cons, ih]
          have := PTandemStep.toVec_equivTandemStep (PTandemStep.equivTandemStep.symm a)
          simp only [Equiv.apply_symm_apply] at this
          rw [this]
      obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff PTandemStep.equivTandemStep.symm w.1 u).mp hu
      rw [hdisp w']
      exact (isTandemWord_iff_wordDisp w.1).mp w.2 w' hw'⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp

/-- Characterization of `IsBicolMotzkinWord` in terms of `wordHeight`. -/
theorem isBicolMotzkinWord_iff_wordHeight (w : List BicolMotzkinStep) :
    IsBicolMotzkinWord w ↔
      wordHeight BicolMotzkinStep.toInt w = 0 ∧
        ∀ w', w' <+: w → 0 ≤ wordHeight BicolMotzkinStep.toInt w' := by
  have hsum : ∀ u : List BicolMotzkinStep,
      wordHeight BicolMotzkinStep.toInt u =
        ((letterCount u ⟨.up, .solid⟩ + letterCount u ⟨.up, .striped⟩ : ℕ) : ℤ) -
          ((letterCount u ⟨.down, .solid⟩ + letterCount u ⟨.down, .striped⟩ : ℕ) : ℤ) := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih =>
      rcases b with ⟨s, c⟩
      cases s <;> cases c <;> simp [ih] <;> omega
  simp only [IsBicolMotzkinWord, hsum]
  constructor
  · rintro ⟨htot, hpref⟩
    exact ⟨by omega, fun w' hw' => by have := hpref w' hw'; omega⟩
  · rintro ⟨htot, hpref⟩
    exact ⟨by omega, fun w' hw' => by have := hpref w' hw'; omega⟩

/-- Equivalence $\mathcal{M}^{\mathrm{bicol}}(n) \simeq
$\mathcal{M}(n) \times \mathcal{P}(\mathrm{Fin}\, n)$ separating underlying Motzkin steps from
the set of striped positions. -/
def bicolMotzkinWordEquivProd (n : ℕ) :
    { w : List BicolMotzkinStep // w.length = n ∧ IsBicolMotzkinWord w } ≃
      { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w } × Finset (Fin n) where
  toFun w :=
    have hlen : w.1.length = n := w.2.1
    (⟨w.1.map BicolMotzkinStep.step, by
      refine ⟨by simpa using hlen, (isMotzkinWord_iff_wordHeight _).mpr ?_⟩
      have hht : ∀ u : List BicolMotzkinStep,
          wordHeight MotzkinStep.toInt (u.map BicolMotzkinStep.step) =
            wordHeight BicolMotzkinStep.toInt u := by
        intro u
        simp only [wordHeight, List.map_map]
        rfl
      have hm := (isBicolMotzkinWord_iff_wordHeight w.1).mp w.2.2
      refine ⟨(hht w.1).trans hm.1, fun u hu => ?_⟩
      have htake := List.prefix_iff_eq_take.mp hu
      rw [htake, ← List.map_take, hht]
      exact hm.2 (w.1.take u.length) (List.take_prefix u.length w.1)⟩,
     Finset.univ.filter fun i : Fin n => (w.1[i.1]'(by omega)).colour = .striped)
  invFun x :=
    let m := x.1.1
    let S := x.2
    have hmlen : m.length = n := x.1.2.1
    ⟨List.ofFn fun i : Fin n => ⟨m[i.1]'(by omega), if i ∈ S then .striped else .solid⟩,
      by
        refine ⟨List.length_ofFn, (isBicolMotzkinWord_iff_wordHeight _).mpr ?_⟩
        have hm := (isMotzkinWord_iff_wordHeight m).mp x.1.2.2
        have hmap : (List.ofFn fun i : Fin n =>
            (⟨m[i.1]'(by omega), if i ∈ S then .striped else .solid⟩ : BicolMotzkinStep)).map
              BicolMotzkinStep.step = m := by
          apply List.ext_getElem
          · simp [hmlen]
          · intro j hj1 hj2; simp
        have hht : ∀ k : ℕ,
            wordHeight BicolMotzkinStep.toInt
              ((List.ofFn fun i : Fin n =>
                (⟨m[i.1]'(by omega), if i ∈ S then .striped else .solid⟩ :
                  BicolMotzkinStep)).take k) =
              wordHeight MotzkinStep.toInt (m.take k) := by
          intro k
          have hkmap :
              ((List.ofFn fun i : Fin n =>
                (⟨m[i.1]'(by omega), if i ∈ S then .striped else .solid⟩ :
                  BicolMotzkinStep)).take k).map BicolMotzkinStep.step = m.take k := by
            rw [List.map_take, hmap]
          have hht' : ∀ u : List BicolMotzkinStep,
              wordHeight BicolMotzkinStep.toInt u =
                wordHeight MotzkinStep.toInt (u.map BicolMotzkinStep.step) := by
            intro u
            simp only [wordHeight, List.map_map]
            rfl
          rw [hht', hkmap]
        refine ⟨?_, fun u hu => ?_⟩
        · have hn := hht n
          rw [List.take_of_length_le (by simp), List.take_of_length_le (by omega)] at hn
          rw [hn]; exact hm.1
        · rw [List.prefix_iff_eq_take.mp hu, hht u.length]
          exact hm.2 (m.take u.length) (List.take_prefix u.length m)⟩
  left_inv w := by
    ext1
    apply List.ext_getElem
    · simp [w.2.1]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.getElem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hcol : (w.1[i]'hi2).colour <;> ext <;> simp [hcol]
  right_inv x := by
    ext1
    · ext1
      apply List.ext_getElem
      · simp [x.1.2.1]
      · intro i hi1 hi2; simp
    · ext i
      simp

private theorem sum_ite_lt_succ_fin {n k : ℕ} (hk : k < n) (f : Fin n → ℤ) :
    (∑ i : Fin n, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin n, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  have hdisj : ∀ i : Fin n, (if (i : ℕ) < k + 1 then f i else 0) =
      (if (i : ℕ) < k then f i else 0) + (if i = ⟨k, hk⟩ then f i else 0) := by
    intro i
    by_cases h1 : (i : ℕ) < k
    · have h1' : (i : ℕ) < k + 1 := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h1', hne]
    · by_cases h2 : (i : ℕ) = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext h2
        subst heq
        simp
      · have h1' : ¬ (i : ℕ) < k + 1 := by omega
        have hne : i ≠ ⟨k, hk⟩ := fun h => h2 (congrArg Fin.val h)
        simp [h1, h1', hne]
  simp_rw [hdisj, Finset.sum_add_distrib]
  simp

/-- Connection to `PaperLib.Combinatorics.Enumerative.LukasiewiczPath`:
length-`n` $p$-Łukasiewicz words are in canonical equivalence with `LukasiewiczPath n` bounded
above by `p`. -/
def lukasiewiczWordEquivLukasiewiczPath (p n : ℕ) :
    { w : List (LukasiewiczStep p) // w.length = n ∧ IsLukasiewiczWord w } ≃
      { l : LukasiewiczPath n // ∀ i : Fin n, l.steps i ≤ (p : ℤ) } where
  toFun w :=
    have hlen : w.1.length = n := w.2.1
    have htake_sum : ∀ k ≤ n,
        (∑ i : Fin n, if (i : ℕ) < k then (w.1[i.1]'(by omega)).1 else 0) =
          wordHeight LukasiewiczStep.toInt (w.1.take k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < n := hk
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          wordHeight_append, ← ih hk'.le,
          sum_ite_lt_succ_fin hk' (fun i : Fin n => (w.1[i.1]'(by omega)).1)]
        simp [wordHeight]
    ⟨{ steps i := (w.1[i.1]'(by omega)).1
       step_ge i := (w.1[i.1]'(by omega)).2.1
       prefix_nonneg k hk := by
         rw [htake_sum k hk]
         exact w.2.2.2 (w.1.take k) (List.take_prefix k w.1)
       final_zero := by
         have hn := htake_sum n le_rfl
         rw [List.take_of_length_le (by omega)] at hn
         have hsum : (∑ i : Fin n, (w.1[i.1]'(by omega)).1) =
             ∑ i : Fin n, if (i : ℕ) < n then (w.1[i.1]'(by omega)).1 else 0 :=
           Finset.sum_congr rfl fun i _ => by simp [i.isLt]
         rw [hsum, hn]
         exact w.2.2.1 },
     fun i => (w.1[i.1]'(by omega)).2.2⟩
  invFun l :=
    ⟨List.ofFn fun i : Fin n => ⟨l.1.steps i, l.1.step_ge i, l.2 i⟩,
      by
        refine ⟨List.length_ofFn, ?_⟩
        have htake_sum : ∀ k ≤ n,
            wordHeight LukasiewiczStep.toInt
              ((List.ofFn fun i : Fin n =>
                (⟨l.1.steps i, l.1.step_ge i, l.2 i⟩ : LukasiewiczStep p)).take k) =
              ∑ i : Fin n, if (i : ℕ) < k then l.1.steps i else 0 := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            have hk' : k < n := hk
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
              wordHeight_append, ih hk'.le, sum_ite_lt_succ_fin hk' l.1.steps]
            simp
        refine ⟨?_, fun u hu => ?_⟩
        · have hn := htake_sum n le_rfl
          rw [List.take_of_length_le (by simp)] at hn
          rw [hn]
          have hsum : (∑ i : Fin n, if (i : ℕ) < n then l.1.steps i else 0) =
              ∑ i : Fin n, l.1.steps i :=
            Finset.sum_congr rfl fun i _ => by simp [i.isLt]
          rw [hsum, l.1.final_zero]
        · rw [List.prefix_iff_eq_take.mp hu, htake_sum u.length (by
            simpa using hu.length_le)]
          exact l.1.prefix_nonneg u.length (by simpa using hu.length_le)⟩
  left_inv w := by
    ext1
    apply List.ext_getElem
    · simp [w.2.1]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      ext; simp
  right_inv l := by
    ext i
    simp

/-- Connection to `MotzkinPath n`: length-`n` `IsMotzkinWord`s are in canonical
equivalence with `MotzkinPath n`. -/
def motzkinWordEquivMotzkinPath (n : ℕ) :
    { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w } ≃ MotzkinPath n :=
  { toFun := fun w =>
      let w1 := lukasiewiczWordOneEquivMotzkinWord.symm ⟨w.1, w.2.2⟩
      (lukasiewiczWordEquivLukasiewiczPath 1 n).toFun
        ⟨w1.1, by simp [w1, lukasiewiczWordOneEquivMotzkinWord, w.2.1], w1.2⟩
    invFun := fun m =>
      let w1 := (lukasiewiczWordEquivLukasiewiczPath 1 n).symm m
      let wm := lukasiewiczWordOneEquivMotzkinWord ⟨w1.1, w1.2.2⟩
      ⟨wm.1, by simp [wm, lukasiewiczWordOneEquivMotzkinWord, w1.2.1], wm.2⟩
    left_inv := fun w => by
      ext1
      dsimp only
      apply List.ext_getElem
      · simp [lukasiewiczWordOneEquivMotzkinWord, lukasiewiczWordEquivLukasiewiczPath, w.2.1]
      · intro i hi1 hi2
        simp [lukasiewiczWordOneEquivMotzkinWord, lukasiewiczWordEquivLukasiewiczPath]
    right_inv := fun m => by
      ext i
      simp [lukasiewiczWordOneEquivMotzkinWord, lukasiewiczWordEquivLukasiewiczPath] }

private lemma wordHeight_lukasiewicz_eq_weighted_count {p : ℕ} (u : List (LukasiewiczStep p)) :
    wordHeight LukasiewiczStep.toInt u =
      ((∑ j : Fin p, (j.1 + 1) * letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) :
        ℕ) : ℤ) - (letterCount u (LukasiewiczStep.down p) : ℤ) := by
  induction u with
  | nil => simp
  | cons μ u ih =>
    rw [wordHeight_cons, ih]
    by_cases hneg : μ = LukasiewiczStep.down p
    · subst hneg
      have hne : ∀ j : Fin p,
          LukasiewiczStep.down p ≠ LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt := by
        intro j h
        have := congrArg Subtype.val h
        simp only [LukasiewiczStep.val_down, LukasiewiczStep.val_ofNatLe] at this
        omega
      simp only [LukasiewiczStep.toInt_coe, LukasiewiczStep.val_down, letterCount_cons, ↓reduceIte]
      have hsum : (∑ j : Fin p, (j.1 + 1) *
          (letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) +
            if LukasiewiczStep.down p = LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt then 1 else 0)) =
          ∑ j : Fin p, (j.1 + 1) * letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd h (hne j)), add_zero]
      rw [hsum]
      omega
    · have hge0 : 0 ≤ μ.1 := by
        have h1 := μ.2.1
        have hne1 : μ.1 ≠ -1 := fun heq => hneg (Subtype.ext heq)
        omega
      by_cases hzero : μ.1 = 0
      · have hne : ∀ j : Fin p,
            μ ≠ LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt := by
          intro j h
          have := congrArg Subtype.val h
          simp only [LukasiewiczStep.val_ofNatLe] at this
          omega
        have hsum : (∑ j : Fin p, (j.1 + 1) *
            (letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) +
              if μ = LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt then 1 else 0)) =
            ∑ j : Fin p, (j.1 + 1) * letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ite_eq_right_iff.mpr (fun h => absurd h (hne j)), add_zero]
        simp only [LukasiewiczStep.toInt_coe, hzero, letterCount_cons, hneg, ↓reduceIte, add_zero]
        rw [hsum]
        omega
      · have hpos : 0 < μ.1 := by omega
        have hlt : μ.1.toNat - 1 < p := by have := μ.2.2; omega
        let j₀ : Fin p := ⟨μ.1.toNat - 1, hlt⟩
        have hj₀ : μ = LukasiewiczStep.ofNatLe (j₀.1 + 1) j₀.isLt := by
          ext; dsimp [j₀, LukasiewiczStep.ofNatLe]; omega
        have hsum : (∑ j : Fin p, (j.1 + 1) *
            (letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) +
              if μ = LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt then 1 else 0)) =
            (∑ j : Fin p, (j.1 + 1) * letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt)) +
              (j₀.1 + 1) := by
          have hterm : ∀ j : Fin p, (j.1 + 1) *
              (letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) +
                if μ = LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt then 1 else 0) =
              (j.1 + 1) * letterCount u (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) +
                (if j = j₀ then j₀.1 + 1 else 0) := by
            intro j
            by_cases heq : j = j₀
            · subst heq; simp only [hj₀, ↓reduceIte]; ring
            · have hne : μ ≠ LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt := by
                intro h
                apply heq
                ext
                have := congrArg Subtype.val h
                simp only [LukasiewiczStep.val_ofNatLe] at this
                dsimp [j₀]
                omega
              simp [heq, hne]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        simp only [LukasiewiczStep.toInt_coe, letterCount_cons, hneg, ↓reduceIte, add_zero]
        rw [hsum]
        have hjval : ((j₀.1 + 1 : ℕ) : ℤ) = μ.1 := by dsimp [j₀]; omega
        omega

/-- Weighted-count characterization of `IsLukasiewiczWord`:
$\sum_{j=1}^p j |w|_j = |w|_{-1}$ and $\sum_{j=1}^p j |w'|_j \ge |w'|_{-1}$ on every prefix. -/
theorem isLukasiewiczWord_iff_weighted_count {p : ℕ} (w : List (LukasiewiczStep p)) :
    IsLukasiewiczWord w ↔
      (∑ j : Fin p, (j.1 + 1) * letterCount w (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt)) =
        letterCount w (LukasiewiczStep.down p) ∧
      ∀ w', w' <+: w →
        letterCount w' (LukasiewiczStep.down p) ≤
          ∑ j : Fin p, (j.1 + 1) * letterCount w' (LukasiewiczStep.ofNatLe (j.1 + 1) j.isLt) := by
  simp only [isLukasiewiczWord_iff, wordHeight_lukasiewicz_eq_weighted_count]
  constructor
  · rintro ⟨htot, hpref⟩
    refine ⟨by omega, fun w' hw' => by have := hpref w' hw'; omega⟩
  · rintro ⟨htot, hpref⟩
    refine ⟨by omega, fun w' hw' => by have := hpref w' hw'; omega⟩

private lemma wordDisp_pTandem_eq_weighted_count {p : ℕ} (u : List (PTandemStep p)) :
    (wordDisp PTandemStep.toVec u).1 =
      (letterCount u .southEast : ℤ) -
        ((∑ j : Fin (p + 1), j.1 * letterCount u (.up j) : ℕ) : ℤ) ∧
    (wordDisp PTandemStep.toVec u).2 =
      ((∑ j : Fin (p + 1), (p - j.1) * letterCount u (.up j) : ℕ) : ℤ) -
        (letterCount u .southEast : ℤ) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a with
    | southEast =>
      have h1 : (∑ j : Fin (p + 1), j.1 *
          (letterCount u (.up j) +
            if (PTandemStep.southEast : PTandemStep p) = .up j then 1 else 0)) =
          ∑ j : Fin (p + 1), j.1 * letterCount u (.up j) := by
        refine Finset.sum_congr rfl fun j _ => by simp
      have h2 : (∑ j : Fin (p + 1), (p - j.1) *
          (letterCount u (.up j) +
            if (PTandemStep.southEast : PTandemStep p) = .up j then 1 else 0)) =
          ∑ j : Fin (p + 1), (p - j.1) * letterCount u (.up j) := by
        refine Finset.sum_congr rfl fun j _ => by simp
      simp only [wordDisp_cons, PTandemStep.toVec_southEast, letterCount_cons, ↓reduceIte]
      rw [h1, h2]
      constructor <;> omega
    | up k =>
      have h1 : (∑ j : Fin (p + 1), j.1 *
          (letterCount u (.up j) +
            if (PTandemStep.up k : PTandemStep p) = .up j then 1 else 0)) =
          (∑ j : Fin (p + 1), j.1 * letterCount u (.up j)) + k.1 := by
        have hterm : ∀ j : Fin (p + 1), j.1 *
            (letterCount u (.up j) +
              if (PTandemStep.up k : PTandemStep p) = .up j then 1 else 0) =
            j.1 * letterCount u (.up j) + (if j = k then k.1 else 0) := by
          intro j
          by_cases heq : j = k
          · subst heq; simp only [↓reduceIte]; ring
          · simp [heq, Ne.symm heq]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have h2 : (∑ j : Fin (p + 1), (p - j.1) *
          (letterCount u (.up j) +
            if (PTandemStep.up k : PTandemStep p) = .up j then 1 else 0)) =
          (∑ j : Fin (p + 1), (p - j.1) * letterCount u (.up j)) + (p - k.1) := by
        have hterm : ∀ j : Fin (p + 1), (p - j.1) *
            (letterCount u (.up j) +
              if (PTandemStep.up k : PTandemStep p) = .up j then 1 else 0) =
            (p - j.1) * letterCount u (.up j) + (if j = k then p - k.1 else 0) := by
          intro j
          by_cases heq : j = k
          · subst heq; simp only [↓reduceIte]; ring
          · simp [heq, Ne.symm heq]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      simp only [wordDisp_cons, PTandemStep.toVec_up, letterCount_cons, reduceCtorEq, ↓reduceIte,
        add_zero]
      rw [h1, h2]
      have hk : k.1 ≤ p := Nat.le_of_lt_succ k.isLt
      constructor <;> omega

/-- Weighted-count characterization of `IsPTandemWord`:
$\sum_{j=0}^p (p - j)|w'|_{(-j, p-j)} \ge |w'|_{(1,-1)} \ge \sum_{j=0}^p j|w'|_{(-j, p-j)}$
for every prefix `w' <+: w`. -/
theorem isPTandemWord_iff_weighted_count {p : ℕ} (w : List (PTandemStep p)) :
    IsPTandemWord w ↔
      ∀ w', w' <+: w →
        (∑ j : Fin (p + 1), j.1 * letterCount w' (.up j)) ≤ letterCount w' .southEast ∧
        letterCount w' .southEast ≤ ∑ j : Fin (p + 1), (p - j.1) * letterCount w' (.up j) := by
  simp only [isPTandemWord_iff]
  constructor
  · intro h w' hw'
    have ⟨hx, hy⟩ := h w' hw'
    have ⟨dx, dy⟩ := wordDisp_pTandem_eq_weighted_count w'
    omega
  · intro h w' hw'
    have ⟨h1, h2⟩ := h w' hw'
    have ⟨dx, dy⟩ := wordDisp_pTandem_eq_weighted_count w'
    exact ⟨by omega, by omega⟩

end Characterizations

end Papers.arxiv_1810_04117

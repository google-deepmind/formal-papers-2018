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

public import Papers.arxiv_1810_04117.ThreeStep

/-!
# The Six-Step Model, Symmetries, and $2^n$-to-$1$ Enumeration (`arXiv:1810.04117`, Section 4)

Formalizes Section 4 of Frédéric Chyzak and Karen Yeats,
*Bijections Between Łukasiewicz Walks and Generalized Tandem Walks* (`arXiv:1810.04117`):
the doubled 6-step transitions `phiSymStep` and `psiSymStep` (Figure 13), conjugation symmetries,
local and global reversibility, the parameter variation table (Figure 14), LR/RL telescoping
invariants, the bijection $\mathcal{M}^{\mathrm{bicol}}(n) \simeq \mathcal{Q}^{\mathrm{sym}}(n)$,
the $2^n$-factor explanation (Theorem 8), and the colour-preservation and restriction properties.

## Main declarations

- **Transitions, conjugation symmetries, and reversibility (Figure 13)**:
  - `SymTransitionTag`, `phiSymStepTag`, `psiSymStepTag`
  - `phiSymStep`, `psiSymStep`, `phiSymRunFrom`, `phiSym`, `psiSymRunTo`, `psiSym`
  - `phiSymStep_solid`, `phiSymStep_striped`, `phiSymStep_swap_colour`,
    `psiSymStep_ofTandemStep`, `psiSymStep_reflect_ofTandemStep`, `psiSymStep_reflect`
  - `phiSymStep_eq_none_iff`, `psiSymStep_phiSymStep`, `phiSymStep_psiSymStep`, `phiSymStepEquiv`
  - `psiSymRunTo_phiSymRunFrom`, `phiSymRunFrom_psiSymRunTo`,
    `psiSym_phiSym_eq_of_end_eq`, `phiSym_psiSym_eq_of_end_eq`
- **Variation table (Figure 14) and telescoping invariants**:
  - `SymTransitionInstance`, `symDeltaXBar`, `symDeltaYBar`, `symDeltaZ`, `symDeltaH`,
    `symDeltaV`, `symDeltaK`, `symDeltaKBar`, `symDeltaRBar`, `symDeltaSBar`
  - `prop_sym_inequalities`, `phiSymRunFrom_invariants`, `phiSymRunFrom_of_isBicolMotzkinWord`,
    `psiSymRunTo_of_isSymTandemWord`, `phiSymRunFrom_eq_some_zero_iff`,
    `psiSymRunTo_snd_eq_zero_iff`
- **Enumeration (Theorem 8), forget-colour map, and restrictions**:
  - `bicolMotzkinEquivSymTandem`, `symTandemEquivTandemProdPowerset`, `card_symTandemWord`,
    `card_symTandemWord_eq_two_pow_mul_motzkin`
  - `forgetColourBicolWord`, `symToTandemForget`, `card_fiber_symToTandemForget`
  - `psiSym_map_colour`, `psiSym_map_ofTandemStep`, `symToTandemForget_ofTandemStep`,
    `psiSym_map_reflect_ofTandemStep`, `symToTandemForget_reflect_ofTandemStep`

## Source correspondence

- `sixsteps.tex`, Section 4 (lines 2289–2406).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

open scoped Papers.arxiv_1810_04117

/-! ### Section 4 (Figure 13): Six-step transitions and maps -/

/-- Tags for the twelve forward transitions `(U1)`–`(DE)` and `(U1')`–`(DE')` of
Figure 13. -/
inductive SymTransitionTag : Type
  | u1 | u1' | l2 | l2' | l1 | l1' | d3 | d3' | d2 | d2' | de | de'
  deriving DecidableEq, Repr

/-- Transition tag applied by the forward 6-step rule at `(b, h, v)`. -/
def phiSymStepTag (b : BicolMotzkinStep) (h v : ℕ) : SymTransitionTag :=
  match b.colour with
  | .solid =>
    match b.step, h, v with
    | .up, _, _ => .u1
    | .level, _, 0 => .l1
    | .level, _, _ + 1 => .l2
    | .down, 0, 0 => .de
    | .down, 0, _ + 1 => .d2
    | .down, _ + 1, _ => .d3
  | .striped =>
    match b.step, v, h with
    | .up, _, _ => .u1'
    | .level, _, 0 => .l1'
    | .level, _, _ + 1 => .l2'
    | .down, 0, 0 => .de'
    | .down, 0, _ + 1 => .d2'
    | .down, _ + 1, _ => .d3'

theorem phiSymStepTag_def (b : BicolMotzkinStep) (h v : ℕ) :
    phiSymStepTag b h v = match b.colour with
      | .solid => match b.step, h, v with
        | .up, _, _ => .u1 | .level, _, 0 => .l1 | .level, _, _ + 1 => .l2
        | .down, 0, 0 => .de | .down, 0, _ + 1 => .d2 | .down, _ + 1, _ => .d3
      | .striped => match b.step, v, h with
        | .up, _, _ => .u1' | .level, _, 0 => .l1' | .level, _, _ + 1 => .l2'
        | .down, 0, 0 => .de' | .down, 0, _ + 1 => .d2' | .down, _ + 1, _ => .d3' := rfl

/-- Transition tag applied by the backward 6-step rule at `(a, h, v)`. -/
def psiSymStepTag (a : SymTandemStep) (h v : ℕ) : SymTransitionTag :=
  match a, h, v with
  | .north, _, 0 => .l1
  | .north, _, _ + 1 => .u1
  | .southEast, 0, _ => .d2
  | .southEast, _ + 1, _ => .l2
  | .west, _, _ => .d3
  | .east, 0, _ => .l1'
  | .east, _ + 1, _ => .u1'
  | .northWest, _, 0 => .d2'
  | .northWest, _, _ + 1 => .l2'
  | .south, _, _ => .d3'

theorem psiSymStepTag_def (a : SymTandemStep) (h v : ℕ) :
    psiSymStepTag a h v = match a, h, v with
      | .north, _, 0 => .l1 | .north, _, _ + 1 => .u1
      | .southEast, 0, _ => .d2 | .southEast, _ + 1, _ => .l2 | .west, _, _ => .d3
      | .east, 0, _ => .l1' | .east, _ + 1, _ => .u1'
      | .northWest, _, 0 => .d2' | .northWest, _, _ + 1 => .l2' | .south, _, _ => .d3' := rfl

/-- Forward step of the 6-step model (Figure 13), returning `some (hR, vR, aBar)`
or `none` on `(DE)` / `(DE')`. -/
def phiSymStep (b : BicolMotzkinStep) (h v : ℕ) : Option (ℕ × ℕ × SymTandemStep) :=
  match b.colour with
  | .solid =>
    match b.step, h, v with
    | .up, h, v => some (h, v + 1, .north)
    | .level, h, 0 => some (h, 0, .north)
    | .level, h, v + 1 => some (h + 1, v, .southEast)
    | .down, 0, 0 => none
    | .down, 0, v + 1 => some (0, v, .southEast)
    | .down, h + 1, v => some (h, v, .west)
  | .striped =>
    match b.step, v, h with
    | .up, v, h => some (h + 1, v, .east)
    | .level, v, 0 => some (0, v, .east)
    | .level, v, h + 1 => some (h, v + 1, .northWest)
    | .down, 0, 0 => none
    | .down, 0, h + 1 => some (h, 0, .northWest)
    | .down, v + 1, h => some (h, v, .south)

theorem phiSymStep_def (b : BicolMotzkinStep) (h v : ℕ) :
    phiSymStep b h v = match b.colour with
      | .solid => match b.step, h, v with
        | .up, h, v => some (h, v + 1, .north) | .level, h, 0 => some (h, 0, .north)
        | .level, h, v + 1 => some (h + 1, v, .southEast) | .down, 0, 0 => none
        | .down, 0, v + 1 => some (0, v, .southEast) | .down, h + 1, v => some (h, v, .west)
      | .striped => match b.step, v, h with
        | .up, v, h => some (h + 1, v, .east) | .level, v, 0 => some (0, v, .east)
        | .level, v, h + 1 => some (h, v + 1, .northWest) | .down, 0, 0 => none
        | .down, 0, h + 1 => some (h, 0, .northWest) | .down, v + 1, h => some (h, v, .south) :=
  rfl

@[simp, grind =] theorem phiSymStep_up_solid (h v : ℕ) :
    phiSymStep ⟨.up, .solid⟩ h v = some (h, v + 1, .north) := rfl
@[simp, grind =] theorem phiSymStep_level_solid_zero (h : ℕ) :
    phiSymStep ⟨.level, .solid⟩ h 0 = some (h, 0, .north) := rfl
@[simp, grind =] theorem phiSymStep_level_solid_succ (h v : ℕ) :
    phiSymStep ⟨.level, .solid⟩ h (v + 1) = some (h + 1, v, .southEast) := rfl
@[simp, grind =] theorem phiSymStep_down_solid_zero_zero :
    phiSymStep ⟨.down, .solid⟩ 0 0 = none := rfl
@[simp, grind =] theorem phiSymStep_down_solid_zero_succ (v : ℕ) :
    phiSymStep ⟨.down, .solid⟩ 0 (v + 1) = some (0, v, .southEast) := rfl
@[simp, grind =] theorem phiSymStep_down_solid_succ (h v : ℕ) :
    phiSymStep ⟨.down, .solid⟩ (h + 1) v = some (h, v, .west) := rfl
@[simp, grind =] theorem phiSymStep_up_striped (h v : ℕ) :
    phiSymStep ⟨.up, .striped⟩ h v = some (h + 1, v, .east) := rfl
@[simp, grind =] theorem phiSymStep_level_striped_zero (v : ℕ) :
    phiSymStep ⟨.level, .striped⟩ 0 v = some (0, v, .east) := rfl
@[simp, grind =] theorem phiSymStep_level_striped_succ (h v : ℕ) :
    phiSymStep ⟨.level, .striped⟩ (h + 1) v = some (h, v + 1, .northWest) := rfl
@[simp, grind =] theorem phiSymStep_down_striped_zero_zero :
    phiSymStep ⟨.down, .striped⟩ 0 0 = none := rfl
@[simp, grind =] theorem phiSymStep_down_striped_succ_zero (h : ℕ) :
    phiSymStep ⟨.down, .striped⟩ (h + 1) 0 = some (h, 0, .northWest) := rfl
@[simp, grind =] theorem phiSymStep_down_striped_succ (h v : ℕ) :
    phiSymStep ⟨.down, .striped⟩ h (v + 1) = some (h, v, .south) := rfl

/-- Backward step of the 6-step model (Figure 13 reversed), returning `(b, hL, vL)`. -/
def psiSymStep (a : SymTandemStep) (h v : ℕ) : BicolMotzkinStep × ℕ × ℕ :=
  match a, h, v with
  | .north, h, 0 => (⟨.level, .solid⟩, h, 0)
  | .north, h, v + 1 => (⟨.up, .solid⟩, h, v)
  | .southEast, 0, v => (⟨.down, .solid⟩, 0, v + 1)
  | .southEast, h + 1, v => (⟨.level, .solid⟩, h, v + 1)
  | .west, h, v => (⟨.down, .solid⟩, h + 1, v)
  | .east, 0, v => (⟨.level, .striped⟩, 0, v)
  | .east, h + 1, v => (⟨.up, .striped⟩, h, v)
  | .northWest, h, 0 => (⟨.down, .striped⟩, h + 1, 0)
  | .northWest, h, v + 1 => (⟨.level, .striped⟩, h + 1, v)
  | .south, h, v => (⟨.down, .striped⟩, h, v + 1)

theorem psiSymStep_def (a : SymTandemStep) (h v : ℕ) :
    psiSymStep a h v = match a, h, v with
      | .north, h, 0 => (⟨.level, .solid⟩, h, 0)
      | .north, h, v + 1 => (⟨.up, .solid⟩, h, v)
      | .southEast, 0, v => (⟨.down, .solid⟩, 0, v + 1)
      | .southEast, h + 1, v => (⟨.level, .solid⟩, h, v + 1)
      | .west, h, v => (⟨.down, .solid⟩, h + 1, v)
      | .east, 0, v => (⟨.level, .striped⟩, 0, v)
      | .east, h + 1, v => (⟨.up, .striped⟩, h, v)
      | .northWest, h, 0 => (⟨.down, .striped⟩, h + 1, 0)
      | .northWest, h, v + 1 => (⟨.level, .striped⟩, h + 1, v)
      | .south, h, v => (⟨.down, .striped⟩, h, v + 1) := rfl

@[simp, grind =] theorem psiSymStep_north_zero (h : ℕ) :
    psiSymStep .north h 0 = (⟨.level, .solid⟩, h, 0) := rfl
@[simp, grind =] theorem psiSymStep_north_succ (h v : ℕ) :
    psiSymStep .north h (v + 1) = (⟨.up, .solid⟩, h, v) := rfl
@[simp, grind =] theorem psiSymStep_southEast_zero (v : ℕ) :
    psiSymStep .southEast 0 v = (⟨.down, .solid⟩, 0, v + 1) := rfl
@[simp, grind =] theorem psiSymStep_southEast_succ (h v : ℕ) :
    psiSymStep .southEast (h + 1) v = (⟨.level, .solid⟩, h, v + 1) := rfl
@[simp, grind =] theorem psiSymStep_west (h v : ℕ) :
    psiSymStep .west h v = (⟨.down, .solid⟩, h + 1, v) := rfl
@[simp, grind =] theorem psiSymStep_east_zero (v : ℕ) :
    psiSymStep .east 0 v = (⟨.level, .striped⟩, 0, v) := rfl
@[simp, grind =] theorem psiSymStep_east_succ (h v : ℕ) :
    psiSymStep .east (h + 1) v = (⟨.up, .striped⟩, h, v) := rfl
@[simp, grind =] theorem psiSymStep_northWest_zero (h : ℕ) :
    psiSymStep .northWest h 0 = (⟨.down, .striped⟩, h + 1, 0) := rfl
@[simp, grind =] theorem psiSymStep_northWest_succ (h v : ℕ) :
    psiSymStep .northWest h (v + 1) = (⟨.level, .striped⟩, h + 1, v) := rfl
@[simp, grind =] theorem psiSymStep_south (h v : ℕ) :
    psiSymStep .south h v = (⟨.down, .striped⟩, h, v + 1) := rfl

/-- Forward run of `phiSymStep` from counter `(h, v)`. -/
def phiSymRunFrom :
    List BicolMotzkinStep → ℕ → ℕ → Option (List SymTandemStep × ℕ × ℕ)
  | [], h, v => some ([], h, v)
  | b :: w, h, v =>
    (phiSymStep b h v).bind fun x =>
      (phiSymRunFrom w x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2)

theorem phiSymRunFrom_def (w : List BicolMotzkinStep) (h v : ℕ) :
    phiSymRunFrom w h v =
      match w with
      | [] => some ([], h, v)
      | b :: w' =>
        (phiSymStep b h v).bind fun x =>
          (phiSymRunFrom w' x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2) := by
  cases w <;> rfl

@[simp, grind =] theorem phiSymRunFrom_nil (h v : ℕ) :
    phiSymRunFrom [] h v = some ([], h, v) := rfl

@[simp, grind =] theorem phiSymRunFrom_cons (b : BicolMotzkinStep)
    (w : List BicolMotzkinStep) (h v : ℕ) :
    phiSymRunFrom (b :: w) h v =
      (phiSymStep b h v).bind fun x =>
        (phiSymRunFrom w x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2) := rfl

/-- Partial map $\Phi_{1,\mathrm{sym}} : \Sigma_{1,\mathrm{bicol}}^\ast \rightharpoonup
S_{1,\mathrm{sym}}^\ast$ starting from counter `(0, 0)`. -/
def phiSym (w : List BicolMotzkinStep) : Option (List SymTandemStep) :=
  (phiSymRunFrom w 0 0).map Prod.fst

theorem phiSym_def (w : List BicolMotzkinStep) :
    phiSym w = (phiSymRunFrom w 0 0).map Prod.fst := rfl

@[simp, grind =] theorem phiSym_nil : phiSym [] = some [] := rfl

theorem phiSym_eq_some_of_phiSymRunFrom {w : List BicolMotzkinStep}
    {wBar : List SymTandemStep} {h v : ℕ}
    (hr : phiSymRunFrom w 0 0 = some (wBar, h, v)) : phiSym w = some wBar := by
  simp [phiSym_def, hr]

/-- Backward run of `psiSymStep` ending at `(h, v)`. -/
def psiSymRunTo : List SymTandemStep → ℕ → ℕ → List BicolMotzkinStep × ℕ × ℕ
  | [], h, v => ([], h, v)
  | a :: wBar, h, v =>
    let r := psiSymRunTo wBar h v
    let step := psiSymStep a r.2.1 r.2.2
    (step.1 :: r.1, step.2.1, step.2.2)

theorem psiSymRunTo_def (wBar : List SymTandemStep) (h v : ℕ) :
    psiSymRunTo wBar h v =
      match wBar with
      | [] => ([], h, v)
      | a :: wBar' =>
        let r := psiSymRunTo wBar' h v
        let step := psiSymStep a r.2.1 r.2.2
        (step.1 :: r.1, step.2.1, step.2.2) := by
  cases wBar <;> rfl

@[simp, grind =] theorem psiSymRunTo_nil (h v : ℕ) :
    psiSymRunTo [] h v = ([], h, v) := rfl

@[simp, grind =] theorem psiSymRunTo_cons (a : SymTandemStep)
    (wBar : List SymTandemStep) (h v : ℕ) :
    psiSymRunTo (a :: wBar) h v =
      let r := psiSymRunTo wBar h v
      let step := psiSymStep a r.2.1 r.2.2
      (step.1 :: r.1, step.2.1, step.2.2) := rfl

@[simp, grind =] theorem psiSymRunTo_length (wBar : List SymTandemStep) (h v : ℕ) :
    (psiSymRunTo wBar h v).1.length = wBar.length := by
  induction wBar with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Total map $\Psi_{1,\mathrm{sym}} : S_{1,\mathrm{sym}}^\ast \to
\Sigma_{1,\mathrm{bicol}}^\ast$ ending at counter `(0, 0)`. -/
def psiSym (wBar : List SymTandemStep) : List BicolMotzkinStep :=
  (psiSymRunTo wBar 0 0).1

theorem psiSym_def (wBar : List SymTandemStep) :
    psiSym wBar = (psiSymRunTo wBar 0 0).1 := rfl

@[simp, grind =] theorem psiSym_nil : psiSym [] = [] := rfl

@[simp, grind =] theorem psiSym_length (wBar : List SymTandemStep) :
    (psiSym wBar).length = wBar.length :=
  psiSymRunTo_length wBar 0 0

/-! ### Conjugation symmetries with the 3-step maps -/

/-- Solid forward steps agree with `phi1Step` embedded via `SymTandemStep.ofTandemStep`. -/
theorem phiSymStep_solid (m : MotzkinStep) (h v : ℕ) :
    phiSymStep ⟨m, .solid⟩ h v =
      (phi1Step m h v).map fun x => (x.1, x.2.1, SymTandemStep.ofTandemStep x.2.2) := by
  cases m with
  | up => simp
  | level => cases v <;> simp
  | down => cases h <;> cases v <;> simp

/-- Striped forward steps conjugate `phi1Step` by swapping `(h, v)` and reflecting the
output step across `y = x`. -/
theorem phiSymStep_striped (m : MotzkinStep) (h v : ℕ) :
    phiSymStep ⟨m, .striped⟩ h v =
      (phi1Step m v h).map
        fun x => (x.2.1, x.1, (SymTandemStep.ofTandemStep x.2.2).reflect) := by
  cases m with
  | up => simp
  | level => cases h <;> simp
  | down => cases v <;> cases h <;> simp

/-- Swapping `solid ↔ striped` in `phiSymStep` conjugates counters `h ↔ v` and reflects
the output step across `y = x`. -/
theorem phiSymStep_swap_colour (b : BicolMotzkinStep) (h v : ℕ) :
    phiSymStep ⟨b.step, b.colour.swap⟩ h v =
      (phiSymStep b v h).map fun x => (x.2.1, x.1, x.2.2.reflect) := by
  rcases b with ⟨m, c⟩
  cases c with
  | solid =>
    simp only [StepColour.swap_solid, phiSymStep_striped, phiSymStep_solid, Option.map_map]
    rfl
  | striped =>
    simp only [StepColour.swap_striped, phiSymStep_solid, phiSymStep_striped, Option.map_map]
    cases phi1Step m h v <;> simp

/-- Backward steps on `S₁` agree with `psi1Step` coloured `solid`. -/
theorem psiSymStep_ofTandemStep (a : TandemStep) (h v : ℕ) :
    psiSymStep (SymTandemStep.ofTandemStep a) h v =
      let r := psi1Step a h v
      (⟨r.1, .solid⟩, r.2.1, r.2.2) := by
  cases a with
  | north => cases v <;> simp
  | southEast => cases h <;> simp
  | west => simp

/-- Backward steps on reflected `S₁` conjugate `psi1Step` by swapping `(h, v)` and colouring
`striped`. -/
theorem psiSymStep_reflect_ofTandemStep (a : TandemStep) (h v : ℕ) :
    psiSymStep (SymTandemStep.ofTandemStep a).reflect h v =
      let r := psi1Step a v h
      (⟨r.1, .striped⟩, r.2.2, r.2.1) := by
  cases a with
  | north => cases h <;> simp
  | southEast => cases v <;> simp
  | west => simp

/-- Reflecting the input step of `psiSymStep` swaps `solid ↔ striped` and `(h, v)`. -/
theorem psiSymStep_reflect (a : SymTandemStep) (h v : ℕ) :
    psiSymStep a.reflect h v =
      let r := psiSymStep a v h
      (⟨r.1.step, r.1.colour.swap⟩, r.2.2, r.2.1) := by
  cases a with
  | north => cases h <;> simp
  | east => cases v <;> simp
  | west => simp
  | south => simp
  | southEast => cases v <;> simp
  | northWest => cases h <;> simp

/-! ### Local reversibility and global round-trips -/

/-- `phiSymStep b h v` fails with `none` (rule `(DE)` or `(DE')`) iff
`b.step = .down ∧ h = 0 ∧ v = 0`. -/
theorem phiSymStep_eq_none_iff (b : BicolMotzkinStep) (h v : ℕ) :
    phiSymStep b h v = none ↔ b.step = .down ∧ h = 0 ∧ v = 0 := by
  rcases b with ⟨m, c⟩
  cases c with
  | solid =>
    cases m with
    | up => simp
    | level => cases v <;> simp
    | down => cases h <;> cases v <;> simp
  | striped =>
    cases m with
    | up => simp
    | level => cases h <;> simp
    | down => cases v <;> cases h <;> simp

/-- Local reversibility: `psiSymStep` is the exact left inverse of `phiSymStep`. -/
theorem psiSymStep_phiSymStep (b : BicolMotzkinStep) (h v : ℕ) {h' v' : ℕ}
    {a : SymTandemStep} (hs : phiSymStep b h v = some (h', v', a)) :
    psiSymStep a h' v' = (b, h, v) := by
  rcases b with ⟨m, c⟩
  cases c with
  | solid =>
    rw [phiSymStep_solid] at hs
    cases h1 : phi1Step m h v with
    | none => rw [h1] at hs; simp at hs
    | some x =>
      rcases x with ⟨h₁, v₁, t⟩
      rw [h1] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      rw [psiSymStep_ofTandemStep, psi1Step_phi1Step m h v h1]
  | striped =>
    rw [phiSymStep_striped] at hs
    cases h1 : phi1Step m v h with
    | none => rw [h1] at hs; simp at hs
    | some x =>
      rcases x with ⟨h₁, v₁, t⟩
      rw [h1] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      rw [psiSymStep_reflect_ofTandemStep, psi1Step_phi1Step m v h h1]

/-- Local reversibility: `phiSymStep` is the exact left inverse of `psiSymStep`. -/
theorem phiSymStep_psiSymStep (a : SymTandemStep) (h v : ℕ) :
    phiSymStep (psiSymStep a h v).1 (psiSymStep a h v).2.1 (psiSymStep a h v).2.2 =
      some (h, v, a) := by
  cases a with
  | north => cases v <;> simp
  | southEast => cases h <;> simp
  | west => simp
  | east => cases h <;> simp
  | northWest => cases v <;> simp
  | south => simp

/-- Explicit local partition bijection
$(\Sigma_{1,\mathrm{bicol}} \times \mathbb{N} \times \mathbb{N}) \setminus
\{((-1,\mathrm{solid}), 0, 0), ((-1,\mathrm{striped}), 0, 0)\} \simeq
\mathbb{N} \times \mathbb{N} \times S_{1,\mathrm{sym}}$ induced by Figure 13. -/
def phiSymStepEquiv :
    { x : BicolMotzkinStep × ℕ × ℕ // x.1.step ≠ .down ∨ x.2.1 ≠ 0 ∨ x.2.2 ≠ 0 } ≃
      ℕ × ℕ × SymTandemStep where
  toFun x :=
    match h : phiSymStep x.1.1 x.1.2.1 x.1.2.2 with
    | some y => y
    | none =>
      False.elim (by
        have hnone := (phiSymStep_eq_none_iff x.1.1 x.1.2.1 x.1.2.2).mp h
        rcases x.2 with hm | hh | hv
        · exact hm hnone.1
        · exact hh hnone.2.1
        · exact hv hnone.2.2)
  invFun y :=
    let res := psiSymStep y.2.2 y.1 y.2.1
    ⟨(res.1, res.2.1, res.2.2), by
      by_contra hbad
      have h1 : res.1.step = .down := by
        by_contra hne; exact hbad (Or.inl hne)
      have h2 : res.2.1 = 0 := by
        by_contra hne; exact hbad (Or.inr (Or.inl hne))
      have h3 : res.2.2 = 0 := by
        by_contra hne; exact hbad (Or.inr (Or.inr hne))
      have hnone : phiSymStep res.1 res.2.1 res.2.2 = none :=
        (phiSymStep_eq_none_iff res.1 res.2.1 res.2.2).mpr ⟨h1, h2, h3⟩
      have hlr := phiSymStep_psiSymStep y.2.2 y.1 y.2.1
      change phiSymStep res.1 res.2.1 res.2.2 = some y at hlr
      rw [hnone] at hlr
      cases hlr⟩
  left_inv x := by
    ext1
    dsimp only
    split
    · next y hy => exact psiSymStep_phiSymStep x.1.1 x.1.2.1 x.1.2.2 hy
    · next hnone =>
      exfalso
      have h' := (phiSymStep_eq_none_iff x.1.1 x.1.2.1 x.1.2.2).mp hnone
      rcases x.2 with hm | hh | hv
      · exact hm h'.1
      · exact hh h'.2.1
      · exact hv h'.2.2
  right_inv y := by
    dsimp only
    split
    · next z hz =>
      rw [phiSymStep_psiSymStep y.2.2 y.1 y.2.1] at hz
      exact Option.some.inj hz.symm
    · next hnone =>
      rw [phiSymStep_psiSymStep y.2.2 y.1 y.2.1] at hnone
      cases hnone

@[simp] theorem phiSymStepEquiv_symm_apply_val (y : ℕ × ℕ × SymTandemStep) :
    (phiSymStepEquiv.symm y).1 = psiSymStep y.2.2 y.1 y.2.1 := rfl

theorem phiSymRunFrom_length (w : List BicolMotzkinStep) (h₀ v₀ : ℕ)
    {wBar : List SymTandemStep} {hₙ vₙ : ℕ}
    (h : phiSymRunFrom w h₀ v₀ = some (wBar, hₙ, vₙ)) : wBar.length = w.length := by
  induction w generalizing h₀ v₀ wBar with
  | nil =>
    simp only [phiSymRunFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    rfl
  | cons b w ih =>
    rw [phiSymRunFrom_cons] at h
    cases h1 : phiSymStep b h₀ v₀ with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rcases s1 with ⟨h₁, v₁, a⟩
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : phiSymRunFrom w h₁ v₁ with
      | none => rw [h2] at h; simp at h
      | some s2 =>
        rcases s2 with ⟨wBar', h₂, v₂⟩
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp [ih h₁ v₁ h2]

theorem phiSymRunFrom_append (w₁ w₂ : List BicolMotzkinStep) (h₀ v₀ : ℕ) :
    phiSymRunFrom (w₁ ++ w₂) h₀ v₀ =
      (phiSymRunFrom w₁ h₀ v₀).bind fun x =>
        (phiSymRunFrom w₂ x.2.1 x.2.2).map fun r => (x.1 ++ r.1, r.2.1, r.2.2) := by
  induction w₁ generalizing h₀ v₀ with
  | nil => simp
  | cons b w₁ ih =>
    simp only [List.cons_append, phiSymRunFrom_cons]
    cases h1 : phiSymStep b h₀ v₀ with
    | none => simp
    | some s1 =>
      rcases s1 with ⟨h₁, v₁, a⟩
      simp only [Option.bind_some, ih]
      cases h2 : phiSymRunFrom w₁ h₁ v₁ with
      | none => simp
      | some s2 =>
        rcases s2 with ⟨wBar₁, h₂, v₂⟩
        simp only [Option.map_some, Option.bind_some]
        cases phiSymRunFrom w₂ h₂ v₂ <;> simp

theorem psiSymRunTo_append (wBar₁ wBar₂ : List SymTandemStep) (hₙ vₙ : ℕ) :
    psiSymRunTo (wBar₁ ++ wBar₂) hₙ vₙ =
      let r₂ := psiSymRunTo wBar₂ hₙ vₙ
      let r₁ := psiSymRunTo wBar₁ r₂.2.1 r₂.2.2
      (r₁.1 ++ r₂.1, r₁.2.1, r₁.2.2) := by
  induction wBar₁ with
  | nil => simp
  | cons a wBar₁ ih => simp only [List.cons_append, psiSymRunTo_cons, ih]

/-- General state-preserving round-trip for `psiSymRunTo` after `phiSymRunFrom`. -/
theorem psiSymRunTo_phiSymRunFrom (w : List BicolMotzkinStep) {h₀ v₀ : ℕ}
    {wBar : List SymTandemStep} {hₙ vₙ : ℕ}
    (h : phiSymRunFrom w h₀ v₀ = some (wBar, hₙ, vₙ)) :
    psiSymRunTo wBar hₙ vₙ = (w, h₀, v₀) := by
  induction w generalizing h₀ v₀ wBar with
  | nil =>
    simp only [phiSymRunFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | cons b w ih =>
    rw [phiSymRunFrom_cons] at h
    cases h1 : phiSymStep b h₀ v₀ with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rcases s1 with ⟨h₁, v₁, a⟩
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : phiSymRunFrom w h₁ v₁ with
      | none => rw [h2] at h; simp at h
      | some s2 =>
        rcases s2 with ⟨wBar', h₂, v₂⟩
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [psiSymRunTo_cons, ih h2, psiSymStep_phiSymStep b h₀ v₀ h1]

/-- General state-preserving round-trip for `phiSymRunFrom` after `psiSymRunTo`. -/
theorem phiSymRunFrom_psiSymRunTo (wBar : List SymTandemStep) (hₙ vₙ : ℕ) :
    let res := psiSymRunTo wBar hₙ vₙ
    phiSymRunFrom res.1 res.2.1 res.2.2 = some (wBar, hₙ, vₙ) := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih =>
    dsimp only [psiSymRunTo_cons] at ih ⊢
    rw [phiSymRunFrom_cons]
    have hstep :=
      phiSymStep_psiSymStep a (psiSymRunTo wBar hₙ vₙ).2.1 (psiSymRunTo wBar hₙ vₙ).2.2
    rw [hstep]
    simp only [Option.bind_some]
    rw [ih]
    rfl

/-- If `phiSymRunFrom w 0 0 = some (wBar, 0, 0)`, then `psiSym wBar = w`. -/
theorem psiSym_phiSym_eq_of_end_eq (w : List BicolMotzkinStep) {wBar : List SymTandemStep}
    (h : phiSymRunFrom w 0 0 = some (wBar, 0, 0)) : psiSym wBar = w := by
  rw [psiSym_def, psiSymRunTo_phiSymRunFrom w h]

/-- If `(psiSymRunTo wBar 0 0).2 = (0, 0)`, then `phiSym (psiSym wBar) = some wBar`. -/
theorem phiSym_psiSym_eq_of_end_eq (wBar : List SymTandemStep)
    (h : (psiSymRunTo wBar 0 0).2 = (0, 0)) : phiSym (psiSym wBar) = some wBar := by
  have hrun := phiSymRunFrom_psiSymRunTo wBar 0 0
  have h1 : (psiSymRunTo wBar 0 0).2.1 = 0 := congrArg Prod.fst h
  have h2 : (psiSymRunTo wBar 0 0).2.2 = 0 := congrArg Prod.snd h
  change phiSymRunFrom (psiSym wBar) (psiSymRunTo wBar 0 0).2.1 (psiSymRunTo wBar 0 0).2.2 =
    some (wBar, 0, 0) at hrun
  rw [h1, h2] at hrun
  exact phiSym_eq_some_of_phiSymRunFrom hrun

/-! ### Variation table (Figure 14) and the five parameter relations -/

/-- A valid 6-step transition instance `(b, hL, vL) ↦ (hR, vR, aBar)` from Figure 13
(excluding `(DE)` and `(DE')`). -/
@[ext]
structure SymTransitionInstance : Type where
  /-- Input bicoloured Motzkin step `b ∈ Σ_{1,bicol}`. -/
  b : BicolMotzkinStep
  /-- Left `h`-counter `h_L ∈ ℕ`. -/
  hL : ℕ
  /-- Left `v`-counter `v_L ∈ ℕ`. -/
  vL : ℕ
  /-- Right `h`-counter `h_R ∈ ℕ`. -/
  hR : ℕ
  /-- Right `v`-counter `v_R ∈ ℕ`. -/
  vR : ℕ
  /-- Output 6-step tandem step `aBar ∈ S_{1,sym}`. -/
  aBar : SymTandemStep
  /-- Witness that `phiSymStep b hL vL = some (hR, vR, aBar)`. -/
  step_eq : phiSymStep b hL vL = some (hR, vR, aBar)

namespace SymTransitionInstance

/-- Transition tag (`(U1)`–`(D2)` or `(U1')`–`(D2')`) of a valid `SymTransitionInstance`. -/
def tag (tau : SymTransitionInstance) : SymTransitionTag :=
  phiSymStepTag tau.b tau.hL tau.vL

theorem tag_def (tau : SymTransitionInstance) :
    tau.tag = phiSymStepTag tau.b tau.hL tau.vL := rfl

end SymTransitionInstance

/-- Variation $\Delta \bar x$ of the $x$-coordinate across `tau` (Figure 14). -/
def symDeltaXBar (tau : SymTransitionInstance) : ℤ := tau.aBar.toVec.1

/-- Variation $\Delta \bar y$ of the $y$-coordinate across `tau` (Figure 14). -/
def symDeltaYBar (tau : SymTransitionInstance) : ℤ := tau.aBar.toVec.2

/-- Variation $\Delta z$ of the bicoloured Motzkin height across `tau`
(Figure 14). -/
def symDeltaZ (tau : SymTransitionInstance) : ℤ := tau.b.toInt

/-- Variation $\Delta h = h_R - h_L$ of counter `h` across `tau` (Figure 14). -/
def symDeltaH (tau : SymTransitionInstance) : ℤ := (tau.hR : ℤ) - (tau.hL : ℤ)

/-- Variation $\Delta v = v_R - v_L$ of counter `v` across `tau` (Figure 14). -/
def symDeltaV (tau : SymTransitionInstance) : ℤ := (tau.vR : ℤ) - (tau.vL : ℤ)

/-- Variation $\Delta k$ (`1` for up/level steps, `-2` for down steps) across `tau`
(Figure 14). -/
def symDeltaK (tau : SymTransitionInstance) : ℤ := if tau.b.step = .down then -2 else 1

/-- Variation $\Delta \bar k = \Delta \bar y - \Delta \bar x$ across `tau`
(Figure 14). -/
def symDeltaKBar (tau : SymTransitionInstance) : ℤ := tau.aBar.toVec.2 - tau.aBar.toVec.1

/-- Variation $\Delta \bar r = \Delta \bar x - \Delta h$ across `tau`
(Figure 14). -/
def symDeltaRBar (tau : SymTransitionInstance) : ℤ := symDeltaXBar tau - symDeltaH tau

/-- Variation $\Delta \bar s = \Delta \bar y - \Delta v$ across `tau`
(Figure 14). -/
def symDeltaSBar (tau : SymTransitionInstance) : ℤ := symDeltaYBar tau - symDeltaV tau

theorem symDeltaXBar_def (tau : SymTransitionInstance) :
    symDeltaXBar tau = tau.aBar.toVec.1 := rfl
theorem symDeltaYBar_def (tau : SymTransitionInstance) :
    symDeltaYBar tau = tau.aBar.toVec.2 := rfl
theorem symDeltaZ_def (tau : SymTransitionInstance) :
    symDeltaZ tau = tau.b.toInt := rfl
theorem symDeltaH_def (tau : SymTransitionInstance) :
    symDeltaH tau = (tau.hR : ℤ) - (tau.hL : ℤ) := rfl
theorem symDeltaV_def (tau : SymTransitionInstance) :
    symDeltaV tau = (tau.vR : ℤ) - (tau.vL : ℤ) := rfl
theorem symDeltaK_def (tau : SymTransitionInstance) :
    symDeltaK tau = if tau.b.step = .down then -2 else 1 := rfl
theorem symDeltaKBar_def (tau : SymTransitionInstance) :
    symDeltaKBar tau = tau.aBar.toVec.2 - tau.aBar.toVec.1 := rfl
theorem symDeltaRBar_def (tau : SymTransitionInstance) :
    symDeltaRBar tau = symDeltaXBar tau - symDeltaH tau := rfl
theorem symDeltaSBar_def (tau : SymTransitionInstance) :
    symDeltaSBar tau = symDeltaYBar tau - symDeltaV tau := rfl

private lemma phiSymStep_cases_aux {b : BicolMotzkinStep} {hL vL hR vR : ℕ} {aBar : SymTandemStep}
    (hs : phiSymStep b hL vL = some (hR, vR, aBar)) :
    (b.toInt = (hR : ℤ) - (hL : ℤ) + ((vR : ℤ) - (vL : ℤ))) ∧
    (aBar.toVec.1 ≥ (hR : ℤ) - (hL : ℤ) ∧
      (aBar.toVec.1 > (hR : ℤ) - (hL : ℤ) → hL = 0)) ∧
    (aBar.toVec.2 ≥ (vR : ℤ) - (vL : ℤ) ∧
      (aBar.toVec.2 > (vR : ℤ) - (vL : ℤ) → vL = 0)) ∧
    (b.colour = .solid →
      (if b.step = .down then (-2 : ℤ) else 1) - (aBar.toVec.2 - aBar.toVec.1) =
        3 * ((hR : ℤ) - (hL : ℤ))) ∧
    (b.colour = .striped →
      (if b.step = .down then (-2 : ℤ) else 1) + (aBar.toVec.2 - aBar.toVec.1) =
        3 * ((vR : ℤ) - (vL : ℤ))) := by
  rcases b with ⟨m, c⟩
  cases c <;> cases m
  · simp only [phiSymStep_up_solid, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩; simp
  · cases vL with
    | zero =>
      simp only [phiSymStep_level_solid_zero, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩; simp
    | succ vL =>
      simp only [phiSymStep_level_solid_succ, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩; simp
  · cases hL with
    | zero =>
      cases vL with
      | zero => simp at hs
      | succ vL =>
        simp only [phiSymStep_down_solid_zero_succ, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩; simp
    | succ hL =>
      simp only [phiSymStep_down_solid_succ, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩; simp
  · simp only [phiSymStep_up_striped, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩; simp
  · cases hL with
    | zero =>
      simp only [phiSymStep_level_striped_zero, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩; simp
    | succ hL =>
      simp only [phiSymStep_level_striped_succ, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩; simp
  · cases vL with
    | zero =>
      cases hL with
      | zero => simp at hs
      | succ hL =>
        simp only [phiSymStep_down_striped_succ_zero, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩; simp
    | succ vL =>
      simp only [phiSymStep_down_striped_succ, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩; simp

/-- **Parameter relations for the 6-step model (Section 4, lines 2379–2385 and
Figure 14)**:
across every valid 6-step transition `tau`,
1. `Δz = Δh + Δv`,
2. `Δx̄ ≥ Δh` and `Δx̄ > Δh → h_L = 0`,
3. `Δȳ ≥ Δv` and `Δȳ > Δv → v_L = 0`,
4. `Δx̄ = Δh + Δr̄` with `Δr̄ ≥ 0`,
5. `Δȳ = Δv + Δs̄` with `Δs̄ ≥ 0`,
together with the exact `Δk` and `Δk̄` formulas (`Δk - Δk̄ = 3 Δh` on `solid` steps and
`Δk + Δk̄ = 3 Δv` on `striped` steps). -/
theorem prop_sym_inequalities (tau : SymTransitionInstance) :
    symDeltaZ tau = symDeltaH tau + symDeltaV tau ∧
    (symDeltaXBar tau ≥ symDeltaH tau ∧ (symDeltaXBar tau > symDeltaH tau → tau.hL = 0)) ∧
    (symDeltaYBar tau ≥ symDeltaV tau ∧ (symDeltaYBar tau > symDeltaV tau → tau.vL = 0)) ∧
    (symDeltaXBar tau = symDeltaH tau + symDeltaRBar tau ∧ symDeltaRBar tau ≥ 0) ∧
    (symDeltaYBar tau = symDeltaV tau + symDeltaSBar tau ∧ symDeltaSBar tau ≥ 0) ∧
    symDeltaK tau = (if tau.b.step = .down then -2 else 1) ∧
    symDeltaKBar tau = symDeltaYBar tau - symDeltaXBar tau ∧
    (tau.b.colour = .solid → symDeltaK tau - symDeltaKBar tau = 3 * symDeltaH tau) ∧
    (tau.b.colour = .striped → symDeltaK tau + symDeltaKBar tau = 3 * symDeltaV tau) := by
  have h := phiSymStep_cases_aux tau.step_eq
  rw [symDeltaZ_def, symDeltaH_def, symDeltaV_def, symDeltaXBar_def, symDeltaYBar_def,
    symDeltaRBar_def, symDeltaSBar_def, symDeltaK_def, symDeltaKBar_def,
    symDeltaXBar_def, symDeltaYBar_def, symDeltaH_def, symDeltaV_def]
  exact ⟨h.1, h.2.1, h.2.2.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    rfl, rfl, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Telescoping LR/RL invariants and counter `(0, 0)` characterizations -/

/-- Telescoping LR invariants along `phiSymRunFrom w h₀ v₀ = some (wBar, hₙ, vₙ)`:
height conservation `wordHeight w + h₀ + v₀ = hₙ + vₙ`, and lower bounds on the 2D tandem
displacements `x̄ + h₀ ≥ hₙ` and `ȳ + v₀ ≥ vₙ`. -/
theorem phiSymRunFrom_invariants (w : List BicolMotzkinStep) (h₀ v₀ : ℕ)
    {wBar : List SymTandemStep} {hₙ vₙ : ℕ}
    (h : phiSymRunFrom w h₀ v₀ = some (wBar, hₙ, vₙ)) :
    wordHeight BicolMotzkinStep.toInt w + (h₀ : ℤ) + (v₀ : ℤ) = (hₙ : ℤ) + (vₙ : ℤ) ∧
    (wordDisp SymTandemStep.toVec wBar).1 + (h₀ : ℤ) ≥ (hₙ : ℤ) ∧
    (wordDisp SymTandemStep.toVec wBar).2 + (v₀ : ℤ) ≥ (vₙ : ℤ) := by
  induction w generalizing h₀ v₀ wBar with
  | nil =>
    simp only [phiSymRunFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; simp
  | cons b w ih =>
    rw [phiSymRunFrom_cons] at h
    cases h1 : phiSymStep b h₀ v₀ with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rcases s1 with ⟨h₁, v₁, aBar⟩
      rw [h1] at h; simp only [Option.bind_some] at h
      cases h2 : phiSymRunFrom w h₁ v₁ with
      | none => rw [h2] at h; simp at h
      | some s2 =>
        rcases s2 with ⟨wBar', h₂, v₂⟩
        rw [h2] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        let tau : SymTransitionInstance := ⟨b, h₀, v₀, h₁, v₁, aBar, h1⟩
        have hineq := prop_sym_inequalities tau
        rw [symDeltaZ_def, symDeltaH_def, symDeltaV_def, symDeltaXBar_def,
          symDeltaYBar_def] at hineq
        dsimp only [tau] at hineq
        have ih' := ih h₁ v₁ h2
        simp only [wordHeight_cons, wordDisp_cons]
        omega

/-- Forward 6-step direction: for any bicoloured Motzkin word `w`, `phiSymRunFrom w 0 0`
terminates at `(0, 0)` and produces a 6-step quarter-plane word `wBar` of the same length. -/
theorem phiSymRunFrom_of_isBicolMotzkinWord {w : List BicolMotzkinStep}
    (hw : IsBicolMotzkinWord w) :
    ∃ wBar, phiSymRunFrom w 0 0 = some (wBar, 0, 0) ∧
      IsSymTandemWord wBar ∧ wBar.length = w.length := by
  have hbm := (isBicolMotzkinWord_iff_wordHeight w).mp hw
  have hpref : ∀ k ≤ w.length,
      ∃ wBarₖ hₖ vₖ, phiSymRunFrom (w.take k) 0 0 = some (wBarₖ, hₖ, vₖ) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], 0, 0, rfl⟩
    | succ k ih =>
      have hk' : k < w.length := hk
      obtain ⟨wBarₖ, hₖ, vₖ, h0⟩ := ih hk'.le
      have hinv := phiSymRunFrom_invariants (w.take k) 0 0 h0
      have hnonneg : 0 ≤ wordHeight BicolMotzkinStep.toInt (w.take (k + 1)) :=
        hbm.2 (w.take (k + 1)) (List.take_prefix (k + 1) w)
      have hwt : w.take (k + 1) = w.take k ++ [w[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
      have hne : phiSymStep w[k] hₖ vₖ ≠ none := by
        intro hnone
        obtain ⟨hstep, rfl, rfl⟩ := (phiSymStep_eq_none_iff w[k] hₖ vₖ).mp hnone
        have hwk : w[k].toInt = -1 := by
          have : w[k] = ⟨.down, w[k].colour⟩ := by ext <;> simp [hstep]
          rw [this]; simp
        rw [hwt, wordHeight_append] at hnonneg
        simp only [wordHeight_cons, wordHeight_nil, add_zero, hwk] at hnonneg
        omega
      cases hs : phiSymStep w[k] hₖ vₖ with
      | none => exact absurd hs hne
      | some s1 =>
        rcases s1 with ⟨h₁, v₁, aBar⟩
        refine ⟨wBarₖ ++ [aBar], h₁, v₁, ?_⟩
        rw [hwt, phiSymRunFrom_append, h0]
        simp [hs]
  obtain ⟨wBar, hₙ, vₙ, hfull⟩ := hpref w.length le_rfl
  rw [List.take_of_length_le le_rfl] at hfull
  have hinv := phiSymRunFrom_invariants w 0 0 hfull
  have hh0 : hₙ = 0 := by omega
  have hv0 : vₙ = 0 := by omega
  subst hh0 hv0
  have hlen : wBar.length = w.length := phiSymRunFrom_length w 0 0 hfull
  have hsym : IsSymTandemWord wBar := by
    refine (isSymTandemWord_iff_wordDisp wBar).mpr fun u hu => ?_
    have huk : u.length ≤ w.length := by have := hu.length_le; omega
    obtain ⟨wBarₖ, hₖ, vₖ, htrk⟩ := hpref u.length huk
    have htake : w = w.take u.length ++ w.drop u.length := (List.take_append_drop u.length w).symm
    have hfull' := hfull
    rw (occs := .pos [1]) [htake] at hfull'
    rw [phiSymRunFrom_append, htrk] at hfull'
    simp only [Option.bind_some] at hfull'
    cases hrest : phiSymRunFrom (w.drop u.length) hₖ vₖ with
    | none => rw [hrest] at hfull'; simp at hfull'
    | some sr =>
      rcases sr with ⟨wBar_suf, hs₁, hs₂⟩
      rw [hrest] at hfull'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfull'
      have hlenk : wBarₖ.length = u.length := by
        rw [phiSymRunFrom_length (w.take u.length) 0 0 htrk, List.length_take_of_le huk]
      have hu_eq : u = wBarₖ := by
        rw [List.prefix_iff_eq_take.mp hu, ← hfull'.1, List.take_left' hlenk]
      rw [hu_eq]
      have hinvk := phiSymRunFrom_invariants (w.take u.length) 0 0 htrk
      exact ⟨by omega, by omega⟩
  exact ⟨wBar, hfull, hsym, hlen⟩

private lemma exists_last_eq_of_antitone_nat {f : ℕ → ℤ} (n : ℕ)
    (hant : ∀ {a b}, a ≤ b → b ≤ n → f b ≤ f a) :
    ∃ j ≤ n, f j = f 0 ∧ (j = n ∨ ∃ j1 ≤ n, j1 = j + 1 ∧ f j1 < f j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl⟩
  | succ n ih =>
    by_cases hfull : f (n + 1) = f 0
    · exact ⟨n + 1, le_rfl, hfull, Or.inl rfl⟩
    · have hle : f (n + 1) ≤ f 0 := hant (Nat.zero_le _) le_rfl
      have hlt_all : f (n + 1) < f 0 := lt_of_le_of_ne hle hfull
      obtain ⟨j, hjle, hjeq, hjmax⟩ := ih (fun {a b} hab hb => hant hab (Nat.le_succ_of_le hb))
      rcases hjmax with rfl | ⟨j1, hj1le, hj1eq, hj1lt⟩
      · exact ⟨j, Nat.le_succ_of_le hjle, hjeq, Or.inr ⟨j + 1, le_rfl, rfl, by omega⟩⟩
      · exact ⟨j, Nat.le_succ_of_le hjle, hjeq, Or.inr ⟨j1, Nat.le_succ_of_le hj1le, hj1eq, hj1lt⟩⟩

private lemma psiSymRunTo_drop_step (wBar : List SymTandemStep) {i : ℕ} (hi : i < wBar.length) :
    let r₁ := psiSymRunTo (wBar.drop (i + 1)) 0 0
    let r₀ := psiSymRunTo (wBar.drop i) 0 0
    let st := psiSymStep wBar[i] r₁.2.1 r₁.2.2
    r₀ = (st.1 :: r₁.1, st.2.1, st.2.2) ∧
      phiSymStep st.1 st.2.1 st.2.2 = some (r₁.2.1, r₁.2.2, wBar[i]) := by
  have hdrop : wBar.drop i = wBar[i] :: wBar.drop (i + 1) := List.drop_eq_getElem_cons hi
  refine ⟨?_, ?_⟩
  · simp only [hdrop, psiSymRunTo_cons]
  · exact phiSymStep_psiSymStep _ _ _

private lemma psiSymRunTo_suffix_height_eq (wBar : List SymTandemStep) :
    ∀ i ≤ wBar.length,
      wordHeight BicolMotzkinStep.toInt (psiSymRunTo (wBar.drop i) 0 0).1 =
        -(((psiSymRunTo (wBar.drop i) 0 0).2.1 : ℤ) +
          ((psiSymRunTo (wBar.drop i) 0 0).2.2 : ℤ)) := by
  intro i hi
  suffices ∀ d ≤ wBar.length,
      wordHeight BicolMotzkinStep.toInt (psiSymRunTo (wBar.drop (wBar.length - d)) 0 0).1 =
        -(((psiSymRunTo (wBar.drop (wBar.length - d)) 0 0).2.1 : ℤ) +
          ((psiSymRunTo (wBar.drop (wBar.length - d)) 0 0).2.2 : ℤ)) by
    have := this (wBar.length - i) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hi] at this
  intro d hd
  induction d with
  | zero => simp [List.drop_of_length_le]
  | succ d ih =>
    have hd' : d ≤ wBar.length := Nat.le_of_succ_le hd
    have hidx : wBar.length - (d + 1) < wBar.length := by omega
    have hsucc : wBar.length - (d + 1) + 1 = wBar.length - d := by omega
    have hst := psiSymRunTo_drop_step wBar hidx
    rw [hsucc] at hst
    let tau : SymTransitionInstance := ⟨_, _, _, _, _, _, hst.2⟩
    have htau := prop_sym_inequalities tau
    rw [symDeltaZ_def, symDeltaH_def, symDeltaV_def] at htau
    dsimp only [tau] at htau
    have hih := ih hd'
    rw [hst.1, wordHeight_cons]
    dsimp only at htau ⊢
    omega

private lemma psiSym_drop_eq_psiSymRunTo (wBar : List SymTandemStep) :
    ∀ k ≤ wBar.length, (psiSym wBar).drop k = (psiSymRunTo (wBar.drop k) 0 0).1 := by
  intro k hk
  rw [psiSym_def]
  have hsplit := psiSymRunTo_append (wBar.take k) (wBar.drop k) 0 0
  rw [List.take_append_drop] at hsplit
  dsimp only at hsplit
  have hlen : (psiSymRunTo (wBar.take k) (psiSymRunTo (wBar.drop k) 0 0).2.1
      (psiSymRunTo (wBar.drop k) 0 0).2.2).1.length = k := by
    rw [psiSymRunTo_length, List.length_take_of_le hk]
  rw [hsplit]
  simp [hlen]

/-- Backward 6-step direction: for any quarter-plane 6-step word `wBar`, `psiSymRunTo wBar 0 0`
terminates at `(0, 0)`, producing a bicoloured Motzkin word `psiSym wBar` of the same length
satisfying `phiSym (psiSym wBar) = some wBar`. -/
theorem psiSymRunTo_of_isSymTandemWord {wBar : List SymTandemStep}
    (hwBar : IsSymTandemWord wBar) :
    (psiSymRunTo wBar 0 0).2 = (0, 0) ∧
      IsBicolMotzkinWord (psiSym wBar) ∧
      (psiSym wBar).length = wBar.length ∧
      phiSym (psiSym wBar) = some wBar := by
  have hsym := (isSymTandemWord_iff_wordDisp wBar).mp hwBar
  let fR : ℕ → ℤ := fun i =>
    (wordDisp SymTandemStep.toVec (wBar.drop i)).1 + ((psiSymRunTo (wBar.drop i) 0 0).2.1 : ℤ)
  let fS : ℕ → ℤ := fun i =>
    (wordDisp SymTandemStep.toVec (wBar.drop i)).2 + ((psiSymRunTo (wBar.drop i) 0 0).2.2 : ℤ)
  have hstep_rs : ∀ i < wBar.length,
      fR (i + 1) ≤ fR i ∧ (fR (i + 1) < fR i → (psiSymRunTo (wBar.drop i) 0 0).2.1 = 0) ∧
      fS (i + 1) ≤ fS i ∧ (fS (i + 1) < fS i → (psiSymRunTo (wBar.drop i) 0 0).2.2 = 0) := by
    intro i hi
    have hst := psiSymRunTo_drop_step wBar hi
    let tau : SymTransitionInstance := ⟨_, _, _, _, _, _, hst.2⟩
    have htau := prop_sym_inequalities tau
    rw [symDeltaXBar_def, symDeltaYBar_def, symDeltaH_def, symDeltaV_def] at htau
    dsimp only [tau] at htau
    have h021 : (psiSymRunTo (wBar.drop i) 0 0).2.1 =
        (psiSymStep wBar[i] (psiSymRunTo (wBar.drop (i + 1)) 0 0).2.1
          (psiSymRunTo (wBar.drop (i + 1)) 0 0).2.2).2.1 := congrArg (fun x => x.2.1) hst.1
    have h022 : (psiSymRunTo (wBar.drop i) 0 0).2.2 =
        (psiSymStep wBar[i] (psiSymRunTo (wBar.drop (i + 1)) 0 0).2.1
          (psiSymRunTo (wBar.drop (i + 1)) 0 0).2.2).2.2 := congrArg (fun x => x.2.2) hst.1
    have hdrop : wBar.drop i = wBar[i] :: wBar.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hfR : fR i - fR (i + 1) =
        wBar[i].toVec.1 - ((psiSymRunTo (wBar.drop (i + 1)) 0 0).2.1 : ℤ) +
          ((psiSymRunTo (wBar.drop i) 0 0).2.1 : ℤ) := by
      dsimp only [fR]; rw [hdrop, wordDisp_cons]; ring
    have hfS : fS i - fS (i + 1) =
        wBar[i].toVec.2 - ((psiSymRunTo (wBar.drop (i + 1)) 0 0).2.2 : ℤ) +
          ((psiSymRunTo (wBar.drop i) 0 0).2.2 : ℤ) := by
      dsimp only [fS]; rw [hdrop, wordDisp_cons]; ring
    rw [h021] at hfR ⊢
    rw [h022] at hfS ⊢
    refine ⟨by omega, fun hlt => htau.2.1.2 (by omega),
      by omega, fun hlt => htau.2.2.1.2 (by omega)⟩
  have hR_ant : ∀ {a b}, a ≤ b → b ≤ wBar.length → fR b ≤ fR a := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hstep_rs m hb).1 (ih (Nat.le_of_lt hb))
  have hS_ant : ∀ {a b}, a ≤ b → b ≤ wBar.length → fS b ≤ fS a := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hstep_rs m hb).2.2.1 (ih (Nat.le_of_lt hb))
  have hdisp_split : ∀ j,
      (wordDisp SymTandemStep.toVec (wBar.take j)).1 +
        (wordDisp SymTandemStep.toVec (wBar.drop j)).1 =
          (wordDisp SymTandemStep.toVec wBar).1 ∧
      (wordDisp SymTandemStep.toVec (wBar.take j)).2 +
        (wordDisp SymTandemStep.toVec (wBar.drop j)).2 =
          (wordDisp SymTandemStep.toVec wBar).2 := by
    intro j
    have happ := wordDisp_append SymTandemStep.toVec (wBar.take j) (wBar.drop j)
    rw [List.take_append_drop] at happ
    exact ⟨(congrArg Prod.fst happ).symm, (congrArg Prod.snd happ).symm⟩
  obtain ⟨jx, hjx_le, hjx_eq, hjx_max⟩ := exists_last_eq_of_antitone_nat wBar.length hR_ant
  have hh_jx : (psiSymRunTo (wBar.drop jx) 0 0).2.1 = 0 := by
    rcases hjx_max with rfl | ⟨j1, hj1_le, rfl, hj1_lt⟩
    · simp [List.drop_of_length_le]
    · exact (hstep_rs jx hj1_le).2.1 hj1_lt
  have hh0 : (psiSymRunTo wBar 0 0).2.1 = 0 := by
    have h0 : fR 0 = (wordDisp SymTandemStep.toVec wBar).1 + ((psiSymRunTo wBar 0 0).2.1 : ℤ) := by
      simp [fR]
    have hj : fR jx = (wordDisp SymTandemStep.toVec (wBar.drop jx)).1 := by
      simp [fR, hh_jx]
    have hsp := (hdisp_split jx).1
    have hpos := (hsym (wBar.take jx) (List.take_prefix jx wBar)).1
    omega
  obtain ⟨jy, hjy_le, hjy_eq, hjy_max⟩ := exists_last_eq_of_antitone_nat wBar.length hS_ant
  have hv_jy : (psiSymRunTo (wBar.drop jy) 0 0).2.2 = 0 := by
    rcases hjy_max with rfl | ⟨j1, hj1_le, rfl, hj1_lt⟩
    · simp [List.drop_of_length_le]
    · exact (hstep_rs jy hj1_le).2.2.2 hj1_lt
  have hv0 : (psiSymRunTo wBar 0 0).2.2 = 0 := by
    have h0 : fS 0 = (wordDisp SymTandemStep.toVec wBar).2 + ((psiSymRunTo wBar 0 0).2.2 : ℤ) := by
      simp [fS]
    have hj : fS jy = (wordDisp SymTandemStep.toVec (wBar.drop jy)).2 := by
      simp [fS, hv_jy]
    have hsp := (hdisp_split jy).2
    have hpos := (hsym (wBar.take jy) (List.take_prefix jy wBar)).2
    omega
  have hend : (psiSymRunTo wBar 0 0).2 = (0, 0) := Prod.ext hh0 hv0
  have hphi : phiSym (psiSym wBar) = some wBar := phiSym_psiSym_eq_of_end_eq wBar hend
  have htot0 : wordHeight BicolMotzkinStep.toInt (psiSym wBar) = 0 := by
    have h0 := psiSymRunTo_suffix_height_eq wBar 0 (Nat.zero_le _)
    rw [List.drop_zero, ← psiSym_def, hh0, hv0] at h0
    simpa using h0
  have hpref : ∀ u, u <+: psiSym wBar → 0 ≤ wordHeight BicolMotzkinStep.toInt u := by
    intro u hu
    have hu_len : u.length ≤ wBar.length := by
      have := hu.length_le; rwa [psiSym_length] at this
    have hsuf := psiSymRunTo_suffix_height_eq wBar u.length hu_len
    rw [← psiSym_drop_eq_psiSymRunTo wBar u.length hu_len] at hsuf
    have happ := wordHeight_append BicolMotzkinStep.toInt
      ((psiSym wBar).take u.length) ((psiSym wBar).drop u.length)
    rw [List.take_append_drop, htot0] at happ
    rw [List.prefix_iff_eq_take.mp hu]
    omega
  exact ⟨hend, (isBicolMotzkinWord_iff_wordHeight _).mpr ⟨htot0, hpref⟩,
    psiSym_length wBar, hphi⟩

/-- Characterization of 6-step forward runs terminating at `(0, 0)`:
`(∃ wBar, phiSymRunFrom w 0 0 = some (wBar, 0, 0))` iff `w` is a bicoloured Motzkin word. -/
theorem phiSymRunFrom_eq_some_zero_iff (w : List BicolMotzkinStep) :
    (∃ wBar, phiSymRunFrom w 0 0 = some (wBar, 0, 0)) ↔ IsBicolMotzkinWord w := by
  constructor
  · rintro ⟨wBar, hrun⟩
    refine (isBicolMotzkinWord_iff_wordHeight w).mpr ⟨?_, fun u hu => ?_⟩
    · have hinv := phiSymRunFrom_invariants w 0 0 hrun
      simpa using hinv.1
    · rcases hu with ⟨suf, rfl⟩
      rw [phiSymRunFrom_append] at hrun
      cases hu1 : phiSymRunFrom u 0 0 with
      | none => rw [hu1] at hrun; simp at hrun
      | some s =>
        rcases s with ⟨wBar', h', v'⟩
        have hinv := phiSymRunFrom_invariants u 0 0 hu1
        omega
  · intro hw
    obtain ⟨wBar, hrun, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord hw
    exact ⟨wBar, hrun⟩

/-- Characterization of 6-step backward runs terminating at `(0, 0)`:
`(psiSymRunTo wBar 0 0).2 = (0, 0)` iff `wBar` is a 6-step quarter-plane word. -/
theorem psiSymRunTo_snd_eq_zero_iff (wBar : List SymTandemStep) :
    (psiSymRunTo wBar 0 0).2 = (0, 0) ↔ IsSymTandemWord wBar := by
  constructor
  · intro hend
    have hrun := phiSymRunFrom_psiSymRunTo wBar 0 0
    have h1 : (psiSymRunTo wBar 0 0).2.1 = 0 := congrArg Prod.fst hend
    have h2 : (psiSymRunTo wBar 0 0).2.2 = 0 := congrArg Prod.snd hend
    change phiSymRunFrom (psiSym wBar) (psiSymRunTo wBar 0 0).2.1
      (psiSymRunTo wBar 0 0).2.2 = some (wBar, 0, 0) at hrun
    rw [h1, h2] at hrun
    have hbm : IsBicolMotzkinWord (psiSym wBar) :=
      (phiSymRunFrom_eq_some_zero_iff (psiSym wBar)).mp ⟨wBar, hrun⟩
    obtain ⟨wBar', hrun', hsym, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord hbm
    rw [hrun] at hrun'
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
    obtain rfl := hrun'.1
    exact hsym
  · intro hwBar
    exact (psiSymRunTo_of_isSymTandemWord hwBar).1

/-! ### Theorem 8, forget-colour map, colour characterization, and restrictions -/

/-- Explicit length-`n` bijection $\mathcal{M}^{\mathrm{bicol}}(n) \simeq
\mathcal{Q}^{\mathrm{sym}}(n)$ realized by `phiSym` and `psiSym` (Theorem 8). -/
def bicolMotzkinEquivSymTandem (n : ℕ) :
    { w : List BicolMotzkinStep // w.length = n ∧ IsBicolMotzkinWord w } ≃
      { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar } where
  toFun w :=
    ⟨(phiSym w.1).get (by
      obtain ⟨wBar, hrun, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord w.2.2
      have hphi : phiSym w.1 = some wBar := phiSym_eq_some_of_phiSymRunFrom hrun
      simp [hphi]),
     by
      obtain ⟨wBar, hrun, hsym, hlen⟩ := phiSymRunFrom_of_isBicolMotzkinWord w.2.2
      have hphi : phiSym w.1 = some wBar := phiSym_eq_some_of_phiSymRunFrom hrun
      simp [hphi, hlen, w.2.1, hsym]⟩
  invFun wBar :=
    ⟨psiSym wBar.1,
     by
      obtain ⟨_, hbm, hlen, _⟩ := psiSymRunTo_of_isSymTandemWord wBar.2.2
      exact ⟨hlen.trans wBar.2.1, hbm⟩⟩
  left_inv w := by
    ext1
    obtain ⟨wBar, hrun, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord w.2.2
    have hphi : phiSym w.1 = some wBar := phiSym_eq_some_of_phiSymRunFrom hrun
    simp only [hphi, Option.get_some]
    exact psiSym_phiSym_eq_of_end_eq w.1 hrun
  right_inv wBar := by
    ext1
    obtain ⟨_, _, _, hphi⟩ := psiSymRunTo_of_isSymTandemWord wBar.2.2
    simp only [hphi, Option.get_some]

theorem phiSym_bicolMotzkinEquivSymTandem (n : ℕ)
    (w : { w : List BicolMotzkinStep // w.length = n ∧ IsBicolMotzkinWord w }) :
    phiSym w.1 = some (bicolMotzkinEquivSymTandem n w).1 := by
  obtain ⟨wBar, hrun, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord w.2.2
  have hphi : phiSym w.1 = some wBar := phiSym_eq_some_of_phiSymRunFrom hrun
  change phiSym w.1 = some ((phiSym w.1).get _)
  simp [hphi]

@[simp] theorem bicolMotzkinEquivSymTandem_symm_apply_val (n : ℕ)
    (wBar : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar }) :
    ((bicolMotzkinEquivSymTandem n).symm wBar).1 = psiSym wBar.1 := rfl

/-- **Theorem 8 (lines 2390–2398)**:
explicit chain of bijections
$\mathcal{Q}^{\mathrm{sym}}(n) \xrightarrow{\Psi_{1,\mathrm{sym}}}
\mathcal{M}^{\mathrm{bicol}}(n) \simeq \mathcal{M}(n) \times 2^{[n]}
\xrightarrow{\Phi_1 \times \mathrm{id}} \mathcal{Q}(n) \times 2^{[n]}$. -/
def symTandemEquivTandemProdPowerset (n : ℕ) :
    { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar } ≃
      { t : List TandemStep // t.length = n ∧ IsTandemWord t } × Finset (Fin n) :=
  ((bicolMotzkinEquivSymTandem n).symm.trans (bicolMotzkinWordEquivProd n)).trans
    (Equiv.prodCongr (motzkinEquivTandem n) (Equiv.refl _))

@[simp] theorem symTandemEquivTandemProdPowerset_apply (n : ℕ)
    (wBar : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar }) :
    symTandemEquivTandemProdPowerset n wBar =
      let x := bicolMotzkinWordEquivProd n ((bicolMotzkinEquivSymTandem n).symm wBar)
      (motzkinEquivTandem n x.1, x.2) := rfl

/-- Combinatorial identity $|\mathcal{Q}^{\mathrm{sym}}(n)| = 2^n |\mathcal{Q}(n)|$
(Theorem 8, line 2397). -/
theorem card_symTandemWord (n : ℕ) :
    Fintype.card { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar } =
      2 ^ n * Fintype.card { t : List TandemStep // t.length = n ∧ IsTandemWord t } := by
  rw [Fintype.card_congr (symTandemEquivTandemProdPowerset n), Fintype.card_prod,
    Fintype.card_finset, Fintype.card_fin, mul_comm]

/-- Enumeration of length-`n` quarter-plane 6-step words:
$|\mathcal{Q}^{\mathrm{sym}}(n)| = 2^n \cdot \mathrm{Motzkin}(n)$. -/
theorem card_symTandemWord_eq_two_pow_mul_motzkin (n : ℕ) :
    Fintype.card { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar } =
      2 ^ n * Nat.motzkin n := by
  rw [card_symTandemWord, card_tandemWord]

/-- Forget the colouring on a bicoloured Motzkin word (`f : M^{bicol}(n) → M(n)`). -/
def forgetColourBicolWord (n : ℕ)
    (w : { w : List BicolMotzkinStep // w.length = n ∧ IsBicolMotzkinWord w }) :
    { m : List MotzkinStep // m.length = n ∧ IsMotzkinWord m } :=
  (bicolMotzkinWordEquivProd n w).1

theorem forgetColourBicolWord_val (n : ℕ)
    (w : { w : List BicolMotzkinStep // w.length = n ∧ IsBicolMotzkinWord w }) :
    (forgetColourBicolWord n w).1 = w.1.map BicolMotzkinStep.step := rfl

/-- The combinatorially defined $2^n$-to-$1$ map
$\Phi_1 \circ f \circ \Psi_{1,\mathrm{sym}} : \mathcal{Q}^{\mathrm{sym}}(n) \to \mathcal{Q}(n)$
(Section 4, line 2400). -/
def symToTandemForget (n : ℕ)
    (wBar : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar }) :
    { t : List TandemStep // t.length = n ∧ IsTandemWord t } :=
  motzkinEquivTandem n (forgetColourBicolWord n ((bicolMotzkinEquivSymTandem n).symm wBar))

theorem symToTandemForget_eq_fst (n : ℕ)
    (wBar : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar }) :
    symToTandemForget n wBar = (symTandemEquivTandemProdPowerset n wBar).1 := rfl

/-- Every fiber of `symToTandemForget n` over `t ∈ \mathcal{Q}(n)` has cardinality `2^n`
(Section 4, line 2400). -/
theorem card_fiber_symToTandemForget (n : ℕ)
    (t : { t : List TandemStep // t.length = n ∧ IsTandemWord t }) :
    (Finset.univ.filter fun
        w : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar } =>
          symToTandemForget n w = t).card = 2 ^ n := by
  let e := symTandemEquivTandemProdPowerset n
  have hmap :
      (Finset.univ.filter fun
          w : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar } =>
            symToTandemForget n w = t).map e.toEmbedding =
        Finset.univ.filter fun
          y : { t' : List TandemStep // t'.length = n ∧ IsTandemWord t' } × Finset (Fin n) =>
            y.1 = t := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [symToTandemForget_eq_fst]
      change (e (e.symm y)).1 = t
      rw [e.apply_symm_apply]
      exact hy
  rw [← Finset.card_map e.toEmbedding, hmap]
  have hpair :
      (Finset.univ.filter fun
          y : { t' : List TandemStep // t'.length = n ∧ IsTandemWord t' } × Finset (Fin n) =>
            y.1 = t) =
        ({t} : Finset _) ×ˢ (Finset.univ : Finset (Finset (Fin n))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  rw [hpair, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-! ### Colour characterization and pure-$S_1$ / reflected-$S_1$ restrictions -/

/-- `psiSymRunTo` records the exact colour of every step of `wBar`:
`S₁` steps map to `.solid`, and reflected `S₁` steps map to `.striped`
(Section 4, line 2402). -/
theorem psiSymRunTo_map_colour (wBar : List SymTandemStep) (h v : ℕ) :
    (psiSymRunTo wBar h v).1.map BicolMotzkinStep.colour = wBar.map SymTandemStep.colour := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih =>
    simp only [psiSymRunTo_cons, List.map_cons, ih]
    congr 1
    cases a with
    | north => cases (psiSymRunTo wBar h v).2.2 <;> rfl
    | west => rfl
    | southEast => cases (psiSymRunTo wBar h v).2.1 <;> rfl
    | east => cases (psiSymRunTo wBar h v).2.1 <;> rfl
    | south => rfl
    | northWest => cases (psiSymRunTo wBar h v).2.2 <;> rfl

/-- `psiSym` preserves the colour tag (`solid` on $S_1$, `striped` on its reflection)
at every index (Section 4, line 2402). -/
theorem psiSym_map_colour (wBar : List SymTandemStep) :
    (psiSym wBar).map BicolMotzkinStep.colour = wBar.map SymTandemStep.colour :=
  psiSymRunTo_map_colour wBar 0 0

/-- `psiSymRunTo` on walks using only steps from $S_1$ agrees with `psi1RunTo`
with every output step coloured `solid`. -/
theorem psiSymRunTo_map_ofTandemStep (t : List TandemStep) (h v : ℕ) :
    psiSymRunTo (t.map SymTandemStep.ofTandemStep) h v =
      let r := psi1RunTo t h v
      (r.1.map (fun m => ⟨m, .solid⟩), r.2.1, r.2.2) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, psiSymRunTo_cons, psi1RunTo_cons, ih]
    rw [psiSymStep_ofTandemStep]

/-- Restriction of $\Psi_{1,\mathrm{sym}}$ to $S_1^\ast$ agrees with $\Psi_1$ coloured `solid`
(Section 4, line 2404). -/
theorem psiSym_map_ofTandemStep (t : List TandemStep) :
    psiSym (t.map SymTandemStep.ofTandemStep) =
      (psi1 t).map (fun m => ⟨m, .solid⟩) := by
  rw [psiSym_def, psiSymRunTo_map_ofTandemStep, psi1_def]

/-- `psiSymRunTo` on walks using only reflected $S_1$ steps agrees with `psi1RunTo`
with counters `(h, v)` swapped and every output step coloured `striped`. -/
theorem psiSymRunTo_map_reflect_ofTandemStep (t : List TandemStep) (h v : ℕ) :
    psiSymRunTo (t.map fun a => (SymTandemStep.ofTandemStep a).reflect) h v =
      let r := psi1RunTo t v h
      (r.1.map (fun m => ⟨m, .striped⟩), r.2.2, r.2.1) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, psiSymRunTo_cons, psi1RunTo_cons, ih]
    rw [psiSymStep_reflect_ofTandemStep]

/-- Restriction of $\Psi_{1,\mathrm{sym}}$ to reflected-$S_1$ walks agrees with $\Psi_1$
coloured `striped` (Section 4, line 2404). -/
theorem psiSym_map_reflect_ofTandemStep (t : List TandemStep) :
    psiSym (t.map fun a => (SymTandemStep.ofTandemStep a).reflect) =
      (psi1 t).map (fun m => ⟨m, .striped⟩) := by
  rw [psiSym_def, psiSymRunTo_map_reflect_ofTandemStep, psi1_def]

private lemma wordDisp_map_ofTandemStep (u : List TandemStep) :
    wordDisp SymTandemStep.toVec (u.map SymTandemStep.ofTandemStep) =
      wordDisp TandemStep.toVec u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, wordDisp_cons, ih]
    cases a <;> simp

private lemma wordDisp_map_reflect_ofTandemStep (u : List TandemStep) :
    wordDisp SymTandemStep.toVec (u.map fun a => (SymTandemStep.ofTandemStep a).reflect) =
      ((wordDisp TandemStep.toVec u).2, (wordDisp TandemStep.toVec u).1) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, wordDisp_cons, ih]
    cases a <;> simp

/-- `t.map SymTandemStep.ofTandemStep` is in $\mathcal{Q}^{\mathrm{sym}}$ iff `t ∈ \mathcal{Q}`. -/
theorem isSymTandemWord_map_ofTandemStep (t : List TandemStep) :
    IsSymTandemWord (t.map SymTandemStep.ofTandemStep) ↔ IsTandemWord t := by
  rw [isSymTandemWord_iff_wordDisp, isTandemWord_iff_wordDisp]
  constructor
  · intro h u hu
    have htake := List.prefix_iff_eq_take.mp hu
    rw [htake, ← wordDisp_map_ofTandemStep, List.map_take]
    exact h _ (List.take_prefix u.length _)
  · intro h u hu
    have htake := List.prefix_iff_eq_take.mp hu
    rw [htake, ← List.map_take, wordDisp_map_ofTandemStep]
    exact h _ (List.take_prefix u.length _)

/-- `t.map (SymTandemStep.reflect ∘ SymTandemStep.ofTandemStep)` is in $\mathcal{Q}^{\mathrm{sym}}$
iff `t ∈ \mathcal{Q}`. -/
theorem isSymTandemWord_map_reflect_ofTandemStep (t : List TandemStep) :
    IsSymTandemWord (t.map fun a => (SymTandemStep.ofTandemStep a).reflect) ↔
      IsTandemWord t := by
  rw [isSymTandemWord_iff_wordDisp, isTandemWord_iff_wordDisp]
  constructor
  · intro h u hu
    have htake := List.prefix_iff_eq_take.mp hu
    rw [htake]
    have h' := h ((t.map fun a => (SymTandemStep.ofTandemStep a).reflect).take u.length)
      (List.take_prefix _ _)
    rw [← List.map_take, wordDisp_map_reflect_ofTandemStep] at h'
    exact ⟨h'.2, h'.1⟩
  · intro h u hu
    have htake := List.prefix_iff_eq_take.mp hu
    rw [htake, ← List.map_take, wordDisp_map_reflect_ofTandemStep]
    have h' := h (t.take u.length) (List.take_prefix u.length t)
    exact ⟨h'.2, h'.1⟩

/-- The $2^n$-to-$1$ map $\Phi_1 \circ f \circ \Psi_{1,\mathrm{sym}}$ restricts to the
identity on pure-$S_1$ quarter-plane walks (Section 4, line 2404). -/
theorem symToTandemForget_ofTandemStep (n : ℕ)
    (t : { t : List TandemStep // t.length = n ∧ IsTandemWord t }) :
    (symToTandemForget n
      ⟨t.1.map SymTandemStep.ofTandemStep,
        by simp [t.2.1], (isSymTandemWord_map_ofTandemStep t.1).mpr t.2.2⟩).1 = t.1 := by
  have hphi := (psi1_of_isTandemWord t.2.2).2.2.2.1
  have hmot : IsMotzkinWord (psi1 t.1) := (psi1_of_isTandemWord t.2.2).2.1
  have hf : (forgetColourBicolWord n
      ((bicolMotzkinEquivSymTandem n).symm
        ⟨t.1.map SymTandemStep.ofTandemStep,
          by simp [t.2.1], (isSymTandemWord_map_ofTandemStep t.1).mpr t.2.2⟩)).1 = psi1 t.1 := by
    rw [forgetColourBicolWord_val, bicolMotzkinEquivSymTandem_symm_apply_val,
      psiSym_map_ofTandemStep, List.map_map]
    exact List.map_id _
  have hsub : forgetColourBicolWord n
      ((bicolMotzkinEquivSymTandem n).symm
        ⟨t.1.map SymTandemStep.ofTandemStep,
          by simp [t.2.1], (isSymTandemWord_map_ofTandemStep t.1).mpr t.2.2⟩) =
      ⟨psi1 t.1, by simp [t.2.1], hmot⟩ := by
    ext1; exact hf
  change (motzkinEquivTandem n (forgetColourBicolWord n _)).1 = t.1
  rw [hsub]
  have hget := phi1_motzkinEquivTandem n ⟨psi1 t.1, by simp [t.2.1], hmot⟩
  rw [hphi] at hget
  exact (Option.some.inj hget).symm

/-- The $2^n$-to-$1$ map $\Phi_1 \circ f \circ \Psi_{1,\mathrm{sym}}$ restricts to reflection
through $y = x$ on pure reflected-$S_1$ quarter-plane walks (Section 4, line 2404): mapping a
pure reflected-$S_1$ walk `(t.map (SymTandemStep.reflect ∘ ofTandemStep))` to `t`, whose image
in $S_{1,\mathrm{sym}}$ is obtained by reflecting every step through $y = x$. -/
theorem symToTandemForget_reflect_ofTandemStep (n : ℕ)
    (wBar : { wBar : List SymTandemStep // wBar.length = n ∧ IsSymTandemWord wBar })
    (t : { t : List TandemStep // t.length = n ∧ IsTandemWord t })
    (hw : wBar.1 = t.1.map fun a => (SymTandemStep.ofTandemStep a).reflect) :
    (symToTandemForget n wBar).1 = t.1 ∧
      (symToTandemForget n wBar).1.map SymTandemStep.ofTandemStep =
        wBar.1.map SymTandemStep.reflect := by
  have hsub_w : wBar =
      ⟨t.1.map fun a => (SymTandemStep.ofTandemStep a).reflect,
        by simp [t.2.1], (isSymTandemWord_map_reflect_ofTandemStep t.1).mpr t.2.2⟩ := by
    ext1; exact hw
  have hphi := (psi1_of_isTandemWord t.2.2).2.2.2.1
  have hmot : IsMotzkinWord (psi1 t.1) := (psi1_of_isTandemWord t.2.2).2.1
  have hf : (forgetColourBicolWord n ((bicolMotzkinEquivSymTandem n).symm wBar)).1 =
      psi1 t.1 := by
    rw [hsub_w, forgetColourBicolWord_val, bicolMotzkinEquivSymTandem_symm_apply_val,
      psiSym_map_reflect_ofTandemStep, List.map_map]
    exact List.map_id _
  have hsub : forgetColourBicolWord n ((bicolMotzkinEquivSymTandem n).symm wBar) =
      ⟨psi1 t.1, by simp [t.2.1], hmot⟩ := by
    ext1; exact hf
  have ht : (symToTandemForget n wBar).1 = t.1 := by
    change (motzkinEquivTandem n (forgetColourBicolWord n _)).1 = t.1
    rw [hsub]
    have hget := phi1_motzkinEquivTandem n ⟨psi1 t.1, by simp [t.2.1], hmot⟩
    rw [hphi] at hget
    exact (Option.some.inj hget).symm
  refine ⟨ht, ?_⟩
  rw [ht, hw, List.map_map]
  simp only [Function.comp_def, SymTandemStep.reflect_reflect]

/-! ### Non-degenerate mixed-colour witness (`n = 4`) -/

/-- A non-degenerate `n = 4` bicoloured Motzkin word mixing `solid` and `striped` steps
(covering `up`/`level` on `solid` and `level`/`down` on `striped`). -/
def exMixedBicol : List BicolMotzkinStep :=
  [⟨.up, .solid⟩, ⟨.level, .striped⟩, ⟨.down, .striped⟩, ⟨.level, .solid⟩]

/-- Expected `n = 4` quarter-plane 6-step walk `Φ_{1,sym}(exMixedBicol)`. -/
def exMixedSymTandem : List SymTandemStep :=
  [.north, .east, .south, .north]

theorem exMixed_isBicolMotzkinWord : IsBicolMotzkinWord exMixedBicol := by decide

theorem exMixed_isSymTandemWord : IsSymTandemWord exMixedSymTandem := by decide

theorem exMixed_phiSym_eq : phiSym exMixedBicol = some exMixedSymTandem := by decide

theorem exMixed_psiSym_eq : psiSym exMixedSymTandem = exMixedBicol := by decide

theorem exMixed_equiv_and_forget_check :
    (bicolMotzkinEquivSymTandem 4 ⟨exMixedBicol, rfl, exMixed_isBicolMotzkinWord⟩).1 =
      exMixedSymTandem ∧
    (symTandemEquivTandemProdPowerset 4 ⟨exMixedSymTandem, rfl, exMixed_isSymTandemWord⟩).2 =
      ({1, 2} : Finset (Fin 4)) ∧
    (symToTandemForget 4 ⟨exMixedSymTandem, rfl, exMixed_isSymTandemWord⟩).1 =
      [.north, .southEast, .west, .north] := by
  have hsub : (bicolMotzkinEquivSymTandem 4).symm
      ⟨exMixedSymTandem, rfl, exMixed_isSymTandemWord⟩ =
      ⟨exMixedBicol, rfl, exMixed_isBicolMotzkinWord⟩ := by
    ext1; exact exMixed_psiSym_eq
  refine ⟨?_, ?_, ?_⟩
  · have h := phiSym_bicolMotzkinEquivSymTandem 4
      ⟨exMixedBicol, rfl, exMixed_isBicolMotzkinWord⟩
    rw [exMixed_phiSym_eq] at h
    exact (Option.some.inj h).symm
  · rw [symTandemEquivTandemProdPowerset_apply, hsub]
    decide
  · change (motzkinEquivTandem 4 (forgetColourBicolWord 4
      ((bicolMotzkinEquivSymTandem 4).symm
        ⟨exMixedSymTandem, rfl, exMixed_isSymTandemWord⟩))).1 =
      [.north, .southEast, .west, .north]
    rw [hsub]
    have hm : forgetColourBicolWord 4 ⟨exMixedBicol, rfl, exMixed_isBicolMotzkinWord⟩ =
        ⟨exMixedBicol.map BicolMotzkinStep.step, by decide, by decide⟩ := rfl
    rw [hm]
    have hphi : phi1 (exMixedBicol.map BicolMotzkinStep.step) =
        some [.north, .southEast, .west, .north] := by decide
    have hget := phi1_motzkinEquivTandem 4
      ⟨exMixedBicol.map BicolMotzkinStep.step, by decide, by decide⟩
    rw [hphi] at hget
    exact (Option.some.inj hget).symm

end Papers.arxiv_1810_04117

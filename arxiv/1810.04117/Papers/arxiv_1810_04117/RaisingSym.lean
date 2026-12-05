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

public import Papers.arxiv_1810_04117.SixStep
public import Papers.arxiv_1810_04117.RaisingGeneral
public import Papers.arxiv_1810_04117.RaisingSmall

/-!
# Raising Algorithm for the 6-Step Model (`arXiv:1810.04117`, Section 6.3)

Formalizes Section 6.3 (lines 2735–2773) of Frédéric Chyzak and Karen Yeats,
*Bijections Between Łukasiewicz Walks and Generalized Tandem Walks* (`arXiv:1810.04117`):
the 10-letter augmented bicoloured alphabet `RaiseSymLetter`, the forward raising procedure
`raiseSymStep` / `raiseSymRun` / `raiseSym` (Figure 19), exact agreement `raiseSym_eq_psiSym`
with $\Psi_{1,\mathrm{sym}}$, specialization `raiseSymRun_map_ofTandemStep` to `raise3Run`, and
the 3-step raising agreement `raise3_eq_psi1` with $\psi$.

## Source correspondence

- `sixsteps.tex`:
  - Section 6.3 (lines 2735–2773): `RaiseSymLetter`, `raiseSym`, `raiseSym_eq_psiSym`,
    `raiseSymRun_map_ofTandemStep`, `exMixed_raiseSym_eq`.
  - Section 6.1 (lines 2644, 2658–2669): `raise3_eq_psi1` via specialization from `raiseSym`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-- Ten-letter augmented bicoloured alphabet (`sixsteps.tex`, lines 2741, 2756–2765):
five `Raise3Letter` values (`1, 2, 3, l, d`) paired with a `StepColour` (`solid` or `striped`). -/
@[ext]
structure RaiseSymLetter : Type where
  /-- Underlying raisable Motzkin letter. -/
  letter : Raise3Letter
  /-- Step colour (`solid` or `striped`). -/
  colour : StepColour
  deriving DecidableEq, Repr

namespace RaiseSymLetter

/-- Finite enumeration of `RaiseSymLetter` (`10` letters). -/
instance instFintype : Fintype RaiseSymLetter :=
  Fintype.ofEquiv (Raise3Letter × StepColour)
    { toFun := fun ⟨l, c⟩ => ⟨l, c⟩
      invFun := fun x => (x.letter, x.colour)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

@[simp] theorem card_eq_ten : Fintype.card RaiseSymLetter = 10 := by
  have heq : Fintype.card RaiseSymLetter = Fintype.card (Raise3Letter × StepColour) :=
    Fintype.card_congr
      { toFun := fun x => (x.letter, x.colour)
        invFun := fun ⟨l, c⟩ => ⟨l, c⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Fintype.card_prod, Raise3Letter.card_eq_five, StepColour.card_eq_two]

/-- Project `RaiseSymLetter` onto `BicolMotzkinStep`, forgetting raisability. -/
def toBicol (x : RaiseSymLetter) : BicolMotzkinStep := ⟨x.letter.toMotzkin, x.colour⟩

@[simp, grind =] theorem toBicol_mk (l : Raise3Letter) (c : StepColour) :
    (⟨l, c⟩ : RaiseSymLetter).toBicol = ⟨l.toMotzkin, c⟩ := rfl

end RaiseSymLetter

/-- Predicate selecting letters raisable by a `v`-consumer (`3bb` or `4bb`):
`lLb` (`⟨.levelRais, .solid⟩`) or `dRb` (`⟨.downRais, .striped⟩`). -/
def isRaisableSymV (x : RaiseSymLetter) : Bool :=
  decide (x = ⟨.levelRais, .solid⟩ ∨ x = ⟨.downRais, .striped⟩)

/-- Predicate selecting letters raisable by an `h`-consumer (`7bb` or `6bb`):
`lRb` (`⟨.levelRais, .striped⟩`) or `dLb` (`⟨.downRais, .solid⟩`). -/
def isRaisableSymH (x : RaiseSymLetter) : Bool :=
  decide (x = ⟨.levelRais, .striped⟩ ∨ x = ⟨.downRais, .solid⟩)

/-- Raise a `v`-raisable letter (`lLb ↦ 1Lb`, `dRb ↦ 2Rb`). -/
def raiseSymV : RaiseSymLetter → RaiseSymLetter
  | ⟨.levelRais, .solid⟩ => ⟨.up, .solid⟩
  | ⟨.downRais, .striped⟩ => ⟨.levelUnrais, .striped⟩
  | x => x

/-- Raise an `h`-raisable letter (`lRb ↦ 1Rb`, `dLb ↦ 2Lb`). -/
def raiseSymH : RaiseSymLetter → RaiseSymLetter
  | ⟨.levelRais, .striped⟩ => ⟨.up, .striped⟩
  | ⟨.downRais, .solid⟩ => ⟨.levelUnrais, .solid⟩
  | x => x

/-- One forward step of the 6-step raising algorithm (Figure 19,
lines 2756–2765). -/
def raiseSymStep (w : List RaiseSymLetter) : SymTandemStep → Option (List RaiseSymLetter)
  | .north => some (w ++ [⟨.levelRais, .solid⟩])
  | .east => some (w ++ [⟨.levelRais, .striped⟩])
  | .southEast =>
    match findRightmostPred? isRaisableSymV w with
    | none => none
    | some idx =>
      match w[idx]? with
      | none => none
      | some x => some (w.set idx (raiseSymV x) ++ [⟨.downRais, .solid⟩])
  | .northWest =>
    match findRightmostPred? isRaisableSymH w with
    | none => none
    | some idx =>
      match w[idx]? with
      | none => none
      | some x => some (w.set idx (raiseSymH x) ++ [⟨.downRais, .striped⟩])
  | .west =>
    match findRightmostPred? isRaisableSymH w with
    | none => none
    | some idx =>
      match w[idx]? with
      | none => none
      | some x => some (w.set idx (raiseSymH x) ++ [⟨.downUnrais, .solid⟩])
  | .south =>
    match findRightmostPred? isRaisableSymV w with
    | none => none
    | some idx =>
      match w[idx]? with
      | none => none
      | some x => some (w.set idx (raiseSymV x) ++ [⟨.downUnrais, .striped⟩])

/-- Run `raiseSymStep` left-to-right starting from `w`. -/
def raiseSymRunFrom (w : List RaiseSymLetter) :
    List SymTandemStep → Option (List RaiseSymLetter)
  | [] => some w
  | a :: wBar => (raiseSymStep w a).bind fun w' => raiseSymRunFrom w' wBar

/-- Run the 6-step raising algorithm (Figure 19) from `[]`. -/
def raiseSymRun (wBar : List SymTandemStep) : Option (List RaiseSymLetter) :=
  raiseSymRunFrom [] wBar

/-- Output bicoloured Motzkin walk produced by the 6-step raising algorithm
(Figure 19). -/
def raiseSym (wBar : List SymTandemStep) : Option (List BicolMotzkinStep) :=
  (raiseSymRun wBar).map (List.map RaiseSymLetter.toBicol)

@[simp] theorem raiseSymRunFrom_nil (w : List RaiseSymLetter) :
    raiseSymRunFrom w [] = some w := rfl
@[simp] theorem raiseSymRunFrom_cons (w : List RaiseSymLetter) (a : SymTandemStep)
    (wBar : List SymTandemStep) :
    raiseSymRunFrom w (a :: wBar) = (raiseSymStep w a).bind fun w' => raiseSymRunFrom w' wBar :=
  rfl
theorem raiseSymRun_def (wBar : List SymTandemStep) :
    raiseSymRun wBar = raiseSymRunFrom [] wBar := rfl
@[simp] theorem raiseSymRun_nil : raiseSymRun [] = some [] := rfl
theorem raiseSym_def (wBar : List SymTandemStep) :
    raiseSym wBar = (raiseSymRun wBar).map (List.map RaiseSymLetter.toBicol) := rfl

theorem raiseSymRunFrom_append (w : List RaiseSymLetter) (w₁ w₂ : List SymTandemStep) :
    raiseSymRunFrom w (w₁ ++ w₂) =
      (raiseSymRunFrom w w₁).bind fun w₁' => raiseSymRunFrom w₁' w₂ := by
  induction w₁ generalizing w with
  | nil => simp
  | cons a _ ih =>
    simp only [List.cons_append, raiseSymRunFrom_cons]
    cases raiseSymStep w a with
    | none => simp
    | some w' => simp [ih w']

theorem raiseSymRun_append (w₁ w₂ : List SymTandemStep) :
    raiseSymRun (w₁ ++ w₂) = (raiseSymRun w₁).bind fun w₁' => raiseSymRunFrom w₁' w₂ :=
  raiseSymRunFrom_append [] w₁ w₂

theorem raiseSymRun_step (wBar : List SymTandemStep) (a : SymTandemStep) :
    raiseSymRun (wBar ++ [a]) = (raiseSymRun wBar).bind fun w => raiseSymStep w a := by
  rw [raiseSymRun_append]
  cases raiseSymRun wBar with
  | none => rfl
  | some w => simp

private def psiSymAugStep (a : SymTandemStep) (h v : ℕ) : RaiseSymLetter × ℕ × ℕ :=
  match a, h, v with
  | .north, h, 0 => (⟨.levelRais, .solid⟩, h, 0)
  | .north, h, v + 1 => (⟨.up, .solid⟩, h, v)
  | .southEast, 0, v => (⟨.downRais, .solid⟩, 0, v + 1)
  | .southEast, h + 1, v => (⟨.levelUnrais, .solid⟩, h, v + 1)
  | .west, h, v => (⟨.downUnrais, .solid⟩, h + 1, v)
  | .east, 0, v => (⟨.levelRais, .striped⟩, 0, v)
  | .east, h + 1, v => (⟨.up, .striped⟩, h, v)
  | .northWest, h, 0 => (⟨.downRais, .striped⟩, h + 1, 0)
  | .northWest, h, v + 1 => (⟨.levelUnrais, .striped⟩, h + 1, v)
  | .south, h, v => (⟨.downUnrais, .striped⟩, h, v + 1)

private def psiSymAugRunTo : List SymTandemStep → ℕ → ℕ → List RaiseSymLetter × ℕ × ℕ
  | [], h, v => ([], h, v)
  | a :: wBar, h, v =>
    let r := psiSymAugRunTo wBar h v
    let st := psiSymAugStep a r.2.1 r.2.2
    (st.1 :: r.1, st.2.1, st.2.2)

@[simp] private theorem psiSymAugRunTo_nil (h v : ℕ) :
    psiSymAugRunTo [] h v = ([], h, v) := rfl
@[simp] private theorem psiSymAugRunTo_cons (a : SymTandemStep) (wBar : List SymTandemStep)
    (h v : ℕ) :
    psiSymAugRunTo (a :: wBar) h v =
      let r := psiSymAugRunTo wBar h v
      let st := psiSymAugStep a r.2.1 r.2.2
      (st.1 :: r.1, st.2.1, st.2.2) := rfl

private theorem psiSymAugRunTo_append (w₁ w₂ : List SymTandemStep) (h v : ℕ) :
    psiSymAugRunTo (w₁ ++ w₂) h v =
      let r₂ := psiSymAugRunTo w₂ h v
      let r₁ := psiSymAugRunTo w₁ r₂.2.1 r₂.2.2
      (r₁.1 ++ r₂.1, r₁.2.1, r₁.2.2) := by
  induction w₁ with
  | nil => simp
  | cons a w₁ ih => simp [ih]

private theorem psiSymAugRunTo_map_toBicol (wBar : List SymTandemStep) (h v : ℕ) :
    ((psiSymAugRunTo wBar h v).1.map RaiseSymLetter.toBicol,
      (psiSymAugRunTo wBar h v).2.1, (psiSymAugRunTo wBar h v).2.2) =
      psiSymRunTo wBar h v := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih =>
    simp only [psiSymAugRunTo_cons, List.map_cons, psiSymRunTo_cons]
    have ih1 : (psiSymAugRunTo wBar h v).1.map RaiseSymLetter.toBicol =
        (psiSymRunTo wBar h v).1 := congrArg Prod.fst ih
    have ih2 : (psiSymAugRunTo wBar h v).2.1 = (psiSymRunTo wBar h v).2.1 :=
      congrArg (fun x => x.2.1) ih
    have ih3 : (psiSymAugRunTo wBar h v).2.2 = (psiSymRunTo wBar h v).2.2 :=
      congrArg (fun x => x.2.2) ih
    rw [ih1, ih2, ih3]
    cases a with
    | north => cases (psiSymRunTo wBar h v).2.2 <;> rfl
    | southEast => cases (psiSymRunTo wBar h v).2.1 <;> rfl
    | west => rfl
    | east => cases (psiSymRunTo wBar h v).2.1 <;> rfl
    | northWest => cases (psiSymRunTo wBar h v).2.2 <;> rfl
    | south => rfl

private theorem psiSymAugRunTo_succ_v (wBar : List SymTandemStep) (h v : ℕ) :
    let r := psiSymAugRunTo wBar h v
    match findRightmostPred? isRaisableSymV r.1 with
    | none => psiSymAugRunTo wBar h (v + 1) = (r.1, r.2.1, r.2.2 + 1)
    | some idx =>
      ∃ hlt : idx < r.1.length,
        psiSymAugRunTo wBar h (v + 1) = (r.1.set idx (raiseSymV (r.1[idx]'hlt)), r.2.1, r.2.2) := by
  induction wBar with
  | nil => simp
  | cons a wBar ih =>
    dsimp only [psiSymAugRunTo_cons] at ih ⊢
    set r := psiSymAugRunTo wBar h v
    cases hf : findRightmostPred? isRaisableSymV r.1 with
    | some idx =>
      rw [hf] at ih
      rcases ih with ⟨hlt, hnext⟩
      have hf' : findRightmostPred? isRaisableSymV
          ((psiSymAugStep a r.2.1 r.2.2).1 :: r.1) = some (idx + 1) := by
        simp [findRightmostPred?_cons, hf]
      rw [hf']
      refine ⟨by simp; omega, ?_⟩
      rw [hnext]
      simp [List.set_cons_succ]
    | none =>
      rw [hf] at ih
      rw [ih]
      cases a with
      | north =>
        cases hv : r.2.2 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymV (⟨.levelRais, .solid⟩ :: r.1) = some 0 := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx, raiseSymV]
        | succ v' =>
          have hfx : findRightmostPred? isRaisableSymV (⟨.up, .solid⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx]
      | northWest =>
        cases hv : r.2.2 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymV
              (⟨.downRais, .striped⟩ :: r.1) = some 0 := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx, raiseSymV]
        | succ v' =>
          have hfx : findRightmostPred? isRaisableSymV
              (⟨.levelUnrais, .striped⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx]
      | southEast =>
        cases hh : r.2.1 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymV (⟨.downRais, .solid⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx]
        | succ h' =>
          have hfx : findRightmostPred? isRaisableSymV
              (⟨.levelUnrais, .solid⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx]
      | east =>
        cases hh : r.2.1 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymV
              (⟨.levelRais, .striped⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx]
        | succ h' =>
          have hfx : findRightmostPred? isRaisableSymV (⟨.up, .striped⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymV]
          simp [psiSymAugStep, hfx]
      | west =>
        have hfx : findRightmostPred? isRaisableSymV (⟨.downUnrais, .solid⟩ :: r.1) = none := by
          simp [findRightmostPred?_cons, hf, isRaisableSymV]
        simp [psiSymAugStep, hfx]
      | south =>
        have hfx : findRightmostPred? isRaisableSymV (⟨.downUnrais, .striped⟩ :: r.1) = none := by
          simp [findRightmostPred?_cons, hf, isRaisableSymV]
        simp [psiSymAugStep, hfx]

private theorem psiSymAugRunTo_succ_h (wBar : List SymTandemStep) (h v : ℕ) :
    let r := psiSymAugRunTo wBar h v
    match findRightmostPred? isRaisableSymH r.1 with
    | none => psiSymAugRunTo wBar (h + 1) v = (r.1, r.2.1 + 1, r.2.2)
    | some idx =>
      ∃ hlt : idx < r.1.length,
        psiSymAugRunTo wBar (h + 1) v = (r.1.set idx (raiseSymH (r.1[idx]'hlt)), r.2.1, r.2.2) := by
  induction wBar with
  | nil => simp
  | cons a wBar ih =>
    dsimp only [psiSymAugRunTo_cons] at ih ⊢
    set r := psiSymAugRunTo wBar h v
    cases hf : findRightmostPred? isRaisableSymH r.1 with
    | some idx =>
      rw [hf] at ih
      rcases ih with ⟨hlt, hnext⟩
      have hf' : findRightmostPred? isRaisableSymH
          ((psiSymAugStep a r.2.1 r.2.2).1 :: r.1) = some (idx + 1) := by
        simp [findRightmostPred?_cons, hf]
      rw [hf']
      refine ⟨by simp; omega, ?_⟩
      rw [hnext]
      simp [List.set_cons_succ]
    | none =>
      rw [hf] at ih
      rw [ih]
      cases a with
      | east =>
        cases hh : r.2.1 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymH
              (⟨.levelRais, .striped⟩ :: r.1) = some 0 := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx, raiseSymH]
        | succ h' =>
          have hfx : findRightmostPred? isRaisableSymH (⟨.up, .striped⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx]
      | southEast =>
        cases hh : r.2.1 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymH (⟨.downRais, .solid⟩ :: r.1) = some 0 := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx, raiseSymH]
        | succ h' =>
          have hfx : findRightmostPred? isRaisableSymH
              (⟨.levelUnrais, .solid⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx]
      | north =>
        cases hv : r.2.2 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymH (⟨.levelRais, .solid⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx]
        | succ v' =>
          have hfx : findRightmostPred? isRaisableSymH (⟨.up, .solid⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx]
      | northWest =>
        cases hv : r.2.2 with
        | zero =>
          have hfx : findRightmostPred? isRaisableSymH
              (⟨.downRais, .striped⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx]
        | succ v' =>
          have hfx : findRightmostPred? isRaisableSymH
              (⟨.levelUnrais, .striped⟩ :: r.1) = none := by
            simp [findRightmostPred?_cons, hf, isRaisableSymH]
          simp [psiSymAugStep, hfx]
      | west =>
        have hfx : findRightmostPred? isRaisableSymH (⟨.downUnrais, .solid⟩ :: r.1) = none := by
          simp [findRightmostPred?_cons, hf, isRaisableSymH]
        simp [psiSymAugStep, hfx]
      | south =>
        have hfx : findRightmostPred? isRaisableSymH (⟨.downUnrais, .striped⟩ :: r.1) = none := by
          simp [findRightmostPred?_cons, hf, isRaisableSymH]
        simp [psiSymAugStep, hfx]

private theorem psiSymAugRunTo_countP_balance (wBar : List SymTandemStep) :
    let r := psiSymAugRunTo wBar 0 0
    (r.1.countP isRaisableSymV : ℤ) - (r.2.2 : ℤ) = (wordDisp SymTandemStep.toVec wBar).2 ∧
    (r.1.countP isRaisableSymH : ℤ) - (r.2.1 : ℤ) = (wordDisp SymTandemStep.toVec wBar).1 := by
  induction wBar with
  | nil => simp
  | cons a wBar ih =>
    dsimp only [psiSymAugRunTo_cons] at ih ⊢
    rcases ih with ⟨ihv, ihh⟩
    rw [wordDisp_cons]
    cases a with
    | north =>
      cases hv : (psiSymAugRunTo wBar 0 0).2.2 with
      | zero =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_north]
        have hcV : isRaisableSymV ⟨.levelRais, .solid⟩ = true := rfl
        have hcH : isRaisableSymH ⟨.levelRais, .solid⟩ = false := rfl
        simp only [hcV, hcH, ↓reduceIte, Bool.false_eq_true]
        omega
      | succ v' =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_north]
        have hcV : isRaisableSymV ⟨.up, .solid⟩ = false := rfl
        have hcH : isRaisableSymH ⟨.up, .solid⟩ = false := rfl
        simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
        omega
    | east =>
      cases hh : (psiSymAugRunTo wBar 0 0).2.1 with
      | zero =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_east]
        have hcV : isRaisableSymV ⟨.levelRais, .striped⟩ = false := rfl
        have hcH : isRaisableSymH ⟨.levelRais, .striped⟩ = true := rfl
        simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
        omega
      | succ h' =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_east]
        have hcV : isRaisableSymV ⟨.up, .striped⟩ = false := rfl
        have hcH : isRaisableSymH ⟨.up, .striped⟩ = false := rfl
        simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
        omega
    | southEast =>
      cases hh : (psiSymAugRunTo wBar 0 0).2.1 with
      | zero =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_southEast]
        have hcV : isRaisableSymV ⟨.downRais, .solid⟩ = false := rfl
        have hcH : isRaisableSymH ⟨.downRais, .solid⟩ = true := rfl
        simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
        omega
      | succ h' =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_southEast]
        have hcV : isRaisableSymV ⟨.levelUnrais, .solid⟩ = false := rfl
        have hcH : isRaisableSymH ⟨.levelUnrais, .solid⟩ = false := rfl
        simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
        omega
    | northWest =>
      cases hv : (psiSymAugRunTo wBar 0 0).2.2 with
      | zero =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_northWest]
        have hcV : isRaisableSymV ⟨.downRais, .striped⟩ = true := rfl
        have hcH : isRaisableSymH ⟨.downRais, .striped⟩ = false := rfl
        simp only [hcV, hcH, ↓reduceIte, Bool.false_eq_true]
        omega
      | succ v' =>
        simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_northWest]
        have hcV : isRaisableSymV ⟨.levelUnrais, .striped⟩ = false := rfl
        have hcH : isRaisableSymH ⟨.levelUnrais, .striped⟩ = false := rfl
        simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
        omega
    | west =>
      simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_west]
      have hcV : isRaisableSymV ⟨.downUnrais, .solid⟩ = false := rfl
      have hcH : isRaisableSymH ⟨.downUnrais, .solid⟩ = false := rfl
      simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
      omega
    | south =>
      simp only [psiSymAugStep, List.countP_cons, SymTandemStep.toVec_south]
      have hcV : isRaisableSymV ⟨.downUnrais, .striped⟩ = false := rfl
      have hcH : isRaisableSymH ⟨.downUnrais, .striped⟩ = false := rfl
      simp only [hcV, hcH, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem raiseSymRun_eq_psiSymAugRunTo (wBar : List SymTandemStep)
    (hw : IsSymTandemWord wBar) :
    raiseSymRun wBar = some (psiSymAugRunTo wBar 0 0).1 := by
  induction wBar using List.reverseRecOn with
  | nil => simp
  | append_singleton wBar a ih =>
    have hw0 : IsSymTandemWord wBar := fun p hp => hw p (hp.trans (List.prefix_append wBar [a]))
    rw [raiseSymRun_step, ih hw0, Option.bind_some, psiSymAugRunTo_append]
    set r := psiSymAugRunTo wBar 0 0
    rw [isSymTandemWord_iff_wordDisp] at hw
    have hdisp := hw (wBar ++ [a]) List.prefix_rfl
    obtain ⟨hbV, hbH⟩ := psiSymAugRunTo_countP_balance wBar
    change (r.1.countP isRaisableSymV : ℤ) - (r.2.2 : ℤ) = (wordDisp SymTandemStep.toVec wBar).2
      at hbV
    change (r.1.countP isRaisableSymH : ℤ) - (r.2.1 : ℤ) = (wordDisp SymTandemStep.toVec wBar).1
      at hbH
    rw [wordDisp_append] at hdisp
    cases a with
    | north => rfl
    | east => rfl
    | southEast =>
      have hv_pos : 0 < r.1.countP isRaisableSymV := by
        have h2 := hdisp.2
        have hd0 : (wordDisp SymTandemStep.toVec [.southEast]).2 = -1 := by decide
        dsimp only at h2
        rw [hd0] at h2
        omega
      have hfne : findRightmostPred? isRaisableSymV r.1 ≠ none := by
        intro hnone
        have hall := (findRightmostPred?_eq_none_iff _ _).mp hnone
        have hz : r.1.countP isRaisableSymV = 0 := List.countP_eq_zero.mpr fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy; simp [hall j hj]
        omega
      have hv_bump := psiSymAugRunTo_succ_v wBar 0 0
      dsimp only at hv_bump
      cases hf : findRightmostPred? isRaisableSymV r.1 with
      | none => exact absurd hf hfne
      | some idx =>
        rw [hf] at hv_bump
        rcases hv_bump with ⟨hlt, hnext⟩
        have hstep0 : psiSymAugRunTo [.southEast] 0 0 = ([⟨.downRais, .solid⟩], 0, 1) := rfl
        rw [hstep0]
        dsimp only
        change _ = some ((psiSymAugRunTo wBar 0 1).1 ++ [⟨.downRais, .solid⟩])
        rw [hnext]
        simp only [raiseSymStep, hf]
        rw [List.getElem?_eq_getElem hlt]
    | south =>
      have hv_pos : 0 < r.1.countP isRaisableSymV := by
        have h2 := hdisp.2
        have hd0 : (wordDisp SymTandemStep.toVec [.south]).2 = -1 := by decide
        dsimp only at h2
        rw [hd0] at h2
        omega
      have hfne : findRightmostPred? isRaisableSymV r.1 ≠ none := by
        intro hnone
        have hall := (findRightmostPred?_eq_none_iff _ _).mp hnone
        have hz : r.1.countP isRaisableSymV = 0 := List.countP_eq_zero.mpr fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy; simp [hall j hj]
        omega
      have hv_bump := psiSymAugRunTo_succ_v wBar 0 0
      dsimp only at hv_bump
      cases hf : findRightmostPred? isRaisableSymV r.1 with
      | none => exact absurd hf hfne
      | some idx =>
        rw [hf] at hv_bump
        rcases hv_bump with ⟨hlt, hnext⟩
        have hstep0 : psiSymAugRunTo [.south] 0 0 = ([⟨.downUnrais, .striped⟩], 0, 1) := rfl
        rw [hstep0]
        dsimp only
        change _ = some ((psiSymAugRunTo wBar 0 1).1 ++ [⟨.downUnrais, .striped⟩])
        rw [hnext]
        simp only [raiseSymStep, hf]
        rw [List.getElem?_eq_getElem hlt]
    | northWest =>
      have hh_pos : 0 < r.1.countP isRaisableSymH := by
        have h1 := hdisp.1
        have hd0 : (wordDisp SymTandemStep.toVec [.northWest]).1 = -1 := by decide
        dsimp only at h1
        rw [hd0] at h1
        omega
      have hfne : findRightmostPred? isRaisableSymH r.1 ≠ none := by
        intro hnone
        have hall := (findRightmostPred?_eq_none_iff _ _).mp hnone
        have hz : r.1.countP isRaisableSymH = 0 := List.countP_eq_zero.mpr fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy; simp [hall j hj]
        omega
      have hh_bump := psiSymAugRunTo_succ_h wBar 0 0
      dsimp only at hh_bump
      cases hf : findRightmostPred? isRaisableSymH r.1 with
      | none => exact absurd hf hfne
      | some idx =>
        rw [hf] at hh_bump
        rcases hh_bump with ⟨hlt, hnext⟩
        have hstep0 : psiSymAugRunTo [.northWest] 0 0 = ([⟨.downRais, .striped⟩], 1, 0) := rfl
        rw [hstep0]
        dsimp only
        change _ = some ((psiSymAugRunTo wBar 1 0).1 ++ [⟨.downRais, .striped⟩])
        rw [hnext]
        simp only [raiseSymStep, hf]
        rw [List.getElem?_eq_getElem hlt]
    | west =>
      have hh_pos : 0 < r.1.countP isRaisableSymH := by
        have h1 := hdisp.1
        have hd0 : (wordDisp SymTandemStep.toVec [.west]).1 = -1 := by decide
        dsimp only at h1
        rw [hd0] at h1
        omega
      have hfne : findRightmostPred? isRaisableSymH r.1 ≠ none := by
        intro hnone
        have hall := (findRightmostPred?_eq_none_iff _ _).mp hnone
        have hz : r.1.countP isRaisableSymH = 0 := List.countP_eq_zero.mpr fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy; simp [hall j hj]
        omega
      have hh_bump := psiSymAugRunTo_succ_h wBar 0 0
      dsimp only at hh_bump
      cases hf : findRightmostPred? isRaisableSymH r.1 with
      | none => exact absurd hf hfne
      | some idx =>
        rw [hf] at hh_bump
        rcases hh_bump with ⟨hlt, hnext⟩
        have hstep0 : psiSymAugRunTo [.west] 0 0 = ([⟨.downUnrais, .solid⟩], 1, 0) := rfl
        rw [hstep0]
        dsimp only
        change _ = some ((psiSymAugRunTo wBar 1 0).1 ++ [⟨.downUnrais, .solid⟩])
        rw [hnext]
        simp only [raiseSymStep, hf]
        rw [List.getElem?_eq_getElem hlt]

/-- **Agreement (Section 6.3, lines 2772–2773)**: on every 6-step quarter-plane walk `wBar`,
the 6-step raising algorithm `raiseSym` computes `psiSym wBar`. -/
theorem raiseSym_eq_psiSym (wBar : List SymTandemStep) (hwBar : IsSymTandemWord wBar) :
    raiseSym wBar = some (psiSym wBar) := by
  rw [raiseSym_def, raiseSymRun_eq_psiSymAugRunTo wBar hwBar, Option.map_some, psiSym_def]
  congr 1
  exact congrArg Prod.fst (psiSymAugRunTo_map_toBicol wBar 0 0)

private lemma findRightmostPred?_map {α β : Type*} (P : β → Bool) (f : α → β) (xs : List α) :
    findRightmostPred? P (xs.map f) = findRightmostPred? (fun a => P (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [findRightmostPred?_cons, ih]

/-- On pure-$S_1$ walks `wBar.map SymTandemStep.ofTandemStep`, `raiseSymRun` agrees step-by-step
with `raise3Run` coloured `solid`. -/
theorem raiseSymRun_map_ofTandemStep (wBar : List TandemStep) :
    raiseSymRun (wBar.map SymTandemStep.ofTandemStep) =
      (raise3Run wBar).map fun tr => tr.word.map fun l => ⟨l, .solid⟩ := by
  induction wBar using List.reverseRecOn with
  | nil => simp [Raise3Trace.empty_word]
  | append_singleton wBar a ih =>
    rw [List.map_append, List.map_singleton, raiseSymRun_step, raise3Run_step, ih]
    cases raise3Run wBar with
    | none => rfl
    | some tr =>
      simp only [Option.bind_some, Option.map_some]
      cases a with
      | north => simp [raiseSymStep]
      | southEast =>
        rw [SymTandemStep.ofTandemStep_southEast, raise3Step_southEast]
        simp only [raiseSymStep, findRightmostPred?_map]
        have hpred : (fun l : Raise3Letter => isRaisableSymV ⟨l, .solid⟩) =
            (fun l => decide (l = .levelRais)) := by
          funext l; cases l <;> rfl
        rw [hpred]
        cases hf : findRightmostPred? (fun l => decide (l = Raise3Letter.levelRais)) tr.word with
        | none => rfl
        | some idx =>
          obtain ⟨hlt, _, hP, _⟩ := findRightmostPred?_split hf
          have htr : tr.word[idx] = .levelRais := of_decide_eq_true hP
          simp [List.getElem?_eq_getElem hlt, htr, raiseSymV, List.map_set]
      | west =>
        rw [SymTandemStep.ofTandemStep_west, raise3Step_west]
        simp only [raiseSymStep, findRightmostPred?_map]
        have hpred : (fun l : Raise3Letter => isRaisableSymH ⟨l, .solid⟩) =
            (fun l => decide (l = .downRais)) := by
          funext l; cases l <;> rfl
        rw [hpred]
        cases hf : findRightmostPred? (fun l => decide (l = Raise3Letter.downRais)) tr.word with
        | none => rfl
        | some idx =>
          obtain ⟨hlt, _, hP, _⟩ := findRightmostPred?_split hf
          have htr : tr.word[idx] = .downRais := of_decide_eq_true hP
          simp [List.getElem?_eq_getElem hlt, htr, raiseSymH, List.map_set]

/-- **Agreement (`sixsteps.tex`, lines 2644, 2658–2669)**: on every quarter-plane 1-tandem walk
`wBar`, the 3-step raising algorithm `raise3` succeeds and computes `psi1 wBar`. -/
theorem raise3_eq_psi1 (wBar : List TandemStep) (hwBar : IsTandemWord wBar) :
    raise3 wBar = some (psi1 wBar) := by
  have hsym := raiseSym_eq_psiSym (wBar.map SymTandemStep.ofTandemStep)
    ((isSymTandemWord_map_ofTandemStep wBar).mpr hwBar)
  rw [raiseSym_def, raiseSymRun_map_ofTandemStep, Option.map_map, psiSym_map_ofTandemStep] at hsym
  cases h3 : raise3Run wBar with
  | none => rw [h3] at hsym; simp at hsym
  | some tr =>
    rw [h3] at hsym
    simp only [Option.map_some, Option.some.injEq, List.map_map, Function.comp_def,
      RaiseSymLetter.toBicol_mk] at hsym
    have hword : tr.word.map Raise3Letter.toMotzkin = psi1 wBar := by
      have hm := congrArg (List.map BicolMotzkinStep.step) hsym
      simpa [List.map_map, Function.comp_def] using hm
    simp [raise3_def, h3, hword]

/-- Worked verification on `exMixedSymTandem` (`n = 4`): `raiseSym` recovers `exMixedBicol`. -/
theorem exMixed_raiseSym_eq : raiseSym exMixedSymTandem = some exMixedBicol := by decide

/-- Worked verification on `figRaisingEg` embedded into $S_{1,\mathrm{sym}}$: `raiseSym` produces
`psi1 figRaisingEg` coloured `solid`. -/
theorem figRaisingEg_raiseSym_eq :
    raiseSym (figRaisingEg.map SymTandemStep.ofTandemStep) =
      some ((psi1 figRaisingEg).map fun m => ⟨m, .solid⟩) := by
  decide

end Papers.arxiv_1810_04117

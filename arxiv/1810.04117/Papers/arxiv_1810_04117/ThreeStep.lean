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

public import Papers.arxiv_1810_04117.Parameters

/-!
# The Three-Step Model ($p = 1$), Local Reversibility, and Motzkin Enumeration
(`arXiv:1810.04117`, Section 2)

Formalizes the Section 2 three-step transducer model $\phi$ and $\psi$ between half-plane 1-tandem
walks $\mathcal{H}$ (equivalently Motzkin walks $\mathcal{M}$) and quarter-plane 1-tandem walks
$\mathcal{Q}$ (equivalently restricted Yamanouchi words $\mathcal{Y}_3$), together with
fixed-length `DecidablePred` and `Fintype` infrastructure, counter `(0, 0)` characterizations for
both general $p \ge 1$ and $p = 1$, Motzkin enumeration for $\mathcal{Q}(n)$ and
$\mathcal{Y}_3(n)$, and verification of Example 1.

## Main declarations

- **Fixed-length word languages and decidability**:
  - `listLengthEquivFinFun`, `fixedLengthPredEquivFinFun`, `instFintypeFixedLengthSubtype`
  - `instDecidablePredIsMotzkinWord`, `instDecidablePredIsTandemWord`,
    `instDecidablePredIsHalfPlaneTandemWord`, `instDecidablePredIsYamanouchiWord`,
    `instDecidablePredIsSymTandemWord`, `instDecidablePredIsBicolMotzkinWord`,
    `instDecidablePredIsLukasiewiczWord`, `instDecidablePredIsPTandemWord`
- **Local and global reversibility for the 3-step maps `phi1` and `psi1`**:
  - `phi1Step_eq_none_iff`, `psi1Step_phi1Step`, `phi1Step_psi1Step`, `phi1StepEquiv`
  - `psi1RunTo_phi1RunFrom`, `phi1RunFrom_psi1RunTo`
- **Counter `(0, 0)` iff characterizations**:
  - `lrRunFrom_eq_some_nil_iff`, `exists_lrRunFrom_eq_some_nil_iff`, `rlRunTo_snd_eq_nil_iff`
  - `phi1RunFrom_eq_some_zero_iff`, `phi1RunFrom_end_eq_zero_iff`, `psi1RunTo_snd_eq_zero_iff`
- **Explicit $p = 1$ bijections and Motzkin enumeration**:
  - `phi1_of_isMotzkinWord`, `psi1_of_isTandemWord`
  - `motzkinEquivTandem`, `halfPlaneTandemEquivTandem`, `motzkinEquivYamanouchi`
  - `card_tandemWord`, `card_yamanouchiWord`
- **Worked example and discrepancy witness**:
  - `ex1_isMotzkinWord`, `ex1_isYamanouchiWord`, `ex1_equiv_check`
  - `ex1_l1_suffix_ordinate_min`, `ex1_l2_suffix_ordinate_drops`, `ex1_abscissa_counterexample`

## Source correspondence

- `sixsteps.tex`, Section 2 (lines 857–1246): `phi1StepEquiv`, `psi1RunTo_phi1RunFrom`,
  `phi1RunFrom_psi1RunTo`, `phi1RunFrom_eq_some_zero_iff`, `psi1RunTo_snd_eq_zero_iff`,
  `motzkinEquivTandem`, `halfPlaneTandemEquivTandem`, `motzkinEquivYamanouchi`,
  `ex1_isMotzkinWord`, `ex1_isYamanouchiWord`, `ex1_equiv_check`,
  `ex1_l1_suffix_ordinate_min`, `ex1_l2_suffix_ordinate_drops`, `ex1_abscissa_counterexample`.

## Formalization notes

In Example 1 (`sixsteps.tex`, line 1244), the suffix lower-bound observation writes `"abscissa"`
(`x`-coordinate) instead of `"ordinate"` (`y`-coordinate): at the `(L1)` position `i = 16`, vertex
`19` has `x`-coordinate `3 < 4` (strictly below vertex `16`), whereas at the `(L2)` position
`i = 10`, all suffix vertices `10 ≤ j ≤ 25` stay at `x ≥ 3` (`ex1_abscissa_counterexample`). The
property holds verbatim for the ordinate (`ex1_l1_suffix_ordinate_min`,
`ex1_l2_suffix_ordinate_drops`).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### DecidablePred and Fintype helpers for fixed-length word languages -/

/-- Canonical equivalence between length-`n` lists on `α` and functions `Fin n → α`. -/
def listLengthEquivFinFun {α : Type*} (n : ℕ) :
    { w : List α // w.length = n } ≃ (Fin n → α) where
  toFun w i := w.1[i.1]'(by have := w.2; omega)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := by
    ext1
    apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2
      simp
  right_inv f := by
    ext i
    simp

@[simp] theorem listLengthEquivFinFun_apply {α : Type*} (n : ℕ)
    (w : { w : List α // w.length = n }) (i : Fin n) :
    listLengthEquivFinFun n w i = w.1[i.1]'(by have := w.2; omega) := rfl

@[simp] theorem listLengthEquivFinFun_symm_apply {α : Type*} (n : ℕ) (f : Fin n → α) :
    ((listLengthEquivFinFun n).symm f).1 = List.ofFn f := rfl

/-- Equivalence between length-`n` words satisfying `P` and functions `Fin n → α` whose
associated list satisfies `P`. -/
def fixedLengthPredEquivFinFun {α : Type*} (n : ℕ) (P : List α → Prop) :
    { w : List α // w.length = n ∧ P w } ≃ { f : Fin n → α // P (List.ofFn f) } where
  toFun w :=
    ⟨listLengthEquivFinFun n ⟨w.1, w.2.1⟩, by
      have heq : List.ofFn (listLengthEquivFinFun n ⟨w.1, w.2.1⟩) = w.1 := by
        apply List.ext_getElem
        · simp [w.2.1]
        · intro i hi1 hi2
          simp
      rw [heq]
      exact w.2.2⟩
  invFun f := ⟨List.ofFn f.1, List.length_ofFn, f.2⟩
  left_inv w := by
    ext1
    apply List.ext_getElem
    · simp [w.2.1]
    · intro i hi1 hi2
      simp
  right_inv f := by
    ext i
    simp

@[simp] theorem fixedLengthPredEquivFinFun_apply_val {α : Type*} (n : ℕ) (P : List α → Prop)
    (w : { w : List α // w.length = n ∧ P w }) (i : Fin n) :
    (fixedLengthPredEquivFinFun n P w).1 i = w.1[i.1]'(by have := w.2.1; omega) := rfl

@[simp] theorem fixedLengthPredEquivFinFun_symm_apply_val {α : Type*} (n : ℕ)
    (P : List α → Prop) (f : { f : Fin n → α // P (List.ofFn f) }) :
    ((fixedLengthPredEquivFinFun n P).symm f).1 = List.ofFn f.1 := rfl

/-- Scoped `Fintype` instance for `{ w : List α // w.length = n ∧ P w }` via `Fin n → α`. -/
scoped instance instFintypeFixedLengthSubtype {α : Type*} [Fintype α] (n : ℕ) (P : List α → Prop)
    [DecidablePred P] : Fintype { w : List α // w.length = n ∧ P w } :=
  Fintype.ofEquiv { f : Fin n → α // P (List.ofFn f) }
    (fixedLengthPredEquivFinFun n P).symm

/-- Scoped `Fintype` instance for `{ w : List α // w.length = n }` via `Fin n → α`. -/
scoped instance instFintypeFixedLength {α : Type*} [Fintype α] (n : ℕ) :
    Fintype { w : List α // w.length = n } :=
  Fintype.ofEquiv (Fin n → α) (listLengthEquivFinFun n).symm

/-- Decidability of `IsMotzkinWord`. -/
instance instDecidablePredIsMotzkinWord : DecidablePred IsMotzkinWord := fun w =>
  decidable_of_iff'
    (letterCount w .up = letterCount w .down ∧
      ∀ k ≤ w.length, letterCount (w.take k) .down ≤ letterCount (w.take k) .up)
    ((isMotzkinWord_iff w).trans
      (and_congr_right fun _ => forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsTandemWord`. -/
instance instDecidablePredIsTandemWord : DecidablePred IsTandemWord := fun w =>
  decidable_of_iff'
    (∀ k ≤ w.length,
      letterCount (w.take k) .west ≤ letterCount (w.take k) .southEast ∧
        letterCount (w.take k) .southEast ≤ letterCount (w.take k) .north)
    ((isTandemWord_iff w).trans (forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsHalfPlaneTandemWord`. -/
instance instDecidablePredIsHalfPlaneTandemWord : DecidablePred IsHalfPlaneTandemWord := fun w =>
  decidable_of_iff'
    (letterCount w .north = letterCount w .southEast ∧
      ∀ k ≤ w.length, letterCount (w.take k) .southEast ≤ letterCount (w.take k) .north)
    ((isHalfPlaneTandemWord_iff w).trans
      (and_congr_right fun _ => forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsYamanouchiWord`. -/
instance instDecidablePredIsYamanouchiWord : DecidablePred IsYamanouchiWord := fun w =>
  decidable_of_iff'
    (∀ k ≤ w.length,
      letterCount (w.take k) .three ≤ letterCount (w.take k) .two ∧
        letterCount (w.take k) .two ≤ letterCount (w.take k) .one)
    ((isYamanouchiWord_iff w).trans (forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsSymTandemWord`. -/
instance instDecidablePredIsSymTandemWord : DecidablePred IsSymTandemWord := fun w =>
  decidable_of_iff'
    (∀ k ≤ w.length,
      letterCount (w.take k) .southEast + letterCount (w.take k) .south ≤
        letterCount (w.take k) .north + letterCount (w.take k) .northWest ∧
      letterCount (w.take k) .west + letterCount (w.take k) .northWest ≤
        letterCount (w.take k) .southEast + letterCount (w.take k) .east)
    ((isSymTandemWord_iff w).trans (forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsBicolMotzkinWord`. -/
instance instDecidablePredIsBicolMotzkinWord : DecidablePred IsBicolMotzkinWord := fun w =>
  decidable_of_iff'
    (letterCount w ⟨.up, .solid⟩ + letterCount w ⟨.up, .striped⟩ =
        letterCount w ⟨.down, .solid⟩ + letterCount w ⟨.down, .striped⟩ ∧
      ∀ k ≤ w.length,
        letterCount (w.take k) ⟨.down, .solid⟩ + letterCount (w.take k) ⟨.down, .striped⟩ ≤
          letterCount (w.take k) ⟨.up, .solid⟩ + letterCount (w.take k) ⟨.up, .striped⟩)
    ((isBicolMotzkinWord_iff w).trans
      (and_congr_right fun _ => forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsLukasiewiczWord`. -/
instance instDecidablePredIsLukasiewiczWord {p : ℕ} : DecidablePred (@IsLukasiewiczWord p) :=
  fun w =>
    decidable_of_iff'
      (wordHeight LukasiewiczStep.toInt w = 0 ∧
        ∀ k ≤ w.length, 0 ≤ wordHeight LukasiewiczStep.toInt (w.take k))
      ((isLukasiewiczWord_iff w).trans
        (and_congr_right fun _ => forall_isPrefix_iff_forall_take _ w))

/-- Decidability of `IsPTandemWord`. -/
instance instDecidablePredIsPTandemWord {p : ℕ} : DecidablePred (@IsPTandemWord p) := fun w =>
  decidable_of_iff'
    (∀ k ≤ w.length,
      (wordDisp PTandemStep.toVec (w.take k)).1 ≥ 0 ∧
        (wordDisp PTandemStep.toVec (w.take k)).2 ≥ 0)
    ((isPTandemWord_iff w).trans (forall_isPrefix_iff_forall_take _ w))

/-! ### Local and global reversibility for the 3-step maps `phi1` and `psi1` -/

/-- `phi1Step m h v` fails with `none` (transition `(DE)`) iff `(m, h, v) = (.down, 0, 0)`. -/
theorem phi1Step_eq_none_iff (m : MotzkinStep) (h v : ℕ) :
    phi1Step m h v = none ↔ m = .down ∧ h = 0 ∧ v = 0 := by
  cases m with
  | up => simp
  | level => cases v <;> simp
  | down => cases h <;> cases v <;> simp

/-- Local reversibility: `psi1Step` is the exact left inverse of `phi1Step` whenever `phi1Step`
succeeds. -/
theorem psi1Step_phi1Step (m : MotzkinStep) (h v : ℕ) {h' v' : ℕ} {a : TandemStep}
    (hs : phi1Step m h v = some (h', v', a)) :
    psi1Step a h' v' = (m, h, v) := by
  cases m with
  | up =>
    simp only [phi1Step_up, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    simp
  | level =>
    cases v with
    | zero =>
      simp only [phi1Step_level_zero, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      simp
    | succ v =>
      simp only [phi1Step_level_succ, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      simp
  | down =>
    cases h with
    | zero =>
      cases v with
      | zero => simp at hs
      | succ v =>
        simp only [phi1Step_down_zero_succ, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        simp
    | succ h =>
      simp only [phi1Step_down_succ, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      simp

/-- Local reversibility: `phi1Step` is the exact left inverse of `psi1Step`. -/
theorem phi1Step_psi1Step (a : TandemStep) (h v : ℕ) :
    phi1Step (psi1Step a h v).1 (psi1Step a h v).2.1 (psi1Step a h v).2.2 = some (h, v, a) := by
  cases a with
  | north => cases v <;> simp
  | southEast => cases h <;> simp
  | west => simp

/-- Explicit local partition bijection
$(\Sigma_1 \times \mathbb{N} \times \mathbb{N}) \setminus \{(-1, 0, 0)\}
\simeq \mathbb{N} \times \mathbb{N} \times S_1$ induced by the 3-step transitions
`(U1)`–`(D2)` and `(1L)`–`(3D)`. -/
def phi1StepEquiv :
    { x : MotzkinStep × ℕ × ℕ // x ≠ (.down, 0, 0) } ≃ ℕ × ℕ × TandemStep where
  toFun x :=
    match h : phi1Step x.1.1 x.1.2.1 x.1.2.2 with
    | some y => y
    | none =>
      False.elim (x.2 (by
        have hnone := (phi1Step_eq_none_iff x.1.1 x.1.2.1 x.1.2.2).mp h
        rcases x with ⟨⟨m, h0, v0⟩, hx⟩
        obtain ⟨rfl, rfl, rfl⟩ := hnone
        rfl))
  invFun y :=
    let res := psi1Step y.2.2 y.1 y.2.1
    ⟨(res.1, res.2.1, res.2.2), fun h => by
      have hlr := phi1Step_psi1Step y.2.2 y.1 y.2.1
      have h1 : res.1 = .down := congrArg Prod.fst h
      have h23 := congrArg Prod.snd h
      have h2 : res.2.1 = 0 := congrArg Prod.fst h23
      have h3 : res.2.2 = 0 := congrArg Prod.snd h23
      have hnone : phi1Step res.1 res.2.1 res.2.2 = none :=
        (phi1Step_eq_none_iff res.1 res.2.1 res.2.2).mpr ⟨h1, h2, h3⟩
      change phi1Step res.1 res.2.1 res.2.2 = some y at hlr
      rw [hnone] at hlr
      cases hlr⟩
  left_inv x := by
    ext1
    dsimp only
    split
    · next y hy => exact psi1Step_phi1Step x.1.1 x.1.2.1 x.1.2.2 hy
    · next hnone =>
      exact False.elim (x.2 (by
        have h' := (phi1Step_eq_none_iff x.1.1 x.1.2.1 x.1.2.2).mp hnone
        rcases x with ⟨⟨m, h0, v0⟩, hx⟩
        obtain ⟨rfl, rfl, rfl⟩ := h'
        rfl))
  right_inv y := by
    dsimp only
    split
    · next z hz =>
      rw [phi1Step_psi1Step y.2.2 y.1 y.2.1] at hz
      exact Option.some.inj hz.symm
    · next hnone =>
      rw [phi1Step_psi1Step y.2.2 y.1 y.2.1] at hnone
      cases hnone

@[simp] theorem phi1StepEquiv_symm_apply_val (y : ℕ × ℕ × TandemStep) :
    (phi1StepEquiv.symm y).1 = psi1Step y.2.2 y.1 y.2.1 := rfl

/-- `phi1StepEquiv` agrees with `phi1Step` on every non-error triple. -/
theorem phi1StepEquiv_apply_eq_some
    (x : { x : MotzkinStep × ℕ × ℕ // x ≠ (.down, 0, 0) }) :
    some (phi1StepEquiv x) = phi1Step x.1.1 x.1.2.1 x.1.2.2 := by
  have hl := congrArg Subtype.val (phi1StepEquiv.symm_apply_apply x)
  rw [phi1StepEquiv_symm_apply_val] at hl
  have hstep := phi1Step_psi1Step (phi1StepEquiv x).2.2 (phi1StepEquiv x).1 (phi1StepEquiv x).2.1
  rw [hl] at hstep
  exact hstep.symm

/-- General state-preserving round-trip for `psi1RunTo` after `phi1RunFrom`. -/
theorem psi1RunTo_phi1RunFrom (w : List MotzkinStep) {h₀ v₀ : ℕ}
    {wBar : List TandemStep} {hₙ vₙ : ℕ}
    (h : phi1RunFrom w h₀ v₀ = some (wBar, hₙ, vₙ)) :
    psi1RunTo wBar hₙ vₙ = (w, h₀, v₀) := by
  induction w generalizing h₀ v₀ wBar with
  | nil =>
    simp only [phi1RunFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | cons m w ih =>
    rw [phi1RunFrom_cons] at h
    cases h1 : phi1Step m h₀ v₀ with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rcases s1 with ⟨h₁, v₁, a⟩
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : phi1RunFrom w h₁ v₁ with
      | none => rw [h2] at h; simp at h
      | some s2 =>
        rcases s2 with ⟨wBar', h₂, v₂⟩
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [psi1RunTo_cons, ih h2, psi1Step_phi1Step m h₀ v₀ h1]

/-- General state-preserving round-trip for `phi1RunFrom` after `psi1RunTo`. -/
theorem phi1RunFrom_psi1RunTo (wBar : List TandemStep) (hₙ vₙ : ℕ) :
    let res := psi1RunTo wBar hₙ vₙ
    phi1RunFrom res.1 res.2.1 res.2.2 = some (wBar, hₙ, vₙ) := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih =>
    dsimp only [psi1RunTo_cons] at ih ⊢
    rw [phi1RunFrom_cons]
    have hstep := phi1Step_psi1Step a (psi1RunTo wBar hₙ vₙ).2.1 (psi1RunTo wBar hₙ vₙ).2.2
    rw [hstep]
    simp only [Option.bind_some]
    rw [ih]
    rfl

/-- If `phi1RunFrom w 0 0 = some (wBar, 0, 0)`, then `psi1 wBar = w`. -/
theorem psi1_phi1_eq_of_end_eq (w : List MotzkinStep) {wBar : List TandemStep}
    (h : phi1RunFrom w 0 0 = some (wBar, 0, 0)) : psi1 wBar = w := by
  rw [psi1_def, psi1RunTo_phi1RunFrom w h]

/-- If `(psi1RunTo wBar 0 0).2 = (0, 0)`, then `phi1 (psi1 wBar) = some wBar`. -/
theorem phi1_psi1_eq_of_end_eq (wBar : List TandemStep)
    (h : (psi1RunTo wBar 0 0).2 = (0, 0)) : phi1 (psi1 wBar) = some wBar := by
  have hrun := phi1RunFrom_psi1RunTo wBar 0 0
  have h1 : (psi1RunTo wBar 0 0).2.1 = 0 := congrArg Prod.fst h
  have h2 : (psi1RunTo wBar 0 0).2.2 = 0 := congrArg Prod.snd h
  change phi1RunFrom (psi1 wBar) (psi1RunTo wBar 0 0).2.1 (psi1RunTo wBar 0 0).2.2 =
    some (wBar, 0, 0) at hrun
  rw [h1, h2] at hrun
  exact phi1_eq_some_of_phi1RunFrom hrun

/-! ### Counter `(0, 0)` iff characterizations for general `p ≥ 1` and `p = 1` -/

private lemma wordHeight_map_equivMotzkinStep_symm (u : List MotzkinStep) :
    wordHeight LukasiewiczStep.toInt (u.map LukasiewiczStep.equivMotzkinStep.symm) =
      wordHeight MotzkinStep.toInt u := by
  induction u with
  | nil => simp
  | cons s u ih =>
    simp only [List.map_cons, wordHeight_cons, ih]
    have hs := LukasiewiczStep.toInt_equivMotzkinStep (LukasiewiczStep.equivMotzkinStep.symm s)
    simp only [Equiv.apply_symm_apply] at hs
    rw [hs]

private lemma wordHeight_map_equivMotzkinStep (u : List (LukasiewiczStep 1)) :
    wordHeight MotzkinStep.toInt (u.map LukasiewiczStep.equivMotzkinStep) =
      wordHeight LukasiewiczStep.toInt u := by
  induction u with
  | nil => simp
  | cons s u ih =>
    simp only [List.map_cons, wordHeight_cons, ih, LukasiewiczStep.toInt_equivMotzkinStep]

theorem isLukasiewiczWord_map_equivMotzkinStep_symm (w : List MotzkinStep) :
    IsLukasiewiczWord (w.map LukasiewiczStep.equivMotzkinStep.symm) ↔ IsMotzkinWord w := by
  rw [isLukasiewiczWord_iff, isMotzkinWord_iff_wordHeight]
  constructor
  · rintro ⟨htot, hpref⟩
    refine ⟨(wordHeight_map_equivMotzkinStep_symm w).symm.trans htot, fun u hu => ?_⟩
    rw [← wordHeight_map_equivMotzkinStep_symm u]
    exact hpref _ ((isPrefix_map_iff _ _ _).mpr ⟨u, hu, rfl⟩)
  · rintro ⟨htot, hpref⟩
    refine ⟨(wordHeight_map_equivMotzkinStep_symm w).trans htot, fun u hu => ?_⟩
    obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff _ _ _).mp hu
    rw [wordHeight_map_equivMotzkinStep_symm]
    exact hpref w' hw'

theorem isMotzkinWord_map_equivMotzkinStep (w : List (LukasiewiczStep 1)) :
    IsMotzkinWord (w.map LukasiewiczStep.equivMotzkinStep) ↔ IsLukasiewiczWord w := by
  rw [isLukasiewiczWord_iff, isMotzkinWord_iff_wordHeight]
  constructor
  · rintro ⟨htot, hpref⟩
    refine ⟨(wordHeight_map_equivMotzkinStep w).symm.trans htot, fun u hu => ?_⟩
    rw [← wordHeight_map_equivMotzkinStep u]
    exact hpref _ ((isPrefix_map_iff _ _ _).mpr ⟨u, hu, rfl⟩)
  · rintro ⟨htot, hpref⟩
    refine ⟨(wordHeight_map_equivMotzkinStep w).trans htot, fun u hu => ?_⟩
    obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff _ _ _).mp hu
    rw [wordHeight_map_equivMotzkinStep]
    exact hpref w' hw'

private lemma wordDisp_map_equivTandemStep (u : List (PTandemStep 1)) :
    wordDisp TandemStep.toVec (u.map PTandemStep.equivTandemStep) =
      wordDisp PTandemStep.toVec u := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

private lemma wordDisp_map_equivTandemStep_symm (u : List TandemStep) :
    wordDisp PTandemStep.toVec (u.map PTandemStep.equivTandemStep.symm) =
      wordDisp TandemStep.toVec u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, wordDisp_cons, ih]
    have ha := PTandemStep.toVec_equivTandemStep (PTandemStep.equivTandemStep.symm a)
    simp only [Equiv.apply_symm_apply] at ha
    rw [ha]

theorem isTandemWord_map_equivTandemStep (wBar : List (PTandemStep 1)) :
    IsTandemWord (wBar.map PTandemStep.equivTandemStep) ↔ IsPTandemWord wBar := by
  rw [isTandemWord_iff_wordDisp, isPTandemWord_iff]
  constructor
  · intro h u hu
    rw [← wordDisp_map_equivTandemStep u]
    exact h _ ((isPrefix_map_iff _ _ _).mpr ⟨u, hu, rfl⟩)
  · intro h u hu
    obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff _ _ _).mp hu
    rw [wordDisp_map_equivTandemStep]
    exact h w' hw'

theorem isPTandemWord_map_equivTandemStep_symm (wBar : List TandemStep) :
    IsPTandemWord (wBar.map PTandemStep.equivTandemStep.symm) ↔ IsTandemWord wBar := by
  rw [isTandemWord_iff_wordDisp, isPTandemWord_iff]
  constructor
  · intro h u hu
    rw [← wordDisp_map_equivTandemStep_symm u]
    exact h _ ((isPrefix_map_iff _ _ _).mpr ⟨u, hu, rfl⟩)
  · intro h u hu
    obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff _ _ _).mp hu
    rw [wordDisp_map_equivTandemStep_symm]
    exact h w' hw'

/-- Characterization of successful LR runs terminating at empty stack and zero counter:
`lrRunFrom w [] 0 = some (wBar, [], 0)` iff `w` is a $p$-Łukasiewicz word and `phiP w = some wBar`.
-/
theorem lrRunFrom_eq_some_nil_iff {p : ℕ} {w : List (LukasiewiczStep p)}
    {wBar : List (PTandemStep p)} :
    lrRunFrom w [] 0 = some (wBar, [], 0) ↔ IsLukasiewiczWord w ∧ phiP w = some wBar := by
  constructor
  · intro h
    refine ⟨?_, phiP_eq_some_of_lrRunFrom h⟩
    have htr : lrTrace w w.length = some (wBar, [], 0) := by
      rwa [lrTrace_of_ge w le_rfl]
    have ⟨_, _, htot, _⟩ := lrTrace_invariants w w.length le_rfl htr
    rw [List.take_of_length_le le_rfl] at htot
    refine (isLukasiewiczWord_iff w).mpr ⟨by simpa using htot, fun w' hw' => ?_⟩
    rw [List.prefix_iff_eq_take.mp hw']
    obtain ⟨wBar', H', v', htrk, _, _⟩ := lrTrace_mono w hw'.length_le htr
    have ⟨_, _, htk, _⟩ := lrTrace_invariants w w'.length hw'.length_le htrk
    omega
  · rintro ⟨hw, hphi⟩
    obtain ⟨wBar', hrun, _⟩ := phiP_of_isLukasiewiczWord hw
    have hphi' : phiP w = some wBar' := phiP_eq_some_of_lrRunFrom hrun
    rw [hphi] at hphi'
    obtain rfl := Option.some.inj hphi'
    exact hrun

/-- Existential counter-`(ε, 0)` characterization for `lrRunFrom`. -/
theorem exists_lrRunFrom_eq_some_nil_iff {p : ℕ} (w : List (LukasiewiczStep p)) :
    (∃ wBar, lrRunFrom w [] 0 = some (wBar, [], 0)) ↔ IsLukasiewiczWord w := by
  constructor
  · rintro ⟨wBar, h⟩
    exact ((lrRunFrom_eq_some_nil_iff).mp h).1
  · intro hw
    obtain ⟨wBar, hrun, _⟩ := phiP_of_isLukasiewiczWord hw
    exact ⟨wBar, hrun⟩

/-- Given a successful LR run `lrRunFrom w [] 0 = some (wBar, H, v)`, the final generalized
counter `(H, v)` is `([], 0)` iff `w` is a $p$-Łukasiewicz word. -/
theorem lrRunFrom_end_eq_nil_iff {p : ℕ} {w : List (LukasiewiczStep p)}
    {wBar : List (PTandemStep p)} {H : List (StackLetter p)} {v : ℕ}
    (h : lrRunFrom w [] 0 = some (wBar, H, v)) :
    (H, v) = ([], 0) ↔ IsLukasiewiczWord w := by
  constructor
  · intro heq
    have h1 : H = [] := congrArg Prod.fst heq
    have h2 : v = 0 := congrArg Prod.snd heq
    subst h1 h2
    exact ((lrRunFrom_eq_some_nil_iff).mp h).1
  · intro hw
    obtain ⟨wBar', hrun, _⟩ := phiP_of_isLukasiewiczWord hw
    rw [h] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    exact Prod.ext hrun.2.1 hrun.2.2

/-- Characterization of RL runs terminating at empty stack and zero counter (`1 ≤ p`):
`(rlRunTo hp wBar [] 0).2 = ([], 0)` iff `wBar` is a quarter-plane $p$-tandem word. -/
theorem rlRunTo_snd_eq_nil_iff {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    (rlRunTo hp wBar [] 0).2 = ([], 0) ↔ IsPTandemWord wBar := by
  constructor
  · intro hend
    have hrun := lrRunFrom_rlRunTo hp wBar [] 0
    have h1 : (rlRunTo hp wBar [] 0).2.1 = [] := congrArg Prod.fst hend
    have h2 : (rlRunTo hp wBar [] 0).2.2 = 0 := congrArg Prod.snd hend
    change lrRunFrom (psiP hp wBar) (rlRunTo hp wBar [] 0).2.1 (rlRunTo hp wBar [] 0).2.2 =
      some (wBar, [], 0) at hrun
    rw [h1, h2] at hrun
    have hwk : IsLukasiewiczWord (psiP hp wBar) := (lrRunFrom_eq_some_nil_iff.mp hrun).1
    obtain ⟨wBar', hrun', hpt, _⟩ := phiP_of_isLukasiewiczWord hwk
    rw [hrun] at hrun'
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
    obtain rfl := hrun'.1
    exact hpt
  · intro hwBar
    exact (psiP_of_isPTandemWord hp hwBar).1

/-- Characterization of 3-step forward runs terminating at `(0, 0)`:
`(∃ wBar, phi1RunFrom w 0 0 = some (wBar, 0, 0))` iff `w` is a Motzkin word. -/
theorem phi1RunFrom_eq_some_zero_iff (w : List MotzkinStep) :
    (∃ wBar, phi1RunFrom w 0 0 = some (wBar, 0, 0)) ↔ IsMotzkinWord w := by
  have hrel := phi1RunFrom_eq_lrRunFrom w 0 0
  simp only [List.replicate_zero] at hrel
  constructor
  · rintro ⟨wBar, hwBar⟩
    rw [← hrel] at hwBar
    cases hlr : lrRunFrom (w.map LukasiewiczStep.equivMotzkinStep.symm) [] 0 with
    | none => rw [hlr] at hwBar; simp at hwBar
    | some x =>
      rcases x with ⟨wBar₁, H, v⟩
      rw [hlr] at hwBar
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hwBar
      rcases hwBar with ⟨_, hlen, hv⟩
      have hH : H = [] := List.length_eq_zero_iff.mp hlen
      subst hH hv
      exact (isLukasiewiczWord_map_equivMotzkinStep_symm w).mp
        ((lrRunFrom_eq_some_nil_iff).mp hlr).1
  · intro hw
    have hwk := (isLukasiewiczWord_map_equivMotzkinStep_symm w).mpr hw
    obtain ⟨wBar₁, hrun, _⟩ := phiP_of_isLukasiewiczWord hwk
    refine ⟨wBar₁.map PTandemStep.equivTandemStep, ?_⟩
    rw [← hrel, hrun]
    rfl

/-- Given a successful 3-step forward run `phi1RunFrom w 0 0 = some (wBar, h, v)`, the final
counter `(h, v)` is `(0, 0)` iff `w` is a Motzkin word. -/
theorem phi1RunFrom_end_eq_zero_iff {w : List MotzkinStep} {wBar : List TandemStep} {h v : ℕ}
    (hr : phi1RunFrom w 0 0 = some (wBar, h, v)) :
    (h, v) = (0, 0) ↔ IsMotzkinWord w := by
  constructor
  · intro heq
    have h1 : h = 0 := congrArg Prod.fst heq
    have h2 : v = 0 := congrArg Prod.snd heq
    subst h1 h2
    exact (phi1RunFrom_eq_some_zero_iff w).mp ⟨wBar, hr⟩
  · intro hw
    obtain ⟨wBar', hwBar'⟩ := (phi1RunFrom_eq_some_zero_iff w).mpr hw
    rw [hr] at hwBar'
    simp only [Option.some.injEq, Prod.mk.injEq] at hwBar'
    exact Prod.ext hwBar'.2.1 hwBar'.2.2

/-- Characterization of 3-step backward runs terminating at `(0, 0)`:
`(psi1RunTo wBar 0 0).2 = (0, 0)` iff `wBar` is a quarter-plane tandem word. -/
theorem psi1RunTo_snd_eq_zero_iff (wBar : List TandemStep) :
    (psi1RunTo wBar 0 0).2 = (0, 0) ↔ IsTandemWord wBar := by
  let wBar₁ := wBar.map PTandemStep.equivTandemStep.symm
  have hmap : wBar₁.map PTandemStep.equivTandemStep = wBar := by
    simp [wBar₁]
  have hrel := psi1RunTo_eq_rlRunTo wBar₁ 0 0
  simp only [List.replicate_zero, hmap] at hrel
  have h21 : (rlRunTo (by omega : 1 ≤ 1) wBar₁ [] 0).2.1.length = (psi1RunTo wBar 0 0).2.1 :=
    congrArg (fun x => x.2.1) hrel
  have h22 : (rlRunTo (by omega : 1 ≤ 1) wBar₁ [] 0).2.2 = (psi1RunTo wBar 0 0).2.2 :=
    congrArg (fun x => x.2.2) hrel
  have heq : (psi1RunTo wBar 0 0).2 = (0, 0) ↔
      (rlRunTo (by omega : 1 ≤ 1) wBar₁ [] 0).2 = ([], 0) := by
    constructor
    · intro h
      have ha : (psi1RunTo wBar 0 0).2.1 = 0 := congrArg Prod.fst h
      have hb : (psi1RunTo wBar 0 0).2.2 = 0 := congrArg Prod.snd h
      rw [← h21, List.length_eq_zero_iff] at ha
      rw [← h22] at hb
      exact Prod.ext ha hb
    · intro h
      have ha : (rlRunTo (by omega : 1 ≤ 1) wBar₁ [] 0).2.1 = [] := congrArg Prod.fst h
      have hb : (rlRunTo (by omega : 1 ≤ 1) wBar₁ [] 0).2.2 = 0 := congrArg Prod.snd h
      have ha' : (psi1RunTo wBar 0 0).2.1 = 0 := by rw [← h21, ha]; rfl
      have hb' : (psi1RunTo wBar 0 0).2.2 = 0 := by rw [← h22, hb]
      exact Prod.ext ha' hb'
  rw [heq, rlRunTo_snd_eq_nil_iff (by omega : 1 ≤ 1) wBar₁]
  exact isPTandemWord_map_equivTandemStep_symm wBar

/-! ### Explicit `p = 1` bijections and Motzkin enumeration -/

/-- Forward direction of the 3-step bijection (`p = 1`): for any Motzkin word `w`, `phi1`
succeeds at counter `(0, 0)`, producing a quarter-plane tandem word `wBar` of the same length
with `letterCount w .down = letterCount wBar .southEast`. -/
theorem phi1_of_isMotzkinWord {w : List MotzkinStep} (hw : IsMotzkinWord w) :
    ∃ wBar, phi1RunFrom w 0 0 = some (wBar, 0, 0) ∧
      IsTandemWord wBar ∧
      wBar.length = w.length ∧
      letterCount w .down = letterCount wBar .southEast := by
  have hwk := (isLukasiewiczWord_map_equivMotzkinStep_symm w).mpr hw
  obtain ⟨wBar₁, hrun, hpt, hlen, _, hdown⟩ := phiP_of_isLukasiewiczWord hwk
  have hrel := phi1RunFrom_eq_lrRunFrom w 0 0
  simp only [List.replicate_zero, hrun, Option.map_some, List.length_nil] at hrel
  refine ⟨wBar₁.map PTandemStep.equivTandemStep, hrel.symm,
    (isTandemWord_map_equivTandemStep wBar₁).mpr hpt, by simpa using hlen, ?_⟩
  have hd1 : letterCount (w.map LukasiewiczStep.equivMotzkinStep.symm)
      (LukasiewiczStep.down 1) = letterCount w .down := by
    rw [letterCount_map_equiv]
    congr 1
  have hd2 : letterCount (wBar₁.map PTandemStep.equivTandemStep) .southEast =
      letterCount wBar₁ .southEast := by
    rw [letterCount_map_equiv]
    simp
  rw [← hd1, hd2, hdown]

/-- Backward direction of the 3-step bijection (`p = 1`): for any quarter-plane tandem word
`wBar`, `psi1RunTo` terminates at `(0, 0)`, producing a Motzkin word `psi1 wBar` of the same
length satisfying `phi1 (psi1 wBar) = some wBar` and
`letterCount (psi1 wBar) .down = letterCount wBar .southEast`. -/
theorem psi1_of_isTandemWord {wBar : List TandemStep} (hwBar : IsTandemWord wBar) :
    (psi1RunTo wBar 0 0).2 = (0, 0) ∧
      IsMotzkinWord (psi1 wBar) ∧
      (psi1 wBar).length = wBar.length ∧
      phi1 (psi1 wBar) = some wBar ∧
      letterCount (psi1 wBar) .down = letterCount wBar .southEast := by
  let wBar₁ := wBar.map PTandemStep.equivTandemStep.symm
  have hmap : wBar₁.map PTandemStep.equivTandemStep = wBar := by simp [wBar₁]
  have hpt : IsPTandemWord wBar₁ := (isPTandemWord_map_equivTandemStep_symm wBar).mpr hwBar
  obtain ⟨_, hwk, hlen, _, _, hdown⟩ := psiP_of_isPTandemWord (by omega : 1 ≤ 1) hpt
  have hend : (psi1RunTo wBar 0 0).2 = (0, 0) :=
    (psi1RunTo_snd_eq_zero_iff wBar).mpr hwBar
  have hpsi : psi1 wBar = (psiP (by omega : 1 ≤ 1) wBar₁).map LukasiewiczStep.equivMotzkinStep := by
    have h := psi1_eq_psiP wBar₁
    rw [hmap] at h
    exact h.symm
  have hmot : IsMotzkinWord (psi1 wBar) := by
    rw [hpsi]
    exact (isMotzkinWord_map_equivMotzkinStep _).mpr hwk
  refine ⟨hend, hmot, by simp [hpsi, hlen, wBar₁], phi1_psi1_eq_of_end_eq wBar hend, ?_⟩
  rw [hpsi, letterCount_map_equiv]
  have heq : LukasiewiczStep.equivMotzkinStep.symm .down = LukasiewiczStep.down 1 := by
    ext; simp
  rw [heq, hdown, letterCount_map_equiv]
  simp

/-- Explicit length-`n` bijection $\mathcal{M}(n) \simeq \mathcal{Q}(n)$ realized by the
3-step maps `phi1` and `psi1`. -/
def motzkinEquivTandem (n : ℕ) :
    { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w } ≃
      { wBar : List TandemStep // wBar.length = n ∧ IsTandemWord wBar } where
  toFun w :=
    ⟨(phi1 w.1).get (by
      obtain ⟨wBar, hrun, _⟩ := phi1_of_isMotzkinWord w.2.2
      have hphi : phi1 w.1 = some wBar := phi1_eq_some_of_phi1RunFrom hrun
      simp [hphi]),
     by
      obtain ⟨wBar, hrun, htd, hlen, _⟩ := phi1_of_isMotzkinWord w.2.2
      have hphi : phi1 w.1 = some wBar := phi1_eq_some_of_phi1RunFrom hrun
      simp [hphi, hlen, w.2.1, htd]⟩
  invFun wBar :=
    ⟨psi1 wBar.1,
     by
      obtain ⟨_, hmot, hlen, _⟩ := psi1_of_isTandemWord wBar.2.2
      exact ⟨hlen.trans wBar.2.1, hmot⟩⟩
  left_inv w := by
    ext1
    obtain ⟨wBar, hrun, _⟩ := phi1_of_isMotzkinWord w.2.2
    have hphi : phi1 w.1 = some wBar := phi1_eq_some_of_phi1RunFrom hrun
    simp only [hphi, Option.get_some]
    exact psi1_phi1_eq_of_end_eq w.1 hrun
  right_inv wBar := by
    ext1
    obtain ⟨_, _, _, hphi, _⟩ := psi1_of_isTandemWord wBar.2.2
    simp only [hphi, Option.get_some]

/-- Applying `motzkinEquivTandem n` agrees with `phi1`. -/
theorem phi1_motzkinEquivTandem (n : ℕ)
    (w : { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w }) :
    phi1 w.1 = some (motzkinEquivTandem n w).1 := by
  obtain ⟨wBar, hrun, _⟩ := phi1_of_isMotzkinWord w.2.2
  have hphi : phi1 w.1 = some wBar := phi1_eq_some_of_phi1RunFrom hrun
  change phi1 w.1 = some ((phi1 w.1).get _)
  simp [hphi]

@[simp] theorem motzkinEquivTandem_symm_apply_val (n : ℕ)
    (wBar : { wBar : List TandemStep // wBar.length = n ∧ IsTandemWord wBar }) :
    ((motzkinEquivTandem n).symm wBar).1 = psi1 wBar.1 := rfl

/-- `motzkinEquivTandem n` preserves the count of down/south-east steps. -/
theorem motzkinEquivTandem_apply_down_count (n : ℕ)
    (w : { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w }) :
    letterCount (motzkinEquivTandem n w).1 .southEast = letterCount w.1 .down := by
  obtain ⟨wBar, hrun, _, _, hdown⟩ := phi1_of_isMotzkinWord w.2.2
  have hphi := phi1_motzkinEquivTandem n w
  have hphi' : phi1 w.1 = some wBar := phi1_eq_some_of_phi1RunFrom hrun
  rw [hphi] at hphi'
  obtain rfl := Option.some.inj hphi'
  exact hdown.symm

/-- Agreement of `motzkinEquivTandem n` with `pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n` on
forward images. -/
theorem motzkinEquivTandem_eq_map_pLukasiewiczEquivPTandem (n : ℕ)
    (w : { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w }) :
    (motzkinEquivTandem n w).1 =
      (pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n
        ⟨w.1.map LukasiewiczStep.equivMotzkinStep.symm,
          by simp [w.2.1], (isLukasiewiczWord_map_equivMotzkinStep_symm _).mpr w.2.2⟩).1.map
        PTandemStep.equivTandemStep := by
  let w₁ : { u : List (LukasiewiczStep 1) // u.length = n ∧ IsLukasiewiczWord u } :=
    ⟨w.1.map LukasiewiczStep.equivMotzkinStep.symm,
      by simp [w.2.1], (isLukasiewiczWord_map_equivMotzkinStep_symm _).mpr w.2.2⟩
  have hget : some (pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n w₁).1 = phiP w₁.1 :=
    Option.some_get _
  have hmap := congrArg (Option.map (List.map PTandemStep.equivTandemStep)) hget
  simp only [Option.map_some] at hmap
  rw [phi1_eq_phiP w.1, phi1_motzkinEquivTandem n w] at hmap
  exact (Option.some.inj hmap).symm

/-- Agreement of `pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n` with `motzkinEquivTandem n` on
forward images. -/
theorem pLukasiewiczEquivPTandem_one_eq_map_motzkinEquivTandem (n : ℕ)
    (w : { w : List (LukasiewiczStep 1) // w.length = n ∧ IsLukasiewiczWord w }) :
    (pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n w).1.map PTandemStep.equivTandemStep =
      (motzkinEquivTandem n
        ⟨w.1.map LukasiewiczStep.equivMotzkinStep,
          by simp [w.2.1], (isMotzkinWord_map_equivMotzkinStep _).mpr w.2.2⟩).1 := by
  let wm : { u : List MotzkinStep // u.length = n ∧ IsMotzkinWord u } :=
    ⟨w.1.map LukasiewiczStep.equivMotzkinStep,
      by simp [w.2.1], (isMotzkinWord_map_equivMotzkinStep _).mpr w.2.2⟩
  have h := (motzkinEquivTandem_eq_map_pLukasiewiczEquivPTandem n wm).symm
  have hwm : wm.1.map LukasiewiczStep.equivMotzkinStep.symm = w.1 := by
    simp [wm]
  have hsub :
      (⟨wm.1.map LukasiewiczStep.equivMotzkinStep.symm,
          by simp [wm.2.1], (isLukasiewiczWord_map_equivMotzkinStep_symm _).mpr wm.2.2⟩ :
        { u : List (LukasiewiczStep 1) // u.length = n ∧ IsLukasiewiczWord u }) = w := by
    ext1; exact hwm
  rw [hsub] at h
  exact h

/-- Agreement of `(motzkinEquivTandem n).symm` with
`(pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n).symm`. -/
theorem motzkinEquivTandem_symm_eq_map_pLukasiewiczEquivPTandem_symm (n : ℕ)
    (wBar : { wBar : List TandemStep // wBar.length = n ∧ IsTandemWord wBar }) :
    ((motzkinEquivTandem n).symm wBar).1 =
      ((pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n).symm
        ⟨wBar.1.map PTandemStep.equivTandemStep.symm,
          by simp [wBar.2.1], (isPTandemWord_map_equivTandemStep_symm _).mpr wBar.2.2⟩).1.map
        LukasiewiczStep.equivMotzkinStep := by
  let wBar₁ : { u : List (PTandemStep 1) // u.length = n ∧ IsPTandemWord u } :=
    ⟨wBar.1.map PTandemStep.equivTandemStep.symm,
      by simp [wBar.2.1], (isPTandemWord_map_equivTandemStep_symm _).mpr wBar.2.2⟩
  have hsymm : ((pLukasiewiczEquivPTandem (by omega : 1 ≤ 1) n).symm wBar₁).1 =
      psiP (by omega : 1 ≤ 1) wBar₁.1 := rfl
  rw [motzkinEquivTandem_symm_apply_val, hsymm, psi1_eq_psiP wBar₁.1]
  have hmap : wBar₁.1.map PTandemStep.equivTandemStep = wBar.1 := by simp [wBar₁]
  rw [hmap]

theorem isHalfPlaneTandemWord_map_equivMotzkinStep_symm (w : List MotzkinStep) :
    IsHalfPlaneTandemWord (w.map TandemStep.equivMotzkinStep.symm) ↔ IsMotzkinWord w := by
  rw [isHalfPlaneTandemWord_iff, isMotzkinWord_iff]
  constructor
  · rintro ⟨htot, hpref⟩
    refine ⟨?_, fun u hu => ?_⟩
    · simpa [letterCount_map_equiv] using htot
    · have hu' :=
        hpref _ ((isPrefix_map_iff TandemStep.equivMotzkinStep.symm w _).mpr ⟨u, hu, rfl⟩)
      simpa [letterCount_map_equiv] using hu'
  · rintro ⟨htot, hpref⟩
    refine ⟨?_, fun u hu => ?_⟩
    · simpa [letterCount_map_equiv] using htot
    · obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff TandemStep.equivMotzkinStep.symm w u).mp hu
      simpa [letterCount_map_equiv] using hpref w' hw'

theorem isMotzkinWord_map_equivTandemMotzkinStep (w : List TandemStep) :
    IsMotzkinWord (w.map TandemStep.equivMotzkinStep) ↔ IsHalfPlaneTandemWord w := by
  rw [isMotzkinWord_iff, isHalfPlaneTandemWord_iff]
  constructor
  · rintro ⟨htot, hpref⟩
    refine ⟨?_, fun u hu => ?_⟩
    · simpa [letterCount_map_equiv] using htot
    · have hu' := hpref _ ((isPrefix_map_iff TandemStep.equivMotzkinStep w _).mpr ⟨u, hu, rfl⟩)
      simpa [letterCount_map_equiv] using hu'
  · rintro ⟨htot, hpref⟩
    refine ⟨?_, fun u hu => ?_⟩
    · simpa [letterCount_map_equiv] using htot
    · obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff TandemStep.equivMotzkinStep w u).mp hu
      simpa [letterCount_map_equiv] using hpref w' hw'

/-- Length-`n` equivalence $\mathcal{M}(n) \simeq \mathcal{H}(n)$. -/
def motzkinEquivHalfPlaneTandem (n : ℕ) :
    { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w } ≃
      { w : List TandemStep // w.length = n ∧ IsHalfPlaneTandemWord w } where
  toFun w :=
    ⟨w.1.map TandemStep.equivMotzkinStep.symm, by simp [w.2.1],
      (isHalfPlaneTandemWord_map_equivMotzkinStep_symm w.1).mpr w.2.2⟩
  invFun w :=
    ⟨w.1.map TandemStep.equivMotzkinStep, by simp [w.2.1],
      (isMotzkinWord_map_equivTandemMotzkinStep w.1).mpr w.2.2⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp

/-- Explicit length-`n` bijection $\mathcal{H}(n) \simeq \mathcal{Q}(n)$ between half-plane
1-tandem words and quarter-plane tandem words. -/
def halfPlaneTandemEquivTandem (n : ℕ) :
    { w : List TandemStep // w.length = n ∧ IsHalfPlaneTandemWord w } ≃
      { wBar : List TandemStep // wBar.length = n ∧ IsTandemWord wBar } :=
  (motzkinEquivHalfPlaneTandem n).symm.trans (motzkinEquivTandem n)

@[simp] theorem halfPlaneTandemEquivTandem_symm_apply_val (n : ℕ)
    (wBar : { wBar : List TandemStep // wBar.length = n ∧ IsTandemWord wBar }) :
    ((halfPlaneTandemEquivTandem n).symm wBar).1 =
      (psi1 wBar.1).map TandemStep.equivMotzkinStep.symm := rfl

theorem isTandemWord_map_equivYamanouchi (w : List YamanouchiDigit) :
    IsTandemWord (w.map YamanouchiDigit.equivTandemStep) ↔ IsYamanouchiWord w := by
  rw [isTandemWord_iff, isYamanouchiWord_iff]
  constructor
  · intro h u hu
    have hu' := h _ ((isPrefix_map_iff YamanouchiDigit.equivTandemStep w _).mpr ⟨u, hu, rfl⟩)
    simpa [letterCount_map_equiv] using hu'
  · intro h u hu
    obtain ⟨w', hw', rfl⟩ := (isPrefix_map_iff YamanouchiDigit.equivTandemStep w u).mp hu
    simpa [letterCount_map_equiv] using h w' hw'

theorem isYamanouchiWord_map_equivTandem (w : List TandemStep) :
    IsYamanouchiWord (w.map YamanouchiDigit.equivTandemStep.symm) ↔ IsTandemWord w := by
  rw [isYamanouchiWord_iff, isTandemWord_iff]
  constructor
  · intro h u hu
    have hu' :=
      h _ ((isPrefix_map_iff YamanouchiDigit.equivTandemStep.symm w _).mpr ⟨u, hu, rfl⟩)
    simpa [letterCount_map_equiv] using hu'
  · intro h u hu
    obtain ⟨w', hw', rfl⟩ :=
      (isPrefix_map_iff YamanouchiDigit.equivTandemStep.symm w u).mp hu
    simpa [letterCount_map_equiv] using h w' hw'

/-- Length-`n` equivalence $\mathcal{Y}_3(n) \simeq \mathcal{Q}(n)$. -/
def yamanouchiEquivTandem (n : ℕ) :
    { w : List YamanouchiDigit // w.length = n ∧ IsYamanouchiWord w } ≃
      { w : List TandemStep // w.length = n ∧ IsTandemWord w } where
  toFun w :=
    ⟨w.1.map YamanouchiDigit.equivTandemStep, by simp [w.2.1],
      (isTandemWord_map_equivYamanouchi w.1).mpr w.2.2⟩
  invFun w :=
    ⟨w.1.map YamanouchiDigit.equivTandemStep.symm, by simp [w.2.1],
      (isYamanouchiWord_map_equivTandem w.1).mpr w.2.2⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp

/-- Explicit length-`n` bijection $\mathcal{M}(n) \simeq \mathcal{Y}_3(n)$ between Motzkin
words and restricted Yamanouchi words on `{1, 2, 3}`. -/
def motzkinEquivYamanouchi (n : ℕ) :
    { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w } ≃
      { wBar : List YamanouchiDigit // wBar.length = n ∧ IsYamanouchiWord wBar } :=
  (motzkinEquivTandem n).trans (yamanouchiEquivTandem n).symm

@[simp] theorem motzkinEquivYamanouchi_apply_val (n : ℕ)
    (w : { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w }) :
    (motzkinEquivYamanouchi n w).1 =
      (motzkinEquivTandem n w).1.map YamanouchiDigit.equivTandemStep.symm := rfl

@[simp] theorem motzkinEquivYamanouchi_symm_apply_val (n : ℕ)
    (wBar : { wBar : List YamanouchiDigit // wBar.length = n ∧ IsYamanouchiWord wBar }) :
    ((motzkinEquivYamanouchi n).symm wBar).1 =
      psi1 (wBar.1.map YamanouchiDigit.equivTandemStep) := rfl

/-- Enumeration of length-`n` Motzkin words by the `n`-th Motzkin number `Nat.motzkin n`. -/
theorem card_motzkinWord (n : ℕ) :
    Fintype.card { w : List MotzkinStep // w.length = n ∧ IsMotzkinWord w } = Nat.motzkin n := by
  rw [Fintype.card_congr (motzkinWordEquivMotzkinPath n), card_motzkinPath]

/-- Enumeration of length-`n` quarter-plane tandem words $\mathcal{Q}(n)$ by `Nat.motzkin n`.
-/
theorem card_tandemWord (n : ℕ) :
    Fintype.card { w : List TandemStep // w.length = n ∧ IsTandemWord w } = Nat.motzkin n := by
  rw [Fintype.card_congr (motzkinEquivTandem n).symm, card_motzkinWord]

/-- Enumeration of length-`n` restricted Yamanouchi words $\mathcal{Y}_3(n)$ by `Nat.motzkin n`.
-/
theorem card_yamanouchiWord (n : ℕ) :
    Fintype.card { w : List YamanouchiDigit // w.length = n ∧ IsYamanouchiWord w } =
      Nat.motzkin n := by
  rw [Fintype.card_congr (motzkinEquivYamanouchi n).symm, card_motzkinWord]

/-- Enumeration of length-`n` half-plane 1-tandem words $\mathcal{H}(n)$ by `Nat.motzkin n`. -/
theorem card_halfPlaneTandemWord (n : ℕ) :
    Fintype.card { w : List TandemStep // w.length = n ∧ IsHalfPlaneTandemWord w } =
      Nat.motzkin n := by
  rw [Fintype.card_congr (halfPlaneTandemEquivTandem n), card_tandemWord]

/-! ### Example 1 and discrepancy witness -/

/-- `ex1Motzkin` from Example 1 is a valid Motzkin word. -/
theorem ex1_isMotzkinWord : IsMotzkinWord ex1Motzkin := by
  decide

/-- `ex1Yamanouchi` from Example 1 is a valid Yamanouchi word. -/
theorem ex1_isYamanouchiWord : IsYamanouchiWord ex1Yamanouchi := by
  decide

/-- `motzkinEquivYamanouchi 25` maps `ex1Motzkin` to `ex1Yamanouchi`. -/
theorem ex1_equiv_check :
    (motzkinEquivYamanouchi 25 ⟨ex1Motzkin, rfl, ex1_isMotzkinWord⟩).1 =
      ex1Yamanouchi := by
  have hphi : phi1 ex1Motzkin = some (ex1Yamanouchi.map YamanouchiDigit.equivTandemStep) :=
    ex1_phi1_eq
  have h1 := phi1_motzkinEquivTandem 25 ⟨ex1Motzkin, rfl, ex1_isMotzkinWord⟩
  rw [hphi] at h1
  have h2 := (Option.some.inj h1).symm
  rw [motzkinEquivYamanouchi_apply_val, h2, List.map_map]
  simp only [Function.comp_def, Equiv.symm_apply_apply, List.map_id']

/-- `(motzkinEquivYamanouchi 25).symm` maps `ex1Yamanouchi` back to `ex1Motzkin`. -/
theorem ex1_equiv_symm_check :
    ((motzkinEquivYamanouchi 25).symm ⟨ex1Yamanouchi, rfl, ex1_isYamanouchiWord⟩).1 =
      ex1Motzkin := by
  rw [motzkinEquivYamanouchi_symm_apply_val]
  exact ex1_psi1_eq

/-- At every `(L1)` position `i ∈ [6, 7, 16, 20, 23, 24]` of Example 1,
the suffix ordinate (`y`-coordinate) for `i ≤ j ≤ 25` stays
`≥` its value at `i`, and strictly `>` for `i < j ≤ 25`. -/
theorem ex1_l1_suffix_ordinate_min :
    let wBar := ex1Yamanouchi.map YamanouchiDigit.equivTandemStep
    ∀ i ∈ ([6, 7, 16, 20, 23, 24] : List ℕ), ∀ j ≤ 25, i ≤ j →
      (wordDisp TandemStep.toVec (wBar.take i)).2 ≤
        (wordDisp TandemStep.toVec (wBar.take j)).2 ∧
      (i < j →
        (wordDisp TandemStep.toVec (wBar.take i)).2 <
          (wordDisp TandemStep.toVec (wBar.take j)).2) := by
  decide

/-- At every `(L2)` position `i ∈ [10, 12, 14]` of Example 1, the
ordinate (`y`-coordinate) drops strictly at `i + 1`. -/
theorem ex1_l2_suffix_ordinate_drops :
    let wBar := ex1Yamanouchi.map YamanouchiDigit.equivTandemStep
    ∀ i ∈ ([10, 12, 14] : List ℕ),
      (wordDisp TandemStep.toVec (wBar.take (i + 1))).2 <
        (wordDisp TandemStep.toVec (wBar.take i)).2 := by
  decide

/-- Discrepancy witness for `sixsteps.tex` line 1244 (`"abscissa"` vs `"ordinate"`):
for `ex1Yamanouchi` converted to `TandemStep`, at the `(L1)` position `i = 16` (`x = 4`),
vertex `19` has strictly smaller `x`-coordinate `3 < 4`, whereas at the `(L2)` position
`i = 10` (`x = 3`), every vertex `j` with `10 ≤ j ≤ 25` has `x`-coordinate `≥ 3`. -/
theorem ex1_abscissa_counterexample :
    let wBar := ex1Yamanouchi.map YamanouchiDigit.equivTandemStep
    (wordDisp TandemStep.toVec (wBar.take 16)).1 = 4 ∧
      (wordDisp TandemStep.toVec (wBar.take 19)).1 = 3 ∧
      (wordDisp TandemStep.toVec (wBar.take 19)).1 <
        (wordDisp TandemStep.toVec (wBar.take 16)).1 ∧
      (wordDisp TandemStep.toVec (wBar.take 10)).1 = 3 ∧
      ∀ j ≤ 25, 10 ≤ j →
        (wordDisp TandemStep.toVec (wBar.take 10)).1 ≤
          (wordDisp TandemStep.toVec (wBar.take j)).1 := by
  decide

end Papers.arxiv_1810_04117

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Spiwack, "Circuits via topoi",
   arXiv:1807.07159, https://arxiv.org/abs/1807.07159. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_07159.CausalDomains

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Basic

/-!
# Total Sequential Circuits, Contractivity, and Time-Sensitive Gates

This module formalizes the totality characterization, contractivity safe-trace theorem, and
time-sensitive delay gates discussed in the Introduction (`main.tex:54-62`) and Conclusion
(`main.tex:427-431`) of Arnaud Spiwack, *Circuits via topoi* (`arXiv:1807.07159`).

## Main definitions

- `streamFunctor`, `liftedFlatStreamFunctor`, `etaNatTrans`, `eta`: the natural causal
  inclusion `η_A : 𝕊_A ⟶ 𝕊_{A_⊥}` (`main.tex:427`).
- `IsTotalCircuit`, `IsTotalCircuit2`: factorization criterion for total sequential circuits
  (`main.tex:427`).
- `IsContractiveInRight`: contractivity of a causal morphism in its feedback argument
  (`main.tex:431`).
- `unitDelay`: the unit-delay gate `d₀ · w` on `𝕊_{A_⊥}` (`main.tex:54`).
- `faustDelay`: Faust's time-varying delay gate `s @ d` on `𝕊_{A_⊥} ⊗ 𝕊_{ℕ_⊥}` (`main.tex:58`).
- `toggleFeedbackBody`: alternating-stream feedback circuit built from `unitDelay` and negation.

## Main results

- `isTotalCircuit_id`, `isTotalCircuit_comp`: identity and composition preserve circuit totality
  (`main.tex:431`).
- `trace_not_total_counterexample`: tracing a total delay-free feedback wire can yield a
  non-total circuit (`main.tex:431`).
- `trace_isTotalCircuit_of_contractive`: tracing a total circuit that is contractive in its
  feedback wire yields a total circuit (`main.tex:431`).
- `unitDelay_isTotalCircuit`, `unitDelay_isContractive`, `faustDelay_isTotalCircuit2`:
  totality and contractivity of the paper's time-sensitive gates.
- `toggleFeedbackTrace_witness`: concrete end-to-end sequential circuit witness in
  `TracedMonoidalCategory CausalBHDom` producing the alternating boolean stream
  `false, true, false, true, …`.
-/

public section

namespace Papers.arxiv_1807_07159

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe u

/-! ### Natural inclusion `η_A : 𝕊_A ⟶ 𝕊_{A_⊥}` and total circuits (`main.tex:427`) -/

/-- The stream causal set construction `A ↦ 𝕊_A` as a functor `Type u ⥤ CausalSet.{u}`. -/
@[expose]
def streamFunctor : Type u ⥤ CausalSet.{u} where
  obj := streamCausalSet
  map f :=
    { app := fun _ ↦ TypeCat.ofHom fun w i ↦ f (w i)
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The lifted-flat stream causal set `A ↦ 𝕊_{A_⊥}` as a functor `Type u ⥤ CausalSet.{u}`. -/
@[expose]
def liftedFlatStreamFunctor : Type u ⥤ CausalSet.{u} where
  obj A := (streamLiftedFlat A).toCausalSet
  map f :=
    { app := fun _ ↦ TypeCat.ofHom fun w i ↦ WithBot.map (fun x ↦ Flat.of (f x.val)) (w i)
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := by
    apply NatTrans.ext
    funext n
    apply TypeCat.homEquiv.injective
    funext w i
    change WithBot.map (fun x ↦ Flat.of x.val) (w i) = w i
    cases h : w i with
    | bot => rfl
    | coe a => rfl
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply TypeCat.homEquiv.injective
    funext w i
    change WithBot.map (fun x ↦ Flat.of (g (f x.val))) (w i) =
      WithBot.map (fun x ↦ Flat.of (g x.val)) (WithBot.map (fun x ↦ Flat.of (f x.val)) (w i))
    cases h : w i with
    | bot => rfl
    | coe a => rfl

/-- Natural causal inclusion `η : 𝕊_(-) ⟶ 𝕊_{(-)_⊥}` (`main.tex:427`). -/
@[expose]
def etaNatTrans : streamFunctor.{u} ⟶ liftedFlatStreamFunctor.{u} where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom fun w i ↦ WithBot.some (Flat.of (w i))
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- Component `η_A : 𝕊_A ⟶ 𝕊_{A_⊥}` of the natural inclusion (`main.tex:427`). -/
@[expose]
def eta (A : Type u) : streamCausalSet A ⟶ (streamLiftedFlat A).toCausalSet :=
  etaNatTrans.app A

@[simp]
theorem eta_app (A : Type u) (n : ℕ) (w : (streamCausalSet A).obj (op n)) (i : Fin n) :
    (eta A).app (op n) w i = WithBot.some (Flat.of (w i)) := rfl

/-- At every stage `n`, `(η_A)_n` is injective. -/
theorem eta_app_injective (A : Type u) (n : ℕ) :
    Function.Injective ((eta A).app (op n)) := by
  intro w₁ w₂ h
  funext i
  have hi : WithBot.some (Flat.of (w₁ i)) = WithBot.some (Flat.of (w₂ i)) := congrFun h i
  exact congrArg Flat.val (WithBot.coe_injective hi)

/-- A sequential circuit `c : 𝕊_{A_⊥} ⟶ 𝕊_{B_⊥}` is total if `c ∘ η_A` factors through `η_B`
(`main.tex:427`). -/
def IsTotalCircuit {A B : Type u} (c : streamLiftedFlat A ⟶ streamLiftedFlat B) : Prop :=
  ∃ c' : streamCausalSet A ⟶ streamCausalSet B, eta A ≫ c.hom = c' ≫ eta B

/-- Two-input, two-output totality criterion for circuits `𝕊_{A_⊥} ⊗ 𝕊_{X_⊥} ⟶ 𝕊_{B_⊥} ⊗ 𝕊_{X_⊥}`
(`main.tex:427`). -/
def IsTotalCircuit2 {A X B Y : Type u}
    (c : streamLiftedFlat A ⊗ streamLiftedFlat X ⟶ streamLiftedFlat B ⊗ streamLiftedFlat Y) :
    Prop :=
  ∃ c' : streamCausalSet A ⊗ streamCausalSet X ⟶ streamCausalSet B ⊗ streamCausalSet Y,
    (eta A ⊗ₘ eta X) ≫ c.hom = c' ≫ (eta B ⊗ₘ eta Y)

/-- The witnessing total causal function `c'` of a total circuit is unique. -/
theorem IsTotalCircuit.unique_factor {A B : Type u}
    {c : streamLiftedFlat A ⟶ streamLiftedFlat B}
    {c₁ c₂ : streamCausalSet A ⟶ streamCausalSet B}
    (h₁ : eta A ≫ c.hom = c₁ ≫ eta B) (h₂ : eta A ≫ c.hom = c₂ ≫ eta B) : c₁ = c₂ := by
  apply NatTrans.ext
  funext n
  rcases n with ⟨k⟩
  apply TypeCat.homEquiv.injective
  funext w
  apply eta_app_injective B k
  exact types_congr_hom
    (congrArg (fun φ : streamCausalSet A ⟶ (streamLiftedFlat B).toCausalSet ↦ φ.app (op k))
      (h₁.symm.trans h₂)) w

/-- The identity sequential circuit is total. -/
theorem isTotalCircuit_id (A : Type u) : IsTotalCircuit (𝟙 (streamLiftedFlat A)) :=
  ⟨𝟙 (streamCausalSet A), by simp⟩

/-- **Composition of total circuits is total (`main.tex:431`)**. -/
theorem isTotalCircuit_comp {A B C : Type u}
    {c₁ : streamLiftedFlat A ⟶ streamLiftedFlat B}
    {c₂ : streamLiftedFlat B ⟶ streamLiftedFlat C}
    (h₁ : IsTotalCircuit c₁) (h₂ : IsTotalCircuit c₂) :
    IsTotalCircuit (c₁ ≫ c₂) := by
  obtain ⟨c₁', hc₁⟩ := h₁
  obtain ⟨c₂', hc₂⟩ := h₂
  refine ⟨c₁' ≫ c₂', ?_⟩
  rw [CausalBHDom.comp_hom, ← Category.assoc, hc₁, Category.assoc, hc₂, Category.assoc]

/-! ### Trace can break totality without delay (`main.tex:431`) -/

/-- A total delay-free feedback circuit `(a, x) ↦ (x, x)` on `𝕊_{Bool_⊥} ⊗ 𝕊_{Bool_⊥}`. -/
def copyFeedbackCircuit :
    streamLiftedFlat Bool ⊗ streamLiftedFlat Bool ⟶
      streamLiftedFlat Bool ⊗ streamLiftedFlat Bool :=
  lift (snd _ _) (snd _ _)

/-- `copyFeedbackCircuit` is total, yet its trace in `CausalBHDom` is NOT total (`main.tex:431`). -/
theorem trace_not_total_counterexample :
    IsTotalCircuit2 copyFeedbackCircuit ∧
      ¬ IsTotalCircuit (TracedMonoidalCategory.trace copyFeedbackCircuit) := by
  constructor
  · refine ⟨lift (snd _ _) (snd _ _), ?_⟩
    apply NatTrans.ext
    funext n
    rcases n with ⟨k⟩
    apply TypeCat.homEquiv.injective
    funext ⟨a, x⟩
    change copyFeedbackCircuit.hom.app (op k) ((eta Bool).app (op k) a, (eta Bool).app (op k) x) =
      ((eta Bool).app (op k) x, (eta Bool).app (op k) x)
    exact CausalBHDom.lift_hom_app (snd _ _) (snd _ _) k _
  · rintro ⟨c', hc'⟩
    let w1 : (streamCausalSet Bool).obj (op 1) := fun _ ↦ true
    have h1 := types_congr_hom
      (congrArg (fun φ : streamCausalSet Bool ⟶ (streamLiftedFlat Bool).toCausalSet ↦ φ.app (op 1))
        hc') w1
    have h0 := congrFun h1 0
    have htr :
        (TracedMonoidalCategory.trace copyFeedbackCircuit).hom.app (op 1)
            ((eta Bool).app (op 1) w1) 0 = ⊥ := by
      have htr_app := CausalBHDom.trace_hom_app copyFeedbackCircuit 1 ((eta Bool).app (op 1) w1)
      have hsnd :
          ((copyFeedbackCircuit ≫ snd _ _).prodOrderHom 1) = OrderHom.snd := by
        apply OrderHom.ext
        funext p
        rcases p with ⟨a, x⟩
        let q : (streamLiftedFlat Bool ⊗ streamLiftedFlat Bool).stage 1 := (a, x)
        exact congrArg Prod.snd
          (CausalBHDom.lift_hom_app
            (snd (streamLiftedFlat Bool) (streamLiftedFlat Bool))
            (snd (streamLiftedFlat Bool) (streamLiftedFlat Bool)) 1 q)
      have hfix :
          localFix ((streamLiftedFlat Bool).hasHeightBound_stage 1)
              ((copyFeedbackCircuit ≫ snd _ _).prodOrderHom 1)
              ((eta Bool).app (op 1) w1) = ⊥ := by
        rw [hsnd, localFix_apply]
        rfl
      have hbody :
          (copyFeedbackCircuit.hom.app (op 1) ((eta Bool).app (op 1) w1, ⊥)).1 = ⊥ := by
        let q : (streamLiftedFlat Bool ⊗ streamLiftedFlat Bool).stage 1 :=
          ((eta Bool).app (op 1) w1, ⊥)
        exact congrArg Prod.fst
          (CausalBHDom.lift_hom_app
            (snd (streamLiftedFlat Bool) (streamLiftedFlat Bool))
            (snd (streamLiftedFlat Bool) (streamLiftedFlat Bool)) 1 q)
      have heval :
          (TracedMonoidalCategory.trace copyFeedbackCircuit).hom.app (op 1)
              ((eta Bool).app (op 1) w1) = ⊥ := by
        rw [htr_app, hfix, hbody]
      exact congrFun heval 0
    change (TracedMonoidalCategory.trace copyFeedbackCircuit).hom.app (op 1)
        ((eta Bool).app (op 1) w1) 0 =
      WithBot.some (Flat.of (c'.app (op 1) w1 0)) at h0
    rw [htr] at h0
    exact WithBot.bot_ne_coe h0

/-! ### Contractivity and Safe Trace Theorem (`main.tex:431`) -/

/-- A causal morphism `f : A ⊗ X ⟶ X` is contractive in `X` if its `(n + 1)`-st output depends
only on the `n`-th prefix `r_n(x)` of its `X`-input (`main.tex:431`). -/
def IsContractiveInRight {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X) : Prop :=
  ∀ (n : ℕ) (a : A.stage (n + 1)) (x y : X.stage (n + 1)),
    X.toCausalSet.stepRestrict n x = X.toCausalSet.stepRestrict n y →
      f.hom.app (op (n + 1)) (a, x) = f.hom.app (op (n + 1)) (a, y)

/-- A contractive causal morphism `f : A ⊗ 𝕊_{X_⊥} ⟶ 𝕊_{X_⊥}` has a unique fixed point at every
stage `n`. -/
theorem IsContractiveInRight.unique_fixedPt {A : CausalBHDom.{u}} {X : Type u}
    {f : A ⊗ streamLiftedFlat X ⟶ streamLiftedFlat X} (hf : IsContractiveInRight f) :
    ∀ (n : ℕ) (a : A.stage n) (x y : (streamLiftedFlat X).stage n),
      f.hom.app (op n) (a, x) = x → f.hom.app (op n) (a, y) = y → x = y := by
  intro n
  induction n with
  | zero =>
    intro _ x y _ _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro a x y hx hy
    have hrx : f.hom.app (op n) (A.toCausalSet.stepRestrict n a,
        (streamLiftedFlat X).toCausalSet.stepRestrict n x) =
        (streamLiftedFlat X).toCausalSet.stepRestrict n x := by
      have hnat := CausalSet.naturality_stepRestrict f.hom n (a, x)
      rw [hx] at hnat
      exact hnat.symm
    have hry : f.hom.app (op n) (A.toCausalSet.stepRestrict n a,
        (streamLiftedFlat X).toCausalSet.stepRestrict n y) =
        (streamLiftedFlat X).toCausalSet.stepRestrict n y := by
      have hnat := CausalSet.naturality_stepRestrict f.hom n (a, y)
      rw [hy] at hnat
      exact hnat.symm
    have hrest :
        (streamLiftedFlat X).toCausalSet.stepRestrict n x =
          (streamLiftedFlat X).toCausalSet.stepRestrict n y :=
      ih (A.toCausalSet.stepRestrict n a) _ _ hrx hry
    rw [← hx, ← hy]
    exact hf n a x y hrest

/-- **Safe Trace Theorem (`main.tex:431`)**: If a total sequential circuit
`c : 𝕊_{A_⊥} ⊗ 𝕊_{X_⊥} ⟶ 𝕊_{B_⊥} ⊗ 𝕊_{X_⊥}` (with `Nonempty X`) is contractive in its feedback
wire `X`, then `TracedMonoidalCategory.trace c` is total. -/
theorem trace_isTotalCircuit_of_contractive {A B X : Type u} [Nonempty X]
    {c : streamLiftedFlat A ⊗ streamLiftedFlat X ⟶
      streamLiftedFlat B ⊗ streamLiftedFlat X}
    (htot : IsTotalCircuit2 c)
    (hcon : IsContractiveInRight (c ≫ snd (streamLiftedFlat B) (streamLiftedFlat X))) :
    IsTotalCircuit (TracedMonoidalCategory.trace c) := by
  obtain ⟨c', hc'⟩ := htot
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcomp_app : ∀ (n : ℕ) (a : (streamCausalSet A).obj (op n))
      (x : (streamCausalSet X).obj (op n)),
      c.hom.app (op n) ((eta A).app (op n) a, (eta X).app (op n) x) =
        ((eta B).app (op n) (c'.app (op n) (a, x)).1,
          (eta X).app (op n) (c'.app (op n) (a, x)).2) := by
    intro n a x
    exact types_congr_hom
      (congrArg
        (fun φ : streamCausalSet A ⊗ streamCausalSet X ⟶
            (streamLiftedFlat B).toCausalSet ⊗ (streamLiftedFlat X).toCausalSet ↦ φ.app (op n))
        hc')
      (a, x)
  have hfix_total : ∀ (n : ℕ) (a : (streamCausalSet A).obj (op n)),
      ∃ w : (streamCausalSet X).obj (op n),
        localFix ((streamLiftedFlat X).hasHeightBound_stage n)
            ((c ≫ snd _ _).prodOrderHom n) ((eta A).app (op n) a) =
          (eta X).app (op n) w := by
    intro n
    induction n with
    | zero =>
      intro a
      refine ⟨Fin.elim0, ?_⟩
      funext i
      exact Fin.elim0 i
    | succ n ih =>
      intro a
      let a' : (streamCausalSet A).obj (op n) := (streamCausalSet A).stepRestrict n a
      obtain ⟨w, hw⟩ := ih a'
      let wExt : (streamCausalSet X).obj (op (n + 1)) := Fin.snoc (α := fun _ ↦ X) w x₀
      let fixX : (streamLiftedFlat X).stage (n + 1) :=
        localFix ((streamLiftedFlat X).hasHeightBound_stage (n + 1))
          ((c ≫ snd _ _).prodOrderHom (n + 1)) ((eta A).app (op (n + 1)) a)
      have hfix_eq :
          (c ≫ snd _ _).hom.app (op (n + 1)) ((eta A).app (op (n + 1)) a, fixX) = fixX :=
        localFix_eq ((streamLiftedFlat X).hasHeightBound_stage (n + 1))
          ((c ≫ snd _ _).prodOrderHom (n + 1)) ((eta A).app (op (n + 1)) a)
      have hrest_eq :
          (streamLiftedFlat X).toCausalSet.stepRestrict n fixX =
            (streamLiftedFlat X).toCausalSet.stepRestrict n ((eta X).app (op (n + 1)) wExt) := by
        have hr1 :
            (streamLiftedFlat X).toCausalSet.stepRestrict n fixX =
              localFix ((streamLiftedFlat X).hasHeightBound_stage n)
                ((c ≫ snd _ _).prodOrderHom n)
                ((streamLiftedFlat A).toCausalSet.stepRestrict n ((eta A).app (op (n + 1)) a)) :=
          CausalBHDom.restrict_localFix (c ≫ snd _ _) (Nat.le_succ n) ((eta A).app (op (n + 1)) a)
        have hnatA := CausalSet.naturality_stepRestrict (eta A) n a
        have hnatX := CausalSet.naturality_stepRestrict (eta X) n wExt
        have hsnoc : (streamCausalSet X).stepRestrict n wExt = w :=
          streamCausalSet_stepRestrict_snoc w x₀
        rw [hr1, hnatA, hw, hnatX, hsnoc]
      have hcon_eq := hcon n ((eta A).app (op (n + 1)) a) fixX ((eta X).app (op (n + 1)) wExt)
        hrest_eq
      refine ⟨(c'.app (op (n + 1)) (a, wExt)).2, ?_⟩
      exact hfix_eq.symm.trans (hcon_eq.trans (congrArg Prod.snd (hcomp_app (n + 1) a wExt)))
  classical
  let wFun : ∀ n : ℕ, (streamCausalSet A).obj (op n) → (streamCausalSet X).obj (op n) :=
    fun n a ↦ (hfix_total n a).choose
  have hwFun : ∀ (n : ℕ) (a : (streamCausalSet A).obj (op n)),
      localFix ((streamLiftedFlat X).hasHeightBound_stage n)
          ((c ≫ snd _ _).prodOrderHom n) ((eta A).app (op n) a) =
        (eta X).app (op n) (wFun n a) := fun n a ↦ (hfix_total n a).choose_spec
  let trFun : ∀ n : ℕ, (streamCausalSet A).obj (op n) → (streamCausalSet B).obj (op n) :=
    fun n a ↦ (c'.app (op n) (a, wFun n a)).1
  have htr_eta : ∀ (n : ℕ) (a : (streamCausalSet A).obj (op n)),
      (TracedMonoidalCategory.trace c).hom.app (op n) ((eta A).app (op n) a) =
        (eta B).app (op n) (trFun n a) := by
    intro n a
    have htr_app := CausalBHDom.trace_hom_app c n ((eta A).app (op n) a)
    rw [htr_app, hwFun n a]
    exact congrArg Prod.fst (hcomp_app n a (wFun n a))
  have htr_step : ∀ (n : ℕ) (a : (streamCausalSet A).obj (op (n + 1))),
      (streamCausalSet B).stepRestrict n (trFun (n + 1) a) =
        trFun n ((streamCausalSet A).stepRestrict n a) := by
    intro n a
    apply eta_app_injective B n
    have hnatB := CausalSet.naturality_stepRestrict (eta B) n (trFun (n + 1) a)
    have hnatTr :=
      CausalSet.naturality_stepRestrict (TracedMonoidalCategory.trace c).hom n
        ((eta A).app (op (n + 1)) a)
    have hnatA := CausalSet.naturality_stepRestrict (eta A) n a
    rw [← hnatB, ← htr_eta (n + 1) a, hnatTr, hnatA, htr_eta n]
  refine ⟨CausalSet.homMkOfStep trFun htr_step, ?_⟩
  apply NatTrans.ext
  funext n
  rcases n with ⟨k⟩
  apply TypeCat.homEquiv.injective
  funext a
  change (TracedMonoidalCategory.trace c).hom.app (op k) ((eta A).app (op k) a) =
    (eta B).app (op k) ((CausalSet.homMkOfStep trFun htr_step).app (op k) a)
  rw [CausalSet.homMkOfStep_app]
  exact htr_eta k a

/-! ### Time-sensitive gates: unit delay and Faust's `s @ d` (`main.tex:54, 58`) -/

/-- Raw prefix function for the unit delay gate with initial value `d₀ : A` (`main.tex:54`):
outputs `d₀` at index `0` and `w i` at index `i + 1`. -/
@[expose]
def unitDelayFun {A : Type u} (d₀ : A) (n : ℕ) (w : (streamLiftedFlat A).toCausalSet.obj (op n)) :
    (streamLiftedFlat A).toCausalSet.obj (op n) :=
  fun i ↦
    match n with
    | 0 => Fin.elim0 i
    | _ + 1 => Fin.cases (WithBot.some (Flat.of d₀)) (fun j ↦ w j.castSucc) i

private lemma unitDelayFun_step {A : Type u} (d₀ : A) (n : ℕ)
    (w : (streamLiftedFlat A).toCausalSet.obj (op (n + 1))) :
    (streamLiftedFlat A).toCausalSet.stepRestrict n (unitDelayFun d₀ (n + 1) w) =
      unitDelayFun d₀ n ((streamLiftedFlat A).toCausalSet.stepRestrict n w) := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- **Unit delay gate** `unitDelay d₀ : 𝕊_{A_⊥} ⟶ 𝕊_{A_⊥}` in `CausalBHDom` (`main.tex:54`). -/
def unitDelay {A : Type u} (d₀ : A) : streamLiftedFlat A ⟶ streamLiftedFlat A where
  hom := CausalSet.homMkOfStep (unitDelayFun d₀) (unitDelayFun_step d₀)
  monotone n w₁ w₂ hw i := by
    have h1 : (CausalSet.homMkOfStep (unitDelayFun d₀) (unitDelayFun_step d₀)).app (op n) w₁ =
        unitDelayFun d₀ n w₁ :=
      CausalSet.homMkOfStep_app (unitDelayFun d₀) (unitDelayFun_step d₀) n w₁
    have h2 : (CausalSet.homMkOfStep (unitDelayFun d₀) (unitDelayFun_step d₀)).app (op n) w₂ =
        unitDelayFun d₀ n w₂ :=
      CausalSet.homMkOfStep_app (unitDelayFun d₀) (unitDelayFun_step d₀) n w₂
    rw [h1, h2]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact hw j.castSucc

@[simp]
theorem unitDelay_app_zero {A : Type u} (d₀ : A) (n : ℕ)
    (w : (streamLiftedFlat A).stage (n + 1)) :
    (unitDelay d₀).hom.app (op (n + 1)) w 0 = WithBot.some (Flat.of d₀) := by
  have h : (unitDelay d₀).hom.app (op (n + 1)) w = unitDelayFun d₀ (n + 1) w :=
    CausalSet.homMkOfStep_app (unitDelayFun d₀) (unitDelayFun_step d₀) (n + 1) w
  exact congrFun h 0

@[simp]
theorem unitDelay_app_succ {A : Type u} (d₀ : A) (n : ℕ)
    (w : (streamLiftedFlat A).stage (n + 1)) (j : Fin n) :
    (unitDelay d₀).hom.app (op (n + 1)) w j.succ = w j.castSucc := by
  have h : (unitDelay d₀).hom.app (op (n + 1)) w = unitDelayFun d₀ (n + 1) w :=
    CausalSet.homMkOfStep_app (unitDelayFun d₀) (unitDelayFun_step d₀) (n + 1) w
  exact congrFun h j.succ

/-- The unit delay gate is total. -/
theorem unitDelay_isTotalCircuit {A : Type u} (d₀ : A) :
    IsTotalCircuit (unitDelay d₀) := by
  let raw : ∀ n : ℕ, (streamCausalSet A).obj (op n) → (streamCausalSet A).obj (op n) :=
    fun n w i ↦
      match n with
      | 0 => Fin.elim0 i
      | _ + 1 => Fin.cases d₀ (fun j ↦ w j.castSucc) i
  have hraw : ∀ (n : ℕ) (w : (streamCausalSet A).obj (op (n + 1))),
      (streamCausalSet A).stepRestrict n (raw (n + 1) w) =
        raw n ((streamCausalSet A).stepRestrict n w) := by
    intro n w
    funext i
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
  refine ⟨CausalSet.homMkOfStep raw hraw, ?_⟩
  apply NatTrans.ext
  funext n
  rcases n with ⟨k⟩
  apply TypeCat.homEquiv.injective
  funext w i
  change (unitDelay d₀).hom.app (op k) ((eta A).app (op k) w) i =
    (eta A).app (op k) ((CausalSet.homMkOfStep raw hraw).app (op k) w) i
  rw [CausalSet.homMkOfStep_app]
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | zero => exact unitDelay_app_zero d₀ m _
    | succ j => exact unitDelay_app_succ d₀ m _ j

/-- Composing any causal morphism with `unitDelay` yields a contractive morphism in the right
input (`main.tex:431`). -/
theorem unitDelay_isContractive {A : CausalBHDom.{u}} {X : Type u} (d₀ : X) :
    IsContractiveInRight (snd A (streamLiftedFlat X) ≫ unitDelay d₀) := by
  intro n a x y hxy
  funext i
  cases i using Fin.cases with
  | zero =>
    change (unitDelay d₀).hom.app (op (n + 1)) x 0 = (unitDelay d₀).hom.app (op (n + 1)) y 0
    rw [unitDelay_app_zero, unitDelay_app_zero]
  | succ j =>
    change (unitDelay d₀).hom.app (op (n + 1)) x j.succ =
      (unitDelay d₀).hom.app (op (n + 1)) y j.succ
    rw [unitDelay_app_succ, unitDelay_app_succ]
    exact congrFun hxy j

/-- Raw prefix function for Faust's time-varying delay gate `s @ d` with default value `d₀ : A`
for negative lookback times (`main.tex:58`). -/
@[expose]
def faustDelayFun {A : Type} (d₀ : A) (n : ℕ)
    (p : ((streamLiftedFlat A ⊗ streamLiftedFlat ℕ : CausalBHDom.{0}).toCausalSet).obj (op n)) :
    (streamLiftedFlat A).toCausalSet.obj (op n) :=
  fun i ↦
    match p.2 i with
    | ⊥ => ⊥
    | some ⟨k⟩ =>
      if h : k ≤ i.val then p.1 ⟨i.val - k, by omega⟩
      else WithBot.some (Flat.of d₀)

private lemma faustDelayFun_step {A : Type} (d₀ : A) (n : ℕ)
    (p : ((streamLiftedFlat A ⊗ streamLiftedFlat ℕ : CausalBHDom.{0}).toCausalSet).obj
      (op (n + 1))) :
    (streamLiftedFlat A).toCausalSet.stepRestrict n (faustDelayFun d₀ (n + 1) p) =
      faustDelayFun d₀ n
        ((streamLiftedFlat A ⊗ streamLiftedFlat ℕ : CausalBHDom.{0}).toCausalSet.stepRestrict n
          p) := by
  rcases p with ⟨s, d⟩
  funext i
  change faustDelayFun d₀ (n + 1) (s, d) i.castSucc =
    faustDelayFun d₀ n (fun j ↦ s j.castSucc, fun j ↦ d j.castSucc) i
  dsimp only [faustDelayFun]
  cases d i.castSucc with
  | bot => rfl
  | coe k =>
    cases k with
    | of m =>
      dsimp only [Fin.val_castSucc]
      split <;> rfl

/-- **Faust's time-varying delay gate `s @ d`** as a morphism
`𝕊_{A_⊥} ⊗ 𝕊_{ℕ_⊥} ⟶ 𝕊_{A_⊥}` in `CausalBHDom` (`main.tex:58`). -/
def faustDelay {A : Type} (d₀ : A) :
    streamLiftedFlat A ⊗ streamLiftedFlat ℕ ⟶ streamLiftedFlat A where
  hom := CausalSet.homMkOfStep (faustDelayFun d₀) (faustDelayFun_step d₀)
  monotone n := by
    rintro ⟨s₁, d₁⟩ ⟨s₂, d₂⟩ ⟨hs, hd⟩ i
    have h1 : (CausalSet.homMkOfStep (faustDelayFun d₀) (faustDelayFun_step d₀)).app (op n)
        (s₁, d₁) = faustDelayFun d₀ n (s₁, d₁) :=
      CausalSet.homMkOfStep_app (faustDelayFun d₀) (faustDelayFun_step d₀) n (s₁, d₁)
    have h2 : (CausalSet.homMkOfStep (faustDelayFun d₀) (faustDelayFun_step d₀)).app (op n)
        (s₂, d₂) = faustDelayFun d₀ n (s₂, d₂) :=
      CausalSet.homMkOfStep_app (faustDelayFun d₀) (faustDelayFun_step d₀) n (s₂, d₂)
    rw [h1, h2]
    dsimp only [faustDelayFun]
    have hdi : d₁ i ≤ d₂ i := hd i
    cases hd1 : d₁ i with
    | bot => exact bot_le
    | coe k₁ =>
      cases hd2 : d₂ i with
      | bot =>
        rw [hd1, hd2] at hdi
        exact (WithBot.coe_ne_bot (le_antisymm hdi bot_le)).elim
      | coe k₂ =>
        rw [hd1, hd2] at hdi
        have hk : k₁ = k₂ := Flat.le_iff.mp (WithBot.coe_le_coe.mp hdi)
        subst hk
        cases k₁ with
        | of m =>
          change (if h : m ≤ i.val then
              s₁ ⟨i.val - m, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            else WithBot.some (Flat.of d₀)) ≤
            (if h : m ≤ i.val then
              s₂ ⟨i.val - m, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            else WithBot.some (Flat.of d₀))
          split
          · exact hs _
          · exact le_rfl

/-- Faust's time-varying delay gate `s @ d` is total (`main.tex:58, 427`). -/
theorem faustDelay_isTotalCircuit2 {A : Type} (d₀ : A) :
    ∃ c' : streamCausalSet A ⊗ streamCausalSet ℕ ⟶ streamCausalSet A,
      (eta A ⊗ₘ eta ℕ) ≫ (faustDelay d₀).hom = c' ≫ eta A := by
  let raw : ∀ n : ℕ, (streamCausalSet A ⊗ streamCausalSet ℕ).obj (op n) →
      (streamCausalSet A).obj (op n) :=
    fun n p i ↦ if h : p.2 i ≤ i.val then p.1 ⟨i.val - p.2 i, by omega⟩ else d₀
  have hraw : ∀ (n : ℕ) (p : (streamCausalSet A ⊗ streamCausalSet ℕ).obj (op (n + 1))),
      (streamCausalSet A).stepRestrict n (raw (n + 1) p) =
        raw n ((streamCausalSet A ⊗ streamCausalSet ℕ).stepRestrict n p) := by
    intro n ⟨s, d⟩
    funext i
    change raw (n + 1) (s, d) i.castSucc = raw n (fun j ↦ s j.castSucc, fun j ↦ d j.castSucc) i
    dsimp only [raw, Fin.val_castSucc]
    split <;> rfl
  refine ⟨CausalSet.homMkOfStep raw hraw, ?_⟩
  apply NatTrans.ext
  funext n
  rcases n with ⟨k⟩
  apply TypeCat.homEquiv.injective
  funext ⟨s, d⟩ i
  change (faustDelay d₀).hom.app (op k) ((eta A).app (op k) s, (eta ℕ).app (op k) d) i =
    (eta A).app (op k) ((CausalSet.homMkOfStep raw hraw).app (op k) (s, d)) i
  have h1 : (faustDelay d₀).hom.app (op k) ((eta A).app (op k) s, (eta ℕ).app (op k) d) =
      faustDelayFun d₀ k ((eta A).app (op k) s, (eta ℕ).app (op k) d) :=
    CausalSet.homMkOfStep_app (faustDelayFun d₀) (faustDelayFun_step d₀) k _
  have h2 : (CausalSet.homMkOfStep raw hraw).app (op k) (s, d) = raw k (s, d) :=
    CausalSet.homMkOfStep_app raw hraw k (s, d)
  rw [h1, h2]
  change (if h : d i ≤ i.val then WithBot.some (Flat.of (s ⟨i.val - d i, by omega⟩))
      else WithBot.some (Flat.of d₀)) =
    WithBot.some (Flat.of (if h : d i ≤ i.val then s ⟨i.val - d i, by omega⟩ else d₀))
  split <;> rfl

/-! ### Concrete end-to-end sequential feedback circuit witness -/

/-- Pointwise boolean negation gate on `𝕊_{Bool_⊥}`. -/
def notGate : streamLiftedFlat Bool ⟶ streamLiftedFlat Bool where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun w i ↦ WithBot.map (fun b ↦ Flat.of (!b.val)) (w i)
      naturality := fun _ _ _ ↦ rfl }
  monotone _ w₁ w₂ hw i := by
    have hi := hw i
    change WithBot.map (fun b ↦ Flat.of (!b.val)) (w₁ i) ≤
      WithBot.map (fun b ↦ Flat.of (!b.val)) (w₂ i)
    cases h1 : w₁ i with
    | bot => exact bot_le
    | coe a =>
      cases h2 : w₂ i with
      | bot =>
        rw [h1, h2] at hi
        exact (WithBot.coe_ne_bot (le_antisymm hi bot_le)).elim
      | coe b =>
        rw [h1, h2] at hi
        have hab : a = b := Flat.le_iff.mp (WithBot.coe_le_coe.mp hi)
        subst hab
        exact le_rfl

/-- Sequential toggle circuit body `(u, x) ↦ (x, unitDelay false (notGate x))`: feeding its
second output back to `x` produces the alternating stream `false, true, false, true, …`. -/
def toggleFeedbackBody :
    streamLiftedFlat PUnit ⊗ streamLiftedFlat Bool ⟶
      streamLiftedFlat Bool ⊗ streamLiftedFlat Bool :=
  lift (snd _ _) (snd _ _ ≫ notGate ≫ unitDelay false)

/-- Concrete non-degenerate end-to-end witness for `TracedMonoidalCategory CausalBHDom` and the
Safe Trace Theorem: `toggleFeedbackBody` is total and contractive in its feedback wire, its trace
is total, and at every stage `n` and time `i < n` it outputs `decide (i % 2 = 1)`
(`false, true, false, true, …`). -/
theorem toggleFeedbackTrace_witness :
    IsTotalCircuit (TracedMonoidalCategory.trace toggleFeedbackBody) ∧
      ∀ (n : ℕ) (i : Fin n),
        (TracedMonoidalCategory.trace toggleFeedbackBody).hom.app (op n)
            ((eta PUnit).app (op n) (fun _ ↦ PUnit.unit)) i =
          WithBot.some (Flat.of (decide (i.val % 2 = 1))) := by
  have hsnd : toggleFeedbackBody ≫ snd _ _ = snd _ _ ≫ notGate ≫ unitDelay false :=
    lift_snd _ _
  have hcon :
      IsContractiveInRight
        (toggleFeedbackBody ≫ snd (streamLiftedFlat Bool) (streamLiftedFlat Bool)) := by
    intro n a x y hxy
    rw [hsnd]
    funext i
    cases i using Fin.cases with
    | zero =>
      change (unitDelay false).hom.app (op (n + 1)) (notGate.hom.app (op (n + 1)) x) 0 =
        (unitDelay false).hom.app (op (n + 1)) (notGate.hom.app (op (n + 1)) y) 0
      rw [unitDelay_app_zero, unitDelay_app_zero]
    | succ j =>
      change (unitDelay false).hom.app (op (n + 1)) (notGate.hom.app (op (n + 1)) x) j.succ =
        (unitDelay false).hom.app (op (n + 1)) (notGate.hom.app (op (n + 1)) y) j.succ
      rw [unitDelay_app_succ, unitDelay_app_succ]
      have hxj : x j.castSucc = y j.castSucc := congrFun hxy j
      exact congrArg (WithBot.map (fun b ↦ Flat.of (!b.val))) hxj
  have htot : IsTotalCircuit2 toggleFeedbackBody := by
    let raw : ∀ n : ℕ, (streamCausalSet PUnit ⊗ streamCausalSet Bool).obj (op n) →
        (streamCausalSet Bool ⊗ streamCausalSet Bool).obj (op n) :=
      fun n p ↦ (p.2, fun i ↦ match n with
        | 0 => Fin.elim0 i
        | _ + 1 => Fin.cases false (fun j ↦ !(p.2 j.castSucc)) i)
    have hraw : ∀ (n : ℕ) (p : (streamCausalSet PUnit ⊗ streamCausalSet Bool).obj (op (n + 1))),
        (streamCausalSet Bool ⊗ streamCausalSet Bool).stepRestrict n (raw (n + 1) p) =
          raw n ((streamCausalSet PUnit ⊗ streamCausalSet Bool).stepRestrict n p) := by
      intro n ⟨u, x⟩
      apply Prod.ext
      · rfl
      · funext i
        cases n with
        | zero => exact Fin.elim0 i
        | succ m =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
    refine ⟨CausalSet.homMkOfStep raw hraw, ?_⟩
    apply NatTrans.ext
    funext n
    rcases n with ⟨k⟩
    apply TypeCat.homEquiv.injective
    funext ⟨u, x⟩
    let pEta : (streamLiftedFlat PUnit ⊗ streamLiftedFlat Bool).stage k :=
      ((eta PUnit).app (op k) u, (eta Bool).app (op k) x)
    have hl : toggleFeedbackBody.hom.app (op k) pEta =
        (pEta.2, (unitDelay false).hom.app (op k) (notGate.hom.app (op k) pEta.2)) :=
      CausalBHDom.lift_hom_app (snd _ _) (snd _ _ ≫ notGate ≫ unitDelay false) k pEta
    have hr : (CausalSet.homMkOfStep raw hraw).app (op k) (u, x) = raw k (u, x) :=
      CausalSet.homMkOfStep_app raw hraw k (u, x)
    change toggleFeedbackBody.hom.app (op k) pEta =
      ((eta Bool).app (op k) ((CausalSet.homMkOfStep raw hraw).app (op k) (u, x)).1,
        (eta Bool).app (op k) ((CausalSet.homMkOfStep raw hraw).app (op k) (u, x)).2)
    rw [hl, hr]
    apply Prod.ext
    · rfl
    · funext i
      cases k with
      | zero => exact Fin.elim0 i
      | succ m =>
        cases i using Fin.cases with
        | zero =>
          exact unitDelay_app_zero false m (notGate.hom.app (op (m + 1)) pEta.2)
        | succ j =>
          exact unitDelay_app_succ false m (notGate.hom.app (op (m + 1)) pEta.2) j
  refine ⟨trace_isTotalCircuit_of_contractive htot hcon, ?_⟩
  intro n i
  let uConst : (streamCausalSet PUnit).obj (op n) := fun _ ↦ PUnit.unit
  let uEta : (streamLiftedFlat PUnit).stage n := (eta PUnit).app (op n) uConst
  let alt : (streamLiftedFlat Bool).stage n :=
    fun j ↦ WithBot.some (Flat.of (decide (j.val % 2 = 1)))
  have halt_fix :
      (toggleFeedbackBody ≫ snd _ _).hom.app (op n) (uEta, alt) = alt := by
    rw [hsnd]
    funext j
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      cases j using Fin.cases with
      | zero =>
        change (unitDelay false).hom.app (op (m + 1)) (notGate.hom.app (op (m + 1)) alt) 0 = _
        exact unitDelay_app_zero false m _
      | succ k =>
        change (unitDelay false).hom.app (op (m + 1)) (notGate.hom.app (op (m + 1)) alt) k.succ = _
        rw [unitDelay_app_succ]
        change WithBot.some (Flat.of (!(decide (k.val % 2 = 1)))) =
          WithBot.some (Flat.of (decide ((k.val + 1) % 2 = 1)))
        congr 2
        cases hmod : k.val % 2 with
        | zero =>
          have h1 : (k.val + 1) % 2 = 1 := by omega
          simp [h1]
        | succ r =>
          have hr : r = 0 := by omega
          subst hr
          have h1 : (k.val + 1) % 2 = 0 := by omega
          simp [h1]
  have hfix_eq :
      localFix ((streamLiftedFlat Bool).hasHeightBound_stage n)
          ((toggleFeedbackBody ≫ snd _ _).prodOrderHom n) uEta = alt := by
    apply hcon.unique_fixedPt n uEta
    · exact localFix_eq ((streamLiftedFlat Bool).hasHeightBound_stage n)
        ((toggleFeedbackBody ≫ snd _ _).prodOrderHom n) uEta
    · exact halt_fix
  have htr_app := CausalBHDom.trace_hom_app toggleFeedbackBody n uEta
  have hbody : (toggleFeedbackBody.hom.app (op n) (uEta, alt)).1 = alt := by
    let p : (streamLiftedFlat PUnit ⊗ streamLiftedFlat Bool).stage n := (uEta, alt)
    exact congrArg Prod.fst
      (CausalBHDom.lift_hom_app (snd _ _) (snd _ _ ≫ notGate ≫ unitDelay false) n p)
  have heval : (TracedMonoidalCategory.trace toggleFeedbackBody).hom.app (op n) uEta = alt := by
    rw [htr_app, hfix_eq, hbody]
  exact congrFun heval i

end Papers.arxiv_1807_07159

end

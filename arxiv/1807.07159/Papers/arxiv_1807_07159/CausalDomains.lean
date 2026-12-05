module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Spiwack, "Circuits via topoi",
   arXiv:1807.07159, https://arxiv.org/abs/1807.07159. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_07159.CausalSets
public import Papers.arxiv_1807_07159.CombinationalCircuits

import Mathlib.Data.List.Chain

/-!
# Causal Domains and Lifting Traces to Sequential Circuits (Sections 2.2–2.3)

This module formalizes Sections 2.2 ("Causal domains") and 2.3 ("Lifting traces") of Arnaud
Spiwack, *Circuits via topoi* (`arXiv:1807.07159`, `main.tex:353-414`).

## Main definitions

- `InternalPartialOrder`: an internal ordering relation on a causal set via `Subfunctor (A ⊗ A)`
  (`main.tex:361`).
- `ForcesHeightBoundAt`: Kripke–Joyal forcing of height bound `b` at stage `n` (`main.tex:373`).
- `CausalBHDom`: the category of causal bounded-height domains with smallest element and
  internally increasing causal functions (`main.tex:373, 402`).
- `streamLiftedFlat`: the causal domain `𝕊_{A_⊥}` of lifted flat streams (Lemma 6,
  `main.tex:377-382`).
- `CausalBHDom.forget`: faithful inclusion functor `CausalBHDom ⥤ CausalSet` (`main.tex:402`).
- `CausalBHDom.localFixSubfunctor`: internal predicate of local least fixed-point maps in
  `A.functorHom X` (`main.tex:406`).

## Main results

- `hasHeightBound_iff_list_isChain`: equivalence between `HasHeightBound` on `Fin n →o D` and
  chains in `List D` (`main.tex:369-373`).
- `internalPartialOrderEquiv`: internal partial orders on a causal set correspond bijectively to
  stagewise partial orders making restriction maps monotone (`main.tex:361`).
- `internalBoundedHeight_iff_forall_exists_hasHeightBound`: internal bounded height is equivalent
  to every prefix having an external height bound (`main.tex:373`).
- `streamLiftedFlat_forcesHeightBoundAt`: Lemma 6 (`main.tex:377-382`) — `𝕊_{A_⊥}` is an
  internal bounded-height domain with bound `2 ^ n` at time `n` and bottom `(⊥, …, ⊥)`.
- `CausalBHDom.existsUnique_localFix_globalSection`: unique internal existence yields a global
  section realizing the external local fixed-point operator `μ` (`main.tex:406`).
- `CausalBHDom.instConwayFixedPointCategory` and `CausalBHDom.instTracedMonoidalCategory`:
  sequential circuits in `CausalBHDom` form a traced Cartesian monoidal category
  (`main.tex:52, 414`).
-/

public section

namespace Papers.arxiv_1807_07159

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidedCategory Opposite

universe u

/-! ### List-chain characterization (`main.tex:369-373`) -/

private lemma list_isChain_le_getElem {D : Type u} [PartialOrder D]
    {l : List D} (hl : l.IsChain (· ≤ ·)) :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] := by
  intro i j hi hj hij
  have hrel : ∀ (d : ℕ) (i : ℕ) (hi : i < l.length) (hid : i + d < l.length),
      l[i] ≤ l[i + d] := by
    intro d
    induction d with
    | zero => intro _ _ _; exact le_rfl
    | succ d ih =>
      intro i hi hid
      have hmid : i + d < l.length := by omega
      have hstep : l[i + d] ≤ l[i + d + 1] :=
        (List.isChain_iff_getElem.mp hl) (i + d) (by omega)
      exact le_trans (ih i hi hmid) hstep
  have hsub : i + (j - i) = j := Nat.add_sub_of_le hij
  have h := hrel (j - i) i hi (by omega)
  simpa only [hsub] using h

/-- `HasHeightBound D b` is equivalent to the `List D` chain formulation used internally in
`CausalSet.listObj` (`main.tex:369-373`). -/
theorem hasHeightBound_iff_list_isChain {D : Type u} [PartialOrder D] {b : ℕ} :
    HasHeightBound D b ↔
      ∀ (l : List D), l.IsChain (· ≤ ·) → b < l.length →
        ∃ i j : Fin l.length, i < j ∧ l[j.val] ≤ l[i.val] := by
  rw [hasHeightBound_iff]
  constructor
  · intro hb l hl hlen
    let c : Fin l.length →o D :=
      ⟨fun k ↦ l[k.val], fun i j hij ↦ list_isChain_le_getElem hl i.isLt j.isLt hij⟩
    exact hb l.length c hlen
  · intro h n c hn
    let l : List D := List.ofFn c
    have hlen : l.length = n := List.length_ofFn
    have hchain : l.IsChain (· ≤ ·) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi1 : i < n := by omega
      have hi2 : i + 1 < n := by omega
      simp only [l, List.getElem_ofFn]
      exact c.monotone (show (⟨i, hi1⟩ : Fin n) ≤ ⟨i + 1, hi2⟩ from Nat.le_succ i)
    obtain ⟨i, j, hij, hle⟩ := h l hchain (by omega)
    refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
    simpa only [l, List.getElem_ofFn] using hle

/-! ### Internal partial orders (`main.tex:361`) -/

/-- An internal partial order on a causal set `A` is a subfunctor `R` of `A ⊗ A` that is
internally reflexive, antisymmetric, and transitive (`main.tex:361`). -/
structure InternalPartialOrder (A : CausalSet.{u}) where
  /-- The binary ordering relation as a subfunctor of `A ⊗ A`. -/
  rel : Subfunctor (A ⊗ A)
  /-- Internal reflexivity: `⊢ x ≤ x`. -/
  refl : ∀ (n : ℕ) (x : A.obj (op n)), CausalSet.Forces rel n (x, x)
  /-- Internal antisymmetry: `⊢ (x ≤ y ∧ y ≤ x) → x = y` (via toplevel Kripke–Joyal). -/
  antisymm : ∀ (n : ℕ) (x y : A.obj (op n)),
    CausalSet.Forces rel n (x, y) → CausalSet.Forces rel n (y, x) → x = y
  /-- Internal transitivity: `⊢ (x ≤ y ∧ y ≤ z) → x ≤ z` (via toplevel Kripke–Joyal). -/
  trans : ∀ (n : ℕ) (x y z : A.obj (op n)),
    CausalSet.Forces rel n (x, y) → CausalSet.Forces rel n (y, z) →
      CausalSet.Forces rel n (x, z)

/-- **External characterization of internal partial orders (`main.tex:361`)**: An internal partial
order on a causal set `A` is equivalent to a family of partial orders on each prefix `A_n` making
every restriction map monotone. -/
def internalPartialOrderEquiv (A : CausalSet.{u}) :
    InternalPartialOrder A ≃
      {po : ∀ n : ℕ, PartialOrder (A.obj (op n)) //
        ∀ {k n : ℕ} (h : k ≤ n),
          @Monotone _ _ (po n).toPreorder (po k).toPreorder (A.restrict h)} where
  toFun R :=
    ⟨fun n ↦
      { le := fun x y ↦ CausalSet.Forces R.rel n (x, y)
        le_refl := R.refl n
        le_trans := R.trans n
        le_antisymm := R.antisymm n },
     fun h x y hxy ↦ R.rel.map (homOfLE h).op hxy⟩
  invFun P :=
    { rel :=
        { obj := fun n ↦ {p : A.obj n × A.obj n | @LE.le _ (P.1 n.unop).toLE p.1 p.2}
          map := fun {m n} f p hp ↦ by
            have hnm : n.unop ≤ m.unop := leOfHom f.unop
            have hf_eq : f = (homOfLE hnm).op := by
              apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
            rw [hf_eq]
            exact P.2 hnm hp }
      refl := fun n x ↦ @le_refl _ (P.1 n).toPreorder x
      antisymm := fun n x y hxy hyx ↦ @le_antisymm _ (P.1 n) x y hxy hyx
      trans := fun n x y z hxy hyz ↦ @le_trans _ (P.1 n).toPreorder x y z hxy hyz }
  left_inv R := by
    cases R
    congr
  right_inv P := by
    apply Subtype.ext
    funext n
    ext x y
    rfl

/-! ### Internal bounded height and external characterization (`main.tex:373`) -/

/-- Kripke–Joyal forcing of "`b` bounds the height of `A` at stage `n`": `b` bounds the height of
`A_k` for every `k ≤ n` (`main.tex:373`). -/
def ForcesHeightBoundAt (A : CausalSet.{u}) (po : ∀ n : ℕ, PartialOrder (A.obj (op n)))
    (n b : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ n → @HasHeightBound (A.obj (op k)) (po k) b

private def maxUpTo (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | n + 1 => max (maxUpTo c n) (c (n + 1))

private lemma le_maxUpTo (c : ℕ → ℕ) : ∀ {k n : ℕ}, k ≤ n → c k ≤ maxUpTo c n := by
  intro k n hkn
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk
    exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
    · exact le_max_right _ _

/-- **External characterization of internal bounded-height domains (`main.tex:373`)**: A causal
poset is internally of bounded height (`∀ n, ∃ b, ∀ k ≤ n, HasHeightBound A_k b`) if and only if
every prefix `A_n` is externally a bounded-height domain. -/
theorem internalBoundedHeight_iff_forall_exists_hasHeightBound
    (A : CausalSet.{u}) (po : ∀ n : ℕ, PartialOrder (A.obj (op n))) :
    (∀ n : ℕ, ∃ b : ℕ, ForcesHeightBoundAt A po n b) ↔
      (∀ n : ℕ, ∃ b : ℕ, @HasHeightBound (A.obj (op n)) (po n) b) := by
  constructor
  · intro h n
    obtain ⟨b, hb⟩ := h n
    exact ⟨b, hb n (le_refl n)⟩
  · intro h n
    classical
    let c : ℕ → ℕ := fun k ↦ (h k).choose
    have hc : ∀ k, @HasHeightBound (A.obj (op k)) (po k) (c k) := fun k ↦ (h k).choose_spec
    exact ⟨maxUpTo c n, fun k hkn ↦ (hc k).mono (le_maxUpTo c hkn)⟩

/-! ### Category `CausalBHDom` of causal bounded-height domains with `⊥` (`main.tex:373, 402`) -/

/-- An internal bounded-height domain with smallest element in the topos of causal sets
(`main.tex:373, 402`). -/
structure CausalBHDom : Type (u + 1) where
  /-- Underlying causal set `ℕᵒᵖ ⥤ Type u`. -/
  toCausalSet : CausalSet.{u}
  /-- Partial order on each prefix set `A_n`. -/
  partialOrder : ∀ n : ℕ, PartialOrder (toCausalSet.obj (op n))
  /-- Smallest element `⊥_n` in each prefix set `A_n`. -/
  orderBot : ∀ n : ℕ, @OrderBot (toCausalSet.obj (op n)) (partialOrder n).toLE
  /-- Restriction maps are monotone. -/
  restrict_mono : ∀ {k n : ℕ} (h : k ≤ n),
    @Monotone _ _ (partialOrder n).toPreorder (partialOrder k).toPreorder
      (toCausalSet.restrict h)
  /-- Restriction maps preserve the smallest element (`main.tex:373`). -/
  restrict_bot : ∀ {k n : ℕ} (h : k ≤ n),
    toCausalSet.restrict h (@Bot.bot _ (orderBot n).toBot) = @Bot.bot _ (orderBot k).toBot
  /-- Stagewise upper bound `b_n` on heights of prefixes up to time `n`. -/
  heightBound : ℕ → ℕ
  /-- `heightBound n` bounds the height of `A_k` for every `k ≤ n` (`main.tex:373`). -/
  forcesHeightBoundAt : ∀ (n k : ℕ), k ≤ n →
    @HasHeightBound (toCausalSet.obj (op k)) (partialOrder k) (heightBound n)

/-- Stagewise prefix type `A_n` of a causal domain `A`. -/
abbrev CausalBHDom.stage (A : CausalBHDom.{u}) (n : ℕ) : Type u :=
  A.toCausalSet.obj (op n)

instance CausalBHDom.instPartialOrderStage (A : CausalBHDom.{u}) (n : ℕ) :
    PartialOrder (A.stage n) :=
  A.partialOrder n

instance CausalBHDom.instOrderBotStage (A : CausalBHDom.{u}) (n : ℕ) :
    OrderBot (A.stage n) :=
  A.orderBot n

/-- Stagewise height bound at time `n` for a causal bounded-height domain. -/
theorem CausalBHDom.hasHeightBound_stage (A : CausalBHDom.{u}) (n : ℕ) :
    HasHeightBound (A.stage n) (A.heightBound n) :=
  A.forcesHeightBoundAt n n (le_refl n)

/-- The `n`-th prefix domain `A_n` packaged as an object of `BHDom`. -/
@[expose]
def CausalBHDom.prefixDomain (A : CausalBHDom.{u}) (n : ℕ) : BHDom.{u} :=
  BHDom.of (A.stage n) (A.heightBound n) (A.hasHeightBound_stage n)

/-- Construct a `CausalBHDom` from stagewise bounds `b : ℕ → ℕ` (taking cumulative maxima). -/
def CausalBHDom.ofPrefixBounds (A : CausalSet.{u})
    (po : ∀ n : ℕ, PartialOrder (A.obj (op n)))
    (ob : ∀ n : ℕ, @OrderBot (A.obj (op n)) (po n).toLE)
    (hmono : ∀ {k n : ℕ} (h : k ≤ n),
      @Monotone _ _ (po n).toPreorder (po k).toPreorder (A.restrict h))
    (hbot : ∀ {k n : ℕ} (h : k ≤ n),
      A.restrict h (@Bot.bot _ (ob n).toBot) = @Bot.bot _ (ob k).toBot)
    (b : ℕ → ℕ) (hb : ∀ n : ℕ, @HasHeightBound (A.obj (op n)) (po n) (b n)) :
    CausalBHDom.{u} where
  toCausalSet := A
  partialOrder := po
  orderBot := ob
  restrict_mono := hmono
  restrict_bot := hbot
  heightBound := maxUpTo b
  forcesHeightBoundAt _ k hkn := (hb k).mono (le_maxUpTo b hkn)

/-! ### Lemma 6: `𝕊_{A_⊥}` is an internal bounded-height domain with `⊥` (`main.tex:377-382`) -/

/-- **Lemma 6 (`main.tex:377-382`)**: For any ordinary type `A` and any `k ≤ n`, `2 ^ n` bounds
the height of `(𝕊_{A_⊥})_k = (Fin k → WithBot (Flat A))`. -/
theorem streamLiftedFlat_forcesHeightBoundAt (A : Type u) (n k : ℕ) (hkn : k ≤ n) :
    HasHeightBound (Fin k → WithBot (Flat A)) (2 ^ n) :=
  (hasHeightBound_fin_fun (hasHeightBound_withBot_flat A) k).mono
    (Nat.pow_le_pow_right (by omega) hkn)

/-- **Lemma 6 (`main.tex:377-382`)**: The causal set `𝕊_{A_⊥}` is an internal bounded-height
domain with smallest element `(⊥, …, ⊥)` and stagewise height bound `2 ^ n`. -/
@[expose]
def streamLiftedFlat (A : Type u) : CausalBHDom.{u} where
  toCausalSet := streamCausalSet (WithBot (Flat A))
  partialOrder n := (inferInstance : PartialOrder (Fin n → WithBot (Flat A)))
  orderBot n := (inferInstance : OrderBot (Fin n → WithBot (Flat A)))
  restrict_mono h _ _ hw i := hw (Fin.castLE h i)
  restrict_bot _ := rfl
  heightBound n := 2 ^ n
  forcesHeightBoundAt := streamLiftedFlat_forcesHeightBoundAt A

/-! ### Internal monotonicity and internal fixed points (`main.tex:386-390`) -/

/-- A causal function `f : A ⟶ B` is internally monotone (in Kripke–Joyal semantics) if and only
if every stage component `f_n : A_n → B_n` is monotone (`main.tex:386, 402`). -/
theorem internallyMonotone_iff_forall_monotone {A B : CausalBHDom.{u}}
    (f : A.toCausalSet ⟶ B.toCausalSet) :
    CausalSet.Valid
        (CausalSet.impPred
          ((internalPartialOrderEquiv A.toCausalSet).symm ⟨A.partialOrder, A.restrict_mono⟩).rel
          { obj := fun n ↦ {p | @LE.le _ (B.partialOrder n.unop).toLE
              (f.app n p.1) (f.app n p.2)}
            map := fun {m n} g p hp ↦ by
              have hnm : n.unop ≤ m.unop := leOfHom g.unop
              have hg_eq : g = (homOfLE hnm).op := by
                apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
              rw [hg_eq]
              have h1 := CausalSet.naturality_restrict f hnm p.1
              have h2 := CausalSet.naturality_restrict f hnm p.2
              change B.toCausalSet.restrict hnm (f.app (op m.unop) p.1) = _ at h1
              change B.toCausalSet.restrict hnm (f.app (op m.unop) p.2) = _ at h2
              change @LE.le _ (B.partialOrder n.unop).toLE
                (f.app (op n.unop) (A.toCausalSet.restrict hnm p.1))
                (f.app (op n.unop) (A.toCausalSet.restrict hnm p.2))
              rw [← h1, ← h2]
              exact B.restrict_mono hnm hp }) ↔
      ∀ n : ℕ, Monotone (f.app (op n)) := by
  rw [CausalSet.valid_impPred_iff]
  constructor
  · intro h n x y hxy
    exact h n (x, y) hxy
  · intro h n p hp
    exact h n hp

/-- An element `a : 1 ⟶ A` is an internal fixed point of `f : A ⟶ A` (i.e., `⊢ f(a) = a`) if and
only if `f_n(a_n) = a_n` at every stage `n` (`main.tex:390`). -/
theorem internalFixedPoint_iff_forall_fixedPoint {A : CausalSet.{u}}
    (f : A ⟶ A) (a : 𝟙_ CausalSet.{u} ⟶ A) :
    CausalSet.Valid (CausalSet.eqPred (a ≫ f) a) ↔
      ∀ n : ℕ, f.app (op n) (a.app (op n) PUnit.unit) = a.app (op n) PUnit.unit := by
  constructor
  · intro h n
    exact (CausalSet.forces_eqPred_iff (a ≫ f) a n PUnit.unit).mp (h n PUnit.unit)
  · intro h n u
    cases u
    exact (CausalSet.forces_eqPred_iff (a ≫ f) a n PUnit.unit).mpr (h n)

/-! ### Morphisms, subcategory inclusion, and Cartesian monoidal structure (`main.tex:402`) -/

/-- Morphisms in `CausalBHDom`: internally monotone causal functions (`main.tex:402`). -/
@[ext]
structure CausalBHDom.Hom (X Y : CausalBHDom.{u}) : Type u where
  /-- Underlying causal morphism (natural transformation in `ℕᵒᵖ ⥤ Type u`). -/
  hom : X.toCausalSet ⟶ Y.toCausalSet
  /-- Stagewise monotonicity (equivalent to internal monotonicity). -/
  monotone : ∀ n : ℕ, Monotone (hom.app (op n))

/-- The `n`-th prefix map `X_n →o Y_n` extracted from a causal monotone morphism. -/
@[expose]
def CausalBHDom.Hom.orderHom {X Y : CausalBHDom.{u}} (f : CausalBHDom.Hom X Y) (n : ℕ) :
    X.stage n →o Y.stage n :=
  ⟨f.hom.app (op n), f.monotone n⟩

instance CausalBHDom.instCategory : Category.{u} CausalBHDom.{u} where
  Hom := CausalBHDom.Hom
  id X := ⟨𝟙 X.toCausalSet, fun _ _ _ h ↦ h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n _ _ h ↦ g.monotone n (f.monotone n h)⟩
  id_comp _ := by ext n x; rfl
  comp_id _ := by ext n x; rfl
  assoc _ _ _ := by ext n x; rfl

/-- Extensionality for morphisms in `CausalBHDom`. -/
@[ext]
theorem CausalBHDom.hom_ext {X Y : CausalBHDom.{u}} {f g : X ⟶ Y}
    (h : ∀ (n : ℕ) (x : X.stage n), f.hom.app (op n) x = g.hom.app (op n) x) : f = g := by
  cases f with
  | mk fhom fmono =>
    cases g with
    | mk ghom gmono =>
      congr
      ext n x
      rcases n with ⟨k⟩
      exact h k x

@[simp]
theorem CausalBHDom.id_hom (X : CausalBHDom.{u}) : (𝟙 X : X ⟶ X).hom = 𝟙 X.toCausalSet := rfl

@[simp]
theorem CausalBHDom.comp_hom {X Y Z : CausalBHDom.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Faithful forgetful functor embedding `CausalBHDom` as a subcategory of the topos `CausalSet`
(`main.tex:402`). -/
def CausalBHDom.forget : CausalBHDom.{u} ⥤ CausalSet.{u} where
  obj X := X.toCausalSet
  map f := f.hom

instance CausalBHDom.forget_faithful : CausalBHDom.forget.{u}.Faithful where
  map_injective {X Y} f g h := by
    ext n x
    exact types_congr_hom (congrArg (fun φ : X.toCausalSet ⟶ Y.toCausalSet ↦ φ.app (op n)) h) x

/-- Terminal causal bounded-height domain `1` (`main.tex:402`). -/
@[expose]
def CausalBHDom.unit : CausalBHDom.{u} where
  toCausalSet := 𝟙_ CausalSet.{u}
  partialOrder _ := (inferInstance : PartialOrder PUnit.{u + 1})
  orderBot _ := (inferInstance : OrderBot PUnit.{u + 1})
  restrict_mono _ _ _ _ := @le_rfl PUnit.{u + 1} inferInstance _
  restrict_bot _ := rfl
  heightBound _ := 1
  forcesHeightBoundAt _ _ _ := hasHeightBound_punit

/-- Cartesian product of two causal bounded-height domains. -/
@[expose]
def CausalBHDom.prod (X Y : CausalBHDom.{u}) : CausalBHDom.{u} where
  toCausalSet := X.toCausalSet ⊗ Y.toCausalSet
  partialOrder n := @Prod.instPartialOrder (X.stage n) (Y.stage n)
    (X.partialOrder n) (Y.partialOrder n)
  orderBot n := @Prod.instOrderBot (X.stage n) (Y.stage n)
    (X.partialOrder n).toLE (Y.partialOrder n).toLE (X.orderBot n) (Y.orderBot n)
  restrict_mono h _ _ hp := ⟨X.restrict_mono h hp.1, Y.restrict_mono h hp.2⟩
  restrict_bot h := Prod.ext (X.restrict_bot h) (Y.restrict_bot h)
  heightBound n := X.heightBound n * Y.heightBound n
  forcesHeightBoundAt n k hkn :=
    hasHeightBound_prod (X.forcesHeightBoundAt n k hkn) (Y.forcesHeightBoundAt n k hkn)

instance CausalBHDom.instMonoidalCategoryStruct : MonoidalCategoryStruct CausalBHDom.{u} where
  tensorObj := CausalBHDom.prod
  whiskerLeft X _ _ f := ⟨X.toCausalSet ◁ f.hom, fun n _ _ hp ↦ ⟨hp.1, f.monotone n hp.2⟩⟩
  whiskerRight f Y := ⟨f.hom ▷ Y.toCausalSet, fun n _ _ hp ↦ ⟨f.monotone n hp.1, hp.2⟩⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, fun n _ _ hp ↦ ⟨f.monotone n hp.1, g.monotone n hp.2⟩⟩
  tensorUnit := CausalBHDom.unit
  associator X Y Z :=
    { hom := ⟨(α_ X.toCausalSet Y.toCausalSet Z.toCausalSet).hom,
        fun _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩
      inv := ⟨(α_ X.toCausalSet Y.toCausalSet Z.toCausalSet).inv,
        fun _ _ _ h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
      hom_inv_id := by ext n x; rfl
      inv_hom_id := by ext n x; rfl }
  leftUnitor X :=
    { hom := ⟨(λ_ X.toCausalSet).hom, fun _ _ _ h ↦ h.2⟩
      inv := ⟨(λ_ X.toCausalSet).inv, fun _ _ _ h ↦ ⟨le_rfl, h⟩⟩
      hom_inv_id := by ext n ⟨⟨⟩, _⟩; rfl
      inv_hom_id := by ext n _; rfl }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.toCausalSet).hom, fun _ _ _ h ↦ h.1⟩
      inv := ⟨(ρ_ X.toCausalSet).inv, fun _ _ _ h ↦ ⟨h, le_rfl⟩⟩
      hom_inv_id := by ext n ⟨_, ⟨⟩⟩; rfl
      inv_hom_id := by ext n _; rfl }

instance CausalBHDom.instMonoidalCategory : MonoidalCategory CausalBHDom.{u} where
  tensorHom_def _ _ := by ext n _; rfl
  id_tensorHom_id _ _ := by ext n _; rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext n _; rfl
  whiskerLeft_id _ _ := by ext n _; rfl
  id_whiskerRight _ _ := by ext n _; rfl
  associator_naturality _ _ _ := by ext n _; rfl
  leftUnitor_naturality _ := by ext n _; rfl
  rightUnitor_naturality _ := by ext n _; rfl
  pentagon _ _ _ _ := by ext n _; rfl
  triangle _ _ := by ext n _; rfl

instance CausalBHDom.instSemiCartesianMonoidalCategory :
    SemiCartesianMonoidalCategory CausalBHDom.{u} where
  isTerminalTensorUnit :=
    Limits.IsTerminal.ofUniqueHom
      (fun X ↦ ⟨toUnit X.toCausalSet, fun _ _ _ _ ↦ le_rfl⟩)
      (fun _ _ ↦ by ext n _; rfl)
  fst X Y := ⟨fst X.toCausalSet Y.toCausalSet, fun _ _ _ h ↦ h.1⟩
  snd X Y := ⟨snd X.toCausalSet Y.toCausalSet, fun _ _ _ h ↦ h.2⟩
  fst_def _ _ := by ext n _; rfl
  snd_def _ _ := by ext n _; rfl

instance CausalBHDom.instCartesianMonoidalCategory :
    CartesianMonoidalCategory CausalBHDom.{u} where
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.IsLimit.mk _
      (fun f g ↦ ⟨lift f.hom g.hom, fun n _ _ h ↦ ⟨f.monotone n h, g.monotone n h⟩⟩)
      (fun _ _ ↦ by ext n _; rfl)
      (fun _ _ ↦ by ext n _; rfl)
      (fun _ _ _ hm₁ hm₂ ↦ by
        ext n x
        apply Prod.ext
        · exact types_congr_hom (congrArg (fun k : _ ⟶ X ↦ k.hom.app (op n)) hm₁) x
        · exact types_congr_hom (congrArg (fun k : _ ⟶ Y ↦ k.hom.app (op n)) hm₂) x)

instance CausalBHDom.instBraidedCategory : BraidedCategory CausalBHDom.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

@[simp]
theorem CausalBHDom.lift_hom_app {T X Y : CausalBHDom.{u}} (f : T ⟶ X) (g : T ⟶ Y)
    (n : ℕ) (t : T.stage n) :
    (lift f g).hom.app (op n) t = (f.hom.app (op n) t, g.hom.app (op n) t) := by
  have h1 := types_congr_hom (congrArg (fun k : T ⟶ X ↦ k.hom.app (op n)) (lift_fst f g)) t
  have h2 := types_congr_hom (congrArg (fun k : T ⟶ Y ↦ k.hom.app (op n)) (lift_snd f g)) t
  exact Prod.ext h1 h2

@[simp]
theorem CausalBHDom.fst_hom_app {X Y : CausalBHDom.{u}} (n : ℕ)
    (p : (X ⊗ Y : CausalBHDom.{u}).stage n) :
    (fst X Y).hom.app (op n) p = p.1 := by rfl

@[simp]
theorem CausalBHDom.snd_hom_app {X Y : CausalBHDom.{u}} (n : ℕ)
    (p : (X ⊗ Y : CausalBHDom.{u}).stage n) :
    (snd X Y).hom.app (op n) p = p.2 := by rfl

/-- The `n`-th prefix map `A_n × X_n →o Y_n` extracted from a binary causal morphism `A ⊗ X ⟶ Y`. -/
@[expose]
def CausalBHDom.Hom.prodOrderHom {A X Y : CausalBHDom.{u}} (f : A ⊗ X ⟶ Y) (n : ℕ) :
    A.stage n × X.stage n →o Y.stage n :=
  ⟨fun p ↦ f.hom.app (op n) p, f.monotone n⟩

/-! ### Lifting the local fixed-point operator & traces (Section 2.3, `main.tex:394-414`) -/

private lemma restrict_iterate_localFix {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X)
    {k n : ℕ} (h : k ≤ n) (a : A.stage n) :
    ∀ m : ℕ,
      X.toCausalSet.restrict h ((OrderHom.curry (f.prodOrderHom n) a)^[m] ⊥) =
        (OrderHom.curry (f.prodOrderHom k) (A.toCausalSet.restrict h a))^[m] ⊥
  | 0 => X.restrict_bot h
  | m + 1 => by
    simp only [Function.iterate_succ_apply']
    have hnat :=
      CausalSet.naturality_restrict f.hom h (a, (OrderHom.curry (f.prodOrderHom n) a)^[m] ⊥)
    have hres :
        (A ⊗ X : CausalBHDom.{u}).toCausalSet.restrict h
            (a, (OrderHom.curry (f.prodOrderHom n) a)^[m] ⊥) =
          (A.toCausalSet.restrict h a,
            X.toCausalSet.restrict h ((OrderHom.curry (f.prodOrderHom n) a)^[m] ⊥)) := rfl
    change X.toCausalSet.restrict h
        (f.hom.app (op n) (a, (OrderHom.curry (f.prodOrderHom n) a)^[m] ⊥)) =
      f.hom.app (op k)
        (A.toCausalSet.restrict h a,
          (OrderHom.curry (f.prodOrderHom k) (A.toCausalSet.restrict h a))^[m] ⊥)
    rw [hnat, hres, restrict_iterate_localFix f h a m]

/-- Stagewise restriction compatibility of `localFix` for any causal monotone morphism
`f : A ⊗ X ⟶ X` (`main.tex:406`). -/
theorem CausalBHDom.restrict_localFix {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X)
    {k n : ℕ} (h : k ≤ n) (a : A.stage n) :
    X.toCausalSet.restrict h (localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) a) =
      localFix (X.hasHeightBound_stage k) (f.prodOrderHom k) (A.toCausalSet.restrict h a) := by
  rw [localFix_apply, localFix_apply, restrict_iterate_localFix f h a (X.heightBound n)]
  have hb_k : HasHeightBound (X.stage k) (X.heightBound n) := X.forcesHeightBoundAt n k h
  exact iterate_heightBound_eq_of_hasHeightBound hb_k (X.hasHeightBound_stage k)
    (OrderHom.curry (f.prodOrderHom k) (A.toCausalSet.restrict h a))

/-- The lifted external local fixed-point operator `μ : (A ⊗ X ⟶ X) → (A ⟶ X)` on `CausalBHDom`
(`main.tex:406`). -/
def CausalBHDom.fix {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X) : A ⟶ X where
  hom :=
    CausalSet.homMkOfStep
      (fun n a ↦ localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) a)
      (fun n a ↦ CausalBHDom.restrict_localFix f (Nat.le_succ n) a)
  monotone n x y hxy := by
    have hx : (CausalSet.homMkOfStep
        (fun n a ↦ localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) a)
        (fun n a ↦ CausalBHDom.restrict_localFix f (Nat.le_succ n) a)).app (op n) x =
        localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) x :=
      CausalSet.homMkOfStep_app _ _ n x
    have hy : (CausalSet.homMkOfStep
        (fun n a ↦ localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) a)
        (fun n a ↦ CausalBHDom.restrict_localFix f (Nat.le_succ n) a)).app (op n) y =
        localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) y :=
      CausalSet.homMkOfStep_app _ _ n y
    exact le_trans (le_of_eq hx)
      (le_trans ((localFix (X.hasHeightBound_stage n) (f.prodOrderHom n)).monotone hxy)
        (le_of_eq hy.symm))

/-- Stagewise evaluation of `CausalBHDom.fix f` at prefix `n`. -/
@[simp]
theorem CausalBHDom.fix_hom_app {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X)
    (n : ℕ) (a : A.stage n) :
    (CausalBHDom.fix f).hom.app (op n) a =
      localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) a :=
  CausalSet.homMkOfStep_app _ _ n a

/-- Internal predicate on `A.functorHom X` characterizing stage-`n` prefixes of the local least
fixed-point map of `f : A ⊗ X ⟶ X` (`main.tex:406`). -/
def CausalBHDom.localFixSubfunctor {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X) :
    Subfunctor (A.toCausalSet.functorHom X.toCausalSet) where
  obj n := {g | ∀ (k : ℕ) (hk : k ≤ n.unop) (a : A.stage k),
    IsLeast (Function.fixedPoints (fun x ↦ f.hom.app (op k) (a, x)))
      (g.app (op k) (homOfLE hk).op a)}
  map {m n} φ g hg k hk a := by
    have hnm : n.unop ≤ m.unop := leOfHom φ.unop
    have hkm : k ≤ m.unop := le_trans hk hnm
    have hφ_eq : φ = (homOfLE hnm).op := by
      apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
    have hcomp : φ ≫ (homOfLE hk).op = (homOfLE hkm).op := by
      rw [hφ_eq, ← op_comp, homOfLE_comp]
    have hval : ((A.toCausalSet.functorHom X.toCausalSet).map φ g).app (op k) (homOfLE hk).op a =
        g.app (op k) (homOfLE hkm).op a := by
      change g.app (op k) (φ ≫ (homOfLE hk).op) a = _
      rw [hcomp]
    rw [hval]
    exact hg k hkm a

/-- **Topos-theoretic lifting via unique internal existence (`main.tex:406`)**: At every stage `n`,
there is a unique prefix in `localFixSubfunctor f`; by
`existsUnique_globalSection_of_forall_existsUnique` it yields a unique global section `1 ⟶ X^A`,
which corresponds under `globalSectionEquivHom` to `(CausalBHDom.fix f).hom`. -/
theorem CausalBHDom.existsUnique_localFix_globalSection {A X : CausalBHDom.{u}} (f : A ⊗ X ⟶ X) :
    ∃! s : 𝟙_ CausalSet.{u} ⟶ A.toCausalSet.functorHom X.toCausalSet,
      (∀ n : ℕ,
        CausalSet.Forces (CausalBHDom.localFixSubfunctor f) n (s.app (op n) PUnit.unit)) ∧
        CausalSet.globalSectionEquivHom A.toCausalSet X.toCausalSet s =
          (CausalBHDom.fix f).hom := by
  have hstage : ∀ n : ℕ, ∃! g : (A.toCausalSet.functorHom X.toCausalSet).obj (op n),
      CausalSet.Forces (CausalBHDom.localFixSubfunctor f) n g := by
    intro n
    let g₀ : (A.toCausalSet.functorHom X.toCausalSet).obj (op n) :=
      ((CausalSet.globalSectionEquivHom A.toCausalSet X.toCausalSet).symm
        (CausalBHDom.fix f).hom).app (op n) PUnit.unit
    refine ⟨g₀, ?_, ?_⟩
    · intro k hk a
      have hval :=
        CausalSet.globalSectionEquivHom_symm_app_app (CausalBHDom.fix f).hom n k hk a
      change IsLeast (Function.fixedPoints (fun x ↦ f.hom.app (op k) (a, x)))
        (g₀.app (op k) (homOfLE hk).op a)
      rw [hval, CausalBHDom.fix_hom_app]
      exact localFix_isLeast_fixedPoints (X.hasHeightBound_stage k) (f.prodOrderHom k) a
    · intro g hg
      apply Functor.functorHom_ext
      intro Y φ
      rcases Y with ⟨k⟩
      apply TypeCat.homEquiv.injective
      funext a
      have hk : k ≤ n := leOfHom φ.unop
      have hφ : φ = (homOfLE hk).op := by
        apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
      rw [hφ]
      change g.app (op k) (homOfLE hk).op a = g₀.app (op k) (homOfLE hk).op a
      rw [CausalSet.globalSectionEquivHom_symm_app_app (CausalBHDom.fix f).hom n k hk a,
        CausalBHDom.fix_hom_app]
      have h1 := hg k hk a
      have h2 := localFix_isLeast_fixedPoints (X.hasHeightBound_stage k) (f.prodOrderHom k) a
      exact le_antisymm (h1.2 h2.1) (h2.2 h1.1)
  obtain ⟨s, hs, hs_uniq⟩ :=
    CausalSet.existsUnique_globalSection_of_forall_existsUnique
      (CausalBHDom.localFixSubfunctor f) hstage
  have hs_eq :
      CausalSet.globalSectionEquivHom A.toCausalSet X.toCausalSet s = (CausalBHDom.fix f).hom := by
    let s₀ :=
      (CausalSet.globalSectionEquivHom A.toCausalSet X.toCausalSet).symm (CausalBHDom.fix f).hom
    have hs₀ : ∀ n : ℕ,
        CausalSet.Forces (CausalBHDom.localFixSubfunctor f) n (s₀.app (op n) PUnit.unit) := by
      intro n k hk a
      have hval :=
        CausalSet.globalSectionEquivHom_symm_app_app (CausalBHDom.fix f).hom n k hk a
      change IsLeast (Function.fixedPoints (fun x ↦ f.hom.app (op k) (a, x)))
        ((s₀.app (op n) PUnit.unit).app (op k) (homOfLE hk).op a)
      rw [hval, CausalBHDom.fix_hom_app]
      exact localFix_isLeast_fixedPoints (X.hasHeightBound_stage k) (f.prodOrderHom k) a
    have heq : s = s₀ := (hs_uniq s₀ hs₀).symm
    rw [heq]
    exact (CausalSet.globalSectionEquivHom A.toCausalSet X.toCausalSet).apply_symm_apply _
  exact ⟨s, ⟨hs, hs_eq⟩, fun s' ⟨hs', _⟩ ↦ hs_uniq s' hs'⟩

/-- The lifted local fixed-point operator makes `CausalBHDom` a `ConwayFixedPointCategory`
(Section 2.3, `main.tex:406-410`). -/
instance CausalBHDom.instConwayFixedPointCategory : ConwayFixedPointCategory CausalBHDom.{u} where
  fix := CausalBHDom.fix
  fix_eq {A X} f := by
    ext n a
    rw [CausalBHDom.fix_hom_app, CausalBHDom.comp_hom]
    change localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) a =
      f.hom.app (op n) ((lift (𝟙 A) (CausalBHDom.fix f)).hom.app (op n) a)
    rw [CausalBHDom.lift_hom_app, CausalBHDom.fix_hom_app]
    exact (localFix_eq (X.hasHeightBound_stage n) (f.prodOrderHom n) a).symm
  fix_natural_left {A B X} f g := by
    ext n b
    rw [CausalBHDom.fix_hom_app]
    have hcomp : ((g ▷ X) ≫ f).prodOrderHom n =
        (f.prodOrderHom n).comp ((g.orderHom n).prodMap OrderHom.id) := by
      ext ⟨b₀, x₀⟩; rfl
    rw [hcomp]
    have hnat := congrArg (fun k : B.stage n →o X.stage n ↦ k b)
      (localFix_natural_left (X.hasHeightBound_stage n) (f.prodOrderHom n) (g.orderHom n))
    refine hnat.trans ?_
    change localFix (X.hasHeightBound_stage n) (f.prodOrderHom n) (g.hom.app (op n) b) =
      (CausalBHDom.fix f).hom.app (op n) (g.hom.app (op n) b)
    rw [CausalBHDom.fix_hom_app]
  fix_dinatural {A X Y} f g := by
    ext n a
    rw [CausalBHDom.fix_hom_app]
    have hl : (f ≫ g).prodOrderHom n = (g.orderHom n).comp (f.prodOrderHom n) := by
      ext ⟨a₀, x₀⟩; rfl
    have hr : ((A ◁ g) ≫ f).prodOrderHom n =
        (f.prodOrderHom n).comp (OrderHom.id.prodMap (g.orderHom n)) := by
      ext ⟨a₀, y₀⟩; rfl
    rw [hl]
    have hnat := congrArg (fun k : A.stage n →o X.stage n ↦ k a)
      (localFix_natural_right (X.hasHeightBound_stage n) (Y.hasHeightBound_stage n)
        (f.prodOrderHom n) (g.orderHom n))
    refine hnat.trans ?_
    change g.hom.app (op n)
        (localFix (Y.hasHeightBound_stage n)
          ((f.prodOrderHom n).comp (OrderHom.id.prodMap (g.orderHom n))) a) =
      g.hom.app (op n) ((CausalBHDom.fix ((A ◁ g) ≫ f)).hom.app (op n) a)
    rw [CausalBHDom.fix_hom_app, hr]
  fix_bekic {A X Y} f g := by
    apply CausalBHDom.hom_ext
    intro n a
    let f' : (A.stage n × X.stage n) × Y.stage n →o X.stage n := f.prodOrderHom n
    let g' : (A.stage n × X.stage n) × Y.stage n →o Y.stage n := g.prodOrderHom n
    have hbek := congrArg (fun k : A.stage n →o X.stage n × Y.stage n ↦ k a)
      (localFix_bekic (X.hasHeightBound_stage n) (Y.hasHeightBound_stage n) f' g')
    have hfg_eq :
        ((α_ A X Y).inv ≫ lift f g).prodOrderHom n =
          (f'.prod g').comp
            (OrderIso.prodAssoc (A.stage n) (X.stage n)
              (Y.stage n)).symm.toOrderEmbedding.toOrderHom := by
      ext ⟨a₀, x₀, y₀⟩
      change (lift f g).hom.app (op n) ((a₀, x₀), y₀) = _
      exact CausalBHDom.lift_hom_app f g n ((a₀, x₀), y₀)
    have hfcomp_eq :
        (lift (𝟙 (A ⊗ X)) (CausalBHDom.fix g) ≫ f).prodOrderHom n =
          f'.comp (OrderHom.id.prod (localFix (Y.hasHeightBound_stage n) g')) := by
      ext ⟨a₀, x₀⟩
      have h1 := CausalBHDom.lift_hom_app (𝟙 (A ⊗ X)) (CausalBHDom.fix g) n (a₀, x₀)
      have h2 := CausalBHDom.fix_hom_app g n (a₀, x₀)
      exact congrArg (f.hom.app (op n)) (h1.trans (Prod.ext rfl h2))
    have hlhs :
        (CausalBHDom.fix ((α_ A X Y).inv ≫ lift f g)).hom.app (op n) a =
          localFix (hasHeightBound_prod (X.hasHeightBound_stage n) (Y.hasHeightBound_stage n))
            ((f'.prod g').comp
              (OrderIso.prodAssoc (A.stage n) (X.stage n)
                (Y.stage n)).symm.toOrderEmbedding.toOrderHom) a := by
      refine (CausalBHDom.fix_hom_app ((α_ A X Y).inv ≫ lift f g) n a).trans ?_
      have hb := hasHeightBound_prod (X.hasHeightBound_stage n) (Y.hasHeightBound_stage n)
      exact congrArg (fun k ↦ localFix hb k a) hfg_eq
    refine hlhs.trans (hbek.trans ?_)
    rw [CausalBHDom.lift_hom_app]
    have hfirst :
        localFix (X.hasHeightBound_stage n)
            (f'.comp (OrderHom.id.prod (localFix (Y.hasHeightBound_stage n) g'))) a =
          (CausalBHDom.fix (lift (𝟙 (A ⊗ X)) (CausalBHDom.fix g) ≫ f)).hom.app (op n) a := by
      rw [CausalBHDom.fix_hom_app, hfcomp_eq]
    apply Prod.ext
    · exact hfirst
    · have h2 := CausalBHDom.lift_hom_app (𝟙 A)
        (CausalBHDom.fix (lift (𝟙 (A ⊗ X)) (CausalBHDom.fix g) ≫ f)) n a
      have h3 := CausalBHDom.fix_hom_app g n
        ((lift (𝟙 A) (CausalBHDom.fix (lift (𝟙 (A ⊗ X)) (CausalBHDom.fix g) ≫ f))).hom.app
          (op n) a)
      have hpair :
          (OrderHom.id.prod
              (localFix (X.hasHeightBound_stage n)
                (f'.comp (OrderHom.id.prod (localFix (Y.hasHeightBound_stage n) g'))))) a =
            ((lift (𝟙 A) (CausalBHDom.fix (lift (𝟙 (A ⊗ X)) (CausalBHDom.fix g) ≫ f))).hom.app
              (op n) a) := by
        rw [h2]
        exact Prod.ext rfl hfirst
      exact (congrArg (localFix (Y.hasHeightBound_stage n) g') hpair).trans h3.symm

/-- **Main Theorem (`main.tex:52, 414`)**: The category `CausalBHDom` of causal bounded-height
domains with smallest element is a traced symmetric (Cartesian) monoidal category. In particular,
sequential circuits validate all equational laws of traced categories. -/
instance CausalBHDom.instTracedMonoidalCategory : TracedMonoidalCategory CausalBHDom.{u} :=
  TracedMonoidalCategory.ofConwayFixedPoint

/-- Pointwise evaluation formula for traces in `CausalBHDom`: the trace at stage `n` is given by
evaluating the stage-`n` output projection at the stage-`n` least fixed point. -/
theorem CausalBHDom.trace_hom_app {A B X : CausalBHDom.{u}} (f : A ⊗ X ⟶ B ⊗ X)
    (n : ℕ) (a : A.stage n) :
    (TracedMonoidalCategory.trace f).hom.app (op n) a =
      (f.hom.app (op n)
        (a, localFix (X.hasHeightBound_stage n) ((f ≫ snd B X).prodOrderHom n) a)).1 := by
  have htr := TracedMonoidalCategory.trace_ofConwayFixedPoint f
  rw [htr]
  have hfix : ConwayFixedPointCategory.fix (f ≫ snd B X) = CausalBHDom.fix (f ≫ snd B X) := rfl
  rw [hfix]
  change (f ≫ fst B X).hom.app (op n)
      ((lift (𝟙 A) (CausalBHDom.fix (f ≫ snd B X))).hom.app (op n) a) = _
  have h1 := CausalBHDom.lift_hom_app (𝟙 A) (CausalBHDom.fix (f ≫ snd B X)) n a
  have h2 := CausalBHDom.fix_hom_app (f ≫ snd B X) n a
  exact congrArg (fun p ↦ (f.hom.app (op n) p).1) (h1.trans (Prod.ext rfl h2))

end Papers.arxiv_1807_07159

end

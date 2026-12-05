module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Spiwack, "Circuits via topoi",
   arXiv:1807.07159, https://arxiv.org/abs/1807.07159. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Topos.Sheaf

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Basic

/-!
# The Topos of Causal Sets and Kripke–Joyal Semantics (Section 2.1)

This module formalizes Section 2.1 ("Causal sets") and the topos-theoretic Kripke–Joyal
machinery used in Sections 2.2–2.3 of Arnaud Spiwack, *Circuits via topoi*
(`arXiv:1807.07159`, `main.tex:319-410`).

## Main definitions

- `CausalSet`: the presheaf topos `ℕᵒᵖ ⥤ Type u` over the natural ordering of `ℕ`
  (Definition 4, `main.tex:331-333`).
- `CausalSet.restrict`, `CausalSet.stepRestrict`, `CausalSet.ofStep`: restriction maps and
  step-indexed presentation of causal sets and causal functions (`main.tex:341`).
- `streamCausalSet`: the stream causal set `𝕊_A` with `(𝕊_A)_n = Fin n → A` and prefix-dropping
  restriction `r_n(w · a) = w` (`main.tex:341`).
- `CausalSet.Forces`, `CausalSet.Valid`, `CausalSet.impPred`, `CausalSet.eqPred`,
  `CausalSet.forallPred`, `CausalSet.existsPred`: Kripke–Joyal internal logic via `Subfunctor`
  (`main.tex:349, 361`).
- `CausalSet.listObj`, `CausalSet.listNil`, `CausalSet.listCons`, `CausalSet.listFold`:
  causal lists as the initial algebra of `X ↦ A × X + 1` (`main.tex:369`).

## Main results

- `CausalSet.homEquivStep`: causal functions correspond bijectively to families commuting with
  one-step restriction maps `r_n` (`main.tex:341`).
- `streamCausalSet_stepRestrict_snoc`, `streamCausalSet_hom_snoc`: causal arrows on `𝕊_A`
  agree with causal functions of stream prefixes (`main.tex:323, 341`).
- `CausalSet.valid_impPred_iff`: toplevel Kripke–Joyal implication simplifies to pointwise
  implication (`main.tex:361` footnote).
- `CausalSet.globalSectionEquivHom`: causal functions `A ⟶ B` correspond to global sections
  `𝟙_ CausalSet ⟶ B^A` (`main.tex:402`).
- `CausalSet.existsUnique_globalSection_of_forall_existsUnique`: unique internal existence
  produces a unique global section (`main.tex:406`).
- `CausalSet.listFold_nil`, `CausalSet.listFold_cons`, `CausalSet.listFold_unique`: universal
  property of `listObj A` as the initial algebra of `X ↦ A × X + 1` (`main.tex:369`).
-/

public section

namespace Papers.arxiv_1807_07159

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe u

/-! ### Definition 4: Topos of causal sets -/

/-- **Definition 4 (Causal sets, `main.tex:331-333`)**: The topos of causal sets is the category
of presheaves `ℕᵒᵖ ⥤ Type u` over `(ℕ, ≤)`. -/
abbrev CausalSet : Type (u + 1) := ℕᵒᵖ ⥤ Type u

/-- The topos of causal sets is a Cartesian monoidal category (from Mathlib). -/
@[instance_reducible]
def causalSetCartesianMonoidal : CartesianMonoidalCategory CausalSet.{u} :=
  inferInstance

/-- The topos of causal sets is Cartesian closed (from Mathlib). -/
@[instance_reducible]
def causalSetMonoidalClosed : MonoidalClosed CausalSet.{u} :=
  inferInstance

/-- The topos of causal sets has a subobject classifier `Ω` (from Mathlib). -/
theorem causalSetHasSubobjectClassifier : HasSubobjectClassifier CausalSet.{u} :=
  inferInstance

/-! ### Prefixes and restriction maps -/

/-- Restriction map `r^{n-k} : A_n → A_k` for `k ≤ n` (`main.tex:341, 361`). -/
@[expose]
def CausalSet.restrict (A : CausalSet.{u}) {k n : ℕ} (h : k ≤ n) :
    A.obj (op n) → A.obj (op k) :=
  A.map (homOfLE h).op

/-- One-step restriction map `r_n : A_{n+1} → A_n` (`main.tex:341`). -/
@[expose]
def CausalSet.stepRestrict (A : CausalSet.{u}) (n : ℕ) :
    A.obj (op (n + 1)) → A.obj (op n) :=
  A.restrict (Nat.le_succ n)

@[simp]
theorem CausalSet.restrict_refl (A : CausalSet.{u}) (n : ℕ) (x : A.obj (op n)) :
    A.restrict (le_refl n) x = x := by
  have hid : (homOfLE (le_refl n)).op = 𝟙 (op n) := by
    apply Quiver.Hom.unop_inj
    exact Subsingleton.elim _ _
  change (A.map (homOfLE (le_refl n)).op) x = x
  rw [hid, A.map_id]
  rfl

@[simp]
theorem CausalSet.restrict_comp (A : CausalSet.{u}) {j k n : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n) (x : A.obj (op n)) :
    A.restrict hjk (A.restrict hkn x) = A.restrict (le_trans hjk hkn) x := by
  have hcomp : (homOfLE hkn).op ≫ (homOfLE hjk).op = (homOfLE (le_trans hjk hkn)).op := by
    apply Quiver.Hom.unop_inj
    exact Subsingleton.elim _ _
  change (A.map (homOfLE hkn).op ≫ A.map (homOfLE hjk).op) x =
    A.map (homOfLE (le_trans hjk hkn)).op x
  rw [← A.map_comp, hcomp]

theorem CausalSet.naturality_restrict {A B : CausalSet.{u}} (f : A ⟶ B)
    {k n : ℕ} (h : k ≤ n) (x : A.obj (op n)) :
    B.restrict h (f.app (op n) x) = f.app (op k) (A.restrict h x) :=
  (types_congr_hom (f.naturality (homOfLE h).op) x).symm

theorem CausalSet.naturality_stepRestrict {A B : CausalSet.{u}} (f : A ⟶ B)
    (n : ℕ) (x : A.obj (op (n + 1))) :
    B.stepRestrict n (f.app (op (n + 1)) x) = f.app (op n) (A.stepRestrict n x) :=
  CausalSet.naturality_restrict f (Nat.le_succ n) x

/-! ### Step-indexed presentation of causal sets and causal functions (`main.tex:341`) -/

/-- Iterated one-step restriction `r^d : F (k + d) → F k` (`main.tex:341`). -/
@[expose]
def CausalSet.iterStepRestrict (F : ℕ → Type u) (r : ∀ n, F (n + 1) → F n) :
    ∀ (k d : ℕ), F (k + d) → F k
  | _, 0, x => x
  | k, d + 1, x => CausalSet.iterStepRestrict F r k d (r (k + d) x)

private lemma cast_stepRestrict (F : ℕ → Type u) (r : ∀ n, F (n + 1) → F n)
    {a b : ℕ} (h : a = b) (x : F (a + 1)) :
    r b (cast (congrArg F (congrArg (· + 1) h)) x) = cast (congrArg F h) (r a x) := by
  subst h
  rfl

private lemma iterStepRestrict_add (F : ℕ → Type u) (r : ∀ n, F (n + 1) → F n)
    (j d₁ d₂ : ℕ) (x : F ((j + d₁) + d₂)) :
    CausalSet.iterStepRestrict F r j d₁ (CausalSet.iterStepRestrict F r (j + d₁) d₂ x) =
      CausalSet.iterStepRestrict F r j (d₁ + d₂)
        (cast (congrArg F (Nat.add_assoc j d₁ d₂)) x) := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    have hcomm := cast_stepRestrict F r (Nat.add_assoc j d₁ d₂) x
    change CausalSet.iterStepRestrict F r j d₁
        (CausalSet.iterStepRestrict F r (j + d₁) d₂ (r ((j + d₁) + d₂) x)) =
      CausalSet.iterStepRestrict F r j (d₁ + d₂)
        (r (j + (d₁ + d₂)) (cast (congrArg F (Nat.add_assoc j d₁ (d₂ + 1))) x))
    rw [ih (r ((j + d₁) + d₂) x)]
    congr 1
    exact hcomm.symm

private lemma iterStepRestrict_comp (F : ℕ → Type u) (r : ∀ n, F (n + 1) → F n)
    {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) (x : F m) :
    CausalSet.iterStepRestrict F r n (k - n)
        (cast (congrArg F (Nat.add_sub_of_le hnk).symm)
          (CausalSet.iterStepRestrict F r k (m - k)
            (cast (congrArg F (Nat.add_sub_of_le hkm).symm) x))) =
      CausalSet.iterStepRestrict F r n (m - n)
        (cast (congrArg F (Nat.add_sub_of_le (le_trans hnk hkm)).symm) x) := by
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hnk
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have h1 : n + d₁ - n = d₁ := Nat.add_sub_cancel_left n d₁
  have h2 : n + d₁ + d₂ - (n + d₁) = d₂ := Nat.add_sub_cancel_left (n + d₁) d₂
  have h3 : n + d₁ + d₂ - n = d₁ + d₂ := by omega
  have haux : ∀ {a b : ℕ} (h : a = b) (e₁ : n + a = n + d₁ + d₂) (e₂ : n + b = n + d₁ + d₂),
      CausalSet.iterStepRestrict F r n a (cast (congrArg F e₁.symm) x) =
        CausalSet.iterStepRestrict F r n b (cast (congrArg F e₂.symm) x) := by
    intro a b h _ _
    subst h
    rfl
  have haux2 : ∀ {a : ℕ} (h : a = d₁) (e₁ : n + a = n + d₁) (y : F (n + d₁)),
      CausalSet.iterStepRestrict F r n a (cast (congrArg F e₁.symm) y) =
        CausalSet.iterStepRestrict F r n d₁ y := by
    intro a h _ y
    subst h
    rfl
  have haux3 : ∀ {a : ℕ} (h : a = d₂) (e₁ : (n + d₁) + a = (n + d₁) + d₂),
      CausalSet.iterStepRestrict F r (n + d₁) a (cast (congrArg F e₁.symm) x) =
        CausalSet.iterStepRestrict F r (n + d₁) d₂ x := by
    intro a h _
    subst h
    rfl
  rw [haux2 h1 (Nat.add_sub_of_le hnk), haux3 h2 (Nat.add_sub_of_le hkm),
    haux h3 (Nat.add_sub_of_le (le_trans hnk hkm)) (Nat.add_assoc n d₁ d₂).symm]
  exact iterStepRestrict_add F r n d₁ d₂ x

/-- Construct a causal set from a family of prefix sets `(F n)` and one-step restriction maps
`r n : F (n + 1) → F n` (`main.tex:341`). -/
@[expose]
def CausalSet.ofStep (F : ℕ → Type u) (r : ∀ n, F (n + 1) → F n) : CausalSet.{u} where
  obj n := F n.unop
  map {m n} f := TypeCat.ofHom fun x ↦
    let h : n.unop ≤ m.unop := leOfHom f.unop
    CausalSet.iterStepRestrict F r n.unop (m.unop - n.unop)
      (cast (congrArg F (Nat.add_sub_of_le h).symm) x)
  map_id n := by
    ext x
    change CausalSet.iterStepRestrict F r n.unop (n.unop - n.unop)
        (cast (congrArg F (Nat.add_sub_of_le (le_refl n.unop)).symm) x) = x
    have h0 : n.unop - n.unop = 0 := Nat.sub_self n.unop
    have haux : ∀ {a : ℕ} (h : a = 0) (e : n.unop + a = n.unop),
        CausalSet.iterStepRestrict F r n.unop a (cast (congrArg F e.symm) x) = x := by
      intro a h _
      subst h
      rfl
    exact haux h0 (Nat.add_sub_of_le (le_refl n.unop))
  map_comp {m k n} f g := by
    ext x
    exact (iterStepRestrict_comp F r (leOfHom g.unop) (leOfHom f.unop) x).symm

/-- The one-step restriction of `CausalSet.ofStep F r` recovers `r`. -/
@[simp]
theorem CausalSet.ofStep_stepRestrict (F : ℕ → Type u) (r : ∀ n, F (n + 1) → F n)
    (n : ℕ) (x : F (n + 1)) :
    (CausalSet.ofStep F r).stepRestrict n x = r n x := by
  change CausalSet.iterStepRestrict F r n (n + 1 - n)
      (cast (congrArg F (Nat.add_sub_of_le (Nat.le_succ n)).symm) x) = r n x
  have h1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
  have haux : ∀ {a : ℕ} (h : a = 1) (e : n + a = n + 1),
      CausalSet.iterStepRestrict F r n a (cast (congrArg F e.symm) x) = r n x := by
    intro a h _
    subst h
    rfl
  exact haux h1 (Nat.add_sub_of_le (Nat.le_succ n))

/-- Construct a causal function `A ⟶ B` from a family of functions commuting with one-step
restriction maps `r_n` (`main.tex:341`). -/
def CausalSet.homMkOfStep {A B : CausalSet.{u}}
    (f : ∀ n : ℕ, A.obj (op n) → B.obj (op n))
    (hstep : ∀ n (a : A.obj (op (n + 1))),
      B.stepRestrict n (f (n + 1) a) = f n (A.stepRestrict n a)) :
    A ⟶ B where
  app n := TypeCat.ofHom (f n.unop)
  naturality := by
    intro m n g
    ext x
    have hle : n.unop ≤ m.unop := leOfHom g.unop
    have hgen : ∀ (d : ℕ) (k : ℕ) (a : A.obj (op (k + d))),
        B.restrict (Nat.le_add_right k d) (f (k + d) a) =
          f k (A.restrict (Nat.le_add_right k d) a) := by
      intro d
      induction d with
      | zero =>
        intro k a
        simp [CausalSet.restrict_refl]
      | succ d ih =>
        intro k a
        have hstep_B :
            B.restrict (Nat.le_add_right k (d + 1)) (f (k + d + 1) a) =
              B.restrict (Nat.le_add_right k d) (B.stepRestrict (k + d) (f (k + d + 1) a)) := by
          rw [CausalSet.stepRestrict, CausalSet.restrict_comp]
        have hstep_A :
            A.restrict (Nat.le_add_right k (d + 1)) a =
              A.restrict (Nat.le_add_right k d) (A.stepRestrict (k + d) a) := by
          rw [CausalSet.stepRestrict, CausalSet.restrict_comp]
        change B.restrict (Nat.le_add_right k (d + 1)) (f (k + d + 1) a) =
          f k (A.restrict (Nat.le_add_right k (d + 1)) a)
        rw [hstep_B, hstep_A, hstep (k + d) a, ih k (A.stepRestrict (k + d) a)]
    have hmap : ∀ (n' m' : ℕ) (h : n' ≤ m') (a : A.obj (op m')),
        B.restrict h (f m' a) = f n' (A.restrict h a) := by
      intro n' m' h a
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hgen d n' a
    have heq := hmap n.unop m.unop hle x
    have hg_eq : g = (homOfLE hle).op := by
      apply Quiver.Hom.unop_inj
      exact Subsingleton.elim _ _
    change f n.unop (A.map g x) = B.map g (f m.unop x)
    rw [hg_eq]
    exact heq.symm

@[simp]
theorem CausalSet.homMkOfStep_app {A B : CausalSet.{u}}
    (f : ∀ n : ℕ, A.obj (op n) → B.obj (op n))
    (hstep : ∀ n (a : A.obj (op (n + 1))),
      B.stepRestrict n (f (n + 1) a) = f n (A.stepRestrict n a))
    (n : ℕ) (a : A.obj (op n)) :
    (CausalSet.homMkOfStep f hstep).app (op n) a = f n a := by rfl

/-- Causal morphisms `A ⟶ B` correspond bijectively to families `(f_n : A_n → B_n)` commuting with
the one-step restriction maps `r_n` (`main.tex:341`). -/
def CausalSet.homEquivStep (A B : CausalSet.{u}) :
    (A ⟶ B) ≃
      {f : ∀ n : ℕ, A.obj (op n) → B.obj (op n) //
        ∀ n a, B.stepRestrict n (f (n + 1) a) = f n (A.stepRestrict n a)} where
  toFun φ := ⟨fun n a ↦ φ.app (op n) a, fun n a ↦ CausalSet.naturality_stepRestrict φ n a⟩
  invFun f := CausalSet.homMkOfStep f.1 f.2
  left_inv φ := by
    ext n a
    rcases n with ⟨k⟩
    rfl
  right_inv f := by
    apply Subtype.ext
    funext n a
    exact CausalSet.homMkOfStep_app f.1 f.2 n a

/-! ### Stream causal set `𝕊_A` (`main.tex:341`) -/

/-- The stream causal set `𝕊_A` with prefixes `(𝕊_A)_n = Fin n → A` and prefix-truncation
restriction maps (`main.tex:341`). -/
@[expose]
def streamCausalSet (A : Type u) : CausalSet.{u} where
  obj n := Fin n.unop → A
  map f := TypeCat.ofHom fun w i ↦ w (Fin.castLE (leOfHom f.unop) i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- One-step restriction on `𝕊_A` drops the final element: `r_n(w · a) = w` (`main.tex:341`). -/
@[simp]
theorem streamCausalSet_stepRestrict_snoc {A : Type u} {n : ℕ}
    (w : Fin n → A) (a : A) :
    (streamCausalSet A).stepRestrict n (Fin.snoc (α := fun _ ↦ A) w a) = w := by
  funext i
  change Fin.snoc (α := fun _ ↦ A) w a i.castSucc = w i
  exact Fin.snoc_castSucc (α := fun _ ↦ A) a w i

/-- Every causal function `f : 𝕊_A ⟶ 𝕊_B` extends each prefix `f_n(w)` by one output symbol on
`w · a` (`main.tex:323, 341`). -/
theorem streamCausalSet_hom_snoc {A B : Type u}
    (f : streamCausalSet A ⟶ streamCausalSet B) {n : ℕ} (w : Fin n → A) (a : A) :
    f.app (op (n + 1)) (Fin.snoc (α := fun _ ↦ A) w a) =
      Fin.snoc (α := fun _ ↦ B) (f.app (op n) w)
        (f.app (op (n + 1)) (Fin.snoc (α := fun _ ↦ A) w a) (Fin.last n)) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    exact (Fin.snoc_last (α := fun _ ↦ B)
      (f.app (op (n + 1)) (Fin.snoc (α := fun _ ↦ A) w a) (Fin.last n))
      (f.app (op n) w)).symm
  | cast j =>
    refine Eq.trans ?_
      (Fin.snoc_castSucc (α := fun _ ↦ B)
        (f.app (op (n + 1)) (Fin.snoc (α := fun _ ↦ A) w a) (Fin.last n))
        (f.app (op n) w) j).symm
    have hnat := CausalSet.naturality_stepRestrict f n (Fin.snoc (α := fun _ ↦ A) w a)
    rw [streamCausalSet_stepRestrict_snoc] at hnat
    exact congrFun hnat j

/-! ### Kripke–Joyal internal logic (`main.tex:349, 361, 402, 406`) -/

/-- Kripke–Joyal forcing `n ⊨ φ(γ)` for an internal predicate `φ : Subfunctor Γ`
(`main.tex:349`). -/
@[expose]
def CausalSet.Forces {Γ : CausalSet.{u}} (φ : Subfunctor Γ) (n : ℕ) (γ : Γ.obj (op n)) : Prop :=
  γ ∈ φ.obj (op n)

/-- Internal validity `⊢ φ` in the topos of causal sets: `∀ n γ, n ⊨ φ(γ)` (`main.tex:349`). -/
@[expose]
def CausalSet.Valid {Γ : CausalSet.{u}} (φ : Subfunctor Γ) : Prop :=
  ∀ (n : ℕ) (γ : Γ.obj (op n)), CausalSet.Forces φ n γ

/-- Monotonicity of Kripke–Joyal forcing along restriction maps. -/
theorem CausalSet.Forces.restrict {Γ : CausalSet.{u}} {φ : Subfunctor Γ}
    {k n : ℕ} (h : k ≤ n) {γ : Γ.obj (op n)} (hγ : CausalSet.Forces φ n γ) :
    CausalSet.Forces φ k (Γ.restrict h γ) :=
  φ.map (homOfLE h).op hγ

/-- Kripke–Joyal internal implication `φ ⇒ ψ` (`main.tex:361` footnote). -/
def CausalSet.impPred {Γ : CausalSet.{u}} (φ ψ : Subfunctor Γ) : Subfunctor Γ where
  obj n := {γ | ∀ (k : ℕ) (h : k ≤ n.unop),
    CausalSet.Forces φ k (Γ.restrict h γ) → CausalSet.Forces ψ k (Γ.restrict h γ)}
  map {m n} f γ hγ k hk hφ := by
    have hnm : n.unop ≤ m.unop := leOfHom f.unop
    have hkm : k ≤ m.unop := le_trans hk hnm
    have hf_eq : f = (homOfLE hnm).op := by
      apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
    have hcomp : Γ.restrict hk (Γ.map f γ) = Γ.restrict hkm γ := by
      rw [hf_eq]
      exact CausalSet.restrict_comp Γ hk hnm γ
    rw [hcomp] at hφ ⊢
    exact hγ k hkm hφ

/-- **Toplevel Kripke–Joyal implication translation (`main.tex:361` footnote)**:
`⊢ φ ⇒ ψ` holds internally if and only if `n ⊨ φ(γ) → n ⊨ ψ(γ)` holds pointwise for all `n, γ`. -/
theorem CausalSet.valid_impPred_iff {Γ : CausalSet.{u}} (φ ψ : Subfunctor Γ) :
    CausalSet.Valid (CausalSet.impPred φ ψ) ↔
      ∀ (n : ℕ) (γ : Γ.obj (op n)), CausalSet.Forces φ n γ → CausalSet.Forces ψ n γ := by
  constructor
  · intro h n γ hφ
    have hn := h n γ n (le_refl n)
    simpa only [CausalSet.restrict_refl] using hn (by simpa only [CausalSet.restrict_refl] using hφ)
  · intro h n γ k hk hφ
    exact h k (Γ.restrict hk γ) hφ

/-- Kripke–Joyal internal equality `t₁ = t₂` for causal terms `t₁, t₂ : Γ ⟶ A` (`main.tex:402`). -/
def CausalSet.eqPred {Γ A : CausalSet.{u}} (t₁ t₂ : Γ ⟶ A) : Subfunctor Γ where
  obj n := {γ | t₁.app n γ = t₂.app n γ}
  map {m n} f γ hγ := by
    change t₁.app n (Γ.map f γ) = t₂.app n (Γ.map f γ)
    have h1 := types_congr_hom (t₁.naturality f) γ
    have h2 := types_congr_hom (t₂.naturality f) γ
    change t₁.app n (Γ.map f γ) = A.map f (t₁.app m γ) at h1
    change t₂.app n (Γ.map f γ) = A.map f (t₂.app m γ) at h2
    rw [h1, h2, hγ]

/-- Forcing characterization of internal equality `eqPred`. -/
theorem CausalSet.forces_eqPred_iff {Γ A : CausalSet.{u}} (t₁ t₂ : Γ ⟶ A)
    (n : ℕ) (γ : Γ.obj (op n)) :
    CausalSet.Forces (CausalSet.eqPred t₁ t₂) n γ ↔ t₁.app (op n) γ = t₂.app (op n) γ :=
  Iff.rfl

/-- Internal equality `⊢ t₁ = t₂` is equivalent to external equality `t₁ = t₂` (`main.tex:402`). -/
theorem CausalSet.valid_eqPred_iff {Γ A : CausalSet.{u}} (t₁ t₂ : Γ ⟶ A) :
    CausalSet.Valid (CausalSet.eqPred t₁ t₂) ↔ t₁ = t₂ := by
  constructor
  · intro h
    ext n γ
    rcases n with ⟨k⟩
    exact h k γ
  · rintro rfl _ _
    rfl

/-- Kripke–Joyal universal quantification `∀ a : A, φ(γ, a)` over a causal set `A`. -/
def CausalSet.forallPred {Γ A : CausalSet.{u}} (φ : Subfunctor (Γ ⊗ A)) : Subfunctor Γ where
  obj n := {γ | ∀ (k : ℕ) (h : k ≤ n.unop) (a : A.obj (op k)),
    CausalSet.Forces φ k (Γ.restrict h γ, a)}
  map {m n} f γ hγ k hk a := by
    have hnm : n.unop ≤ m.unop := leOfHom f.unop
    have hkm : k ≤ m.unop := le_trans hk hnm
    have hf_eq : f = (homOfLE hnm).op := by
      apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
    have hcomp : Γ.restrict hk (Γ.map f γ) = Γ.restrict hkm γ := by
      rw [hf_eq]
      exact CausalSet.restrict_comp Γ hk hnm γ
    rw [hcomp]
    exact hγ k hkm a

/-- Kripke–Joyal existential quantification `∃ a : A, φ(γ, a)` over a causal set `A`
(`main.tex:406`). -/
def CausalSet.existsPred {Γ A : CausalSet.{u}} (φ : Subfunctor (Γ ⊗ A)) : Subfunctor Γ where
  obj n := {γ | ∃ a : A.obj n, CausalSet.Forces φ n.unop (γ, a)}
  map {m n} f γ hγ := by
    obtain ⟨a, ha⟩ := hγ
    refine ⟨A.map f a, ?_⟩
    exact φ.map f ha

/-- Causal functions `A ⟶ B` correspond to global sections `𝟙_ CausalSet ⟶ B^A`
(`main.tex:402`). -/
def CausalSet.globalSectionEquivHom (A B : CausalSet.{u}) :
    (𝟙_ CausalSet.{u} ⟶ A.functorHom B) ≃ (A ⟶ B) :=
  Functor.natTransEquiv

/-- Stagewise evaluation of the global section corresponding to a causal morphism `f : A ⟶ B`. -/
theorem CausalSet.globalSectionEquivHom_symm_app_app {A B : CausalSet.{u}} (f : A ⟶ B)
    (n k : ℕ) (hk : k ≤ n) (a : A.obj (op k)) :
    (((CausalSet.globalSectionEquivHom A B).symm f).app (op n) PUnit.unit).app
        (op k) (homOfLE hk).op a =
      f.app (op k) a := by
  change (((Functor.natTransEquiv (F := A) (G := B)).symm f).app (op n) PUnit.unit).app
      (op k) (homOfLE hk).op a = f.app (op k) a
  rfl

/-- **Unique internal existence yields a global section (`main.tex:406`)**: If an internal
predicate `P : Subfunctor A` holds for a unique element at every stage `n`, then those elements
automatically commute with restriction maps and form a unique global section `1 ⟶ A`. -/
theorem CausalSet.existsUnique_globalSection_of_forall_existsUnique {A : CausalSet.{u}}
    (P : Subfunctor A) (huniq : ∀ n : ℕ, ∃! x : A.obj (op n), CausalSet.Forces P n x) :
    ∃! s : 𝟙_ CausalSet.{u} ⟶ A, ∀ n : ℕ, CausalSet.Forces P n (s.app (op n) PUnit.unit) := by
  classical
  let x : ∀ n : ℕ, A.obj (op n) := fun n ↦ (huniq n).choose
  have hx_mem : ∀ n : ℕ, CausalSet.Forces P n (x n) := fun n ↦ (huniq n).choose_spec.1
  have hx_uniq : ∀ n (y : A.obj (op n)), CausalSet.Forces P n y → y = x n :=
    fun n y hy ↦ (huniq n).choose_spec.2 y hy
  have hx_step : ∀ n : ℕ, A.stepRestrict n (x (n + 1)) = x n := by
    intro n
    exact hx_uniq n _ (CausalSet.Forces.restrict (Nat.le_succ n) (hx_mem (n + 1)))
  let s : 𝟙_ CausalSet.{u} ⟶ A :=
    CausalSet.homMkOfStep (fun n _ ↦ x n) (fun n _ ↦ hx_step n)
  refine ⟨s, fun n ↦ ?_, ?_⟩
  · rw [CausalSet.homMkOfStep_app]
    exact hx_mem n
  · intro s' hs'
    ext n u
    rcases n with ⟨k⟩
    cases u
    change s'.app (op k) PUnit.unit = s.app (op k) PUnit.unit
    rw [CausalSet.homMkOfStep_app]
    exact hx_uniq k (s'.app (op k) PUnit.unit) (hs' k)

/-! ### Causal `List(A)` as initial algebra of `X ↦ A × X + 1` (`main.tex:369`) -/

/-- The causal list presheaf `List(A)` with `(List(A))_n = List (A_n)` and pointwise restriction
maps (`main.tex:369`). -/
@[expose]
def CausalSet.listObj (A : CausalSet.{u}) : CausalSet.{u} where
  obj n := List (A.obj n)
  map f := TypeCat.ofHom (List.map (A.map f))
  map_id n := by
    apply TypeCat.homEquiv.injective
    funext l
    change List.map (A.map (𝟙 n)) l = l
    rw [A.map_id]
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  map_comp f g := by
    apply TypeCat.homEquiv.injective
    funext l
    change List.map (A.map (f ≫ g)) l = List.map (A.map g) (List.map (A.map f) l)
    simp only [A.map_comp, List.map_map]
    rfl

/-- Empty-list constructor `1 ⟶ List(A)` (`main.tex:369`). -/
def CausalSet.listNil (A : CausalSet.{u}) : 𝟙_ CausalSet.{u} ⟶ CausalSet.listObj A where
  app _ := TypeCat.ofHom fun _ ↦ ([] : List _)
  naturality _ _ _ := rfl

/-- Cons constructor `A × List(A) ⟶ List(A)` (`main.tex:369`). -/
def CausalSet.listCons (A : CausalSet.{u}) :
    A ⊗ CausalSet.listObj A ⟶ CausalSet.listObj A where
  app _ := TypeCat.ofHom fun p ↦ (p.1 :: p.2 : List _)
  naturality _ _ _ := rfl

/-- Initial-algebra catamorphism `listFold : List(A) ⟶ X` for any algebra
`(nilX : 1 ⟶ X, consX : A × X ⟶ X)` in `CausalSet` (`main.tex:369`). -/
def CausalSet.listFold {A X : CausalSet.{u}}
    (nilX : 𝟙_ CausalSet.{u} ⟶ X) (consX : A ⊗ X ⟶ X) :
    CausalSet.listObj A ⟶ X where
  app n := TypeCat.ofHom fun (l : List (A.obj n)) ↦
    l.foldr (fun a acc ↦ consX.app n (a, acc)) (nilX.app n PUnit.unit)
  naturality {m n} f := by
    apply TypeCat.homEquiv.injective
    funext (l : List (A.obj m))
    change (List.map (A.map f) l).foldr (fun a acc ↦ consX.app n (a, acc)) (nilX.app n PUnit.unit) =
      X.map f (l.foldr (fun a acc ↦ consX.app m (a, acc)) (nilX.app m PUnit.unit))
    induction l with
    | nil =>
      exact types_congr_hom (nilX.naturality f) PUnit.unit
    | cons a l ih =>
      have hnat := types_congr_hom (consX.naturality f)
        (a, l.foldr (fun a' acc ↦ consX.app m (a', acc)) (nilX.app m PUnit.unit))
      change consX.app n (A.map f a,
          X.map f (l.foldr (fun a' acc ↦ consX.app m (a', acc)) (nilX.app m PUnit.unit))) =
        X.map f (consX.app m (a,
          l.foldr (fun a' acc ↦ consX.app m (a', acc)) (nilX.app m PUnit.unit))) at hnat
      change consX.app n (A.map f a,
          (List.map (A.map f) l).foldr (fun a' acc ↦ consX.app n (a', acc))
            (nilX.app n PUnit.unit)) =
        X.map f (consX.app m (a,
          l.foldr (fun a' acc ↦ consX.app m (a', acc)) (nilX.app m PUnit.unit)))
      rw [ih, hnat]

/-- `listFold` commutes with `nil` (`main.tex:369`). -/
theorem CausalSet.listFold_nil {A X : CausalSet.{u}}
    (nilX : 𝟙_ CausalSet.{u} ⟶ X) (consX : A ⊗ X ⟶ X) :
    CausalSet.listNil A ≫ CausalSet.listFold nilX consX = nilX := by
  apply NatTrans.ext
  funext n
  apply TypeCat.homEquiv.injective
  funext (u : PUnit)
  cases u
  rfl

/-- `listFold` commutes with `cons` (`main.tex:369`). -/
theorem CausalSet.listFold_cons {A X : CausalSet.{u}}
    (nilX : 𝟙_ CausalSet.{u} ⟶ X) (consX : A ⊗ X ⟶ X) :
    CausalSet.listCons A ≫ CausalSet.listFold nilX consX =
      (A ◁ CausalSet.listFold nilX consX) ≫ consX := by
  apply NatTrans.ext
  funext n
  apply TypeCat.homEquiv.injective
  funext (p : A.obj n × List (A.obj n))
  rfl

/-- Uniqueness of the algebra homomorphism out of `List(A)`, showing `List(A)` is the initial
algebra of `X ↦ A × X + 1` in `CausalSet` (`main.tex:369`). -/
theorem CausalSet.listFold_unique {A X : CausalSet.{u}}
    (nilX : 𝟙_ CausalSet.{u} ⟶ X) (consX : A ⊗ X ⟶ X)
    (φ : CausalSet.listObj A ⟶ X)
    (hnil : CausalSet.listNil A ≫ φ = nilX)
    (hcons : CausalSet.listCons A ≫ φ = (A ◁ φ) ≫ consX) :
    φ = CausalSet.listFold nilX consX := by
  apply NatTrans.ext
  funext n
  apply TypeCat.homEquiv.injective
  funext (l : List (A.obj n))
  change φ.app n l = (CausalSet.listFold nilX consX).app n l
  induction l with
  | nil =>
    exact types_congr_hom (congrArg (fun t : _ ⟶ X ↦ t.app n) hnil) PUnit.unit
  | cons a l ih =>
    have hc := types_congr_hom (congrArg (fun t : _ ⟶ X ↦ t.app n) hcons) (a, l)
    change φ.app n (a :: l) = consX.app n (a, φ.app n l) at hc
    rw [hc, ih]
    rfl

end Papers.arxiv_1807_07159

end

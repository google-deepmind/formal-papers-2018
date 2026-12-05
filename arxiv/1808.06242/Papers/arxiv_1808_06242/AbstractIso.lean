module

public import PaperLib.Algebra.Universal.InfinitaryAlgebra.Variety
public import Papers.arxiv_1808_06242.ConcreteIso

/-!
# Abstract Categorical Isomorphism, Rank-1 Free Algebras, and Main Theorem (Lemma 2)

Formalization of Lemma 2 and the Main Theorem in Walter D. Neumann, *Non-isomorphism of categories
of algebras* (`arXiv:1808.06242v1`).

To pass from an abstract equivalence or isomorphism `AlgCat.{u} Δ ≌ AlgCat.{u} Δ'` to a concrete
isomorphism commuting with the underlying-set functors `forget (AlgCat.{u} Δ)`, Neumann recovers
a rank-1 free algebra `P ≅ FreeAlg Δ PUnit.{u + 1}` purely categorically and uses the
corepresentable natural isomorphism
`forget (AlgCat.{u} Δ) ≅ coyoneda.obj (op (FreeAlg Δ PUnit.{u + 1}))`.

We formalize:
- Both Neumann's endomorphism-monomorphism criterion (valid whenever `Δ` has no nullary operations
  and `P` is not initial, with explicit counterexamples when nullary operations are present or when
  `P` has rank `0`) and an unconditional categorical characterization `IsCategoricalRankOneFree` via
  non-initial coproduct-indecomposable projectives that holds for arbitrary signatures `Δ`.
- Lemma 2 (`AlgCat.exists_concreteIso_of_catIso`, `AlgCat.nonempty_natIso_forget_of_equivalence`):
  every abstract categorical isomorphism or equivalence between `AlgCat.{u} Δ` and `AlgCat.{u} Δ'`
  upgrades to a strict concrete isomorphism commuting with `forget`.
- Main Theorem (`equiv_iff_nonempty_catIso`, `equiv_iff_nonempty_equivalence`): the categories
  `AlgCat.{u} Δ` and `AlgCat.{u} Δ'` are isomorphic (or equivalent) if and only if `Δ.Equiv Δ'`.

## Main declarations

- `Papers.arxiv_1808_06242.AlgCat.mono_iff_injective`,
  `Papers.arxiv_1808_06242.NoNullaryOps`,
  `Papers.arxiv_1808_06242.FreeAlg.endomorphism_injective_of_noNullaryOps`,
  `Papers.arxiv_1808_06242.AlgCat.projective_and_endo_mono_iff_iso_freeUnit`,
  `Papers.arxiv_1808_06242.not_mono_const_freeAlg_pointed_unit`,
  `Papers.arxiv_1808_06242.mono_endomorphism_freeAlg_empty`.
- `Papers.arxiv_1808_06242.IsCategoricalRankOneFree`,
  `Papers.arxiv_1808_06242.AlgCat.isCategoricalRankOneFree_iff_iso_freeUnit`,
  `Papers.arxiv_1808_06242.AlgCat.nonempty_natIso_forget_of_equivalence`,
  `Papers.arxiv_1808_06242.AlgCat.exists_concreteIso_of_catIso`,
  `Papers.arxiv_1808_06242.AlgCat.nonempty_overForgetIso_of_catIso`.
- `Papers.arxiv_1808_06242.equiv_of_catIso`,
  `Papers.arxiv_1808_06242.equiv_of_equivalence`,
  `Papers.arxiv_1808_06242.equiv_iff_nonempty_catIso`,
  `Papers.arxiv_1808_06242.equiv_iff_nonempty_equivalence`,
  `Papers.arxiv_1808_06242.not_nonempty_catIso_unary_magma`,
  `Papers.arxiv_1808_06242.not_nonempty_catIso_pointed_empty`,
  `Papers.arxiv_1808_06242.not_nonempty_catIso_countableInfinitary_magma`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1808.06242v1`).
- Section 2, Lemma 2 proof, lines 138–142 (*categorical determination of a free algebra $P$ of
  rank $1$*): `AlgCat.mono_iff_injective`, `NoNullaryOps`,
  `FreeAlg.endomorphism_injective_of_noNullaryOps`,
  `AlgCat.projective_and_endo_mono_iff_iso_freeUnit`, `IsCategoricalRankOneFree`,
  `AlgCat.isCategoricalRankOneFree_iff_iso_freeUnit`.
- Section 2, Lemma 2 statement and proof, lines 132–159 (*abstractly isomorphic categories
  $\mathfrak{A}(\Delta)$ and $\mathfrak{A}(\Delta')$ are concretely isomorphic*):
  `AlgCat.nonempty_natIso_forget_of_equivalence`, `AlgCat.exists_concreteIso_of_catIso`,
  `AlgCat.nonempty_overForgetIso_of_catIso`.
- Section 2, Main Theorem, lines 72–75 (*if $\mathfrak{A}(\Delta)$ and $\mathfrak{A}(\Delta')$
  are isomorphic, then $\Delta$ and $\Delta'$ are equivalent types*): `equiv_of_catIso`,
  `equiv_of_equivalence`, `equiv_iff_nonempty_catIso`, `equiv_iff_nonempty_equivalence`.

## Formalization notes

- On lines 141–142 of `main.tex` (`arXiv:1808.06242v1`), the parenthetical example
  characterization of a free algebra $P$ of rank $1$ among free algebras by *"every morphism
  $P \to P$ is mono"* omits two boundary conditions: (i) $P$ must not be initial ($P \cong
  F_\Delta(\emptyset)$ has rank $0$, and its unique endomorphism $\mathrm{id}_{F_\Delta(\emptyset)}$
  is trivially monic), and (ii) $\Delta$ must have no nullary operations (if $c$ is a nullary
  constant in $\Delta$, the constant endomorphism $F_\Delta(1) \to F_\Delta(1)$ sending
  $\iota_1(*) \mapsto c$ identifies $\iota_1(*)$ and $c$ and fails to be monic). Both edge cases
  are witnessed by `mono_endomorphism_freeAlg_empty` and `not_mono_const_freeAlg_pointed_unit`,
  while `AlgCat.projective_and_endo_mono_iff_iso_freeUnit` proves Neumann's criterion under
  `NoNullaryOps Δ` and `¬ Nonempty (IsInitial P)`, and `IsCategoricalRankOneFree` characterizes
  rank-1 free algebras unconditionally for all signatures `Δ`.
-/

@[expose] public section

namespace Papers.arxiv_1808_06242

open PaperLib.UniversalAlgebra CategoryTheory CategoryTheory.Limits Cardinal Opposite

/-! ### Monomorphisms and Endomorphisms of Rank-1 Free Algebras -/

section Endomorphisms
universe u v w

/-- A morphism `f : A ⟶ B` in `AlgCat.{u} Δ` is a categorical monomorphism if and only if its
underlying function is injective. -/
theorem AlgCat.mono_iff_injective {Δ : OpSignature.{u, u}} {A B : AlgCat.{u} Δ} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ a₁ a₂ ha ↦ ?_,
    fun hf ↦ ⟨fun _ _ h ↦ AlgCat.ext fun x ↦ hf (ConcreteCategory.congr_hom h x)⟩⟩
  let g₁ : FreeAlg Δ PUnit.{u + 1} ⟶ A := FreeAlg.homEquiv.symm (fun _ ↦ a₁)
  let g₂ : FreeAlg Δ PUnit.{u + 1} ⟶ A := FreeAlg.homEquiv.symm (fun _ ↦ a₂)
  have hg : g₁ ≫ f = g₂ ≫ f := FreeAlg.hom_ext fun ⟨⟩ ↦ ha
  exact ConcreteCategory.congr_hom ((cancel_mono f).mp hg) (FreeAlg.iot Δ PUnit.{u + 1} PUnit.unit)

/-- An operational signature `Δ` has no nullary operations if every operation arity `Δ.Arity i` is
nonempty. -/
def NoNullaryOps (Δ : OpSignature.{u, v}) : Prop :=
  ∀ i : Δ.Idx, Nonempty (Δ.Arity i)

/-- Definitional unfolding of `NoNullaryOps`. -/
theorem noNullaryOps_def (Δ : OpSignature.{u, v}) :
    NoNullaryOps Δ = (∀ i : Δ.Idx, Nonempty (Δ.Arity i)) := rfl

private lemma term_isEmpty_of_noNullaryOps {Δ : OpSignature.{u, v}} {X : Type w} [IsEmpty X]
    (hΔ : NoNullaryOps Δ) : IsEmpty (Term Δ X) :=
  ⟨fun t ↦ by
    induction t with
    | var x => exact isEmptyElim x
    | app i _ ih =>
      obtain ⟨k⟩ := hΔ i
      exact ih k⟩

private def StrictSubterm {Δ : OpSignature.{u, v}} {X : Type w} (u : Term Δ X) :
    Term Δ X → Prop
  | .var _ => False
  | .app _ γ => ∃ k, u = γ k ∨ StrictSubterm u (γ k)

private lemma StrictSubterm.trans {Δ : OpSignature.{u, v}} {X : Type w}
    {a b : Term Δ X} (hab : StrictSubterm a b) :
    ∀ {c : Term Δ X}, StrictSubterm b c → StrictSubterm a c
  | .var _, hbc => hbc.elim
  | .app _ _, ⟨k, Or.inl hbk⟩ => ⟨k, Or.inr (hbk ▸ hab)⟩
  | .app _ _, ⟨k, Or.inr hbc⟩ => ⟨k, Or.inr (hab.trans hbc)⟩

private lemma StrictSubterm.not_self {Δ : OpSignature.{u, v}} {X : Type w} :
    ∀ (t : Term Δ X), ¬ StrictSubterm t t
  | .var _, h => h
  | .app i γ, ⟨k, Or.inl heq⟩ =>
      StrictSubterm.not_self (γ k)
        (by
          have h0 : StrictSubterm (γ k) (Term.app i γ) := ⟨k, Or.inl rfl⟩
          conv at h0 => rhs; rw [heq]
          exact h0)
  | .app i γ, ⟨k, Or.inr hst⟩ =>
      StrictSubterm.not_self (γ k)
        (StrictSubterm.trans (b := Term.app i γ) ⟨k, Or.inl rfl⟩ hst)

private lemma evalHom_const_app_ne_of_subterm {Δ : OpSignature.{u, v}} {X : Type w}
    (hΔ : NoNullaryOps Δ) (t₀ : Term Δ X) :
    ∀ (u : Term Δ X), (u = t₀ ∨ StrictSubterm u t₀) →
      ∀ (s : Term Δ X), (∀ x : X, s ≠ Term.var x) →
        Term.evalHom (Δ := Δ) (fun _ ↦ t₀) s ≠ u
  | .var x, _, s, hs => by
      cases s with
      | var y => exact (hs y rfl).elim
      | app j _ => exact (Term.var_ne_app x j _).symm
  | .app i γ, hu, s, hs => by
      cases s with
      | var y => exact (hs y rfl).elim
      | app j β =>
        intro heq
        rw [Term.evalHom_app] at heq
        have hji : j = i := Term.app_injective_left heq
        subst j
        have hβγ : Term.evalHom (Δ := Δ) (fun _ ↦ t₀) ∘ β = γ :=
          Term.app_injective_right heq
        obtain ⟨k₀⟩ := hΔ i
        have hk₀ : Term.evalHom (Δ := Δ) (fun _ ↦ t₀) (β k₀) = γ k₀ := congrFun hβγ k₀
        have hsub : StrictSubterm (γ k₀) t₀ := by
          rcases hu with rfl | hst
          · exact ⟨k₀, Or.inl rfl⟩
          · exact StrictSubterm.trans (b := Term.app i γ) ⟨k₀, Or.inl rfl⟩ hst
        cases hβk : β k₀ with
        | var y =>
          rw [hβk, Term.evalHom_var] at hk₀
          exact StrictSubterm.not_self t₀ (hk₀ ▸ hsub)
        | app j' β' =>
          rw [hβk] at hk₀
          exact evalHom_const_app_ne_of_subterm hΔ t₀ (γ k₀) (Or.inr hsub) (Term.app j' β')
            (fun y ↦ (Term.var_ne_app y j' β').symm) hk₀

private lemma evalHom_const_injective_of_subsingleton {Δ : OpSignature.{u, v}} {X : Type w}
    [Subsingleton X] (hΔ : NoNullaryOps Δ) (t₀ : Term Δ X) :
    Function.Injective (Term.evalHom (Δ := Δ) (fun _ : X ↦ t₀)) := by
  intro s₁
  induction s₁ with
  | var x =>
    intro s₂ h
    cases s₂ with
    | var y => exact congrArg Term.var (Subsingleton.elim x y)
    | app j β =>
      rw [Term.evalHom_var] at h
      exact (evalHom_const_app_ne_of_subterm hΔ t₀ t₀ (Or.inl rfl) (Term.app j β)
        (fun y ↦ (Term.var_ne_app y j β).symm) h.symm).elim
  | app i α ih =>
    intro s₂ h
    cases s₂ with
    | var y =>
      rw [Term.evalHom_var] at h
      exact (evalHom_const_app_ne_of_subterm hΔ t₀ t₀ (Or.inl rfl) (Term.app i α)
        (fun y ↦ (Term.var_ne_app y i α).symm) h).elim
    | app j β =>
      rw [Term.evalHom_app, Term.evalHom_app] at h
      have hji : i = j := Term.app_injective_left h
      subst j
      have hαβ : Term.evalHom (Δ := Δ) (fun _ ↦ t₀) ∘ α =
          Term.evalHom (Δ := Δ) (fun _ ↦ t₀) ∘ β :=
        Term.app_injective_right h
      exact congrArg (Term.app i) (funext fun k ↦ ih k (congrFun hαβ k))

/-- When `Δ` has no nullary operations and `X` is a subsingleton (e.g., `|X| ≤ 1`), every
endomorphism of `FreeAlg Δ X` is injective (and hence a categorical monomorphism). -/
theorem FreeAlg.endomorphism_injective_of_noNullaryOps {Δ : OpSignature.{u, u}} {X : Type u}
    [Subsingleton X] (hΔ : NoNullaryOps Δ) (f : FreeAlg Δ X ⟶ FreeAlg Δ X) :
    Function.Injective f := by
  rcases isEmpty_or_nonempty X with _ | hXne
  · intro s₁ _
    exact ((term_isEmpty_of_noNullaryOps hΔ).false s₁).elim
  · obtain ⟨x₀⟩ := hXne
    have hf : f = FreeAlg.homEquiv.symm (fun _ : X ↦ f (Term.var x₀)) :=
      FreeAlg.hom_ext fun x ↦ by
        rw [Subsingleton.elim x x₀]
        rfl
    have heq : (f : Term Δ X → Term Δ X) =
        Term.evalHom (Δ := Δ) (fun _ : X ↦ f (Term.var x₀)) := by
      rw [hf]; rfl
    rw [heq]
    exact evalHom_const_injective_of_subsingleton hΔ (f (Term.var x₀))

private noncomputable def freeAlgIsoOfEquiv (Δ : OpSignature.{u, u}) {X Y : Type u} (e : X ≃ Y) :
    FreeAlg Δ X ≅ FreeAlg Δ Y where
  hom := FreeAlg.homEquiv.symm (Term.var ∘ e)
  inv := FreeAlg.homEquiv.symm (Term.var ∘ e.symm)
  hom_inv_id := FreeAlg.hom_ext fun x ↦ by
    change Term.evalHom (Δ := Δ) (Term.var ∘ e.symm) (Term.var (e x)) = Term.var x
    simp
  inv_hom_id := FreeAlg.hom_ext fun y ↦ by
    change Term.evalHom (Δ := Δ) (Term.var ∘ e) (Term.var (e.symm y)) = Term.var y
    simp

/-- Neumann's endomorphism-monomorphism criterion: when `Δ` has no nullary operations and `P` is
not initial, `P` is a rank-1 free `Δ`-algebra if and only if `P` is projective and every
endomorphism `P ⟶ P` is monic. -/
theorem AlgCat.projective_and_endo_mono_iff_iso_freeUnit {Δ : OpSignature.{u, u}}
    (hΔ : NoNullaryOps Δ) (P : AlgCat.{u} Δ) (hNotInit : ¬ Nonempty (IsInitial P)) :
    (Projective P ∧ ∀ f : P ⟶ P, Mono f) ↔ Nonempty (P ≅ FreeAlg Δ PUnit.{u + 1}) := by
  refine ⟨fun ⟨hProj, hMono⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨X, ⟨eX⟩⟩ := (AlgCat.projective_iff_exists_iso_freeAlg P).mp hProj
    have hXne : Nonempty X := by
      by_contra hXe
      have : IsEmpty X := not_nonempty_iff.mp hXe
      have e0 : P ≅ FreeAlg Δ PEmpty.{u + 1} :=
        eX ≪≫ freeAlgIsoOfEquiv Δ (Equiv.equivOfIsEmpty X PEmpty.{u + 1})
      exact hNotInit ⟨(FreeAlg.isInitialEmpty Δ).ofIso e0.symm⟩
    have hXsub : Subsingleton X := by
      refine ⟨fun x₁ x₂ ↦ ?_⟩
      by_contra hne
      let f : FreeAlg Δ X ⟶ FreeAlg Δ X := FreeAlg.homEquiv.symm (fun _ ↦ Term.var x₁)
      have hfMono : Mono (eX.hom ≫ f ≫ eX.inv) := hMono _
      have hfInj : Function.Injective f := by
        have hcomp : Mono f := by
          have : f = eX.inv ≫ (eX.hom ≫ f ≫ eX.inv) ≫ eX.hom := by simp
          rw [this]; infer_instance
        exact (AlgCat.mono_iff_injective f).mp hcomp
      have heq : f (Term.var x₁) = f (Term.var x₂) := rfl
      exact hne (Term.var_injective (hfInj heq))
    obtain ⟨x₀⟩ := hXne
    let _ : Unique X := ⟨⟨x₀⟩, fun x ↦ Subsingleton.elim x x₀⟩
    exact ⟨eX ≪≫ freeAlgIsoOfEquiv Δ (Equiv.equivPUnit X)⟩
  · refine ⟨Projective.of_iso e.symm inferInstance, fun f ↦ ?_⟩
    have hf' : Mono (e.inv ≫ f ≫ e.hom) :=
      (AlgCat.mono_iff_injective _).mpr (FreeAlg.endomorphism_injective_of_noNullaryOps hΔ _)
    have : f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    rw [this]; infer_instance

/-- Edge-case witness (i) for Neumann's parenthetical remark: over `OpSignature.pointed` (which has
one nullary constant), the rank-1 free algebra `FreeAlg OpSignature.pointed PUnit.{1}` admits a
constant endomorphism that is not a monomorphism. -/
theorem not_mono_const_freeAlg_pointed_unit :
    ∃ f : FreeAlg OpSignature.pointed.{0, 0} PUnit.{1} ⟶
        FreeAlg OpSignature.pointed.{0, 0} PUnit.{1}, ¬ Mono f := by
  let Δ := OpSignature.pointed.{0, 0}
  let c : Term Δ PUnit.{1} :=
    Term.app (PUnit.unit : Δ.Idx) (fun k : Δ.Arity (PUnit.unit : Δ.Idx) ↦ PEmpty.elim k)
  let f : FreeAlg Δ PUnit.{1} ⟶ FreeAlg Δ PUnit.{1} := FreeAlg.homEquiv.symm (fun _ ↦ c)
  refine ⟨f, fun hMono ↦ ?_⟩
  have hfInj : Function.Injective f := (AlgCat.mono_iff_injective f).mp hMono
  have h1 : f (Term.var PUnit.unit) = c := rfl
  have h2 : f c = c := by
    change Term.app (Δ := Δ) (X := PUnit.{1}) (PUnit.unit : Δ.Idx)
      (⇑(Term.evalHom (Δ := Δ) (fun _ : PUnit.{1} ↦ c)) ∘
        fun k : Δ.Arity (PUnit.unit : Δ.Idx) ↦ PEmpty.elim k) = c
    exact congrArg (Term.app (Δ := Δ) (X := PUnit.{1}) (PUnit.unit : Δ.Idx))
      (funext fun k : Δ.Arity (PUnit.unit : Δ.Idx) ↦ PEmpty.elim k)
  exact Term.var_ne_app PUnit.unit (PUnit.unit : Δ.Idx) _ (hfInj (h1.trans h2.symm))

/-- Edge-case witness (ii) for Neumann's parenthetical remark: for every signature `Δ`, every
endomorphism of the rank-0 free algebra `FreeAlg Δ PEmpty.{u + 1}` is a monomorphism even though
`FreeAlg Δ PEmpty.{u + 1}` has rank `0`, not `1`. -/
theorem mono_endomorphism_freeAlg_empty (Δ : OpSignature.{u, u})
    (f : FreeAlg Δ PEmpty.{u + 1} ⟶ FreeAlg Δ PEmpty.{u + 1}) : Mono f := by
  have hf : f = 𝟙 (FreeAlg Δ PEmpty.{u + 1}) := FreeAlg.hom_ext fun x ↦ PEmpty.elim x
  rw [hf]; infer_instance

end Endomorphisms

/-! ### Unconditional Categorical Characterization of Rank-1 Free Algebras & Lemma 2 -/

section CategoricalRankOne
universe u v

/-- A projective object `P` in a category `C` is *categorically rank-1 free* if `P` is projective,
not initial, and in any binary coproduct decomposition `P ≅ Q₁ ⨿ Q₂` with `Q₁, Q₂` projective, at
least one of `Q₁, Q₂` is initial. -/
def IsCategoricalRankOneFree {C : Type u} [Category.{v} C] (P : C) : Prop :=
  Projective P ∧ ¬ Nonempty (IsInitial P) ∧
    ∀ (Q₁ Q₂ : C) (inl : Q₁ ⟶ P) (inr : Q₂ ⟶ P),
      Nonempty (IsColimit (BinaryCofan.mk inl inr)) →
      Projective Q₁ → Projective Q₂ →
      Nonempty (IsInitial Q₁) ∨ Nonempty (IsInitial Q₂)

/-- Definitional unfolding of `IsCategoricalRankOneFree`. -/
theorem isCategoricalRankOneFree_def {C : Type u} [Category.{v} C] (P : C) :
    IsCategoricalRankOneFree P =
      (Projective P ∧ ¬ Nonempty (IsInitial P) ∧
        ∀ (Q₁ Q₂ : C) (inl : Q₁ ⟶ P) (inr : Q₂ ⟶ P),
          Nonempty (IsColimit (BinaryCofan.mk inl inr)) →
          Projective Q₁ → Projective Q₂ →
          Nonempty (IsInitial Q₁) ∨ Nonempty (IsInitial Q₂)) := rfl

private noncomputable def isInitialOfEquivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {X : C} (hX : IsInitial X) : IsInitial (E.functor.obj X) :=
  (IsInitial.isInitialIffObj E.functor X) hX

private lemma projective_of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {P : C} (hP : Projective P) : Projective (E.functor.obj P) where
  factors {A B} f e _ := by
    have he : Epi (E.inverse.map e) := inferInstance
    obtain ⟨g', hg'⟩ := hP.factors (E.unitIso.hom.app P ≫ E.inverse.map f) (E.inverse.map e)
    refine ⟨E.functor.map g' ≫ E.counitIso.hom.app A, ?_⟩
    have hnat_e : E.counitIso.hom.app A ≫ e =
        E.functor.map (E.inverse.map e) ≫ E.counitIso.hom.app B :=
      (E.counitIso.hom.naturality e).symm
    have hnat_f : E.functor.map (E.inverse.map f) ≫ E.counitIso.hom.app B =
        E.counitIso.hom.app (E.functor.obj P) ≫ f := E.counitIso.hom.naturality f
    rw [Category.assoc, hnat_e, ← Category.assoc, ← E.functor.map_comp, hg', E.functor.map_comp,
      Category.assoc, hnat_f, ← Category.assoc, E.functor_unitIso_comp, Category.id_comp]

/-- `IsCategoricalRankOneFree` is preserved by any equivalence of categories `E : C ≌ D`. -/
theorem IsCategoricalRankOneFree.of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {P : C} (hP : IsCategoricalRankOneFree P) :
    IsCategoricalRankOneFree (E.functor.obj P) := by
  refine ⟨projective_of_equivalence E hP.1, ?_, ?_⟩
  · rintro ⟨hInit⟩
    exact hP.2.1 ⟨(isInitialOfEquivalence E.symm hInit).ofIso (E.unitIso.app P).symm⟩
  · intro Q₁ Q₂ inl inr ⟨hc⟩ hQ₁ hQ₂
    let _ : PreservesColimitsOfSize.{0, 0} E.inverse :=
      E.symm.toAdjunction.leftAdjoint_preservesColimits
    have hcInv : IsColimit (E.inverse.mapCocone (BinaryCofan.mk inl inr)) :=
      isColimitOfPreserves E.inverse hc
    let mkCocone : ∀ (s : BinaryCofan (E.inverse.obj Q₁) (E.inverse.obj Q₂)),
        Cocone (pair Q₁ Q₂ ⋙ E.inverse) := fun s ↦
      { pt := E.inverse.obj (E.functor.obj s.pt)
        ι :=
          { app := fun j ↦ by
              rcases j with ⟨_ | _⟩
              · exact s.inl ≫ E.unitIso.hom.app s.pt
              · exact s.inr ≫ E.unitIso.hom.app s.pt
            naturality := fun j₁ j₂ f ↦ by
              rcases j₁ with ⟨_ | _⟩ <;> rcases j₂ with ⟨_ | _⟩ <;> rcases f with ⟨⟨⟩⟩ <;> simp } }
    let hc' : IsColimit (BinaryCofan.mk
        (E.inverse.map inl ≫ E.unitIso.inv.app P)
        (E.inverse.map inr ≫ E.unitIso.inv.app P)) :=
      BinaryCofan.isColimitMk
        (fun s ↦ E.unitIso.hom.app P ≫ hcInv.desc (mkCocone s) ≫ E.unitIso.inv.app s.pt)
        (fun s ↦ by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Category.assoc]
          calc (E.inverse.map inl ≫ hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt
              = ((E.inverse.mapCocone (BinaryCofan.mk inl inr)).ι.app ⟨WalkingPair.left⟩ ≫
                  hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt := rfl
            _ = (s.inl ≫ E.unitIso.hom.app s.pt) ≫ E.unitIso.inv.app s.pt := by
                  rw [hcInv.fac (mkCocone s) ⟨WalkingPair.left⟩]
            _ = s.inl := by simp)
        (fun s ↦ by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Category.assoc]
          calc (E.inverse.map inr ≫ hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt
              = ((E.inverse.mapCocone (BinaryCofan.mk inl inr)).ι.app ⟨WalkingPair.right⟩ ≫
                  hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt := rfl
            _ = (s.inr ≫ E.unitIso.hom.app s.pt) ≫ E.unitIso.inv.app s.pt := by
                  rw [hcInv.fac (mkCocone s) ⟨WalkingPair.right⟩]
            _ = s.inr := by simp)
        (fun s m hml hmr ↦ by
          have hm' : E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt =
              hcInv.desc (mkCocone s) := by
            refine hcInv.hom_ext fun j ↦ ?_
            rcases j with ⟨_ | _⟩
            · rw [hcInv.fac (mkCocone s) ⟨WalkingPair.left⟩]
              change E.inverse.map inl ≫ E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt =
                s.inl ≫ E.unitIso.hom.app s.pt
              rw [← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ E.unitIso.hom.app s.pt) hml
            · rw [hcInv.fac (mkCocone s) ⟨WalkingPair.right⟩]
              change E.inverse.map inr ≫ E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt =
                s.inr ≫ E.unitIso.hom.app s.pt
              rw [← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ E.unitIso.hom.app s.pt) hmr
          calc m = E.unitIso.hom.app P ≫ (E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt) ≫
                  E.unitIso.inv.app s.pt := by simp
            _ = E.unitIso.hom.app P ≫ hcInv.desc (mkCocone s) ≫
                  E.unitIso.inv.app s.pt := by rw [hm'])
    rcases hP.2.2 (E.inverse.obj Q₁) (E.inverse.obj Q₂)
      (E.inverse.map inl ≫ E.unitIso.inv.app P) (E.inverse.map inr ≫ E.unitIso.inv.app P)
      ⟨hc'⟩ (projective_of_equivalence E.symm hQ₁) (projective_of_equivalence E.symm hQ₂) with
      ⟨⟨h1⟩⟩ | ⟨⟨h2⟩⟩
    · exact Or.inl ⟨(isInitialOfEquivalence E h1).ofIso (E.counitIso.app Q₁)⟩
    · exact Or.inr ⟨(isInitialOfEquivalence E h2).ofIso (E.counitIso.app Q₂)⟩

private noncomputable def freeAlgSumIsColimit (Δ : OpSignature.{u, u}) (X₁ X₂ : Type u) :
    IsColimit (BinaryCofan.mk
      (FreeAlg.homEquiv.symm (Term.var ∘ Sum.inl) : FreeAlg Δ X₁ ⟶ FreeAlg Δ (X₁ ⊕ X₂))
      (FreeAlg.homEquiv.symm (Term.var ∘ Sum.inr) : FreeAlg Δ X₂ ⟶ FreeAlg Δ (X₁ ⊕ X₂))) :=
  BinaryCofan.isColimitMk
    (fun s ↦ FreeAlg.homEquiv.symm (Sum.elim (fun x₁ ↦ s.inl (Term.var x₁))
      (fun x₂ ↦ s.inr (Term.var x₂))))
    (fun _ ↦ FreeAlg.hom_ext fun _ ↦ rfl)
    (fun _ ↦ FreeAlg.hom_ext fun _ ↦ rfl)
    (fun _ m hml hmr ↦ FreeAlg.hom_ext fun z ↦ by
      cases z with
      | inl x₁ => exact ConcreteCategory.congr_hom hml (Term.var x₁)
      | inr x₂ => exact ConcreteCategory.congr_hom hmr (Term.var x₂))

/-- In `AlgCat.{u} Δ` (for any signature `Δ`, with or without nullary operations), an object `P`
satisfies `IsCategoricalRankOneFree P` if and only if `P ≅ FreeAlg Δ PUnit.{u + 1}`. -/
theorem AlgCat.isCategoricalRankOneFree_iff_iso_freeUnit {Δ : OpSignature.{u, u}}
    (P : AlgCat.{u} Δ) :
    IsCategoricalRankOneFree P ↔ Nonempty (P ≅ FreeAlg Δ PUnit.{u + 1}) := by
  refine ⟨fun ⟨hProj, hNotInit, hIndec⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨X, ⟨eX⟩⟩ := (AlgCat.projective_iff_exists_iso_freeAlg P).mp hProj
    have hXne : Nonempty X := by
      by_contra hXe
      have : IsEmpty X := not_nonempty_iff.mp hXe
      have e0 : P ≅ FreeAlg Δ PEmpty.{u + 1} :=
        eX ≪≫ freeAlgIsoOfEquiv Δ (Equiv.equivOfIsEmpty X PEmpty.{u + 1})
      exact hNotInit ⟨(FreeAlg.isInitialEmpty Δ).ofIso e0.symm⟩
    have hXsub : Subsingleton X := by
      classical
      refine ⟨fun x₁ x₂ ↦ ?_⟩
      by_contra hne
      let Y := { x : X // x ≠ x₁ }
      have hYne : Nonempty Y := ⟨⟨x₂, Ne.symm hne⟩⟩
      let eqSum : X ≃ PUnit.{u + 1} ⊕ Y :=
        { toFun := fun x ↦ if hx : x = x₁ then Sum.inl PUnit.unit else Sum.inr ⟨x, hx⟩
          invFun := Sum.elim (fun _ ↦ x₁) Subtype.val
          left_inv := fun x ↦ by dsimp only; split_ifs with hx <;> simp [hx]
          right_inv := fun z ↦ by
            cases z with
            | inl u => simp
            | inr y =>
              dsimp only
              split_ifs with h
              · exact (y.2 h).elim
              · rfl }
      let eSum : P ≅ FreeAlg Δ (PUnit.{u + 1} ⊕ Y) := eX ≪≫ freeAlgIsoOfEquiv Δ eqSum
      let inl : FreeAlg Δ PUnit.{u + 1} ⟶ P :=
        FreeAlg.homEquiv.symm (Term.var ∘ Sum.inl) ≫ eSum.inv
      let inr : FreeAlg Δ Y ⟶ P :=
        FreeAlg.homEquiv.symm (Term.var ∘ Sum.inr) ≫ eSum.inv
      let hc : IsColimit (BinaryCofan.mk inl inr) :=
        BinaryCofan.isColimitMk
          (fun s ↦ eSum.hom ≫ (freeAlgSumIsColimit Δ PUnit.{u + 1} Y).desc s)
          (fun s ↦ by
            dsimp only [inl]
            rw [Category.assoc, Iso.inv_hom_id_assoc]
            exact (freeAlgSumIsColimit Δ PUnit.{u + 1} Y).fac s ⟨WalkingPair.left⟩)
          (fun s ↦ by
            dsimp only [inr]
            rw [Category.assoc, Iso.inv_hom_id_assoc]
            exact (freeAlgSumIsColimit Δ PUnit.{u + 1} Y).fac s ⟨WalkingPair.right⟩)
          (fun s m hml hmr ↦ by
            rw [← Iso.inv_comp_eq]
            refine (freeAlgSumIsColimit Δ PUnit.{u + 1} Y).hom_ext fun j ↦ ?_
            rcases j with ⟨_ | _⟩
            · rw [(freeAlgSumIsColimit Δ PUnit.{u + 1} Y).fac]
              change FreeAlg.homEquiv.symm (Term.var ∘ Sum.inl) ≫ eSum.inv ≫ m = s.inl
              rw [← Category.assoc]; exact hml
            · rw [(freeAlgSumIsColimit Δ PUnit.{u + 1} Y).fac]
              change FreeAlg.homEquiv.symm (Term.var ∘ Sum.inr) ≫ eSum.inv ≫ m = s.inr
              rw [← Category.assoc]; exact hmr)
      rcases hIndec (FreeAlg Δ PUnit.{u + 1}) (FreeAlg Δ Y) inl inr ⟨hc⟩
        inferInstance inferInstance with ⟨⟨h1⟩⟩ | ⟨⟨h2⟩⟩
      · have e10 : FreeAlg Δ PUnit.{u + 1} ≅ FreeAlg Δ PEmpty.{u + 1} :=
          h1.uniqueUpToIso (FreeAlg.isInitialEmpty Δ)
        obtain ⟨eq10⟩ := (FreeAlg.nonempty_iso_iff_nonempty_equiv (Δ := Δ)).mp ⟨e10⟩
        exact PEmpty.elim (eq10 PUnit.unit)
      · have e20 : FreeAlg Δ Y ≅ FreeAlg Δ PEmpty.{u + 1} :=
          h2.uniqueUpToIso (FreeAlg.isInitialEmpty Δ)
        obtain ⟨eq20⟩ := (FreeAlg.nonempty_iso_iff_nonempty_equiv (Δ := Δ)).mp ⟨e20⟩
        obtain ⟨y₀⟩ := hYne
        exact PEmpty.elim (eq20 y₀)
    obtain ⟨x₀⟩ := hXne
    let _ : Unique X := ⟨⟨x₀⟩, fun x ↦ Subsingleton.elim x x₀⟩
    exact ⟨eX ≪≫ freeAlgIsoOfEquiv Δ (Equiv.equivPUnit X)⟩
  · have hUnit : IsCategoricalRankOneFree (FreeAlg Δ PUnit.{u + 1}) := by
      refine ⟨inferInstance, ?_, ?_⟩
      · rintro ⟨hInit⟩
        have e10 : FreeAlg Δ PUnit.{u + 1} ≅ FreeAlg Δ PEmpty.{u + 1} :=
          hInit.uniqueUpToIso (FreeAlg.isInitialEmpty Δ)
        obtain ⟨eq10⟩ := (FreeAlg.nonempty_iso_iff_nonempty_equiv (Δ := Δ)).mp ⟨e10⟩
        exact PEmpty.elim (eq10 PUnit.unit)
      · intro Q₁ Q₂ inl inr ⟨hc⟩ hQ₁ hQ₂
        obtain ⟨Y₁, ⟨e₁⟩⟩ := (AlgCat.projective_iff_exists_iso_freeAlg Q₁).mp hQ₁
        obtain ⟨Y₂, ⟨e₂⟩⟩ := (AlgCat.projective_iff_exists_iso_freeAlg Q₂).mp hQ₂
        let hc' : IsColimit (BinaryCofan.mk (e₁.inv ≫ inl) (e₂.inv ≫ inr)) :=
          BinaryCofan.isColimitMk
            (fun s ↦ hc.desc (BinaryCofan.mk (e₁.hom ≫ s.inl) (e₂.hom ≫ s.inr)))
            (fun s ↦ by
              rw [Category.assoc]
              have hfac : inl ≫ hc.desc (BinaryCofan.mk (e₁.hom ≫ s.inl) (e₂.hom ≫ s.inr)) =
                  e₁.hom ≫ s.inl := hc.fac (BinaryCofan.mk _ _) ⟨WalkingPair.left⟩
              rw [hfac, Iso.inv_hom_id_assoc])
            (fun s ↦ by
              rw [Category.assoc]
              have hfac : inr ≫ hc.desc (BinaryCofan.mk (e₁.hom ≫ s.inl) (e₂.hom ≫ s.inr)) =
                  e₂.hom ≫ s.inr := hc.fac (BinaryCofan.mk _ _) ⟨WalkingPair.right⟩
              rw [hfac, Iso.inv_hom_id_assoc])
            (fun s m hml hmr ↦ hc.hom_ext fun j ↦ by
              rcases j with ⟨_ | _⟩
              · rw [hc.fac]
                change inl ≫ m = e₁.hom ≫ s.inl
                rw [← Iso.inv_comp_eq, ← Category.assoc]
                exact hml
              · rw [hc.fac]
                change inr ≫ m = e₂.hom ≫ s.inr
                rw [← Iso.inv_comp_eq, ← Category.assoc]
                exact hmr)
        let eSum : FreeAlg Δ PUnit.{u + 1} ≅ FreeAlg Δ (Y₁ ⊕ Y₂) :=
          hc'.coconePointUniqueUpToIso (freeAlgSumIsColimit Δ Y₁ Y₂)
        obtain ⟨eqSum⟩ := (FreeAlg.nonempty_iso_iff_nonempty_equiv (Δ := Δ)).mp ⟨eSum⟩
        cases h0 : eqSum PUnit.unit with
        | inl y₁ =>
          have hY₂ : IsEmpty Y₂ := ⟨fun y₂ ↦ by
            have hsym := eqSum.apply_symm_apply (Sum.inr y₂)
            rw [Subsingleton.elim (eqSum.symm (Sum.inr y₂)) PUnit.unit, h0] at hsym
            cases hsym⟩
          have e₂0 : Q₂ ≅ FreeAlg Δ PEmpty.{u + 1} :=
            e₂ ≪≫ freeAlgIsoOfEquiv Δ (Equiv.equivOfIsEmpty Y₂ PEmpty.{u + 1})
          exact Or.inr ⟨(FreeAlg.isInitialEmpty Δ).ofIso e₂0.symm⟩
        | inr y₂ =>
          have hY₁ : IsEmpty Y₁ := ⟨fun y₁ ↦ by
            have hsym := eqSum.apply_symm_apply (Sum.inl y₁)
            rw [Subsingleton.elim (eqSum.symm (Sum.inl y₁)) PUnit.unit, h0] at hsym
            cases hsym⟩
          have e₁0 : Q₁ ≅ FreeAlg Δ PEmpty.{u + 1} :=
            e₁ ≪≫ freeAlgIsoOfEquiv Δ (Equiv.equivOfIsEmpty Y₁ PEmpty.{u + 1})
          exact Or.inl ⟨(FreeAlg.isInitialEmpty Δ).ofIso e₁0.symm⟩
    refine ⟨Projective.of_iso e.symm inferInstance, ?_, ?_⟩
    · rintro ⟨hInit⟩
      exact hUnit.2.1 ⟨hInit.ofIso e⟩
    · intro Q₁ Q₂ inl inr ⟨hc⟩ hQ₁ hQ₂
      let hc' : IsColimit (BinaryCofan.mk (inl ≫ e.hom) (inr ≫ e.hom)) :=
        BinaryCofan.isColimitMk
          (fun s ↦ e.inv ≫ hc.desc s)
          (fun s ↦ by rw [Category.assoc, Iso.hom_inv_id_assoc]; exact hc.fac s ⟨WalkingPair.left⟩)
          (fun s ↦ by rw [Category.assoc, Iso.hom_inv_id_assoc]; exact hc.fac s ⟨WalkingPair.right⟩)
          (fun s m hml hmr ↦ by
            have hdesc : hc.desc s = e.hom ≫ m := by
              refine hc.hom_ext fun j ↦ ?_
              rcases j with ⟨_ | _⟩
              · have hfac : inl ≫ hc.desc s = s.inl := hc.fac s ⟨WalkingPair.left⟩
                change inl ≫ hc.desc s = inl ≫ e.hom ≫ m
                rw [hfac, ← Category.assoc]; exact hml.symm
              · have hfac : inr ≫ hc.desc s = s.inr := hc.fac s ⟨WalkingPair.right⟩
                change inr ≫ hc.desc s = inr ≫ e.hom ≫ m
                rw [hfac, ← Category.assoc]; exact hmr.symm
            rw [hdesc, Iso.inv_hom_id_assoc])
      exact hUnit.2.2 Q₁ Q₂ (inl ≫ e.hom) (inr ≫ e.hom) ⟨hc'⟩ hQ₁ hQ₂

private def coyonedaEquivIso {C D : Type u} [Category.{v} C] [Category.{v} D]
    (E : C ≌ D) (P : C) :
    coyoneda.obj (op P) ≅ E.functor ⋙ coyoneda.obj (op (E.functor.obj P)) :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun f ↦ E.functor.map f
        invFun := fun g ↦ E.fullyFaithfulFunctor.preimage g
        left_inv := fun f ↦ E.fullyFaithfulFunctor.preimage_map f
        right_inv := fun g ↦ E.fullyFaithfulFunctor.map_preimage g })
    (fun h ↦ by
      ext f
      exact E.functor.map_comp f h)

/-- **Neumann's Lemma 2 (Equivalence Form)**: any categorical equivalence
`E : AlgCat.{u} Δ ≌ AlgCat.{u} Δ'` admits a natural isomorphism
`forget (AlgCat.{u} Δ) ≅ E.functor ⋙ forget (AlgCat.{u} Δ')`. -/
theorem AlgCat.nonempty_natIso_forget_of_equivalence {Δ Δ' : OpSignature.{u, u}}
    (E : AlgCat.{u} Δ ≌ AlgCat.{u} Δ') :
    Nonempty (forget (AlgCat.{u} Δ) ≅ E.functor ⋙ forget (AlgCat.{u} Δ')) := by
  have hRank1 : IsCategoricalRankOneFree (E.functor.obj (FreeAlg Δ PUnit.{u + 1})) :=
    ((AlgCat.isCategoricalRankOneFree_iff_iso_freeUnit (FreeAlg Δ PUnit.{u + 1})).mpr
      ⟨Iso.refl _⟩).of_equivalence E
  obtain ⟨ψ⟩ := (AlgCat.isCategoricalRankOneFree_iff_iso_freeUnit _).mp hRank1
  refine ⟨AlgCat.forgetIsoCoyonedaFreeUnit Δ ≪≫
    coyonedaEquivIso E (FreeAlg Δ PUnit.{u + 1}) ≪≫
    Functor.isoWhiskerLeft E.functor (coyoneda.mapIso ψ.symm.op) ≪≫
    Functor.isoWhiskerLeft E.functor (AlgCat.forgetIsoCoyonedaFreeUnit Δ').symm⟩

/-- **Neumann's Lemma 2**: if the categories `AlgCat.{u} Δ` and `AlgCat.{u} Δ'` are isomorphic
in `Cat`, then the concrete categories `(AlgCat.{u} Δ, forget)` and `(AlgCat.{u} Δ', forget)` are
strictly concretely isomorphic. -/
theorem AlgCat.exists_concreteIso_of_catIso {Δ Δ' : OpSignature.{u, u}}
    (e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')) :
    ∃ e' : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'),
      e'.hom.toFunctor ⋙ forget (AlgCat.{u} Δ') = forget (AlgCat.{u} Δ) := by
  obtain ⟨η⟩ := AlgCat.nonempty_natIso_forget_of_equivalence (Cat.equivOfIso e)
  exact AlgCat.exists_strictConcreteIso_of_natIso e η

/-- Slice formulation of Neumann's Lemma 2: if `Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')`,
then `(AlgCat.{u} Δ, forget)` and `(AlgCat.{u} Δ', forget)` are isomorphic in
`Over (Cat.of (Type u))`. -/
theorem AlgCat.nonempty_overForgetIso_of_catIso {Δ Δ' : OpSignature.{u, u}}
    (e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')) :
    Nonempty (Over.mk (forget (AlgCat.{u} Δ)).toCatHom ≅
      Over.mk (forget (AlgCat.{u} Δ')).toCatHom) :=
  let ⟨e', he'⟩ := AlgCat.exists_concreteIso_of_catIso e
  ⟨Over.isoMk e' (Cat.ext he')⟩

end CategoricalRankOne

/-! ### Neumann's Main Theorem and Abstract Non-Isomorphism Witnesses -/

section MainTheorem
universe u

/-- **Neumann's Main Theorem (Isomorphism Form)**: if `Cat.of (AlgCat.{u} Δ)` and
`Cat.of (AlgCat.{u} Δ')` are isomorphic categories, then `Δ.Equiv Δ'`. -/
theorem equiv_of_catIso {Δ Δ' : OpSignature.{u, u}}
    (h : Nonempty (Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'))) : Δ.Equiv Δ' :=
  let ⟨e⟩ := h
  let ⟨e', he'⟩ := AlgCat.exists_concreteIso_of_catIso e
  equiv_of_concreteIso e' he'

/-- **Neumann's Main Theorem (Equivalence Form)**: if `AlgCat.{u} Δ` and `AlgCat.{u} Δ'` are
equivalent categories, then `Δ.Equiv Δ'`. -/
theorem equiv_of_equivalence {Δ Δ' : OpSignature.{u, u}}
    (h : Nonempty (AlgCat.{u} Δ ≌ AlgCat.{u} Δ')) : Δ.Equiv Δ' :=
  let ⟨E⟩ := h
  let ⟨η⟩ := AlgCat.nonempty_natIso_forget_of_equivalence E
  equiv_of_concreteEquivalence E η

/-- **Complete Characterization of Categorical Isomorphism of Algebra Categories**:
`AlgCat.{u} Δ` and `AlgCat.{u} Δ'` are isomorphic categories if and only if `Δ.Equiv Δ'`. -/
theorem equiv_iff_nonempty_catIso {Δ Δ' : OpSignature.{u, u}} :
    Δ.Equiv Δ' ↔ Nonempty (Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')) :=
  ⟨nonempty_catIso_of_equiv, equiv_of_catIso⟩

/-- **Complete Characterization of Categorical Equivalence of Algebra Categories**:
`AlgCat.{u} Δ` and `AlgCat.{u} Δ'` are equivalent categories if and only if `Δ.Equiv Δ'`. -/
theorem equiv_iff_nonempty_equivalence {Δ Δ' : OpSignature.{u, u}} :
    Δ.Equiv Δ' ↔ Nonempty (AlgCat.{u} Δ ≌ AlgCat.{u} Δ') :=
  ⟨fun h ↦ let ⟨e⟩ := nonempty_catIso_of_equiv h; ⟨Cat.equivOfIso e⟩, equiv_of_equivalence⟩

/-- The category of unary algebras is not abstractly isomorphic to the category of binary magmas.
-/
theorem not_nonempty_catIso_unary_magma :
    ¬ Nonempty (Cat.of (AlgCat.{0} OpSignature.unary.{0, 0}) ≅
      Cat.of (AlgCat.{0} OpSignature.magma.{0})) :=
  fun h ↦ OpSignature.not_unary_equiv_magma (equiv_of_catIso h)

/-- The category of pointed sets (one nullary constant) is not abstractly isomorphic to the
category of bare sets (empty signature). -/
theorem not_nonempty_catIso_pointed_empty :
    ¬ Nonempty (Cat.of (AlgCat.{u} OpSignature.pointed.{u, u}) ≅
      Cat.of (AlgCat.{u} OpSignature.empty.{u, u})) :=
  fun h ↦ OpSignature.not_pointed_equiv_empty (equiv_of_catIso h)

/-- The category of algebras with one countably infinitary operation is not abstractly isomorphic
to the category of binary magmas. -/
theorem not_nonempty_catIso_countableInfinitary_magma :
    ¬ Nonempty (Cat.of (AlgCat.{0} OpSignature.countableInfinitary.{0, 0}) ≅
      Cat.of (AlgCat.{0} OpSignature.magma.{0})) :=
  fun h ↦ OpSignature.not_countableInfinitary_equiv_magma (equiv_of_catIso h)

end MainTheorem

end Papers.arxiv_1808_06242

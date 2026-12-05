module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_02533.OCP
public import Papers.arxiv_1807_02533.TwoCategory
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Anchored Representations and the Restriction Natural Transformation

Formalizes Sections 3 and 4 of Arthur J. Parzygnat, *"Stinespring's construction as an
adjunction"* (`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)):
anchored representations `AnRep`, preserving anchored representations `PAnRep`, their morphisms
(Definition 3.1), the unitary-anchor simplification (Remark 3.4), the
subspace characterization of isometric morphisms (Lemma 3.5), the
pointed-representation specialization for $\mathcal{K} = \mathbb{C}$ (Example 3.11), pullback
functors and contravariant functoriality (Lemma 3.12, Lemma 3.13, Lemma 3.15), and
the restriction natural transformation $\mathbf{rest} : \mathbf{AnRep} \Rightarrow \mathbf{OCP}$
together with its restriction $\mathbf{PAnRep} \Rightarrow \mathbf{OpSt}$ (Proposition 4.1,
Lemma 4.6).

## Main declarations

- `AnRep`, `AnRep.IsPreserving`, `AnRepHom`, `PAnRep`, `PAnRepHom`, `pAnRepToAnRep`.
- `anchor_adjoint_comm_of_unitary_of_isometry`, `alternate_morphism_panrep_iff`,
  `mkPAnRepHomOfSubspaces`.
- `pointedRepAnchor`, `isometry_pointedRepAnchor_iff`, `pointedRepAnchor_adjoint_apply`,
  `isometry_complex_clm_iff`, `pAnRepHomOfPointed`.
- `anRepMap`, `pAnRepMap`, `AnRepFunctor`, `PAnRepFunctor`.
- `restAnRep`, `restPAnRep`, `restAnRep_natural`, `restPAnRep_natural`,
  `restAnRepNatTrans`, `restPAnRepNatTrans`, `restAnRepStrongTrans`, `restPAnRepStrongTrans`.

## Source correspondence

- *Compositionality* 1, Issue 2 (2019) (`arXiv:1807.02533v2`), Sections 3–4:
  - Definition 3.1, Notation 3.10: `AnRep`, `AnRep.IsPreserving`,
    `AnRepHom`, `PAnRep`, `PAnRepHom`.
  - Remark 3.4: `anchor_adjoint_comm_of_unitary_of_isometry`.
  - Lemma 3.5: `alternate_morphism_panrep_iff`,
    `mkPAnRepHomOfSubspaces`.
  - Example 3.11: `pointedRepAnchor`, `isometry_pointedRepAnchor_iff`,
    `pointedRepAnchor_adjoint_apply`, `isometry_complex_clm_iff`, `pAnRepHomOfPointed`.
  - Lemma 3.12, Lemma 3.13, Lemma 3.15: `instCategoryAnRep`,
    `instCategoryPAnRep`, `pAnRepToAnRep`, `anRepMap`, `pAnRepMap`, `AnRepFunctor`,
    `PAnRepFunctor`.
  - Proposition 4.1, Lemma 4.6: `restAnRep`, `restPAnRep`,
    `restAnRep_natural`, `restPAnRep_natural`, `restAnRepNatTrans`, `restPAnRepNatTrans`.
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace

section AnchoredRepCategories

universe u v

/-- An anchored representation `(K, H, π, V)` of a $C^*$-algebra `A` (Definition 3.1),
with both Hilbert spaces in `Type (max u v)`. -/
structure AnRep (A : CAlg.{u}) : Type (max u v + 1) where
  /-- The base Hilbert space `K`. -/
  base : Type (max u v)
  /-- `NormedAddCommGroup` structure on `base`. -/
  [instNormedAddCommGroupBase : NormedAddCommGroup base]
  /-- `InnerProductSpace` structure on `base`. -/
  [instInnerProductSpaceBase : InnerProductSpace ℂ base]
  /-- `CompleteSpace` structure on `base`. -/
  [instCompleteSpaceBase : CompleteSpace base]
  /-- The representation Hilbert space `H`. -/
  hilbert : Type (max u v)
  /-- `NormedAddCommGroup` structure on `hilbert`. -/
  [instNormedAddCommGroupHilbert : NormedAddCommGroup hilbert]
  /-- `InnerProductSpace` structure on `hilbert`. -/
  [instInnerProductSpaceHilbert : InnerProductSpace ℂ hilbert]
  /-- `CompleteSpace` structure on `hilbert`. -/
  [instCompleteSpaceHilbert : CompleteSpace hilbert]
  /-- The unital `C*`-algebra representation `π : A →⋆ₐ[ℂ] B(H)`. -/
  rep : A →⋆ₐ[ℂ] (hilbert →L[ℂ] hilbert)
  /-- The anchor operator `V : K →L[ℂ] H`. -/
  anchor : base →L[ℂ] hilbert

instance {A : CAlg.{u}} (R : AnRep.{u, v} A) : NormedAddCommGroup R.base :=
  R.instNormedAddCommGroupBase

instance {A : CAlg.{u}} (R : AnRep.{u, v} A) : InnerProductSpace ℂ R.base :=
  R.instInnerProductSpaceBase

instance {A : CAlg.{u}} (R : AnRep.{u, v} A) : CompleteSpace R.base :=
  R.instCompleteSpaceBase

instance {A : CAlg.{u}} (R : AnRep.{u, v} A) : NormedAddCommGroup R.hilbert :=
  R.instNormedAddCommGroupHilbert

instance {A : CAlg.{u}} (R : AnRep.{u, v} A) : InnerProductSpace ℂ R.hilbert :=
  R.instInnerProductSpaceHilbert

instance {A : CAlg.{u}} (R : AnRep.{u, v} A) : CompleteSpace R.hilbert :=
  R.instCompleteSpaceHilbert

/-- An anchored representation is preserving iff its anchor `V : K → H` is an isometry
(Definition 3.1). -/
def AnRep.IsPreserving {A : CAlg.{u}} (R : AnRep.{u, v} A) : Prop :=
  Isometry R.anchor

/-- Morphism `(T, L) : (K, H, π, V) → (L, I, ρ, W)` of anchored representations
(Definition 3.1): bounded linear maps `T` and `L` satisfying the intertwining
condition `L ∘ π(a) = ρ(a) ∘ L` and both anchor squares `L ∘ V = W ∘ T` and
`T ∘ V^* = W^* ∘ L`. -/
@[ext]
structure AnRepHom {A : CAlg.{u}} (R S : AnRep.{u, v} A) : Type (max u v) where
  /-- The bounded linear map `T : K →L[ℂ] L` between base spaces. -/
  baseHom : R.base →L[ℂ] S.base
  /-- The bounded linear map `L : H →L[ℂ] I` between representation spaces. -/
  hilbertHom : R.hilbert →L[ℂ] S.hilbert
  intertwine : ∀ a : A, hilbertHom.comp (R.rep a) = (S.rep a).comp hilbertHom
  anchor_comm : hilbertHom.comp R.anchor = S.anchor.comp baseHom
  anchor_adjoint_comm : baseHom.comp R.anchor.adjoint = S.anchor.adjoint.comp hilbertHom

/-- Category $\mathbf{AnRep}(\mathcal{A})$ of anchored representations (Lemma 3.12). -/
instance instCategoryAnRep (A : CAlg.{u}) : Category (AnRep.{u, v} A) where
  Hom R S := AnRepHom R S
  id R :=
    { baseHom := ContinuousLinearMap.id ℂ R.base
      hilbertHom := ContinuousLinearMap.id ℂ R.hilbert
      intertwine _ := rfl
      anchor_comm := rfl
      anchor_adjoint_comm := rfl }
  comp f g :=
    { baseHom := g.baseHom.comp f.baseHom
      hilbertHom := g.hilbertHom.comp f.hilbertHom
      intertwine a := by
        rw [ContinuousLinearMap.comp_assoc, f.intertwine a, ← ContinuousLinearMap.comp_assoc,
          g.intertwine a, ContinuousLinearMap.comp_assoc]
      anchor_comm := by
        rw [ContinuousLinearMap.comp_assoc, f.anchor_comm, ← ContinuousLinearMap.comp_assoc,
          g.anchor_comm, ContinuousLinearMap.comp_assoc]
      anchor_adjoint_comm := by
        rw [ContinuousLinearMap.comp_assoc, f.anchor_adjoint_comm,
          ← ContinuousLinearMap.comp_assoc, g.anchor_adjoint_comm,
          ContinuousLinearMap.comp_assoc] }
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

@[simp] theorem anRep_id_baseHom {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    AnRepHom.baseHom (𝟙 R) = ContinuousLinearMap.id ℂ R.base := rfl

@[simp] theorem anRep_id_hilbertHom {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    AnRepHom.hilbertHom (𝟙 R) = ContinuousLinearMap.id ℂ R.hilbert := rfl

@[simp] theorem anRep_comp_baseHom {A : CAlg.{u}} {R S T : AnRep.{u, v} A}
    (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).baseHom = g.baseHom.comp f.baseHom := rfl

@[simp] theorem anRep_comp_hilbertHom {A : CAlg.{u}} {R S T : AnRep.{u, v} A}
    (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hilbertHom = g.hilbertHom.comp f.hilbertHom := rfl

/-- Objects of $\mathbf{PAnRep}(\mathcal{A})$: preserving anchored representations
(Definition 3.1). -/
def PAnRep (A : CAlg.{u}) : Type (max u v + 1) :=
  { R : AnRep.{u, v} A // R.IsPreserving }

/-- Morphism of preserving anchored representations (Definition 3.1,
Notation 3.10): an `AnRepHom` whose base and Hilbert maps are isometries. -/
@[ext]
structure PAnRepHom {A : CAlg.{u}} (R S : PAnRep.{u, v} A) : Type (max u v) where
  /-- The underlying anchored-representation morphism. -/
  toAnRepHom : R.1 ⟶ S.1
  base_isometry : Isometry toAnRepHom.baseHom
  hilbert_isometry : Isometry toAnRepHom.hilbertHom

/-- Category $\mathbf{PAnRep}(\mathcal{A})$ (Lemma 3.12). -/
instance instCategoryPAnRep (A : CAlg.{u}) : Category (PAnRep.{u, v} A) where
  Hom R S := PAnRepHom R S
  id R := ⟨𝟙 R.1, isometry_id, isometry_id⟩
  comp f g :=
    ⟨f.toAnRepHom ≫ g.toAnRepHom, g.base_isometry.comp f.base_isometry,
      g.hilbert_isometry.comp f.hilbert_isometry⟩
  id_comp f := by apply PAnRepHom.ext; exact Category.id_comp f.toAnRepHom
  comp_id f := by apply PAnRepHom.ext; exact Category.comp_id f.toAnRepHom
  assoc f g h := by apply PAnRepHom.ext; exact Category.assoc f.toAnRepHom g.toAnRepHom h.toAnRepHom

@[simp] theorem pAnRep_id_toAnRepHom {A : CAlg.{u}} (R : PAnRep.{u, v} A) :
    PAnRepHom.toAnRepHom (𝟙 R) = 𝟙 R.1 := rfl

@[simp] theorem pAnRep_comp_toAnRepHom {A : CAlg.{u}} {R S T : PAnRep.{u, v} A}
    (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).toAnRepHom = f.toAnRepHom ≫ g.toAnRepHom := rfl

/-- Canonical subcategory inclusion $\mathbf{PAnRep}(\mathcal{A}) \hookrightarrow
\mathbf{AnRep}(\mathcal{A})$ (Lemma 3.12). -/
noncomputable def pAnRepToAnRep (A : CAlg.{u}) : PAnRep.{u, v} A ⥤ AnRep.{u, v} A where
  obj R := R.1
  map f := f.toAnRepHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pAnRepToAnRep_faithful (A : CAlg.{u}) : (pAnRepToAnRep.{u, v} A).Faithful where
  map_injective h := PAnRepHom.ext h

end AnchoredRepCategories

section AnchoredRepLemmasAndExamples

universe u v

/-- Remark 3.4: for isometric `L` and unitary `T` (`T ∘ T^* = 1`),
the left anchor square `L ∘ V = W ∘ T` implies the right anchor square `T ∘ V^* = W^* ∘ L`. -/
theorem anchor_adjoint_comm_of_unitary_of_isometry
    {K H L I : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    {V : K →L[ℂ] H} {W : L →L[ℂ] I} {T : K →L[ℂ] L} {M : H →L[ℂ] I}
    (hT_coiso : T.comp T.adjoint = ContinuousLinearMap.id ℂ L) (hM_iso : Isometry M)
    (hleft : M.comp V = W.comp T) :
    T.comp V.adjoint = W.adjoint.comp M := by
  have hM' : M.adjoint.comp M = ContinuousLinearMap.id ℂ H := by
    rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self M).mp hM_iso]
    rfl
  have hadj : V.adjoint.comp M.adjoint = T.adjoint.comp W.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp] using
      congrArg ContinuousLinearMap.adjoint hleft
  calc T.comp V.adjoint
      = T.comp (V.adjoint.comp (M.adjoint.comp M)) := by
          rw [hM', ContinuousLinearMap.comp_id]
    _ = (T.comp (V.adjoint.comp M.adjoint)).comp M := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (T.comp (T.adjoint.comp W.adjoint)).comp M := by rw [hadj]
    _ = ((T.comp T.adjoint).comp W.adjoint).comp M := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = W.adjoint.comp M := by
          rw [hT_coiso, ContinuousLinearMap.id_comp]

/-- Lemma 3.5: for isometries `V`, `W`, `M`, invariance of
`range V` and `(range V)ᗮ` under `M` into `range W` and `(range W)ᗮ` is equivalent to the
existence and uniqueness of an isometry `T` making both anchor squares commute. -/
theorem alternate_morphism_panrep_iff
    {K H L I : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (V : K →L[ℂ] H) (W : L →L[ℂ] I) (M : H →L[ℂ] I)
    (hV : Isometry V) (hW : Isometry W) (hM : Isometry M) :
    ((∀ k : K, M (V k) ∈ Set.range W) ∧
        (∀ x : H, (∀ k : K, ⟪V k, x⟫_ℂ = 0) → (∀ l : L, ⟪W l, M x⟫_ℂ = 0))) ↔
      ∃! T : K →L[ℂ] L,
        Isometry T ∧ M.comp V = W.comp T ∧ T.comp V.adjoint = W.adjoint.comp M := by
  have hW' : W.adjoint.comp W = ContinuousLinearMap.id ℂ L := by
    rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self W).mp hW]
    rfl
  constructor
  · rintro ⟨hrange, horth⟩
    let T : K →L[ℂ] L := W.adjoint.comp (M.comp V)
    have hleft : M.comp V = W.comp T := by
      refine ContinuousLinearMap.ext fun k ↦ ?_
      obtain ⟨l, hl⟩ := hrange k
      dsimp only [T, ContinuousLinearMap.comp_apply]
      rw [← hl]
      have hWl := congrArg (fun f : L →L[ℂ] L ↦ W (f l)) hW'
      simpa [ContinuousLinearMap.comp_apply] using hWl.symm
    have hT_iso : Isometry T := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      have hWT : ∀ k : K, W (T k) = M (V k) := fun k ↦
        (DFunLike.congr_fun hleft k).symm
      rw [← hW.dist_eq (T x) (T y), hWT x, hWT y, hM.dist_eq, hV.dist_eq]
    have hright : T.comp V.adjoint = W.adjoint.comp M := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      let h_perp : H := h - V (V.adjoint h)
      have hmem : ∀ k : K, ⟪V k, h_perp⟫_ℂ = 0 := fun k ↦ by
        dsimp only [h_perp]
        have hV' : V.adjoint (V (V.adjoint h)) = V.adjoint h := by
          have := congrArg (fun f : K →L[ℂ] K ↦ f (V.adjoint h))
            ((ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp hV)
          simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_apply] using this
        rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right V k (V (V.adjoint h)),
          hV', ← ContinuousLinearMap.adjoint_inner_right V k h, sub_self]
      have hadj0 : W.adjoint (M h_perp) = 0 := by
        refine ext_inner_left ℂ fun l ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        exact horth h_perp hmem l
      have hdecomp : h = V (V.adjoint h) + h_perp := by
        dsimp only [h_perp]; abel
      calc T (V.adjoint h)
          = W.adjoint (M (V (V.adjoint h))) + W.adjoint (M h_perp) := by
              rw [hadj0, add_zero]; rfl
        _ = W.adjoint (M h) := by
              rw [← map_add, ← map_add, ← hdecomp]
    refine ⟨T, ⟨hT_iso, hleft, hright⟩, fun T' ⟨_, hleft', _⟩ ↦ ?_⟩
    calc T' = (ContinuousLinearMap.id ℂ L).comp T' := (ContinuousLinearMap.id_comp T').symm
      _ = (W.adjoint.comp W).comp T' := by rw [hW']
      _ = W.adjoint.comp (W.comp T') := ContinuousLinearMap.comp_assoc _ _ _
      _ = W.adjoint.comp (M.comp V) := by rw [hleft']
  · rintro ⟨T, ⟨_, hleft, hright⟩, _⟩
    refine ⟨fun k ↦ ⟨T k, (DFunLike.congr_fun hleft k).symm⟩, fun x hx l ↦ ?_⟩
    have hVx : V.adjoint x = 0 := by
      refine ext_inner_left ℂ fun k ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact hx k
    have hMx := DFunLike.congr_fun hright x
    simp only [ContinuousLinearMap.comp_apply, hVx, map_zero] at hMx
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hMx, inner_zero_right]

/-- Construct a morphism of preserving anchored representations from an isometric intertwiner `M`
preserving `range V` and `(range V)ᗮ` (Lemma 3.5). -/
noncomputable def mkPAnRepHomOfSubspaces {A : CAlg.{u}} (R S : PAnRep.{u, v} A)
    (M : R.1.hilbert →L[ℂ] S.1.hilbert) (hM : Isometry M)
    (hinter : ∀ a : A, M.comp (R.1.rep a) = (S.1.rep a).comp M)
    (hrange : ∀ k : R.1.base, M (R.1.anchor k) ∈ Set.range S.1.anchor)
    (horth : ∀ x : R.1.hilbert, (∀ k : R.1.base, ⟪R.1.anchor k, x⟫_ℂ = 0) →
      ∀ l : S.1.base, ⟪S.1.anchor l, M x⟫_ℂ = 0) :
    R ⟶ S :=
  let h := (alternate_morphism_panrep_iff R.1.anchor S.1.anchor M R.2 S.2 hM).mp ⟨hrange, horth⟩
  let T := Classical.choose h
  let hT := (Classical.choose_spec h).1
  ⟨⟨T, M, hinter, hT.2.1, hT.2.2⟩, hT.1, hM⟩

section PointedRepresentations

/-- Canonical anchor map $\mathbb{C} \to \mathcal{H}$ sending $\lambda \mapsto \lambda \Omega$
for a vector $\Omega \in \mathcal{H}$ (Example 3.11). -/
noncomputable def pointedRepAnchor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω : H) : ℂ →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z : ℂ ↦ z • Ω
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ mul_smul _ _ _ }

@[simp] theorem pointedRepAnchor_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω : H) (z : ℂ) :
    pointedRepAnchor Ω z = z • Ω := rfl

/-- `V : ℂ →L[ℂ] H` is an isometry iff `‖V 1‖ = 1` (Example 3.11). -/
theorem isometry_pointedRepAnchor_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω : H) :
    Isometry (pointedRepAnchor Ω) ↔ ‖Ω‖ = 1 := by
  constructor
  · intro h
    simpa [pointedRepAnchor_apply, dist_zero_right] using h.dist_eq 1 0
  · intro h
    refine Isometry.of_dist_eq fun z w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, pointedRepAnchor_apply, norm_smul, h, mul_one]

/-- Adjoint formula `(pointedRepAnchor Ω)^* y = ⟪Ω, y⟫_ℂ` (Example 3.11). -/
@[simp] theorem pointedRepAnchor_adjoint_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω y : H) :
    (pointedRepAnchor Ω).adjoint y = ⟪Ω, y⟫_ℂ := by
  have h1 : ⟪(1 : ℂ), (pointedRepAnchor Ω).adjoint y⟫_ℂ = ⟪pointedRepAnchor Ω 1, y⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (pointedRepAnchor Ω) 1 y
  simpa [pointedRepAnchor_apply, RCLike.inner_apply] using h1

/-- An isometry `T : ℂ →L[ℂ] ℂ` is multiplication by a phase `exp(θ * I)` (Example 3.11). -/
theorem isometry_complex_clm_iff (T : ℂ →L[ℂ] ℂ) :
    Isometry T ↔ ∃ θ : ℝ, T 1 = Complex.exp (θ * Complex.I) := by
  have hT : ∀ z : ℂ, T z = z * T 1 := fun z ↦ by
    simpa [smul_eq_mul] using T.map_smul z (1 : ℂ)
  constructor
  · intro h
    have hnorm : ‖T 1‖ = 1 := by simpa [dist_zero_right] using h.dist_eq 1 0
    refine ⟨(T 1).arg, ?_⟩
    have hexp := Complex.norm_mul_exp_arg_mul_I (T 1)
    rw [hnorm, Complex.ofReal_one, one_mul] at hexp
    exact hexp.symm
  · rintro ⟨θ, hθ⟩
    refine Isometry.of_dist_eq fun z w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hT (z - w), hθ, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Construct a `PAnRepHom` between preserving anchored representations anchored at `ℂ`
from an isometric intertwiner `L` satisfying `L (V 1) = (T 1) • (W 1)` without verifying the
right anchor square separately (Example 3.11). -/
noncomputable def pAnRepHomOfPointed {A : CAlg.{0}}
    (H I : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I))
    (Ω : H) (hΩ : ‖Ω‖ = 1) (Ξ : I) (hΞ : ‖Ξ‖ = 1)
    (T : ℂ →L[ℂ] ℂ) (hT : Isometry T)
    (L : H →L[ℂ] I) (hL : Isometry L)
    (hinter : ∀ a : A, L.comp (π a) = (ρ a).comp L)
    (hvec : L Ω = (T 1) • Ξ) :
    PAnRepHom.{0, 0}
      ⟨⟨ℂ, H, π, pointedRepAnchor Ω⟩, (isometry_pointedRepAnchor_iff Ω).mpr hΩ⟩
      ⟨⟨ℂ, I, ρ, pointedRepAnchor Ξ⟩, (isometry_pointedRepAnchor_iff Ξ).mpr hΞ⟩ :=
  have hleft : L.comp (pointedRepAnchor Ω) = (pointedRepAnchor Ξ).comp T := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    change L (z • Ω) = T z • Ξ
    rw [map_smul, hvec, smul_smul, show T z = z * T 1 by simpa [smul_eq_mul] using T.map_smul z 1]
  have hT_coiso : T.comp T.adjoint = ContinuousLinearMap.id ℂ ℂ := by
    obtain ⟨θ, hθ⟩ := (isometry_complex_clm_iff T).mp hT
    have hT_norm : ‖T 1‖ = 1 := by rw [hθ, Complex.norm_exp_ofReal_mul_I]
    have hT_adj : T.adjoint 1 = star (T 1) := by
      have h1 : ⟪(1 : ℂ), T.adjoint 1⟫_ℂ = ⟪T 1, (1 : ℂ)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right T 1 1
      simpa [RCLike.inner_apply, Complex.star_def] using h1
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hTz : ∀ w : ℂ, T w = w * T 1 := fun w ↦ by
      simpa [smul_eq_mul] using T.map_smul w (1 : ℂ)
    have hTadjz : ∀ w : ℂ, T.adjoint w = w * T.adjoint 1 := fun w ↦ by
      simpa [smul_eq_mul] using T.adjoint.map_smul w (1 : ℂ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hTz, hTadjz, hT_adj]
    have hmul : T 1 * star (T 1) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hT_norm,
        one_pow, Complex.ofReal_one]
    rw [mul_assoc, mul_comm (star (T 1)) (T 1), hmul, mul_one]
  ⟨⟨T, L, hinter, hleft, anchor_adjoint_comm_of_unitary_of_isometry hT_coiso hL hleft⟩, hT, hL⟩

end PointedRepresentations

end AnchoredRepLemmasAndExamples

section AnchoredRepPullbackFunctors

universe u v

private theorem heq_anRepHom {A : CAlg.{u}} {R₁ R₂ S₁ S₂ : AnRep.{u, v} A}
    (hR : R₁ = R₂) (hS : S₁ = S₂) (f₁ : R₁ ⟶ S₁) (f₂ : R₂ ⟶ S₂)
    (hb : HEq f₁.baseHom f₂.baseHom) (hh : HEq f₁.hilbertHom f₂.hilbertHom) :
    HEq f₁ f₂ := by
  subst hR hS
  exact heq_of_eq (AnRepHom.ext (eq_of_heq hb) (eq_of_heq hh))

private theorem heq_pAnRepHom {A : CAlg.{u}} {R₁ R₂ S₁ S₂ : PAnRep.{u, v} A}
    (hR : R₁ = R₂) (hS : S₁ = S₂) (f₁ : R₁ ⟶ S₁) (f₂ : R₂ ⟶ S₂)
    (hb : HEq f₁.toAnRepHom.baseHom f₂.toAnRepHom.baseHom)
    (hh : HEq f₁.toAnRepHom.hilbertHom f₂.toAnRepHom.hilbertHom) :
    HEq f₁ f₂ := by
  subst hR hS
  exact heq_of_eq (PAnRepHom.ext (AnRepHom.ext (eq_of_heq hb) (eq_of_heq hh)))

/-- Pullback functor $\mathbf{AnRep}_f : \mathbf{AnRep}(\mathcal{A}) \to
\mathbf{AnRep}(\mathcal{A}')$ along `f : A' ⟶ A` (Lemma 3.13). -/
noncomputable def anRepMap {A' A : CAlg.{u}} (f : A' ⟶ A) : AnRep.{u, v} A ⥤ AnRep.{u, v} A' where
  obj R := ⟨R.base, R.hilbert, R.rep.comp f, R.anchor⟩
  map T :=
    let f' : A' →⋆ₐ[ℂ] A := f
    { baseHom := T.baseHom
      hilbertHom := T.hilbertHom
      intertwine := fun a' ↦ T.intertwine (f' a')
      anchor_comm := T.anchor_comm
      anchor_adjoint_comm := T.anchor_adjoint_comm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pullback functor $\mathbf{PAnRep}_f : \mathbf{PAnRep}(\mathcal{A}) \to
\mathbf{PAnRep}(\mathcal{A}')$ along `f : A' ⟶ A` (Lemma 3.13). -/
noncomputable def pAnRepMap {A' A : CAlg.{u}} (f : A' ⟶ A) :
    PAnRep.{u, v} A ⥤ PAnRep.{u, v} A' where
  obj R := ⟨(anRepMap f).obj R.1, R.2⟩
  map T := ⟨(anRepMap f).map T.toAnRepHom, T.base_isometry, T.hilbert_isometry⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pAnRepMap_comp_toAnRep {A' A : CAlg.{u}} (f : A' ⟶ A) :
    pAnRepMap.{u, v} f ⋙ pAnRepToAnRep A' = pAnRepToAnRep A ⋙ anRepMap f := rfl

/-- Contravariant functor $\mathbf{AnRep} : \mathbf{C^*\text{-}Alg}^{\mathrm{op}} \to
\mathcal{CAT}$ (Lemma 3.15). -/
@[implicit_reducible]
noncomputable def AnRepFunctor : CAlg.{u}ᵒᵖ ⥤ Cat.{max u v, max u v + 1} where
  obj A := Cat.of (AnRep.{u, v} A.unop)
  map f := (anRepMap f.unop).toCatHom
  map_id _ := by
    apply Cat.ext
    refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
    · cases R; congr 1
    · refine heq_anRepHom ?_ ?_ _ _ HEq.rfl HEq.rfl <;> (cases ‹_›; congr 1)
  map_comp _ _ := by
    apply Cat.ext
    refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
    · cases R; congr 1
    · refine heq_anRepHom ?_ ?_ _ _ HEq.rfl HEq.rfl <;> (cases ‹_›; congr 1)

/-- Contravariant functor $\mathbf{PAnRep} : \mathbf{C^*\text{-}Alg}^{\mathrm{op}} \to
\mathcal{CAT}$ (Lemma 3.15). -/
@[implicit_reducible]
noncomputable def PAnRepFunctor : CAlg.{u}ᵒᵖ ⥤ Cat.{max u v, max u v + 1} where
  obj A := Cat.of (PAnRep.{u, v} A.unop)
  map f := (pAnRepMap f.unop).toCatHom
  map_id _ := by
    apply Cat.ext
    refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
    · rcases R with ⟨R, hR⟩; refine Subtype.ext ?_; cases R; congr 1
    · refine heq_pAnRepHom ?_ ?_ _ _ HEq.rfl HEq.rfl <;>
        (rcases ‹_› with ⟨R₀, hR₀⟩; refine Subtype.ext ?_; cases R₀; congr 1)
  map_comp _ _ := by
    apply Cat.ext
    refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
    · rcases R with ⟨R, hR⟩; refine Subtype.ext ?_; cases R; congr 1
    · refine heq_pAnRepHom ?_ ?_ _ _ HEq.rfl HEq.rfl <;>
        (rcases ‹_› with ⟨R₀, hR₀⟩; refine Subtype.ext ?_; cases R₀; congr 1)

@[simp] theorem anRepFunctor_obj (A : CAlg.{u}ᵒᵖ) :
    (AnRepFunctor.{u, v}.obj A : Type (max u v + 1)) = AnRep.{u, v} A.unop := rfl

@[simp] theorem anRepFunctor_map {A B : CAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    AnRepFunctor.{u, v}.map f = (anRepMap.{u, v} f.unop).toCatHom := rfl

@[simp] theorem pAnRepFunctor_obj (A : CAlg.{u}ᵒᵖ) :
    (PAnRepFunctor.{u, v}.obj A : Type (max u v + 1)) = PAnRep.{u, v} A.unop := rfl

@[simp] theorem pAnRepFunctor_map {A B : CAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    PAnRepFunctor.{u, v}.map f = (pAnRepMap.{u, v} f.unop).toCatHom := rfl

end AnchoredRepPullbackFunctors

section RestrictionNaturalTransformation

universe u v

/-- Restriction functor $\mathbf{rest}_{\mathcal{A}} : \mathbf{AnRep}(\mathcal{A}) \to
\mathbf{OCP}(\mathcal{A})$ sending $(K, H, \pi, V) \mapsto (K, \mathrm{Ad}_{V^*} \circ \pi)$
and $(T, L) \mapsto T$ (Proposition 4.1). -/
noncomputable def restAnRep (A : CAlg.{u}) : AnRep.{u, v} A ⥤ OCP.{u, v} A where
  obj R := ⟨R.base, compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)⟩
  map {R S} T :=
    { toCLM := T.baseHom
      comm := fun a ↦ by
        change T.baseHom.comp (adjointActionCP R.anchor.adjoint (R.rep a)) =
          (adjointActionCP S.anchor.adjoint (S.rep a)).comp T.baseHom
        rw [adjointActionCP_apply, adjointActionCP_apply,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
        calc T.baseHom.comp (R.anchor.adjoint.comp ((R.rep a).comp R.anchor))
            = (T.baseHom.comp R.anchor.adjoint).comp ((R.rep a).comp R.anchor) := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = (S.anchor.adjoint.comp T.hilbertHom).comp ((R.rep a).comp R.anchor) := by
                rw [T.anchor_adjoint_comm]
          _ = S.anchor.adjoint.comp ((T.hilbertHom.comp (R.rep a)).comp R.anchor) := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = S.anchor.adjoint.comp (((S.rep a).comp T.hilbertHom).comp R.anchor) := by
                rw [T.intertwine a]
          _ = S.anchor.adjoint.comp ((S.rep a).comp (T.hilbertHom.comp R.anchor)) := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = S.anchor.adjoint.comp ((S.rep a).comp (S.anchor.comp T.baseHom)) := by
                rw [T.anchor_comm]
          _ = (S.anchor.adjoint.comp ((S.rep a).comp S.anchor)).comp T.baseHom := by
                simp only [ContinuousLinearMap.comp_assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem restAnRep_obj_map_apply {A : CAlg.{u}} (R : AnRep.{u, v} A) (a : A) :
    ((restAnRep A).obj R).map a = R.anchor.adjoint.comp ((R.rep a).comp R.anchor) := by
  change (adjointActionCP R.anchor.adjoint (R.rep a)) = _
  rw [adjointActionCP_apply, ContinuousLinearMap.adjoint_adjoint]

/-- Restriction functor $\mathbf{rest}_{\mathcal{A}} : \mathbf{PAnRep}(\mathcal{A}) \to
\mathbf{OpSt}(\mathcal{A})$ (Proposition 4.1). -/
noncomputable def restPAnRep (A : CAlg.{u}) : PAnRep.{u, v} A ⥤ OpSt.{u, v} A where
  obj R := ⟨(restAnRep A).obj R.1, by
    change ((restAnRep A).obj R.1).map 1 = 1
    rw [restAnRep_obj_map_apply, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp,
      (ContinuousLinearMap.isometry_iff_adjoint_comp_self R.1.anchor).mp R.2]
    rfl⟩
  map T := ⟨(restAnRep A).map T.toAnRepHom, T.base_isometry⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem restPAnRep_comp_toOCP (A : CAlg.{u}) :
    restPAnRep.{u, v} A ⋙ opStToOCP A = pAnRepToAnRep A ⋙ restAnRep A := rfl

/-- Strict naturality on the nose: $\mathbf{rest}_{\mathcal{A}'} \circ \mathbf{AnRep}_f =
\mathbf{OCP}_f \circ \mathbf{rest}_{\mathcal{A}}$ (Lemma 4.6). -/
theorem restAnRep_natural {A' A : CAlg.{u}} (f : A' ⟶ A) :
    anRepMap.{u, v} f ⋙ restAnRep A' = restAnRep A ⋙ ocpMap f := by
  refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
  · cases R; congr 1
  · refine heq_of_eq (OCPHom.ext ?_)
    change T.baseHom = T.baseHom
    rfl

/-- Strict naturality on the nose for preserving anchored representations and operator states
(Lemma 4.6). -/
theorem restPAnRep_natural {A' A : CAlg.{u}} (f : A' ⟶ A) :
    pAnRepMap.{u, v} f ⋙ restPAnRep A' = restPAnRep A ⋙ opStMap f := by
  refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
  · rcases R with ⟨R, hR⟩; refine Subtype.ext ?_; cases R; congr 1
  · refine heq_of_eq (OpStHom.ext (OCPHom.ext ?_))
    change T.toAnRepHom.baseHom = T.toAnRepHom.baseHom
    rfl

/-- Natural transformation $\mathbf{rest} : \mathbf{AnRep} \Rightarrow \mathbf{OCP}$ in
`CAlgᵒᵖ ⥤ Cat` (Lemma 4.6). -/
noncomputable def restAnRepNatTrans : AnRepFunctor.{u, v} ⟶ OCPFunctor.{u, v} where
  app A := (restAnRep A.unop).toCatHom
  naturality {A B} f := by
    apply Cat.ext
    change ((anRepMap f.unop).toCatHom ≫ (restAnRep B.unop).toCatHom).toFunctor =
      ((restAnRep A.unop).toCatHom ≫ (ocpMap f.unop).toCatHom).toFunctor
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
    exact restAnRep_natural.{u, v} f.unop

/-- Natural transformation $\mathbf{rest} : \mathbf{PAnRep} \Rightarrow \mathbf{OpSt}$ in
`CAlgᵒᵖ ⥤ Cat` (Lemma 4.6). -/
noncomputable def restPAnRepNatTrans : PAnRepFunctor.{u, v} ⟶ OpStFunctor.{u, v} where
  app A := (restPAnRep A.unop).toCatHom
  naturality {A B} f := by
    apply Cat.ext
    change ((pAnRepMap f.unop).toCatHom ≫ (restPAnRep B.unop).toCatHom).toFunctor =
      ((restPAnRep A.unop).toCatHom ≫ (opStMap f.unop).toCatHom).toFunctor
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
    exact restPAnRep_natural.{u, v} f.unop

/-- `rest` promoted to a `StrongTrans` on `LocallyDiscrete CAlgᵒᵖ ⥤ᵒᵖᴸ Cat` for the 2-categorical
adjunction in Theorem 5.8. -/
noncomputable def restAnRepStrongTrans :
    Oplax.StrongTrans AnRepFunctor.{u, v}.toOplaxFunctor' OCPFunctor.{u, v}.toOplaxFunctor' :=
  strongTransOfStrictNatTrans (F := OCPFunctor.{u, v}) (G := AnRepFunctor.{u, v})
    (fun A ↦ (restAnRep A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      change ((anRepMap f.unop).toCatHom ≫ (restAnRep B.unop).toCatHom).toFunctor =
        ((restAnRep A.unop).toCatHom ≫ (ocpMap f.unop).toCatHom).toFunctor
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restAnRep_natural.{u, v} f.unop).symm)

/-- Restricted `rest` promoted to a `StrongTrans` on `PAnRepFunctor` and `OpStFunctor`. -/
noncomputable def restPAnRepStrongTrans :
    Oplax.StrongTrans PAnRepFunctor.{u, v}.toOplaxFunctor' OpStFunctor.{u, v}.toOplaxFunctor' :=
  strongTransOfStrictNatTrans (F := OpStFunctor.{u, v}) (G := PAnRepFunctor.{u, v})
    (fun A ↦ (restPAnRep A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      change ((pAnRepMap f.unop).toCatHom ≫ (restPAnRep B.unop).toCatHom).toFunctor =
        ((restPAnRep A.unop).toCatHom ≫ (opStMap f.unop).toCatHom).toFunctor
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restPAnRep_natural.{u, v} f.unop).symm)

end RestrictionNaturalTransformation

end Papers.arxiv_1807_02533

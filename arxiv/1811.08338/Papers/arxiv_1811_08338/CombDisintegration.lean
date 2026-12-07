module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v2),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.FiniteStoch.Basic

/-!
# Comb Factorisation and Disintegration in Finite Stochastic Matrices

Formalization of Section 2 (disintegration in `Stoch`) and Section 6 (comb factorisation) of
*Causal Inference by String Diagram Surgery* (`arXiv:1811.08338v2`).

We work on the canonical categories `ProbabilityTheory.FinStoch` (finite nonempty sets and
column-stochastic matrices) and `ProbabilityTheory.MatNNReal` (finite nonempty sets and all
nonnegative real matrices, with self-dual compact closed structure).

## Main declarations

- `Papers.arxiv_1811_08338.discarding_final`, `Papers.arxiv_1811_08338.disint_stoch_marginal`,
  `Papers.arxiv_1811_08338.disint_stoch_existsUnique`: finality of discarding and unique
  bipartite disintegration in `FinStoch`.
- `Papers.arxiv_1811_08338.stoch_iff_discard_preserving`: discard characterization of stochastic
  matrices inside `MatNNReal`.
- `Papers.arxiv_1811_08338.isTwoComb_iff_witness`, `Papers.arxiv_1811_08338.plugStochComb`,
  `Papers.arxiv_1811_08338.plugComb_mem_finStoch`,
  `Papers.arxiv_1811_08338.plugStochComb_discard`: `2`-combs and stochasticity preservation
  under second-order plugging.
- `Papers.arxiv_1811_08338.IsCombTwo`, `Papers.arxiv_1811_08338.isCombTwo_iff`,
  `Papers.arxiv_1811_08338.combComposeB`, `Papers.arxiv_1811_08338.combComposeB_val`,
  `Papers.arxiv_1811_08338.combComposeB_eq_compactClosed`,
  `Papers.arxiv_1811_08338.combComposeB_eq_combPf_compactClosed`: paper-typed `2`-combs
  `B ⟶ A ⊗ C` and compact-closed composition into tripartite states.
- `Papers.arxiv_1811_08338.combDisintFstB`, `Papers.arxiv_1811_08338.combDisintSndB`,
  `Papers.arxiv_1811_08338.doubleDisint_eq`, `Papers.arxiv_1811_08338.combDisintFstB_eq_fDef`,
  `Papers.arxiv_1811_08338.thm_comb_unique_extraction`,
  `Papers.arxiv_1811_08338.thm_comb_unit_left`,
  `Papers.arxiv_1811_08338.thm_comb_unit_right`: double-disintegration construction, unique
  comb extraction, and unit specializations recovering bipartite disintegration.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v2`):
- Section 2, Eq. (3) (`figures/causality.tikz`): `discarding_final`.
- Section 2, Proposition 2.3 (Eq. (4), `figures/disint.tikz`, `figures/marginalA.tikz`):
  `disint_stoch_existsUnique`, `disint_stoch_marginal`, `disint_stoch_components`.
- Section 6, yanking equations (`figures/line_yank.tikz`): `matNNReal_yank_left`,
  `matNNReal_yank_right`.
- Section 6, Lemma 6.1: `stoch_iff_discard_preserving`.
- Section 6, Definition 6.2 (Eq. (9), `figures/2-comb.tikz`): `isTwoComb_iff_witness`,
  `isTwoComb_iff_entry`.
- Section 6, second-order plugging (Eqs. (10)–(11), `figures/2-comb-compose.tikz`,
  `figures/2-comb-channel-flip.tikz`): `plugComb_discard_witness`, `plugComb_mem_finStoch`,
  `plugStochComb`, `plugStochComb_discard`.
- Section 6, Theorem 6.3 (Eqs. (12)–(13), `figures/comb-disint.tikz`, `figures/double-disint.tikz`,
  `figures/f-def-comb-pf.tikz`, `figures/g-def-comb-pf.tikz`, `figures/comb-pf.tikz`): `IsCombTwo`,
  `combComposeB`, `combComposeB_eq_compactClosed`, `combComposeB_eq_combPf_compactClosed`,
  `doubleDisintChanC`, `doubleDisint_eq`, `doubleDisint_expanded`, `combDisintFstB`,
  `combDisintSndB`, `combDisintFstB_eq_fDef`, `combDisintSndB_eq_gDef`,
  `thm_comb_unique_extraction`.
- Section 6, unit specializations (`A = I` and `C = I`): `thm_comb_unit_left`,
  `thm_comb_unit_right`.
-/

public section

universe u

namespace Papers.arxiv_1811_08338

open CategoryTheory MonoidalCategory BraidedCategory CopyDiscardCategory ComonObj ExactPairing
open ProbabilityTheory
open scoped NNReal

section StructuralHelpers

private lemma associator_hom_eq_ofEquiv (X Y Z : MatNNReal.{u}) :
    (α_ X Y Z).hom = MatNNReal.ofEquiv (Equiv.prodAssoc X Y Z) := by
  apply MatNNReal.hom_ext; intro ⟨x, ⟨y, z⟩⟩ ⟨⟨x', y'⟩, z'⟩
  have hiff : (x' = x ∧ y' = y ∧ z' = z) ↔
      (Equiv.prodAssoc X Y Z) ((x', y'), z') = (x, (y, z)) := by
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; rfl
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩
  simp only [MatNNReal.associator_hom_val, MatNNReal.ofEquiv_val, hiff]

private lemma associator_inv_eq_ofEquiv (X Y Z : MatNNReal.{u}) :
    (α_ X Y Z).inv = MatNNReal.ofEquiv (Equiv.prodAssoc X Y Z).symm := by
  apply MatNNReal.hom_ext; intro ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  have hiff : (x' = x ∧ y' = y ∧ z' = z) ↔
      (Equiv.prodAssoc X Y Z).symm (x', (y', z')) = ((x, y), z) := by
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; rfl
    · intro h
      exact ⟨congrArg (fun p ↦ p.1.1) h, congrArg (fun p ↦ p.1.2) h, congrArg Prod.snd h⟩
  simp only [MatNNReal.associator_inv_val, MatNNReal.ofEquiv_val, hiff]

private lemma braiding_hom_eq_ofEquiv (X Y : MatNNReal.{u}) :
    (β_ X Y).hom = MatNNReal.ofEquiv (Equiv.prodComm X Y) := by
  apply MatNNReal.hom_ext; intro ⟨y, x⟩ ⟨x', y'⟩
  have hiff : (y' = y ∧ x' = x) ↔ (Equiv.prodComm X Y) (x', y') = (y, x) := by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  simp only [MatNNReal.braiding_hom_val, MatNNReal.ofEquiv_val, hiff]

private lemma leftUnitor_hom_eq_ofEquiv (X : MatNNReal.{u}) :
    (λ_ X).hom = MatNNReal.ofEquiv (Equiv.punitProd X) := by
  apply MatNNReal.hom_ext; intro x ⟨⟨⟩, x'⟩
  have hiff : (x' = x) ↔ (Equiv.punitProd X) (PUnit.unit, x') = x := Iff.rfl
  simp only [MatNNReal.leftUnitor_hom_val, MatNNReal.ofEquiv_val, hiff]; convert rfl

private lemma leftUnitor_inv_eq_ofEquiv (X : MatNNReal.{u}) :
    (λ_ X).inv = MatNNReal.ofEquiv (Equiv.punitProd X).symm := by
  apply MatNNReal.hom_ext; intro ⟨⟨⟩, x⟩ x'
  have hiff : (x' = x) ↔ (Equiv.punitProd X).symm x' = (PUnit.unit, x) := by
    constructor
    · rintro rfl; rfl
    · intro h; exact congrArg Prod.snd h
  simp only [MatNNReal.leftUnitor_inv_val, MatNNReal.ofEquiv_val, hiff]; convert rfl

private lemma rightUnitor_hom_eq_ofEquiv (X : MatNNReal.{u}) :
    (ρ_ X).hom = MatNNReal.ofEquiv (Equiv.prodPUnit X) := by
  apply MatNNReal.hom_ext; intro x ⟨x', ⟨⟩⟩
  have hiff : (x' = x) ↔ (Equiv.prodPUnit X) (x', PUnit.unit) = x := Iff.rfl
  simp only [MatNNReal.rightUnitor_hom_val, MatNNReal.ofEquiv_val, hiff]; convert rfl

private lemma comonObj_tensor_comul_eq (X Y : FinStoch.{u}) :
    @ComonObj.comul FinStoch.{u} FinStoch.instCategory FinStoch.instMonoidalCategory (X ⊗ Y)
        (CopyDiscardCategory.comonObj (X ⊗ Y)) =
      Δ[X ⊗ Y] := by
  rw [CopyDiscardCategory.copy_tensor, Comon.tensorObj_comul]

end StructuralHelpers

section Disintegration

/-- Discarding is natural in `FinStoch` because the tensor unit is terminal. -/
theorem discarding_final {A B : FinStoch.{u}} (f : A ⟶ B) : f ≫ ε[B] = ε[A] :=
  MarkovCategory.discard_natural f

/-- Any disintegration `ω = a ≫ Δ[A] ≫ (𝟙 A ⊗ₘ b)` forces `a` to be the `A`-marginal of `ω`
by discarding naturality and the copy-discard counit law. -/
theorem disint_stoch_marginal {A B : FinStoch.{u}} {ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B}
    {a : 𝟙_ FinStoch.{u} ⟶ A} {b : A ⟶ B} (h : ω = a ≫ Δ[A] ≫ (𝟙 A ⊗ₘ b)) :
    a = ω ≫ (𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom ∧ a = FinStoch.marginalFst ω := by
  have h1 : ω ≫ (𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom = a := by
    calc ω ≫ (𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom
      _ = (a ≫ Δ[A] ≫ (𝟙 A ⊗ₘ b)) ≫ (𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom := by rw [h]
      _ = a ≫ Δ[A] ≫ ((𝟙 A ⊗ₘ b) ≫ (𝟙 A ⊗ₘ ε[B])) ≫ (ρ_ A).hom := by
        simp only [Category.assoc]
      _ = a ≫ Δ[A] ≫ (𝟙 A ⊗ₘ (b ≫ ε[B])) ≫ (ρ_ A).hom := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      _ = a ≫ Δ[A] ≫ (𝟙 A ⊗ₘ ε[A]) ≫ (ρ_ A).hom := by rw [discarding_final b]
      _ = a ≫ (Δ[A] ≫ A ◁ ε[A]) ≫ (ρ_ A).hom := by
        rw [id_tensorHom, Category.assoc]
      _ = a ≫ (ρ_ A).inv ≫ (ρ_ A).hom := by rw [ComonObj.comul_counit]
      _ = a := by simp
  exact ⟨h1.symm, h1.symm.trans (FinStoch.marginalFst_def ω).symm⟩

/-- Every full-support bipartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B` admits a unique
disintegration `ω = p.1 ≫ Δ[A] ≫ (𝟙 A ⊗ₘ p.2)`. -/
theorem disint_stoch_existsUnique {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B)
    (hω : FinStoch.FullSupport ω) :
    ∃! p : (𝟙_ FinStoch.{u} ⟶ A) × (A ⟶ B), ω = p.1 ≫ Δ[A] ≫ (𝟙 A ⊗ₘ p.2) :=
  FinStoch.disintegrate_existsUnique ω hω

/-- Explicit identification of the components in a bipartite disintegration of a full-support
state. -/
theorem disint_stoch_components {A B : FinStoch.{u}} {ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B}
    (hω : FinStoch.FullSupport ω) {a : 𝟙_ FinStoch.{u} ⟶ A} {b : A ⟶ B}
    (h : ω = a ≫ Δ[A] ≫ (𝟙 A ⊗ₘ b)) :
    a = FinStoch.marginalFst ω ∧ b = FinStoch.disintChannel ω hω :=
  FinStoch.disintegrate_unique hω h

end Disintegration

section CompactClosedAndStoch

/-- Left yanking identity for the self-dual compact closed structure on `MatNNReal`. -/
theorem matNNReal_yank_left (A : MatNNReal.{u}) :
    (λ_ A).inv ≫ (MatNNReal.cup A ▷ A) ≫ (α_ A A A).hom ≫
      (A ◁ MatNNReal.cap A) ≫ (ρ_ A).hom = 𝟙 A := by
  have hcup : (η_ A A : 𝟙_ MatNNReal.{u} ⟶ A ⊗ A) = MatNNReal.cup A := rfl
  have hcap : (ε_ A A : A ⊗ A ⟶ 𝟙_ MatNNReal.{u}) = MatNNReal.cap A := rfl
  have h := ExactPairing.evaluation_coevaluation A A
  rw [hcup, hcap] at h
  calc (λ_ A).inv ≫ (MatNNReal.cup A ▷ A) ≫ (α_ A A A).hom ≫
        (A ◁ MatNNReal.cap A) ≫ (ρ_ A).hom
    _ = (λ_ A).inv ≫ ((MatNNReal.cup A ▷ A) ≫ (α_ A A A).hom ≫
          (A ◁ MatNNReal.cap A)) ≫ (ρ_ A).hom := by simp only [Category.assoc]
    _ = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by rw [h]
    _ = 𝟙 A := by simp

/-- Right yanking identity for the self-dual compact closed structure on `MatNNReal`. -/
theorem matNNReal_yank_right (A : MatNNReal.{u}) :
    (ρ_ A).inv ≫ (A ◁ MatNNReal.cup A) ≫ (α_ A A A).inv ≫
      (MatNNReal.cap A ▷ A) ≫ (λ_ A).hom = 𝟙 A := by
  have hcup : (η_ A A : 𝟙_ MatNNReal.{u} ⟶ A ⊗ A) = MatNNReal.cup A := rfl
  have hcap : (ε_ A A : A ⊗ A ⟶ 𝟙_ MatNNReal.{u}) = MatNNReal.cap A := rfl
  have h := ExactPairing.coevaluation_evaluation A A
  rw [hcup, hcap] at h
  calc (ρ_ A).inv ≫ (A ◁ MatNNReal.cup A) ≫ (α_ A A A).inv ≫
        (MatNNReal.cap A ▷ A) ≫ (λ_ A).hom
    _ = (ρ_ A).inv ≫ ((A ◁ MatNNReal.cup A) ≫ (α_ A A A).inv ≫
          (MatNNReal.cap A ▷ A)) ≫ (λ_ A).hom := by simp only [Category.assoc]
    _ = (ρ_ A).inv ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (λ_ A).hom := by rw [h]
    _ = 𝟙 A := by simp

/-- A morphism in `MatNNReal` between `FinStoch` objects lies in the image of `FinStoch` if
and only if it commutes with the discard morphisms. -/
theorem stoch_iff_discard_preserving {A B : FinStoch.{u}}
    (f : FinStoch.toMatNNReal.obj A ⟶ FinStoch.toMatNNReal.obj B) :
    (∃ g : A ⟶ B, FinStoch.toMatNNReal.map g = f) ↔
      f ≫ ε[FinStoch.toMatNNReal.obj B] = ε[FinStoch.toMatNNReal.obj A] :=
  FinStoch.isStochastic_iff_comp_discard f

/-- A morphism in `MatNNReal` has unit column sums if and only if it commutes with discard
morphisms. -/
theorem stoch_colSum_iff_discard_preserving {A B : MatNNReal.{u}} (f : A ⟶ B) :
    (∀ a : A, ∑ b : B, f.val b a = 1) ↔ f ≫ ε[B] = ε[A] :=
  FinStoch.colSum_eq_one_iff_comp_discard f

end CompactClosedAndStoch

section TwoCombs

/-- Categorical witness characterization of a `2`-comb in `FinStoch`. -/
theorem isTwoComb_iff_witness {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f ↔
      ∃ f' : A₁ ⟶ B₁, f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom = (f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom :=
  CopyDiscardCategory.isTwoComb_iff f

/-- Entrywise characterization of a `2`-comb in `FinStoch`: the `B₁`-marginal does not depend
on `A₂`. -/
theorem isTwoComb_iff_entry {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f ↔
      ∃ f' : A₁ ⟶ B₁, ∀ (b₁ : B₁) (a₁ : A₁) (a₂ : A₂),
        ∑ b₂ : B₂, f.toMat.val (b₁, b₂) (a₁, a₂) = f'.toMat.val b₁ a₁ :=
  FinStoch.isTwoComb_iff f

/-- Diagrammatic channel-flip calculation in `MatNNReal`: discarding `B₂` after plugging `g` into
a `2`-comb `f` with witness `f'` pulls discarding through `f` and `g` to `ε[A₁]`. -/
theorem plugComb_discard_witness {A₁ A₂ B₁ B₂ : FinStoch.{u}}
    {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂} {f' : A₁ ⟶ B₁}
    (hf' : f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom = (f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom)
    (g : B₁ ⟶ A₂) :
    MatNNReal.plugComb f.toMat g.toMat ≫ ε[B₂.toMatNNRealObj] =
      f'.toMat ≫ ε[B₁.toMatNNRealObj] ∧
      f'.toMat ≫ ε[B₁.toMatNNRealObj] = f'.toMat ≫ g.toMat ≫ ε[A₂.toMatNNRealObj] ∧
      f'.toMat ≫ ε[B₁.toMatNNRealObj] = ε[A₁.toMatNNRealObj] := by
  have hg : g.toMat ≫ ε[A₂.toMatNNRealObj] = ε[B₁.toMatNNRealObj] :=
    (stoch_colSum_iff_discard_preserving g.toMat).mp g.colSum_eq_one
  have hf'_disc : f'.toMat ≫ ε[B₁.toMatNNRealObj] = ε[A₁.toMatNNRealObj] :=
    (stoch_colSum_iff_discard_preserving f'.toMat).mp f'.colSum_eq_one
  have hplug : MatNNReal.plugComb f.toMat g.toMat ≫ ε[B₂.toMatNNRealObj] =
      f'.toMat ≫ ε[B₁.toMatNNRealObj] :=
    MatNNReal.plugComb_discard_of_isTwoComb (congrArg FinStoch.Hom.toMat hf') hg
  refine ⟨hplug, ?_, hf'_disc⟩
  rw [hg]

/-- Plugging a `FinStoch` channel `g : B₁ ⟶ A₂` into a `2`-comb `f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂`
yields a stochastic matrix in `FinStoch`. -/
theorem plugComb_mem_finStoch {A₁ A₂ B₁ B₂ : FinStoch.{u}}
    {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂} (hf : IsTwoComb f) (g : B₁ ⟶ A₂) :
    ∃ h : A₁ ⟶ B₂, FinStoch.toMatNNReal.map h = MatNNReal.plugComb f.toMat g.toMat := by
  rcases (isTwoComb_iff_witness f).mp hf with ⟨f', hf'⟩
  rcases plugComb_discard_witness hf' g with ⟨h1, _, h3⟩
  exact (stoch_iff_discard_preserving (MatNNReal.plugComb f.toMat g.toMat)).mpr (h1.trans h3)

/-- Second-order plugging of a morphism `g : B₁ ⟶ A₂` into a `2`-comb
`f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂` in `FinStoch`. -/
@[expose] def plugStochComb {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) : A₁ ⟶ B₂ :=
  FinStoch.combPlug hf g

/-- Unfolding formula for `plugStochComb`. -/
lemma plugStochComb_def {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) :
    plugStochComb hf g = FinStoch.combPlug hf g :=
  rfl

/-- Underlying `MatNNReal` matrix of `plugStochComb`. -/
@[simp]
lemma plugStochComb_toMat {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) :
    (plugStochComb hf g).toMat = MatNNReal.plugComb f.toMat g.toMat :=
  rfl

/-- Explicit entrywise summation formula for `plugStochComb`. -/
theorem plugStochComb_val {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) (b₂ : B₂) (a₁ : A₁) :
    (plugStochComb hf g).toMat.val b₂ a₁ =
      ∑ b₁ : B₁, ∑ a₂ : A₂, f.toMat.val (b₁, b₂) (a₁, a₂) * g.toMat.val a₂ b₁ :=
  FinStoch.combPlug_val hf g b₂ a₁

/-- Plugging a channel into a `2`-comb preserves discarding in `FinStoch`. -/
theorem plugStochComb_discard {A₁ A₂ B₁ B₂ : FinStoch.{u}}
    {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂} (hf : IsTwoComb f) (g : B₁ ⟶ A₂) :
    plugStochComb hf g ≫ ε[B₂] = ε[A₁] :=
  discarding_final (plugStochComb hf g)

/-- Plugging into a tensor-product comb `f₁ ⊗ₘ f₂` yields sequential composition `f₁ ≫ g ≫ f₂`. -/
theorem plugStochComb_tensor {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f₁ : A₁ ⟶ B₁)
    (f₂ : A₂ ⟶ B₂) (g : B₁ ⟶ A₂) :
    plugStochComb (isTwoComb_of_tensor f₁ (discarding_final f₂)) g = f₁ ≫ g ≫ f₂ :=
  FinStoch.combPlug_tensor f₁ f₂ g

end TwoCombs

section CombComposition

/-- A morphism `f : B ⟶ A ⊗ C` in `FinStoch` is a `2`-comb (with trivial first input) when
`(λ_ B).hom ≫ f : 𝟙_ FinStoch ⊗ B ⟶ A ⊗ C` is a `2`-comb. -/
@[expose] def IsCombTwo {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) : Prop :=
  CopyDiscardCategory.IsTwoComb ((λ_ B).hom ≫ f)

/-- Unfolding formula for `IsCombTwo`. -/
lemma isCombTwo_def {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) :
    IsCombTwo f = CopyDiscardCategory.IsTwoComb ((λ_ B).hom ≫ f) :=
  rfl

/-- Equivalence between `IsCombTwo f` and `IsTwoComb ((λ_ B).hom ≫ f)`. -/
lemma isCombTwo_iff_twoComb {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) :
    IsCombTwo f ↔ CopyDiscardCategory.IsTwoComb ((λ_ B).hom ≫ f) :=
  Iff.rfl

private lemma leftUnitor_comp_val {B X : FinStoch.{u}} (f : B ⟶ X) (x : X)
    (u : ↥(𝟙_ FinStoch.{u})) (b : B) :
    ((λ_ B).hom ≫ f).toMat.val x (u, b) = f.toMat.val x b := by
  rw [FinStoch.comp_toMat, FinStoch.leftUnitor_hom_toMat, leftUnitor_hom_eq_ofEquiv,
    MatNNReal.ofEquiv_comp_val]
  rfl

private lemma leftUnitor_inv_comp_val {B X : FinStoch.{u}} (f : 𝟙_ FinStoch.{u} ⊗ B ⟶ X)
    (x : X) (b : B) :
    ((λ_ B).inv ≫ f).toMat.val x b = f.toMat.val x (PUnit.unit, b) := by
  rw [FinStoch.comp_toMat, FinStoch.leftUnitor_inv_toMat, leftUnitor_inv_eq_ofEquiv,
    MatNNReal.ofEquiv_comp_val]
  rfl

private lemma leftUnitor_inv_tensor_counit_rightUnitor {A B : FinStoch.{u}}
    (q : 𝟙_ FinStoch.{u} ⟶ A) :
    (λ_ B).inv ≫ (q ⊗ₘ ε[B]) ≫ (ρ_ A).hom = ε[B] ≫ q := by
  apply FinStoch.hom_ext; intro a b
  have hl : (((λ_ B).inv ≫ (q ⊗ₘ ε[B])) ≫ (ρ_ A).hom).toMat.val a b =
      q.toMat.val a PUnit.unit := by
    rw [FinStoch.comp_toMat, FinStoch.rightUnitor_hom_toMat, rightUnitor_hom_eq_ofEquiv,
      MatNNReal.comp_ofEquiv_val, leftUnitor_inv_comp_val, FinStoch.tensorHom_toMat,
      MatNNReal.tensorHom_val, FinStoch.counit_toMat, MatNNReal.counit_val, mul_one]
    rfl
  have hr : (ε[B] ≫ q).toMat.val a b = q.toMat.val a PUnit.unit := by
    rw [FinStoch.comp_toMat, MatNNReal.comp_val, FinStoch.counit_toMat]
    change ∑ u : ↥(𝟙_ MatNNReal.{u}), q.toMat.val a u * ε[B.toMatNNRealObj].val u b = _
    rw [MatNNReal.sum_punit, MatNNReal.counit_val, mul_one]
  rw [← Category.assoc ((λ_ B).inv), hl, hr]

/-- Diagrammatic witness characterization of `IsCombTwo`: discarding `C` from `f : B ⟶ A ⊗ C`
factors through `ε[B] ≫ f'` for some state `f' : 𝟙_ FinStoch ⟶ A`. -/
theorem isCombTwo_iff_diagram {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) :
    IsCombTwo f ↔
      ∃ f' : 𝟙_ FinStoch.{u} ⟶ A, f ≫ (𝟙 A ⊗ₘ ε[C]) ≫ (ρ_ A).hom = ε[B] ≫ f' := by
  rw [isCombTwo_iff_twoComb, CopyDiscardCategory.isTwoComb_iff]
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨f', ?_⟩
    have hcomp := congrArg ((λ_ B).inv ≫ ·) hf'
    have hlhs : (λ_ B).inv ≫ ((λ_ B).hom ≫ f) ≫ (𝟙 A ⊗ₘ ε[C]) ≫ (ρ_ A).hom =
        f ≫ (𝟙 A ⊗ₘ ε[C]) ≫ (ρ_ A).hom := by simp
    rwa [hlhs, leftUnitor_inv_tensor_counit_rightUnitor] at hcomp
  · rintro ⟨f', hf'⟩
    refine ⟨f', ?_⟩
    have hcomp := congrArg ((λ_ B).hom ≫ ·) hf'
    have hrhs : (λ_ B).hom ≫ ε[B] ≫ f' = (f' ⊗ₘ ε[B]) ≫ (ρ_ A).hom := by
      rw [← leftUnitor_inv_tensor_counit_rightUnitor f', Iso.hom_inv_id_assoc]
    simpa only [Category.assoc, hrhs] using hcomp

/-- Entrywise characterization of `IsCombTwo` for `f : B ⟶ A ⊗ C`: the `A`-marginal
`∑ c, f.toMat.val (a, c) b` is independent of `b : B`. -/
@[simp, grind =]
theorem isCombTwo_iff {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) :
    IsCombTwo f ↔
      ∃ f' : 𝟙_ FinStoch.{u} ⟶ A, ∀ (a : A) (b : B),
        ∑ c : C, f.toMat.val (a, c) b = f'.toMat.val a PUnit.unit := by
  rw [isCombTwo_iff_twoComb, FinStoch.isTwoComb_iff]
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨f', fun a b ↦ ?_⟩
    have h := hf' a PUnit.unit b
    simpa only [leftUnitor_comp_val] using h
  · rintro ⟨f', hf'⟩
    refine ⟨f', fun a u b ↦ ?_⟩
    obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
    simpa only [leftUnitor_comp_val] using hf' a b

/-- Compose a `2`-comb `f : B ⟶ A ⊗ C` with a channel `g : A ⟶ B` to form a tripartite state
`𝟙_ FinStoch ⟶ A ⊗ B ⊗ C`. -/
@[expose] def combComposeB {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) (hf : IsCombTwo f)
    (g : A ⟶ B) : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C :=
  FinStoch.combCompose ((λ_ B).hom ≫ f) hf g

/-- Unfolding formula for `combComposeB`. -/
lemma combComposeB_def {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) (hf : IsCombTwo f) (g : A ⟶ B) :
    combComposeB f hf g = FinStoch.combCompose ((λ_ B).hom ≫ f) hf g :=
  rfl

/-- Explicit entrywise formula for `combComposeB`. -/
@[simp]
theorem combComposeB_val {A B C : FinStoch.{u}} (f : B ⟶ A ⊗ C) (hf : IsCombTwo f)
    (g : A ⟶ B) (a : A) (b : B) (c : C) (u : ↥(𝟙_ FinStoch.{u})) :
    (combComposeB f hf g).toMat.val (a, (b, c)) u =
      f.toMat.val (a, c) b * g.toMat.val b a := by
  have h := FinStoch.combCompose_val ((λ_ B).hom ≫ f) hf g a b c u
  rw [leftUnitor_comp_val] at h
  exact h

/-- Compact-closed string-diagram formula for `combComposeB` in `MatNNReal` with `cup B` at the
bottom and `cap B` at the top. -/
theorem combComposeB_eq_compactClosed {A B C : FinStoch.{u}}
    (f : B ⟶ A ⊗ C) (hf : IsCombTwo f) (g : A ⟶ B) :
    let A' := A.toMatNNRealObj
    let B' := B.toMatNNRealObj
    let C' := C.toMatNNRealObj
    let rewire : (((A' ⊗ B') ⊗ C') ⊗ B') ⊗ B' ⟶ (A' ⊗ B' ⊗ C') ⊗ (B' ⊗ B') :=
      (α_ (A' ⊗ B') C' B').hom ▷ B' ≫ ((A' ⊗ B') ◁ (β_ C' B').hom) ▷ B' ≫
        (α_ A' B' (B' ⊗ C')).hom ▷ B' ≫ (A' ◁ (β_ B' (B' ⊗ C')).hom) ▷ B' ≫
        (α_ A' (B' ⊗ C') B').inv ▷ B' ≫ (α_ (A' ⊗ B' ⊗ C') B' B').hom
    (combComposeB f hf g).toMat =
      MatNNReal.cup B' ≫ Δ[B'] ▷ B' ≫ (f.toMat ▷ B') ▷ B' ≫
        ((Δ[A'] ▷ C') ▷ B') ▷ B' ≫ (((A' ◁ g.toMat) ▷ C') ▷ B') ▷ B' ≫ rewire ≫
        (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom := by
  have h := FinStoch.combCompose_eq_compactClosed ((λ_ B).hom ≫ f) hf g
  have hunit : (λ_ B.toMatNNRealObj).inv ≫ ((λ_ B).hom ≫ f).toMat = f.toMat := by
    rw [FinStoch.comp_toMat, FinStoch.leftUnitor_hom_toMat, Iso.inv_hom_id_assoc]
  simpa only [combComposeB_def, hunit] using h

/-- Compact-closed string-diagram wiring of `combComposeB` in `MatNNReal` matching the `cap`-right,
`cup`-down geometry of the comb factorisation proof. -/
theorem combComposeB_eq_combPf_compactClosed {A B C : FinStoch.{u}}
    (f : B ⟶ A ⊗ C) (hf : IsCombTwo f) (g : A ⟶ B) :
    let A' := A.toMatNNRealObj
    let B' := B.toMatNNRealObj
    let C' := C.toMatNNRealObj
    let rewire : ((A' ⊗ (B' ⊗ B')) ⊗ C') ⊗ B' ⟶ (A' ⊗ B' ⊗ C') ⊗ (B' ⊗ B') :=
      (α_ A' (B' ⊗ B') C').hom ▷ B' ≫ (A' ◁ (α_ B' B' C').hom) ▷ B' ≫
        (A' ◁ (B' ◁ (β_ B' C').hom)) ▷ B' ≫ (A' ◁ (α_ B' C' B').inv) ▷ B' ≫
        (α_ A' (B' ⊗ C') B').inv ▷ B' ≫ (α_ (A' ⊗ B' ⊗ C') B' B').hom
    (combComposeB f hf g).toMat =
      MatNNReal.cup B' ≫ f.toMat ▷ B' ≫ (Δ[A'] ▷ C') ▷ B' ≫
        ((A' ◁ g.toMat) ▷ C') ▷ B' ≫ ((A' ◁ Δ[B']) ▷ C') ▷ B' ≫ rewire ≫
        (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom := by
  intro A' B' C' rewire
  let e : ↥(((A' ⊗ (B' ⊗ B')) ⊗ C') ⊗ B') ≃ ↥((A' ⊗ B' ⊗ C') ⊗ (B' ⊗ B')) :=
    { toFun := fun p ↦ ((p.1.1.1, (p.1.1.2.1, p.1.2)), (p.1.1.2.2, p.2))
      invFun := fun q ↦ (((q.1.1, (q.1.2.1, q.2.1)), q.1.2.2), q.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrewire : rewire = MatNNReal.ofEquiv e := by
    dsimp only [rewire]
    rw [associator_hom_eq_ofEquiv, associator_hom_eq_ofEquiv, braiding_hom_eq_ofEquiv,
      associator_inv_eq_ofEquiv, associator_inv_eq_ofEquiv, associator_hom_eq_ofEquiv]
    rw [MatNNReal.whiskerLeft_ofEquiv, MatNNReal.whiskerLeft_ofEquiv,
      MatNNReal.whiskerLeft_ofEquiv, MatNNReal.whiskerLeft_ofEquiv,
      MatNNReal.whiskerRight_ofEquiv, MatNNReal.whiskerRight_ofEquiv,
      MatNNReal.whiskerRight_ofEquiv, MatNNReal.whiskerRight_ofEquiv,
      MatNNReal.whiskerRight_ofEquiv, MatNNReal.ofEquiv_trans, MatNNReal.ofEquiv_trans,
      MatNNReal.ofEquiv_trans, MatNNReal.ofEquiv_trans, MatNNReal.ofEquiv_trans]
    exact congrArg MatNNReal.ofEquiv (by ext p; rfl)
  have htop : ∀ (p : ↥(((A' ⊗ (B' ⊗ B')) ⊗ C') ⊗ B')) (a : A') (b : B') (c : C'),
      (rewire ≫ (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom).val
        (a, (b, c)) p =
        if p.1.1.1 = a ∧ p.1.1.2.1 = b ∧ p.1.2 = c ∧ p.1.1.2.2 = p.2 then 1 else 0 := by
    intro ⟨⟨⟨a', ⟨b₁', b₂'⟩⟩, c'⟩, b₃'⟩ a b c
    rw [hrewire, MatNNReal.ofEquiv_comp_val, rightUnitor_hom_eq_ofEquiv,
      MatNNReal.comp_ofEquiv_val, MatNNReal.whiskerLeft_val, MatNNReal.cap_val]
    simp only [e, Equiv.coe_fn_mk]
    change (if (a, (b, c)) = (a', (b₁', c')) then
        (if b₂' = b₃' then (1 : ℝ≥0) else 0) else 0) = _
    by_cases h1 : (a, (b, c)) = (a', (b₁', c'))
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      by_cases hb' : b₂' = b₃' <;> simp [hb']
    · have hne : ¬(a' = a ∧ b₁' = b ∧ c' = c ∧ b₂' = b₃') := by
        rintro ⟨rfl, rfl, rfl, _⟩; exact h1 rfl
      simp [h1, hne]
  let stem : B' ⟶ (A' ⊗ (B' ⊗ B')) ⊗ C' :=
    f.toMat ≫ (Δ[A'] ▷ C') ≫ ((A' ◁ g.toMat) ▷ C') ≫ ((A' ◁ Δ[B']) ▷ C')
  have hstem : ∀ (a : A') (b₁ b₂ : B') (c : C') (b₀ : B'),
      stem.val ((a, (b₁, b₂)), c) b₀ =
        if b₁ = b₂ then f.toMat.val (a, c) b₀ * g.toMat.val b₁ a else 0 := by
    intro a b₁ b₂ c b₀
    have hg1 : ∀ a₀ : A', (g.toMat ≫ Δ[B']).val (b₁, b₂) a₀ =
        if b₁ = b₂ then g.toMat.val b₁ a₀ else 0 := fun a₀ ↦ by
      rw [MatNNReal.comp_val]; simp only [MatNNReal.comul_val]
      by_cases hb : b₁ = b₂
      · subst hb; simp [eq_comm]
      · simp [hb]
    have hgcopy : ∀ a₀ : A', (Δ[A'] ≫ A' ◁ (g.toMat ≫ Δ[B'])).val (a, (b₁, b₂)) a₀ =
        if a = a₀ ∧ b₁ = b₂ then g.toMat.val b₁ a else 0 := fun a₀ ↦ by
      rw [MatNNReal.comp_val, MatNNReal.sum_tensor]
      simp_rw [MatNNReal.whiskerLeft_val, MatNNReal.comul_val, hg1]
      by_cases hb : b₁ = b₂ <;> by_cases ha : a = a₀
      · subst hb ha; simp [ite_and]
      · subst hb; simp [ha]
      · simp [hb]
      · simp [hb]
    have hcomb : stem = f.toMat ≫ ((Δ[A'] ≫ A' ◁ (g.toMat ≫ Δ[B'])) ▷ C') := by
      simp only [stem, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    rw [hcomb, MatNNReal.comp_val]
    change ∑ j : ↥(A' ⊗ C'),
      ((Δ[A'] ≫ A' ◁ (g.toMat ≫ Δ[B'])) ▷ C').val ((a, (b₁, b₂)), c) j * f.toMat.val j b₀ = _
    rw [MatNNReal.sum_tensor]
    simp_rw [MatNNReal.whiskerRight_val, hgcopy]
    by_cases hb : b₁ = b₂
    · subst hb; simp [mul_ite, mul_comm]
    · simp [hb]
  have hbot : ∀ p : ↥(((A' ⊗ (B' ⊗ B')) ⊗ C') ⊗ B'),
      (MatNNReal.cup B' ≫ stem ▷ B').val p PUnit.unit =
        if p.1.1.2.1 = p.1.1.2.2 then
          f.toMat.val (p.1.1.1, p.1.2) p.2 * g.toMat.val p.1.1.2.1 p.1.1.1
        else 0 := by
    intro ⟨⟨⟨a, ⟨b₁, b₂⟩⟩, c⟩, b₃⟩
    rw [MatNNReal.comp_val, MatNNReal.sum_tensor]
    simp only [MatNNReal.whiskerRight_val, MatNNReal.cup_val, hstem]
    simp [mul_ite]
  have hsplit : MatNNReal.cup B' ≫ f.toMat ▷ B' ≫ (Δ[A'] ▷ C') ▷ B' ≫
        ((A' ◁ g.toMat) ▷ C') ▷ B' ≫ ((A' ◁ Δ[B']) ▷ C') ▷ B' ≫ rewire ≫
        (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom =
      (MatNNReal.cup B' ≫ stem ▷ B') ≫
        (rewire ≫ (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom) := by
    simp only [stem, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [hsplit]
  apply MatNNReal.hom_ext; intro ⟨a, ⟨b, c⟩⟩ ⟨⟩
  rw [combComposeB_val, MatNNReal.comp_val]
  simp_rw [htop _ a b c, hbot, MatNNReal.sum_tensor]
  simp [ite_and, ite_mul, mul_ite, eq_comm]

end CombComposition

section CombDisintegrationAndExtraction

private lemma assocInv_val {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (a : A) (b : B) (c : C) (u : ↥(𝟙_ FinStoch.{u})) :
    (ω ≫ (α_ A B C).inv).toMat.val ((a, b), c) u = ω.toMat.val (a, (b, c)) u := by
  rw [FinStoch.comp_toMat, FinStoch.associator_inv_toMat, associator_inv_eq_ofEquiv,
    MatNNReal.comp_ofEquiv_val]
  rfl

private lemma fullSupport_assocInv {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    FinStoch.FullSupport (ω ≫ (α_ A B C).inv) := by
  intro ⟨⟨a, b⟩, c⟩ u
  rw [assocInv_val]
  exact hω (a, (b, c)) u

private lemma marginalFst_assocInv {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) :
    FinStoch.marginalFst (ω ≫ (α_ A B C).inv) = FinStoch.combMarginalAB ω := by
  apply FinStoch.hom_ext; intro ⟨a, b⟩ u
  rw [FinStoch.marginalFst_val, FinStoch.combMarginalAB_val]
  exact Finset.sum_congr rfl fun c _ ↦ assocInv_val ω a b c u

/-- Conditional channel `A ⊗ B ⟶ C` obtained in the first step of double disintegration of a
full-support tripartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C`. -/
noncomputable def doubleDisintChanC {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) : A ⊗ B ⟶ C :=
  FinStoch.disintChannel (ω ≫ (α_ A B C).inv) (fullSupport_assocInv ω hω)

/-- Entrywise formula for `doubleDisintChanC`. -/
theorem doubleDisintChanC_val {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω)
    (a : A) (b : B) (c : C) :
    (doubleDisintChanC ω hω).toMat.val c (a, b) =
      ω.toMat.val (a, (b, c)) PUnit.unit /
        (FinStoch.combMarginalAB ω).toMat.val (a, b) PUnit.unit := by
  rw [doubleDisintChanC, FinStoch.disintChannel_val, assocInv_val, marginalFst_assocInv]

/-- The second-component channel `A ⟶ B` in comb disintegration of a full-support state. -/
noncomputable def combDisintSndB {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) : A ⟶ B :=
  FinStoch.combDisintSnd ω hω

/-- The first-component `2`-comb `B ⟶ A ⊗ C` in comb disintegration of a full-support state. -/
noncomputable def combDisintFstB {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) : B ⟶ A ⊗ C :=
  (λ_ B).inv ≫ FinStoch.combDisintFst ω hω

/-- Entrywise formula for `combDisintSndB`. -/
theorem combDisintSndB_val {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) (b : B) (a : A) :
    (combDisintSndB ω hω).toMat.val b a =
      (FinStoch.combMarginalAB ω).toMat.val (a, b) PUnit.unit /
        (FinStoch.marginalFst ω).toMat.val a PUnit.unit :=
  FinStoch.combDisintSnd_val ω hω b a

/-- Full-support property of `combDisintSndB`. -/
theorem combDisintSndB_fullSupport {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    FinStoch.FullSupport (combDisintSndB ω hω) :=
  FinStoch.combDisintSnd_fullSupport ω hω

/-- Entrywise formula for `combDisintFstB`. -/
theorem combDisintFstB_val {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω)
    (a : A) (c : C) (b : B) :
    (combDisintFstB ω hω).toMat.val (a, c) b =
      ω.toMat.val (a, (b, c)) PUnit.unit / (combDisintSndB ω hω).toMat.val b a := by
  rw [combDisintFstB, leftUnitor_inv_comp_val, FinStoch.combDisintFst_val]
  rfl

/-- Full-support property of `combDisintFstB`. -/
theorem combDisintFstB_fullSupport {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    FinStoch.FullSupport (combDisintFstB ω hω) := by
  intro ⟨a, c⟩ b; rw [combDisintFstB_val]
  exact div_ne_zero (hω (a, (b, c)) PUnit.unit) (combDisintSndB_fullSupport ω hω b a)

/-- The extracted morphism `combDisintFstB ω hω` is a `2`-comb. -/
theorem combDisintFstB_isCombTwo {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    IsCombTwo (combDisintFstB ω hω) := by
  rw [isCombTwo_iff_twoComb, combDisintFstB]
  simpa only [Iso.hom_inv_id_assoc] using FinStoch.combDisintFst_isTwoComb ω hω

/-- Double disintegration of a full-support tripartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C` into
marginal `a : 𝟙_ FinStoch ⟶ A`, conditional `b : A ⟶ B`, and conditional `c : A ⊗ B ⟶ C`. -/
theorem doubleDisint_eq {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    ω = (FinStoch.marginalFst ω ≫ Δ[A] ≫ (𝟙 A ⊗ₘ combDisintSndB ω hω)) ≫
      Δ[A ⊗ B] ≫ (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom := by
  have h1 : ω ≫ (α_ A B C).inv =
      FinStoch.combMarginalAB ω ≫ Δ[A ⊗ B] ≫ (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) := by
    have hdis := FinStoch.disintegrate_eq (ω ≫ (α_ A B C).inv) (fullSupport_assocInv ω hω)
    rw [marginalFst_assocInv, comonObj_tensor_comul_eq A B] at hdis
    exact hdis
  have h2 : FinStoch.combMarginalAB ω =
      FinStoch.marginalFst ω ≫ Δ[A] ≫ (𝟙 A ⊗ₘ combDisintSndB ω hω) := by
    have hdis := FinStoch.disintegrate_eq (FinStoch.combMarginalAB ω)
      (FinStoch.combMarginalAB_fullSupport hω)
    have hchan : FinStoch.disintChannel (FinStoch.combMarginalAB ω)
        (FinStoch.combMarginalAB_fullSupport hω) = combDisintSndB ω hω := by
      apply FinStoch.hom_ext; intro b a
      rw [FinStoch.disintChannel_val, combDisintSndB_val, FinStoch.marginalFst_combMarginalAB]
    rwa [FinStoch.marginalFst_combMarginalAB, hchan] at hdis
  calc ω = (ω ≫ (α_ A B C).inv) ≫ (α_ A B C).hom := by simp
    _ = (FinStoch.combMarginalAB ω ≫ Δ[A ⊗ B] ≫
          (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω)) ≫ (α_ A B C).hom := by rw [h1]
    _ = (FinStoch.marginalFst ω ≫ Δ[A] ≫ (𝟙 A ⊗ₘ combDisintSndB ω hω)) ≫
          Δ[A ⊗ B] ≫ (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom := by
      rw [h2]; simp only [Category.assoc]

/-- Expanded copy-tensor form of double disintegration matching the explicit bipartite copy nodes
on `A` and `B`. -/
theorem doubleDisint_expanded {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    ω = FinStoch.marginalFst ω ≫ Δ[A] ≫
      (Δ[A] ⊗ₘ (combDisintSndB ω hω ≫ Δ[B])) ≫ tensorμ A A B B ≫
      (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom := by
  calc ω = (FinStoch.marginalFst ω ≫ Δ[A] ≫ (𝟙 A ⊗ₘ combDisintSndB ω hω)) ≫
        Δ[A ⊗ B] ≫ (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom :=
      doubleDisint_eq ω hω
    _ = FinStoch.marginalFst ω ≫ Δ[A] ≫
          ((𝟙 A ⊗ₘ combDisintSndB ω hω) ≫ (Δ[A] ⊗ₘ Δ[B])) ≫ tensorμ A A B B ≫
          (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom := by
      rw [Comon.tensorObj_comul]; simp only [Category.assoc]
    _ = FinStoch.marginalFst ω ≫ Δ[A] ≫
          (Δ[A] ⊗ₘ (combDisintSndB ω hω ≫ Δ[B])) ≫ tensorμ A A B B ≫
          (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]

/-- Explicit `comb-pf` construction of `combDisintFstB`: wiring the `A`-marginal into `Δ[A]`
and the conditional `doubleDisintChanC`. -/
theorem combDisintFstB_eq_fDef {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    combDisintFstB ω hω =
      (λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B) ≫ (Δ[A] ▷ B) ≫
        (α_ A A B).hom ≫ (A ◁ doubleDisintChanC ω hω) := by
  apply FinStoch.hom_ext; intro ⟨a, c⟩ b
  have hlhs : (combDisintFstB ω hω).toMat.val (a, c) b =
      (FinStoch.marginalFst ω).toMat.val a PUnit.unit *
        (doubleDisintChanC ω hω).toMat.val c (a, b) := by
    rw [combDisintFstB, leftUnitor_inv_comp_val,
      FinStoch.combDisintFst_eq_marginal_mul_disint ω hω a b c PUnit.unit, doubleDisintChanC_val]
  have hpart1 : ∀ (a₁ : A) (b₁ : B),
      ((λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B)).toMat.val (a₁, b₁) b =
        if b₁ = b then (FinStoch.marginalFst ω).toMat.val a₁ PUnit.unit else 0 := by
    intro a₁ b₁
    rw [leftUnitor_inv_comp_val, FinStoch.tensorHom_toMat, FinStoch.id_toMat,
      MatNNReal.tensorHom_val, MatNNReal.id_val]
    simp [eq_comm]
  have hpart2 : ∀ (a₁ a₂ : A) (b₁ : B),
      (((λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B)) ≫
          (Δ[A] ▷ B) ≫ (α_ A A B).hom).toMat.val (a₁, (a₂, b₁)) b =
        if a₁ = a₂ ∧ b₁ = b then (FinStoch.marginalFst ω).toMat.val a₁ PUnit.unit else 0 := by
    intro a₁ a₂ b₁
    rw [← Category.assoc, FinStoch.comp_toMat, FinStoch.associator_hom_toMat,
      associator_hom_eq_ofEquiv, MatNNReal.comp_ofEquiv_val, FinStoch.comp_toMat,
      MatNNReal.comp_val, FinStoch.whiskerRight_toMat, FinStoch.comul_toMat]
    change ∑ p : ↥(A.toMatNNRealObj ⊗ B.toMatNNRealObj),
      (Δ[A.toMatNNRealObj] ▷ B.toMatNNRealObj).val ((a₁, a₂), b₁) p *
        ((λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B)).toMat.val p b = _
    rw [MatNNReal.sum_tensor]
    simp_rw [MatNNReal.whiskerRight_val, MatNNReal.comul_val, hpart1]
    simp only [ite_and, ite_mul, mul_ite, mul_zero, one_mul, zero_mul]
    by_cases h1 : a₁ = a₂
    · subst h1
      by_cases h2 : b₁ = b <;> simp [h2]
    · by_cases h2 : b₁ = b <;> simp [h1, h2]
  have hrhs : ((λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B) ≫ (Δ[A] ▷ B) ≫
        (α_ A A B).hom ≫ (A ◁ doubleDisintChanC ω hω)).toMat.val (a, c) b =
      (FinStoch.marginalFst ω).toMat.val a PUnit.unit *
        (doubleDisintChanC ω hω).toMat.val c (a, b) := by
    have hreassoc : (λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B) ≫ (Δ[A] ▷ B) ≫
          (α_ A A B).hom ≫ (A ◁ doubleDisintChanC ω hω) =
        (((λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B)) ≫ (Δ[A] ▷ B) ≫ (α_ A A B).hom) ≫
          (A ◁ doubleDisintChanC ω hω) := by
      simp only [Category.assoc]
    rw [hreassoc, FinStoch.comp_toMat, MatNNReal.comp_val, FinStoch.whiskerLeft_toMat]
    change ∑ p : ↥(A.toMatNNRealObj ⊗ (A.toMatNNRealObj ⊗ B.toMatNNRealObj)),
      (A.toMatNNRealObj ◁ (doubleDisintChanC ω hω).toMat).val (a, c) p *
        (((λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B)) ≫
          (Δ[A] ▷ B) ≫ (α_ A A B).hom).toMat.val p b = _
    rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_tensor]
    simp_rw [MatNNReal.whiskerLeft_val, hpart2]
    simp [ite_and, ite_mul, mul_ite, mul_comm]
  exact hlhs.trans hrhs.symm

/-- Explicit identification of `combDisintSndB` with the conditional channel `A ⟶ B` of the
second disintegration step. -/
theorem combDisintSndB_eq_gDef {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    combDisintSndB ω hω =
      FinStoch.disintChannel (FinStoch.combMarginalAB ω)
        (FinStoch.combMarginalAB_fullSupport hω) := by
  apply FinStoch.hom_ext; intro b a
  rw [combDisintSndB_val, FinStoch.disintChannel_val, FinStoch.marginalFst_combMarginalAB]

/-- Recomposing the extracted comb `combDisintFstB ω hω` and channel `combDisintSndB ω hω`
reconstructs `ω`. -/
theorem combComposeB_combDisint {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    combComposeB (combDisintFstB ω hω) (combDisintFstB_isCombTwo ω hω)
      (combDisintSndB ω hω) = ω := by
  have h := FinStoch.combCompose_combDisint ω hω
  simpa only [combComposeB_def, combDisintFstB, combDisintSndB, Iso.hom_inv_id_assoc] using h

/-- String-diagram proof equality: the `comb-pf` compact-closed wiring applied to the
double-disintegration witnesses equals the expanded double-disintegration diagram and `ω.toMat`. -/
theorem combDisint_pf_wiring_eq {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    let fDef : B ⟶ A ⊗ C :=
      (λ_ B).inv ≫ (FinStoch.marginalFst ω ⊗ₘ 𝟙 B) ≫ (Δ[A] ▷ B) ≫
        (α_ A A B).hom ≫ (A ◁ doubleDisintChanC ω hω)
    let gDef : A ⟶ B :=
      FinStoch.disintChannel (FinStoch.combMarginalAB ω) (FinStoch.combMarginalAB_fullSupport hω)
    let A' := A.toMatNNRealObj
    let B' := B.toMatNNRealObj
    let C' := C.toMatNNRealObj
    let rewire : ((A' ⊗ (B' ⊗ B')) ⊗ C') ⊗ B' ⟶ (A' ⊗ B' ⊗ C') ⊗ (B' ⊗ B') :=
      (α_ A' (B' ⊗ B') C').hom ▷ B' ≫ (A' ◁ (α_ B' B' C').hom) ▷ B' ≫
        (A' ◁ (B' ◁ (β_ B' C').hom)) ▷ B' ≫ (A' ◁ (α_ B' C' B').inv) ▷ B' ≫
        (α_ A' (B' ⊗ C') B').inv ▷ B' ≫ (α_ (A' ⊗ B' ⊗ C') B' B').hom
    MatNNReal.cup B' ≫ fDef.toMat ▷ B' ≫ (Δ[A'] ▷ C') ▷ B' ≫
        ((A' ◁ gDef.toMat) ▷ C') ▷ B' ≫ ((A' ◁ Δ[B']) ▷ C') ▷ B' ≫ rewire ≫
        (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom =
      (FinStoch.marginalFst ω ≫ Δ[A] ≫ (Δ[A] ⊗ₘ (gDef ≫ Δ[B])) ≫ tensorμ A A B B ≫
        (𝟙 (A ⊗ B) ⊗ₘ doubleDisintChanC ω hω) ≫ (α_ A B C).hom).toMat := by
  intro fDef gDef A' B' C' rewire
  have hf : fDef = combDisintFstB ω hω := (combDisintFstB_eq_fDef ω hω).symm
  have hg : gDef = combDisintSndB ω hω := (combDisintSndB_eq_gDef ω hω).symm
  have h1 := combComposeB_eq_combPf_compactClosed (combDisintFstB ω hω)
    (combDisintFstB_isCombTwo ω hω) (combDisintSndB ω hω)
  rw [hf, hg, ← h1, combComposeB_combDisint ω hω, ← doubleDisint_expanded ω hω]

/-- Comb extraction theorem: every full-support tripartite state
`ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C` factors uniquely as `combComposeB f hf g` for a `2`-comb
`f : B ⟶ A ⊗ C` and a stochastic map `g : A ⟶ B`. -/
theorem thm_comb_unique_extraction {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    ∃! p : { f : B ⟶ A ⊗ C // IsCombTwo f } × (A ⟶ B),
      ω = combComposeB p.1.1 p.1.2 p.2 := by
  refine ⟨(⟨combDisintFstB ω hω, combDisintFstB_isCombTwo ω hω⟩, combDisintSndB ω hω),
    (combComposeB_combDisint ω hω).symm, ?_⟩
  rintro ⟨⟨f, hf⟩, g⟩ hfg
  obtain ⟨_, _, huniq⟩ := FinStoch.combDisintegrate_existsUnique ω hω
  have hfg' : ω = FinStoch.combCompose ((λ_ B).hom ≫ f) hf g := hfg
  have h₁ := huniq (⟨(λ_ B).hom ≫ f, hf⟩, g) hfg'
  have h₂ := huniq (⟨FinStoch.combDisintFst ω hω, FinStoch.combDisintFst_isTwoComb ω hω⟩,
    FinStoch.combDisintSnd ω hω) (FinStoch.combCompose_combDisint ω hω).symm
  have heq := h₁.trans h₂.symm
  obtain ⟨hf_eq, hg_eq⟩ := Prod.mk.inj heq
  have hf_val : (λ_ B).hom ≫ f = FinStoch.combDisintFst ω hω := congrArg Subtype.val hf_eq
  refine Prod.ext (Subtype.ext ?_) hg_eq
  calc f = (λ_ B).inv ≫ (λ_ B).hom ≫ f := by simp
    _ = combDisintFstB ω hω := by rw [hf_val]; rfl

end CombDisintegrationAndExtraction

section UnitSpecializations

/-- Specializing `thm_comb_unique_extraction` at `A = 𝟙_ FinStoch` recovers bipartite
disintegration of `ω ≫ (λ_ (B ⊗ C)).hom : 𝟙_ FinStoch ⟶ B ⊗ C`. -/
theorem thm_comb_unit_left {B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ 𝟙_ FinStoch.{u} ⊗ B ⊗ C) (hω : FinStoch.FullSupport ω) :
    let ω' : 𝟙_ FinStoch.{u} ⟶ B ⊗ C := ω ≫ (λ_ (B ⊗ C)).hom
    ∃ hω' : FinStoch.FullSupport ω',
      combDisintSndB ω hω = FinStoch.marginalFst ω' ∧
      combDisintFstB ω hω ≫ (λ_ C).hom = FinStoch.disintChannel ω' hω' ∧
      ω' = combDisintSndB ω hω ≫ Δ[B] ≫ (𝟙 B ⊗ₘ (combDisintFstB ω hω ≫ (λ_ C).hom)) := by
  intro ω'
  rcases FinStoch.combDisintegrate_unit_left ω hω with ⟨hω', hsnd, hfst⟩
  refine ⟨hω', hsnd, ?_, ?_⟩
  · simpa only [combDisintFstB, Category.assoc] using hfst
  · have hdis := FinStoch.disintegrate_eq ω' hω'
    have hsnd' : FinStoch.marginalFst ω' = combDisintSndB ω hω := hsnd.symm
    have hfst' : FinStoch.disintChannel ω' hω' = combDisintFstB ω hω ≫ (λ_ C).hom := by
      simpa only [combDisintFstB, Category.assoc] using hfst.symm
    rwa [hsnd', hfst'] at hdis

/-- Specializing `thm_comb_unique_extraction` at `C = 𝟙_ FinStoch` recovers bipartite
disintegration of `ω ≫ A ◁ (ρ_ B).hom : 𝟙_ FinStoch ⟶ A ⊗ B`, where `combDisintSndB` is the
conditional channel `A ⟶ B` and `combDisintFstB` discards `B` to emit the `A`-marginal. -/
theorem thm_comb_unit_right {A B : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ 𝟙_ FinStoch.{u}) (hω : FinStoch.FullSupport ω) :
    let ω' : 𝟙_ FinStoch.{u} ⟶ A ⊗ B := ω ≫ A ◁ (ρ_ B).hom
    ∃ hω' : FinStoch.FullSupport ω',
      combDisintSndB ω hω = FinStoch.disintChannel ω' hω' ∧
      combDisintFstB ω hω ≫ (ρ_ A).hom = ε[B] ≫ FinStoch.marginalFst ω' ∧
      ω' = (CDUCategory.uniform B ≫ combDisintFstB ω hω ≫ (ρ_ A).hom) ≫
        Δ[A] ≫ (𝟙 A ⊗ₘ combDisintSndB ω hω) := by
  intro ω'
  rcases FinStoch.combDisintegrate_unit_right ω hω with ⟨hω', hsnd, hfst⟩
  have hfst' : combDisintFstB ω hω ≫ (ρ_ A).hom = ε[B] ≫ FinStoch.marginalFst ω' := by
    have hcomp := congrArg ((λ_ B).inv ≫ ·) hfst
    have hlhs : (λ_ B).inv ≫ FinStoch.combDisintFst ω hω ≫ (ρ_ A).hom =
        combDisintFstB ω hω ≫ (ρ_ A).hom := by
      simp only [combDisintFstB, Category.assoc]
    rwa [hlhs, leftUnitor_inv_tensor_counit_rightUnitor] at hcomp
  refine ⟨hω', hsnd, hfst', ?_⟩
  rw [hfst', ← Category.assoc (CDUCategory.uniform B)]
  have hunif : CDUCategory.uniform B ≫ ε[B] = 𝟙 (𝟙_ FinStoch.{u}) := CDUCategory.uniform_discard B
  rw [hunif, Category.id_comp]
  have hsnd' : FinStoch.disintChannel ω' hω' = combDisintSndB ω hω := hsnd.symm
  have hdis := FinStoch.disintegrate_eq ω' hω'
  rwa [hsnd'] at hdis

end UnitSpecializations

end Papers.arxiv_1811_08338

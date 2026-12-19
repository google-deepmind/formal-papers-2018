module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Maschke
public import Papers.arxiv_1808_05060.ProjectiveReps

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Multiplicity

/-!
# Decomposition of projective representations, orthogonality, and cyclic groups

Appendix A of arXiv:1808.05060v3 recalls, with references to Cheng's character theory of
projective representations, the three structural facts about `β`-projective representations of a
finite group `G` over `ℂ` on which the computation of modular data rests. This module proves
them, together with the orthogonality relation for projective characters and the remark of
Section 3.1 on cyclic groups.

## Contents

* `projective_complete_reducibility`: Theorem A.3, every invariant subspace has an invariant
  complement.
* `exists_decomp_irreducible`, `decomp_irreducible_unique`: Theorem A.5, every `(V, ρ)` is a
  direct sum of irreducibles, uniquely up to reordering and linear equivalence.
* `projective_rep_determined_by_character`: Theorem A.6, `χ_ρ` determines `(V, ρ)`.
* `projectiveCharacter_first_orthogonality`, `projectiveCharacter_first_orthogonality_unitary`:
  for irreducible `ρ` and `ψ`, `∑_g β(g, g⁻¹)⁻¹ χ_ρ(g) χ_ψ(g⁻¹)` is `|G|` or `0` according to
  whether `ρ ≃ ψ`; for unitary `β` the summand is `χ_ρ(g) χ_ψ^*(g)`.
* `cyclic_irreducible_finrank_eq_one`, `cyclic_generator_pow_eq`,
  `cyclic_root_gives_irreducible`: for cyclic `G = ⟨a⟩` of order `n`, the irreducible
  `β`-projective representations are 1-dimensional and correspond to the solutions of
  `ρ(a)^n = ∏_{i < n} β(a, a^i)`.

## Proofs

Theorem A.3 is the twisted Maschke theorem of `PaperLib`. Existence in Theorem A.5 is an
induction on `dim V` that splits off an invariant subspace. Uniqueness is a multiplicity count:
for an irreducible `τ`, Schur's lemma gives `dim Hom_G(τ, ⨁ W_i) = #{i | τ ≃ W_i}`, and the left
side does not depend on the decomposition. Theorem A.6 and the orthogonality relation are
transported from the ordinary character theory of the finite group `G_β` along the map
`f(ρ)(z, g) = z c(g) ρ(g)` of Theorem 3.1 (`liftToRescaledExtension`), whose character is
`χ_{f(ρ)}(z, g) = z c(g) χ_ρ(g)`.
-/

public section

namespace Papers.arxiv_1808_05060

open TauCeti

section AppendixA

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {G : Type} [Group G]

/-! ### Theorem A.3: complete reducibility -/

/-- **Theorem A.3** (Maschke's theorem for `β`-projective representations): let `(V, ρ)` be a
`β`-projective representation of a finite group `G` and `W ⊂ V` a `G`-invariant subspace. Then
there is a `G`-invariant subspace `W'` with `W ⊕ W' = V`, so that `(V, ρ)` is the direct sum of
`(W, ρ|_W)` and `(W', ρ|_{W'})`. -/
theorem projective_complete_reducibility [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ)
    {W : Submodule ℂ V} (hW : TauCeti.IsProjectiveSubmodule ρ W) :
    ∃ W' : Submodule ℂ V, TauCeti.IsProjectiveSubmodule ρ W' ∧ IsCompl W W' :=
  hρ.exists_isProjectiveSubmodule_isCompl (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hW

/-! ### Theorem A.5: existence of a decomposition into irreducibles -/

/-- The conclusion of Theorem A.5 (existence) for `(V, ρ)`: there is a finite family of invariant
subspaces `W_i` with `V = ⨁ W_i` (the `W_i` are independent and span `V`) and every
`(W_i, ρ|_{W_i})` irreducible. -/
private def HasIrreducibleDecomp {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (W : ι → Submodule ℂ V)
    (hW : ∀ i, IsProjectiveSubmodule ρ (W i)),
    (∀ i, IsIrreducibleProjectiveRep (projectiveSubrep hρ (hW i))) ∧
      iSupIndep W ∧ ⨆ i, W i = ⊤

/-- The zero representation is the empty direct sum. -/
private lemma hasIrreducibleDecomp_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) :
    HasIrreducibleDecomp hρ :=
  ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
    Subsingleton.elim _ _⟩

/-- An irreducible representation is the direct sum of the single summand `V`. -/
private lemma hasIrreducibleDecomp_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ)
    (hirr : IsIrreducibleProjectiveRep ρ) : HasIrreducibleDecomp hρ := by
  refine ⟨Unit, inferInstance, fun _ ↦ ⊤, fun _ ↦ isProjectiveSubmodule_top ρ, fun _ ↦ ?_,
    iSupIndep_subsingleton _, iSup_const⟩
  -- `(⊤, ρ|_⊤)` is linearly equivalent to `(V, ρ)`.
  let eTop : ProjectiveLinearEquiv ρ (projectiveSubrep hρ (isProjectiveSubmodule_top ρ)) :=
    ⟨Submodule.topEquiv.symm, fun g v ↦ Subtype.ext (by
      symm; exact coe_projectiveSubrep_apply hρ _ g _)⟩
  exact eTop.isIrreducibleProjectiveRep_iff.mp hirr

omit [Group G] in
/-- A nonzero representation that is not irreducible has an invariant subspace other than `0`
and `V`. -/
private lemma exists_proper_isProjectiveSubmodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] {ρ : G → V ≃ₗ[ℂ] V} (hirr : ¬ IsIrreducibleProjectiveRep ρ) :
    ∃ W : Submodule ℂ V, IsProjectiveSubmodule ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  rw [isIrreducibleProjectiveRep_iff] at hirr
  by_contra hall
  push Not at hall
  exact hirr ⟨inferInstance, fun W hW ↦ or_iff_not_imp_left.mpr (hall W hW)⟩

/-- An invariant subspace `U` of an invariant subspace `W ⊂ V` is an invariant subspace of `V`. -/
private lemma isProjectiveSubmodule_map_subtype {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ)
    {W : Submodule ℂ V} (hW : TauCeti.IsProjectiveSubmodule ρ W)
    {U : Submodule ℂ W} (hU : TauCeti.IsProjectiveSubmodule (TauCeti.projectiveSubrep hρ hW) U) :
    TauCeti.IsProjectiveSubmodule ρ (U.map W.subtype) := by
  rw [TauCeti.isProjectiveSubmodule_iff]
  intro g v hv
  simp only [Submodule.mem_map, Submodule.coe_subtype] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨TauCeti.projectiveSubrep hρ hW g w,
    TauCeti.isProjectiveSubmodule_iff.mp hU g w hw,
    TauCeti.coe_projectiveSubrep_apply hρ hW g w⟩

/-- For invariant subspaces `U ⊂ W ⊂ V`, restricting `ρ` to `W` and then to `U` is linearly
equivalent to restricting `ρ` to `U` directly. In particular irreducibility of `U` does not depend
on whether it is regarded inside `W` or inside `V`. -/
private lemma isIrreducible_map_subtype {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ)
    {W : Submodule ℂ V} (hW : IsProjectiveSubmodule ρ W)
    {U : Submodule ℂ W} (hU : IsProjectiveSubmodule (projectiveSubrep hρ hW) U)
    (hM : IsProjectiveSubmodule ρ (U.map W.subtype))
    (hirr : IsIrreducibleProjectiveRep (projectiveSubrep (hρ.subrep hW) hU)) :
    IsIrreducibleProjectiveRep (projectiveSubrep hρ hM) := by
  let e : ProjectiveLinearEquiv (projectiveSubrep (hρ.subrep hW) hU) (projectiveSubrep hρ hM) :=
    ⟨W.equivSubtypeMap U, fun g x ↦ Subtype.ext (by simp [Submodule.equivSubtypeMap_apply])⟩
  exact e.isIrreducibleProjectiveRep_iff.mp hirr

/-- In a modular lattice, let `a` be an independent family whose span is disjoint from the span
of a second family `b`. Then each `a i` is disjoint from the span of the other `a i'` together
with all the `b j`. -/
private lemma disjoint_iSup_sumElim_of_iSupIndep {α ι κ : Type*} [CompleteLattice α]
    [IsModularLattice α] {a : ι → α} {b : κ → α} (ha : iSupIndep a)
    (hab : Disjoint (⨆ i, a i) (⨆ j, b j)) (i : ι) :
    Disjoint (a i) (⨆ (k : ι ⊕ κ) (_ : k ≠ Sum.inl i), Sum.elim a b k) := by
  have h : Disjoint (a i) ((⨆ (i') (_ : i' ≠ i), a i') ⊔ ⨆ j, b j) :=
    (ha i).disjoint_sup_right_of_disjoint_sup_left
      (hab.mono_left (sup_le (le_iSup a i) (iSup₂_le fun i' _ ↦ le_iSup a i')))
  refine h.mono_right (iSup₂_le fun k hk ↦ ?_)
  rcases k with i' | j
  · exact le_sup_of_le_left (le_iSup₂_of_le i' (fun h ↦ hk (by rw [h])) le_rfl)
  · exact le_sup_of_le_right (le_iSup b j)

/-- In a modular lattice, two independent families with disjoint spans form one independent
family. For subspaces: if `W₁ ∩ W₂ = 0`, `W₁ = ⨁ a i` and `W₂ = ⨁ b j`, the sum of all the `a i`
and `b j` is direct. -/
private lemma iSupIndep_sumElim {α ι κ : Type*} [CompleteLattice α] [IsModularLattice α]
    {a : ι → α} {b : κ → α} (ha : iSupIndep a) (hb : iSupIndep b)
    (hab : Disjoint (⨆ i, a i) (⨆ j, b j)) : iSupIndep (Sum.elim a b) := by
  rintro (i | j)
  · exact disjoint_iSup_sumElim_of_iSupIndep ha hab i
  · refine (disjoint_iSup_sumElim_of_iSupIndep hb hab.symm j).mono_right
      (iSup₂_le fun k hk ↦ ?_)
    exact le_iSup₂_of_le k.swap (fun h ↦ hk (by simpa using congrArg Sum.swap h))
      (by cases k <;> simp)

/-- If `V = W₁ ⊕ W₂` with `W₁`, `W₂` invariant, decompositions of `W₁` and `W₂` into
irreducibles combine to one of `V`. -/
private lemma hasIrreducibleDecomp_of_isCompl {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ)
    {W₁ W₂ : Submodule ℂ V} (hW₁ : IsProjectiveSubmodule ρ W₁) (hW₂ : IsProjectiveSubmodule ρ W₂)
    (hcompl : IsCompl W₁ W₂) (h₁ : HasIrreducibleDecomp (hρ.subrep hW₁))
    (h₂ : HasIrreducibleDecomp (hρ.subrep hW₂)) : HasIrreducibleDecomp hρ := by
  obtain ⟨ι₁, _, U₁, hU₁, hirr₁, hindep₁, hsup₁⟩ := h₁
  obtain ⟨ι₂, _, U₂, hU₂, hirr₂, hindep₂, hsup₂⟩ := h₂
  -- The summands of `W₁` and `W₂`, regarded as subspaces of `V`, span `W₁` and `W₂`.
  have hspan₁ : ⨆ i, (U₁ i).map W₁.subtype = W₁ := by
    rw [← Submodule.map_iSup, hsup₁, Submodule.map_top, Submodule.range_subtype]
  have hspan₂ : ⨆ j, (U₂ j).map W₂.subtype = W₂ := by
    rw [← Submodule.map_iSup, hsup₂, Submodule.map_top, Submodule.range_subtype]
  have hU : ∀ k : ι₁ ⊕ ι₂, IsProjectiveSubmodule ρ
      (Sum.elim (fun i ↦ (U₁ i).map W₁.subtype) (fun j ↦ (U₂ j).map W₂.subtype) k) :=
    Sum.rec (fun i ↦ isProjectiveSubmodule_map_subtype hρ hW₁ (hU₁ i))
      (fun j ↦ isProjectiveSubmodule_map_subtype hρ hW₂ (hU₂ j))
  refine ⟨ι₁ ⊕ ι₂, inferInstance, _, hU, ?_, ?_, ?_⟩
  · exact Sum.rec
      (fun i ↦ isIrreducible_map_subtype hρ hW₁ (hU₁ i) (hU (Sum.inl i)) (hirr₁ i))
      (fun j ↦ isIrreducible_map_subtype hρ hW₂ (hU₂ j) (hU (Sum.inr j)) (hirr₂ j))
  · exact iSupIndep_sumElim (W₁.subtype.iSupIndep_map W₁.injective_subtype hindep₁)
      (W₂.subtype.iSupIndep_map W₂.injective_subtype hindep₂)
      (by rw [hspan₁, hspan₂]; exact hcompl.disjoint)
  · rw [iSup_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hspan₁, hspan₂, hcompl.sup_eq_top]

/-- **Theorem A.5** (existence): every finite-dimensional `β`-projective representation `(V, ρ)`
of a finite group `G` is a direct sum of irreducible `β`-projective representations: there are
invariant subspaces `W_1, …, W_n` with `V = ⨁ W_i` and each `(W_i, ρ|_{W_i})` irreducible.

The proof is by induction on `dim V`: if `V` is neither zero nor irreducible it has a proper
nonzero invariant subspace, which has an invariant complement by Theorem A.3. -/
theorem exists_decomp_irreducible [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V}
    (hρ : IsBetaProjectiveRep β ρ) :
    ∃ (n : ℕ) (W : Fin n → Submodule ℂ V) (hW : ∀ i, TauCeti.IsProjectiveSubmodule ρ (W i)),
      (∀ i, TauCeti.IsIrreducibleProjectiveRep (TauCeti.projectiveSubrep hρ (hW i))) ∧
      DirectSum.IsInternal W := by
  suffices h : ∀ d : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ), Module.finrank ℂ V = d →
      HasIrreducibleDecomp hρ by
    -- Enumerate the finite index set of the decomposition.
    obtain ⟨ι, _, W, hW, hirr, hindep, hsup⟩ := h (Module.finrank ℂ V) V ρ hρ rfl
    let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
    refine ⟨Nat.card ι, fun i ↦ W (e i), fun i ↦ hW (e i), fun i ↦ hirr (e i), ?_⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hindep.comp e.injective, (e.iSup_comp (g := W)).trans hsup⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ hρ hdim
    obtain rfl | hd := Nat.eq_zero_or_pos d
    · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      exact hasIrreducibleDecomp_of_subsingleton hρ
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    by_cases hirr : IsIrreducibleProjectiveRep ρ
    · exact hasIrreducibleDecomp_of_isIrreducible hρ hirr
    -- Split `V = W₁ ⊕ W₂` into invariant subspaces of smaller dimension.
    obtain ⟨W₁, hW₁, hW₁_ne_bot, hW₁_ne_top⟩ := exists_proper_isProjectiveSubmodule hirr
    obtain ⟨W₂, hW₂, hcompl⟩ := projective_complete_reducibility hρ hW₁
    have hW₂_ne_bot : W₂ ≠ ⊥ := fun h ↦ hW₁_ne_top (by rw [← hcompl.sup_eq_top, h, sup_bot_eq])
    have hsum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = d := by
      rw [← hdim, Submodule.finrank_add_eq_of_isCompl hcompl]
    have hpos₁ : 0 < Module.finrank ℂ W₁ :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW₁_ne_bot)
    have hpos₂ : 0 < Module.finrank ℂ W₂ :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW₂_ne_bot)
    exact hasIrreducibleDecomp_of_isCompl hρ hW₁ hW₂ hcompl
      (ih _ (by omega) W₁ _ (hρ.subrep hW₁) rfl) (ih _ (by omega) W₂ _ (hρ.subrep hW₂) rfl)

/-! ### Theorem A.5: uniqueness of the decomposition -/

/-- An internal direct sum decomposition `V = ⨁ W_i` over a finite index set, as the linear
isomorphism `(y_i)_i ↦ ∑ i, y_i` from the product of the summands to `V`. -/
private noncomputable def sumEquivOfIsInternal {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℕ} {W : Fin k → Submodule ℂ V} (hint : DirectSum.IsInternal W) :
    (∀ i, W i) ≃ₗ[ℂ] V :=
  (DirectSum.linearEquivFunOnFintype ℂ (Fin k) fun i ↦ W i).symm ≪≫ₗ
    LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint

/-- The isomorphism `∏ W_i ≃ V` is `(y_i)_i ↦ ∑ i, y_i`. -/
private lemma sumEquivOfIsInternal_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℕ} {W : Fin k → Submodule ℂ V} (hint : DirectSum.IsInternal W) (y : ∀ i, W i) :
    sumEquivOfIsInternal hint y = ∑ i, (y i : V) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  simp only [sumEquivOfIsInternal, map_sum, LinearEquiv.trans_apply,
    DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.lof_eq_of]
  exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeLinearMap_of W i (y i)

/-- The isomorphism `∏ W_i ≃ V` intertwines the componentwise action with `ρ`. -/
private lemma sumEquivOfIsInternal_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) {k : ℕ}
    {W : Fin k → Submodule ℂ V} (hW : ∀ i, IsProjectiveSubmodule ρ (W i))
    (hint : DirectSum.IsInternal W) (g : G) (y : ∀ i, W i) :
    sumEquivOfIsInternal hint (fun i ↦ projectiveSubrep hρ (hW i) g (y i)) =
      ρ g (sumEquivOfIsInternal hint y) := by
  simp [sumEquivOfIsInternal_apply]

/-- The inverse isomorphism `V ≃ ∏ W_i` intertwines `ρ` with the componentwise action. -/
private lemma sumEquivOfIsInternal_symm_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) {k : ℕ}
    {W : Fin k → Submodule ℂ V} (hW : ∀ i, IsProjectiveSubmodule ρ (W i))
    (hint : DirectSum.IsInternal W) (g : G) (v : V) (i : Fin k) :
    (sumEquivOfIsInternal hint).symm (ρ g v) i =
      projectiveSubrep hρ (hW i) g ((sumEquivOfIsInternal hint).symm v i) := by
  have h := sumEquivOfIsInternal_map hρ hW hint g ((sumEquivOfIsInternal hint).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h, LinearEquiv.symm_apply_apply]

/-- `Hom_G(U, ⨁ W_i) ≃ ∏ Hom_G(U, W_i)`: an intertwiner from `(U, τ)` to `(V, ρ)` with
`V = ⨁ W_i` is the same as a family of intertwiners from `(U, τ)` to the summands
`(W_i, ρ|_{W_i})`. -/
private noncomputable def intertwiningSubmoduleEquivPi {V U : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} {τ : G → U ≃ₗ[ℂ] U}
    (hρ : IsBetaProjectiveRep β ρ) {k : ℕ}
    (W : Fin k → Submodule ℂ V) (hW : ∀ i, IsProjectiveSubmodule ρ (W i))
    (hint : DirectSum.IsInternal W) :
    projectiveIntertwiningSubmodule τ ρ ≃ₗ[ℂ]
      (∀ i : Fin k, projectiveIntertwiningSubmodule τ (projectiveSubrep hρ (hW i))) where
  toFun f i :=
    ⟨LinearMap.proj i ∘ₗ (sumEquivOfIsInternal hint).symm.toLinearMap ∘ₗ f.val,
      mem_projectiveIntertwiningSubmodule.mpr (isProjectiveIntertwining_iff.mpr fun g u ↦ by
        have hf := isProjectiveIntertwining_iff.mp
          (mem_projectiveIntertwiningSubmodule.mp f.property) g u
        simp [hf, sumEquivOfIsInternal_symm_map hρ hW hint])⟩
  invFun fs :=
    ⟨(sumEquivOfIsInternal hint).toLinearMap ∘ₗ LinearMap.pi fun i ↦ (fs i).val,
      mem_projectiveIntertwiningSubmodule.mpr (isProjectiveIntertwining_iff.mpr fun g u ↦ by
        have hfs : ∀ i, (fs i).val (τ g u) = projectiveSubrep hρ (hW i) g ((fs i).val u) :=
          fun i ↦ isProjectiveIntertwining_iff.mp
            (mem_projectiveIntertwiningSubmodule.mp (fs i).property) g u
        simp [hfs, sumEquivOfIsInternal_apply])⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv f := by ext u; simp
  right_inv fs := by ext i u; simp

omit [Group G] in
/-- Schur's lemma for irreducible projective representations `(U, τ)` and `(W, σ)` over `ℂ`:
`dim Hom_G(τ, σ)` is `1` if `τ ≃ σ` and `0` otherwise. -/
private lemma finrank_intertwiningSubmodule_irred {U W : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {τ : G → U ≃ₗ[ℂ] U} {σ : G → W ≃ₗ[ℂ] W}
    (hirrτ : IsIrreducibleProjectiveRep τ) (hirrσ : IsIrreducibleProjectiveRep σ) :
    letI := Classical.dec (Nonempty (ProjectiveLinearEquiv τ σ))
    Module.finrank ℂ (projectiveIntertwiningSubmodule τ σ) =
      if Nonempty (ProjectiveLinearEquiv τ σ) then 1 else 0 := by
  classical
  by_cases hne : Nonempty (ProjectiveLinearEquiv τ σ)
  · -- Every intertwiner `f` is a multiple of the equivalence `e`, as `e⁻¹ ∘ f` is a scalar.
    obtain ⟨e⟩ := hne
    rw [ite_eq_left ⟨e⟩]
    have : Nontrivial U := hirrτ.nontrivial
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    refine finrank_eq_one_iff'.mpr ⟨⟨e.toLinearEquiv.toLinearMap,
      mem_projectiveIntertwiningSubmodule.mpr e.isProjectiveIntertwining_toLinearMap⟩,
      fun h ↦ hu (e.toLinearEquiv.injective ?_), fun f ↦ ?_⟩
    · simpa using LinearMap.congr_fun (congrArg Subtype.val h) u
    · obtain ⟨c, hc⟩ := hirrτ.exists_eq_smul_id
        (e.symm.isProjectiveIntertwining_toLinearMap.comp
          (mem_projectiveIntertwiningSubmodule.mp f.property))
      refine ⟨c, Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
      simpa using (congrArg e.toLinearEquiv (LinearMap.congr_fun hc x)).symm
  · -- A nonzero intertwiner between irreducibles is an equivalence.
    rw [ite_eq_right hne]
    refine Module.finrank_zero_iff.mpr (subsingleton_of_forall_eq 0 fun f ↦ ?_)
    by_contra hf
    exact hne ⟨hirrτ.projectiveLinearEquivOfNeZero hirrσ
      (mem_projectiveIntertwiningSubmodule.mp f.property) fun h ↦ hf (Subtype.ext h)⟩

/-- The multiplicity of an irreducible `(U, τ)` in a decomposition `V = ⨁ W_i` into irreducibles
is `dim Hom_G(τ, ρ)`: the number of `i` with `τ ≃ W_i` does not depend on the decomposition. -/
private lemma card_equiv_eq_finrank_intertwiningSubmodule {V U : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} {τ : G → U ≃ₗ[ℂ] U}
    (hρ : IsBetaProjectiveRep β ρ) (hirrτ : IsIrreducibleProjectiveRep τ)
    {k : ℕ} (W : Fin k → Submodule ℂ V) (hW : ∀ i, IsProjectiveSubmodule ρ (W i))
    (hirrW : ∀ i, IsIrreducibleProjectiveRep (projectiveSubrep hρ (hW i)))
    (hint : DirectSum.IsInternal W) :
    Nat.card {i : Fin k // Nonempty (ProjectiveLinearEquiv τ (projectiveSubrep hρ (hW i)))} =
      Module.finrank ℂ (projectiveIntertwiningSubmodule τ ρ) := by
  classical
  rw [(intertwiningSubmoduleEquivPi hρ W hW hint).finrank_eq, Module.finrank_pi_fintype,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using (finrank_intertwiningSubmodule_irred hirrτ (hirrW i)).symm

/-- Two finite families `a : ι → Q` and `b : κ → Q` that take every value equally often differ by
a bijection of their index sets. -/
private lemma exists_equiv_of_card_fiber_eq {ι κ Q : Type*} [Finite ι] [Finite κ]
    (a : ι → Q) (b : κ → Q)
    (h : ∀ q, Nat.card {i // a i = q} = Nat.card {j // b j = q}) :
    ∃ e : ι ≃ κ, ∀ i, b (e i) = a i := by
  have eFib : ∀ q, {i // a i = q} ≃ {j // b j = q} := fun q ↦ (Finite.card_eq.mp (h q)).some
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv b)), fun i ↦ ?_⟩
  exact (eFib (a i) ⟨i, rfl⟩).property

/-- **Theorem A.5** (uniqueness): the decomposition of a finite-dimensional `β`-projective
representation into irreducibles is unique up to reordering and linear equivalence. If
`V = ⨁_{i ≤ n} W₁ i = ⨁_{j ≤ m} W₂ j` with all summands irreducible, there is a bijection
`e` of the index sets (so `n = m`) with `W₁ i ≃ W₂ (e i)` for all `i`.

Send each summand to its class under linear equivalence. A class of irreducibles `[τ]` occurs
`dim Hom_G(τ, ρ)` times in either family, and a class of reducibles occurs in neither. -/
theorem decomp_irreducible_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V}
    (hρ : IsBetaProjectiveRep β ρ)
    {n m : ℕ} (W₁ : Fin n → Submodule ℂ V) (W₂ : Fin m → Submodule ℂ V)
    (hW₁ : ∀ i, TauCeti.IsProjectiveSubmodule ρ (W₁ i))
    (hW₂ : ∀ j, TauCeti.IsProjectiveSubmodule ρ (W₂ j))
    (hirr₁ : ∀ i, TauCeti.IsIrreducibleProjectiveRep (TauCeti.projectiveSubrep hρ (hW₁ i)))
    (hirr₂ : ∀ j, TauCeti.IsIrreducibleProjectiveRep (TauCeti.projectiveSubrep hρ (hW₂ j)))
    (hint₁ : DirectSum.IsInternal W₁) (hint₂ : DirectSum.IsInternal W₂) :
    ∃ e : Fin n ≃ Fin m, ∀ i : Fin n,
      Nonempty (TauCeti.ProjectiveLinearEquiv
        (TauCeti.projectiveSubrep hρ (hW₁ i))
        (TauCeti.projectiveSubrep hρ (hW₂ (e i)))) := by
  -- Linear equivalence classes of subrepresentations of `(V, ρ)`.
  let S : Setoid {W : Submodule ℂ V // IsProjectiveSubmodule ρ W} :=
    { r := fun W W' ↦ Nonempty (ProjectiveLinearEquiv
        (projectiveSubrep hρ W.property) (projectiveSubrep hρ W'.property))
      iseqv := ⟨fun _ ↦ ⟨ProjectiveLinearEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
        fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩ }
  have hclass : ∀ (W W' : {W : Submodule ℂ V // IsProjectiveSubmodule ρ W}),
      Quotient.mk S W' = Quotient.mk S W ↔ Nonempty (ProjectiveLinearEquiv
        (projectiveSubrep hρ W.property) (projectiveSubrep hρ W'.property)) := fun W W' ↦
    Quotient.eq.trans ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩
  obtain ⟨e, he⟩ := exists_equiv_of_card_fiber_eq
    (fun i ↦ Quotient.mk S ⟨W₁ i, hW₁ i⟩) (fun j ↦ Quotient.mk S ⟨W₂ j, hW₂ j⟩) fun q ↦ by
      induction q using Quotient.inductionOn with
      | h W =>
        simp only [hclass]
        by_cases hirr : IsIrreducibleProjectiveRep (projectiveSubrep hρ W.property)
        · exact (card_equiv_eq_finrank_intertwiningSubmodule hρ hirr W₁ hW₁ hirr₁ hint₁).trans
            (card_equiv_eq_finrank_intertwiningSubmodule hρ hirr W₂ hW₂ hirr₂ hint₂).symm
        · have h₁ : IsEmpty {i // Nonempty (ProjectiveLinearEquiv
              (projectiveSubrep hρ W.property) (projectiveSubrep hρ (hW₁ i)))} :=
            ⟨fun ⟨i, ⟨f⟩⟩ ↦ hirr (f.isIrreducibleProjectiveRep_iff.mpr (hirr₁ i))⟩
          have h₂ : IsEmpty {j // Nonempty (ProjectiveLinearEquiv
              (projectiveSubrep hρ W.property) (projectiveSubrep hρ (hW₂ j)))} :=
            ⟨fun ⟨j, ⟨f⟩⟩ ↦ hirr (f.isIrreducibleProjectiveRep_iff.mpr (hirr₂ j))⟩
          rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  exact ⟨e, fun i ↦ (hclass ⟨W₁ i, hW₁ i⟩ ⟨W₂ (e i), hW₂ (e i)⟩).mp (he i)⟩

/-! ### Theorem A.6: the character determines the representation -/

/-- A linear map `e : V → W` intertwines the linear representations `f(ρ)` and `f(ψ)` of `G_β`
if and only if it intertwines the `β`-projective representations `ρ` and `ψ` of `G`, because
`f(ρ)(z, g) = z c(g) ρ(g)` with `z c(g) ≠ 0`. -/
private lemma intertwines_liftToRescaledExtension_iff {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {β : G → G → ℂˣ} [IsFactorSet β] {ρ : G → V ≃ₗ[ℂ] V} {ψ : G → W ≃ₗ[ℂ] W}
    (hρ : IsBetaProjectiveRep β ρ) (hψ : IsBetaProjectiveRep β ψ) (e : V →ₗ[ℂ] W) :
    (∀ x v, e (liftToRescaledExtension ρ hρ x v) = liftToRescaledExtension ψ hψ x (e v)) ↔
      ∀ g v, e (ρ g v) = ψ g (e v) := by
  constructor
  · intro h g v
    have hg := h ⟨1, g⟩ v
    simp only [liftToRescaledExtension_apply, OneMemClass.coe_one, Units.val_one, one_smul,
      map_smul] at hg
    exact smul_right_injective W (rescalingCochain β g).ne_zero hg
  · intro h x v
    simp [h]

/-- Finite-dimensional complex representations of a finite group with equal characters are
isomorphic. Unlike `Representation.nonempty_equiv_of_character_eq`, the two spaces may live in
different universes; both are first identified with coordinate spaces `ℂ^n`. -/
private lemma exists_linearEquiv_of_character_eq {E : Type*} [Group E] [Finite E] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (π₁ : Representation ℂ E V) (π₂ : Representation ℂ E W)
    (hchar : π₁.character = π₂.character) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ x v, e (π₁ x v) = π₂ x (e v) := by
  let eV : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let eW : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := (Module.finBasis ℂ W).equivFun
  let π₁' : Representation ℂ E (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun x ↦ eV.conj (π₁ x)
      map_one' := by ext v; simp
      map_mul' := fun x y ↦ by ext v; simp [map_mul] }
  let π₂' : Representation ℂ E (Fin (Module.finrank ℂ W) → ℂ) :=
    { toFun := fun x ↦ eW.conj (π₂ x)
      map_one' := by ext v; simp
      map_mul' := fun x y ↦ by ext v; simp [map_mul] }
  have hchar' : π₁'.character = π₂'.character := by
    funext x
    exact (LinearMap.trace_conj' (π₁ x) eV).trans
      ((congrFun hchar x).trans (LinearMap.trace_conj' (π₂ x) eW).symm)
  obtain ⟨e'⟩ := Representation.nonempty_equiv_of_character_eq π₁' π₂' hchar'
  refine ⟨(eV.trans e'.toLinearEquiv).trans eW.symm, fun x v ↦ ?_⟩
  have h : e' (eV (π₁ x v)) = eW (π₂ x (eW.symm (e' (eV v)))) := by
    simpa [π₁', π₂'] using LinearMap.congr_fun (e'.toIntertwiningMap.isIntertwining' x) (eV v)
  simp [h]

/-- **Theorem A.6**: a finite-dimensional `β`-projective representation of a finite group `G` is
entirely determined by its character. If `χ_ρ = χ_ψ` then `(V, ρ)` and `(W, ψ)` are linearly
equivalent (Definition A.1).

The linear representations `f(ρ)` and `f(ψ)` of `G_β` have characters `z c(g) χ_ρ(g)` and
`z c(g) χ_ψ(g)`, so they are isomorphic, and an isomorphism between them intertwines `ρ` and
`ψ`. -/
theorem projective_rep_determined_by_character [Finite G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} {ψ : G → W ≃ₗ[ℂ] W}
    (hρ : IsBetaProjectiveRep β ρ) (hψ : IsBetaProjectiveRep β ψ)
    (hchar : projectiveCharacter ρ = projectiveCharacter ψ) :
    Nonempty (TauCeti.ProjectiveLinearEquiv ρ ψ) := by
  have : IsFactorSet β := hρ.isFactorSet
  have hcharπ : (liftToRescaledExtension ρ hρ).character =
      (liftToRescaledExtension ψ hψ).character := by
    funext x
    rw [liftToRescaledExtension_character, liftToRescaledExtension_character,
      congrFun hchar x.right]
  obtain ⟨e, he⟩ := exists_linearEquiv_of_character_eq _ _ hcharπ
  exact ⟨⟨e, (intertwines_liftToRescaledExtension_iff hρ hψ e.toLinearMap).mp he⟩⟩

/-! ### First orthogonality relation for projective characters -/

/-- `f(ψ) ≃ f(ρ)` as linear representations of `G_β` if and only if `ρ ≃ ψ` as `β`-projective
representations of `G`. -/
private lemma equiv_liftToRescaledExtension_iff {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {β : G → G → ℂˣ} [IsFactorSet β]
    {ρ : G → V ≃ₗ[ℂ] V} {ψ : G → W ≃ₗ[ℂ] W}
    (hρ : IsBetaProjectiveRep β ρ) (hψ : IsBetaProjectiveRep β ψ) :
    Nonempty (Representation.Equiv (liftToRescaledExtension ψ hψ) (liftToRescaledExtension ρ hρ)) ↔
      Nonempty (ProjectiveLinearEquiv ρ ψ) := by
  constructor
  · rintro ⟨e⟩
    have he := (intertwines_liftToRescaledExtension_iff hψ hρ e.toLinearEquiv.toLinearMap).mp
      fun x v ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' x) v
    exact ⟨ProjectiveLinearEquiv.symm ⟨e.toLinearEquiv, he⟩⟩
  · rintro ⟨e⟩
    have he := (intertwines_liftToRescaledExtension_iff hψ hρ
      e.symm.toLinearEquiv.toLinearMap).mpr e.symm.map_apply
    exact ⟨Representation.Equiv.mk e.symm.toLinearEquiv fun x ↦ LinearMap.ext (he x)⟩

/-- For `y = (z, g) ∈ G_β`,
`χ_{f(ρ)}(y) χ_{f(ψ)}(y⁻¹) = β(g, g⁻¹)⁻¹ χ_ρ(g) χ_ψ(g⁻¹)`: the scalars `z c(g)` from `y` and
`z⁻¹ α(g, g⁻¹)⁻¹ c(g⁻¹)` from `y⁻¹ = (z⁻¹ α(g, g⁻¹)⁻¹, g⁻¹)` multiply to `β(g, g⁻¹)⁻¹`, as
`α(g, g⁻¹) = c(g) c(g⁻¹) β(g, g⁻¹)`. -/
private lemma liftToRescaledExtension_character_mul_inv {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {β : G → G → ℂˣ} [IsFactorSet β]
    {ρ : G → V ≃ₗ[ℂ] V} {ψ : G → W ≃ₗ[ℂ] W}
    (hρ : IsBetaProjectiveRep β ρ) (hψ : IsBetaProjectiveRep β ψ)
    (y : FiniteRescaledExtension β) :
    (liftToRescaledExtension ρ hρ).character y * (liftToRescaledExtension ψ hψ).character y⁻¹ =
      (((β y.right y.right⁻¹)⁻¹ : ℂˣ) : ℂ) *
        projectiveCharacter ρ y.right * projectiveCharacter ψ y.right⁻¹ := by
  have hinv : y⁻¹ = ⟨y.left⁻¹ * ((rescaledFactorSet β) (y.right, y.right⁻¹))⁻¹, y.right⁻¹⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp
  have hα : ((rescaledFactorSet β) (y.right, y.right⁻¹) : ℂˣ) =
      rescalingCochain β y.right * rescalingCochain β y.right⁻¹ * β y.right y.right⁻¹ := by
    simpa [rescalingCochain_one] using rescaledFactorSet_spec β y.right y.right⁻¹
  rw [liftToRescaledExtension_character, hinv, liftToRescaledExtension_character]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val, hα]
  field_simp

/-- **First orthogonality relation** for irreducible `β`-projective characters of a finite group
`G`: for irreducible `(V, ρ)` and `(W, ψ)`,
`∑_{g ∈ G} β(g, g⁻¹)⁻¹ χ_ρ(g) χ_ψ(g⁻¹)` equals `|G|` if `ρ ≃ ψ` and `0` otherwise.

This is the orthogonality relation `∑_y χ_{f(ρ)}(y) χ_{f(ψ)}(y⁻¹) = |G_β| δ` for the irreducible
linear representations `f(ρ)`, `f(ψ)` of `G_β = μ_{|G|} × G`: the summand at `y = (z, g)` is
`β(g, g⁻¹)⁻¹ χ_ρ(g) χ_ψ(g⁻¹)`, independent of `z`, and `|G_β| = |μ_{|G|}| |G|`. -/
theorem projectiveCharacter_first_orthogonality [Fintype G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} {ψ : G → W ≃ₗ[ℂ] W}
    (hρ : IsBetaProjectiveRep β ρ) (hψ : IsBetaProjectiveRep β ψ)
    (hirrρ : TauCeti.IsIrreducibleProjectiveRep ρ)
    (hirrψ : TauCeti.IsIrreducibleProjectiveRep ψ) :
    letI := Classical.dec (Nonempty (TauCeti.ProjectiveLinearEquiv ρ ψ))
    ∑ g : G, (((β g g⁻¹)⁻¹ : ℂˣ) : ℂ) * projectiveCharacter ρ g * projectiveCharacter ψ g⁻¹ =
      if Nonempty (TauCeti.ProjectiveLinearEquiv ρ ψ) then (Fintype.card G : ℂ) else 0 := by
  classical
  have : IsFactorSet β := hρ.isFactorSet
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let : Fintype (rootsOfUnity (Nat.card G) ℂ) := Fintype.ofFinite _
  -- `G_β` is the set `μ_{|G|} × G`.
  let eExt : (rootsOfUnity (Nat.card G) ℂ × G) ≃ FiniteRescaledExtension β :=
    (FactorSet.Extension.equivProd _).symm
  let : Fintype (FiniteRescaledExtension β) := Fintype.ofEquiv _ eExt
  let πρ := liftToRescaledExtension ρ hρ
  let πψ := liftToRescaledExtension ψ hψ
  have : πρ.IsIrreducible := (isIrreducible_iff_liftToRescaledExtension hρ).mp hirrρ
  have : πψ.IsIrreducible := (isIrreducible_iff_liftToRescaledExtension hψ).mp hirrψ
  let : Invertible (Nat.card (FiniteRescaledExtension β) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  -- Orthogonality on `G_β`: `|G_β|⁻¹ ∑_y χ_{f(ρ)}(y) χ_{f(ψ)}(y⁻¹)` is `1` or `0`.
  have horth := ClassFunction.characterPairing_ofCharacter_orthonormal πρ πψ
  rw [ClassFunction.characterPairing_apply, equiv_liftToRescaledExtension_iff hρ hψ] at horth
  simp only [ClassFunction.ofCharacter_apply] at horth
  -- The sum over `y = (z, g)` is `|μ_{|G|}|` times the sum over `g`.
  have hsum : (∑ y : FiniteRescaledExtension β, πρ.character y * πψ.character y⁻¹) =
      (Fintype.card (rootsOfUnity (Nat.card G) ℂ) : ℂ) *
        ∑ g : G, (((β g g⁻¹)⁻¹ : ℂˣ) : ℂ) *
          projectiveCharacter ρ g * projectiveCharacter ψ g⁻¹ := by
    rw [← Equiv.sum_comp eExt]
    simp only [Fintype.sum_prod_type]
    have hinner : ∀ (z : rootsOfUnity (Nat.card G) ℂ) (g : G),
        πρ.character (eExt (z, g)) * πψ.character (eExt (z, g))⁻¹ =
          (((β g g⁻¹)⁻¹ : ℂˣ) : ℂ) * projectiveCharacter ρ g * projectiveCharacter ψ g⁻¹ :=
      fun z g ↦ by
        simpa [eExt, πρ, πψ, FactorSet.Extension.equivProd_symm_apply] using
          liftToRescaledExtension_character_mul_inv hρ hψ ⟨z, g⟩
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardE : (Nat.card (FiniteRescaledExtension β) : ℂ) =
      (Fintype.card (rootsOfUnity (Nat.card G) ℂ) : ℂ) * (Fintype.card G : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_congr eExt).symm.trans (Fintype.card_prod _ _)
  rw [hsum, hcardE] at horth
  -- Cancel `|μ_{|G|}|` and multiply by `|G|`.
  have hmu_ne : (Fintype.card (rootsOfUnity (Nat.card G) ℂ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hstep : (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, (((β g g⁻¹)⁻¹ : ℂˣ) : ℂ) *
        projectiveCharacter ρ g * projectiveCharacter ψ g⁻¹ =
      if Nonempty (ProjectiveLinearEquiv ρ ψ) then (1 : ℂ) else 0 := by
    rw [← horth]; field_simp [hmu_ne, hG_ne]
  simpa [← mul_assoc, mul_inv_cancel₀ hG_ne, mul_ite] using
    congrArg ((Fintype.card G : ℂ) * ·) hstep

/-- **First orthogonality relation**, unitary form: for a unitary 2-cocycle `β` and irreducible
`β`-projective representations `(V, ρ)` and `(W, ψ)` of a finite group `G`,
`∑_{g ∈ G} χ_ρ(g) χ_ψ^*(g)` equals `|G|` if `ρ ≃ ψ` and `0` otherwise. By Equation (2.6),
`χ_ψ^*(g) = β(g, g⁻¹)⁻¹ χ_ψ(g⁻¹)`. -/
theorem projectiveCharacter_first_orthogonality_unitary [Fintype G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {β : G → G → ℂˣ} (hβ : IsUnitaryTwoCocycle β)
    {ρ : G → V ≃ₗ[ℂ] V} {ψ : G → W ≃ₗ[ℂ] W}
    (hρ : IsBetaProjectiveRep β ρ) (hψ : IsBetaProjectiveRep β ψ)
    (hirrρ : TauCeti.IsIrreducibleProjectiveRep ρ)
    (hirrψ : TauCeti.IsIrreducibleProjectiveRep ψ) :
    letI := Classical.dec (Nonempty (TauCeti.ProjectiveLinearEquiv ρ ψ))
    ∑ g : G, projectiveCharacter ρ g * star (projectiveCharacter ψ g) =
      if Nonempty (TauCeti.ProjectiveLinearEquiv ρ ψ) then (Fintype.card G : ℂ) else 0 := by
  classical
  have h := projectiveCharacter_first_orthogonality hρ hψ hirrρ hirrψ
  convert h using 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hstar : star (projectiveCharacter ψ g) =
      (((β g g⁻¹)⁻¹ : ℂˣ) : ℂ) * projectiveCharacter ψ g⁻¹ := by
    rw [projectiveCharacter_inv hβ hψ g, Units.val_inv_eq_inv_val,
      inv_mul_cancel_left₀ (β g g⁻¹).ne_zero]
  rw [hstar]
  ring

/-! ### Section 3.1: projective representations of cyclic groups -/

/-- **Section 3.1** (cyclic groups): every irreducible `β`-projective representation of a finite
cyclic group `G = ⟨a⟩` is 1-dimensional.

On a cyclic group `ρ(g) = c(g) σ(g)` for a linear representation `σ` and scalars `c(g)`. As `G`
is abelian each `σ(g)` commutes with `ρ`, hence is a scalar by Schur's lemma, so every line in
`V` is invariant. -/
theorem cyclic_irreducible_finrank_eq_one [Finite G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V}
    (hρ : IsBetaProjectiveRep β ρ) (hirr : TauCeti.IsIrreducibleProjectiveRep ρ)
    (a : G) (hgen : ∀ g : G, ∃ k : ℤ, a ^ k = g) :
    Module.finrank ℂ V = 1 := by
  have : IsCyclic G := ⟨⟨a, fun g ↦ by obtain ⟨k, hk⟩ := hgen g; exact ⟨k, hk⟩⟩⟩
  obtain ⟨c, σ, -, hσ⟩ := hρ.exists_monoidHom_of_isCyclic
  have hcomm : ∀ g h : G, g * h = h * g := fun g h ↦ by
    obtain ⟨k₁, rfl⟩ := hgen g
    obtain ⟨k₂, rfl⟩ := hgen h
    exact zpow_mul_comm a k₁ k₂
  have hscalar : ∀ g : G, ∃ μ : ℂ, ∀ v : V, ρ g v = μ • v := fun g ↦ by
    have hint : IsProjectiveIntertwining ρ ρ (σ g).toLinearMap := by
      rw [isProjectiveIntertwining_iff]
      intro h v
      have hc : σ g (σ h v) = σ h (σ g v) := by
        have hm : σ g * σ h = σ h * σ g := by rw [← map_mul, hcomm g h, map_mul]
        exact congrArg (fun e : V ≃ₗ[ℂ] V ↦ e v) hm
      simp only [hσ h, LinearEquiv.trans_apply, LinearEquiv.smulOfUnit_apply,
        LinearEquiv.coe_coe, map_smul, hc]
    obtain ⟨μ, hμ⟩ := hirr.exists_eq_smul_id hint
    refine ⟨(c g : ℂ) * μ, fun v ↦ ?_⟩
    have hv : σ g v = μ • v := LinearMap.congr_fun hμ v
    simp only [hσ g, LinearEquiv.trans_apply, LinearEquiv.smulOfUnit_apply, hv, smul_smul]
  -- The line spanned by any nonzero vector is invariant, hence is all of `V`.
  have : Nontrivial V := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspan : IsProjectiveSubmodule ρ (Submodule.span ℂ {v}) := by
    rw [isProjectiveSubmodule_iff]
    intro g w hw
    obtain ⟨μ, hμ⟩ := hscalar g
    rw [hμ w]
    exact Submodule.smul_mem _ μ hw
  have htop : Submodule.span ℂ {v} = ⊤ :=
    (hirr.eq_bot_or_eq_top hspan).resolve_left (by simpa using hv)
  rw [← finrank_top, ← htop, finrank_span_singleton hv]

/-- **Section 3.1** (cyclic groups), the equation for `ρ(a)`: if `a^n = 1` in `G` then
`ρ(a)^n = ∏_{i < n} β(a, a^i)`, a scalar, for every `β`-projective representation `ρ`. -/
theorem cyclic_generator_pow_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ)
    (a : G) (n : ℕ) (han : a ^ n = 1) (v : V) :
    ((ρ a) ^ n) v = (∏ i ∈ Finset.range n, (β a (a ^ i) : ℂ)) • v := by
  -- By induction, `ρ(a)^m = (∏_{i < m} β(a, a^i)) ρ(a^m)`.
  have hpow : ∀ m : ℕ, ((ρ a) ^ m) v =
      (∏ i ∈ Finset.range m, (β a (a ^ i) : ℂ)) • ρ (a ^ m) v := by
    intro m
    induction m with
    | zero => simp [hρ.map_one]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hρ.mul_apply,
        smul_smul, Finset.prod_range_succ, pow_succ']
  rw [hpow n, han, hρ.map_one]
  simp

/-- If `β(g, h) = c(g) c(h) c(g h)⁻¹` then the product `∏_{i < m} β(a, a^i)` telescopes to
`c(a)^m c(a^m)⁻¹`. -/
private lemma prod_range_eq_of_coboundary {β : G → G → ℂˣ} {c : G → ℂˣ} (hc1 : c 1 = 1)
    (hc : ∀ g h : G, β g h = c g * c h * (c (g * h))⁻¹) (a : G) (m : ℕ) :
    ∏ i ∈ Finset.range m, β a (a ^ i) = c a ^ m * (c (a ^ m))⁻¹ := by
  induction m with
  | zero => simp [hc1]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, hc, pow_succ' a, pow_succ]
    apply Units.ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp

omit [Group G] in
/-- Every projective representation on the 1-dimensional space `ℂ` is irreducible. -/
private lemma isIrreducibleProjectiveRep_self (ρ : G → ℂ ≃ₗ[ℂ] ℂ) :
    IsIrreducibleProjectiveRep ρ :=
  isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W _ ↦ eq_bot_or_eq_top W⟩

/-- **Section 3.1** (cyclic groups), existence: let `G = ⟨a⟩` be cyclic of order `n`. Every
solution `ζ ∈ ℂ` of `ζ^n = ∏_{i < n} β(a, a^i)` is the value `ρ(a)` of an irreducible
1-dimensional `β`-projective representation `ρ` of `G`. Distinct solutions give linearly
inequivalent representations, since `χ_ρ(a) = ζ`.

Write `β(g, h) = c(g) c(h) c(g h)⁻¹`, so that the right-hand side is `c(a)^n`. Then
`η = ζ / c(a)` is an `n`-th root of unity, there is a character `χ` of `G` with `χ(a) = η`, and
`ρ(g) = c(g) χ(g)`. -/
theorem cyclic_root_gives_irreducible [Finite G]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β]
    (a : G) (hgen : ∀ g : G, ∃ k : ℤ, a ^ k = g)
    (ζ : ℂ) (hζ : ζ ^ orderOf a = ∏ i ∈ Finset.range (orderOf a), (β a (a ^ i) : ℂ)) :
    ∃ (ρ : G → ℂ ≃ₗ[ℂ] ℂ),
      IsBetaProjectiveRep β ρ ∧
      TauCeti.IsIrreducibleProjectiveRep ρ ∧
      ρ a 1 = ζ := by
  have : IsCyclic G := ⟨⟨a, fun g ↦ by obtain ⟨k, hk⟩ := hgen g; exact ⟨k, hk⟩⟩⟩
  obtain ⟨c, hc1, hc⟩ := IsFactorSet.exists_coboundary_of_isCyclic β
  have hprod : ∏ i ∈ Finset.range (orderOf a), (β a (a ^ i) : ℂ) = (c a : ℂ) ^ orderOf a := by
    have h := prod_range_eq_of_coboundary hc1 hc a (orderOf a)
    rw [pow_orderOf_eq_one, hc1, inv_one, mul_one] at h
    exact_mod_cast congrArg Units.val h
  rw [hprod] at hζ
  have hζ_ne : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (orderOf_pos a).ne'] at hζ
    exact pow_ne_zero _ (c a).ne_zero hζ.symm
  -- The `n`-th root of unity `η = ζ / c(a)` and the character `χ` with `χ(a) = η`.
  let η : ℂˣ := Units.mk0 ζ hζ_ne * (c a)⁻¹
  have hη : η ^ orderOf a = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one]
    exact Units.ext (by simpa using hζ)
  have hmem : ∀ g : G, g ∈ Subgroup.zpowers a := fun g ↦ Subgroup.mem_zpowers_iff.mpr (hgen g)
  let χ : G →* ℂˣ := monoidHomOfForallMemZpowers hmem (orderOf_dvd_of_pow_eq_one hη)
  have hχa : χ a = η := monoidHomOfForallMemZpowers_apply_gen hmem _
  refine ⟨fun g ↦ LinearEquiv.smulOfUnit (c g * χ g), ?_, isIrreducibleProjectiveRep_self _, ?_⟩
  · exact
      { map_one := LinearEquiv.ext fun v ↦ by simp [hc1]
        mul_apply := fun g h v ↦ by
          simp only [LinearEquiv.smulOfUnit_apply, smul_smul, hc g h, map_mul]
          congr 1
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp
        isFactorSet := hβ }
  · simp [hχa, η]

end AppendixA

end Papers.arxiv_1808_05060

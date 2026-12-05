module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuji Kawai, Giovanni Sambin, "The
   principle of pointfree continuity", arXiv:1802.04512 (v4), https://arxiv.org/abs/1802.04512,
   DOI: https://doi.org/10.23638/LMCS-15(1:22)2019. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04512.FormalBaire
public import Mathlib.CategoryTheory.Retract

/-!
# Spreads, Retracts of Formal Baire Space, and Formal Cantor Space

Formalizes Section 3.4 of Tatsuji Kawai and Giovanni Sambin, *The principle of pointfree
continuity* (`arXiv:1802.04512v4`, LMCS 2019). Every definition and proof in this module is
completely constructive and free of `Classical.choice`.

## Main declarations

- `IsSpread`, `BelongsToSpread`, `spreadCov`, `spreadPos`, `spreadPositiveTopology`,
  `hasMaxPositivity_spreadPositiveTopology`, `isIdealPoint_spreadPositiveTopology_iff`,
  `idealPointSpreadEquiv`
- `isFormalMap_spreadInclusion`, `SpreadRetractRel`, `isTotalRel_spreadRetractRel`,
  `isSingleValuedRel_spreadRetractRel`, `spreadRetractRel_self_iff`,
  `isFormalMap_spreadRetract_to_formalBaire`, `formalMapImage_spreadRetract_eq`,
  `isFormalMap_spreadRetract`, `formalMapEquiv_spreadInclusion_comp_retract`,
  `spreadCategoryRetract`
- `PointfreeContinuity.of_isSpread`, `MonotoneBarInduction.isFormalMap_between_spreads`,
  `pointfreeContinuity_spreadPositiveTopology_formalNat_iff_isSpatial`, `cantorSpread`,
  `formalCantor`, `IsCantorBar`, `IsCantorInductiveSet`, `MonotoneFanPrinciple`,
  `monotoneFanPrinciple_iff_isSpatial_formalCantor`,
  `monotoneFanPrinciple_iff_pointfreeContinuity_formalCantor`

## Source correspondence

- `ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`), Section 3.4 (`sec:Spread`,
  lines 1986--2182):
  - Definition 3.22 & equation `eq:SubSpaSpread` (lines 1993--2016): `IsSpread`,
    `IsSpread.enters_formalBaire_pos`, `BelongsToSpread`, `spreadCov`, `spreadPos`.
  - Lemma 3.23 (`lem:SubSpaSpread`, lines 2017--2079): `spreadPositiveTopology`
    (`lem:SubSpaSpread1`), `hasMaxPositivity_spreadPositiveTopology` (`lem:SubSpaSpread3`),
    `isIdealPoint_spreadPositiveTopology_iff`, `idealPointSpreadEquiv` (`lem:SubSpaSpread4`).
  - Lemma 3.24 (`lem:ImgSpread`, lines 2083--2152): `isFormalMap_spreadInclusion`,
    `SpreadRetractRel`, `isTotalRel_spreadRetractRel`, `isSingleValuedRel_spreadRetractRel`,
    `spreadRetractRel_self_iff`, `SpreadRetractRel.length_eq`,
    `SpreadRetractRel.of_append_singleton`, `SpreadRetractRel.prefix_mono`,
    `isFormalMap_spreadRetract_to_formalBaire`, `formalMapImage_spreadRetract_eq`,
    `isFormalMap_spreadRetract`, `formalMapEquiv_spreadInclusion_comp_retract`,
    `spreadCategoryRetract`.
  - Proposition 3.25 (`prop:SpreadPoPC`) & prose corollary (lines 2154--2166):
    `PointfreeContinuity.of_isSpread`, `MonotoneBarInduction.isFormalMap_between_spreads`.
  - Proposition 3.26 & Formal Cantor space (lines 2170--2181):
    `pointfreeContinuity_spreadPositiveTopology_formalNat_iff_isSpatial`, `cantorSpread`,
    `isSpread_cantorSpread`, `formalCantor`, `MonotoneFanPrinciple`,
    `monotoneFanPrinciple_iff_isSpatial_formalCantor`,
    `monotoneFanPrinciple_iff_pointfreeContinuity_formalCantor`.
-/

public section
universe v
namespace Papers.arxiv_1802_04512
open CategoryTheory FormalTopology

/-! ### Spreads and relativised positive topologies -/

/-- A spread `U ⊆ List ℕ`: an inhabited, detachable tree in which every node has an extension. -/
def IsSpread (U : Set (List ℕ)) : Prop :=
  U.Nonempty ∧ (∀ a : List ℕ, a ∈ U ∨ a ∉ U) ∧
    (∀ ⦃a b : List ℕ⦄, a ∈ U → b <+: a → b ∈ U) ∧ ∀ a ∈ U, ∃ n : ℕ, a ++ [n] ∈ U
theorem isSpread_def (U : Set (List ℕ)) : IsSpread U ↔ U.Nonempty ∧ (∀ a, a ∈ U ∨ a ∉ U) ∧
    (∀ ⦃a b : List ℕ⦄, a ∈ U → b <+: a → b ∈ U) ∧ ∀ a ∈ U, ∃ n : ℕ, a ++ [n] ∈ U := by rfl
@[simp, grind =] theorem isSpread_iff {U : Set (List ℕ)} : IsSpread U ↔ U.Nonempty ∧
    (∀ a, a ∈ U ∨ a ∉ U) ∧ (∀ ⦃a b : List ℕ⦄, a ∈ U → b <+: a → b ∈ U) ∧
    ∀ a ∈ U, ∃ n : ℕ, a ++ [n] ∈ U := by rfl
theorem IsSpread.nonempty {U : Set (List ℕ)} (hU : IsSpread U) : U.Nonempty := hU.1
theorem IsSpread.decidable {U : Set (List ℕ)} (hU : IsSpread U) (a : List ℕ) :
    a ∈ U ∨ a ∉ U := hU.2.1 a
theorem IsSpread.prefix_closed {U : Set (List ℕ)} (hU : IsSpread U) ⦃a b : List ℕ⦄
    (ha : a ∈ U) (hba : b <+: a) : b ∈ U := hU.2.2.1 ha hba
theorem IsSpread.exists_extension {U : Set (List ℕ)} (hU : IsSpread U) {a : List ℕ}
    (ha : a ∈ U) : ∃ n : ℕ, a ++ [n] ∈ U := hU.2.2.2 a ha
theorem IsSpread.nil_mem {U : Set (List ℕ)} (hU : IsSpread U) : ([] : List ℕ) ∈ U := by
  obtain ⟨_, ha⟩ := hU.nonempty; exact hU.prefix_closed ha List.nil_prefix

private theorem isSpread_overlaps_of_baireStepCov {U V : Set (List ℕ)} (hU : IsSpread U)
    {a : List ℕ} (hs : BaireStepCov a V) (ha : a ∈ U) : SetOverlaps U V := by
  induction hs with
  | mem haV => exact ⟨_, ha, haV⟩
  | branch _ ih => obtain ⟨n, hn⟩ := hU.exists_extension ha; exact ih n hn
theorem IsSpread.isSplittingSubset_baireCov {U : Set (List ℕ)} (hU : IsSpread U) :
    IsSplittingSubset BaireCov U := fun a ha W haW ↦ by
  obtain ⟨c, hcU, hcW⟩ :=
    isSpread_overlaps_of_baireStepCov hU ((baireCov_iff_baireStepCov_baireDown a W).mp haW) ha
  obtain ⟨w, hwW, hwc⟩ := mem_baireDown_iff.mp hcW; exact ⟨w, hU.prefix_closed hcU hwc, hwW⟩
/-- Every spread enters the positivity relation of `formalBaire`. -/
theorem IsSpread.enters_formalBaire_pos {U : Set (List ℕ)} (hU : IsSpread U)
    ⦃a : List ℕ⦄ ⦃V : Set (List ℕ)⦄ (ha : a ∈ U) (hUV : U ⊆ V) : formalBaire.pos a V :=
  ⟨U, hUV, hU.isSplittingSubset_baireCov, ha⟩
theorem isSpread_univ : IsSpread (Set.univ : Set (List ℕ)) :=
  ⟨⟨[], trivial⟩, fun _ ↦ .inl trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨0, trivial⟩⟩

/-- A choice sequence `α` belongs to a spread `U` if every prefix in `α` lies in `U`. -/
def BelongsToSpread (U : Set (List ℕ)) (α : ChoiceSequence) : Prop := α.carrier ⊆ U
theorem belongsToSpread_def (U : Set (List ℕ)) (α : ChoiceSequence) :
    BelongsToSpread U α ↔ α.carrier ⊆ U := by rfl
@[simp, grind =] theorem belongsToSpread_iff {U : Set (List ℕ)} {α : ChoiceSequence} :
    BelongsToSpread U α ↔ α.carrier ⊆ U := by rfl

/-- Relativised cover `a ◁_U V ↔ a ◁_ℬ Uᶜ ∪ V` associated with `U ⊆ List ℕ`. -/
def spreadCov (U : Set (List ℕ)) (a : List ℕ) (V : Set (List ℕ)) : Prop :=
  formalBaire.cov a (Uᶜ ∪ V)
theorem spreadCov_def (U : Set (List ℕ)) (a : List ℕ) (V : Set (List ℕ)) :
    spreadCov U a V ↔ formalBaire.cov a (Uᶜ ∪ V) := by rfl
@[simp, grind =] theorem spreadCov_iff {U : Set (List ℕ)} {a : List ℕ} {V : Set (List ℕ)} :
    spreadCov U a V ↔ BaireCov a (Uᶜ ∪ V) := by rfl

/-- Relativised positivity `a ⋉_U V ↔ a ⋉_ℬ U ∩ V` associated with `U ⊆ List ℕ`. -/
def spreadPos (U : Set (List ℕ)) (a : List ℕ) (V : Set (List ℕ)) : Prop :=
  formalBaire.pos a (U ∩ V)
theorem spreadPos_def (U : Set (List ℕ)) (a : List ℕ) (V : Set (List ℕ)) :
    spreadPos U a V ↔ formalBaire.pos a (U ∩ V) := by rfl
@[simp, grind =] theorem spreadPos_iff {U : Set (List ℕ)} {a : List ℕ} {V : Set (List ℕ)} :
    spreadPos U a V ↔ maxPositivityRel BaireCov a (U ∩ V) := by rfl

private theorem spreadCov_of_baireCov {U : Set (List ℕ)} {a : List ℕ} {V : Set (List ℕ)}
    (h : formalBaire.cov a V) : spreadCov U a V := formalBaire.mono Set.subset_union_right h
private theorem coverDown_compl_union_subset {U V W : Set (List ℕ)} (hU : IsSpread U) :
    coverDown BaireCov (Uᶜ ∪ V) (Uᶜ ∪ W) ⊆ Uᶜ ∪ coverDown BaireCov V W := fun d hd ↦ by
  obtain ⟨u, hu, w, hw, hdu, hdw⟩ := mem_coverDown_iff.mp hd
  rcases hu with huNotU | huV
  · exact .inl fun hdU ↦ huNotU (hU.prefix_closed hdU
      (baireLe_iff.mp ((baireLe_iff_cov_singleton d u).mpr hdu)))
  · exact hw.elim (fun hwNotU ↦ .inl fun hdU ↦ hwNotU (hU.prefix_closed hdU
      (baireLe_iff.mp ((baireLe_iff_cov_singleton d w).mpr hdw))))
      fun hwW ↦ .inr (mem_coverDown_iff.mpr ⟨u, huV, w, hwW, hdu, hdw⟩)

theorem isBasicCover_spreadCov (U : Set (List ℕ)) : IsBasicCover (spreadCov U) :=
  ⟨fun _ _ haV ↦ BaireCov.mem (.inr haV), fun {_ _ _} haV hVW ↦
    formalBaire.trans haV fun x hx ↦ hx.elim (BaireCov.mem ∘ .inl) (hVW x)⟩
theorem isConvergentCover_spreadCov {U : Set (List ℕ)} (hU : IsSpread U) :
    IsConvergentCover (spreadCov U) :=
  ⟨isBasicCover_spreadCov U, fun _ _ _ haV haW ↦ formalBaire.mono
    (Set.Subset.trans (coverDown_compl_union_subset hU) (Set.union_subset_union_right _ fun _ hd ↦
      let ⟨u, huV, w, hwW, hdu, hdw⟩ := mem_coverDown_iff.mp hd
      mem_coverDown_iff.mpr ⟨u, huV, w, hwW,
        spreadCov_of_baireCov hdu, spreadCov_of_baireCov hdw⟩))
    (formalBaire.isConvergentCover.convergent haV haW)⟩
theorem isPositivityRel_spreadPos (U : Set (List ℕ)) : IsPositivityRel (spreadPos U) :=
  ⟨fun _ _ hp ↦ (formalBaire.isPositivity.corefl hp).2, fun _ _ _ hp hVW ↦
    formalBaire.isPositivity.cotrans hp fun b hb ↦
      ⟨(formalBaire.isPositivity.corefl hb).1, hVW b hb⟩⟩
theorem isCompatiblePositivity_spreadCov_spreadPos (U : Set (List ℕ)) :
    IsCompatiblePositivity (spreadCov U) (spreadPos U) := fun a V W hp hc ↦
  let ⟨x, hx, hxpos⟩ := formalBaire.compatible a (Uᶜ ∪ V) (U ∩ W) hp hc
  hx.elim (absurd (formalBaire.isPositivity.corefl hxpos).1) (⟨x, ·, hxpos⟩)

/-- The positive topology `ℬ_U = (List ℕ, ◁_U, ⋉_U)` associated with a spread `U`. -/
@[expose] def spreadPositiveTopology {U : Set (List ℕ)} (hU : IsSpread U) : PositiveTopology.{0} :=
  ⟨⟨⟨List ℕ, spreadCov U, isBasicCover_spreadCov U⟩,
    fun _ _ _ ↦ (isConvergentCover_spreadCov hU).convergent⟩,
    spreadPos U, isPositivityRel_spreadPos U, isCompatiblePositivity_spreadCov_spreadPos U⟩
@[simp] theorem spreadPositiveTopology_carrier {U : Set (List ℕ)} (hU : IsSpread U) :
    (spreadPositiveTopology hU : Type) = List ℕ := rfl
@[simp] theorem spreadPositiveTopology_cov {U : Set (List ℕ)} (hU : IsSpread U)
    (a : List ℕ) (V : Set (List ℕ)) : (spreadPositiveTopology hU).cov a V ↔ spreadCov U a V := .rfl
@[simp] theorem spreadPositiveTopology_pos {U : Set (List ℕ)} (hU : IsSpread U)
    (a : List ℕ) (V : Set (List ℕ)) : (spreadPositiveTopology hU).pos a V ↔ spreadPos U a V := .rfl

theorem le_spreadPos_of_isCompatiblePositivity {U : Set (List ℕ)} (hU : IsSpread U)
    {pos' : List ℕ → Set (List ℕ) → Prop} (hpos' : IsPositivityRel pos')
    (hcomp' : IsCompatiblePositivity (spreadCov U) pos') {a : List ℕ} {V : Set (List ℕ)}
    (ha : pos' a V) : spreadPos U a V :=
  le_maxPositivityRel hpos' (isCompatiblePositivity_anti_cov (fun _ _ ↦ spreadCov_of_baireCov)
    hcomp') <| hpos'.cotrans ha fun b hb ↦ ⟨(hU.decidable b).elim id fun hbNotU ↦
      let ⟨_, hx, _⟩ := hcomp' b ∅ V hb (BaireCov.mem (.inl hbNotU))
      False.elim hx, hpos'.corefl hb⟩
/-- `spreadPositiveTopology hU` has the greatest positivity compatible with its cover. -/
theorem hasMaxPositivity_spreadPositiveTopology {U : Set (List ℕ)} (hU : IsSpread U) :
    HasMaxPositivity (spreadPositiveTopology hU) :=
  (hasMaxPositivity_def (spreadPositiveTopology hU)).mpr fun _ _ ↦
    le_spreadPos_of_isCompatiblePositivity hU (isPositivityRel_maxPositivityRel (spreadCov U))
      (isCompatiblePositivity_maxPositivityRel (spreadCov U))

private theorem prefix_of_prefix_of_length_le {α : Type*} :
    ∀ {c e r : List α}, c <+: e ++ r → c.length ≤ e.length → c <+: e
  | [], _, _, _, _ => List.nil_prefix | _ :: _, [], _, _, hlen => nomatch hlen
  | _ :: _, _ :: _, _, hc, hlen => let ⟨heq, hc'⟩ := List.cons_prefix_cons.mp hc
    List.cons_prefix_cons.mpr ⟨heq, prefix_of_prefix_of_length_le hc' (Nat.le_of_succ_le_succ hlen)⟩
private theorem exists_ext_mem_of_baireStepCov {α W : Set (List ℕ)}
    (hnext : ∀ x ∈ α, ∃ n : ℕ, x ++ [n] ∈ α) {e : List ℕ} (hs : BaireStepCov e W) (he : e ∈ α) :
    ∃ e' ∈ α, e' ∈ W ∧ e <+: e' := by
  induction hs with
  | mem heW => exact ⟨_, he, heW, List.prefix_rfl⟩
  | @branch d _ _ ih =>
    obtain ⟨n, hn⟩ := hnext d he; obtain ⟨e', he'α, he'W, hde'⟩ := ih n hn
    exact ⟨e', he'α, he'W, (List.prefix_append d [n]).trans hde'⟩

/-- Ideal points of `spreadPositiveTopology hU` are precisely choice sequences contained in `U`. -/
theorem isIdealPoint_spreadPositiveTopology_iff {U : Set (List ℕ)} (hU : IsSpread U)
    (α : Set (List ℕ)) :
    IsIdealPoint (spreadPositiveTopology hU) α ↔ IsIdealPoint formalBaire α ∧ α ⊆ U := by
  refine ⟨fun hα ↦ ?_, fun ⟨hα, hsub⟩ ↦ ?_⟩
  · have hsub : α ⊆ U := fun a ha ↦ (hU.decidable a).elim id fun haNotU ↦
      let ⟨_, _, hx⟩ := hα.splits ha (BaireCov.mem (.inl haNotU) : spreadCov U a ∅); False.elim hx
    have hsplit : ∀ {x : List ℕ} {W : Set (List ℕ)}, x ∈ α → BaireCov x W → SetOverlaps α W :=
      fun hx hxW ↦ hα.splits hx (spreadCov_of_baireCov hxW)
    have hnext : ∀ x ∈ α, ∃ n : ℕ, x ++ [n] ∈ α := fun x hx ↦
      let ⟨_, huα, n, h⟩ :=
        hsplit hx (W := {c | ∃ n : ℕ, c = x ++ [n]}) (.branch fun n ↦ .mem ⟨n, rfl⟩)
      ⟨n, h ▸ huα⟩
    refine ⟨(isIdealPoint_iff_isFormalPoint_of_hasMaxPositivity hasMaxPositivity_formalBaire α).mpr
      ((isFormalPoint_def (𝒮 := formalBaire.toConvergentCover) α).mpr
        ⟨hα.nonempty, fun (a : List ℕ) ha (b : List ℕ) hb ↦ ?_, fun (x : List ℕ) hx W hxW ↦
          let ⟨u, huα, huW⟩ := hsplit hx hxW; ⟨u, huW, huα⟩⟩), hsub⟩
    obtain ⟨(d : List ℕ), hdα, hdab⟩ := hα.filtering ha hb
    obtain ⟨a', ha', b', hb', hda, hdb⟩ := mem_coverDown_iff.mp hdab
    obtain ⟨e, heα, f, hflen, rfl⟩ := hsplit hdα (baireCov_append_length d (max a.length b.length))
    have hpref : ∀ {c : List ℕ}, c.length ≤ (d ++ f).length →
        BaireCov d (Uᶜ ∪ {c}) → c <+: d ++ f := fun {c} hclen hdc ↦ by
      obtain ⟨e', he'α, he'down, ⟨r, rfl⟩⟩ := exists_ext_mem_of_baireStepCov hnext
        ((baireCov_iff_baireStepCov_baireDown (d ++ f) (Uᶜ ∪ {c})).mp
          (.le (List.prefix_append d f) hdc)) heα
      obtain ⟨u, hu, hue'⟩ := mem_baireDown_iff.mp he'down
      exact prefix_of_prefix_of_length_le
        (hu.elim (fun h ↦ absurd (hU.prefix_closed (hsub he'α) hue') h)
          fun huc ↦ Set.mem_singleton_iff.mp huc ▸ hue') hclen
    have hlen : max a.length b.length ≤ (d ++ f).length := by
      rw [List.length_append, hflen]; exact Nat.le_add_left _ _
    exact ⟨d ++ f, heα,
      .le (hpref (Nat.le_trans (Nat.le_max_left _ _) hlen) (Set.mem_singleton_iff.mp ha' ▸ hda))
        (.mem rfl),
      .le (hpref (Nat.le_trans (Nat.le_max_right _ _) hlen) (Set.mem_singleton_iff.mp hb' ▸ hdb))
        (.mem rfl)⟩
  · refine (isIdealPoint_def (spreadPositiveTopology hU) α).mpr ⟨hα.overlaps_self,
      fun a ha b hb ↦ let ⟨c, hcα, hcab⟩ := hα.filtering ha hb
        let ⟨u, hu, v, hv, hcu, hcv⟩ := mem_coverDown_iff.mp hcab
        ⟨c, hcα, mem_coverDown_iff.mpr
          ⟨u, hu, v, hv, spreadCov_of_baireCov hcu, spreadCov_of_baireCov hcv⟩⟩,
      fun a ha V haV ↦ let ⟨x, hxα, hx⟩ := hα.splits ha haV
        hx.elim (absurd (hsub hxα)) (⟨x, hxα, ·⟩),
      fun a ha V hV ↦ hα.enters ha fun x hx ↦ ⟨hsub hx, hV hx⟩⟩

/-- Constructive equivalence between ideal points of `ℬ_U` and choice sequences belonging to `U`. -/
def idealPointSpreadEquiv {U : Set (List ℕ)} (hU : IsSpread U) :
    IdealPoint (spreadPositiveTopology hU) ≃ {α : ChoiceSequence // BelongsToSpread U α} where
  toFun α :=
    ⟨⟨α.carrier, ((isIdealPoint_spreadPositiveTopology_iff hU α.carrier).mp α.isIdealPoint).1⟩,
      ((isIdealPoint_spreadPositiveTopology_iff hU α.carrier).mp α.isIdealPoint).2⟩
  invFun α := ⟨α.1.carrier,
    (isIdealPoint_spreadPositiveTopology_iff hU α.1.carrier).mpr ⟨α.1.isIdealPoint, α.2⟩⟩
  left_inv _ := IdealPoint.ext rfl
  right_inv _ := Subtype.ext (IdealPoint.ext rfl)
@[simp] theorem idealPointSpreadEquiv_apply_carrier {U : Set (List ℕ)} (hU : IsSpread U)
    (α : IdealPoint (spreadPositiveTopology hU)) :
    ((idealPointSpreadEquiv hU α).1).carrier = α.carrier := by rfl
@[simp] theorem idealPointSpreadEquiv_symm_apply_carrier {U : Set (List ℕ)} (hU : IsSpread U)
    (α : {α : ChoiceSequence // BelongsToSpread U α}) :
    ((idealPointSpreadEquiv hU).symm α).carrier = α.1.carrier := by rfl

/-! ### Pointfree retraction from `formalBaire` onto a spread -/

private theorem mem_relPreimage_relId_iff {x : List ℕ} {W : Set (List ℕ)} :
    x ∈ relPreimage (relId (List ℕ)) W ↔ x ∈ W :=
  mem_relPreimage.trans ⟨fun ⟨_, hw, h⟩ ↦ relId_apply.mp h ▸ hw,
    fun hx ↦ ⟨x, hx, relId_apply.mpr rfl⟩⟩

/-- Inclusion formal map `relId (List ℕ)` from `spreadPositiveTopology hU` into `formalBaire`. -/
theorem isFormalMap_spreadInclusion {U : Set (List ℕ)} (hU : IsSpread U) :
    IsFormalMap (spreadPositiveTopology hU) formalBaire (relId (List ℕ)) :=
  isFormalMap_of_hasMaxPositivity hasMaxPositivity_formalBaire
    (fun (a : List ℕ) _ ↦ BaireCov.mem (.inr (mem_relPreimage_relId_iff.mpr trivial)))
    (fun (b c a : List ℕ) ha ↦ by
      obtain ⟨b', hb', c', hc', hab, hac⟩ := mem_coverDown_iff.mp ha
      have hab' : BaireCov a (Uᶜ ∪ {b}) :=
        (Set.mem_singleton_iff.mp (mem_relPreimage_relId_iff.mp hb')) ▸ hab
      have hac' : BaireCov a (Uᶜ ∪ {c}) :=
        (Set.mem_singleton_iff.mp (mem_relPreimage_relId_iff.mp hc')) ▸ hac
      exact formalBaire.mono (Set.Subset.trans (coverDown_compl_union_subset hU)
        (Set.union_subset_union_right _ fun _ hd ↦ mem_relPreimage_relId_iff.mpr hd))
        (formalBaire.isConvergentCover.convergent hab' hac'))
    (fun (b : List ℕ) (V : Set (List ℕ)) hbV (a : List ℕ) ha ↦
      formalBaire.mono (Set.union_subset_union_right _ fun _ ↦ mem_relPreimage_relId_iff.mpr)
        (Set.mem_singleton_iff.mp (mem_relPreimage_relId_iff.mp ha) ▸ spreadCov_of_baireCov hbV))

/-- Pointfree retraction relation `formalBaire → ℬ_U` preserving steps in `U` and redirecting
steps outside `U` to the least valid extension in `U`. -/
inductive SpreadRetractRel (U : Set (List ℕ)) : List ℕ → List ℕ → Prop where
  /-- Empty sequence maps to empty sequence. -/
  | nil : SpreadRetractRel U [] []
  /-- Extension inside the spread is preserved. -/
  | mem {a b : List ℕ} {n : ℕ} :
      SpreadRetractRel U a b → b ++ [n] ∈ U → SpreadRetractRel U (a ++ [n]) (b ++ [n])
  /-- Extension outside the spread maps to the least valid extension `l` of `b` in `U`. -/
  | fallback {a b : List ℕ} {n l : ℕ} :
      SpreadRetractRel U a b → b ++ [n] ∉ U → b ++ [l] ∈ U →
        (∀ k < l, b ++ [k] ∉ U) → SpreadRetractRel U (a ++ [n]) (b ++ [l])

theorem SpreadRetractRel.mem_right {U : Set (List ℕ)} (hU : IsSpread U) {a b : List ℕ}
    (h : SpreadRetractRel U a b) : b ∈ U := by
  cases h with | nil => exact hU.nil_mem | mem _ hbn => exact hbn | fallback _ _ hbl _ => exact hbl

private theorem exists_least_of_decidable :
    ∀ {m : ℕ} {P : ℕ → Prop}, (∀ k : ℕ, P k ∨ ¬ P k) → P m → ∃ l : ℕ, P l ∧ ∀ k < l, ¬ P k
  | 0, _, _, hp => ⟨0, hp, fun _ hk ↦ nomatch hk⟩
  | _ + 1, P, hdec, hp => (hdec 0).elim (⟨0, ·, fun _ hk ↦ nomatch hk⟩) fun hn0 ↦
    let ⟨l, hl, hmin⟩ :=
      exists_least_of_decidable (P := fun k ↦ P (k + 1)) (fun k ↦ hdec (k + 1)) hp
    ⟨l + 1, hl, fun k hk ↦ match k with
      | 0 => hn0 | k' + 1 => hmin k' (Nat.lt_of_succ_lt_succ hk)⟩
private theorem append_singleton_inj {α : Type*} {a₁ a₂ : List α} {x₁ x₂ : α}
    (h : a₁ ++ [x₁] = a₂ ++ [x₂]) : a₁ = a₂ ∧ x₁ = x₂ := by
  have hr := congrArg List.reverse h; rw [List.reverse_append, List.reverse_append] at hr
  exact ⟨List.reverse_inj.mp (List.cons.inj hr).2, (List.cons.inj hr).1⟩
private theorem nil_ne_append_singleton {α : Type*} (a : List α) (x : α) : [] ≠ a ++ [x] :=
  fun h ↦ by
    have hlen := congrArg List.length h
    rw [List.length_nil, List.length_append, List.length_singleton] at hlen; cases hlen
private theorem spreadRetractRel_append_singleton_iff {U : Set (List ℕ)} {a c : List ℕ} {n : ℕ} :
    SpreadRetractRel U (a ++ [n]) c ↔ ∃ b : List ℕ, SpreadRetractRel U a b ∧
      ((b ++ [n] ∈ U ∧ c = b ++ [n]) ∨
        (b ++ [n] ∉ U ∧ ∃ l : ℕ, b ++ [l] ∈ U ∧ (∀ k < l, b ++ [k] ∉ U) ∧ c = b ++ [l])) := by
  refine ⟨?_, fun ⟨b, hab, h⟩ ↦ h.elim (fun ⟨hbn, hc⟩ ↦ hc ▸ .mem hab hbn)
    fun ⟨hbn, _, hbl, hm, hc⟩ ↦ hc ▸ .fallback hab hbn hbl hm⟩
  generalize hx : a ++ [n] = x; intro h; cases h with
  | nil => exact absurd hx.symm (nil_ne_append_singleton a n)
  | mem hab hbn =>
    obtain ⟨rfl, rfl⟩ := append_singleton_inj hx.symm; exact ⟨_, hab, .inl ⟨hbn, rfl⟩⟩
  | fallback hab hbn hbl hmin =>
    obtain ⟨rfl, rfl⟩ := append_singleton_inj hx.symm
    exact ⟨_, hab, .inr ⟨hbn, _, hbl, hmin, rfl⟩⟩

theorem isTotalRel_spreadRetractRel {U : Set (List ℕ)} (hU : IsSpread U) :
    IsTotalRel (SpreadRetractRel U) := fun a ↦ by
  induction a using List.reverseRecOn with
  | nil => exact ⟨[], .nil⟩
  | append_singleton a n ih =>
    obtain ⟨b, hab⟩ := ih
    refine (hU.decidable (b ++ [n])).elim (fun hbn ↦ ⟨b ++ [n], .mem hab hbn⟩) fun hbn ↦ ?_
    obtain ⟨m, hbm⟩ := hU.exists_extension (hab.mem_right hU)
    obtain ⟨l, hbl, hmin⟩ := exists_least_of_decidable (fun k ↦ hU.decidable (b ++ [k])) hbm
    exact ⟨b ++ [l], .fallback hab hbn hbl hmin⟩
theorem isSingleValuedRel_spreadRetractRel (U : Set (List ℕ)) :
    IsSingleValuedRel (SpreadRetractRel U) := fun a b₁ b₂ h₁ ↦ by
  induction h₁ generalizing b₂ with
  | nil =>
    intro h₂; generalize hx : ([] : List ℕ) = x at h₂
    cases h₂ with
    | nil => rfl
    | mem | fallback => exact absurd hx (nil_ne_append_singleton _ _)
  | @mem a b n _ hbn ih =>
    intro h₂; obtain ⟨b', hab', ⟨_, rfl⟩ | ⟨hbn', _⟩⟩ := spreadRetractRel_append_singleton_iff.mp h₂
    · rw [ih _ hab']
    · exact absurd (ih _ hab' ▸ hbn) hbn'
  | @fallback a b n l₁ _ hbn hbl₁ hmin₁ ih =>
    intro h₂
    obtain ⟨b', hab', ⟨hbn', _⟩ | ⟨_, l₂, hbl₂, hmin₂, rfl⟩⟩ :=
      spreadRetractRel_append_singleton_iff.mp h₂
    · exact absurd (ih _ hab' ▸ hbn') hbn
    · obtain rfl := ih _ hab'
      rcases Nat.lt_trichotomy l₁ l₂ with hlt | rfl | hgt
      · exact absurd hbl₁ (hmin₂ l₁ hlt)
      · rfl
      · exact absurd hbl₂ (hmin₁ l₂ hgt)

theorem spreadRetractRel_self_iff {U : Set (List ℕ)} (hU : IsSpread U) (a : List ℕ) :
    SpreadRetractRel U a a ↔ a ∈ U := by
  refine ⟨fun h ↦ h.mem_right hU, ?_⟩
  induction a using List.reverseRecOn with
  | nil => exact fun _ ↦ .nil
  | append_singleton a n ih =>
    exact fun han ↦ .mem (ih (hU.prefix_closed han (List.prefix_append a [n]))) han
theorem SpreadRetractRel.length_eq {U : Set (List ℕ)} {a b : List ℕ}
    (h : SpreadRetractRel U a b) : a.length = b.length := by
  induction h with | nil => rfl | mem _ _ ih => simp [ih] | fallback _ _ _ _ ih => simp [ih]
theorem SpreadRetractRel.of_append_singleton {U : Set (List ℕ)} {a b : List ℕ} {n m : ℕ}
    (h : SpreadRetractRel U (a ++ [n]) (b ++ [m])) : SpreadRetractRel U a b := by
  obtain ⟨b', hab', ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩⟩ := spreadRetractRel_append_singleton_iff.mp h <;>
    exact (append_singleton_inj heq).1 ▸ hab'
theorem SpreadRetractRel.prefix_mono {U : Set (List ℕ)} {a b c d : List ℕ}
    (hab : a <+: b) (hac : SpreadRetractRel U a c) (hbd : SpreadRetractRel U b d) : c <+: d := by
  obtain ⟨r, rfl⟩ := hab
  induction r using List.reverseRecOn generalizing d with
  | nil =>
    rw [List.append_nil] at hbd
    exact isSingleValuedRel_spreadRetractRel U a c d hac hbd ▸ List.prefix_rfl
  | append_singleton r n ih =>
    rw [← List.append_assoc] at hbd
    obtain ⟨d', hd', ⟨_, rfl⟩ | ⟨_, l, _, _, rfl⟩⟩ := spreadRetractRel_append_singleton_iff.mp hbd
    · exact (ih hd').trans (List.prefix_append d' [n])
    · exact (ih hd').trans (List.prefix_append d' [l])

private theorem exists_prefix_of_prefix_right {U : Set (List ℕ)} {a b c : List ℕ}
    (hab : SpreadRetractRel U a b) (hcb : c <+: b) :
    ∃ a' : List ℕ, a' <+: a ∧ SpreadRetractRel U a' c := by
  obtain ⟨r, rfl⟩ := hcb
  induction r using List.reverseRecOn generalizing a with
  | nil => rw [List.append_nil] at hab; exact ⟨a, List.prefix_rfl, hab⟩
  | append_singleton r m ih =>
    rw [← List.append_assoc] at hab
    induction a using List.reverseRecOn with
    | nil =>
      have hlen := hab.length_eq
      rw [List.length_nil, List.length_append, List.length_singleton] at hlen; cases hlen
    | append_singleton a₁ n _ =>
      obtain ⟨a', ha'₁, ha'c⟩ := ih hab.of_append_singleton
      exact ⟨a', ha'₁.trans (List.prefix_append a₁ [n]), ha'c⟩
private theorem fm3_spreadRetractRel {U V : Set (List ℕ)} (hU : IsSpread U) {b : List ℕ}
    (hbV : BaireCov b V) :
    ∀ {a : List ℕ}, SpreadRetractRel U a b → BaireCov a (relPreimage (SpreadRetractRel U) V) := by
  induction hbV with
  | mem hb => exact fun hsab ↦ .mem (mem_relPreimage.mpr ⟨_, hb, hsab⟩)
  | le hcb _ ih =>
    intro a hsab; obtain ⟨a', ha'a, ha'c⟩ := exists_prefix_of_prefix_right hsab hcb
    exact .le ha'a (ih ha'c)
  | @branch d _ _ ih =>
    intro a hsab; refine .branch fun n ↦ ?_
    obtain ⟨e, hae⟩ := isTotalRel_spreadRetractRel hU (a ++ [n])
    obtain ⟨d', had', ⟨_, rfl⟩ | ⟨_, l, _, _, rfl⟩⟩ := spreadRetractRel_append_singleton_iff.mp hae
    · obtain rfl := isSingleValuedRel_spreadRetractRel U a d d' hsab had'; exact ih n hae
    · obtain rfl := isSingleValuedRel_spreadRetractRel U a d d' hsab had'; exact ih l hae

/-- For a spread `U`, `SpreadRetractRel U` is a formal map from `formalBaire` to `formalBaire`. -/
theorem isFormalMap_spreadRetract_to_formalBaire {U : Set (List ℕ)} (hU : IsSpread U) :
    IsFormalMap formalBaire formalBaire (SpreadRetractRel U) := by
  refine isFormalMap_of_hasMaxPositivity hasMaxPositivity_formalBaire
    (fun (a : List ℕ) _ ↦ let ⟨b, hab⟩ := isTotalRel_spreadRetractRel hU a
      .mem (mem_relPreimage.mpr ⟨b, trivial, hab⟩))
    (fun (b c a : List ℕ) ha ↦ ?_) (fun (b : List ℕ) (V : Set (List ℕ)) hbV (a : List ℕ) ha ↦ ?_)
  · obtain ⟨a₁, ha₁', a₂, ha₂', ha₁, ha₂⟩ := mem_coverDown_iff.mp ha
    obtain ⟨b', hb', hs₁⟩ := mem_relPreimage.mp ha₁'
    obtain ⟨c', hc', hs₂⟩ := mem_relPreimage.mp ha₂'
    obtain ⟨d, had⟩ := isTotalRel_spreadRetractRel hU a
    have hbd : b <+: d := SpreadRetractRel.prefix_mono
      (baireLe_iff.mp ((baireLe_iff_cov_singleton a a₁).mpr ha₁))
      (Set.mem_singleton_iff.mp hb' ▸ hs₁) had
    have hcd : c <+: d := SpreadRetractRel.prefix_mono
      (baireLe_iff.mp ((baireLe_iff_cov_singleton a a₂).mpr ha₂))
      (Set.mem_singleton_iff.mp hc' ▸ hs₂) had
    exact .mem (mem_relPreimage.mpr ⟨d, mem_coverDown_iff.mpr
      ⟨b, rfl, c, rfl, .le hbd (.mem rfl), .le hcd (.mem rfl)⟩, had⟩)
  · obtain ⟨b', hb', hsab⟩ := mem_relPreimage.mp ha
    exact fm3_spreadRetractRel hU hbV (Set.mem_singleton_iff.mp hb' ▸ hsab)

theorem imageCov_spreadRetractRel_iff {U : Set (List ℕ)} (hU : IsSpread U)
    (a : List ℕ) (V : Set (List ℕ)) :
    imageCov formalBaire (SpreadRetractRel U) a V ↔ spreadCov U a V :=
  (imageCov_def formalBaire (SpreadRetractRel U) a V).trans <|
    (subsetCovers_def formalBaire.cov _ _).trans ⟨fun hc ↦
      (hU.decidable a).elim (fun haU ↦ formalBaire.mono (fun b hb ↦
        let ⟨v, hvV, hbv⟩ := mem_relPreimage.mp hb
        (hU.decidable b).elim (fun hbU ↦ .inr (isSingleValuedRel_spreadRetractRel U b b v
          ((spreadRetractRel_self_iff hU b).mpr hbU) hbv ▸ hvV)) .inl)
        (hc a (mem_relPreimage.mpr ⟨a, rfl, (spreadRetractRel_self_iff hU a).mpr haU⟩)))
        (BaireCov.mem ∘ .inl),
      fun hc x hx ↦ formalBaire.mono (fun _ hy ↦
        let ⟨w, hw, hyw⟩ := mem_relPreimage.mp hy
        hw.elim (fun h ↦ absurd (hyw.mem_right hU) h) fun hwV ↦ mem_relPreimage.mpr ⟨w, hwV, hyw⟩)
        ((isFormalMap_spreadRetract_to_formalBaire hU).fm3 hc x hx)⟩
theorem imagePos_spreadRetractRel_iff {U : Set (List ℕ)} (hU : IsSpread U)
    (a : List ℕ) (V : Set (List ℕ)) :
    imagePos formalBaire (SpreadRetractRel U) a V ↔ spreadPos U a V := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · have hcovEq : imageCov formalBaire (SpreadRetractRel U) = spreadCov U :=
      funext fun x ↦ funext fun W ↦ propext (imageCov_spreadRetractRel_iff hU x W)
    exact le_spreadPos_of_isCompatiblePositivity hU
      (isPositivityRel_imagePos formalBaire (SpreadRetractRel U))
      (hcovEq ▸ isCompatiblePositivity_imageCov_imagePos formalBaire (SpreadRetractRel U))
  · have haa : SpreadRetractRel U a a :=
      (spreadRetractRel_self_iff hU a).mpr (formalBaire.isPositivity.corefl hp).1
    refine (imagePos_def formalBaire (SpreadRetractRel U) a V).mpr (subsetPos_iff.mpr
      ⟨a, mem_relPreimage.mpr ⟨a, rfl, haa⟩, formalBaire.isPositivity.mono (fun x hx ↦
        mem_relUniversalPreimage.mpr fun y hxy ↦ ?_) hp⟩)
    exact isSingleValuedRel_spreadRetractRel U x y x hxy
      ((spreadRetractRel_self_iff hU x).mpr hx.1) ▸ hx.2

private theorem positiveTopology_mk_eq {S : Type} {c₁ c₂ p₁ p₂ : S → Set S → Prop}
    (hc : c₁ = c₂) (hp : p₁ = p₂) (hb₁ : IsBasicCover c₁) (hb₂ : IsBasicCover c₂)
    (hconv₁ : ∀ a U V, c₁ a U → c₁ a V → c₁ a (coverDown c₁ U V))
    (hconv₂ : ∀ a U V, c₂ a U → c₂ a V → c₂ a (coverDown c₂ U V))
    (hpos₁ : IsPositivityRel p₁) (hpos₂ : IsPositivityRel p₂)
    (hcomp₁ : IsCompatiblePositivity c₁ p₁) (hcomp₂ : IsCompatiblePositivity c₂ p₂) :
    PositiveTopology.mk ⟨⟨S, c₁, hb₁⟩, hconv₁⟩ p₁ hpos₁ hcomp₁ =
      PositiveTopology.mk ⟨⟨S, c₂, hb₂⟩, hconv₂⟩ p₂ hpos₂ hcomp₂ := by subst hc; subst hp; rfl

/-- Image topology `Im[s]` of `SpreadRetractRel U` equals `spreadPositiveTopology hU`. -/
theorem formalMapImage_spreadRetract_eq {U : Set (List ℕ)} (hU : IsSpread U) :
    formalMapImage (isFormalMap_spreadRetract_to_formalBaire hU) = spreadPositiveTopology hU :=
  positiveTopology_mk_eq
    (funext fun a ↦ funext fun V ↦ propext (imageCov_spreadRetractRel_iff hU a V))
    (funext fun a ↦ funext fun V ↦ propext (imagePos_spreadRetractRel_iff hU a V))
    _ _ _ _ _ _ _ _

/-- Corestricted formal map `SpreadRetractRel U : formalBaire → spreadPositiveTopology hU`. -/
theorem isFormalMap_spreadRetract {U : Set (List ℕ)} (hU : IsSpread U) :
    IsFormalMap formalBaire (spreadPositiveTopology hU) (SpreadRetractRel U) := by
  have hfm := isFormalMap_spreadRetract_to_formalBaire hU
  refine (isFormalMap_def formalBaire (spreadPositiveTopology hU) (SpreadRetractRel U)).mpr
    ⟨hfm.fm1, fun (b c a : List ℕ) ha ↦ formalBaire.mono (relPreimage_mono _ fun _ hd ↦
      let ⟨u, hu, v, hv, h₁, h₂⟩ := mem_coverDown_iff.mp hd
      mem_coverDown_iff.mpr ⟨u, hu, v, hv, spreadCov_of_baireCov h₁, spreadCov_of_baireCov h₂⟩)
      (hfm.fm2 b c a ha),
     fun (b : List ℕ) (V : Set (List ℕ)) hbV ↦ (imageCov_def _ _ b V).mp
       ((imageCov_spreadRetractRel_iff hU b V).mpr hbV),
     fun (b : List ℕ) (V : Set (List ℕ)) hp ↦ (imagePos_spreadRetractRel_iff hU b V).mp
       ((imagePos_def _ _ b V).mpr hp)⟩

/-- Composing `relId (List ℕ) : ℬ_U → ℬ` with `SpreadRetractRel U : ℬ → ℬ_U` yields `relId`. -/
theorem formalMapEquiv_spreadInclusion_comp_retract {U : Set (List ℕ)} (hU : IsSpread U) :
    FormalMapEquiv (spreadPositiveTopology hU) (spreadPositiveTopology hU)
      (relComp (SpreadRetractRel U) (relId (List ℕ))) (relId (List ℕ)) :=
  (formalMapEquiv_def (spreadPositiveTopology hU) (spreadPositiveTopology hU) _ _).mpr
    fun (_ b : List ℕ) ↦ ⟨formalBaire.mono fun x hx ↦ hx.elim .inl fun hxb ↦ by
      obtain ⟨b', hb', y, hxy, hyb'⟩ := mem_relPreimage.mp hxb
      exact (hU.decidable x).elim (fun hxU ↦ .inr (mem_relPreimage_relId_iff.mpr
        (isSingleValuedRel_spreadRetractRel U x x b ((spreadRetractRel_self_iff hU x).mpr hxU)
          (Set.mem_singleton_iff.mp hb' ▸ relId_apply.mp hxy ▸ hyb')))) .inl,
      formalBaire.mono fun x hx ↦ hx.elim .inl fun hxb ↦ by
        have heq : x = b := Set.mem_singleton_iff.mp (mem_relPreimage_relId_iff.mp hxb)
        exact (hU.decidable x).elim (fun hxU ↦ .inr (mem_relPreimage.mpr ⟨b, rfl, x,
          relId_apply.mpr rfl, heq ▸ (spreadRetractRel_self_iff hU x).mpr hxU⟩)) .inl⟩

/-- Categorical retraction exhibiting `spreadPositiveTopology hU` as a retract of `formalBaire`. -/
def spreadCategoryRetract {U : Set (List ℕ)} (hU : IsSpread U) :
    CategoryTheory.Retract (spreadPositiveTopology hU : PTop.{0}) (formalBaire : PTop.{0}) where
  i := PTop.mkHom (relId (List ℕ)) (isFormalMap_spreadInclusion hU)
  r := PTop.mkHom (SpreadRetractRel U) (isFormalMap_spreadRetract hU)
  retract := (PTop.hom_eq_iff
    (isFormalMap_relComp (isFormalMap_spreadInclusion hU) (isFormalMap_spreadRetract hU))
    (isFormalMap_relId (spreadPositiveTopology hU))).mpr
    (formalMapEquiv_spreadInclusion_comp_retract hU)
@[simp] theorem spreadCategoryRetract_i {U : Set (List ℕ)} (hU : IsSpread U) :
    (spreadCategoryRetract hU).i =
      PTop.mkHom (relId (List ℕ)) (isFormalMap_spreadInclusion hU) := by rfl
@[simp] theorem spreadCategoryRetract_r {U : Set (List ℕ)} (hU : IsSpread U) :
    (spreadCategoryRetract hU).r = PTop.mkHom _ (isFormalMap_spreadRetract hU) := by rfl

/-! ### Relativised continuity principles and the formal Cantor space -/

/-- Pointfree continuity from `formalBaire` into `𝒯` transfers to every spread `ℬ_U`. -/
theorem PointfreeContinuity.of_isSpread {U : Set (List ℕ)} (hU : IsSpread U)
    {𝒯 : PositiveTopology.{v}} (hcont : PointfreeContinuity formalBaire 𝒯) :
    PointfreeContinuity (spreadPositiveTopology hU) 𝒯 :=
  formalMapImage_spreadRetract_eq hU ▸
    PointfreeContinuity.of_formalMapImage (isFormalMap_spreadRetract_to_formalBaire hU) hcont

theorem mapsIdealPoints_spreadPositiveTopology_iff {U V : Set (List ℕ)}
    (hU : IsSpread U) (hV : IsSpread V) (s : List ℕ → List ℕ → Prop) :
    MapsIdealPoints (spreadPositiveTopology hU) (spreadPositiveTopology hV) s ↔
      ∀ α : ChoiceSequence, BelongsToSpread U α →
        ∃ β : ChoiceSequence, BelongsToSpread V β ∧ relImage s α.carrier = β.carrier :=
  (mapsIdealPoints_def (spreadPositiveTopology hU) (spreadPositiveTopology hV) s).trans
    ⟨fun hm α hαU ↦
      let hId := (isIdealPoint_spreadPositiveTopology_iff hV (relImage s α.carrier)).mp
        (hm ((idealPointSpreadEquiv hU).symm ⟨α, hαU⟩))
      ⟨⟨relImage s α.carrier, hId.1⟩, hId.2, rfl⟩, fun hs α ↦ by
      obtain ⟨β, hβV, heq⟩ := hs (idealPointSpreadEquiv hU α).1 (idealPointSpreadEquiv hU α).2
      rw [idealPointSpreadEquiv_apply_carrier] at heq
      exact (isIdealPoint_spreadPositiveTopology_iff hV (relImage s α.carrier)).mpr
        ⟨heq ▸ β.isIdealPoint, heq ▸ hβV⟩⟩

/-- Under `MonotoneBarInduction`, any relation mapping choice sequences in `U` to choice sequences
in `V` is a formal map `ℬ_U → ℬ_V`. -/
theorem MonotoneBarInduction.isFormalMap_between_spreads (hmbi : MonotoneBarInduction)
    {U V : Set (List ℕ)} (hU : IsSpread U) (hV : IsSpread V) {s : List ℕ → List ℕ → Prop}
    (hs : ∀ α : ChoiceSequence, BelongsToSpread U α →
      ∃ β : ChoiceSequence, BelongsToSpread V β ∧ relImage s α.carrier = β.carrier) :
    IsFormalMap (spreadPositiveTopology hU) (spreadPositiveTopology hV) s :=
  (pointfreeContinuity_def (spreadPositiveTopology hU) (spreadPositiveTopology hV)).mp
    ((hmbi.pointfreeContinuity (hasMaxPositivity_spreadPositiveTopology hV)).of_isSpread hU) s
    ((mapsIdealPoints_spreadPositiveTopology_iff hU hV s).mpr hs)

/-- `PointfreeContinuity (spreadPositiveTopology hU) formalNat` is equivalent to spatiality. -/
theorem pointfreeContinuity_spreadPositiveTopology_formalNat_iff_isSpatial
    {U : Set (List ℕ)} (hU : IsSpread U) :
    PointfreeContinuity (spreadPositiveTopology hU) formalNat ↔
      IsSpatial (spreadPositiveTopology hU) := by
  refine ⟨fun hcont ↦ (isSpatial_def (spreadPositiveTopology hU)).mpr
    fun (a : List ℕ) (W : Set (List ℕ)) haW ↦ ?_,
    fun hsp ↦ hsp.pointfreeContinuity hasMaxPositivity_formalNat⟩
  let s : List ℕ → ℕ → Prop := fun x n ↦ x ∈ W ∪ baireLevelCompl a ∧ n = 0
  have hover : ∀ α : IdealPoint (spreadPositiveTopology hU),
      SetOverlaps α.carrier (W ∪ baireLevelCompl a) := fun α ↦ by
    obtain ⟨b, hbα, hlen⟩ :=
      ChoiceSequence.exists_mem_length (idealPointSpreadEquiv hU α).1 a.length
    rw [idealPointSpreadEquiv_apply_carrier] at hbα
    cases decEq a b with
    | isFalse hne => exact ⟨b, hbα, .inr (mem_baireLevelCompl_iff.mpr ⟨hlen, hne⟩)⟩
    | isTrue heq =>
      obtain ⟨w, hwα, hwW⟩ :=
        (idealPointPositiveTopology_cov (𝒮 := spreadPositiveTopology hU) a W).mp haW α (heq ▸ hbα)
      exact ⟨w, hwα, .inl hwW⟩
  have hm : MapsIdealPoints (spreadPositiveTopology hU) formalNat s :=
    (mapsIdealPoints_def (spreadPositiveTopology hU) formalNat s).mpr fun α ↦ by
      obtain ⟨x₀, hx₀α, hx₀W'⟩ := hover α
      refine (isIdealPoint_formalNat_iff (relImage s α.carrier)).mpr
        ⟨0, Set.Subset.antisymm (fun _ hn ↦ ?_) (fun _ hn ↦ ?_)⟩
      · obtain ⟨_, _, _, rfl⟩ := mem_relImage.mp hn; rfl
      · exact mem_relImage.mpr ⟨x₀, hx₀α, hx₀W', Set.mem_singleton_iff.mp hn⟩
  have hfm := (pointfreeContinuity_def (spreadPositiveTopology hU) formalNat).mp hcont s hm
  have hdom : relPreimage s Set.univ = W ∪ baireLevelCompl a :=
    Set.Subset.antisymm (fun _ hx ↦ let ⟨_, _, h, _⟩ := mem_relPreimage.mp hx; h)
      fun _ hx ↦ mem_relPreimage.mpr ⟨0, trivial, hx, rfl⟩
  have hfm1 : BaireCov [] (Uᶜ ∪ relPreimage s Set.univ) := hfm.fm1 ([] : List ℕ) trivial
  exact (baireCov_iff_nil_cov_union_levelCompl a (Uᶜ ∪ W)).mpr
    ((Set.union_assoc (Uᶜ) W (baireLevelCompl a)).symm ▸ (hdom ▸ hfm1))

/-- The binary spread `2* = {a : List ℕ | ∀ x ∈ a, x = 0 ∨ x = 1}` of finite binary sequences. -/
def cantorSpread : Set (List ℕ) := {a | ∀ x ∈ a, x = 0 ∨ x = 1}
theorem cantorSpread_def : cantorSpread = {a | ∀ x ∈ a, x = 0 ∨ x = 1} := by rfl
@[simp, grind =] theorem mem_cantorSpread_iff {a : List ℕ} :
    a ∈ cantorSpread ↔ ∀ x ∈ a, x = 0 ∨ x = 1 := by rfl
private theorem decidable_mem_cantorSpread : ∀ a : List ℕ, a ∈ cantorSpread ∨ a ∉ cantorSpread
  | [] => .inl fun _ hx ↦ nomatch hx
  | x :: as =>
    have hx01 : (x = 0 ∨ x = 1) ∨ ¬ (x = 0 ∨ x = 1) := match decEq x 0, decEq x 1 with
      | isTrue h0, _ => .inl (.inl h0) | _, isTrue h1 => .inl (.inr h1)
      | isFalse h0, isFalse h1 => .inr fun h ↦ h.elim h0 h1
    hx01.elim (fun hx ↦ (decidable_mem_cantorSpread as).elim
      (fun has ↦ .inl fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hx) (has y))
      (fun hnas ↦ .inr fun h ↦ hnas fun y hy ↦ h y (List.mem_cons_of_mem x hy)))
      fun hnx ↦ .inr fun h ↦ hnx (h x List.mem_cons_self)
theorem isSpread_cantorSpread : IsSpread cantorSpread :=
  ⟨⟨[], fun _ hx ↦ nomatch hx⟩, decidable_mem_cantorSpread,
   fun _ _ ha ⟨r, hr⟩ x hx ↦ ha x (hr ▸ List.mem_append_left r hx),
   fun _ ha ↦ ⟨0, fun x hx ↦ (List.mem_append.mp hx).elim (ha x) (.inl ∘ List.mem_singleton.mp)⟩⟩

/-- The formal Cantor space: the spread positive topology associated with `cantorSpread`. -/
@[expose] def formalCantor : PositiveTopology.{0} := spreadPositiveTopology isSpread_cantorSpread
theorem formalCantor_def : formalCantor = spreadPositiveTopology isSpread_cantorSpread := rfl
@[simp] theorem formalCantor_carrier : (formalCantor : Type) = List ℕ := rfl
@[simp, grind =] theorem formalCantor_cov (a : List ℕ) (V : Set (List ℕ)) :
    formalCantor.cov a V ↔ spreadCov cantorSpread a V := Iff.rfl
@[simp, grind =] theorem formalCantor_pos (a : List ℕ) (V : Set (List ℕ)) :
    formalCantor.pos a V ↔ spreadPos cantorSpread a V := Iff.rfl
theorem hasMaxPositivity_formalCantor : HasMaxPositivity formalCantor :=
  hasMaxPositivity_spreadPositiveTopology isSpread_cantorSpread

/-- A subset `W : Set (List ℕ)` is a bar on `cantorSpread` if every binary choice sequence meets
`W`. -/
def IsCantorBar (W : Set (List ℕ)) : Prop :=
  ∀ α : ChoiceSequence, BelongsToSpread cantorSpread α → SetOverlaps α.carrier W
theorem isCantorBar_def (W : Set (List ℕ)) : IsCantorBar W ↔
    ∀ α : ChoiceSequence, BelongsToSpread cantorSpread α → SetOverlaps α.carrier W := by rfl
@[simp, grind =] theorem isCantorBar_iff {W : Set (List ℕ)} : IsCantorBar W ↔
    ∀ α : ChoiceSequence, BelongsToSpread cantorSpread α → SetOverlaps α.carrier W := by rfl

/-- Binary-inductive subset on `cantorSpread`: `a ++ [0] ∈ V` and `a ++ [1] ∈ V` imply `a ∈ V`. -/
def IsCantorInductiveSet (V : Set (List ℕ)) : Prop :=
  ∀ a ∈ cantorSpread, a ++ [0] ∈ V → a ++ [1] ∈ V → a ∈ V
theorem isCantorInductiveSet_def (V : Set (List ℕ)) :
    IsCantorInductiveSet V ↔ ∀ a ∈ cantorSpread, a ++ [0] ∈ V → a ++ [1] ∈ V → a ∈ V := by rfl
@[simp, grind =] theorem isCantorInductiveSet_iff {V : Set (List ℕ)} :
    IsCantorInductiveSet V ↔ ∀ a ∈ cantorSpread, a ++ [0] ∈ V → a ++ [1] ∈ V → a ∈ V := by rfl

/-- The monotone fan principle (fan theorem) for the binary spread `cantorSpread`. -/
def MonotoneFanPrinciple : Prop :=
  ∀ W V : Set (List ℕ), IsBaireMonotoneSet W → IsCantorBar W →
    IsCantorInductiveSet V → W ∩ cantorSpread ⊆ V → [] ∈ V
theorem monotoneFanPrinciple_def : MonotoneFanPrinciple ↔ ∀ W V, IsBaireMonotoneSet W →
    IsCantorBar W → IsCantorInductiveSet V → W ∩ cantorSpread ⊆ V → [] ∈ V := by rfl
@[simp, grind =] theorem monotoneFanPrinciple_iff : MonotoneFanPrinciple ↔ ∀ W V,
    IsBaireMonotoneSet W → IsCantorBar W → IsCantorInductiveSet V →
    W ∩ cantorSpread ⊆ V → [] ∈ V := by rfl

private theorem mem_of_baireStepCov_cantor {W V T : Set (List ℕ)} (hmono : IsBaireMonotoneSet W)
    (hind : IsCantorInductiveSet V) (hWV : W ∩ cantorSpread ⊆ V) {a : List ℕ}
    (hs : BaireStepCov a T) (hT : T ⊆ baireDown (cantorSpreadᶜ ∪ W)) (haC : a ∈ cantorSpread) :
    a ∈ V := by
  induction hs with
  | @mem x _ hx =>
    obtain ⟨b, hb, hbx⟩ := mem_baireDown_iff.mp (hT hx)
    exact hb.elim (fun h ↦ absurd (isSpread_cantorSpread.prefix_closed haC hbx) h)
      fun hbW ↦ hWV ⟨isBaireMonotoneSet_iff.mp hmono hbx hbW, haC⟩
  | @branch x _ _ ih =>
    have hx0 : x ++ [0] ∈ cantorSpread := mem_cantorSpread_iff.mpr fun y hy ↦
      (List.mem_append.mp hy).elim (mem_cantorSpread_iff.mp haC y) (.inl ∘ List.mem_singleton.mp)
    have hx1 : x ++ [1] ∈ cantorSpread := mem_cantorSpread_iff.mpr fun y hy ↦
      (List.mem_append.mp hy).elim (mem_cantorSpread_iff.mp haC y) (.inr ∘ List.mem_singleton.mp)
    exact hind x haC (ih 0 hT hx0) (ih 1 hT hx1)

/-- `MonotoneFanPrinciple` is equivalent to spatiality of `formalCantor`. -/
theorem monotoneFanPrinciple_iff_isSpatial_formalCantor :
    MonotoneFanPrinciple ↔ IsSpatial formalCantor := by
  constructor
  · intro hfan
    refine (isSpatial_def formalCantor).mpr fun (a : List ℕ) (U : Set (List ℕ)) haU ↦ ?_
    let W : Set (List ℕ) := baireDown (U ∪ baireLevelCompl a)
    let V : Set (List ℕ) := {x | BaireCov x (cantorSpreadᶜ ∪ (U ∪ baireLevelCompl a))}
    have hbar : IsCantorBar W := fun α hαC ↦ by
      obtain ⟨b, hbα, hlen⟩ := ChoiceSequence.exists_mem_length α a.length
      cases decEq a b with
      | isFalse hne =>
        exact ⟨b, hbα, subset_baireDown _ (.inr (mem_baireLevelCompl_iff.mpr ⟨hlen, hne⟩))⟩
      | isTrue heq =>
        obtain ⟨u, huα, huU⟩ := (idealPointPositiveTopology_cov (𝒮 := formalCantor) a U).mp haU
          ((idealPointSpreadEquiv isSpread_cantorSpread).symm ⟨α, hαC⟩) (heq ▸ hbα)
        exact ⟨u, huα, subset_baireDown _ (.inl huU)⟩
    have hind : IsCantorInductiveSet V := fun x _ h0 h1 ↦ .branch fun n ↦ by
      cases decEq n 0 with
      | isTrue hn => exact hn.symm ▸ h0
      | isFalse hn0 =>
        cases decEq n 1 with
        | isTrue hn => exact hn.symm ▸ h1
        | isFalse hn1 =>
          exact .mem (.inl fun hxC ↦ (mem_cantorSpread_iff.mp hxC n
            (List.mem_append_right x (List.mem_singleton.mpr rfl))).elim hn0 hn1)
    have hsub : W ∩ cantorSpread ⊆ V := fun _ hx ↦
      let ⟨b, hb, hbx⟩ := mem_baireDown_iff.mp hx.1; .le hbx (.mem (.inr hb))
    exact (baireCov_iff_nil_cov_union_levelCompl a (cantorSpreadᶜ ∪ U)).mpr
      ((Set.union_assoc (cantorSpreadᶜ) U (baireLevelCompl a)).symm ▸
        hfan W V (isBaireMonotoneSet_baireDown _) hbar hind hsub)
  · intro hsp W V hmono hbar hind hWV
    have hcovIp : (idealPointPositiveTopology formalCantor).cov ([] : List ℕ) W :=
      (idealPointPositiveTopology_cov (𝒮 := formalCantor) ([] : List ℕ) W).mpr fun α _ ↦
        hbar (idealPointSpreadEquiv isSpread_cantorSpread α).1
          (idealPointSpreadEquiv isSpread_cantorSpread α).2
    exact mem_of_baireStepCov_cantor hmono hind hWV
      ((baireCov_iff_baireStepCov_baireDown [] (cantorSpreadᶜ ∪ W)).mp
        ((isSpatial_def formalCantor).mp hsp ([] : List ℕ) W hcovIp))
      (Set.Subset.refl _) isSpread_cantorSpread.nil_mem

/-- `MonotoneFanPrinciple` is equivalent to `PointfreeContinuity formalCantor formalNat`. -/
theorem monotoneFanPrinciple_iff_pointfreeContinuity_formalCantor :
    MonotoneFanPrinciple ↔ PointfreeContinuity formalCantor formalNat :=
  monotoneFanPrinciple_iff_isSpatial_formalCantor.trans
    (pointfreeContinuity_spreadPositiveTopology_formalNat_iff_isSpatial isSpread_cantorSpread).symm

/-- Constructive derivation of `MonotoneFanPrinciple` from `MonotoneBarInduction`. -/
theorem MonotoneBarInduction.monotoneFanPrinciple (hmbi : MonotoneBarInduction) :
    MonotoneFanPrinciple :=
  monotoneFanPrinciple_iff_pointfreeContinuity_formalCantor.mpr
    ((hmbi.pointfreeContinuity hasMaxPositivity_formalNat).of_isSpread isSpread_cantorSpread)

end Papers.arxiv_1802_04512

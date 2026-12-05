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

public import Papers.arxiv_1802_04512.PointfreeContinuity

/-!
# Image Factorisation, Maximal Positivity, and Discrete Positive Topologies

This module formalizes the remainder of Section 2.4 (Example 2.21(2), image topologies `Im[s]` and
image factorisation, compatibility anti-monotonicity, and spatiality criteria for pointfree
continuity) together with the discrete positive topology `𝒟 S` and formal natural numbers `𝒩` from
the beginning of Section 3.2 of Tatsuji Kawai and Giovanni Sambin, *The principle of pointfree
continuity* (`arXiv:1802.04512v4`, LMCS 2019), constructively without `Classical.choice`:

1. **Pointless topology of surjections (`surjectionPositiveTopology`)**: Fox's positive topology of
   surjective functions `ℕ → Set ℕ`, proved constructively to have `[] ⋉ Set.univ` yet empty ideal
   point type `IsEmpty (IdealPoint surjectionPositiveTopology)`, refuting `PointfreeContinuity`.
2. **Image factorisation (`imageBasicTopology`, `formalMapImage`)**: Lemma 2.22(1)--(4), the image
   positive topology `Im[s]` of a formal map (Definition 2.23), Proposition 2.24 factorisation
   `𝒮 → Im[s] → 𝒯`, and Proposition 2.25 transfer of `PointfreeContinuity` along `𝒮 → Im[s]`.
3. **Maximal positivity and spatiality**: anti-monotonicity of compatibility in the cover
   (Lemma 2.26), automatic positivity reflection into codomains with greatest compatible positivity
   (Corollary 2.27), and `PointfreeContinuity 𝒮 𝒯` from `IsSpatial 𝒮` and `HasMaxPositivity 𝒯`
   (Proposition 2.28).
4. **Discrete positive topologies (`discretePositiveTopology`, `formalNat`)**: `𝒟 S` and `𝒩 = 𝒟 ℕ`
   (Definition 3.6), their greatest compatible positivity, and the singleton characterization of
   their ideal points.

## Main declarations

- `SurjCov`, `surjectionPositiveTopology`, `pos_nil_univ_surjectionPositiveTopology`,
  `isEmpty_idealPoint_surjectionPositiveTopology`,
  `not_pointfreeContinuity_surjectionPositiveTopology`
- `imageCov`, `imagePos`, `imageBasicTopology`, `imagePositiveTopologyOfFM23`,
  `isFormalMap_toImage_iff`, `isFormalMap_relId_fromImage_iff`, `formalMapImage`,
  `formalMapImage_factorisation`, `isFormalMap_formalMapImage_iff`,
  `PointfreeContinuity.of_formalMapImage`
- `isCompatiblePositivity_anti_cov`, `isFormalMap_of_hasMaxPositivity`,
  `IsSpatial.pointfreeContinuity`
- `discretePositiveTopology`, `hasMaxPositivity_discretePositiveTopology`,
  `isIdealPoint_discretePositiveTopology_iff`, `formalNat`, `hasMaxPositivity_formalNat`

## Source correspondence

- `ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`):
  - Example 2.21(2) (lines 1014--1021): `surjectionPositiveTopology`,
    `pos_nil_univ_surjectionPositiveTopology`,
    `isEmpty_idealPoint_surjectionPositiveTopology`,
    `not_pointfreeContinuity_surjectionPositiveTopology`.
  - Equation (`eq:Image`, lines 1038--1043) & Lemma 2.22 (`lem:Image`, lines 1044--1119):
    `imageCov`, `imagePos`, `imageBasicTopology`, `imagePositiveTopologyOfFM23`,
    `isFormalMap_toImage_iff`, `isFormalMap_relId_fromImage_iff`.
  - Definition 2.23 (`def:Image`, lines 1121--1125): `formalMapImage`.
  - Proposition 2.24 (`prop:ImageFact`, lines 1128--1132): `isFormalMap_toFormalMapImage`,
    `isFormalMap_fromFormalMapImage`, `formalMapImage_factorisation`.
  - Proposition 2.25 (`prop:ImagePoPC`, lines 1134--1158): `isFormalMap_formalMapImage_iff`,
    `PointfreeContinuity.of_formalMapImage`.
  - Lemma 2.26 (`lem:Compatibility`, lines 1186--1194): `isCompatiblePositivity_anti_cov`.
  - Corollary 2.27 (`col:MaxCoDomFormalMap`, lines 1196--1213): `isFormalMap_of_hasMaxPositivity`.
  - Proposition 2.28 (`prop:SpatImpCont`, lines 1215--1225): `IsSpatial.pointfreeContinuity`.
  - Definition 3.6 (Section 3.2, lines 1364--1382): `discretePositiveTopology`,
    `hasMaxPositivity_discretePositiveTopology`, `isIdealPoint_discretePositiveTopology_iff`,
    `formalNat`.
-/

public section

universe u v w

namespace Papers.arxiv_1802_04512

open CategoryTheory FormalTopology

/-! ### Example 2.21(2): Pointless positive topology of surjections `ℕ → Set ℕ` -/

section SurjectionCounterexample

/-- Inductively generated cover on finite approximations `List (Set ℕ)` for the geometric theory of
surjections `ℕ → Set ℕ`. -/
inductive SurjCov : List (Set ℕ) → Set (List (Set ℕ)) → Prop where
  /-- Reflexivity (`η`): membership implies covering. -/
  | mem {a : List (Set ℕ)} {U : Set (List (Set ℕ))} : a ∈ U → SurjCov a U
  /-- Monotonicity along extensions (`ζ`): if `b` is a prefix of `a` and `b ◁ U`, then `a ◁ U`. -/
  | le {a b : List (Set ℕ)} {U : Set (List (Set ℕ))} : b <+: a → SurjCov b U → SurjCov a U
  /-- Surjectivity onto `Y : Set ℕ`: `a` is covered by extensions `b` containing `Y`. -/
  | surj (Y : Set ℕ) {a : List (Set ℕ)} {U : Set (List (Set ℕ))} :
      (∀ b : List (Set ℕ), a <+: b → Y ∈ b → SurjCov b U) → SurjCov a U

theorem isBasicCover_surjCov : IsBasicCover SurjCov :=
  ⟨fun _ _ h ↦ SurjCov.mem h, fun {_ _ _} ha hUV ↦ by
    induction ha with
    | mem haU => exact hUV _ haU
    | le hba _ ih => exact SurjCov.le hba (ih hUV)
    | surj Y _ ih => exact SurjCov.surj Y fun b hab hYb ↦ ih b hab hYb hUV⟩

private theorem surjCov_convergent_inner {U V : Set (List (Set ℕ))} {u : List (Set ℕ)} (huU : u ∈ U)
    {w : List (Set ℕ)} (hwV : SurjCov w V) :
    ∀ {d : List (Set ℕ)}, u <+: d → w <+: d → SurjCov d (coverDown SurjCov U V) := by
  induction hwV with
  | mem hw =>
    intro d hud hwd
    exact SurjCov.mem ⟨u, huU, _, hw, SurjCov.le hud (SurjCov.mem rfl),
      SurjCov.le hwd (SurjCov.mem rfl)⟩
  | le hew _ ih =>
    intro d hud hwd
    exact ih hud (hew.trans hwd)
  | surj Y _ ih =>
    intro d hud hwd
    refine SurjCov.surj Y fun b hdb hYb ↦ ?_
    exact ih b (hwd.trans hdb) hYb (hud.trans hdb) List.prefix_rfl

private theorem surjCov_convergent_outer {U V : Set (List (Set ℕ))} {a : List (Set ℕ)}
    (haU : SurjCov a U) :
    ∀ {d : List (Set ℕ)}, a <+: d → SurjCov d V → SurjCov d (coverDown SurjCov U V) := by
  induction haU with
  | mem ha =>
    intro d had hdV
    exact surjCov_convergent_inner ha hdV had List.prefix_rfl
  | le hba _ ih =>
    intro d had hdV
    exact ih (hba.trans had) hdV
  | surj Y _ ih =>
    intro d had hdV
    refine SurjCov.surj Y fun b hdb hYb ↦ ?_
    exact ih b (had.trans hdb) hYb List.prefix_rfl (SurjCov.le hdb hdV)

theorem isConvergentCover_surjCov : IsConvergentCover SurjCov :=
  ⟨isBasicCover_surjCov, fun _ _ _ haU haV ↦ surjCov_convergent_outer haU List.prefix_rfl haV⟩

/-- Bundled convergent cover of surjections `ℕ → Set ℕ`. -/
@[expose] def surjectionConvergentCover : ConvergentCover.{0} where
  carrier := List (Set ℕ)
  cov := SurjCov
  isBasicCover := isBasicCover_surjCov
  convergent _ _ _ := isConvergentCover_surjCov.convergent

/-- Fox's pointless positive topology of surjections `ℕ → Set ℕ`, equipped with the greatest
positivity compatible with `SurjCov`. -/
@[expose] def surjectionPositiveTopology : PositiveTopology.{0} :=
  surjectionConvergentCover.toMaxPositiveTopology

theorem isSplittingSubset_univ_surjCov : IsSplittingSubset SurjCov Set.univ := by
  intro a _ U haU
  induction haU with
  | @mem x _ hx => exact ⟨x, trivial, hx⟩
  | le _ _ ih => exact ih trivial
  | @surj Y x _ _ ih =>
    exact ih (x ++ [Y]) (List.prefix_append x [Y])
      (List.mem_append_right x (List.mem_singleton.mpr rfl)) trivial

/-- In `surjectionPositiveTopology`, the empty prefix `[]` satisfies `[] ⋉ Set.univ`. -/
theorem pos_nil_univ_surjectionPositiveTopology :
    surjectionPositiveTopology.pos ([] : List (Set ℕ)) Set.univ :=
  ⟨Set.univ, Set.subset_univ _, isSplittingSubset_univ_surjCov, trivial⟩

private theorem prefix_of_prefix_append_cons_ne {α : Type*} {x y : α} (hxy : x ≠ y)
    {b d rest₀ rest₁ : List α} (h₀ : b <+: d ++ x :: rest₀) (h₁ : b <+: d ++ y :: rest₁) :
    b <+: d := by
  induction d generalizing b with
  | nil =>
    cases b with
    | nil => exact List.nil_prefix
    | cons z bs =>
      have hzx : z = x := (List.cons_prefix_cons.mp h₀).1
      have hzy : z = y := (List.cons_prefix_cons.mp h₁).1
      exact absurd (hzx.symm.trans hzy) hxy
  | cons u ds ih =>
    cases b with
    | nil => exact List.nil_prefix
    | cons z bs =>
      obtain ⟨rfl, h₀'⟩ := List.cons_prefix_cons.mp h₀
      obtain ⟨_, h₁'⟩ := List.cons_prefix_cons.mp h₁
      exact List.cons_prefix_cons.mpr ⟨rfl, ih h₀' h₁'⟩

private theorem prefix_of_surjCov {b d : List (Set ℕ)} {U : Set (List (Set ℕ))}
    (hd : SurjCov d U) (hU : ∀ u ∈ U, b <+: u) : b <+: d := by
  induction hd with
  | mem hdU => exact hU _ hdU
  | le hed _ ih => exact (ih hU).trans hed
  | @surj Y x _ _ ih =>
    have hne : (∅ : Set ℕ) ≠ Set.univ :=
      fun h ↦ absurd (Set.mem_univ 0) (h ▸ Set.notMem_empty 0)
    have h₀ : b <+: x ++ [∅, Y] := ih (x ++ [∅, Y]) (List.prefix_append x [∅, Y])
      (List.mem_append_right x (List.mem_cons_of_mem ∅ (List.mem_singleton.mpr rfl))) hU
    have h₁ : b <+: x ++ [Set.univ, Y] := ih (x ++ [Set.univ, Y])
      (List.prefix_append x [Set.univ, Y])
      (List.mem_append_right x (List.mem_cons_of_mem Set.univ (List.mem_singleton.mpr rfl))) hU
    exact prefix_of_prefix_append_cons_ne hne h₀ h₁

private theorem exists_getElem?_of_mem {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    ∃ n : ℕ, l[n]? = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := ih hmem
      exact ⟨n + 1, hn⟩

private theorem getElem?_eq_of_prefix {α : Type*} {b d : List α} (h : b <+: d) {n : ℕ} {x : α}
    (hbn : b[n]? = some x) : d[n]? = some x := by
  obtain ⟨rest, rfl⟩ := h
  rcases Nat.lt_or_ge n b.length with hlt | hge
  · rw [List.getElem?_append_left hlt]; exact hbn
  · rw [List.getElem?_eq_none hge] at hbn; cases hbn

/-- Constructive Cantor diagonalization showing `surjectionPositiveTopology` has no ideal points. -/
theorem isEmpty_idealPoint_surjectionPositiveTopology :
    IsEmpty (IdealPoint surjectionPositiveTopology) := by
  refine ⟨fun α ↦ ?_⟩
  let A : Set (List (Set ℕ)) := α.carrier
  have hcompat : ∀ {b₁ b₂ : List (Set ℕ)} {n : ℕ} {X₁ X₂ : Set ℕ},
      b₁ ∈ A → b₂ ∈ A → b₁[n]? = some X₁ → b₂[n]? = some X₂ → X₁ = X₂ := by
    intro b₁ b₂ n X₁ X₂ hb₁ hb₂ h₁ h₂
    obtain ⟨d, _, u₁, hu₁, u₂, hu₂, hdu₁, hdu₂⟩ := α.isIdealPoint.filtering hb₁ hb₂
    let dl : List (Set ℕ) := d
    have hp₁ : b₁ <+: dl :=
      prefix_of_surjCov hdu₁ fun u hu ↦
        Set.mem_singleton_iff.mp hu₁ ▸ Set.mem_singleton_iff.mp hu ▸ List.prefix_rfl
    have hp₂ : b₂ <+: dl :=
      prefix_of_surjCov hdu₂ fun u hu ↦
        Set.mem_singleton_iff.mp hu₂ ▸ Set.mem_singleton_iff.mp hu ▸ List.prefix_rfl
    have hd₁ : dl[n]? = some X₁ := getElem?_eq_of_prefix hp₁ h₁
    have hd₂ : dl[n]? = some X₂ := getElem?_eq_of_prefix hp₂ h₂
    exact Option.some.inj (hd₁.symm.trans hd₂)
  let D : Set ℕ := {n : ℕ | ∃ b : List (Set ℕ), b ∈ A ∧ ∃ X : Set ℕ, b[n]? = some X ∧ n ∉ X}
  obtain ⟨a₀, ha₀⟩ := α.nonempty
  have hcovD : surjectionPositiveTopology.cov a₀
      {b : List (Set ℕ) | (a₀ : List (Set ℕ)) <+: b ∧ D ∈ b} :=
    SurjCov.surj D fun b hab hDb ↦ SurjCov.mem ⟨hab, hDb⟩
  obtain ⟨b₀, hb₀α, _, hb₀D⟩ := α.isIdealPoint.splits ha₀ hcovD
  let b₀l : List (Set ℕ) := b₀
  obtain ⟨n, hbn⟩ := exists_getElem?_of_mem (l := b₀l) hb₀D
  have hnNotD : n ∉ D := by
    rintro ⟨b, hbα, X, hbX, hnX⟩
    have hXD : X = D := hcompat hbα hb₀α hbX hbn
    exact hnX (hXD ▸ ⟨b, hbα, X, hbX, hnX⟩)
  exact hnNotD ⟨b₀l, hb₀α, D, hbn, hnNotD⟩

/-- `PoPC_{𝒮, 𝒯}` fails for Fox's pointless positive topology of surjections and every `𝒯`. -/
theorem not_pointfreeContinuity_surjectionPositiveTopology (𝒯 : PositiveTopology.{v}) :
    ¬ PointfreeContinuity surjectionPositiveTopology 𝒯 :=
  not_pointfreeContinuity_of_isEmpty_idealPoint
    isEmpty_idealPoint_surjectionPositiveTopology
    ⟨[], pos_nil_univ_surjectionPositiveTopology⟩ 𝒯

end SurjectionCounterexample

/-! ### Section 2.4: Image topologies `Im[s]` and image factorisation -/

section ImageFactorisation

/-- Cover `b ◁_s V ↔ s⁻ {b} ◁_𝒮 s⁻ V` on the target of a relation `s : 𝒮 → T → Prop`. -/
def imageCov (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop)
    (b : T) (V : Set T) : Prop :=
  SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)

theorem imageCov_def (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop)
    (b : T) (V : Set T) :
    imageCov 𝒮 s b V ↔ SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V) := by rfl

theorem subsetCovers_imageCov_iff {𝒮 : PositiveTopology.{u}} {T : Type v} {s : 𝒮 → T → Prop}
    {U V : Set T} :
    SubsetCovers (imageCov 𝒮 s) U V ↔ SubsetCovers 𝒮.cov (relPreimage s U) (relPreimage s V) := by
  constructor
  · rintro h a ⟨b, hbU, hsab⟩
    exact h b hbU a ⟨b, rfl, hsab⟩
  · rintro h b hbU a ⟨b', hb', hsab⟩
    exact h a ⟨b, hbU, Set.mem_singleton_iff.mp hb' ▸ hsab⟩

/-- Positivity `b ⋉_s V ↔ s⁻ {b} ⋉_𝒮 s* V` on the target of a relation `s : 𝒮 → T → Prop`. -/
def imagePos (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop)
    (b : T) (V : Set T) : Prop :=
  SubsetPos 𝒮.pos (relPreimage s {b}) (relUniversalPreimage s V)

theorem imagePos_def (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop)
    (b : T) (V : Set T) :
    imagePos 𝒮 s b V ↔ SubsetPos 𝒮.pos (relPreimage s {b}) (relUniversalPreimage s V) := by rfl

theorem isBasicCover_imageCov (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop) :
    IsBasicCover (imageCov 𝒮 s) :=
  ⟨fun b _ hbV _ ⟨_, hb', hsab⟩ ↦ 𝒮.mem ⟨b, hbV, Set.mem_singleton_iff.mp hb' ▸ hsab⟩,
   fun {_ _ _} hbU hUV a hab ↦ 𝒮.trans (hbU a hab) (subsetCovers_imageCov_iff.mp hUV)⟩

theorem isPositivityRel_imagePos (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop) :
    IsPositivityRel (imagePos 𝒮 s) := by
  refine ⟨fun b V hp ↦ ?_, fun b V W hp hVW ↦ ?_⟩
  · obtain ⟨a, ⟨_, hb', hsab⟩, hpos⟩ := subsetPos_iff.mp hp
    exact mem_relUniversalPreimage.mp (𝒮.isPositivity.corefl hpos) b
      (Set.mem_singleton_iff.mp hb' ▸ hsab)
  · obtain ⟨a, hab, hpos⟩ := subsetPos_iff.mp hp
    refine subsetPos_iff.mpr ⟨a, hab, 𝒮.isPositivity.cotrans hpos fun a' ha' ↦ ?_⟩
    exact mem_relUniversalPreimage.mpr fun c hsac ↦
      hVW c (subsetPos_iff.mpr ⟨a', ⟨c, rfl, hsac⟩, ha'⟩)

theorem isCompatiblePositivity_imageCov_imagePos (𝒮 : PositiveTopology.{u}) {T : Type v}
    (s : 𝒮 → T → Prop) :
    IsCompatiblePositivity (imageCov 𝒮 s) (imagePos 𝒮 s) := by
  intro b V W hp hcov
  obtain ⟨a, hab, hpos⟩ := subsetPos_iff.mp hp
  obtain ⟨a', ⟨v, hvV, hsav⟩, hpos'⟩ := 𝒮.compatible a _ _ hpos (hcov a hab)
  exact ⟨v, hvV, subsetPos_iff.mpr ⟨a', ⟨v, rfl, hsav⟩, hpos'⟩⟩

/-- For any relation `s`, `Im[s] = (T, ◁_s, ⋉_s)` satisfies all axioms of a positive topology
except convergence (`↓`-right), i.e. forms a `BasicTopology`. -/
@[expose] def imageBasicTopology (𝒮 : PositiveTopology.{u}) {T : Type v} (s : 𝒮 → T → Prop) :
    BasicTopology.{v} where
  carrier := T
  cov := imageCov 𝒮 s
  isBasicCover := isBasicCover_imageCov 𝒮 s
  pos := imagePos 𝒮 s
  isPositivity := isPositivityRel_imagePos 𝒮 s
  compatible := isCompatiblePositivity_imageCov_imagePos 𝒮 s

/-- If `s` preserves binary common refinements and covers, then `imageCov 𝒮 s` is convergent. -/
theorem isConvergentCover_imageCov_of_fm23 {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop}
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) :
    IsConvergentCover (imageCov 𝒮 s) :=
  ⟨isBasicCover_imageCov 𝒮 s, fun {_ V W} hbV hbW a hab ↦ by
    have hconv : 𝒮.cov a (coverDown 𝒮.cov (relPreimage s V) (relPreimage s W)) :=
      𝒮.isConvergentCover.convergent (hbV a hab) (hbW a hab)
    have hdown : SubsetCovers 𝒮.cov
        (coverDown 𝒮.cov (relPreimage s V) (relPreimage s W))
        (relPreimage s (coverDown 𝒯.cov V W)) := by
      rintro a' ⟨a₁, ⟨v, hvV, hs₁⟩, a₂, ⟨w, hwW, hs₂⟩, ha'₁, ha'₂⟩
      have hmem : a' ∈ coverDown 𝒮.cov (relPreimage s {v}) (relPreimage s {w}) :=
        ⟨a₁, ⟨v, rfl, hs₁⟩, a₂, ⟨w, rfl, hs₂⟩, ha'₁, ha'₂⟩
      refine 𝒮.mono (relPreimage_mono s ?_) (hfm2 v w a' hmem)
      exact coverDown_mono (Set.singleton_subset_iff.mpr hvV) (Set.singleton_subset_iff.mpr hwW)
    have hsub : relPreimage s (coverDown 𝒯.cov V W) ⊆
        relPreimage s (coverDown (imageCov 𝒮 s) V W) := by
      rintro a' ⟨d, ⟨v, hvV, w, hwW, hdv, hdw⟩, hsad⟩
      exact ⟨d, ⟨v, hvV, w, hwW, hfm3 d {v} hdv, hfm3 d {w} hdw⟩, hsad⟩
    exact 𝒮.mono hsub (𝒮.trans hconv hdown)⟩

/-- Positive topology `Im[s]` associated with a relation `s` preserving binary common refinements
and covers. -/
@[expose] def imagePositiveTopologyOfFM23 {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop}
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) :
    PositiveTopology.{v} where
  carrier := 𝒯
  cov := imageCov 𝒮 s
  isBasicCover := isBasicCover_imageCov 𝒮 s
  convergent _ _ _ := (isConvergentCover_imageCov_of_fm23 hfm2 hfm3).convergent
  pos := imagePos 𝒮 s
  isPositivity := isPositivityRel_imagePos 𝒮 s
  compatible := isCompatiblePositivity_imageCov_imagePos 𝒮 s

@[simp] theorem imagePositiveTopologyOfFM23_cov {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {s : 𝒮 → 𝒯 → Prop}
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V))
    (b : 𝒯) (V : Set 𝒯) :
    (imagePositiveTopologyOfFM23 hfm2 hfm3).cov b V ↔ imageCov 𝒮 s b V := by rfl

@[simp] theorem imagePositiveTopologyOfFM23_pos {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {s : 𝒮 → 𝒯 → Prop}
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V))
    (b : 𝒯) (V : Set 𝒯) :
    (imagePositiveTopologyOfFM23 hfm2 hfm3).pos b V ↔ imagePos 𝒮 s b V := by rfl

/-- When `s` preserves binary common refinements and covers, `s : 𝒮 → Im[s]` is a formal map iff
the preimage of `Set.univ` covers `Set.univ`. -/
theorem isFormalMap_toImage_iff {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop}
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) :
    IsFormalMap 𝒮 (imagePositiveTopologyOfFM23 hfm2 hfm3) s ↔
      SubsetCovers 𝒮.cov Set.univ (relPreimage s Set.univ) := by
  let ℐ := imagePositiveTopologyOfFM23 hfm2 hfm3
  rw [isFormalMap_def 𝒮 ℐ s]
  refine ⟨fun h ↦ h.1, fun hfm1 ↦ ⟨hfm1, fun b c a ha ↦ ?_, fun b V hbV ↦ hbV, fun b V hp ↦ hp⟩⟩
  refine 𝒮.mono (fun a' ha' ↦ ?_) (hfm2 b c a ha)
  obtain ⟨d, ⟨b', hb', c', hc', hdb, hdc⟩, hsad⟩ := mem_relPreimage.mp ha'
  exact mem_relPreimage.mpr ⟨d, ⟨b, rfl, c, rfl,
    hfm3 d {b} (Set.mem_singleton_iff.mp hb' ▸ hdb),
    hfm3 d {c} (Set.mem_singleton_iff.mp hc' ▸ hdc)⟩, hsad⟩

/-- When `s` preserves binary common refinements and covers, `id_T : Im[s] → 𝒯` is a formal map iff
`s` reflects positivity along universal preimages. -/
theorem isFormalMap_relId_fromImage_iff {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop}
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) :
    IsFormalMap (imagePositiveTopologyOfFM23 hfm2 hfm3) 𝒯 (relId 𝒯) ↔
      ∀ (b : 𝒯) (V : Set 𝒯),
        SubsetPos 𝒮.pos (relPreimage s {b}) (relUniversalPreimage s V) → 𝒯.pos b V := by
  let ℐ := imagePositiveTopologyOfFM23 hfm2 hfm3
  rw [isFormalMap_def ℐ 𝒯 (relId 𝒯)]
  constructor
  · intro ⟨_, _, _, h4⟩ b V hp
    refine h4 b V (subsetPos_iff.mpr ⟨b, mem_relPreimage.mpr ⟨b, rfl, relId_apply.mpr rfl⟩, ?_⟩)
    obtain ⟨a, hab, hpos⟩ := subsetPos_iff.mp hp
    refine subsetPos_iff.mpr ⟨a, hab, 𝒮.isPositivity.mono (fun a' ha' ↦ ?_) hpos⟩
    refine mem_relUniversalPreimage.mpr fun c hsac ↦
      mem_relUniversalPreimage.mpr fun d hcd ↦ ?_
    exact (relId_apply.mp hcd) ▸ mem_relUniversalPreimage.mp ha' c hsac
  · intro hfm4
    refine ⟨fun b _ ↦ ℐ.mem (mem_relPreimage.mpr ⟨b, trivial, relId_apply.mpr rfl⟩),
      fun b c d hd ↦ ?_, fun b V hbV d hd ↦ ?_, fun b V hp ↦ ?_⟩
    · rcases hd with ⟨u₁, hu₁, u₂, hu₂, hdu₁, hdu₂⟩
      obtain ⟨w₁, hw₁, hu₁w₁⟩ := mem_relPreimage.mp hu₁
      obtain ⟨w₂, hw₂, hu₂w₂⟩ := mem_relPreimage.mp hu₂
      have heq₁ : u₁ = b := (relId_apply.mp hu₁w₁).trans (Set.mem_singleton_iff.mp hw₁)
      have heq₂ : u₂ = c := (relId_apply.mp hu₂w₂).trans (Set.mem_singleton_iff.mp hw₂)
      intro a had
      have ha₁ : 𝒮.cov a (relPreimage s {b}) := heq₁ ▸ hdu₁ a had
      have ha₂ : 𝒮.cov a (relPreimage s {c}) := heq₂ ▸ hdu₂ a had
      have hconv := 𝒮.isConvergentCover.convergent ha₁ ha₂
      refine 𝒮.mono (fun a' ha' ↦ ?_) (𝒮.trans hconv (hfm2 b c))
      obtain ⟨x, hx, hsax⟩ := mem_relPreimage.mp ha'
      exact mem_relPreimage.mpr ⟨x, mem_relPreimage.mpr ⟨x, hx, relId_apply.mpr rfl⟩, hsax⟩
    · obtain ⟨w, hw, hdw⟩ := mem_relPreimage.mp hd
      have hdb : d = b := (relId_apply.mp hdw).trans (Set.mem_singleton_iff.mp hw)
      intro a had
      have hab : a ∈ relPreimage s {b} := hdb ▸ had
      refine 𝒮.mono (fun a' ha' ↦ ?_) (hfm3 b V hbV a hab)
      obtain ⟨v, hvV, hsav⟩ := mem_relPreimage.mp ha'
      exact mem_relPreimage.mpr ⟨v, mem_relPreimage.mpr ⟨v, hvV, relId_apply.mpr rfl⟩, hsav⟩
    · obtain ⟨d, hd, hpos⟩ := subsetPos_iff.mp hp
      obtain ⟨w, hw, hdw⟩ := mem_relPreimage.mp hd
      have hdb : d = b := (relId_apply.mp hdw).trans (Set.mem_singleton_iff.mp hw)
      obtain ⟨a, had, hapos⟩ := subsetPos_iff.mp hpos
      refine hfm4 b V (subsetPos_iff.mpr ⟨a, hdb ▸ had, ?_⟩)
      refine 𝒮.isPositivity.mono (fun a' ha' ↦ mem_relUniversalPreimage.mpr fun c hsac ↦ ?_) hapos
      exact mem_relUniversalPreimage.mp (mem_relUniversalPreimage.mp ha' c hsac) c
        (relId_apply.mpr rfl)

/-- The image positive topology `Im[s]` of a formal map `s : 𝒮 → 𝒯`. -/
@[expose] def formalMapImage {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) : PositiveTopology.{v} :=
  imagePositiveTopologyOfFM23 hs.fm2 (fun _ _ hbV ↦ hs.fm3 hbV)

@[simp] theorem formalMapImage_cov {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) (b : 𝒯) (V : Set 𝒯) :
    (formalMapImage hs).cov b V ↔ imageCov 𝒮 s b V := by rfl

@[simp] theorem formalMapImage_pos {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) (b : 𝒯) (V : Set 𝒯) :
    (formalMapImage hs).pos b V ↔ imagePos 𝒮 s b V := by rfl

/-- Canonical corestriction formal map `s : 𝒮 → Im[s]` onto the image of `s`. -/
theorem isFormalMap_toFormalMapImage {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) :
    IsFormalMap 𝒮 (formalMapImage hs) s :=
  (isFormalMap_toImage_iff hs.fm2 (fun _ _ hbV ↦ hs.fm3 hbV)).mpr hs.fm1

/-- Canonical inclusion formal map `id_T : Im[s] → 𝒯` from the image of `s`. -/
theorem isFormalMap_fromFormalMapImage {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) :
    IsFormalMap (formalMapImage hs) 𝒯 (relId 𝒯) :=
  (isFormalMap_relId_fromImage_iff hs.fm2 (fun _ _ hbV ↦ hs.fm3 hbV)).mpr fun _ _ hp ↦ hs.fm4 hp

/-- Any formal map `s : 𝒮 → 𝒯` factors in `PTop` as `s : 𝒮 → Im[s]` followed by
`id_T : Im[s] → 𝒯`. -/
theorem formalMapImage_factorisation {𝒮 𝒯 : PTop.{u}} {s : 𝒮 → 𝒯 → Prop}
    (hs : IsFormalMap 𝒮 𝒯 s) :
    PTop.mkHom s hs =
      PTop.mkHom (𝒯 := formalMapImage hs) s (isFormalMap_toFormalMapImage hs) ≫
        PTop.mkHom (𝒮 := formalMapImage hs) (relId 𝒯) (isFormalMap_fromFormalMapImage hs) := by
  refine (PTop.hom_eq_iff hs (isFormalMap_relComp (isFormalMap_toFormalMapImage hs)
    (isFormalMap_fromFormalMapImage hs))).mpr ?_
  refine (formalMapEquiv_def 𝒮 𝒯 _ _).mpr fun a b ↦ ?_
  refine ⟨𝒮.mono fun x hx ↦ ?_, 𝒮.mono fun x hx ↦ ?_⟩
  · obtain ⟨y, hby, hsxy⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨y, hby, y, hsxy, relId_apply.mpr rfl⟩
  · obtain ⟨y, hby, z, hsxz, hzy⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨y, hby, (relId_apply.mp hzy) ▸ hsxz⟩

/-- A relation `s' : T → S' → Prop` is a formal map `Im[s] → 𝒮'` iff `s' ∘ s` is a formal map
`𝒮 → 𝒮'`. -/
theorem isFormalMap_formalMapImage_iff {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {𝒮' : PositiveTopology.{w}} {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s)
    (s' : 𝒯 → 𝒮' → Prop) :
    IsFormalMap (formalMapImage hs) 𝒮' s' ↔ IsFormalMap 𝒮 𝒮' (relComp s' s) := by
  refine ⟨fun hs' ↦ isFormalMap_relComp (𝒯 := formalMapImage hs) (isFormalMap_toFormalMapImage hs)
    hs', fun hcomp ↦ ?_⟩
  refine (isFormalMap_def (formalMapImage hs) 𝒮' s').mpr
    ⟨fun b _ a _ ↦ ?_, fun c₁ c₂ b hb a hab ↦ ?_, fun c W hcW b hb a hab ↦ ?_,
      fun c W hp ↦ ?_⟩
  · refine 𝒮.mono (fun x hx ↦ ?_) (hcomp.fm1 a trivial)
    obtain ⟨z, hz, y, hsxy, hs'yz⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨y, mem_relPreimage.mpr ⟨z, hz, hs'yz⟩, hsxy⟩
  · rcases hb with ⟨b₁, hb₁, b₂, hb₂, hbb₁, hbb₂⟩
    have ha₁ : 𝒮.cov a (relPreimage (relComp s' s) {c₁}) := by
      refine 𝒮.mono (fun a' ha' ↦ ?_) (hbb₁ a hab)
      obtain ⟨u, hu, hsau⟩ := mem_relPreimage.mp ha'
      obtain ⟨w, hw, hs'uw⟩ := mem_relPreimage.mp hb₁
      exact mem_relPreimage.mpr ⟨w, hw, u, hsau, Set.mem_singleton_iff.mp hu ▸ hs'uw⟩
    have ha₂ : 𝒮.cov a (relPreimage (relComp s' s) {c₂}) := by
      refine 𝒮.mono (fun a' ha' ↦ ?_) (hbb₂ a hab)
      obtain ⟨u, hu, hsau⟩ := mem_relPreimage.mp ha'
      obtain ⟨w, hw, hs'uw⟩ := mem_relPreimage.mp hb₂
      exact mem_relPreimage.mpr ⟨w, hw, u, hsau, Set.mem_singleton_iff.mp hu ▸ hs'uw⟩
    refine 𝒮.mono (fun x hx ↦ ?_)
      (𝒮.trans (𝒮.isConvergentCover.convergent ha₁ ha₂) (hcomp.fm2 c₁ c₂))
    obtain ⟨z, hz, y, hsxy, hs'yz⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨y, mem_relPreimage.mpr ⟨z, hz, hs'yz⟩, hsxy⟩
  · obtain ⟨c', hc', hs'bc⟩ := mem_relPreimage.mp hb
    obtain ⟨b', hb', hsab⟩ := mem_relPreimage.mp hab
    have hmem : a ∈ relPreimage (relComp s' s) {c} :=
      mem_relPreimage.mpr ⟨c', hc', b, Set.mem_singleton_iff.mp hb' ▸ hsab, hs'bc⟩
    refine 𝒮.mono (fun x hx ↦ ?_) (hcomp.fm3 hcW a hmem)
    obtain ⟨z, hz, y, hsxy, hs'yz⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨y, mem_relPreimage.mpr ⟨z, hz, hs'yz⟩, hsxy⟩
  · obtain ⟨b, hb, hpos⟩ := subsetPos_iff.mp hp
    obtain ⟨c', hc', hs'bc⟩ := mem_relPreimage.mp hb
    obtain ⟨a, hab, hapos⟩ := subsetPos_iff.mp hpos
    obtain ⟨b', hb', hsab⟩ := mem_relPreimage.mp hab
    refine hcomp.fm4 (subsetPos_iff.mpr
      ⟨a, mem_relPreimage.mpr ⟨c', hc', b, Set.mem_singleton_iff.mp hb' ▸ hsab, hs'bc⟩, ?_⟩)
    refine 𝒮.isPositivity.mono (fun x hx ↦ mem_relUniversalPreimage.mpr fun z hxz ↦ ?_) hapos
    obtain ⟨y, hsxy, hs'yz⟩ := hxz
    exact mem_relUniversalPreimage.mp (mem_relUniversalPreimage.mp hx y hsxy) z hs'yz

/-- For any formal map `s : 𝒮 → 𝒯` and positive topology `𝒮'`, `PointfreeContinuity 𝒮 𝒮'` implies
`PointfreeContinuity (formalMapImage hs) 𝒮'`. -/
theorem PointfreeContinuity.of_formalMapImage {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {𝒮' : PositiveTopology.{w}} {s : 𝒮 → 𝒯 → Prop}
    (hs : IsFormalMap 𝒮 𝒯 s) (hcont : PointfreeContinuity 𝒮 𝒮') :
    PointfreeContinuity (formalMapImage hs) 𝒮' := by
  refine (pointfreeContinuity_def (formalMapImage hs) 𝒮').mpr fun s' hm' ↦ ?_
  refine (isFormalMap_formalMapImage_iff hs s').mpr
    ((pointfreeContinuity_def 𝒮 𝒮').mp hcont (relComp s' s)
      ((mapsIdealPoints_def 𝒮 𝒮' (relComp s' s)).mpr fun α ↦ ?_))
  have hα : IsIdealPoint (formalMapImage hs) (relImage s α.carrier) :=
    (mapsIdealPoints_def 𝒮 (formalMapImage hs) s).mp
      (isFormalMap_toFormalMapImage hs).mapsIdealPoints α
  have hEq : relImage (relComp s' s) α.carrier = relImage s' (relImage s α.carrier) := by
    ext c; simp only [mem_relImage]
    exact ⟨fun ⟨a, ha, b, hsab, hs'bc⟩ ↦ ⟨b, ⟨a, ha, hsab⟩, hs'bc⟩,
      fun ⟨b, ⟨a, ha, hsab⟩, hs'bc⟩ ↦ ⟨a, ha, b, hsab, hs'bc⟩⟩
  rw [hEq]
  exact (mapsIdealPoints_def (formalMapImage hs) 𝒮' s').mp hm' ⟨relImage s α.carrier, hα⟩

end ImageFactorisation

/-! ### Section 2.4: Compatibility anti-monotonicity, greatest positivity, and spatiality -/

section MaximalPositivityAndSpatiality

/-- If `cov' ≤ cov` and `pos` is compatible with `cov`, then `pos` is compatible with `cov'`. -/
theorem isCompatiblePositivity_anti_cov {S : Type u} {cov cov' pos : S → Set S → Prop}
    (hle : ∀ (a : S) (U : Set S), cov' a U → cov a U) (hcomp : IsCompatiblePositivity cov pos) :
    IsCompatiblePositivity cov' pos :=
  fun a U V hp hc ↦ hcomp a U V hp (hle a U hc)

/-- If `s` preserves `Set.univ`, binary common refinements, and covers, and `𝒯` has the greatest
positivity compatible with its cover, then `s` is a formal map `𝒮 → 𝒯`. -/
theorem isFormalMap_of_hasMaxPositivity {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hmax : HasMaxPositivity 𝒯)
    (hfm1 : SubsetCovers 𝒮.cov Set.univ (relPreimage s Set.univ))
    (hfm2 : ∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})))
    (hfm3 : ∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) :
    IsFormalMap 𝒮 𝒯 s := by
  refine (isFormalMap_def 𝒮 𝒯 s).mpr ⟨hfm1, hfm2, hfm3, fun b V hp ↦ ?_⟩
  have hcomp : IsCompatiblePositivity 𝒯.cov (imagePos 𝒮 s) :=
    isCompatiblePositivity_anti_cov hfm3 (isCompatiblePositivity_imageCov_imagePos 𝒮 s)
  exact (hasMaxPositivity_def 𝒯).mp hmax b V
    (le_maxPositivityRel (isPositivityRel_imagePos 𝒮 s) hcomp hp)

/-- If `𝒮` is spatial and `𝒯` has the greatest positivity compatible with its cover, then
`PointfreeContinuity 𝒮 𝒯` holds. -/
theorem IsSpatial.pointfreeContinuity {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    (hS : IsSpatial 𝒮) (hT : HasMaxPositivity 𝒯) : PointfreeContinuity 𝒮 𝒯 := by
  refine (pointfreeContinuity_def 𝒮 𝒯).mpr fun s hm ↦ ?_
  have hScov := (isSpatial_def 𝒮).mp hS
  have hIp : IsFormalMap (idealPointPositiveTopology 𝒮) 𝒯 s := (equiContOp_iff 𝒮 𝒯 s).2.mp hm
  have hdownSub : ∀ U V : Set 𝒮,
      coverDown 𝒮.cov U V ⊆ coverDown (idealPointPositiveTopology 𝒮).cov U V :=
    fun _ _ _ ⟨a₁, ha₁, a₂, ha₂, h₁, h₂⟩ ↦
      ⟨a₁, ha₁, a₂, ha₂, cov_idealPointPositiveTopology_of_cov h₁,
        cov_idealPointPositiveTopology_of_cov h₂⟩
  exact isFormalMap_of_hasMaxPositivity hT
    (fun a ha ↦ hScov a _ (hIp.fm1 a ha))
    (fun b c a ha ↦ hScov a _ (hIp.fm2 b c a (hdownSub _ _ ha)))
    (fun b V hbV a ha ↦ hScov a _ (hIp.fm3 hbV a ha))

end MaximalPositivityAndSpatiality

/-! ### Section 3.2: Discrete positive topologies `𝒟 S` and formal natural numbers `𝒩` -/

section DiscretePositiveTopology

/-- The discrete positive topology `𝒟 S = (S, ∈, ∈)` on a type `S`. -/
@[expose] def discretePositiveTopology (S : Type u) : PositiveTopology.{u} where
  carrier := S
  cov a U := a ∈ U
  isBasicCover := ⟨fun _ _ h ↦ h, fun _ _ _ ha hUV ↦ hUV _ ha⟩
  convergent a _ _ haU haV := ⟨a, haU, a, haV, rfl, rfl⟩
  pos a U := a ∈ U
  isPositivity := ⟨fun _ _ h ↦ h, fun _ _ _ ha hVW ↦ hVW _ ha⟩
  compatible a _ _ haV haU := ⟨a, haU, haV⟩

@[simp] theorem discretePositiveTopology_carrier (S : Type u) :
    (discretePositiveTopology S : Type u) = S := by rfl

@[simp, grind =] theorem discretePositiveTopology_cov {S : Type u} (a : S) (U : Set S) :
    (discretePositiveTopology S).cov a U ↔ a ∈ U := by rfl

@[simp, grind =] theorem discretePositiveTopology_pos {S : Type u} (a : S) (U : Set S) :
    (discretePositiveTopology S).pos a U ↔ a ∈ U := by rfl

@[simp] theorem coverDown_discretePositiveTopology_singleton {S : Type u} (x y : S) :
    coverDown (discretePositiveTopology S).cov {x} {y} = ({x} ∩ {y} : Set S) := by
  ext z
  simp only [mem_coverDown_iff]
  exact ⟨fun ⟨u, hu, v, hv, hzu, hzv⟩ ↦
      ⟨(Set.mem_singleton_iff.mp hzu).trans (Set.mem_singleton_iff.mp hu),
       (Set.mem_singleton_iff.mp hzv).trans (Set.mem_singleton_iff.mp hv)⟩,
    fun ⟨hzx, hzy⟩ ↦ ⟨x, rfl, y, rfl, hzx, hzy⟩⟩

/-- `discretePositiveTopology S` has the greatest positivity compatible with its cover. -/
theorem hasMaxPositivity_discretePositiveTopology (S : Type u) :
    HasMaxPositivity (discretePositiveTopology S) :=
  (hasMaxPositivity_def (discretePositiveTopology S)).mpr fun _ _ ⟨_, hWV, _, haW⟩ ↦ hWV haW

/-- Ideal points of `discretePositiveTopology S` are precisely the singletons `{x}` of `S`. -/
theorem isIdealPoint_discretePositiveTopology_iff {S : Type u} (α : Set S) :
    IsIdealPoint (discretePositiveTopology S) α ↔ ∃ x : S, α = {x} := by
  constructor
  · intro h
    obtain ⟨x, hxα⟩ := h.nonempty
    refine ⟨x, Set.Subset.antisymm (fun y hyα ↦ ?_) (Set.singleton_subset_iff.mpr hxα)⟩
    obtain ⟨z, _, u, hu, v, hv, hzu, hzv⟩ := h.filtering hyα hxα
    have hzy : z = y := (Set.mem_singleton_iff.mp hzu).trans (Set.mem_singleton_iff.mp hu)
    have hzx : z = x := (Set.mem_singleton_iff.mp hzv).trans (Set.mem_singleton_iff.mp hv)
    exact Set.mem_singleton_iff.mpr (hzy.symm.trans hzx)
  · rintro ⟨x, rfl⟩
    refine (isIdealPoint_def (discretePositiveTopology S) {x}).mpr
      ⟨⟨x, rfl, rfl⟩, fun a ha b hb ↦ ?_, fun a ha U haU ↦ ⟨a, ha, haU⟩,
        fun a ha V hV ↦ hV ha⟩
    exact ⟨x, rfl, a, rfl, b, rfl,
      Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp ha).symm,
      Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp hb).symm⟩

/-- The formal topology of natural numbers `𝒩 = 𝒟 ℕ`. -/
@[expose] def formalNat : PositiveTopology.{0} := discretePositiveTopology ℕ

@[simp] theorem formalNat_carrier : (formalNat : Type) = ℕ := by rfl

@[simp, grind =] theorem formalNat_cov (n : ℕ) (U : Set ℕ) :
    formalNat.cov n U ↔ n ∈ U := by rfl

@[simp, grind =] theorem formalNat_pos (n : ℕ) (U : Set ℕ) :
    formalNat.pos n U ↔ n ∈ U := by rfl

theorem hasMaxPositivity_formalNat : HasMaxPositivity formalNat :=
  hasMaxPositivity_discretePositiveTopology ℕ

theorem isIdealPoint_formalNat_iff (α : Set ℕ) :
    IsIdealPoint formalNat α ↔ ∃ n : ℕ, α = {n} :=
  isIdealPoint_discretePositiveTopology_iff α

/-- Transfer `PointfreeContinuity` backward along a bijection between discrete bases. -/
theorem pointfreeContinuity_discretePositiveTopology_of_equiv {𝒮 : PositiveTopology.{w}}
    {S : Type u} {T : Type v} (e : S ≃ T)
    (h : PointfreeContinuity 𝒮 (discretePositiveTopology T)) :
    PointfreeContinuity 𝒮 (discretePositiveTopology S) := by
  refine (pointfreeContinuity_def 𝒮 (discretePositiveTopology S)).mpr
    fun (s : 𝒮 → S → Prop) hm ↦ ?_
  let s' : 𝒮 → T → Prop := fun a t ↦ s a (e.symm t)
  have hm' : MapsIdealPoints 𝒮 (discretePositiveTopology T) s' :=
    (mapsIdealPoints_def 𝒮 (discretePositiveTopology T) s').mpr fun α ↦ by
      obtain ⟨x, hx⟩ := (isIdealPoint_discretePositiveTopology_iff (relImage s α.carrier)).mp
        ((mapsIdealPoints_def 𝒮 (discretePositiveTopology S) s).mp hm α)
      refine (isIdealPoint_discretePositiveTopology_iff (relImage s' α.carrier)).mpr ⟨e x, ?_⟩
      ext t; constructor
      · rintro ⟨a, ha, hsat⟩
        have hmem : e.symm t ∈ relImage s α.carrier := mem_relImage.mpr ⟨a, ha, hsat⟩
        have hxeq : e.symm t = x := by rw [hx] at hmem; exact Set.mem_singleton_iff.mp hmem
        exact Set.mem_singleton_iff.mpr ((e.apply_symm_apply t).symm.trans (congrArg e hxeq))
      · intro ht
        have hxmem : x ∈ relImage s α.carrier := by rw [hx]; rfl
        obtain ⟨a, ha, hsax⟩ := mem_relImage.mp hxmem
        refine mem_relImage.mpr ⟨a, ha, ?_⟩
        change s a (e.symm t)
        rw [Set.mem_singleton_iff.mp ht, e.symm_apply_apply]
        exact hsax
  have hs' : IsFormalMap 𝒮 (discretePositiveTopology T) s' :=
    (pointfreeContinuity_def 𝒮 (discretePositiveTopology T)).mp h s' hm'
  refine (isFormalMap_def 𝒮 (discretePositiveTopology S) s).mpr
    ⟨fun a ha ↦ ?_, fun (b c : S) a ha ↦ ?_, fun (b : S) (V : Set S) hbV a ha ↦ ?_,
      fun (b : S) (V : Set S) hp ↦ ?_⟩
  · refine 𝒮.mono (fun x hx ↦ ?_) (hs'.fm1 a ha)
    obtain ⟨t, _, hxt⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨e.symm t, trivial, hxt⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, haa₁, haa₂⟩ := mem_coverDown_iff.mp ha
    obtain ⟨b', hb', hsb'⟩ := mem_relPreimage.mp ha₁
    obtain ⟨c', hc', hsc'⟩ := mem_relPreimage.mp ha₂
    have ha₁' : a₁ ∈ relPreimage s' {e b} := mem_relPreimage.mpr
      ⟨e b, rfl, show s a₁ (e.symm (e b)) from
        (e.symm_apply_apply b).symm ▸ (Set.mem_singleton_iff.mp hb' ▸ hsb')⟩
    have ha₂' : a₂ ∈ relPreimage s' {e c} := mem_relPreimage.mpr
      ⟨e c, rfl, show s a₂ (e.symm (e c)) from
        (e.symm_apply_apply c).symm ▸ (Set.mem_singleton_iff.mp hc' ▸ hsc')⟩
    refine 𝒮.mono (fun x hx ↦ ?_) (hs'.fm2 (e b) (e c) a ⟨a₁, ha₁', a₂, ha₂', haa₁, haa₂⟩)
    obtain ⟨t, ⟨u, hu, v, hv, htu, htv⟩, hxt⟩ := mem_relPreimage.mp hx
    have htb : t = e b :=
      (Set.mem_singleton_iff.mp ((discretePositiveTopology_cov t {u}).mp htu)).trans
        (Set.mem_singleton_iff.mp hu)
    have htc : t = e c :=
      (Set.mem_singleton_iff.mp ((discretePositiveTopology_cov t {v}).mp htv)).trans
        (Set.mem_singleton_iff.mp hv)
    have hbc : b = c := e.injective (htb.symm.trans htc)
    exact mem_relPreimage.mpr ⟨b, ⟨b, rfl, c, rfl, rfl, hbc ▸ rfl⟩,
      (e.symm_apply_apply b) ▸ (htb ▸ hxt)⟩
  · obtain ⟨b', hb', hsb'⟩ := mem_relPreimage.mp ha
    have ha' : a ∈ relPreimage s' {e b} := mem_relPreimage.mpr
      ⟨e b, rfl, show s a (e.symm (e b)) from
        (e.symm_apply_apply b).symm ▸ (Set.mem_singleton_iff.mp hb' ▸ hsb')⟩
    refine 𝒮.mono (fun x hx ↦ ?_) (hs'.fm3 (b := e b) (V := e '' V) ⟨b, hbV, rfl⟩ a ha')
    obtain ⟨t, ⟨y, hyV, rfl⟩, hxt⟩ := mem_relPreimage.mp hx
    exact mem_relPreimage.mpr ⟨y, hyV, (e.symm_apply_apply y) ▸ hxt⟩
  · obtain ⟨a, ha, hapos⟩ := subsetPos_iff.mp hp
    obtain ⟨b', hb', hsb'⟩ := mem_relPreimage.mp ha
    have ha' : a ∈ relPreimage s' {e b} := mem_relPreimage.mpr
      ⟨e b, rfl, show s a (e.symm (e b)) from
        (e.symm_apply_apply b).symm ▸ (Set.mem_singleton_iff.mp hb' ▸ hsb')⟩
    have hp' : SubsetPos 𝒮.pos (relPreimage s' {e b}) (relUniversalPreimage s' (e '' V)) :=
      subsetPos_iff.mpr ⟨a, ha', 𝒮.isPositivity.mono (fun x hx ↦
        mem_relUniversalPreimage.mpr fun t hxt ↦
          ⟨e.symm t, mem_relUniversalPreimage.mp hx (e.symm t) hxt, e.apply_symm_apply t⟩) hapos⟩
    obtain ⟨y, hyV, hy⟩ := hs'.fm4 hp'
    exact e.injective hy ▸ hyV

/-- Transfer `PointfreeContinuity` from `discretePositiveTopology (ULift.{v} ℕ)` to `formalNat`. -/
theorem pointfreeContinuity_formalNat_of_ulift {𝒮 : PositiveTopology.{w}}
    (h : PointfreeContinuity 𝒮 (discretePositiveTopology (ULift.{v} ℕ))) :
    PointfreeContinuity 𝒮 formalNat :=
  pointfreeContinuity_discretePositiveTopology_of_equiv Equiv.ulift.symm h

end DiscretePositiveTopology

end Papers.arxiv_1802_04512

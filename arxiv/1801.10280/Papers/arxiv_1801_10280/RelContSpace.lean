module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.CanonicalRep

/-!
# Spaces of Relatively Continuous Functions, Variance, Evaluation, and `δ_dist^>`

This module formalizes the relatively continuous function spaces `C_Z(δ_X, δ_Y)` (`RelCont`),
their representations `δ_{cZ}` (`relContRep`), Lemma 3 (variance lemma, Section 2, L734–830),
Lemma 4 (evaluation, Section 2, L839–868), and the closed-set distance representation
`δ_dist^>` (`ComputableMetricSpace.distGreaterRep`) from Robert Kenny, *"Dugundji systems and a
retract characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`).

## Main declarations

- `Papers.arxiv_1801_10280.RelCont`, `Papers.arxiv_1801_10280.relContRep`:
  `C_Z(δ_X, δ_Y)` and its representation `δ_{cZ} = [δ_X → δ_Y]_Z`.
- `Papers.arxiv_1801_10280.TotCont`, `Papers.arxiv_1801_10280.totContRep`:
  `C(δ_X, δ_Y) = C_{X}(δ_X, δ_Y)` and `[δ_X → δ_Y]`.
- `Papers.arxiv_1801_10280.RelCont.mono`,
  `Papers.arxiv_1801_10280.isComputableMap_relCont_mono`: Lemma 3 (Section 2, L734–830).
- `Papers.arxiv_1801_10280.relContEval`,
  `Papers.arxiv_1801_10280.isComputableMap_relContEval`: Lemma 4 (Section 2, L839–868).
- `Papers.arxiv_1801_10280.ComputableMetricSpace.distGreaterRep`,
  `Papers.arxiv_1801_10280.ComputableMetricSpace.rangeDistRep`: `δ_dist^>` and
  `δ_range ⊓ δ_dist^>`.

## Source correspondence

- `short5crev2.tex`, Section 2:
  - L650–653: `ComputableMetricSpace.distGreaterRep`, `ComputableMetricSpace.rangeDistRep`.
  - Lemma 3 (L719–830): `RelCont`, `relContRep`, `TotCont`, `totContRep`, `RelCont.mono`,
    `isComputableMap_relCont_mono`.
  - Lemma 4 (L839–868): `relContEval`, `isComputableMap_relContEval`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Spaces of relatively continuous partial functions `C_Z(δ_X, δ_Y)` and `δ_{cZ}` -/

section RelCont

/-- The space `C_Z(δ_X, δ_Y)` of `(δ_X, δ_Y)`-continuous partial functions `f : X →. Y` whose
domain `f.Dom` belongs to `Z ⊆ P(X)` (Section 2, L726–727). -/
abbrev RelCont {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (Z : Set X → Prop) :=
  {f : X →. Y // IsContinuousMap δX δY f ∧ Z f.Dom}

private theorem relCont_eq_of_realizer_and_dom {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {Z : Set X → Prop} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    {f g : RelCont δX δY Z} (hf : IsRealizer δX δY f.1 F) (hg : IsRealizer δX δY g.1 F)
    (hdom : f.1.Dom = g.1.Dom) : f = g := by
  refine Subtype.ext (PFun.ext fun x y ↦ ?_)
  obtain ⟨r, hxr⟩ := δX.exists_mem x
  constructor
  · intro hyf
    have hxg : (g.1 x).Dom := by
      have hxf : x ∈ f.1.Dom := Part.dom_iff_mem.mpr ⟨y, hyf⟩
      rwa [hdom] at hxf
    obtain ⟨s₁, hs₁, hy₁⟩ := isRealizer_iff.mp hf hxr hyf
    obtain ⟨s₂, hs₂, hy₂⟩ := isRealizer_iff.mp hg hxr (Part.get_mem hxg)
    have hs : s₁ = s₂ := Part.mem_unique hs₁ hs₂
    have hy : y = (g.1 x).get hxg := Part.mem_unique hy₁ (hs ▸ hy₂)
    exact hy ▸ Part.get_mem hxg
  · intro hyg
    have hxf : (f.1 x).Dom := by
      have hxg : x ∈ g.1.Dom := Part.dom_iff_mem.mpr ⟨y, hyg⟩
      rwa [← hdom] at hxg
    obtain ⟨s₁, hs₁, hy₁⟩ := isRealizer_iff.mp hg hxr hyg
    obtain ⟨s₂, hs₂, hy₂⟩ := isRealizer_iff.mp hf hxr (Part.get_mem hxf)
    have hs : s₁ = s₂ := Part.mem_unique hs₁ hs₂
    have hy : y = (f.1 x).get hxf := Part.mem_unique hy₁ (hs ▸ hy₂)
    exact hy ▸ Part.get_mem hxf

/-- Representation `δ_{cZ} = [δ_X → δ_Y]_Z` of `RelCont δX δY Z` (Section 2, L728–729):
`⟨p, q⟩` names `f` iff `eta p` is a `(δ_X, δ_Y)`-realizer of `f` and `q` is a `δ_Z`-name of
`f.Dom`. -/
noncomputable def relContRep {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    Representation (RelCont δX δY Z) where
  toPFun w :=
    ⟨∃ f : RelCont δX δY Z,
      IsRealizer δX δY f.1 (eta (evenSubseq w)).1 ∧
      ⟨f.1.Dom, f.2.2⟩ ∈ δZ (oddSubseq w),
      fun h ↦ Classical.choose h⟩
  surjective f := by
    obtain ⟨F, hF_cont, hF_real⟩ := isContinuousMap_iff.mp f.2.1
    obtain ⟨p, hp⟩ := eta_surjective ⟨F, isBaireContGDelta_iff_isType2Continuous.mpr hF_cont⟩
    obtain ⟨q, hq⟩ := δZ.exists_mem ⟨f.1.Dom, f.2.2⟩
    have hp_eq : (eta p).1 = F := congrArg Subtype.val hp
    have hdom : ∃ g : RelCont δX δY Z,
        IsRealizer δX δY g.1 (eta (evenSubseq (interleaveSeq p q))).1 ∧
        ⟨g.1.Dom, g.2.2⟩ ∈ δZ (oddSubseq (interleaveSeq p q)) :=
      ⟨f, by simpa [hp_eq] using hF_real, by simpa using hq⟩
    refine ⟨interleaveSeq p q, hdom, ?_⟩
    have hspec := Classical.choose_spec hdom
    have hd_eq : (Classical.choose hdom).1.Dom = f.1.Dom :=
      congrArg Subtype.val (Part.mem_unique hspec.2 (by simpa using hq))
    exact relCont_eq_of_realizer_and_dom hspec.1 (by simpa [hp_eq] using hF_real) hd_eq

/-- Membership characterization for `relContRep`. -/
@[simp] theorem mem_relContRep_iff {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {Z : Set X → Prop} {δZ : Representation {S : Set X // Z S}}
    {w : ℕ → ℕ} {f : RelCont δX δY Z} :
    f ∈ relContRep δX δY δZ w ↔
      IsRealizer δX δY f.1 (eta (evenSubseq w)).1 ∧
      ⟨f.1.Dom, f.2.2⟩ ∈ δZ (oddSubseq w) := by
  change (∃ h : ∃ g : RelCont δX δY Z,
      IsRealizer δX δY g.1 (eta (evenSubseq w)).1 ∧
      ⟨g.1.Dom, g.2.2⟩ ∈ δZ (oddSubseq w), Classical.choose h = f) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hf
    have hdom : ∃ g : RelCont δX δY Z,
        IsRealizer δX δY g.1 (eta (evenSubseq w)).1 ∧
        ⟨g.1.Dom, g.2.2⟩ ∈ δZ (oddSubseq w) := ⟨f, hf⟩
    have hspec := Classical.choose_spec hdom
    have hd_eq : (Classical.choose hdom).1.Dom = f.1.Dom :=
      congrArg Subtype.val (Part.mem_unique hspec.2 hf.2)
    exact ⟨hdom, relCont_eq_of_realizer_and_dom hspec.1 hf.1 hd_eq⟩

/-- Trivial total representation of the singleton `{X} ⊆ P(X)` used in `C(δ_X, δ_Y)` (L731–732). -/
def univSetRep (X : Type*) : Representation {S : Set X // S = Set.univ} :=
  Representation.ofTotal (fun _ ↦ ⟨Set.univ, rfl⟩) fun ⟨_, hS⟩ ↦
    ⟨fun _ ↦ 0, Subtype.ext hS.symm⟩

/-- Membership characterization for `univSetRep`. -/
@[simp] theorem mem_univSetRep_iff {X : Type*} {p : ℕ → ℕ} {S : {S : Set X // S = Set.univ}} :
    S ∈ univSetRep X p := by
  have h : (univSetRep X).IsName p S ↔ (⟨Set.univ, rfl⟩ : {S : Set X // S = Set.univ}) = S :=
    Representation.isName_ofTotal_iff _ _
  exact h.mpr (Subtype.ext S.2.symm)

/-- The space `C(δ_X, δ_Y) := C_{{X}}(δ_X, δ_Y)` of `(δ_X, δ_Y)`-continuous functions with domain
`X` (Section 2, L731–732). -/
abbrev TotCont {X Y : Type*} (δX : Representation X) (δY : Representation Y) :=
  RelCont δX δY (· = Set.univ)

/-- Representation `[δ_X → δ_Y]` of `TotCont δX δY` (Section 2, L731–732). -/
noncomputable def totContRep {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    Representation (TotCont δX δY) :=
  relContRep δX δY (univSetRep X)

/-- Definitional equality for `totContRep`. -/
theorem totContRep_def {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    totContRep δX δY = relContRep δX δY (univSetRep X) := by rfl

/-- Membership characterization for `totContRep`. -/
@[simp] theorem mem_totContRep_iff {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {w : ℕ → ℕ} {f : TotCont δX δY} :
    f ∈ totContRep δX δY w ↔ IsRealizer δX δY f.1 (eta (evenSubseq w)).1 := by
  rw [totContRep_def, mem_relContRep_iff]
  exact and_iff_left mem_univSetRep_iff

/-- Convert a total `(δ_X, δ_Y)`-continuous function `g : X → Y` into an element of
`TotCont δX δY`. -/
def TotCont.ofTotal {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    (g : X → Y) (hg : IsContinuousMap δX δY (g : X →. Y)) : TotCont δX δY :=
  ⟨(g : X →. Y), hg, Set.ext fun _ ↦ iff_of_true trivial trivial⟩

/-- Underlying partial function of `TotCont.ofTotal`. -/
@[simp] theorem TotCont.ofTotal_val {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    (g : X → Y) (hg : IsContinuousMap δX δY (g : X →. Y)) :
    (TotCont.ofTotal g hg).1 = (g : X →. Y) := by rfl

/-- Evaluate a `TotCont δX δY` element totally at `x : X`. -/
noncomputable def TotCont.apply {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    (f : TotCont δX δY) (x : X) : Y :=
  (f.1 x).get (by
    have hx : x ∈ f.1.Dom := by rw [f.2.2]; exact Set.mem_univ x
    exact hx)

/-- `TotCont.apply` belongs to `f.1 x`. -/
theorem TotCont.apply_mem {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    (f : TotCont δX δY) (x : X) : f.apply x ∈ f.1 x :=
  Part.get_mem _

/-- Evaluation of `TotCont.ofTotal g hg` at `x` equals `g x`. -/
@[simp] theorem TotCont.apply_ofTotal {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} (g : X → Y) (hg : IsContinuousMap δX δY (g : X →. Y)) (x : X) :
    (TotCont.ofTotal g hg).apply x = g x :=
  Part.mem_unique (TotCont.apply_mem _ x) (Part.mem_some _)

/-- Membership in `f.1 x` for `f : TotCont δX δY` equals `f.apply x = y`. -/
@[simp] theorem TotCont.mem_val_iff {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : TotCont δX δY} {x : X} {y : Y} :
    y ∈ f.1 x ↔ f.apply x = y :=
  ⟨fun hy ↦ (Part.mem_unique hy (f.apply_mem x)).symm, fun h ↦ h ▸ f.apply_mem x⟩

/-- Coercing `f.apply : X → Y` back to `X →. Y` recovers `f.1`. -/
theorem TotCont.coe_apply_eq {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} (f : TotCont δX δY) :
    ((fun x ↦ f.apply x : X → Y) : X →. Y) = f.1 :=
  PFun.ext fun x _ ↦ ⟨fun hy ↦ (Part.mem_some_iff.mp hy).symm ▸ f.apply_mem x,
    fun hy ↦ Part.mem_some_iff.mpr (Part.mem_unique hy (f.apply_mem x))⟩

/-- Extensionality for `TotCont δX δY` via pointwise `TotCont.apply` values. -/
theorem TotCont.eq_of_forall_apply_eq {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f g : TotCont δX δY} (h : ∀ x, f.apply x = g.apply x) :
    f = g := by
  refine Subtype.ext (PFun.ext fun x y ↦ ?_)
  constructor
  · intro hy; rw [Part.mem_unique hy (f.apply_mem x), h x]; exact g.apply_mem x
  · intro hy; rw [Part.mem_unique hy (g.apply_mem x), ← h x]; exact f.apply_mem x

/-- Variance of `C_Z(δ_X, δ_Y)` on elements (Lemma 3, Section 2, L734–830): if `δ_X' ≤ δ_X` and
`δ_Y ≤ δ_Y'`, every `f ∈ C_Z(δ_X, δ_Y)` belongs to `C_Z(δ_X', δ_Y')`. -/
def RelCont.mono {X Y : Type*} {δX δX' : Representation X} {δY δY' : Representation Y}
    {Z : Set X → Prop} (hX : RepLe δX' δX) (hY : RepLe δY δY')
    (f : RelCont δX δY Z) : RelCont δX' δY' Z :=
  ⟨f.1, by
    have hcomp := (repLe_iff.mp hY).isContinuousMap.comp
      (f.2.1.comp (repLe_iff.mp hX).isContinuousMap)
    rwa [PFun.comp_id, PFun.id_comp] at hcomp, f.2.2⟩

/-- Underlying partial function of `RelCont.mono`. -/
@[simp] theorem RelCont.mono_val {X Y : Type*} {δX δX' : Representation X}
    {δY δY' : Representation Y} {Z : Set X → Prop} (hX : RepLe δX' δX) (hY : RepLe δY δY')
    (f : RelCont δX δY Z) : (RelCont.mono hX hY f).1 = f.1 := by rfl

private lemma part_some_bind_eq {α β : Type*} (a : α) (g : α → Part β) :
    (Part.some a).bind g = g a :=
  Part.ext_iff.mpr fun _ ↦ by simp

/-- **Lemma 3 (Variance Lemma)** (Section 2, L734–830): if `δ_X' ≤ δ_X` and `δ_Y ≤ δ_Y'`, then
the canonical
inclusion `C_Z(δ_X, δ_Y) → C_Z(δ_X', δ_Y')` is `(δ_{cZ}, δ_{cZ}')`-computable. -/
theorem isComputableMap_relCont_mono {X Y : Type*} {δX δX' : Representation X}
    {δY δY' : Representation Y} {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S})
    (hX : RepLe δX' δX) (hY : RepLe δY δY') :
    IsComputableMap (relContRep δX δY δZ) (relContRep δX' δY' δZ)
      ((RelCont.mono hX hY : RelCont δX δY Z → RelCont δX' δY' Z) :
        RelCont δX δY Z →. RelCont δX' δY' Z) := by
  obtain ⟨FX, hFX_comp, hFX_real⟩ := isComputableMap_iff.mp (repLe_iff.mp hX)
  obtain ⟨GY, hGY_comp, hGY_real⟩ := isComputableMap_iff.mp (repLe_iff.mp hY)
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  let L : (ℕ → ℕ) →. (ℕ → ℕ) := fun pr ↦
    (FX (oddSubseq pr)).bind fun fr ↦
      (u.1 (interleaveSeq (evenSubseq pr) fr)).bind GY
  have hL_comp : IsType2Computable L := by
    have h1 : IsType2Computable (fun pr ↦ FX (oddSubseq pr)) := by
      have heq0 : (fun pr ↦ FX (oddSubseq pr)) =
          fun p ↦ (Part.some (sndStream p)).bind FX := by
        funext p
        rw [sndStream_eq_oddSubseq]
        exact (part_some_bind_eq (oddSubseq p) FX).symm
      rw [heq0]
      exact hFX_comp.comp isType2Computable_sndStream
    have hpair : IsType2Computable (fun pr ↦
        (Part.some (evenSubseq pr)).bind fun p ↦
          (FX (oddSubseq pr)).map fun fr ↦ pairStream p fr) := by
      have hf1 : IsType2Computable (fun pr ↦ Part.some (evenSubseq pr)) := by
        have heq1 : (fun pr ↦ Part.some (evenSubseq pr)) =
            fun p ↦ Part.some (fstStream p) := by
          funext p; rw [fstStream_eq_evenSubseq]
        rw [heq1]
        exact isType2Computable_fstStream
      exact hf1.pair h1
    have huL := hu_comp.comp hpair
    have hGY_u := hGY_comp.comp huL
    have heq : L = (fun pr ↦ ((Part.some (evenSubseq pr)).bind fun p ↦
        (FX (oddSubseq pr)).map fun fr ↦ pairStream p fr).bind u.1 |>.bind GY) := by
      funext pr
      rw [part_some_bind_eq]
      simp only [pairStream_eq_interleaveSeq]
      symm
      calc
        ((Part.map (fun fr ↦ interleaveSeq (evenSubseq pr) fr)
            (FX (oddSubseq pr))).bind u.1).bind GY
          = ((FX (oddSubseq pr)).bind fun y ↦
              u.1 (interleaveSeq (evenSubseq pr) y)).bind GY :=
            congrArg (·.bind GY) (Part.bind_map _ _ _)
        _ = (FX (oddSubseq pr)).bind fun y ↦
              (u.1 (interleaveSeq (evenSubseq pr) y)).bind GY :=
            Part.bind_assoc _ _ _
        _ = L pr := rfl
    rw [heq]
    exact hGY_u
  obtain ⟨S, hS_comp, hS_eq⟩ := exists_smn_eta
    ⟨L, isBaireContGDelta_iff_isType2Continuous.mpr hL_comp.isType2Continuous⟩ hL_comp
  have hM_comp : IsType2Computable (fun w : ℕ → ℕ ↦
      Part.some (interleaveSeq (S (evenSubseq w)) (oddSubseq w))) := by
    have hSp : IsType2Computable (fun w ↦ Part.some (S (evenSubseq w))) := by
      have hf1 : IsType2Computable (fun w ↦ Part.some (evenSubseq w)) := by
        have heq1 : (fun w ↦ Part.some (evenSubseq w)) =
            fun p ↦ Part.some (fstStream p) := by
          funext p; rw [fstStream_eq_evenSubseq]
        rw [heq1]
        exact isType2Computable_fstStream
      have heq2 : (fun w ↦ Part.some (S (evenSubseq w))) =
          fun w ↦ (Part.some (evenSubseq w)).bind (fun p ↦ Part.some (S p)) := by
        funext w; simp
      rw [heq2]
      exact hS_comp.comp hf1
    have hq : IsType2Computable (fun w ↦ Part.some (oddSubseq w)) := by
      have heq3 : (fun w ↦ Part.some (oddSubseq w)) =
          fun p ↦ Part.some (sndStream p) := by
        funext p; rw [sndStream_eq_oddSubseq]
      rw [heq3]
      exact isType2Computable_sndStream
    have hp := hSp.pair hq
    have heq : (fun w ↦ Part.some (interleaveSeq (S (evenSubseq w)) (oddSubseq w))) =
        (fun w ↦ (Part.some (S (evenSubseq w))).bind fun q₁ ↦
          (Part.some (oddSubseq w)).map fun q₂ ↦ pairStream q₁ q₂) := by
      funext w; simp [pairStream_eq_interleaveSeq]
    rw [heq]
    exact hp
  refine isComputableMap_iff.mpr ⟨_, hM_comp, isRealizer_lift_iff.mpr fun w f hwf ↦ ?_⟩
  obtain ⟨hf_real, hf_dom⟩ := mem_relContRep_iff.mp hwf
  refine ⟨_, Part.mem_some _, mem_relContRep_iff.mpr ⟨?_, ?_⟩⟩
  · rw [evenSubseq_interleaveSeq, RelCont.mono_val]
    refine isRealizer_iff.mpr fun r x y hxr hyf ↦ ?_
    obtain ⟨fr, hfr_mem, hx_fr⟩ := isRealizer_iff.mp hFX_real hxr (Part.mem_some x)
    obtain ⟨yr, hyr_mem, hy_yr⟩ := isRealizer_iff.mp hf_real hx_fr hyf
    obtain ⟨sr, hsr_mem, hy_sr⟩ := isRealizer_iff.mp hGY_real hy_yr (Part.mem_some y)
    refine ⟨sr, ?_, hy_sr⟩
    rw [hS_eq (evenSubseq w) r]
    dsimp only [L]
    rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact Part.mem_bind_iff.mpr ⟨fr, hfr_mem, Part.mem_bind_iff.mpr
      ⟨yr, by rwa [hu_eq], hsr_mem⟩⟩
  · rw [oddSubseq_interleaveSeq]
    have hsub : (⟨(RelCont.mono hX hY f).1.Dom, (RelCont.mono hX hY f).2.2⟩ :
        {S : Set X // Z S}) = ⟨f.1.Dom, f.2.2⟩ := Subtype.ext (by simp)
    rwa [hsub]

/-- Partial evaluation operator `ev' : C_Z(δ_X, δ_Y) × X →. Y` sending `(f, x)` to `f(x)` on
`dom ev' = {(f, x) | x ∈ dom f}` (Lemma 4, L844). -/
def relContEval {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {Z : Set X → Prop} (fx : RelCont δX δY Z × X) : Part Y :=
  fx.1.1 fx.2

/-- Definitional equality for `relContEval`. -/
theorem relContEval_def {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {Z : Set X → Prop} (fx : RelCont δX δY Z × X) :
    relContEval fx = fx.1.1 fx.2 := by rfl

/-- **Lemma 4** (Section 2, L839–868): the partial evaluation operator `ev'` on
`C_Z(X, Y) × X` is `([δ_{cZ}, δ_X], δ_Y)`-computable. -/
theorem isComputableMap_relContEval {X Y : Type*} (δX : Representation X)
    (δY : Representation Y) {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    IsComputableMap ((relContRep δX δY δZ).prod δX) δY
      (relContEval : RelCont δX δY Z × X →. Y) := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  have harg : IsType2Computable (fun w : ℕ → ℕ ↦
      Part.some (interleaveSeq (evenSubseq (evenSubseq w)) (oddSubseq w))) := by
    have hp1 : IsType2Computable (fun w ↦ Part.some (evenSubseq (evenSubseq w))) := by
      have hf : IsType2Computable (fun w ↦ Part.some (evenSubseq w)) := by
        have heq0 : (fun w ↦ Part.some (evenSubseq w)) = fun p ↦ Part.some (fstStream p) := by
          funext p; rw [fstStream_eq_evenSubseq]
        rw [heq0]
        exact isType2Computable_fstStream
      have heq1 : (fun w ↦ Part.some (evenSubseq (evenSubseq w))) =
          fun p ↦ (Part.some (evenSubseq p)).bind fun w ↦ Part.some (evenSubseq w) := by
        funext p; simp
      rw [heq1]
      exact hf.comp hf
    have hp2 : IsType2Computable (fun w ↦ Part.some (oddSubseq w)) := by
      have heq2 : (fun w ↦ Part.some (oddSubseq w)) = fun p ↦ Part.some (sndStream p) := by
        funext p; rw [sndStream_eq_oddSubseq]
      rw [heq2]
      exact isType2Computable_sndStream
    have hp := hp1.pair hp2
    have heq : (fun w ↦ Part.some (interleaveSeq (evenSubseq (evenSubseq w)) (oddSubseq w))) =
        (fun w ↦ (Part.some (evenSubseq (evenSubseq w))).bind fun q₁ ↦
          (Part.some (oddSubseq w)).map fun q₂ ↦ pairStream q₁ q₂) := by
      funext w; simp [pairStream_eq_interleaveSeq]
    rw [heq]
    exact hp
  have hI_comp := hu_comp.comp harg
  refine isComputableMap_iff.mpr ⟨_, hI_comp, isRealizer_iff.mpr fun w fx y hw hy ↦ ?_⟩
  obtain ⟨hf_mem, hx_mem⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨hf_real, -⟩ := mem_relContRep_iff.mp hf_mem
  obtain ⟨q, hq_eta, hyq⟩ := isRealizer_iff.mp hf_real hx_mem hy
  refine ⟨q, Part.mem_bind_iff.mpr ⟨_, Part.mem_some _, ?_⟩, hyq⟩
  rwa [hu_eq]

end RelCont

/-! ### Closed-set distance representation `δ_dist^>` and `δ_range ⊓ δ_dist^>` -/

section DistGreaterRep

private theorem isContinuousMap_setDistEReal {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (A : Set X) :
    IsContinuousMap M.cauchyRep erealLowerRep ((setDistEReal A : X → EReal) : X →. EReal) := by
  classical
  by_cases hAne : A.Nonempty
  · refine (isContinuousMap_lift_iff_subspace_continuous M.cauchyRep erealLowerRep
      (setDistEReal A)).mpr ?_
    let G : {p : ℕ → ℕ // (M.cauchyRep p).Dom} → ℕ → ℕ := fun p m ↦
      let k := m.unpair.1
      let j := m.unpair.2
      if (Denumerable.ofNat ℚ k : ℝ) + (2 : ℝ) ^ (-(j : ℤ)) <
          Metric.infDist (M.denseSeq (p.1 j)) A then k + 1 else 0
    have hG_cont : Continuous G := by
      refine continuous_pi fun m ↦ continuous_iff_continuousAt.mpr fun p ↦ ?_
      have hopen : IsOpen (Subtype.val ⁻¹' PiNat.cylinder p.1 (m.unpair.2 + 1) :
          Set {q : ℕ → ℕ // (M.cauchyRep q).Dom}) :=
        (PiNat.isOpen_cylinder _ p.1 (m.unpair.2 + 1)).preimage continuous_subtype_val
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hopen.mem_nhds (PiNat.self_mem_cylinder p.1 _)] with p' hp'
      have hpre : prefixWord p.1 (m.unpair.2 + 1) = prefixWord p'.1 (m.unpair.2 + 1) :=
        prefixWord_eq_iff_cylinder.mpr hp'
      have hj : p'.1 m.unpair.2 = p.1 m.unpair.2 := by
        have hget := congrArg (fun l ↦ l.getD m.unpair.2 0) hpre
        simpa [getD_prefixWord _ (Nat.lt_succ_self _)] using hget.symm
      dsimp only [G]
      rw [hj]
    have hG_mem : ∀ (p : {p : ℕ → ℕ // (M.cauchyRep p).Dom}) ⦃x : X⦄,
        x ∈ M.cauchyRep p.1 → setDistEReal A x ∈ erealLowerRep (G p) := by
      intro p x hxp
      rw [setDistEReal_of_nonempty hAne, mem_erealLowerRep_iff]
      intro k
      rw [EReal.coe_lt_coe_iff]
      constructor
      · intro hlt
        set δ := Metric.infDist x A - (Denumerable.ofNat ℚ k : ℝ)
        have hδ : 0 < δ := sub_pos.mpr hlt
        have htend : Filter.Tendsto (fun j : ℕ ↦ (2 : ℝ) * ((2 : ℝ)⁻¹) ^ j)
            Filter.atTop (𝓝 0) := by
          have hp0 : Filter.Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j) Filter.atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          simpa using hp0.const_mul (2 : ℝ)
        obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
        have hj' : (2 : ℝ) * ((2 : ℝ)⁻¹) ^ j < δ := hj
        have hdist_px : dist (M.denseSeq (p.1 j)) x ≤ (2 : ℝ) ^ (-(j : ℤ)) :=
          M.dist_denseSeq_le_of_mem_cauchyRep hxp j
        have hlip : Metric.infDist x A ≤
            Metric.infDist (M.denseSeq (p.1 j)) A + dist x (M.denseSeq (p.1 j)) :=
          Metric.infDist_le_infDist_add_dist
        rw [dist_comm] at hlip
        have htwo : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ)⁻¹) ^ j := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        have hcond : (Denumerable.ofNat ℚ k : ℝ) + (2 : ℝ) ^ (-(j : ℤ)) <
            Metric.infDist (M.denseSeq (p.1 j)) A := by
          rw [htwo] at hdist_px ⊢
          linarith
        refine ⟨Nat.pair k j, ?_, ?_⟩
        · dsimp only [G]; rw [Nat.unpair_pair, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; omega
        · dsimp only [G]; rw [Nat.unpair_pair, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; simp
      · rintro ⟨m, hge, heq⟩
        dsimp only [G] at hge heq
        split_ifs at hge heq with hcond
        · have hk : m.unpair.1 = k := by omega
          rw [hk] at hcond
          have hdist_px : dist (M.denseSeq (p.1 m.unpair.2)) x ≤ (2 : ℝ) ^ (-(m.unpair.2 : ℤ)) :=
            M.dist_denseSeq_le_of_mem_cauchyRep hxp m.unpair.2
          have hlip : Metric.infDist (M.denseSeq (p.1 m.unpair.2)) A ≤
              Metric.infDist x A + dist (M.denseSeq (p.1 m.unpair.2)) x :=
            Metric.infDist_le_infDist_add_dist
          linarith
        · omega
    have hG_dom : ∀ p : {p : ℕ → ℕ // (M.cauchyRep p).Dom}, (erealLowerRep (G p)).Dom := fun p ↦
      Part.dom_iff_mem.mpr ⟨_, hG_mem p (Part.get_mem p.2)⟩
    exact ⟨fun p ↦ ⟨G p, hG_dom p⟩, hG_cont.subtype_mk hG_dom, fun p x hx ↦ hG_mem p hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have heq : (setDistEReal (∅ : Set X) : X → EReal) = fun _ ↦ ⊤ := by
      funext x; exact setDistEReal_empty x
    rw [heq]
    exact IsContinuousMap.const M.cauchyRep erealLowerRep ⊤

private theorem eq_of_setDistEReal_eq {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {A B : ClosedSets X} (heq : ∀ x : X, setDistEReal A.1 x = setDistEReal B.1 x) : A = B := by
  have x₀ : X := M.denseSeq 0
  by_cases hA : A.1.Nonempty
  · have hB : B.1.Nonempty := by
      by_contra hBnot
      rw [Set.not_nonempty_iff_eq_empty] at hBnot
      have h0 := heq x₀
      rw [setDistEReal_of_nonempty hA, hBnot, setDistEReal_empty] at h0
      exact EReal.coe_ne_top _ h0
    refine Subtype.ext (Set.ext fun x ↦ ?_)
    have hx := heq x
    rw [setDistEReal_of_nonempty hA, setDistEReal_of_nonempty hB, EReal.coe_eq_coe_iff] at hx
    rw [← A.2.closure_eq, ← B.2.closure_eq, Metric.mem_closure_iff_infDist_zero hA,
      Metric.mem_closure_iff_infDist_zero hB, hx]
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    have hB : B.1 = ∅ := by
      by_contra hBne
      have hBne' : B.1.Nonempty := Set.nonempty_iff_ne_empty.mpr hBne
      have h0 := heq x₀
      rw [hA, setDistEReal_empty, setDistEReal_of_nonempty hBne'] at h0
      exact EReal.coe_ne_top _ h0.symm
    exact Subtype.ext (hA.trans hB.symm)

/-- Representation `δ_dist^>` of `ClosedSets X` (Section 2, L651–652): `p` names closed `A` iff
`eta p` `(δ_X, ρ̄_<)`-realizes `setDistEReal A : X → EReal`. -/
noncomputable def ComputableMetricSpace.distGreaterRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (ClosedSets X) where
  toPFun p :=
    ⟨∃ A : ClosedSets X,
      IsRealizer M.cauchyRep erealLowerRep ((setDistEReal A.1 : X → EReal) : X →. EReal) (eta p).1,
      fun h ↦ Classical.choose h⟩
  surjective A := by
    obtain ⟨F, hF_cont, hF_real⟩ :=
      isContinuousMap_iff.mp (isContinuousMap_setDistEReal M A.1)
    obtain ⟨p, hp⟩ := eta_surjective ⟨F, isBaireContGDelta_iff_isType2Continuous.mpr hF_cont⟩
    have hp_eq : (eta p).1 = F := congrArg Subtype.val hp
    have hdom : ∃ B : ClosedSets X,
        IsRealizer M.cauchyRep erealLowerRep ((setDistEReal B.1 : X → EReal) : X →. EReal)
          (eta p).1 := ⟨A, hp_eq ▸ hF_real⟩
    refine ⟨p, hdom, ?_⟩
    have hspec := Classical.choose_spec hdom
    refine eq_of_setDistEReal_eq M fun x ↦ ?_
    obtain ⟨r, hxr⟩ := M.cauchyRep.exists_mem x
    obtain ⟨q₁, hq₁, ht₁⟩ := isRealizer_lift_iff.mp hspec hxr
    obtain ⟨q₂, hq₂, ht₂⟩ := isRealizer_lift_iff.mp (hp_eq ▸ hF_real) hxr
    have hq : q₁ = q₂ := Part.mem_unique hq₁ hq₂
    exact Part.mem_unique ht₁ (hq ▸ ht₂)

/-- Membership characterization for `M.distGreaterRep` (`δ_dist^>`). -/
@[simp] theorem ComputableMetricSpace.mem_distGreaterRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ → ℕ} {A : ClosedSets X} :
    A ∈ M.distGreaterRep p ↔
      IsRealizer M.cauchyRep erealLowerRep
        ((setDistEReal A.1 : X → EReal) : X →. EReal) (eta p).1 := by
  change (∃ h : ∃ B : ClosedSets X,
      IsRealizer M.cauchyRep erealLowerRep
        ((setDistEReal B.1 : X → EReal) : X →. EReal) (eta p).1,
      Classical.choose h = A) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hA
    have hdom : ∃ B : ClosedSets X,
        IsRealizer M.cauchyRep erealLowerRep
          ((setDistEReal B.1 : X → EReal) : X →. EReal) (eta p).1 := ⟨A, hA⟩
    have hspec := Classical.choose_spec hdom
    refine ⟨hdom, eq_of_setDistEReal_eq M fun x ↦ ?_⟩
    obtain ⟨r, hxr⟩ := M.cauchyRep.exists_mem x
    obtain ⟨q₁, hq₁, ht₁⟩ := isRealizer_lift_iff.mp hspec hxr
    obtain ⟨q₂, hq₂, ht₂⟩ := isRealizer_lift_iff.mp hA hxr
    have hq : q₁ = q₂ := Part.mem_unique hq₁ hq₂
    exact Part.mem_unique ht₁ (hq ▸ ht₂)

/-- Meet representation `δ_range ⊓ δ_dist^>` of `ClosedSets X` (Section 3 & 4). -/
noncomputable def ComputableMetricSpace.rangeDistRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (ClosedSets X) :=
  repInf M.rangeRep M.distGreaterRep

/-- Membership characterization for `M.rangeDistRep` (`δ_range ⊓ δ_dist^>`). -/
@[simp] theorem ComputableMetricSpace.mem_rangeDistRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {A : ClosedSets X} :
    A ∈ M.rangeDistRep w ↔
      A ∈ M.rangeRep (evenSubseq w) ∧ A ∈ M.distGreaterRep (oddSubseq w) :=
  mem_repInf_iff

end DistGreaterRep

end Papers.arxiv_1801_10280

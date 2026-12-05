module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "McShane-Whitney extensions
   in constructive analysis", arXiv:1804.06757 (v5), https://arxiv.org/abs/1804.06757, DOI:
   https://doi.org/10.23638/LMCS-16(1:18)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06757.McShaneWhitneyPairs

/-!
# Properties of McShane-Whitney Extensions and Local McShane-Whitney Pairs

Formalization of the second half of Subsection 2.1 and Subsection 2.2 (`\label{s:metric}`,
`\label{s:local}`, lines 986--1199) of Iosif Petrakis, *"McShane-Whitney extensions in constructive
analysis"* (`arXiv:1804.06757v5`), proved under standard Lean axioms: locatedness and extremum
preservation of McShane--Whitney extensions (including the metric-complement density argument on
$A \cup \{x \mid \mathrm{infDist}(x, A) > 0\}$), one-dimensional span locatedness consequences,
two-step extension invariance, preservation of optimal strong Lipschitz constants, algebraic
subadditivity and scalar homogeneity, and local McShane--Whitney pairs.

## Source correspondence (`Papers.arxiv_1804_06757`)

* `\label{prp: infsup2}` (Prop. 2.6 & lines 986--1050) — `IsMcShaneWhitneyPair.isLocated`,
  `infDist_eq_mwUpperExt_const_sub_div`, `mwLowerExt_le_of_forall_le`,
  `le_mwUpperExt_of_forall_le`, `dense_union_pos_infDist`, `isConstructiveInf_range_mwUpperExt`,
  `isConstructiveSup_range_mwLowerExt`, `sInf_range_mwUpperExt_eq`, `sSup_range_mwLowerExt_eq`,
  `isLocated_span_singleton_of_forall_isMcShaneWhitneyPair`.
* `\label{prp: stepmk}` (Prop. 2.7, lines 1061--1087) — `mwLowerExt_step`, `mwUpperExt_step`.
* `\label{prp: sameconstant}` (Prop. 2.8, lines 1090--1110) —
  `HasLipschitzConst.isRealLipschitzWith` (in `LipschitzConstants.lean` for part (i)),
  `hasLipschitzConst_of_lipschitzConst_extension`, `hasLipschitzConst_mwExt_eq`.
* `\label{prp: operations}` (Prop. 2.9, lines 1114--1146) — `mwLowerExt_add_le`,
  `mwUpperExt_add_ge`, `mwLowerExt_smul_of_pos`, `mwUpperExt_smul_of_pos`,
  `mwLowerExt_smul_of_neg`, `mwUpperExt_smul_of_neg`.
* `\label{def: locally}` (Def. 2.10, lines 1163--1169) — `IsLocalMWPair`,
  `IsMcShaneWhitneyPair.isLocalMWPair`.
* `\label{lem: BV}` (Lem. 2.11, lines 1173--1176) — `exists_totallyBounded_superset_inter`.
* `\label{s:local}` (Prop. 2.12, lines 1184--1199) —
  `isLocalMWPair_of_isLocallyTotallyBounded`, `isLocalMWPair_of_isLocallyTotallyBoundedSet`.
-/

public section

namespace Papers.arxiv_1804_06757

open Filter Metric Set Topology
open scoped Pointwise

/-! ### Locatedness, global bounds, and preservation of constructive extrema -/

section LocatednessAndExtrema
variable {X : Type*} [PseudoMetricSpace X]

private lemma isConstructiveInf_dist_image_of_mwPair {A : Set X} (hMW : IsMcShaneWhitneyPair A)
    {σ : ℝ} (hσ : 0 < σ) (r : ℝ) (x : X) :
    IsConstructiveInf ((dist x) '' A)
      ((mwUpperExt A σ (Function.const A r) x - r) / σ) := by
  have hinf := hMW.isConstructiveInf_mwUpperExt (isRealLipschitzWith_const hσ.le r) x
  rw [← Set.image_univ] at hinf
  have hsub := (isConstructiveInf_image_add_const_iff (-r)).mpr hinf
  have hmul := (isConstructiveInf_image_mul_left_iff_of_pos (inv_pos.mpr hσ)).mpr hsub
  dsimp only [Function.const_apply] at hmul
  have hfun : ((fun a : A ↦ σ⁻¹ * ((r + σ * dist x a) + -r)) '' Set.univ) = (dist x) '' A := by
    rw [Set.image_univ, Set.image_eq_range]
    ext d; simp only [Set.mem_range]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩ <;>
      · rw [← ha]; field_simp [hσ.ne']; ring
  rw [hfun, ← sub_eq_add_neg, ← div_eq_inv_mul] at hmul
  exact hmul

/-- Every McShane--Whitney pair `(X, A)` has a located subset `A`. -/
theorem IsMcShaneWhitneyPair.isLocated {A : Set X} (hMW : IsMcShaneWhitneyPair A) :
    IsLocated A :=
  isLocated_iff.mpr fun x ↦ ⟨_, isConstructiveInf_dist_image_of_mwPair hMW zero_lt_one 0 x⟩

/-- Explicit representation of the point-to-set distance `Metric.infDist x A` via the upper
McShane--Whitney extension of the constant function `r` at scale `σ > 0`. -/
theorem infDist_eq_mwUpperExt_const_sub_div {A : Set X} (hMW : IsMcShaneWhitneyPair A)
    {σ : ℝ} (hσ : 0 < σ) (r : ℝ) (x : X) :
    infDist x A = (mwUpperExt A σ (fun _ : A ↦ r) x - r) / σ :=
  (hMW.isLocated.isConstructiveInf_infDist x).unique
    (isConstructiveInf_dist_image_of_mwPair hMW hσ r x)

/-- Any upper bound `M` of `g : A → ℝ` on `A` remains a global upper bound of
`mwLowerExt A σ g` on `X`. -/
theorem mwLowerExt_le_of_forall_le {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {M : ℝ} (hM : ∀ a : A, g a ≤ M) (x : X) :
    mwLowerExt A σ g x ≤ M :=
  (hMW.isConstructiveSup_mwLowerExt hg x).le_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    linarith [hM a, mul_nonneg hg.nonneg (dist_nonneg (x := x) (y := (a : X)))]

/-- Any lower bound `m` of `g : A → ℝ` on `A` remains a global lower bound of
`mwUpperExt A σ g` on `X`. -/
theorem le_mwUpperExt_of_forall_le {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {m : ℝ} (hm : ∀ a : A, m ≤ g a) (x : X) :
    m ≤ mwUpperExt A σ g x :=
  (hMW.isConstructiveInf_mwUpperExt hg x).ge_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    linarith [hm a, mul_nonneg hg.nonneg (dist_nonneg (x := x) (y := (a : X)))]

/-- If `A ⊆ X` is located, then the union of `A` with its metric complement
`{x : X | 0 < Metric.infDist x A}` is dense in `X`. -/
theorem dense_union_pos_infDist {A : Set X} (hloc : IsLocated A) :
    Dense (A ∪ {x : X | 0 < infDist x A}) := by
  rw [Metric.dense_iff]
  intro x ε hε
  rcases lt_or_ge 0 (infDist x A) with hpos | hle
  · exact ⟨x, mem_ball_self hε, Or.inr hpos⟩
  · obtain ⟨_, ⟨a, haA, rfl⟩, had⟩ :=
      (hloc.isConstructiveInf_infDist x).exists_lt_of_gt (hle.trans_lt hε)
    exact ⟨a, mem_ball'.mpr had, Or.inl haA⟩

/-- Preservation of constructive infima under the upper McShane--Whitney extension, proved via
positivity on the metric complement `{y : X | 0 < Metric.infDist y A}` and sequential density of
`A ∪ {y : X | 0 < Metric.infDist y A}`: if `m` is the constructive infimum of `Set.range g`, then
`m` is also the constructive infimum of `Set.range (mwUpperExt A σ g)`. -/
theorem isConstructiveInf_range_mwUpperExt {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {m : ℝ}
    (hm : IsConstructiveInf (Set.range g) m) :
    IsConstructiveInf (Set.range (mwUpperExt A σ g)) m := by
  refine isConstructiveInf_iff.mpr ⟨?_, fun ε hε ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    let D : Set X := A ∪ {y : X | 0 < infDist y A}
    have hD_ge : ∀ y ∈ D, m ≤ mwUpperExt A σ g y := by
      rintro y (hyA | hypos)
      · exact (hm.le_of_mem ⟨⟨y, hyA⟩, rfl⟩).trans_eq (mwUpperExt_coe hMW hg ⟨y, hyA⟩).symm
      · refine (hMW.isConstructiveInf_mwUpperExt hg y).ge_iff.mpr ?_
        rintro _ ⟨a, rfl⟩
        have hd_ge : infDist y A ≤ dist y a :=
          (hMW.isLocated.isConstructiveInf_infDist y).le_of_mem ⟨a.1, a.2, rfl⟩
        have hd_pos : 0 < dist y a := lt_of_lt_of_le hypos hd_ge
        linarith [hm.le_of_mem ⟨a, rfl⟩, mul_nonneg hg.nonneg hd_pos.le]
    obtain ⟨d, hd_mem, hd_tendsto⟩ :=
      mem_closure_iff_seq_limit.mp (dense_union_pos_infDist hMW.isLocated x)
    have hu_cont : Continuous (mwUpperExt A σ g) :=
      (mwUpperExt_isRealLipschitzWith hMW hg).uniformContinuous.continuous
    have hu_tendsto : Tendsto (fun n ↦ mwUpperExt A σ g (d n)) atTop (𝓝 (mwUpperExt A σ g x)) :=
      (hu_cont.tendsto x).comp hd_tendsto
    by_contra hlt
    push Not at hlt
    obtain ⟨n₀, hn₀⟩ :=
      Metric.tendsto_atTop.mp hu_tendsto (m - mwUpperExt A σ g x) (sub_pos.mpr hlt)
    have hdist := hn₀ n₀ le_rfl
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2, hD_ge (d n₀) (hd_mem n₀)]
  · obtain ⟨_, ⟨a, rfl⟩, hlt⟩ := hm.exists_lt_add hε
    exact ⟨mwUpperExt A σ g a, ⟨a.1, rfl⟩, by rwa [mwUpperExt_coe hMW hg a]⟩

/-- Preservation of constructive suprema under the lower McShane--Whitney extension: if `M` is the
constructive supremum of `Set.range g`, then `M` is also the constructive supremum of
`Set.range (mwLowerExt A σ g)`. -/
theorem isConstructiveSup_range_mwLowerExt {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {M : ℝ}
    (hM : IsConstructiveSup (Set.range g) M) :
    IsConstructiveSup (Set.range (mwLowerExt A σ g)) M := by
  have hneg_in : IsConstructiveInf (Set.range (-g)) (-M) := by
    rw [← Set.image_univ] at hM ⊢
    exact isConstructiveInf_image_neg_iff.mpr hM
  have hneg_out := isConstructiveInf_range_mwUpperExt hMW hg.neg hneg_in
  rw [← Set.image_univ] at hneg_out ⊢
  have hfun : mwUpperExt A σ (-g) = fun x : X ↦ -mwLowerExt A σ g x := by
    ext x; rw [mwLowerExt_eq_neg_mwUpperExt_neg, neg_neg]
  rw [hfun] at hneg_out
  exact isConstructiveInf_image_neg_iff.mp hneg_out

/-- Under `IsMcShaneWhitneyPair A` and `IsRealLipschitzWith σ g`, if `Set.range g` admits a
constructive infimum, then `sInf (Set.range (mwUpperExt A σ g)) = sInf (Set.range g)`. -/
theorem sInf_range_mwUpperExt_eq {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g)
    (hinf : ∃ m : ℝ, IsConstructiveInf (Set.range g) m) :
    sInf (Set.range (mwUpperExt A σ g)) = sInf (Set.range g) := by
  obtain ⟨m, hm⟩ := hinf
  rw [(isConstructiveInf_range_mwUpperExt hMW hg hm).csInf_eq, hm.csInf_eq]

/-- Under `IsMcShaneWhitneyPair A` and `IsRealLipschitzWith σ g`, if `Set.range g` admits a
constructive supremum, then `sSup (Set.range (mwLowerExt A σ g)) = sSup (Set.range g)`. -/
theorem sSup_range_mwLowerExt_eq {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g)
    (hsup : ∃ M : ℝ, IsConstructiveSup (Set.range g) M) :
    sSup (Set.range (mwLowerExt A σ g)) = sSup (Set.range g) := by
  obtain ⟨M, hM⟩ := hsup
  rw [(isConstructiveSup_range_mwLowerExt hMW hg hM).csSup_eq, hM.csSup_eq]

end LocatednessAndExtrema

/-- In any real seminormed space `E` (in particular `E = ℝ`), if every one-dimensional real span
`Submodule.span ℝ {x₀}` forms a McShane--Whitney pair in `E`, then every such span is a located
subset of `E`. -/
theorem isLocated_span_singleton_of_forall_isMcShaneWhitneyPair
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (h : ∀ x₀ : E, IsMcShaneWhitneyPair (Submodule.span ℝ {x₀} : Set E)) (x₀ : E) :
    IsLocated (Submodule.span ℝ {x₀} : Set E) :=
  (h x₀).isLocated

/-! ### Two-step extension invariance -/

section StepInvariance
variable {X : Type*} [PseudoMetricSpace X]

/-- Step-invariance of the lower McShane--Whitney extension: for `A ⊆ B ⊆ X` such that `(X, A)`,
`(X, B)`, and `(B, A)` are McShane--Whitney pairs and `g : A → ℝ` is `σ`-Lipschitz, extending `g`
first to `B` and then to `X` coincides with extending `g` directly to `X`. -/
theorem mwLowerExt_step {A B : Set X} (hAB : A ⊆ B) (hXA : IsMcShaneWhitneyPair A)
    (hXB : IsMcShaneWhitneyPair B)
    (hBA : IsMcShaneWhitneyPair (Subtype.val ⁻¹' A : Set B)) {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) :
    mwLowerExt B σ (mwLowerExt (Subtype.val ⁻¹' A : Set B) σ
      (fun a ↦ g ⟨a.1.1, a.2⟩)) = mwLowerExt A σ g := by
  let AB : Set B := Subtype.val ⁻¹' A
  let gAB : AB → ℝ := fun a ↦ g ⟨a.1.1, a.2⟩
  have hgAB : IsRealLipschitzWith σ gAB :=
    isRealLipschitzWith_iff.mpr ⟨hg.nonneg, fun a₁ a₂ ↦ by
      simpa only [Subtype.dist_eq] using hg.dist_le_mul ⟨a₁.1.1, a₁.2⟩ ⟨a₂.1.1, a₂.2⟩⟩
  let gB : B → ℝ := mwLowerExt AB σ gAB
  have hgB : IsRealLipschitzWith σ gB := mwLowerExt_isRealLipschitzWith hBA hgAB
  let gBX : X → ℝ := mwLowerExt B σ gB
  have hgBX : IsRealLipschitzWith σ gBX := mwLowerExt_isRealLipschitzWith hXB hgB
  let gAX : X → ℝ := mwLowerExt A σ g
  have hgAX : IsRealLipschitzWith σ gAX := mwLowerExt_isRealLipschitzWith hXA hg
  have hgBX_ext_A : ∀ a : A, gBX a = g a := fun a ↦ by
    let b : B := ⟨a.1, hAB a.2⟩
    let ab : AB := ⟨b, a.2⟩
    calc gBX a.1 = gB b := mwLowerExt_coe hXB hgB b
      _ = gAB ab := mwLowerExt_coe hBA hgAB ab
      _ = g a := rfl
  have hAX_le_BX : ∀ x : X, gAX x ≤ gBX x :=
    mwLowerExt_le_of_extension hXA hg hgBX hgBX_ext_A
  have hgAX_B : IsRealLipschitzWith σ (B.domRestrict gAX) :=
    isRealLipschitzOnWith_iff_restrict.mp (hgAX.isRealLipschitzOnWith B)
  have hgAX_B_ext : ∀ ab : AB, B.domRestrict gAX ab = gAB ab := fun ab ↦
    mwLowerExt_coe hXA hg ⟨ab.1.1, ab.2⟩
  have hgB_le_AX : ∀ b : B, gB b ≤ gAX b :=
    mwLowerExt_le_of_extension hBA hgAB hgAX_B hgAX_B_ext
  have hgAX_eq_gB : ∀ b : B, gAX b = gB b := fun b ↦
    le_antisymm ((hAX_le_BX b.1).trans_eq (mwLowerExt_coe hXB hgB b)) (hgB_le_AX b)
  have hBX_le_AX : ∀ x : X, gBX x ≤ gAX x :=
    mwLowerExt_le_of_extension hXB hgB hgAX hgAX_eq_gB
  exact funext fun x ↦ le_antisymm (hBX_le_AX x) (hAX_le_BX x)

/-- Step-invariance of the upper McShane--Whitney extension: for `A ⊆ B ⊆ X` such that `(X, A)`,
`(X, B)`, and `(B, A)` are McShane--Whitney pairs and `g : A → ℝ` is `σ`-Lipschitz, extending `g`
first to `B` and then to `X` coincides with extending `g` directly to `X`. -/
theorem mwUpperExt_step {A B : Set X} (hAB : A ⊆ B) (hXA : IsMcShaneWhitneyPair A)
    (hXB : IsMcShaneWhitneyPair B)
    (hBA : IsMcShaneWhitneyPair (Subtype.val ⁻¹' A : Set B)) {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) :
    mwUpperExt B σ (mwUpperExt (Subtype.val ⁻¹' A : Set B) σ
      (fun a ↦ g ⟨a.1.1, a.2⟩)) = mwUpperExt A σ g := by
  ext x
  have hneg_inner : (-mwUpperExt (Subtype.val ⁻¹' A : Set B) σ (fun a ↦ g ⟨a.1.1, a.2⟩)) =
      mwLowerExt (Subtype.val ⁻¹' A : Set B) σ (fun a ↦ (-g) ⟨a.1.1, a.2⟩) := by
    ext b
    rw [Pi.neg_apply, mwUpperExt_eq_neg_mwLowerExt_neg, neg_neg]
    rfl
  rw [mwUpperExt_eq_neg_mwLowerExt_neg, hneg_inner,
    congr_fun (mwLowerExt_step hAB hXA hXB hBA hg.neg) x, mwUpperExt_eq_neg_mwLowerExt_neg]

end StepInvariance

/-! ### Preservation of optimal strong Lipschitz constants -/

section SameLipschitzConstant
variable {X : Type*} [MetricSpace X]

/-- On a separated metric space `X`, if `g : A → ℝ` possesses a strong Lipschitz constant and
`f : X → ℝ` is a `(lipschitzConst g)`-Lipschitz extension of `g`, then `f` also possesses a strong
Lipschitz constant with `lipschitzConst f = lipschitzConst g`. -/
theorem hasLipschitzConst_of_lipschitzConst_extension {A : Set X} {g : A → ℝ} {f : X → ℝ}
    (hLg : HasLipschitzConst g) (hf : IsRealLipschitzWith (lipschitzConst g) f)
    (hext : ∀ a : A, f a = g a) :
    HasLipschitzConst f ∧ lipschitzConst f = lipschitzConst g := by
  refine hasLipschitzConst_of_extension_preserving hext (fun σ hσ ↦ hf.mono ?_) hLg
  have hmem : σ ∈ lipConstSet g := mem_lipConstSet_iff.mpr hσ
  rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici] at hmem
  exact hLg.isConstructiveSup.le_iff.mpr hmem.1

/-- On a separated metric space `X`, if `(X, A)` is a McShane--Whitney pair and `g : A → ℝ`
possesses a strong Lipschitz constant, then both `mwLowerExt A (lipschitzConst g) g` and
`mwUpperExt A (lipschitzConst g) g` possess strong Lipschitz constants equal to
`lipschitzConst g`. -/
theorem hasLipschitzConst_mwExt_eq {A : Set X} (hMW : IsMcShaneWhitneyPair A) {g : A → ℝ}
    (hLg : HasLipschitzConst g) :
    HasLipschitzConst (mwLowerExt A (lipschitzConst g) g) ∧
      HasLipschitzConst (mwUpperExt A (lipschitzConst g) g) ∧
      lipschitzConst (mwLowerExt A (lipschitzConst g) g) = lipschitzConst g ∧
      lipschitzConst (mwUpperExt A (lipschitzConst g) g) = lipschitzConst g := by
  have hg := hLg.isRealLipschitzWith
  obtain ⟨hL_low, hEq_low⟩ := hasLipschitzConst_of_lipschitzConst_extension hLg
    (mwLowerExt_isRealLipschitzWith hMW hg) (mwLowerExt_coe hMW hg)
  obtain ⟨hL_upp, hEq_upp⟩ := hasLipschitzConst_of_lipschitzConst_extension hLg
    (mwUpperExt_isRealLipschitzWith hMW hg) (mwUpperExt_coe hMW hg)
  exact ⟨hL_low, hL_upp, hEq_low, hEq_upp⟩

end SameLipschitzConstant

/-! ### Algebraic operations on McShane-Whitney extensions -/

section Operations
variable {X : Type*} [PseudoMetricSpace X]

/-- Subadditivity of the lower McShane--Whitney extension:
$(g_1 + g_2)^*(x) \le g_1^*(x) + g_2^*(x)$ at combined scale `σ₁ + σ₂`. -/
theorem mwLowerExt_add_le {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ₁ σ₂ : ℝ}
    {g₁ g₂ : A → ℝ} (hg₁ : IsRealLipschitzWith σ₁ g₁) (hg₂ : IsRealLipschitzWith σ₂ g₂)
    (x : X) :
    mwLowerExt A (σ₁ + σ₂) (g₁ + g₂) x ≤ mwLowerExt A σ₁ g₁ x + mwLowerExt A σ₂ g₂ x := by
  have hsup12 := hMW.isConstructiveSup_mwLowerExt (hg₁.add hg₂) x
  have hsup1 := hMW.isConstructiveSup_mwLowerExt hg₁ x
  have hsup2 := hMW.isConstructiveSup_mwLowerExt hg₂ x
  refine hsup12.le_iff.mpr ?_
  rintro _ ⟨a, rfl⟩
  have h1 := hsup1.le_of_mem ⟨a, rfl⟩
  have h2 := hsup2.le_of_mem ⟨a, rfl⟩
  simp only [Pi.add_apply]
  linarith

/-- Superadditivity of the upper McShane--Whitney extension:
${}^*g_1(x) + {}^*g_2(x) \le {}^*(g_1 + g_2)(x)$ at combined scale `σ₁ + σ₂`. -/
theorem mwUpperExt_add_ge {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ₁ σ₂ : ℝ}
    {g₁ g₂ : A → ℝ} (hg₁ : IsRealLipschitzWith σ₁ g₁) (hg₂ : IsRealLipschitzWith σ₂ g₂)
    (x : X) :
    mwUpperExt A σ₁ g₁ x + mwUpperExt A σ₂ g₂ x ≤ mwUpperExt A (σ₁ + σ₂) (g₁ + g₂) x := by
  have hle := mwLowerExt_add_le hMW hg₁.neg hg₂.neg x
  have hneg : -(g₁ + g₂) = (-g₁) + (-g₂) := funext fun a ↦ neg_add (g₁ a) (g₂ a)
  rw [mwUpperExt_eq_neg_mwLowerExt_neg A σ₁ g₁ x,
    mwUpperExt_eq_neg_mwLowerExt_neg A σ₂ g₂ x,
    mwUpperExt_eq_neg_mwLowerExt_neg A (σ₁ + σ₂) (g₁ + g₂) x, hneg]
  linarith

/-- Positive homogeneity of the lower McShane--Whitney extension: for `0 < c`,
$(c \cdot g)^*(x) = c \, g^*(x)$ at scale `|c| * σ`. -/
theorem mwLowerExt_smul_of_pos {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : 0 < c) (x : X) :
    mwLowerExt A (|c| * σ) (c • g) x = c * mwLowerExt A σ g x := by
  have hsup_cg := hMW.isConstructiveSup_mwLowerExt (hg.smul c) x
  have hsup_g := hMW.isConstructiveSup_mwLowerExt hg x
  rw [← Set.image_univ] at hsup_g
  have hscaled := (isConstructiveSup_image_mul_left_iff_of_pos hc).mpr hsup_g
  rw [Set.image_univ] at hscaled
  have hfun : (fun a : A ↦ c * (g a - σ * dist x a)) =
      fun a : A ↦ (c • g) a - (|c| * σ) * dist x a := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, abs_of_pos hc]; ring
  rw [hfun] at hscaled
  exact hsup_cg.unique hscaled

/-- Positive homogeneity of the upper McShane--Whitney extension: for `0 < c`,
${}^*(c \cdot g)(x) = c \, {}^*g(x)$ at scale `|c| * σ`. -/
theorem mwUpperExt_smul_of_pos {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : 0 < c) (x : X) :
    mwUpperExt A (|c| * σ) (c • g) x = c * mwUpperExt A σ g x := by
  have hneg : -(c • g) = c • (-g) := funext fun a ↦ (smul_neg c (g a)).symm
  rw [mwUpperExt_eq_neg_mwLowerExt_neg, hneg, mwLowerExt_smul_of_pos hMW hg.neg hc x,
    mwUpperExt_eq_neg_mwLowerExt_neg, mul_neg]

/-- Negative-scalar duality for the lower McShane--Whitney extension: for `c < 0`,
$(c \cdot g)^*(x) = c \, {}^*g(x)$ at scale `|c| * σ`. -/
theorem mwLowerExt_smul_of_neg {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : c < 0) (x : X) :
    mwLowerExt A (|c| * σ) (c • g) x = c * mwUpperExt A σ g x := by
  have hsup_cg := hMW.isConstructiveSup_mwLowerExt (hg.smul c) x
  have hinf_g := hMW.isConstructiveInf_mwUpperExt hg x
  rw [← Set.image_univ] at hinf_g
  have hscaled := (isConstructiveSup_image_mul_left_iff_of_neg hc).mpr hinf_g
  rw [Set.image_univ] at hscaled
  have hfun : (fun a : A ↦ c * (g a + σ * dist x a)) =
      fun a : A ↦ (c • g) a - (|c| * σ) * dist x a := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, abs_of_neg hc]; ring
  rw [hfun] at hscaled
  exact hsup_cg.unique hscaled

/-- Negative-scalar duality for the upper McShane--Whitney extension: for `c < 0`,
${}^*(c \cdot g)(x) = c \, g^*(x)$ at scale `|c| * σ`. -/
theorem mwUpperExt_smul_of_neg {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : c < 0) (x : X) :
    mwUpperExt A (|c| * σ) (c • g) x = c * mwLowerExt A σ g x := by
  have hneg : -(c • g) = c • (-g) := funext fun a ↦ (smul_neg c (g a)).symm
  rw [mwUpperExt_eq_neg_mwLowerExt_neg, hneg, mwLowerExt_smul_of_neg hMW hg.neg hc x,
    mwLowerExt_eq_neg_mwUpperExt_neg, mul_neg]

end Operations

/-! ### Subsection 2.2: Local McShane-Whitney pairs -/

section LocalMWPairs
variable {X : Type*} [PseudoMetricSpace X]

/-- Local McShane--Whitney pair predicate on `(X, A)`: every Bishop-bounded subset `B ⊆ A` is
contained in a subset `A' ⊆ A` such that `(X, A')` is a McShane--Whitney pair. -/
def IsLocalMWPair (A : Set X) : Prop :=
  ∀ B : Set X, B ⊆ A → IsBishopBounded B →
    ∃ A' : Set X, A' ⊆ A ∧ B ⊆ A' ∧ IsMcShaneWhitneyPair A'

lemma isLocalMWPair_def (A : Set X) :
    IsLocalMWPair A =
      ∀ B : Set X, B ⊆ A → IsBishopBounded B →
        ∃ A' : Set X, A' ⊆ A ∧ B ⊆ A' ∧ IsMcShaneWhitneyPair A' := by rfl
@[simp, grind =] lemma isLocalMWPair_iff {A : Set X} :
    IsLocalMWPair A ↔
      ∀ B : Set X, B ⊆ A → IsBishopBounded B →
        ∃ A' : Set X, A' ⊆ A ∧ B ⊆ A' ∧ IsMcShaneWhitneyPair A' := Iff.rfl

/-- Every McShane--Whitney pair `(X, A)` is a local McShane--Whitney pair. -/
theorem IsMcShaneWhitneyPair.isLocalMWPair {A : Set X} (hMW : IsMcShaneWhitneyPair A) :
    IsLocalMWPair A :=
  isLocalMWPair_iff.mpr fun _ hBA _ ↦ ⟨A, Subset.rfl, hBA, hMW⟩

/-- If `T ⊆ X` is totally bounded and `T ∩ A` is nonempty, then there exists a nonempty totally
bounded subset `S ⊆ X` satisfying `T ∩ A ⊆ S` and `S ⊆ A` (under standard Lean axioms `T ∩ A`
itself is totally bounded by `TotallyBounded.subset`, without requiring locatedness of `A`). -/
theorem exists_totallyBounded_superset_inter {A T : Set X} (hT : TotallyBounded T)
    (hinter : (T ∩ A).Nonempty) :
    ∃ S : Set X, S.Nonempty ∧ TotallyBounded S ∧ T ∩ A ⊆ S ∧ S ⊆ A :=
  ⟨T ∩ A, hinter, hT.subset Set.inter_subset_left, Subset.rfl, Set.inter_subset_right⟩

/-- On a locally totally bounded pseudometric space `X`, every subset `A ⊆ X` forms a local
McShane--Whitney pair `(X, A)` (under standard Lean axioms this holds for arbitrary `A ⊆ X`, not
only located subsets). -/
theorem isLocalMWPair_of_isLocallyTotallyBounded (hX : IsLocallyTotallyBounded X) (A : Set X) :
    IsLocalMWPair A := by
  refine isLocalMWPair_iff.mpr fun B hBA hB ↦ ?_
  obtain ⟨T, hBT, hTtb⟩ := isLocallyTotallyBounded_iff.mp hX B hB
  have hinter : (T ∩ A).Nonempty := hB.nonempty.mono (Set.subset_inter hBT hBA)
  obtain ⟨S, hSne, hStb, hTAS, hSA⟩ := exists_totallyBounded_superset_inter hTtb hinter
  exact ⟨S, hSA, (Set.subset_inter hBT hBA).trans hTAS,
    isMcShaneWhitneyPair_of_totallyBounded hSne hStb⟩

/-- Every locally totally bounded subset `A ⊆ X` forms a local McShane--Whitney pair `(X, A)`. -/
theorem isLocalMWPair_of_isLocallyTotallyBoundedSet {A : Set X}
    (hA : IsLocallyTotallyBoundedSet A) :
    IsLocalMWPair A := by
  refine isLocalMWPair_iff.mpr fun B hBA hB ↦ ?_
  obtain ⟨T, hBT, hTA, hTtb⟩ := isLocallyTotallyBoundedSet_iff.mp hA B hBA hB
  exact ⟨T, hTA, hBT, isMcShaneWhitneyPair_of_totallyBounded (hB.nonempty.mono hBT) hTtb⟩

end LocalMWPairs

end Papers.arxiv_1804_06757

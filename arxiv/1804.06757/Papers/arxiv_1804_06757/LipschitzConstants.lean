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

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_1804_06757.ConstructiveExtrema

/-!
# Slope Sets, Optimal Lipschitz Constants, and Dense Extensions

Formalization of Section 1 (slope sets, optimal Lipschitz constants, and dense extensions) of Iosif
Petrakis, *"McShane-Whitney extensions in constructive analysis"* (`arXiv:1804.06757v5`), proved
under standard Lean axioms: sets of Lipschitz and co-Lipschitz constants, pairwise
difference-quotient slope sets, Brouwerian reverse-mathematics witnesses for optimal Lipschitz
constants, strong and weak Lipschitz constants, unit-sphere representation of linear functionals on
normed spaces, and unique constant-preserving Lipschitz extensions from dense subsets into complete
metric spaces.

## Main declarations

* `Papers.arxiv_1804_06757.lipConstSet`, `Papers.arxiv_1804_06757.coLipConstSet`,
  `Papers.arxiv_1804_06757.distSlope`, `Papers.arxiv_1804_06757.slopeSet`.
* `Papers.arxiv_1804_06757.coLipConstSet_eq_lowerBounds_slopeSet_inter_Ici`,
  `Papers.arxiv_1804_06757.lipConstSet_eq_upperBounds_slopeSet_inter_Ici`,
  `Papers.arxiv_1804_06757.lipConstSet_eq_upperBounds_slopeSet`.
* `Papers.arxiv_1804_06757.pemWitnessInclusion`,
  `Papers.arxiv_1804_06757.wpem_of_isConstructiveInf_lipConstSet_pemWitnessInclusion`,
  `Papers.arxiv_1804_06757.isConstructiveInf_lipConstSet_of_isConstructiveSup_slopeSet`,
  `Papers.arxiv_1804_06757.isLUB_slopeSet_of_isConstructiveInf_lipConstSet`,
  `Papers.arxiv_1804_06757.isConstructiveInf_lipConstSet_of_isLUB_slopeSet`.
* `Papers.arxiv_1804_06757.HasLipschitzConst`,
  `Papers.arxiv_1804_06757.HasWeakLipschitzConst`,
  `Papers.arxiv_1804_06757.lipschitzConst`,
  `Papers.arxiv_1804_06757.slopeSet_linearMap_eq_image_sphere`,
  `Papers.arxiv_1804_06757.lipschitzConst_continuousLinearMap_eq_norm`.
* `Papers.arxiv_1804_06757.hasLipschitzConst_of_extension_preserving`,
  `Papers.arxiv_1804_06757.hasWeakLipschitzConst_of_extension_preserving`,
  `Papers.arxiv_1804_06757.isRealLipschitzWith_of_lipschitzConst_eq`,
  `Papers.arxiv_1804_06757.existsUnique_extension_of_dense`,
  `Papers.arxiv_1804_06757.denseLipschitzExtend`.

## Source correspondence

* `\label{def: M0}` (Def. 1.7, lines 608--614) — `lipConstSet`, `coLipConstSet`, `distSlope`,
  `slopeSet`.
* `\label{prp: m}` (Prop. 1.8, lines 617--620) —
  `coLipConstSet_eq_lowerBounds_slopeSet_inter_Ici`,
  `lipConstSet_eq_upperBounds_slopeSet_inter_Ici`, `lipConstSet_eq_upperBounds_slopeSet`,
  `coLipConstSet_id_real_ne_lowerBounds_slopeSet`,
  `lipConstSet_singleton_zero_ne_upperBounds_slopeSet`.
* `\label{prp: infsup}` (Prop. 1.9 & lines 641--672) — `pemWitnessInclusion`,
  `wpem_of_isConstructiveInf_lipConstSet_pemWitnessInclusion`,
  `isConstructiveInf_lipConstSet_of_isConstructiveSup_slopeSet`,
  `isLUB_slopeSet_of_isConstructiveInf_lipConstSet`,
  `isConstructiveInf_lipConstSet_singleton_zero`,
  `not_exists_isLUB_slopeSet_singleton_zero`,
  `isConstructiveInf_lipConstSet_of_isLUB_slopeSet`.
* `\label{def: L-norm}` (Def. 1.10 & lines 698--745) — `HasLipschitzConst`,
  `HasWeakLipschitzConst`, `lipschitzConst`, `slopeSet_linearMap_eq_image_sphere`,
  `lipschitzConst_continuousLinearMap_eq_norm`, `hasLipschitzConst_continuousLinearMap`,
  `HasLipschitzConst.isRealLipschitzWith`, `HasWeakLipschitzConst.isRealLipschitzWith`.
* `\label{prp: beforeLBP1}` (Prop. 1.11 & lines 747--772) —
  `hasLipschitzConst_of_extension_preserving`, `hasWeakLipschitzConst_of_extension_preserving`,
  `isRealLipschitzWith_of_lipschitzConst_eq`.
* `\label{prp: LBP1}` (Prop. 1.12, lines 779--785) — `existsUnique_extension_of_dense`,
  `denseLipschitzExtend`, `hasLipschitzConst_denseLipschitzExtend`,
  `hasWeakLipschitzConst_denseLipschitzExtend`, `hasLipschitzConst_of_dense_extension`,
  `hasWeakLipschitzConst_of_dense_extension`.
-/

public section

namespace Papers.arxiv_1804_06757

open Filter Metric Set Topology
open scoped NNReal Pointwise

/-! ### Section 1: Slope sets, optimal Lipschitz constants, and dense extensions -/

section PseudoMetricDefs
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The set $\Lambda(f)$ of nonnegative real Lipschitz constants of `f : X → Y`. -/
def lipConstSet (f : X → Y) : Set ℝ := {σ : ℝ | IsRealLipschitzWith σ f}
/-- The set $\Xi(f)$ of nonnegative real co-Lipschitz lower-bound constants of `f : X → Y`. -/
def coLipConstSet (f : X → Y) : Set ℝ :=
  {σ : ℝ | 0 ≤ σ ∧ ∀ x y : X, σ * dist x y ≤ dist (f x) (f y)}
/-- The pairwise difference quotient $\sigma_{x, y}(f) = \mathrm{dist}(f(x), f(y)) /
\mathrm{dist}(x, y)$. -/
noncomputable def distSlope (f : X → Y) (x y : X) : ℝ := dist (f x) (f y) / dist x y
/-- The slope set $M_0(f) = \{\sigma_{x, y}(f) \mid \mathrm{dist}(x, y) > 0\}$ of `f : X → Y`. -/
def slopeSet (f : X → Y) : Set ℝ := {r : ℝ | ∃ x y : X, 0 < dist x y ∧ r = distSlope f x y}

lemma lipConstSet_def (f : X → Y) : lipConstSet f = {σ : ℝ | IsRealLipschitzWith σ f} := by rfl
@[simp, grind =]
lemma mem_lipConstSet_iff {f : X → Y} {σ : ℝ} :
    σ ∈ lipConstSet f ↔ IsRealLipschitzWith σ f := Iff.rfl
lemma lipConstSet_nonempty_iff {f : X → Y} : (lipConstSet f).Nonempty ↔ IsLipschitz f :=
  isLipschitz_iff_exists_isRealLipschitzWith.symm
lemma sInf_lipConstSet_eq_lipschitzSeminorm (f : X → Y) :
    sInf (lipConstSet f) = lipschitzSeminorm f := by
  rw [lipschitzSeminorm_def, lipConstSet_def]; simp only [isRealLipschitzWith_iff]
lemma coLipConstSet_def (f : X → Y) :
    coLipConstSet f = {σ : ℝ | 0 ≤ σ ∧ ∀ x y : X, σ * dist x y ≤ dist (f x) (f y)} := by rfl
@[simp, grind =]
lemma mem_coLipConstSet_iff {f : X → Y} {σ : ℝ} :
    σ ∈ coLipConstSet f ↔ 0 ≤ σ ∧ ∀ x y : X, σ * dist x y ≤ dist (f x) (f y) := Iff.rfl
lemma zero_mem_coLipConstSet (f : X → Y) : (0 : ℝ) ∈ coLipConstSet f :=
  ⟨le_rfl, fun _ _ ↦ by simp⟩
lemma distSlope_def (f : X → Y) (x y : X) :
    distSlope f x y = dist (f x) (f y) / dist x y := by rfl
@[simp, grind =]
lemma distSlope_apply (f : X → Y) (x y : X) :
    distSlope f x y = dist (f x) (f y) / dist x y := by rfl
lemma distSlope_nonneg (f : X → Y) (x y : X) : 0 ≤ distSlope f x y :=
  div_nonneg dist_nonneg dist_nonneg
lemma distSlope_symm (f : X → Y) (x y : X) : distSlope f x y = distSlope f y x := by
  simp only [distSlope_apply, dist_comm]
lemma slopeSet_def (f : X → Y) :
    slopeSet f = {r : ℝ | ∃ x y : X, 0 < dist x y ∧ r = distSlope f x y} := by rfl
@[simp, grind =]
lemma mem_slopeSet_iff {f : X → Y} {r : ℝ} :
    r ∈ slopeSet f ↔ ∃ x y : X, 0 < dist x y ∧ r = distSlope f x y := Iff.rfl
lemma mem_slopeSet_iff_distinctPairs {f : X → Y} {r : ℝ} :
    r ∈ slopeSet f ↔ ∃ p ∈ distinctPairs X, r = distSlope f p.1 p.2 := by
  simp only [mem_slopeSet_iff, Prod.exists, mem_distinctPairs_iff]
lemma slopeSet_eq_image_distinctPairs (f : X → Y) :
    slopeSet f = (fun p : X × X ↦ distSlope f p.1 p.2) '' distinctPairs X := by
  ext r; rw [mem_slopeSet_iff_distinctPairs, Set.mem_image]
  exact ⟨fun ⟨p, hp, hr⟩ ↦ ⟨p, hp, hr.symm⟩, fun ⟨p, hp, hr⟩ ↦ ⟨p, hp, hr.symm⟩⟩
lemma nonneg_of_mem_slopeSet {f : X → Y} {r : ℝ} (hr : r ∈ slopeSet f) : 0 ≤ r := by
  obtain ⟨x, y, _, rfl⟩ := mem_slopeSet_iff.mp hr; exact distSlope_nonneg f x y
lemma slopeSet_eq_empty_of_subsingleton [Subsingleton X] (f : X → Y) : slopeSet f = ∅ := by
  ext r; simp only [mem_slopeSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x y hpos; rw [Subsingleton.elim x y, dist_self] at hpos; exact (lt_irrefl 0 hpos).elim

/-- Sharp co-Lipschitz constant characterization on pseudometric spaces:
$\Xi(f) = (M_0(f)] \cap [0, \infty)$. -/
theorem coLipConstSet_eq_lowerBounds_slopeSet_inter_Ici (f : X → Y) :
    coLipConstSet f = lowerBounds (slopeSet f) ∩ Set.Ici 0 := by
  ext σ; simp only [mem_coLipConstSet_iff, Set.mem_inter_iff, Set.mem_Ici, and_comm (a := 0 ≤ σ)]
  refine and_congr_left fun _ ↦ ⟨fun h r hr ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨x, y, hpos, rfl⟩ := mem_slopeSet_iff.mp hr; exact (le_div_iff₀ hpos).mpr (h x y)
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hpos
    · rw [← hd0, mul_zero]; exact dist_nonneg
    · exact (le_div_iff₀ hpos).mp (h ⟨x, y, hpos, rfl⟩)
end PseudoMetricDefs

section MetricSlopeIdentities
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Sharp Lipschitz constant characterization on separated metric spaces:
$\Lambda(f) = [M_0(f)) \cap [0, \infty)$. -/
theorem lipConstSet_eq_upperBounds_slopeSet_inter_Ici (f : X → Y) :
    lipConstSet f = upperBounds (slopeSet f) ∩ Set.Ici 0 := by
  ext σ; simp only [mem_lipConstSet_iff, isRealLipschitzWith_iff, Set.mem_inter_iff, Set.mem_Ici,
    and_comm (a := 0 ≤ σ)]
  refine and_congr_left fun _ ↦ ⟨fun h r hr ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨x, y, hpos, rfl⟩ := mem_slopeSet_iff.mp hr; exact (div_le_iff₀ hpos).mpr (h x y)
  · by_cases hxy : x = y
    · subst hxy; simp
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (h ⟨x, y, dist_pos.mpr hxy, rfl⟩)

lemma slopeSet_nonempty [Nontrivial X] (f : X → Y) : (slopeSet f).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X; exact ⟨distSlope f x y, x, y, dist_pos.mpr hxy, rfl⟩

/-- On any nontrivial metric space, every upper bound of `slopeSet f` is nonnegative, so
$\Lambda(f) = [M_0(f))$ holds unconditionally. -/
theorem lipConstSet_eq_upperBounds_slopeSet [Nontrivial X] (f : X → Y) :
    lipConstSet f = upperBounds (slopeSet f) := by
  rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici]
  ext σ; simp only [Set.mem_inter_iff, Set.mem_Ici, and_iff_left_iff_imp]
  intro hσ; obtain ⟨r, hr⟩ := slopeSet_nonempty f
  exact (nonneg_of_mem_slopeSet hr).trans (hσ hr)
end MetricSlopeIdentities

/-- Counterexample on `ℝ` refuting $\Xi(f) = (M_0(f)]$: `-1 ∈ lowerBounds (slopeSet id)` while
`-1 ∉ coLipConstSet id`. -/
theorem coLipConstSet_id_real_ne_lowerBounds_slopeSet :
    coLipConstSet (id : ℝ → ℝ) ≠ lowerBounds (slopeSet (id : ℝ → ℝ)) := by
  intro hEq
  have hmem : (-1 : ℝ) ∈ lowerBounds (slopeSet (id : ℝ → ℝ)) := fun _ hr ↦
    (by norm_num : (-1 : ℝ) ≤ 0).trans (nonneg_of_mem_slopeSet hr)
  rw [← hEq, mem_coLipConstSet_iff] at hmem; linarith [hmem.1]

/-- Counterexample on `({0} : Set ℝ)` refuting $\Lambda(f) = [M_0(f))$ without
`[Nontrivial X]`. -/
theorem lipConstSet_singleton_zero_ne_upperBounds_slopeSet :
    lipConstSet (fun _ : ({0} : Set ℝ) ↦ (0 : ℝ)) ≠
      upperBounds (slopeSet (fun _ : ({0} : Set ℝ) ↦ (0 : ℝ))) := by
  intro hEq
  have hmem : (-1 : ℝ) ∈ upperBounds (slopeSet (fun _ : ({0} : Set ℝ) ↦ (0 : ℝ))) := by
    rw [slopeSet_eq_empty_of_subsingleton]; simp
  rw [← hEq, mem_lipConstSet_iff, isRealLipschitzWith_iff] at hmem; linarith [hmem.1]

/-- Subtype inclusion `pemWitnessSet P → ℝ` relating existence of $\inf \Lambda(f)$ to the weak
principle of excluded middle. -/
def pemWitnessInclusion (P : Prop) : pemWitnessSet P → ℝ := Subtype.val

lemma pemWitnessInclusion_def (P : Prop) : pemWitnessInclusion P = Subtype.val := by rfl
@[simp, grind =]
lemma pemWitnessInclusion_apply (P : Prop) (a : pemWitnessSet P) :
    pemWitnessInclusion P a = a.1 := by rfl
lemma isRealLipschitzWith_one_pemWitnessInclusion (P : Prop) :
    IsRealLipschitzWith 1 (pemWitnessInclusion P) :=
  isRealLipschitzWith_iff.mpr ⟨zero_le_one, fun _ _ ↦ by simp [Subtype.dist_eq]⟩
lemma one_mem_lipConstSet_pemWitnessInclusion (P : Prop) :
    (1 : ℝ) ∈ lipConstSet (pemWitnessInclusion P) :=
  mem_lipConstSet_iff.mpr (isRealLipschitzWith_one_pemWitnessInclusion P)

private lemma zero_mem_lipConstSet_pemWitnessInclusion_of_not {P : Prop} (hnp : ¬ P) :
    (0 : ℝ) ∈ lipConstSet (pemWitnessInclusion P) := by
  refine mem_lipConstSet_iff.mpr (isRealLipschitzWith_iff.mpr ⟨le_rfl, fun x y ↦ ?_⟩)
  rcases mem_pemWitnessSet_iff.mp x.2 with hx0 | ⟨_, hp⟩
  · rcases mem_pemWitnessSet_iff.mp y.2 with hy0 | ⟨_, hp⟩
    · simp [hx0, hy0]
    · exact (hnp hp).elim
  · exact (hnp hp).elim

private lemma one_le_of_mem_lipConstSet_pemWitnessInclusion {P : Prop} (hp : P) {σ : ℝ}
    (hσ : σ ∈ lipConstSet (pemWitnessInclusion P)) : 1 ≤ σ := by
  have hle := (mem_lipConstSet_iff.mp hσ).dist_le_mul ⟨1, one_mem_pemWitnessSet_iff.mpr hp⟩
    ⟨0, zero_mem_pemWitnessSet P⟩
  simpa [Subtype.dist_eq, Real.dist_eq] using hle

lemma isConstructiveInf_lipConstSet_pemWitnessInclusion_one_iff {P : Prop} :
    IsConstructiveInf (lipConstSet (pemWitnessInclusion P)) 1 ↔ P := by
  refine ⟨fun hm ↦ by_contra fun hnp ↦ ?_, fun hp ↦ isConstructiveInf_iff.mpr ⟨fun _ hσ ↦
    one_le_of_mem_lipConstSet_pemWitnessInclusion hp hσ,
    fun _ hε ↦ ⟨1, one_mem_lipConstSet_pemWitnessInclusion P, by linarith⟩⟩⟩
  linarith [hm.le_of_mem (zero_mem_lipConstSet_pemWitnessInclusion_of_not hnp)]

lemma isConstructiveInf_lipConstSet_pemWitnessInclusion_zero_iff {P : Prop} :
    IsConstructiveInf (lipConstSet (pemWitnessInclusion P)) 0 ↔ ¬ P := by
  refine ⟨fun hm hp ↦ ?_, fun hnp ↦ isConstructiveInf_iff.mpr
    ⟨fun _ hσ ↦ (mem_lipConstSet_iff.mp hσ).nonneg,
      fun _ hε ↦ ⟨0, zero_mem_lipConstSet_pemWitnessInclusion_of_not hnp, by linarith⟩⟩⟩
  obtain ⟨σ, hσ, hlt⟩ := hm.exists_lt_add zero_lt_one
  linarith [one_le_of_mem_lipConstSet_pemWitnessInclusion hp hσ]

/-- Constructive cotransitivity deduction for $\inf \Lambda(f)$ on `pemWitnessInclusion P` (proved
without invoking `Classical.em`): if `m` is a constructive infimum of
`lipConstSet (pemWitnessInclusion P)` and `0 < m ∨ m < 1`, then `(m = 0 ∧ ¬ P) ∨ (0 < m ∧ ¬¬ P)`
(hence `¬ P ∨ ¬¬ P`). -/
theorem wpem_of_isConstructiveInf_lipConstSet_pemWitnessInclusion {P : Prop} {m : ℝ}
    (hm : IsConstructiveInf (lipConstSet (pemWitnessInclusion P)) m)
    (htri : 0 < m ∨ m < 1) : (m = 0 ∧ ¬ P) ∨ (0 < m ∧ ¬¬ P) := by
  rcases htri with hpos | hlt1
  · exact Or.inr ⟨hpos, fun hnp ↦ by
      linarith [hm.le_of_mem (zero_mem_lipConstSet_pemWitnessInclusion_of_not hnp)]⟩
  · have hnp : ¬ P := fun hp ↦ by
      obtain ⟨σ, hσ, hσ_lt⟩ := hm.exists_lt_of_gt hlt1
      linarith [one_le_of_mem_lipConstSet_pemWitnessInclusion hp hσ]
    exact Or.inl ⟨le_antisymm (hm.le_of_mem (zero_mem_lipConstSet_pemWitnessInclusion_of_not hnp))
      (hm.ge_iff.mpr fun _ hσ ↦ (mem_lipConstSet_iff.mp hσ).nonneg), hnp⟩

section InfSupDuality
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- If `l` is the constructive supremum of `slopeSet f`, then `l` is both the constructive infimum
and the least element of `lipConstSet f`. -/
theorem isConstructiveInf_lipConstSet_of_isConstructiveSup_slopeSet {f : X → Y} {l : ℝ}
    (hl : IsConstructiveSup (slopeSet f) l) :
    IsConstructiveInf (lipConstSet f) l ∧ IsLeast (lipConstSet f) l := by
  obtain ⟨r, hr⟩ := hl.nonempty
  have hl_mem : l ∈ lipConstSet f := by
    rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici]
    exact ⟨hl.mem_upperBounds, (nonneg_of_mem_slopeSet hr).trans (hl.le_of_mem hr)⟩
  have hl_lb : l ∈ lowerBounds (lipConstSet f) := fun σ hσ ↦ by
    rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici] at hσ; exact hl.isLUB.2 hσ.1
  exact ⟨isConstructiveInf_iff.mpr ⟨hl_lb, fun _ hε ↦ ⟨l, hl_mem, by linarith⟩⟩, ⟨hl_mem, hl_lb⟩⟩

/-- On a nontrivial metric space, if `v` is the constructive infimum of `lipConstSet f`, then `v`
is the least upper bound of `slopeSet f`. -/
theorem isLUB_slopeSet_of_isConstructiveInf_lipConstSet [Nontrivial X] {f : X → Y} {v : ℝ}
    (hv : IsConstructiveInf (lipConstSet f) v) : IsLUB (slopeSet f) v := by
  have hEq := lipConstSet_eq_upperBounds_slopeSet f
  refine ⟨fun _ hr ↦ hv.ge_iff.mpr fun _ hσ ↦ ?_, ?_⟩
  · rw [hEq] at hσ; exact hσ hr
  · rw [← hEq]; exact hv.mem_lowerBounds

/-- If `l` is the least upper bound of `slopeSet f`, then `l` is the constructive infimum of
`lipConstSet f`. -/
theorem isConstructiveInf_lipConstSet_of_isLUB_slopeSet {f : X → Y} {l : ℝ}
    (hl : IsLUB (slopeSet f) l) : IsConstructiveInf (lipConstSet f) l := by
  have hne : (slopeSet f).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hub : l - 1 ∈ upperBounds (slopeSet f) := by simp [hempty]
    linarith [hl.2 hub]
  obtain ⟨r, hr⟩ := hne
  have hEq : lipConstSet f = upperBounds (slopeSet f) := by
    rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici]
    ext σ; simp only [Set.mem_inter_iff, Set.mem_Ici, and_iff_left_iff_imp]
    exact fun hσ ↦ (nonneg_of_mem_slopeSet hr).trans (hσ hr)
  rw [hEq]; exact isConstructiveInf_upperBounds_of_isLUB hl
end InfSupDuality

/-- On `({0} : Set ℝ)`, the zero map has `0` as constructive infimum of `lipConstSet`. -/
theorem isConstructiveInf_lipConstSet_singleton_zero :
    IsConstructiveInf (lipConstSet (fun _ : ({0} : Set ℝ) ↦ (0 : ℝ))) 0 := by
  have hEq : lipConstSet (fun _ : ({0} : Set ℝ) ↦ (0 : ℝ)) = Set.Ici 0 := by
    rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici, slopeSet_eq_empty_of_subsingleton]; simp
  rw [hEq]; exact isConstructiveInf_iff.mpr ⟨fun _ hσ ↦ hσ, fun _ hε ↦ ⟨0, le_rfl, by linarith⟩⟩

/-- On `({0} : Set ℝ)`, `slopeSet` of the zero map is empty and admits no `IsLUB` in `ℝ`. -/
theorem not_exists_isLUB_slopeSet_singleton_zero :
    ¬ ∃ l : ℝ, IsLUB (slopeSet (fun _ : ({0} : Set ℝ) ↦ (0 : ℝ))) l := by
  rintro ⟨l, hl⟩; rw [slopeSet_eq_empty_of_subsingleton] at hl
  have hub : l - 1 ∈ upperBounds (∅ : Set ℝ) := by simp
  linarith [hl.2 hub]

section LipschitzConstants
section PseudoMetric
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Existence of the strong (constructive) Lipschitz constant $L(f) = \sup M_0(f)$. -/
def HasLipschitzConst (f : X → Y) : Prop := ∃ l : ℝ, IsConstructiveSup (slopeSet f) l

/-- Existence of the weak Lipschitz constant $L^*(f) = \mathrm{lub}\, M_0(f)$. -/
def HasWeakLipschitzConst (f : X → Y) : Prop := ∃ l : ℝ, IsLUB (slopeSet f) l

/-- Value of the Lipschitz constant $\sup M_0(f)$ (or weak Lipschitz constant
$\mathrm{lub}\, M_0(f)$ when `HasWeakLipschitzConst f` holds), defined as `sSup (slopeSet f)`.
When `slopeSet f` is empty or unbounded above, `sSup` evaluates to the totalized default `0`. -/
noncomputable def lipschitzConst (f : X → Y) : ℝ := sSup (slopeSet f)

lemma hasLipschitzConst_def (f : X → Y) :
    HasLipschitzConst f = ∃ l : ℝ, IsConstructiveSup (slopeSet f) l := by rfl
@[simp, grind =]
lemma hasLipschitzConst_iff {f : X → Y} :
    HasLipschitzConst f ↔ ∃ l : ℝ, IsConstructiveSup (slopeSet f) l := Iff.rfl
lemma hasWeakLipschitzConst_def (f : X → Y) :
    HasWeakLipschitzConst f = ∃ l : ℝ, IsLUB (slopeSet f) l := by rfl
@[simp, grind =]
lemma hasWeakLipschitzConst_iff {f : X → Y} :
    HasWeakLipschitzConst f ↔ ∃ l : ℝ, IsLUB (slopeSet f) l := Iff.rfl
lemma lipschitzConst_def (f : X → Y) : lipschitzConst f = sSup (slopeSet f) := by rfl

lemma lipschitzConst_nonneg (f : X → Y) : 0 ≤ lipschitzConst f :=
  Real.sSup_nonneg fun _ hr ↦ nonneg_of_mem_slopeSet hr
lemma lipschitzConst_eq_zero_of_subsingleton [Subsingleton X] (f : X → Y) :
    lipschitzConst f = 0 := by
  rw [lipschitzConst_def, slopeSet_eq_empty_of_subsingleton, Real.sSup_empty]
lemma HasLipschitzConst.hasWeakLipschitzConst {f : X → Y} (hf : HasLipschitzConst f) :
    HasWeakLipschitzConst f := let ⟨l, hl⟩ := hf; ⟨l, hl.isLUB⟩
lemma HasWeakLipschitzConst.nonempty_slopeSet {f : X → Y} (hf : HasWeakLipschitzConst f) :
    (slopeSet f).Nonempty := by
  obtain ⟨l, hl⟩ := hf; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hub : l - 1 ∈ upperBounds (slopeSet f) := by simp [hempty]
  linarith [hl.2 hub]
lemma lipschitzConst_eq_of_isLUB {f : X → Y} {l : ℝ} (hl : IsLUB (slopeSet f) l) :
    lipschitzConst f = l :=
  hl.csSup_eq (HasWeakLipschitzConst.nonempty_slopeSet ⟨l, hl⟩)
lemma lipschitzConst_eq_of_isConstructiveSup {f : X → Y} {l : ℝ}
    (hl : IsConstructiveSup (slopeSet f) l) : lipschitzConst f = l := hl.csSup_eq
lemma HasWeakLipschitzConst.isLUB {f : X → Y} (hf : HasWeakLipschitzConst f) :
    IsLUB (slopeSet f) (lipschitzConst f) := by
  obtain ⟨l, hl⟩ := hf; rwa [lipschitzConst_eq_of_isLUB hl]
lemma HasLipschitzConst.isConstructiveSup {f : X → Y} (hf : HasLipschitzConst f) :
    IsConstructiveSup (slopeSet f) (lipschitzConst f) := by
  obtain ⟨l, hl⟩ := hf; rwa [lipschitzConst_eq_of_isConstructiveSup hl]
end PseudoMetric

section MetricAttainment
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- On a metric space, if `f` has a weak Lipschitz constant, then `f` is Lipschitz with constant
`lipschitzConst f`. -/
theorem HasWeakLipschitzConst.isRealLipschitzWith {f : X → Y} (hf : HasWeakLipschitzConst f) :
    IsRealLipschitzWith (lipschitzConst f) f := by
  rw [← mem_lipConstSet_iff, lipConstSet_eq_upperBounds_slopeSet_inter_Ici]
  exact ⟨hf.isLUB.1, lipschitzConst_nonneg f⟩
/-- On a metric space, if `f` has a strong Lipschitz constant, then `f` is Lipschitz with constant
`lipschitzConst f`. -/
theorem HasLipschitzConst.isRealLipschitzWith {f : X → Y} (hf : HasLipschitzConst f) :
    IsRealLipschitzWith (lipschitzConst f) f := hf.hasWeakLipschitzConst.isRealLipschitzWith
lemma HasWeakLipschitzConst.isLipschitz {f : X → Y} (hf : HasWeakLipschitzConst f) :
    IsLipschitz f := hf.isRealLipschitzWith.isLipschitz
lemma HasLipschitzConst.isLipschitz {f : X → Y} (hf : HasLipschitzConst f) :
    IsLipschitz f := hf.isRealLipschitzWith.isLipschitz

/-- When `f` has a weak Lipschitz constant on a metric space, `lipschitzConst f` agrees with
`lipschitzSeminorm f`. -/
theorem lipschitzConst_eq_lipschitzSeminorm_of_hasWeakLipschitzConst {f : X → Y}
    (hf : HasWeakLipschitzConst f) : lipschitzConst f = lipschitzSeminorm f := by
  rw [← sInf_lipConstSet_eq_lipschitzSeminorm]
  exact (isConstructiveInf_lipConstSet_of_isLUB_slopeSet hf.isLUB).csInf_eq.symm

/-- On a nontrivial metric space, every Lipschitz map admits a strong Lipschitz constant (in Lean
with standard axioms). -/
theorem hasLipschitzConst_of_isLipschitz [Nontrivial X] {f : X → Y} (hf : IsLipschitz f) :
    HasLipschitzConst f := by
  obtain ⟨σ, hσ⟩ := isLipschitz_iff_exists_isRealLipschitzWith.mp hf
  have hmem : σ ∈ lipConstSet f := mem_lipConstSet_iff.mpr hσ
  rw [lipConstSet_eq_upperBounds_slopeSet] at hmem
  exact exists_isConstructiveSup_of_nonempty_of_bddAbove (slopeSet_nonempty f) ⟨σ, hmem⟩
end MetricAttainment
end LipschitzConstants

section NormedLinearFunctional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any real-linear functional `f : E →ₗ[ℝ] ℝ` on a real normed space, `slopeSet f` coincides
with `{|f x| | ‖x‖ = 1}` on the unit sphere. -/
theorem slopeSet_linearMap_eq_image_sphere (f : E →ₗ[ℝ] ℝ) :
    slopeSet f = (fun x : E ↦ |f x|) '' sphere (0 : E) 1 := by
  ext r; simp only [mem_slopeSet_iff, distSlope_apply, Set.mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x, y, hpos, rfl⟩
    have hd_eq : dist x y = ‖x - y‖ := dist_eq_norm x y
    have hnorm_pos : 0 < ‖x - y‖ := hd_eq ▸ hpos
    refine ⟨‖x - y‖⁻¹ • (x - y), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    · rw [map_smul, map_sub, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos),
        Real.dist_eq, hd_eq, inv_mul_eq_div]
  · rintro ⟨u, hu, rfl⟩
    have hdist1 : dist u 0 = 1 := by simpa only [dist_zero_right] using hu
    exact ⟨u, 0, by linarith, by rw [hdist1, div_one, Real.dist_eq, map_zero, sub_zero]⟩

lemma slopeSet_continuousLinearMap_eq_image_sphere (f : E →L[ℝ] ℝ) :
    slopeSet f = (fun x : E ↦ |f x|) '' sphere (0 : E) 1 :=
  slopeSet_linearMap_eq_image_sphere f.toLinearMap

/-- For any continuous linear functional `f : E →L[ℝ] ℝ`, `lipschitzConst f = ‖f‖`. -/
theorem lipschitzConst_continuousLinearMap_eq_norm (f : E →L[ℝ] ℝ) : lipschitzConst f = ‖f‖ := by
  rw [lipschitzConst_def, slopeSet_continuousLinearMap_eq_image_sphere]
  simpa only [Real.norm_eq_abs] using f.sSup_sphere_eq_norm

/-- On a nontrivial real normed space, every `f : E →L[ℝ] ℝ` has a strong Lipschitz constant. -/
theorem hasLipschitzConst_continuousLinearMap [Nontrivial E] (f : E →L[ℝ] ℝ) :
    HasLipschitzConst f :=
  hasLipschitzConst_of_isLipschitz (isLipschitz_of_lipschitzWith f.lipschitzWith)
end NormedLinearFunctional

section ExtensionPreservation
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

private lemma slopeSet_subset_of_extension {A : Set X} {f : A → Y} {g : X → Y}
    (hext : ∀ a : A, g a = f a) : slopeSet f ⊆ slopeSet g := by
  rintro r ⟨a, b, hpos, rfl⟩; refine ⟨a.1, b.1, hpos, ?_⟩
  simp only [distSlope_apply, hext a, hext b, Subtype.dist_eq]

private lemma mem_upperBounds_slopeSet_of_isRealLipschitzWith {h : X → Y} {σ : ℝ}
    (hσ : IsRealLipschitzWith σ h) : σ ∈ upperBounds (slopeSet h) := by
  have hmem : σ ∈ lipConstSet h := mem_lipConstSet_iff.mpr hσ
  rw [lipConstSet_eq_upperBounds_slopeSet_inter_Ici] at hmem; exact hmem.1

/-- If `g : X → Y` extends `f : A → Y` and preserves every real Lipschitz constant of `f`, then
existence of the strong Lipschitz constant transfers from `f` to `g` with
`lipschitzConst g = lipschitzConst f`. -/
theorem hasLipschitzConst_of_extension_preserving {A : Set X} {f : A → Y} {g : X → Y}
    (hext : ∀ a : A, g a = f a)
    (hpres : ∀ σ : ℝ, IsRealLipschitzWith σ f → IsRealLipschitzWith σ g)
    (hf : HasLipschitzConst f) :
    HasLipschitzConst g ∧ lipschitzConst g = lipschitzConst f := by
  have hg_ub := mem_upperBounds_slopeSet_of_isRealLipschitzWith (hpres _ hf.isRealLipschitzWith)
  have hsub := slopeSet_subset_of_extension hext
  have hg_sup : IsConstructiveSup (slopeSet g) (lipschitzConst f) :=
    isConstructiveSup_iff.mpr ⟨hg_ub, fun _ hε ↦ by
      obtain ⟨r, hr, hlt⟩ := hf.isConstructiveSup.exists_gt_sub hε; exact ⟨r, hsub hr, hlt⟩⟩
  exact ⟨⟨lipschitzConst f, hg_sup⟩, lipschitzConst_eq_of_isConstructiveSup hg_sup⟩

/-- If `g : X → Y` extends `f : A → Y` and preserves every real Lipschitz constant of `f`, then
existence of the weak Lipschitz constant transfers from `f` to `g` with
`lipschitzConst g = lipschitzConst f`. -/
theorem hasWeakLipschitzConst_of_extension_preserving {A : Set X} {f : A → Y} {g : X → Y}
    (hext : ∀ a : A, g a = f a)
    (hpres : ∀ σ : ℝ, IsRealLipschitzWith σ f → IsRealLipschitzWith σ g)
    (hf : HasWeakLipschitzConst f) :
    HasWeakLipschitzConst g ∧ lipschitzConst g = lipschitzConst f := by
  have hg_ub := mem_upperBounds_slopeSet_of_isRealLipschitzWith (hpres _ hf.isRealLipschitzWith)
  have hsub := slopeSet_subset_of_extension hext
  have hg_lub : IsLUB (slopeSet g) (lipschitzConst f) :=
    ⟨hg_ub, fun _ hm ↦ hf.isLUB.2 fun _ hr ↦ hm (hsub hr)⟩
  exact ⟨⟨lipschitzConst f, hg_lub⟩, lipschitzConst_eq_of_isLUB hg_lub⟩

/-- Converse constant-preservation property: if `f : A → Y` and `g : X → Y` both possess strong
Lipschitz constants and `lipschitzConst f = lipschitzConst g`, then every real Lipschitz constant
of `f` is also a real Lipschitz constant of `g`. -/
theorem isRealLipschitzWith_of_lipschitzConst_eq {A : Set X} {f : A → Y} {g : X → Y}
    (hf : HasLipschitzConst f) (hg : HasLipschitzConst g)
    (hEq : lipschitzConst f = lipschitzConst g) {σ : ℝ} (hσ : IsRealLipschitzWith σ f) :
    IsRealLipschitzWith σ g :=
  hg.isRealLipschitzWith.mono
    (hEq ▸ hf.isConstructiveSup.le_iff.mpr (mem_upperBounds_slopeSet_of_isRealLipschitzWith hσ))
end ExtensionPreservation

section DenseExtension
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]

/-- Every Lipschitz map `f : D → Y` from a dense subset `D ⊆ X` into a complete metric space `Y`
extends uniquely to a map `g : X → Y` agreeing with `f` on `D` and preserving every real Lipschitz
constant of `f`. -/
theorem existsUnique_extension_of_dense {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) :
    ∃! g : X → Y, (∀ d : D, g d = f d) ∧
      ∀ σ : ℝ, IsRealLipschitzWith σ f → IsRealLipschitzWith σ g := by
  have hui := isUniformEmbedding_subtype_val (p := (· ∈ D)).isUniformInducing
  have hdr : DenseRange (Subtype.val : D → X) := hD.denseRange_val
  have hdi : IsDenseInducing (Subtype.val : D → X) := hD.isDenseInducing_val
  let g : X → Y := hD.extend f
  have hext : ∀ d : D, g d = f d := uniformly_extend_of_ind hui hdr hf.uniformContinuous
  have hspec : ∀ x : X, Tendsto f (comap (Subtype.val : D → X) (𝓝 x)) (𝓝 (g x)) :=
    uniformly_extend_spec hui hdr hf.uniformContinuous
  have hpres : ∀ σ : ℝ, IsRealLipschitzWith σ f → IsRealLipschitzWith σ g := fun σ hσ ↦
    isRealLipschitzWith_iff.mpr ⟨hσ.nonneg, fun x₁ x₂ ↦ by
      let F₁ : Filter D := comap (Subtype.val : D → X) (𝓝 x₁)
      let F₂ : Filter D := comap (Subtype.val : D → X) (𝓝 x₂)
      have hprod_ne : (F₁ ×ˢ F₂).NeBot :=
        Filter.prod_neBot.mpr ⟨hdi.comap_nhds_neBot x₁, hdi.comap_nhds_neBot x₂⟩
      have ht_lhs :=
        Filter.Tendsto.dist ((hspec x₁).comp tendsto_fst) ((hspec x₂).comp tendsto_snd)
      have ht_rhs : Tendsto (fun q : D × D ↦ σ * dist (q.1 : X) (q.2 : X)) (F₁ ×ˢ F₂)
          (𝓝 (σ * dist x₁ x₂)) :=
        tendsto_const_nhds.mul (Filter.Tendsto.dist
          ((tendsto_comap (f := (Subtype.val : D → X))).comp tendsto_fst)
          ((tendsto_comap (f := (Subtype.val : D → X))).comp tendsto_snd))
      exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
        (Filter.Eventually.of_forall fun q ↦ hσ.dist_le_mul q.1 q.2)⟩
  refine ⟨g, ⟨hext, hpres⟩, fun g' ⟨hext', hpres'⟩ ↦ ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := isLipschitz_iff_exists_isRealLipschitzWith.mp hf
  exact (hD.extend_unique hext' (hpres' σ₀ hσ₀).uniformContinuous.continuous).symm

/-- Canonical constant-preserving Lipschitz extension of `f : D → Y` from a dense subset `D ⊆ X`
into a complete metric space `Y`. -/
noncomputable def denseLipschitzExtend {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) : X → Y :=
  (existsUnique_extension_of_dense hD hf).choose

lemma denseLipschitzExtend_def {D : Set X} (hD : Dense D) {f : D → Y} (hf : IsLipschitz f) :
    denseLipschitzExtend hD hf = (existsUnique_extension_of_dense hD hf).choose := by rfl
@[simp, grind =]
theorem denseLipschitzExtend_apply_coe {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) (d : D) : denseLipschitzExtend hD hf d = f d :=
  (existsUnique_extension_of_dense hD hf).choose_spec.1.1 d
lemma denseLipschitzExtend_isRealLipschitzWith {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) {σ : ℝ} (hσ : IsRealLipschitzWith σ f) :
    IsRealLipschitzWith σ (denseLipschitzExtend hD hf) :=
  (existsUnique_extension_of_dense hD hf).choose_spec.1.2 σ hσ
lemma denseLipschitzExtend_isLipschitz {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) : IsLipschitz (denseLipschitzExtend hD hf) := by
  obtain ⟨_, hσ⟩ := isLipschitz_iff_exists_isRealLipschitzWith.mp hf
  exact (denseLipschitzExtend_isRealLipschitzWith hD hf hσ).isLipschitz
lemma denseLipschitzExtend_unique {D : Set X} (hD : Dense D) {f : D → Y} (hf : IsLipschitz f)
    {g : X → Y} (hext : ∀ d : D, g d = f d)
    (hpres : ∀ σ : ℝ, IsRealLipschitzWith σ f → IsRealLipschitzWith σ g) :
    g = denseLipschitzExtend hD hf :=
  (existsUnique_extension_of_dense hD hf).choose_spec.2 g ⟨hext, hpres⟩
lemma eq_denseLipschitzExtend_of_continuous {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) {g : X → Y} (hext : ∀ d : D, g d = f d) (hg : Continuous g) :
    g = denseLipschitzExtend hD hf :=
  (hD.extend_unique hext hg).symm.trans (hD.extend_unique (denseLipschitzExtend_apply_coe hD hf)
    (denseLipschitzExtend_isLipschitz hD hf).continuous)
lemma denseLipschitzExtend_eq_extend {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) : denseLipschitzExtend hD hf = hD.extend f :=
  (hD.extend_unique (denseLipschitzExtend_apply_coe hD hf)
    (denseLipschitzExtend_isLipschitz hD hf).continuous).symm

/-- If `f : D → Y` has a strong Lipschitz constant, then `denseLipschitzExtend hD hf` also has a
strong Lipschitz constant and preserves `lipschitzConst`. -/
theorem hasLipschitzConst_denseLipschitzExtend {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) (hLf : HasLipschitzConst f) :
    HasLipschitzConst (denseLipschitzExtend hD hf) ∧
      lipschitzConst (denseLipschitzExtend hD hf) = lipschitzConst f :=
  hasLipschitzConst_of_extension_preserving (denseLipschitzExtend_apply_coe hD hf)
    (fun _ hσ ↦ denseLipschitzExtend_isRealLipschitzWith hD hf hσ) hLf

/-- If `f : D → Y` has a weak Lipschitz constant, then `denseLipschitzExtend hD hf` also has a
weak Lipschitz constant and preserves `lipschitzConst`. -/
theorem hasWeakLipschitzConst_denseLipschitzExtend {D : Set X} (hD : Dense D) {f : D → Y}
    (hf : IsLipschitz f) (hLf : HasWeakLipschitzConst f) :
    HasWeakLipschitzConst (denseLipschitzExtend hD hf) ∧
      lipschitzConst (denseLipschitzExtend hD hf) = lipschitzConst f :=
  hasWeakLipschitzConst_of_extension_preserving (denseLipschitzExtend_apply_coe hD hf)
    (fun _ hσ ↦ denseLipschitzExtend_isRealLipschitzWith hD hf hσ) hLf

/-- Any continuous extension `g : X → Y` of `f : D → Y` from a dense subset `D ⊆ X` into a
complete metric space `Y` preserves strong Lipschitz constants. -/
theorem hasLipschitzConst_of_dense_extension {D : Set X} (hD : Dense D) {f : D → Y} {g : X → Y}
    (hext : ∀ d : D, g d = f d) (hg : Continuous g) (hLf : HasLipschitzConst f) :
    HasLipschitzConst g ∧ lipschitzConst g = lipschitzConst f := by
  rw [eq_denseLipschitzExtend_of_continuous hD hLf.isLipschitz hext hg]
  exact hasLipschitzConst_denseLipschitzExtend hD hLf.isLipschitz hLf

/-- Any continuous extension `g : X → Y` of `f : D → Y` from a dense subset `D ⊆ X` into a
complete metric space `Y` preserves weak Lipschitz constants. -/
theorem hasWeakLipschitzConst_of_dense_extension {D : Set X} (hD : Dense D) {f : D → Y}
    {g : X → Y} (hext : ∀ d : D, g d = f d) (hg : Continuous g) (hLf : HasWeakLipschitzConst f) :
    HasWeakLipschitzConst g ∧ lipschitzConst g = lipschitzConst f := by
  rw [eq_denseLipschitzExtend_of_continuous hD hLf.isLipschitz hext hg]
  exact hasWeakLipschitzConst_denseLipschitzExtend hD hLf.isLipschitz hLf

end DenseExtension

end Papers.arxiv_1804_06757

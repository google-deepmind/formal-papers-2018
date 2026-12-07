module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Papers.arxiv_1811_01170.HilbertUnitalCone

/-!
# Positive Maps Between Unital Hilbert `*`-Spaces (Section 4.1)

Formalization of Section 4.1 (`\label{subsecPM11}`, `\label{remUHS}`, `\label{remHSop}`,
`\label{propKom1}`) of Anar Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch
factorizations and entanglement breaking maps* (`arXiv:1811.01170`, `arXiv:1811.01170v2`).

Given unital Hilbert `*`-spaces `(K, u)` and `(H, e)` and a Hermitian Hilbert basis `b` of `H`
with `b i₀ = e`, this module defines `H`-supports, unital `H`-supports, and type-`p` `H`-supports
in `K`, constructs the bounded `*`-linear positive operator `T_k : K →L[ℂ] H` with operator norm
bound `‖T_k‖ ≤ 8√2 sup_f ‖k_f‖`, characterizes Hilbert–Schmidt and nuclear/trace-class `T_k`
(`remHSop`), and establishes the bijection between (unital) positive linear maps `(K, u) → (H, e)`
and (unital) `H`-supports in `K` (`propKom1`), including automatic continuity of algebraic positive
maps. See `Papers.«arxiv-1811.01170».L2UnitalSpace` for Section 4.2 (`\label{subsecL1XM}`).

## Main declarations

* `Papers.«arxiv-1811.01170».IsHSupportIn`, `IsUnitalHSupportIn`, `IsHSupportOfType`,
  `IsPositiveHilbertMap`, `IsUnitalPositiveHilbertMap`: `H`-supports, unital `H`-supports,
  type-`p` `H`-supports in `(K, u)`, and (unital) positive linear maps `(K, u) → (H, e)`.
* `Papers.«arxiv-1811.01170».remUHS`, `remUHS_of_eq_unit`: Remark `\label{remUHS}` characterizing
  unital `H`-supports on the Hermitian orthogonal complement `K_h^u`.
* `Papers.«arxiv-1811.01170».supportOp`, `supportOp_mem_hilbertCone`, `supportOp_star`,
  `norm_supportOp_le`: the bounded positive `*`-linear operator `T_k : K →L[ℂ] H` associated with
  an `H`-support `k` and the operator norm bound `‖T_k‖ ≤ 8√2 sup_f ‖k_f‖`.
* `Papers.«arxiv-1811.01170».remHSop_isHilbertSchmidt_iff`, `remHSop_hilbertSchmidtNorm_sq`,
  `remHSop_nuclear_of_type_one`, `remHSop`: Remark `\label{remHSop}` (Hilbert–Schmidt and
  nuclear/trace-class criteria for `T_k`).
* `Papers.«arxiv-1811.01170».propKom1`, `propKom1_unital`: Proposition `\label{propKom1}`
  representing every (unital) positive linear map `T : (K, u) → (H, e)` uniquely as `T = T_k` for
  a (unital) `H`-support `k` in `K`.

## Source correspondence

* `main.tex`, Section 4.1 (`\label{subsecPM11}`, lines 2501–2676):
  `\label{remUHS}`, `\label{remHSop}`, `\label{propKom1}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder ENNReal InnerProductSpace lp Topology Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Finite-Sum / `tsum` Helpers Off a Distinguished Index -/

section TsumOffIndex

private lemma summable_and_tsum_le_of_finset_sum_off {ι : Type*} (i₀ : ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ}
    (hfin : ∀ s : Finset ι, i₀ ∉ s → ∑ i ∈ s, g i ≤ B) :
    Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1) ∧
      (∑' x : {i : ι // i ≠ i₀}, g x.1) ≤ B := by
  have hsub : ∀ t : Finset {i : ι // i ≠ i₀}, ∑ x ∈ t, g x.1 ≤ B := fun t ↦ by
    let s : Finset ι := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hi₀ : i₀ ∉ s := by
      intro hm
      obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm
      exact x.2 hx
    simpa [s] using hfin s hi₀
  have hsum : Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1) :=
    summable_of_sum_le (fun x ↦ hg x.1) hsub
  exact ⟨hsum, hsum.tsum_le_of_sum_le hsub⟩

private lemma finset_sum_off_le_of_summable_tsum_le {ι : Type*} (i₀ : ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ}
    (hsum : Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1))
    (hle : (∑' x : {i : ι // i ≠ i₀}, g x.1) ≤ B)
    (s : Finset ι) (hi₀ : i₀ ∉ s) : ∑ i ∈ s, g i ≤ B := by
  let emb : {i : ι // i ∈ s} ↪ {i : ι // i ≠ i₀} :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ hi₀ (h ▸ x.2)⟩,
      by intro a b h; injection h with h'; exact Subtype.ext h'⟩
  let t : Finset {i : ι // i ≠ i₀} := s.attach.map emb
  have heq : ∑ i ∈ s, g i = ∑ x ∈ t, g x.1 := by
    rw [Finset.sum_map]; exact (Finset.sum_attach s g).symm
  exact heq ▸ (hsum.sum_le_tsum t fun x _ ↦ hg x.1).trans hle

private lemma summable_and_tsum_le_full_of_off {ι : Type*} (i₀ : ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ}
    (hsum : Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1))
    (hle : (∑' x : {i : ι // i ≠ i₀}, g x.1) ≤ B) :
    Summable g ∧ (∑' i : ι, g i) ≤ g i₀ + B := by
  classical
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, g i ≤ g i₀ + B := fun s ↦ by
    have hoff := finset_sum_off_le_of_summable_tsum_le i₀ hg hsum hle (s.erase i₀)
      (Finset.notMem_erase i₀ s)
    by_cases hmem : i₀ ∈ s
    · rw [← Finset.add_sum_erase s g hmem]; linarith
    · rw [Finset.erase_eq_of_notMem hmem] at hoff; linarith [hg i₀]
  have hs : Summable g := summable_of_sum_le hg hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
end TsumOffIndex

/-! ### 2. `H`-Supports, Unital `H`-Supports, and Remark `remUHS` -/

section HSupportDefs
variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [StarAddMonoid K]

/-- An `H`-support in a unital Hilbert `*`-space `(K, u)` indexed by `(ι, i₀)` is a bounded family
`k : ι → K` of Hermitian vectors such that `k i₀ ∈ hilbertCone u` and
`∑_{f ≠ i₀} (η, k_f)² ≤ (η, k_{i₀})²` (with summability) for all `η ∈ hilbertCone u`
(lines 2506–2512). Under Mathlib's inner product convention, Dosi's `(η, k_f)` is `⟪k f, η⟫_ℂ`. -/
def IsHSupportIn (u : K) (i₀ : ι) (k : ι → K) : Prop :=
  (∀ f : ι, star (k f) = k f) ∧ BddAbove (Set.range fun f : ι ↦ ‖k f‖) ∧ k i₀ ∈ hilbertCone u ∧
  ∀ η ∈ hilbertCone u,
    Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, η⟫_ℂ).re ^ 2) ∧
    (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, η⟫_ℂ).re ^ 2) ≤ (⟪k i₀, η⟫_ℂ).re ^ 2

theorem isHSupportIn_def (u : K) (i₀ : ι) (k : ι → K) :
    IsHSupportIn u i₀ k =
      ((∀ f : ι, star (k f) = k f) ∧ BddAbove (Set.range fun f : ι ↦ ‖k f‖) ∧
      k i₀ ∈ hilbertCone u ∧ ∀ η ∈ hilbertCone u,
        Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, η⟫_ℂ).re ^ 2) ∧
        (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, η⟫_ℂ).re ^ 2) ≤ (⟪k i₀, η⟫_ℂ).re ^ 2) := rfl

@[simp] theorem isHSupportIn_iff {u : K} {i₀ : ι} {k : ι → K} :
    IsHSupportIn u i₀ k ↔
      (∀ f : ι, star (k f) = k f) ∧ BddAbove (Set.range fun f : ι ↦ ‖k f‖) ∧
      k i₀ ∈ hilbertCone u ∧ ∀ η ∈ hilbertCone u,
        Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, η⟫_ℂ).re ^ 2) ∧
        (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, η⟫_ℂ).re ^ 2) ≤ (⟪k i₀, η⟫_ℂ).re ^ 2 := Iff.rfl

/-- Finite-subsum characterization of `IsHSupportIn`. -/
theorem isHSupportIn_iff_finset_sum {u : K} {i₀ : ι} {k : ι → K} :
    IsHSupportIn u i₀ k ↔
      (∀ f : ι, star (k f) = k f) ∧ BddAbove (Set.range fun f : ι ↦ ‖k f‖) ∧
      k i₀ ∈ hilbertCone u ∧ ∀ η ∈ hilbertCone u, ∀ s : Finset ι, i₀ ∉ s →
        (∑ f ∈ s, (⟪k f, η⟫_ℂ).re ^ 2) ≤ (⟪k i₀, η⟫_ℂ).re ^ 2 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun η hη ↦ finset_sum_off_le_of_summable_tsum_le i₀
      (g := fun f : ι ↦ (⟪k f, η⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _) (h4 η hη).1 (h4 η hη).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun η hη ↦ summable_and_tsum_le_of_finset_sum_off i₀
      (g := fun f : ι ↦ (⟪k f, η⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _) (h4 η hη)⟩

namespace IsHSupportIn
theorem star_eq {u : K} {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (f : ι) :
    star (k f) = k f := hk.1 f
theorem bddAbove {u : K} {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    BddAbove (Set.range fun f : ι ↦ ‖k f‖) := hk.2.1
theorem unit_mem {u : K} {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    k i₀ ∈ hilbertCone u := hk.2.2.1
theorem summable_sq {u : K} {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K}
    (hη : η ∈ hilbertCone u) :
    Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, η⟫_ℂ).re ^ 2) := (hk.2.2.2 η hη).1
theorem tsum_sq_le {u : K} {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K}
    (hη : η ∈ hilbertCone u) :
    (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, η⟫_ℂ).re ^ 2) ≤ (⟪k i₀, η⟫_ℂ).re ^ 2 := (hk.2.2.2 η hη).2
end IsHSupportIn

/-- A unital `H`-support in `(K, u)` is an `H`-support `k` satisfying `(k_{i₀}, u) = 1` and
`(k_f, u) = 0` for all `f ≠ i₀` (lines 2528–2530). -/
def IsUnitalHSupportIn (u : K) (i₀ : ι) (k : ι → K) : Prop :=
  IsHSupportIn u i₀ k ∧ ⟪u, k i₀⟫_ℂ = 1 ∧ ∀ f : ι, f ≠ i₀ → ⟪u, k f⟫_ℂ = 0
theorem isUnitalHSupportIn_def (u : K) (i₀ : ι) (k : ι → K) :
    IsUnitalHSupportIn u i₀ k =
      (IsHSupportIn u i₀ k ∧ ⟪u, k i₀⟫_ℂ = 1 ∧ ∀ f : ι, f ≠ i₀ → ⟪u, k f⟫_ℂ = 0) := rfl
@[simp] theorem isUnitalHSupportIn_iff {u : K} {i₀ : ι} {k : ι → K} :
    IsUnitalHSupportIn u i₀ k ↔
      IsHSupportIn u i₀ k ∧ ⟪u, k i₀⟫_ℂ = 1 ∧ ∀ f : ι, f ≠ i₀ → ⟪u, k f⟫_ℂ = 0 := Iff.rfl

/-- An `H`-support `k` in `(K, u)` is of type `p` (`p = 1, 2`) if `∑_f ‖k_f‖^p < ∞`
(lines 2547–2548). -/
def IsHSupportOfType (p : ℕ) (u : K) (i₀ : ι) (k : ι → K) : Prop :=
  IsHSupportIn u i₀ k ∧ Summable fun f : ι ↦ ‖k f‖ ^ p
theorem isHSupportOfType_def (p : ℕ) (u : K) (i₀ : ι) (k : ι → K) :
    IsHSupportOfType p u i₀ k = (IsHSupportIn u i₀ k ∧ Summable fun f : ι ↦ ‖k f‖ ^ p) := rfl
@[simp] theorem isHSupportOfType_iff {p : ℕ} {u : K} {i₀ : ι} {k : ι → K} :
    IsHSupportOfType p u i₀ k ↔ IsHSupportIn u i₀ k ∧ Summable fun f : ι ↦ ‖k f‖ ^ p := Iff.rfl

/-- Every `H`-support of type `1` is also of type `2` (`ℓ¹ ⊆ ℓ²`). -/
theorem IsHSupportOfType.two_of_one {u : K} {i₀ : ι} {k : ι → K}
    (hk : IsHSupportOfType 1 u i₀ k) : IsHSupportOfType 2 u i₀ k := by
  have h1 : Summable fun f : ι ↦ ‖k f‖ := by simpa using hk.2
  refine ⟨hk.1, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun f ↦ ?_)
    (h1.mul_left (∑' j : ι, ‖k j‖))⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h1.le_tsum f fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
end HSupportDefs

section HSupportProperties
variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [StarAddMonoid K] [StarModule ℂ K] [IsHilbertStarSpace K]

/-- If `k` is an `H`-support in `(K, u)`, then `(η, k_{i₀}) ≥ 0` for every `η ∈ hilbertCone u`
(lines 2513–2526). -/
theorem IsHSupportIn.inner_unit_index_nonneg {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K} (hη : η ∈ hilbertCone u) :
    0 ≤ (⟪k i₀, η⟫_ℂ).re := by
  have hk_cone := (mem_hilbertCone_iff_projPerp hu_star hu_norm).mp hk.unit_mem
  have hη_cone := (mem_hilbertCone_iff_projPerp hu_star hu_norm).mp hη
  set r_e : ℝ := (⟪u, k i₀⟫_ℂ).re; set s : ℝ := (⟪u, η⟫_ℂ).re
  have hr_e : 0 ≤ r_e := (norm_nonneg _).trans hk_cone.2
  have hk_split : k i₀ = projPerp u (k i₀) + (r_e : ℂ) • u := by
    rw [show (r_e : ℂ) = ⟪u, k i₀⟫_ℂ from inner_eq_re_of_hermitian hk_cone.1 hu_star]
    simp [projPerp_apply]
  have hη_split : η = projPerp u η + (s : ℂ) • u := by
    rw [show (s : ℂ) = ⟪u, η⟫_ℂ from inner_eq_re_of_hermitian hη_cone.1 hu_star]
    simp [projPerp_apply]
  have hval : (⟪k i₀, η⟫_ℂ).re = (⟪projPerp u (k i₀), projPerp u η⟫_ℂ).re + r_e * s := by
    conv_lhs => rw [hk_split, hη_split]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_projPerp_eq_zero hu_norm η,
      ← inner_conj_symm (projPerp u (k i₀)) u, inner_projPerp_eq_zero hu_norm (k i₀),
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu_norm]
    simp [Complex.add_re, Complex.mul_re]
  have hcs : |(⟪projPerp u (k i₀), projPerp u η⟫_ℂ).re| ≤ r_e * s :=
    calc |(⟪projPerp u (k i₀), projPerp u η⟫_ℂ).re|
        ≤ ‖⟪projPerp u (k i₀), projPerp u η⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖projPerp u (k i₀)‖ * ‖projPerp u η‖ := norm_inner_le_norm _ _
      _ ≤ r_e * s := mul_le_mul hk_cone.2 hη_cone.2 (norm_nonneg _) hr_e
  linarith [(abs_le.mp hcs).1]

/-- For any `H`-support `k` in `(K, u)`, `∑_{f ≠ i₀} r_f² ≤ r_{i₀}²` where `r_f = (k_f, u)`
(lines 2526–2528). -/
theorem IsHSupportIn.tsum_inner_unit_sq_le {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪u, k f.1⟫_ℂ).re ^ 2) ∧
      (∑' f : {f : ι // f ≠ i₀}, (⟪u, k f.1⟫_ℂ).re ^ 2) ≤ (⟪u, k i₀⟫_ℂ).re ^ 2 := by
  have hu_mem : u ∈ hilbertCone u := (isUnitalCone_hilbertCone hu_star hu_norm).unit_mem
  have hsymm : ∀ f : ι, (⟪u, k f⟫_ℂ).re = (⟪k f, u⟫_ℂ).re := fun f ↦
    by simpa using inner_re_symm (𝕜 := ℂ) u (k f)
  simp_rw [hsymm]; exact ⟨hk.summable_sq hu_mem, hk.tsum_sq_le hu_mem⟩

/-- If `k` is a unital `H`-support in `(K, u)`, then `k i₀ - u ∈ closedUnitBallHermPerp u`
(lines 2528–2535). -/
theorem IsUnitalHSupportIn.sub_unit_mem_closedUnitBallHermPerp {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsUnitalHSupportIn u i₀ k) :
    k i₀ - u ∈ closedUnitBallHermPerp u := by
  have hk_cone := (mem_hilbertCone_iff_projPerp hu_star hu_norm).mp hk.1.unit_mem
  have hproj : projPerp u (k i₀) = k i₀ - u := by rw [projPerp_apply, hk.2.1, one_smul]
  refine ⟨by rw [star_sub, hk_cone.1, hu_star], ?_, ?_⟩
  · rw [← hproj]; exact inner_projPerp_eq_zero hu_norm (k i₀)
  · have h := hk_cone.2; rw [hproj, hk.2.1, Complex.one_re] at h; exact h

/-- **Remark `\label{remUHS}`** (lines 2532–2545): for a bounded Hermitian family `k : ι → K`
with `k i₀ - u ∈ ball K_h^u` and `k_f ⊥ u` for `f ≠ i₀`, `k` is a unital `H`-support in `(K, u)`
if and only if `∑_{f ≠ i₀} (η₀, k_f)² ≤ ((η₀, k_{i₀}) + ‖η₀‖)²` for all `η₀ ∈ K_h^u`. -/
theorem remUHS {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K}
    (hk_star : ∀ f : ι, star (k f) = k f)
    (hk_bdd : BddAbove (Set.range fun f : ι ↦ ‖k f‖))
    (hk_unit : k i₀ - u ∈ closedUnitBallHermPerp u)
    (hk_perp : ∀ f : ι, f ≠ i₀ → ⟪u, k f⟫_ℂ = 0) :
    IsUnitalHSupportIn u i₀ k ↔
      ∀ η₀ ∈ hilbertHermPerp u,
        Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, η₀⟫_ℂ).re ^ 2) ∧
        (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, η₀⟫_ℂ).re ^ 2) ≤
          ((⟪k i₀, η₀⟫_ℂ).re + ‖η₀‖) ^ 2 := by
  have hku_eq : ⟪u, k i₀⟫_ℂ = 1 := sub_eq_zero.mp <| by
    simpa [inner_sub_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu_norm] using hk_unit.2.1
  have hki₀_cone : k i₀ ∈ hilbertCone u := by
    simpa using add_smul_unit_mem_hilbertCone hu_star hu_norm ⟨hk_unit.1, hk_unit.2.1⟩ hk_unit.2.2
  have hperp_symm : ∀ f : ι, f ≠ i₀ → ⟪k f, u⟫_ℂ = 0 := fun f hf ↦ by
    rw [← inner_conj_symm, hk_perp f hf, map_zero]
  have hki₀_u : ⟪k i₀, u⟫_ℂ = 1 := by rw [← inner_conj_symm, hku_eq, map_one]
  constructor
  · intro hk η₀ hη₀
    let η : K := η₀ + (‖η₀‖ : ℂ) • u
    have hη_mem : η ∈ hilbertCone u := add_smul_unit_mem_hilbertCone hu_star hu_norm hη₀ le_rfl
    have hterm : ∀ f : {f : ι // f ≠ i₀}, (⟪k f.1, η₀⟫_ℂ).re ^ 2 = (⟪k f.1, η⟫_ℂ).re ^ 2 :=
      fun f ↦ by dsimp only [η]; rw [inner_add_right, inner_smul_right, hperp_symm f.1 f.2]; simp
    have hki₀_η : (⟪k i₀, η⟫_ℂ).re = (⟪k i₀, η₀⟫_ℂ).re + ‖η₀‖ := by
      dsimp only [η]; rw [inner_add_right, inner_smul_right, hki₀_u]; simp
    simp_rw [hterm]
    exact ⟨hk.1.summable_sq hη_mem, (hk.1.tsum_sq_le hη_mem).trans_eq (by rw [hki₀_η])⟩
  · intro hcond
    refine ⟨⟨hk_star, hk_bdd, hki₀_cone, fun η hη ↦ ?_⟩, hku_eq, hk_perp⟩
    have hη_cone := (mem_hilbertCone_iff_projPerp hu_star hu_norm).mp hη
    let η₀ : K := projPerp u η
    let r : ℝ := (⟪u, η⟫_ℂ).re
    have hη₀_mem : η₀ ∈ hilbertHermPerp u := projPerp_mem_hilbertHermPerp hu_star hu_norm hη_cone.1
    have hη_split : η = η₀ + (r : ℂ) • u := by
      rw [show (r : ℂ) = ⟪u, η⟫_ℂ from inner_eq_re_of_hermitian hη_cone.1 hu_star]
      simp [η₀, projPerp_apply]
    have hterm : ∀ f : {f : ι // f ≠ i₀}, (⟪k f.1, η⟫_ℂ).re ^ 2 = (⟪k f.1, η₀⟫_ℂ).re ^ 2 :=
      fun f ↦ by
        conv_lhs => rw [hη_split]
        rw [inner_add_right, inner_smul_right, hperp_symm f.1 f.2]; simp
    obtain ⟨hsum, hle⟩ := hcond η₀ hη₀_mem
    simp_rw [hterm]
    refine ⟨hsum, hle.trans ?_⟩
    have hki₀_η₀ : (⟪k i₀, η₀⟫_ℂ).re = (⟪k i₀ - u, η₀⟫_ℂ).re := by
      rw [inner_sub_left, hη₀_mem.2, sub_zero]
    have hcs : |(⟪k i₀, η₀⟫_ℂ).re| ≤ ‖η₀‖ := by
      rw [hki₀_η₀]
      calc |(⟪k i₀ - u, η₀⟫_ℂ).re| ≤ ‖⟪k i₀ - u, η₀⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖k i₀ - u‖ * ‖η₀‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖η₀‖ := mul_le_mul_of_nonneg_right hk_unit.2.2 (norm_nonneg _)
        _ = ‖η₀‖ := one_mul _
    have hnonneg : 0 ≤ (⟪k i₀, η₀⟫_ℂ).re + ‖η₀‖ := by linarith [(abs_le.mp hcs).1]
    have hki₀_η : (⟪k i₀, η⟫_ℂ).re = (⟪k i₀, η₀⟫_ℂ).re + r := by
      conv_lhs => rw [hη_split]
      rw [inner_add_right, inner_smul_right, hki₀_u]; simp
    rw [hki₀_η]
    have hle_base : (⟪k i₀, η₀⟫_ℂ).re + ‖η₀‖ ≤ (⟪k i₀, η₀⟫_ℂ).re + r := by linarith [hη_cone.2]
    exact (sq_le_sq₀ hnonneg (hnonneg.trans hle_base)).mpr hle_base

/-- Specialization of Remark `\label{remUHS}` when `k i₀ = u`: `(η₀, k_{i₀}) = 0` for all
`η₀ ∈ K_h^u` (lines 2542–2544). -/
theorem remUHS_of_eq_unit {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {i₀ : ι}
    {k : ι → K} (hk_star : ∀ f : ι, star (k f) = k f)
    (hk_bdd : BddAbove (Set.range fun f : ι ↦ ‖k f‖))
    (hk_eq : k i₀ = u)
    (hk_perp : ∀ f : ι, f ≠ i₀ → ⟪u, k f⟫_ℂ = 0) :
    IsUnitalHSupportIn u i₀ k ↔
      ∀ η₀ ∈ hilbertHermPerp u,
        Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, η₀⟫_ℂ).re ^ 2) ∧
        (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, η₀⟫_ℂ).re ^ 2) ≤ ‖η₀‖ ^ 2 := by
  have hk_unit : k i₀ - u ∈ closedUnitBallHermPerp u := by
    rw [hk_eq, sub_self]; exact ⟨star_zero K, inner_zero_right u, by simp⟩
  rw [remUHS hu_star hu_norm hk_star hk_bdd hk_unit hk_perp]
  refine forall₂_congr fun η₀ hη₀ ↦ and_congr_right fun _ ↦ ?_
  rw [hk_eq, hη₀.2, Complex.zero_re, zero_add]

end HSupportProperties

/-! ### 3. The Positive Operator `T_k`, Norm Bound, and Remark `remHSop` -/

section PositiveMapDefs
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [StarAddMonoid K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]

/-- Positive linear map predicate `T(hilbertCone u) ⊆ hilbertCone e` between unital Hilbert
`*`-spaces (line 2553). -/
def IsPositiveHilbertMap (u : K) (e : H) (T : K →ₗ[ℂ] H) : Prop :=
  ∀ η ∈ hilbertCone u, T η ∈ hilbertCone e
theorem isPositiveHilbertMap_def (u : K) (e : H) (T : K →ₗ[ℂ] H) :
    IsPositiveHilbertMap u e T = (∀ η ∈ hilbertCone u, T η ∈ hilbertCone e) := rfl
@[simp] theorem isPositiveHilbertMap_iff {u : K} {e : H} {T : K →ₗ[ℂ] H} :
    IsPositiveHilbertMap u e T ↔ ∀ η ∈ hilbertCone u, T η ∈ hilbertCone e := Iff.rfl

/-- Unital positive linear map predicate `T(hilbertCone u) ⊆ hilbertCone e` and `T u = e`
(line 2589). -/
def IsUnitalPositiveHilbertMap (u : K) (e : H) (T : K →ₗ[ℂ] H) : Prop :=
  IsPositiveHilbertMap u e T ∧ T u = e
theorem isUnitalPositiveHilbertMap_def (u : K) (e : H) (T : K →ₗ[ℂ] H) :
    IsUnitalPositiveHilbertMap u e T = (IsPositiveHilbertMap u e T ∧ T u = e) := rfl
@[simp] theorem isUnitalPositiveHilbertMap_iff {u : K} {e : H} {T : K →ₗ[ℂ] H} :
    IsUnitalPositiveHilbertMap u e T ↔ IsPositiveHilbertMap u e T ∧ T u = e := Iff.rfl
end PositiveMapDefs

section SupportOperator
variable {K H ι : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [StarAddMonoid K] [StarModule ℂ K]
  [IsHilbertStarSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem memℓp_inner_of_hilbertCone {u : K} {i₀ : ι} {k : ι → K}
    (hk : IsHSupportIn u i₀ k) {η : K} (hη : η ∈ hilbertCone u) :
    Memℓp (fun f : ι ↦ ⟪k f, η⟫_ℂ) 2 ∧
      (∑' f : ι, ‖⟪k f, η⟫_ℂ‖ ^ 2) ≤ 2 * (⟪k i₀, η⟫_ℂ).re ^ 2 := by
  have hnorm_sq : ∀ f : ι, ‖⟪k f, η⟫_ℂ‖ ^ 2 = (⟪k f, η⟫_ℂ).re ^ 2 := fun f ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      inner_real_of_hermitian hη.1 (hk.star_eq f)]; ring
  obtain ⟨hs_full, hle_full⟩ := summable_and_tsum_le_full_of_off i₀
    (g := fun f : ι ↦ (⟪k f, η⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _)
    (hk.summable_sq hη) (hk.tsum_sq_le hη)
  simp_rw [← hnorm_sq] at hs_full hle_full; rw [hnorm_sq i₀] at hle_full
  exact ⟨(memℓp_gen_iff (by norm_num)).mpr (by simpa using hs_full), by linarith⟩

/-- For any `H`-support `k` in `(K, u)` and any `η ∈ K`, the inner-product family
`f ↦ ⟪k f, η⟫_ℂ` belongs to `ℓ²(ι, ℂ)`. -/
theorem IsHSupportIn.memℓp_inner {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (η : K) :
    Memℓp (fun f : ι ↦ ⟪k f, η⟫_ℂ) 2 := by
  have hc := isUnitalCone_hilbertCone hu_star hu_norm
  have hherm : ∀ x : K, star x = x → Memℓp (fun f : ι ↦ ⟪k f, x⟫_ℂ) 2 := fun x hx ↦ by
    obtain ⟨a, ha, d, hd, rfl⟩ := hc.sub_span_hermitian hx
    have hsub : (fun f : ι ↦ ⟪k f, a - d⟫_ℂ) =
        (fun f : ι ↦ ⟪k f, a⟫_ℂ) - fun f : ι ↦ ⟪k f, d⟫_ℂ := by ext f; simp [inner_sub_right]
    exact hsub ▸ (memℓp_inner_of_hilbertCone hk ha).1.sub (memℓp_inner_of_hilbertCone hk hd).1
  have hre := hherm _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace η))
  have him := hherm _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace η))
  have hsplit : (fun f : ι ↦ ⟪k f, η⟫_ℂ) =
      (fun f : ι ↦ ⟪k f, realPart η⟫_ℂ) + Complex.I • fun f : ι ↦ ⟪k f, imaginaryPart η⟫_ℂ := by
    ext f; conv_lhs => rw [← realPart_add_I_smul_imaginaryPart η]
    simp [inner_add_right, inner_smul_right]
  exact hsplit ▸ hre.add (him.const_smul Complex.I)

/-- Coordinate linear map `K →ₗ[ℂ] ℓ²(ι, ℂ)` sending `η` to `f ↦ ⟪k f, η⟫_ℂ` for an `H`-support
`k`. -/
def supportCoeffLinear {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) : K →ₗ[ℂ] ℓ²(ι, ℂ) where
  toFun η := ⟨fun f ↦ ⟪k f, η⟫_ℂ, hk.memℓp_inner hu_star hu_norm η⟩
  map_add' x y := lp.ext (funext fun f ↦ inner_add_right (k f) x y)
  map_smul' c x := lp.ext (funext fun f ↦ inner_smul_right (k f) x c)

@[simp] theorem supportCoeffLinear_apply {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (η : K) (f : ι) :
    (supportCoeffLinear hu_star hu_norm hk η : ι → ℂ) f = ⟪k f, η⟫_ℂ := rfl

private lemma norm_supportCoeffLinear_le_of_cone {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K}
    (hη : η ∈ hilbertCone u) :
    ‖supportCoeffLinear hu_star hu_norm hk η‖ ≤ Real.sqrt 2 * (⟪k i₀, η⟫_ℂ).re := by
  have hre_nonneg : 0 ≤ (⟪k i₀, η⟫_ℂ).re := hk.inner_unit_index_nonneg hu_star hu_norm hη
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hre_nonneg)).mp ?_
  have hnorm_rpow : ‖supportCoeffLinear hu_star hu_norm hk η‖ ^ (2 : ℝ) =
      ∑' f : ι, ‖⟪k f, η⟫_ℂ‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (supportCoeffLinear hu_star hu_norm hk η)
  simp only [Real.rpow_two] at hnorm_rpow
  rw [hnorm_rpow, mul_pow, Real.sq_sqrt zero_le_two]
  exact (memℓp_inner_of_hilbertCone hk hη).2

private lemma norm_supportCoeffLinear_le_of_hermitian {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K}
    (hη : star η = η) :
    ‖supportCoeffLinear hu_star hu_norm hk η‖ ≤ 4 * Real.sqrt 2 * (⨆ f : ι, ‖k f‖) * ‖η‖ := by
  have : Nonempty ι := ⟨i₀⟩
  set L := supportCoeffLinear hu_star hu_norm hk; set M : ℝ := ⨆ f : ι, ‖k f‖
  have hM_ge : ‖k i₀‖ ≤ M := le_ciSup hk.bddAbove i₀
  have hM_nonneg : 0 ≤ M := (norm_nonneg (k i₀)).trans hM_ge
  have hunit_ball : ∀ x : K, star x = x → ‖x‖ ≤ 1 → ‖L x‖ ≤ 4 * Real.sqrt 2 * M :=
    fun x hx hx_norm ↦ by
      let x₀ : K := projPerp u x
      have hx₀_mem : x₀ ∈ hilbertHermPerp u := projPerp_mem_hilbertHermPerp hu_star hu_norm hx
      have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq hu_norm x
      have hx₀_norm : ‖x₀‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        linarith [sq_nonneg ‖⟪u, x⟫_ℂ‖]
      have hux_norm : ‖⟪u, x⟫_ℂ‖ ≤ 1 :=
        (norm_inner_le_norm u x).trans (by rw [hu_norm, one_mul]; exact hx_norm)
      have hx_split : x = x₀ + ⟪u, x⟫_ℂ • u := by simp [x₀, projPerp_apply]
      have hc1 : x₀ + u ∈ hilbertCone u := by
        simpa using add_smul_unit_mem_hilbertCone hu_star hu_norm hx₀_mem hx₀_norm
      have hcu : u ∈ hilbertCone u := (isUnitalCone_hilbertCone hu_star hu_norm).unit_mem
      have hL1 := norm_supportCoeffLinear_le_of_cone hu_star hu_norm hk hc1
      have hLu := norm_supportCoeffLinear_le_of_cone hu_star hu_norm hk hcu
      have hLx₀ : ‖L x₀‖ ≤ ‖L (x₀ + u)‖ + ‖L u‖ := by
        conv_lhs => rw [show x₀ = (x₀ + u) - u by abel, map_sub]
        exact norm_sub_le _ _
      have hsum3 : (⟪k i₀, x₀ + u⟫_ℂ).re + 2 * (⟪k i₀, u⟫_ℂ).re =
          (⟪k i₀, x₀ + (3 : ℂ) • u⟫_ℂ).re := by simp [inner_add_right, inner_smul_right]; ring
      have h3_norm : ‖x₀ + (3 : ℂ) • u‖ ≤ 4 :=
        calc ‖x₀ + (3 : ℂ) • u‖ ≤ ‖x₀‖ + ‖(3 : ℂ) • u‖ := norm_add_le _ _
          _ = ‖x₀‖ + 3 := by rw [norm_smul, hu_norm]; norm_num
          _ ≤ 4 := by linarith
      have hin3 : (⟪k i₀, x₀ + (3 : ℂ) • u⟫_ℂ).re ≤ 4 * M :=
        calc (⟪k i₀, x₀ + (3 : ℂ) • u⟫_ℂ).re
            ≤ ‖⟪k i₀, x₀ + (3 : ℂ) • u⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖k i₀‖ * ‖x₀ + (3 : ℂ) • u‖ := norm_inner_le_norm _ _
          _ ≤ M * 4 := mul_le_mul hM_ge h3_norm (norm_nonneg _) hM_nonneg
          _ = 4 * M := by ring
      calc ‖L x‖ = ‖L x₀ + ⟪u, x⟫_ℂ • L u‖ := by conv_lhs => rw [hx_split, map_add, map_smul]
        _ ≤ ‖L x₀‖ + ‖⟪u, x⟫_ℂ‖ * ‖L u‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
        _ ≤ ‖L x₀‖ + 1 * ‖L u‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hux_norm (norm_nonneg _))
        _ ≤ ‖L (x₀ + u)‖ + 2 * ‖L u‖ := by linarith
        _ ≤ Real.sqrt 2 * (⟪k i₀, x₀ + u⟫_ℂ).re + 2 * (Real.sqrt 2 * (⟪k i₀, u⟫_ℂ).re) :=
            add_le_add hL1 (mul_le_mul_of_nonneg_left hLu zero_le_two)
        _ = Real.sqrt 2 * (⟪k i₀, x₀ + (3 : ℂ) • u⟫_ℂ).re := by rw [← hsum3]; ring
        _ ≤ Real.sqrt 2 * (4 * M) := mul_le_mul_of_nonneg_left hin3 (Real.sqrt_nonneg _)
        _ = 4 * Real.sqrt 2 * M := by ring
  by_cases h0 : ‖η‖ = 0
  · simp [norm_eq_zero.mp h0]
  · have hpos : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg η) (Ne.symm h0)
    let x : K := (‖η‖⁻¹ : ℝ) • η
    have hx_star : star x = x := by dsimp only [x]; rw [star_smul, star_trivial, hη]
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hbd := hunit_ball x hx_star hx_norm
    have hLx : ‖L x‖ = ‖η‖⁻¹ * ‖L η‖ := by
      rw [show x = ((‖η‖⁻¹ : ℝ) : ℂ) • η from (Complex.coe_smul _ _).symm, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rwa [hLx, inv_mul_le_iff₀ hpos, mul_comm] at hbd

theorem norm_supportCoeffLinear_le {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (η : K) :
    ‖supportCoeffLinear hu_star hu_norm hk η‖ ≤ 8 * Real.sqrt 2 * (⨆ f : ι, ‖k f‖) * ‖η‖ := by
  have : Nonempty ι := ⟨i₀⟩
  set L := supportCoeffLinear hu_star hu_norm hk; set M : ℝ := ⨆ f : ι, ‖k f‖
  have hM_nonneg : 0 ≤ M := (norm_nonneg (k i₀)).trans (le_ciSup hk.bddAbove i₀)
  have hpyth := norm_sq_eq_realPart_sq_add_imaginaryPart_sq η
  have hre_le : ‖realPart η‖ ≤ ‖η‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [sq_nonneg ‖imaginaryPart η‖]
  have him_le : ‖imaginaryPart η‖ ≤ ‖η‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [sq_nonneg ‖realPart η‖]
  have h1 := norm_supportCoeffLinear_le_of_hermitian hu_star hu_norm hk
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace η))
  have h2 := norm_supportCoeffLinear_le_of_hermitian hu_star hu_norm hk
    (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace η))
  calc ‖L η‖ = ‖L (realPart η) + Complex.I • L (imaginaryPart η)‖ := by
        conv_lhs => rw [← realPart_add_I_smul_imaginaryPart η, map_add, map_smul]
    _ ≤ ‖L (realPart η)‖ + ‖Complex.I • L (imaginaryPart η)‖ := norm_add_le _ _
    _ = ‖L (realPart η)‖ + ‖L (imaginaryPart η)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 4 * Real.sqrt 2 * M * ‖realPart η‖ + 4 * Real.sqrt 2 * M * ‖imaginaryPart η‖ :=
        add_le_add h1 h2
    _ ≤ 4 * Real.sqrt 2 * M * ‖η‖ + 4 * Real.sqrt 2 * M * ‖η‖ := by
        have hc0 : 0 ≤ 4 * Real.sqrt 2 * M := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hre_le hc0)
          (mul_le_mul_of_nonneg_left him_le hc0)
    _ = 8 * Real.sqrt 2 * M * ‖η‖ := by ring

/-- The bounded linear operator `T_k : K →L[ℂ] H`, `T_k η = ∑_f (η, k_f) b_f` determined by an
`H`-support `k` in `(K, u)` and a Hilbert basis `b` of `H` (lines 2548–2572). -/
def supportOp (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) : K →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp <|
    (supportCoeffLinear hu_star hu_norm hk).mkContinuous
      (8 * Real.sqrt 2 * (⨆ f : ι, ‖k f‖)) (norm_supportCoeffLinear_le hu_star hu_norm hk)

/-- Unconditional series convergence `T_k η = ∑_f ⟪k_f, η⟫_ℂ • b_f` in `H` (line 2551). -/
theorem hasSum_supportOp (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (η : K) :
    HasSum (fun f : ι ↦ ⟪k f, η⟫_ℂ • b f) (supportOp b hu_star hu_norm hk η) :=
  b.hasSum_repr_symm (supportCoeffLinear hu_star hu_norm hk η)

theorem supportOp_apply (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (η : K) :
    supportOp b hu_star hu_norm hk η = ∑' f : ι, ⟪k f, η⟫_ℂ • b f :=
  (hasSum_supportOp b hu_star hu_norm hk η).tsum_eq.symm

@[simp] theorem inner_basis_supportOp (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (f : ι) (η : K) :
    ⟪b f, supportOp b hu_star hu_norm hk η⟫_ℂ = ⟪k f, η⟫_ℂ := by
  rw [← b.repr_apply_apply]
  change (b.repr (b.repr.symm (supportCoeffLinear hu_star hu_norm hk η))) f = ⟪k f, η⟫_ℂ
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Parseval identity `‖T_k η‖² = ∑_f ‖⟪k_f, η⟫_ℂ‖²` for `supportOp`. -/
theorem norm_supportOp_sq (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) (η : K) :
    ‖supportOp b hu_star hu_norm hk η‖ ^ 2 = ∑' f : ι, ‖⟪k f, η⟫_ℂ‖ ^ 2 := by
  change ‖b.repr.symm (supportCoeffLinear hu_star hu_norm hk η)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (supportCoeffLinear hu_star hu_norm hk η)

/-- Operator norm bound `‖T_k‖ ≤ 8√2 sup_f ‖k_f‖` (line 2572). -/
theorem norm_supportOp_le (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    ‖supportOp b hu_star hu_norm hk‖ ≤ 8 * Real.sqrt 2 * (⨆ f : ι, ‖k f‖) := by
  have : Nonempty ι := ⟨i₀⟩
  have h0 : 0 ≤ 8 * Real.sqrt 2 * (⨆ f : ι, ‖k f‖) := by
    have := (norm_nonneg (k i₀)).trans (le_ciSup hk.bddAbove i₀); positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun η ↦ ?_
  change ‖b.repr.symm (supportCoeffLinear hu_star hu_norm hk η)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]; exact norm_supportCoeffLinear_le hu_star hu_norm hk η

/-- Hermitian unit-ball bound `‖T_k η‖ ≤ 4√2 sup_f ‖k_f‖` for `η ∈ ball K_h` (lines 2559–2567). -/
theorem norm_supportOp_le_of_hermitian (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K}
    (hη : star η = η) (hη_norm : ‖η‖ ≤ 1) :
    ‖supportOp b hu_star hu_norm hk η‖ ≤ 4 * Real.sqrt 2 * (⨆ f : ι, ‖k f‖) := by
  change ‖b.repr.symm (supportCoeffLinear hu_star hu_norm hk η)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_supportCoeffLinear_le_of_hermitian hu_star hu_norm hk hη).trans
    (mul_le_of_le_one_right (by
      have : Nonempty ι := ⟨i₀⟩
      have := (norm_nonneg (k i₀)).trans (le_ciSup hk.bddAbove i₀); positivity) hη_norm)

/-- When `K` and `H` are complete, the Hilbert-space adjoint of `T_k` maps `b f` to `k f`. -/
@[simp] theorem adjoint_supportOp_basis [CompleteSpace K] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K}
    (hk : IsHSupportIn u i₀ k) (f : ι) :
    ContinuousLinearMap.adjoint (supportOp b hu_star hu_norm hk) (b f) = k f :=
  ext_inner_right ℂ fun η ↦ by rw [ContinuousLinearMap.adjoint_inner_left, inner_basis_supportOp]

/-- If `k` is a unital `H`-support in `(K, u)`, then `T_k u = e` (lines 2528–2530, 2673–2675). -/
theorem supportOp_unit_of_unital (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {e : H} {i₀ : ι} (hi₀ : b i₀ = e) {k : ι → K}
    (hk : IsUnitalHSupportIn u i₀ k) :
    supportOp b hu_star hu_norm hk.1 u = e := by
  refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_supportOp, ← hi₀]
  by_cases hf : f = i₀
  · subst hf
    rw [← inner_conj_symm, hk.2.1, map_one, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      b.orthonormal.1 f]; simp
  · rw [← inner_conj_symm, hk.2.2 f hf, map_zero, b.orthonormal.2 hf]

section StarTarget
variable [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

/-- `T_k` is a `*`-linear operator when `b` is a Hermitian Hilbert basis (line 2554). -/
theorem supportOp_star (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K}
    (hk : IsHSupportIn u i₀ k) (η : K) :
    supportOp b hu_star hu_norm hk (star η) = star (supportOp b hu_star hu_norm hk η) := by
  refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_hermitianBasis_star b hb_star,
    inner_basis_supportOp, inner_basis_supportOp, inner_star_right, hk.star_eq f]

/-- `T_k` maps `hilbertCone u` into `hilbertCone e` (`T_k(c_u) ⊆ c_e`, lines 2553–2554). -/
theorem supportOp_mem_hilbertCone (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → K} (hk : IsHSupportIn u i₀ k) {η : K} (hη : η ∈ hilbertCone u) :
    supportOp b hu_star hu_norm hk η ∈ hilbertCone e := by
  rw [mem_hilbertCone_iff]
  refine ⟨by rw [← supportOp_star b hb_star hu_star hu_norm hk η, hη.1], ?_⟩
  rw [← hi₀, inner_basis_supportOp]
  change ‖b.repr.symm (supportCoeffLinear hu_star hu_norm hk η)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]; exact norm_supportCoeffLinear_le_of_cone hu_star hu_norm hk hη

/-- `T_k` is a positive linear map `(K, u) → (H, e)`. -/
theorem isPositiveHilbertMap_supportOp (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ f : ι, star (b f) = b f) {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e) {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    IsPositiveHilbertMap u e (supportOp b hu_star hu_norm hk).toLinearMap :=
  fun _ hη ↦ supportOp_mem_hilbertCone b hb_star hu_star hu_norm hi₀ hk hη

/-- If `k` is a unital `H`-support in `(K, u)`, then `T_k` is a unital positive linear map. -/
theorem isUnitalPositiveHilbertMap_supportOp (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ f : ι, star (b f) = b f) {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e) {k : ι → K} (hk : IsUnitalHSupportIn u i₀ k) :
    IsUnitalPositiveHilbertMap u e (supportOp b hu_star hu_norm hk.1).toLinearMap :=
  ⟨isPositiveHilbertMap_supportOp b hb_star hu_star hu_norm hi₀ hk.1,
    supportOp_unit_of_unital b hu_star hu_norm hi₀ hk⟩
end StarTarget

/-! ### 4. Remark `remHSop`: Hilbert–Schmidt and Nuclear / Trace-Class Criteria -/

section RemarkHSop
variable [CompleteSpace K] [CompleteSpace H]

/-- **Remark `\label{remHSop}` (Hilbert–Schmidt criterion, lines 2575–2582)**:
`T_k ∈ B²(K, H)` if and only if `k` is of type `2` (`∑_f ‖k_f‖² < ∞`). -/
theorem remHSop_isHilbertSchmidt_iff (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    (supportOp b hu_star hu_norm hk).IsHilbertSchmidt ↔ IsHSupportOfType 2 u i₀ k := by
  rw [isHSupportOfType_iff, ← ContinuousLinearMap.isHilbertSchmidt_adjoint_iff,
    ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  simp only [adjoint_supportOp_basis]; exact ⟨fun hs ↦ ⟨hk, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩

/-- **Remark `\label{remHSop}` (Hilbert–Schmidt norm identity, lines 2578–2582)**:
when `k` is of type `2`, `‖T_k‖₂² = ∑_f ‖k_f‖²`. -/
theorem remHSop_hilbertSchmidtNorm_sq (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportOfType 2 u i₀ k) :
    (supportOp b hu_star hu_norm hk.1).hilbertSchmidtNorm ^ 2 = ∑' f : ι, ‖k f‖ ^ 2 := by
  have hHS : (ContinuousLinearMap.adjoint (supportOp b hu_star hu_norm hk.1)).IsHilbertSchmidt :=
    ((supportOp b hu_star hu_norm hk.1).isHilbertSchmidt_adjoint_iff).mpr
      ((remHSop_isHilbertSchmidt_iff b hu_star hu_norm hk.1).mpr hk)
  rw [← (supportOp b hu_star hu_norm hk.1).hilbertSchmidtNorm_adjoint,
    ← hHS.tsum_norm_sq_apply b]
  simp only [adjoint_supportOp_basis]

/-- Every type-`2` `H`-support induces a compact operator `T_k : K →L[ℂ] H`. -/
theorem remHSop_isCompactOperator (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportOfType 2 u i₀ k) :
    IsCompactOperator (supportOp b hu_star hu_norm hk.1) := by
  obtain ⟨_, bK, -⟩ := exists_hilbertBasis ℂ K
  have hHS := (remHSop_isHilbertSchmidt_iff b hu_star hu_norm hk.1).mpr hk
  exact (supportOp b hu_star hu_norm hk.1).isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hHS.hilbertSchmidtEnergy_ne_top bK)

/-- **Remark `\label{remHSop}` (type `1` nuclearity / trace-class bound, lines 2582–2585)**:
if `k` is of type `1` (`∑_f ‖k_f‖ < ∞`), then `T_k` belongs to the nuclear / trace-class ideal
`B¹(K, H)` with `‖T_k‖₁ ≤ ∑_f ‖k_f‖`. -/
theorem remHSop_nuclear_of_type_one (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {i₀ : ι} {k : ι → K} (hk : IsHSupportOfType 1 u i₀ k) :
    supportOp b hu_star hu_norm hk.1 ∈ TauCeti.nuclearOperators ℂ K H ∧
    supportOp b hu_star hu_norm hk.1 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K H).finiteSubmodule ∧
    (supportOp b hu_star hu_norm hk.1).nuclearENorm ≤ ENNReal.ofReal (∑' f : ι, ‖k f‖) := by
  have hsum1 : Summable fun f : ι ↦ ‖k f‖ := by simpa using hk.2
  let φ : ι → StrongDual ℂ K := fun f ↦ innerSL ℂ (k f)
  have hpoint : ∀ η : K, HasSum (fun f : ι ↦ φ f η • b f) (supportOp b hu_star hu_norm hk.1 η) :=
    fun η ↦ hasSum_supportOp b hu_star hu_norm hk.1 η
  have hcost : ∀ f : ι, ‖φ f‖ₑ * ‖b f‖ₑ = ENNReal.ofReal ‖k f‖ := fun f ↦ by
    rw [← ofReal_norm, ← ofReal_norm, b.orthonormal.1 f, ENNReal.ofReal_one, mul_one,
      innerSL_apply_norm]
  have hgauge : (supportOp b hu_star hu_norm hk.1).nuclearENorm ≤
      ENNReal.ofReal (∑' f : ι, ‖k f‖) := by
    calc (supportOp b hu_star hu_norm hk.1).nuclearENorm
        = TauCeti.nuclearGauge ℂ K H (supportOp b hu_star hu_norm hk.1) :=
          (TauCeti.nuclearGauge_eq_nuclearENorm _).symm
      _ ≤ ∑' f : ι, ‖φ f‖ₑ * ‖b f‖ₑ := TauCeti.nuclearGauge_le_tsum_of_hasSum hpoint
      _ = ∑' f : ι, ENNReal.ofReal ‖k f‖ := by simp_rw [hcost]
      _ = ENNReal.ofReal (∑' f : ι, ‖k f‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum1).symm
  have hmem : supportOp b hu_star hu_norm hk.1 ∈ TauCeti.nuclearOperators ℂ K H :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr
      (hgauge.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hmem, TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp hmem, hgauge⟩

/-- **Remark `\label{remHSop}`**: combined Hilbert–Schmidt and nuclear/trace-class characterization
for `T_k` (lines 2574–2586). -/
theorem remHSop (b : HilbertBasis ι ℂ H) {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {i₀ : ι} {k : ι → K} (hk : IsHSupportIn u i₀ k) :
    ((supportOp b hu_star hu_norm hk).IsHilbertSchmidt ↔ IsHSupportOfType 2 u i₀ k) ∧
    (Summable (fun f : ι ↦ ‖k f‖ ^ 2) →
      (supportOp b hu_star hu_norm hk).hilbertSchmidtNorm ^ 2 = ∑' f : ι, ‖k f‖ ^ 2) ∧
    (Summable (fun f : ι ↦ ‖k f‖) →
      supportOp b hu_star hu_norm hk ∈ TauCeti.nuclearOperators ℂ K H ∧
      (supportOp b hu_star hu_norm hk).nuclearENorm ≤ ENNReal.ofReal (∑' f : ι, ‖k f‖)) :=
  ⟨remHSop_isHilbertSchmidt_iff b hu_star hu_norm hk,
    fun hs2 ↦ remHSop_hilbertSchmidtNorm_sq b hu_star hu_norm ⟨hk, hs2⟩,
    fun hs1 ↦
      let ⟨h1, _, h3⟩ := remHSop_nuclear_of_type_one b hu_star hu_norm ⟨hk, by simpa using hs1⟩
      ⟨h1, h3⟩⟩
end RemarkHSop
end SupportOperator

/-! ### 5. Proposition `propKom1`: Representation of Positive Maps by `H`-Supports -/

section PropKom1
variable {K H ι : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [StarAddMonoid K] [StarModule ℂ K]
  [IsHilbertStarSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H]

/-- Every positive linear map `T : (K, u) → (H, e)` is `*`-preserving. -/
theorem IsPositiveHilbertMap.map_star {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {e : H} {T : K →ₗ[ℂ] H} (hT : IsPositiveHilbertMap u e T) (η : K) :
    star (T η) = T (star η) := by
  have hc := isUnitalCone_hilbertCone hu_star hu_norm
  have hherm : ∀ x : K, star x = x → star (T x) = T x := fun x hx ↦ by
    obtain ⟨a, ha, d, hd, rfl⟩ := hc.sub_span_hermitian hx
    rw [map_sub, star_sub, (hT a ha).1, (hT d hd).1]
  have hre := hherm _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace η))
  have him := hherm _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace η))
  have hstar_η : star η = realPart η - Complex.I • imaginaryPart η := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart η]
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I,
      mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace η),
      mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace η),
      neg_smul, ← sub_eq_add_neg]
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart η]
  rw [hstar_η, map_add, map_sub, map_smul, star_add, star_smul,
    Complex.star_def, Complex.conj_I, hre, him, neg_smul, ← sub_eq_add_neg]

variable [IsHilbertStarSpace H]

private lemma positiveHilbertMap_hermPerp_bounds {u : K} (hu_star : star u = u)
    (hu_norm : ‖u‖ = 1) {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : K →ₗ[ℂ] H} (hT : IsPositiveHilbertMap u e T) {η₀ : K} (hη₀ : η₀ ∈ hilbertHermPerp u) :
    |(⟪e, T η₀⟫_ℂ).re| ≤ (⟪e, T u⟫_ℂ).re * ‖η₀‖ ∧
      ‖projPerp e (T η₀)‖ ≤ 3 * (⟪e, T u⟫_ℂ).re * ‖η₀‖ := by
  set r : ℝ := (⟪e, T u⟫_ℂ).re
  have hu_mem : u ∈ hilbertCone u := (isUnitalCone_hilbertCone hu_star hu_norm).unit_mem
  have hTu := (mem_hilbertCone_iff_projPerp he_star he_norm).mp (hT u hu_mem)
  have hlower : ∀ x₀ ∈ hilbertHermPerp u,
      ‖projPerp e (T x₀) + (‖x₀‖ : ℂ) • projPerp e (T u)‖ ≤ (⟪e, T x₀⟫_ℂ).re + r * ‖x₀‖ :=
    fun x₀ hx₀ ↦ by
      have hTx := (mem_hilbertCone_iff_projPerp he_star he_norm).mp
        (hT _ (add_smul_unit_mem_hilbertCone hu_star hu_norm hx₀ le_rfl))
      rw [map_add, map_smul, map_add, map_smul, inner_add_right, inner_smul_right,
        Complex.add_re, Complex.re_ofReal_mul] at hTx
      linarith [hTx.2]
  have hge1 : -(r * ‖η₀‖) ≤ (⟪e, T η₀⟫_ℂ).re := by
    linarith [norm_nonneg (projPerp e (T η₀) + (‖η₀‖ : ℂ) • projPerp e (T u)), hlower η₀ hη₀]
  have hge2 : (⟪e, T η₀⟫_ℂ).re ≤ r * ‖η₀‖ := by
    have hm : 0 ≤ (⟪e, T (-η₀)⟫_ℂ).re + r * ‖-η₀‖ :=
      (norm_nonneg _).trans (hlower (-η₀) ((hilbertHermPerp u).neg_mem hη₀))
    rw [norm_neg, map_neg, inner_neg_right, Complex.neg_re] at hm; linarith
  refine ⟨abs_le.mpr ⟨by linarith, hge2⟩, ?_⟩
  have hζ₀ : ‖(‖η₀‖ : ℂ) • projPerp e (T u)‖ ≤ r * ‖η₀‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg η₀), mul_comm]
    exact mul_le_mul_of_nonneg_right hTu.2 (norm_nonneg η₀)
  calc ‖projPerp e (T η₀)‖
      ≤ ‖projPerp e (T η₀) + (‖η₀‖ : ℂ) • projPerp e (T u)‖ +
          ‖(‖η₀‖ : ℂ) • projPerp e (T u)‖ := by
        simpa using norm_sub_le (projPerp e (T η₀) + (‖η₀‖ : ℂ) • projPerp e (T u))
          ((‖η₀‖ : ℂ) • projPerp e (T u))
    _ ≤ ((⟪e, T η₀⟫_ℂ).re + r * ‖η₀‖) + r * ‖η₀‖ := add_le_add (hlower η₀ hη₀) hζ₀
    _ ≤ 3 * r * ‖η₀‖ := by linarith

/-- Automatic continuity of positive linear maps between unital Hilbert `*`-spaces. -/
theorem IsPositiveHilbertMap.norm_le {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : K →ₗ[ℂ] H} (hT : IsPositiveHilbertMap u e T) (η : K) :
    ‖T η‖ ≤ 10 * (⟪e, T u⟫_ℂ).re * ‖η‖ := by
  set r : ℝ := (⟪e, T u⟫_ℂ).re
  have hu_mem : u ∈ hilbertCone u := (isUnitalCone_hilbertCone hu_star hu_norm).unit_mem
  have hr_nonneg : 0 ≤ r := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hT u hu_mem).2)
    (Real.sqrt_pos.mpr zero_lt_two)
  let η₀ : K := projPerp u η
  have hη₀_perp : ⟪u, η₀⟫_ℂ = 0 := inner_projPerp_eq_zero hu_norm η
  have hη₀_star_perp : ⟪u, star η₀⟫_ℂ = 0 := by rw [inner_star_right, hu_star, hη₀_perp, star_zero]
  have hre_mem : realPart η₀ ∈ hilbertHermPerp u :=
    ⟨mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace η₀), by
      rw [realPart_apply, ← Complex.coe_smul, inner_smul_right, inner_add_right,
        hη₀_perp, hη₀_star_perp]; simp⟩
  have him_mem : imaginaryPart η₀ ∈ hilbertHermPerp u :=
    ⟨mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace η₀), by
      rw [imaginaryPart_apply, ← Complex.coe_smul, inner_smul_right, inner_smul_right,
        inner_sub_right, hη₀_perp, hη₀_star_perp]; simp⟩
  have hpyth_η := norm_sq_eq_projPerp_sq_add_inner_sq hu_norm η
  have hη₀_le : ‖η₀‖ ≤ ‖η‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [sq_nonneg ‖⟪u, η⟫_ℂ‖]
  have hin_le : ‖⟪u, η⟫_ℂ‖ ≤ ‖η‖ := by simpa [hu_norm] using norm_inner_le_norm u η
  have hpyth_re := norm_sq_eq_realPart_sq_add_imaginaryPart_sq η₀
  have hre_le : ‖realPart η₀‖ ≤ ‖η‖ := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [sq_nonneg ‖imaginaryPart η₀‖]).trans hη₀_le
  have him_le : ‖imaginaryPart η₀‖ ≤ ‖η‖ := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [sq_nonneg ‖realPart η₀‖]).trans hη₀_le
  have hT_herm : ∀ x₀ ∈ hilbertHermPerp u, ‖T x₀‖ ≤ 4 * r * ‖x₀‖ := fun x₀ hx₀ ↦ by
    obtain ⟨h1, h2⟩ := positiveHilbertMap_hermPerp_bounds hu_star hu_norm he_star he_norm hT hx₀
    have hTx_star : star (T x₀) = T x₀ := by rw [hT.map_star hu_star hu_norm, hx₀.1]
    have hsplit : T x₀ = projPerp e (T x₀) + ⟪e, T x₀⟫_ℂ • e := by simp [projPerp_apply]
    have hin_eq : ‖⟪e, T x₀⟫_ℂ‖ = |(⟪e, T x₀⟫_ℂ).re| := by
      conv_lhs => rw [← inner_eq_re_of_hermitian hTx_star he_star]
      rw [Complex.norm_real, Real.norm_eq_abs]
    calc ‖T x₀‖ = ‖projPerp e (T x₀) + ⟪e, T x₀⟫_ℂ • e‖ := by conv_lhs => rw [hsplit]
      _ ≤ ‖projPerp e (T x₀)‖ + ‖⟪e, T x₀⟫_ℂ • e‖ := norm_add_le _ _
      _ = ‖projPerp e (T x₀)‖ + |(⟪e, T x₀⟫_ℂ).re| := by rw [norm_smul, he_norm, mul_one, hin_eq]
      _ ≤ 3 * r * ‖x₀‖ + r * ‖x₀‖ := add_le_add h2 h1
      _ = 4 * r * ‖x₀‖ := by ring
  have hT_η₀ : ‖T η₀‖ ≤ 8 * r * ‖η‖ :=
    calc ‖T η₀‖ = ‖T (realPart η₀) + Complex.I • T (imaginaryPart η₀)‖ := by
          conv_lhs => rw [← realPart_add_I_smul_imaginaryPart η₀, map_add, map_smul]
      _ ≤ ‖T (realPart η₀)‖ + ‖T (imaginaryPart η₀)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])
      _ ≤ 4 * r * ‖realPart η₀‖ + 4 * r * ‖imaginaryPart η₀‖ :=
          add_le_add (hT_herm _ hre_mem) (hT_herm _ him_mem)
      _ ≤ 4 * r * ‖η‖ + 4 * r * ‖η‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hre_le (by positivity))
            (mul_le_mul_of_nonneg_left him_le (by positivity))
      _ = 8 * r * ‖η‖ := by ring
  have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_two).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hTu_le : ‖T u‖ ≤ 2 * r := (hT u hu_mem).2.trans
    (mul_le_mul_of_nonneg_right hsqrt2_le hr_nonneg)
  have hη_split : η = η₀ + ⟪u, η⟫_ℂ • u := by simp [η₀, projPerp_apply]
  calc ‖T η‖ = ‖T η₀ + ⟪u, η⟫_ℂ • T u‖ := by conv_lhs => rw [hη_split, map_add, map_smul]
    _ ≤ ‖T η₀‖ + ‖⟪u, η⟫_ℂ‖ * ‖T u‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ 8 * r * ‖η‖ + ‖η‖ * (2 * r) :=
        add_le_add hT_η₀ (mul_le_mul hin_le hTu_le (norm_nonneg _) (norm_nonneg η))
    _ = 10 * r * ‖η‖ := by ring

variable [CompleteSpace K] [CompleteSpace H]

/-- **Proposition `\label{propKom1}`** (lines 2588–2676): every positive linear mapping
`T : (K, u) → (H, e)` is automatically bounded and uniquely represented as `T = T_k` for an
`H`-support `k` in `(K, u)` satisfying `sup_f ‖k_f‖ ≤ 7 (T u, e)`. -/
theorem propKom1 (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {T : K →ₗ[ℂ] H} (hT : IsPositiveHilbertMap u e T) :
    (∃! k : ι → K, ∃ hk : IsHSupportIn u i₀ k,
      ∀ η : K, T η = supportOp b hu_star hu_norm hk η) ∧
    ∀ (k : ι → K) (hk : IsHSupportIn u i₀ k),
      (∀ η : K, T η = supportOp b hu_star hu_norm hk η) →
      ∀ f : ι, ‖k f‖ ≤ 7 * (⟪e, T u⟫_ℂ).re := by
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  set r : ℝ := (⟪e, T u⟫_ℂ).re
  have hu_mem : u ∈ hilbertCone u := (isUnitalCone_hilbertCone hu_star hu_norm).unit_mem
  have hTu_cone := (mem_hilbertCone_iff_projPerp he_star he_norm).mp (hT u hu_mem)
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans hTu_cone.2
  let T_clm : K →L[ℂ] H := T.mkContinuous (10 * r) (hT.norm_le hu_star hu_norm he_star he_norm)
  let k : ι → K := fun f ↦ ContinuousLinearMap.adjoint T_clm (b f)
  have hk_inner : ∀ (f : ι) (η : K), ⟪k f, η⟫_ℂ = ⟪b f, T η⟫_ℂ := fun f η ↦
    ContinuousLinearMap.adjoint_inner_left T_clm η (b f)
  have hk_star : ∀ f : ι, star (k f) = k f := fun f ↦ ext_inner_right ℂ fun η ↦ by
    rw [inner_star_left, hk_inner, ← hT.map_star hu_star hu_norm,
      inner_star_right, hb_star f, star_star, hk_inner]
  have hid_perp : ∀ f : ι, ‖projPerp u (k f)‖ ^ 2 = (⟪b f, T (projPerp u (k f))⟫_ℂ).re :=
    fun f ↦ by
      let kf_u : K := projPerp u (k f)
      have hkf_u_perp : ⟪u, kf_u⟫_ℂ = 0 := inner_projPerp_eq_zero hu_norm (k f)
      have hsplit_kf : k f = kf_u + ⟪u, k f⟫_ℂ • u := by simp [kf_u, projPerp_apply]
      calc ‖kf_u‖ ^ 2 = (⟪kf_u, kf_u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) kf_u
        _ = (⟪k f, kf_u⟫_ℂ).re := by
            conv_rhs => rw [hsplit_kf, inner_add_left, inner_smul_left, hkf_u_perp]
            simp
        _ = (⟪b f, T kf_u⟫_ℂ).re := by rw [hk_inner]
  have hk_norm_le : ∀ f : ι, ‖k f‖ ≤ 7 * r := fun f ↦ by
    let kf_u : K := projPerp u (k f)
    have hkf_u_mem : kf_u ∈ hilbertHermPerp u :=
      projPerp_mem_hilbertHermPerp hu_star hu_norm (hk_star f)
    obtain ⟨h1, h2⟩ :=
      positiveHilbertMap_hermPerp_bounds hu_star hu_norm he_star he_norm hT hkf_u_mem
    have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq hu_norm (k f)
    by_cases hf : f = i₀
    · subst hf
      have hki₀_u : ⟪u, k f⟫_ℂ = (r : ℂ) := by
        rw [← inner_conj_symm, hk_inner, hi₀, ← inner_eq_re_of_hermitian hTu_cone.1 he_star,
          Complex.conj_ofReal]
      have hkf_sq : ‖kf_u‖ ^ 2 ≤ r * ‖kf_u‖ := by
        rw [hid_perp f, hi₀]; exact (le_abs_self _).trans h1
      have hsq : ‖k f‖ ^ 2 ≤ (7 * r) ^ 2 := by
        rw [hpyth, hki₀_u, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
        nlinarith [norm_nonneg kf_u]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    · have hkf_sq : ‖kf_u‖ ^ 2 ≤ 3 * r * ‖kf_u‖ := by
        have hid : ‖kf_u‖ ^ 2 = (⟪b f, projPerp e (T kf_u)⟫_ℂ).re := by
          rw [hid_perp f]
          conv_rhs =>
            rw [projPerp_apply, inner_sub_right, inner_smul_right, ← hi₀, b.orthonormal.2 hf,
              mul_zero, sub_zero]
        rw [hid]
        calc (⟪b f, projPerp e (T kf_u)⟫_ℂ).re
            ≤ ‖⟪b f, projPerp e (T kf_u)⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖b f‖ * ‖projPerp e (T kf_u)‖ := norm_inner_le_norm _ _
          _ = ‖projPerp e (T kf_u)‖ := by rw [b.orthonormal.1 f, one_mul]
          _ ≤ 3 * r * ‖kf_u‖ := h2
      have hkf_le : ‖kf_u‖ ≤ 3 * r := by nlinarith [norm_nonneg kf_u]
      have hrf_le : ‖⟪u, k f⟫_ℂ‖ ≤ r := by
        rw [← inner_conj_symm, RCLike.norm_conj, hk_inner,
          show ⟪b f, T u⟫_ℂ = ⟪b f, projPerp e (T u)⟫_ℂ by
            rw [projPerp_apply, inner_sub_right, inner_smul_right, ← hi₀,
              b.orthonormal.2 hf, mul_zero, sub_zero]]
        calc ‖⟪b f, projPerp e (T u)⟫_ℂ‖ ≤ ‖b f‖ * ‖projPerp e (T u)‖ := norm_inner_le_norm _ _
          _ = ‖projPerp e (T u)‖ := by rw [b.orthonormal.1 f, one_mul]
          _ ≤ r := hTu_cone.2
      have hsq : ‖k f‖ ^ 2 ≤ (7 * r) ^ 2 := by
        rw [hpyth]
        have hsq1 : ‖kf_u‖ ^ 2 ≤ (3 * r) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hkf_le
        have hsq2 : ‖⟪u, k f⟫_ℂ‖ ^ 2 ≤ r ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hr_nonneg).mpr hrf_le
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hk_i₀_cone : k i₀ ∈ hilbertCone u := by
    rw [mem_hilbertCone_iff_projPerp hu_star hu_norm]; refine ⟨hk_star i₀, ?_⟩
    let γ₀ : K := projPerp u (k i₀)
    obtain ⟨h1, _⟩ := positiveHilbertMap_hermPerp_bounds hu_star hu_norm he_star he_norm hT
      (projPerp_mem_hilbertHermPerp hu_star hu_norm (hk_star i₀))
    have hsq : ‖γ₀‖ ^ 2 ≤ r * ‖γ₀‖ := by rw [hid_perp i₀, hi₀]; exact (le_abs_self _).trans h1
    have hki₀_re : (⟪u, k i₀⟫_ℂ).re = r := by rw [← inner_conj_symm, hk_inner, hi₀, Complex.conj_re]
    rw [hki₀_re]; nlinarith [norm_nonneg γ₀]
  have hk_supp : IsHSupportIn u i₀ k := by
    rw [isHSupportIn_iff_finset_sum]
    refine ⟨hk_star, ⟨7 * r, by rintro _ ⟨f, rfl⟩; exact hk_norm_le f⟩, hk_i₀_cone,
      fun η hη s hi₀_s ↦ ?_⟩
    classical
    have hTη := hT η hη
    have hre_nonneg : 0 ≤ (⟪e, T η⟫_ℂ).re :=
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hTη.2) (Real.sqrt_pos.mpr zero_lt_two)
    have hTη_sq : ‖T η‖ ^ 2 ≤ 2 * (⟪e, T η⟫_ℂ).re ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hre_nonneg)).mpr hTη.2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt zero_le_two])
    have hterm_eq : ∀ f : ι, (⟪k f, η⟫_ℂ).re ^ 2 = ‖⟪b f, T η⟫_ℂ‖ ^ 2 := fun f ↦ by
      rw [hk_inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        inner_real_of_hermitian hTη.1 (hb_star f)]; ring
    have hbessel : ∑ f ∈ insert i₀ s, ‖⟪b f, T η⟫_ℂ‖ ^ 2 ≤ ‖T η‖ ^ 2 := by
      have hrepr : ‖b.repr (T η)‖ ^ (2 : ℝ) = ∑' f : ι, ‖(b.repr (T η)) f‖ ^ (2 : ℝ) :=
        lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr (T η))
      have hs_repr : Summable fun f : ι ↦ ‖⟪b f, T η⟫_ℂ‖ ^ 2 := by
        simpa [b.repr_apply_apply] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr (T η)).2
      simp only [Real.rpow_two, LinearIsometryEquiv.norm_map, b.repr_apply_apply] at hrepr
      exact hrepr ▸ hs_repr.sum_le_tsum (insert i₀ s) fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_insert hi₀_s] at hbessel; simp_rw [hterm_eq]
    have hi₀_norm : ‖⟪b i₀, T η⟫_ℂ‖ ^ 2 = (⟪e, T η⟫_ℂ).re ^ 2 := by
      rw [← hterm_eq i₀, hk_inner, hi₀]
    linarith
  have hT_eq : ∀ η : K, T η = supportOp b hu_star hu_norm hk_supp η := fun η ↦
    b.repr.injective <| lp.ext <| funext fun f ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_supportOp, hk_inner]
  have huniq : ∀ (k' : ι → K) (hk' : IsHSupportIn u i₀ k'),
      (∀ η : K, T η = supportOp b hu_star hu_norm hk' η) → k' = k := fun k' hk' hT_eq' ↦
    funext fun f ↦ ext_inner_right ℂ fun η ↦ by rw [hk_inner, hT_eq' η, inner_basis_supportOp]
  exact ⟨⟨k, ⟨hk_supp, hT_eq⟩, fun k' ⟨hk', hT_eq'⟩ ↦ huniq k' hk' hT_eq'⟩,
    fun k' hk' hT_eq' f ↦ huniq k' hk' hT_eq' ▸ hk_norm_le f⟩

/-- **Proposition `\label{propKom1}` (unital case, lines 2589–2591, 2673–2675)**: every unital
positive linear mapping `T : (K, u) → (H, e)` is uniquely represented as `T = T_k` for a unital
`H`-support `k` in `(K, u)` satisfying `sup_f ‖k_f‖ ≤ 7`. -/
theorem propKom1_unital (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1) {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {T : K →ₗ[ℂ] H} (hT : IsUnitalPositiveHilbertMap u e T) :
    (∃! k : ι → K, ∃ hk : IsUnitalHSupportIn u i₀ k,
      ∀ η : K, T η = supportOp b hu_star hu_norm hk.1 η) ∧
    ∀ (k : ι → K) (hk : IsUnitalHSupportIn u i₀ k),
      (∀ η : K, T η = supportOp b hu_star hu_norm hk.1 η) → ∀ f : ι, ‖k f‖ ≤ 7 := by
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  obtain ⟨⟨k, ⟨hk, hT_eq⟩, huniq⟩, hbd⟩ := propKom1 b hb_star hu_star hu_norm hi₀ hT.1
  have hr1 : (⟪e, T u⟫_ℂ).re = 1 := by
    rw [hT.2, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp
  have hk_unital : IsUnitalHSupportIn u i₀ k := by
    refine ⟨hk, ?_, fun f hf ↦ ?_⟩
    · rw [← inner_conj_symm, ← inner_basis_supportOp b hu_star hu_norm hk i₀ u, ← hT_eq u,
        hi₀, hT.2, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp
    · rw [← inner_conj_symm, ← inner_basis_supportOp b hu_star hu_norm hk f u, ← hT_eq u,
        hT.2, ← hi₀, b.orthonormal.2 hf, map_zero]
  exact ⟨⟨k, ⟨hk_unital, hT_eq⟩, fun k' ⟨hk', hT_eq'⟩ ↦ huniq k' ⟨hk'.1, hT_eq'⟩⟩,
    fun k' hk' hT_eq' f ↦ by simpa [hr1] using hbd k' hk'.1 hT_eq' f⟩
end PropKom1
end
end Papers.arxiv_1811_01170

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, "Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem", arXiv:1810.02057 (v1), https://arxiv.org/abs/1810.02057v1.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# DC Subdifferential Calculus and Local Lipschitz Rules (`arXiv:1810.02057v1`)

Hilbert-space DC programming optimality, convex subdifferential rules for finite maxima, finite
sums, and positive scalar multiples, and pointwise local Lipschitz preservation rules supporting
the characterization of nontrivial local solutions and stability analysis of the minimum
sum-of-squares clustering problem.

## Main declarations

- `Papers.arxiv_1810_02057.clarkeGradSubdiff_subset_of_isLocalMin_sub`: necessary optimality
  condition `∂f₂(x) ⊆ ∂f₁(x)` at a local minimizer of `f₁ - f₂` for continuous convex `f₁`, `f₂`.
- `Papers.arxiv_1810_02057.clarkeGradSubdiff_finset_sup'`: active-index convex-hull formula for
  the Clarke/convex subdifferential of a finite pointwise maximum of convex differentiable
  functions.
- `Papers.arxiv_1810_02057.clarkeGradSubdiff_add_of_convexOn`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_finset_sum`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_const_mul_pos`: Moreau–Rockafellar binary and finite
  sum rules and positive scalar multiplication rule for continuous convex functions.
- `Papers.arxiv_1810_02057.isLocallyLipschitzAt_finset_inf'`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_finset_sum`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_of_hasStrictFDerivAt`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_comp_continuousLinearMap`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_const_mul`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_of_eventuallyEq`: local Lipschitz preservation
  rules under finite minima, finite sums, strict differentiability, continuous linear pullbacks,
  scalar multiplication, and local equality.

## Source correspondence

Anchored to `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):

- Section 3:
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_finset_sup'`.
- Section 3:
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_finset_sum`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_const_mul_pos`.
- Section 3:
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_subset_of_isLocalMin_sub`.
- Section 4 (proof of ):
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_finset_inf'`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_finset_sum`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_of_hasStrictFDerivAt`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_comp_continuousLinearMap`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_const_mul`,
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_of_eventuallyEq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_1810_02057

/-! ### DC Optimality Condition -/

section DCOptimality

/-- Necessary optimality condition for unconstrained DC minimization: if `f₁, f₂ : H → ℝ` are
convex on `Set.univ`, continuous at `x`, and `x` is a local minimizer of `f₁ - f₂`, then
`clarkeGradSubdiff f₂ x ⊆ clarkeGradSubdiff f₁ x`. -/
theorem clarkeGradSubdiff_subset_of_isLocalMin_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H → ℝ} {x : H}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : ConvexOn ℝ Set.univ f₂)
    (hc₁ : ContinuousAt f₁ x) (hc₂ : ContinuousAt f₂ x)
    (hmin : IsLocalMin (f₁ - f₂) x) :
    VariationalAnalysis.clarkeGradSubdiff f₂ x ⊆ VariationalAnalysis.clarkeGradSubdiff f₁ x := by
  intro g hg
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf₂ hc₂] at hg
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf₁ hc₁]
  intro y
  have hcont : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using hcont.tendsto (0 : ℝ)
  have htend : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    h0.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht_min, ht_pos, ht_lt⟩ :=
    ((htend.eventually hmin).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hsub₂ : f₂ x + ⟪g, (x + t • (y - x)) - x⟫_ℝ ≤ f₂ (x + t • (y - x)) := hg (x + t • (y - x))
  rw [add_sub_cancel_left, real_inner_smul_right] at hsub₂
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx₁ := hf₁.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht_lt.le) ht_pos.le
    (sub_add_cancel 1 t)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx₁
  have hmin_t : f₁ x - f₂ x ≤ f₁ (x + t • (y - x)) - f₂ (x + t • (y - x)) := ht_min
  have hineq : t * ⟪g, y - x⟫_ℝ ≤ t * (f₁ y - f₁ x) := by linarith
  have hle : ⟪g, y - x⟫_ℝ ≤ f₁ y - f₁ x := le_of_mul_le_mul_left hineq ht_pos
  linarith

end DCOptimality

/-! ### Subdifferential of Finite Pointwise Maxima -/

section FinsetSupSubdiff

private lemma convexOn_finset_sup' {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
    {s : Finset ι} (hs : s.Nonempty) {h : ι → H → ℝ} (hh : ∀ j ∈ s, ConvexOn ℝ Set.univ (h j)) :
    ConvexOn ℝ Set.univ (fun y ↦ s.sup' hs (fun j ↦ h j y)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [Finset.sup'_le_iff]
  intro j hj
  have hcvx := (hh j hj).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hcvx ⊢
  exact hcvx.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ h k x) hj) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ h k y) hj) hb))

private lemma continuousAt_finset_sup' {ι X : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {h : ι → X → ℝ} {x : X}
    (hc : ∀ j ∈ s, ContinuousAt (h j) x) :
    ContinuousAt (fun y ↦ s.sup' hs (fun j ↦ h j y)) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using hc j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    have hfun : (fun y ↦ (t.cons j hjt).sup' (Finset.cons_nonempty hjt) (fun k ↦ h k y)) =
        fun y ↦ h j y ⊔ t.sup' ht (fun k ↦ h k y) := by
      ext y; exact Finset.sup'_cons ht (fun k ↦ h k y)
    rw [hfun]
    exact (hc j (Finset.mem_cons_self j t)).sup
      (ih fun k hk ↦ hc k (Finset.mem_cons_of_mem hk))

private lemma tendsto_slope_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {u x : H}
    (hf : HasGradientAt f u x) (d : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • d) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u, d⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (InnerProductSpace.toDual ℝ H u d) 0 := by
    have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H u) (x + (0 : ℝ) • d) := by
      simpa using hf.hasFDerivAt
    exact hf0.comp_hasDerivAt (0 : ℝ) hline
  simpa [smul_eq_mul, InnerProductSpace.toDual_apply_apply] using hcomp.tendsto_slope_zero_right

private lemma add_inner_le_of_convexOn_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {u x : H}
    (hf : ConvexOn ℝ Set.univ f) (hgrad : HasGradientAt f u x) (y : H) :
    f x + ⟪u, y - x⟫_ℝ ≤ f y := by
  have htend := tendsto_slope_hasGradientAt hgrad (y - x)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht₀, ht₁⟩
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcvx := hf.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht₁.le) ht₀.le
      (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    have hsub : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
    exact (mul_le_mul_of_nonneg_left hsub (inv_pos.2 ht₀).le).trans_eq
      (inv_mul_cancel_left₀ ht₀.ne' (f y - f x))
  have hlim : ⟪u, y - x⟫_ℝ ≤ f y - f x := le_of_tendsto htend hle
  linarith

/-- Clarke/convex subdifferential of a finite pointwise maximum of globally convex functions
differentiable at `x`: `∂(max_{j ∈ s} h_j)(x)` equals the convex hull of the active gradients
`g_j` where `h_j(x) = max_{q ∈ s} h_q(x)`. -/
theorem clarkeGradSubdiff_finset_sup' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : Finset ι} (hs : s.Nonempty) {h : ι → H → ℝ} {g : ι → H} {x : H}
    (hh : ∀ j ∈ s, ConvexOn ℝ Set.univ (h j))
    (hg : ∀ j ∈ s, HasGradientAt (h j) (g j) x) :
    VariationalAnalysis.clarkeGradSubdiff (fun y ↦ s.sup' hs (fun j ↦ h j y)) x =
      convexHull ℝ {v | ∃ j ∈ s, h j x = s.sup' hs (fun q ↦ h q x) ∧ v = g j} := by
  let φ : H → ℝ := fun y ↦ s.sup' hs (fun j ↦ h j y)
  let S : Set H := {v | ∃ j ∈ s, h j x = φ x ∧ v = g j}
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_finset_sup' hs hh
  have hφ_cont : ContinuousAt φ x := continuousAt_finset_sup' hs fun j hj ↦ (hg j hj).continuousAt
  refine Subset.antisymm ?_ ?_
  · intro w hw
    by_contra hw_notMem
    have hS_fin : S.Finite :=
      (s.finite_toSet.image g).subset fun v ⟨j, hj, _, hv⟩ ↦ ⟨j, hj, hv.symm⟩
    have hK_closed : IsClosed (convexHull ℝ S) := (hS_fin.isCompact_convexHull ℝ).isClosed
    obtain ⟨L, u, hL_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hK_closed hw_notMem
    let d : H := (InnerProductSpace.toDual ℝ H).symm L
    have hL_eq : ∀ z : H, L z = ⟪z, d⟫_ℝ := fun z ↦ by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
      exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H).apply_symm_apply L).symm z
    have h_ev : ∀ j ∈ s, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), h j (x + t • d) < φ x + t * ⟪w, d⟫_ℝ := by
      intro j hj
      by_cases hact : h j x = φ x
      · have hlt_inner : ⟪g j, d⟫_ℝ < ⟪w, d⟫_ℝ := by
          have hg_mem : g j ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨j, hj, hact, rfl⟩
          have h1 := hL_lt (g j) hg_mem
          rw [hL_eq] at h1 hu_lt
          linarith
        have hslope := tendsto_slope_hasGradientAt (hg j hj) d
        filter_upwards [hslope.eventually (gt_mem_nhds hlt_inner),
          self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hpos
        have hmul : t * (t⁻¹ * (h j (x + t • d) - h j x)) < t * ⟪w, d⟫_ℝ :=
          mul_lt_mul_of_pos_left ht hpos
        rw [mul_inv_cancel_left₀ (ne_of_gt hpos)] at hmul
        linarith
      · have hlt_val : h j x < φ x :=
          lt_of_le_of_ne (Finset.le_sup' (fun q ↦ h q x) hj) hact
        have hcont1 : Continuous (fun t : ℝ ↦ x + t • d) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h01 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
          simpa using hcont1.tendsto (0 : ℝ)
        have hline : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
          h01.mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun t : ℝ ↦ h j (x + t • d)) (𝓝[>] (0 : ℝ)) (𝓝 (h j x)) :=
          (hg j hj).continuousAt.tendsto.comp hline
        have hcont2 : Continuous (fun t : ℝ ↦ φ x + t * ⟪w, d⟫_ℝ) :=
          continuous_const.add (continuous_id.mul continuous_const)
        have h02 : Tendsto (fun t : ℝ ↦ φ x + t * ⟪w, d⟫_ℝ) (𝓝 (0 : ℝ)) (𝓝 (φ x)) := by
          simpa using hcont2.tendsto (0 : ℝ)
        have h2 : Tendsto (fun t : ℝ ↦ φ x + t * ⟪w, d⟫_ℝ) (𝓝[>] (0 : ℝ)) (𝓝 (φ x)) :=
          h02.mono_left nhdsWithin_le_nhds
        exact h1.eventually_lt h2 hlt_val
    have h_all : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j ∈ s, h j (x + t • d) < φ x + t * ⟪w, d⟫_ℝ :=
      (s.eventually_all.2 h_ev)
    obtain ⟨t, ht_all, ht_pos⟩ := (h_all.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ h j (x + t • d))
    have hstrict : φ (x + t • d) < φ x + ⟪w, (x + t • d) - x⟫_ℝ := by
      dsimp only [φ]
      rw [hj₀_eq, add_sub_cancel_left, real_inner_smul_right]
      exact ht_all j₀ hj₀
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hφ_conv
      hφ_cont] at hw
    exact hstrict.not_ge (hw (x + t • d))
  · refine convexHull_min ?_ (VariationalAnalysis.convex_clarkeGradSubdiff φ x)
    rintro v ⟨j, hj, hact, rfl⟩
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hφ_conv hφ_cont]
    intro y
    have hineq := add_inner_le_of_convexOn_hasGradientAt (hh j hj) (hg j hj) y
    have hle : h j y ≤ φ y := Finset.le_sup' (fun q ↦ h q y) hj
    linarith

end FinsetSupSubdiff

/-! ### Moreau–Rockafellar Sum and Scalar Rules -/

section MoreauRockafellarSum

private lemma clarkeGradSubdiff_eq_subdifferential_innerₗ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x : H}
    (hf : ConvexOn ℝ Set.univ f) (hc : ContinuousAt f x) :
    VariationalAnalysis.clarkeGradSubdiff f x =
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
  ext g
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hc,
    TauCeti.mem_subdifferential_coe_iff]
  simp only [Set.mem_ofPred_eq, innerₗ_apply_apply, real_inner_comm]

private lemma convex_epigraph_coe_of_convexOn {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  have hcvx := hf.2 (Set.mem_univ p1) (Set.mem_univ q1) ha hb hab
  simp only [smul_eq_mul] at hcvx ⊢
  change f (a • p1 + b • q1) ≤ a * p2 + b * q2
  nlinarith

/-- Binary Moreau–Rockafellar sum rule for globally convex functions continuous at `x`:
`clarkeGradSubdiff (f₁ + f₂) x = clarkeGradSubdiff f₁ x + clarkeGradSubdiff f₂ x`. -/
theorem clarkeGradSubdiff_add_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f₁ f₂ : H → ℝ} {x : H}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : ConvexOn ℝ Set.univ f₂)
    (hc₁ : ContinuousAt f₁ x) (hc₂ : ContinuousAt f₂ x) :
    VariationalAnalysis.clarkeGradSubdiff (fun y ↦ f₁ y + f₂ y) x =
      VariationalAnalysis.clarkeGradSubdiff f₁ x + VariationalAnalysis.clarkeGradSubdiff f₂ x := by
  have hadd_conv : ConvexOn ℝ Set.univ (fun y ↦ f₁ y + f₂ y) := hf₁.add hf₂
  rw [clarkeGradSubdiff_eq_subdifferential_innerₗ hadd_conv (hc₁.add hc₂),
    clarkeGradSubdiff_eq_subdifferential_innerₗ hf₁ hc₁,
    clarkeGradSubdiff_eq_subdifferential_innerₗ hf₂ hc₂]
  have hsum_fun : (fun z : H ↦ ((f₁ z + f₂ z : ℝ) : EReal)) =
      (fun z ↦ (f₁ z : EReal)) + (fun z ↦ (f₂ z : EReal)) := by
    ext z; simp [EReal.coe_add]
  rw [hsum_fun]
  refine TauCeti.subdifferential_innerₗ_add_eq (convex_epigraph_coe_of_convexOn hf₁)
    (convex_epigraph_coe_of_convexOn hf₂) (fun _ ↦ EReal.coe_ne_bot _)
    (fun _ ↦ EReal.coe_ne_bot _) ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, f₂ x + 1, ?_⟩ x
  exact (hc₂.eventually (isOpen_Iio.mem_nhds (lt_add_one (f₂ x)))).mono fun _ hy ↦
    EReal.coe_le_coe_iff.2 hy.le

private lemma convexOn_finset_sum {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
    (s : Finset ι) {φ : ι → H → ℝ} (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun y ↦ ∑ i ∈ s, φ i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, φ i y) = fun y ↦ φ a y + ∑ i ∈ s, φ i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hconv a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {φ : ι → X → ℝ} {x : X} (hc : ∀ i ∈ s, ContinuousAt (φ i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, φ i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, φ i y) = fun y ↦ φ a y + ∑ i ∈ s, φ i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hc a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

/-- Moreau–Rockafellar finite sum rule for globally convex functions continuous at `x`:
`clarkeGradSubdiff (fun y ↦ ∑ i ∈ s, φ i y) x` equals the finite Minkowski sum of the
subdifferentials `clarkeGradSubdiff (φ i) x` over `i ∈ s`. -/
theorem clarkeGradSubdiff_finset_sum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : Finset ι} {φ : ι → H → ℝ} {x : H}
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i))
    (hcont : ∀ i ∈ s, ContinuousAt (φ i) x) :
    VariationalAnalysis.clarkeGradSubdiff (fun y ↦ ∑ i ∈ s, φ i y) x =
      {w | ∃ g : ι → H,
        (∀ i ∈ s, g i ∈ VariationalAnalysis.clarkeGradSubdiff (φ i) x) ∧ w = ∑ i ∈ s, g i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext w
    simp only [Finset.sum_empty, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const]
    change w ∈ VariationalAnalysis.clarkeGradSubdiff (0 : H → ℝ) x ↔ w = 0
    rw [VariationalAnalysis.clarkeGradSubdiff_zero, Set.mem_singleton_iff]
  | insert a s ha ih =>
    have ha_conv := hconv a (Finset.mem_insert_self a s)
    have ha_cont := hcont a (Finset.mem_insert_self a s)
    have hs_conv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i) :=
      fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi)
    have hs_cont : ∀ i ∈ s, ContinuousAt (φ i) x :=
      fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, φ i y) = fun y ↦ φ a y + ∑ i ∈ s, φ i y := by
      ext y; exact Finset.sum_insert ha
    have ih' := ih hs_conv hs_cont
    rw [hfun, clarkeGradSubdiff_add_of_convexOn ha_conv (convexOn_finset_sum s hs_conv) ha_cont
      (continuousAt_finset_sum s hs_cont), ih']
    ext w
    rw [Set.mem_add, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ga, hga, _, ⟨gs, hgs, rfl⟩, rfl⟩
      refine ⟨fun i ↦ if i = a then ga else gs i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | his
        · simpa using hga
        · have hne : i ≠ a := fun heq ↦ ha (heq ▸ his)
          simpa [hne] using hgs i his
      · have hga_ite : (if a = a then ga else gs a) = ga := by simp
        rw [Finset.sum_insert ha, hga_ite]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun heq ↦ ha (heq ▸ hi)
        simp [hne]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g a, hg a (Finset.mem_insert_self a s), ∑ i ∈ s, g i,
        ⟨g, fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), rfl⟩, ?_⟩
      exact (Finset.sum_insert ha).symm

/-- Positive scalar multiplication rule for convex continuous functions: for `0 < c`,
`clarkeGradSubdiff (fun y ↦ c * φ y) x = c • clarkeGradSubdiff φ x`. -/
theorem clarkeGradSubdiff_const_mul_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {c : ℝ} {x : H} (hc : 0 < c) (hφ : ConvexOn ℝ Set.univ φ)
    (hcont : ContinuousAt φ x) :
    VariationalAnalysis.clarkeGradSubdiff (fun y ↦ c * φ y) x =
      c • VariationalAnalysis.clarkeGradSubdiff φ x := by
  have hmul_conv : ConvexOn ℝ Set.univ (fun y ↦ c * φ y) := by
    simpa only [smul_eq_mul] using hφ.smul hc.le
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hmul_conv
      (continuousAt_const.mul hcont),
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hφ hcont]
  ext g
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [Set.mem_ofPred_eq, real_inner_smul_left]
  refine forall_congr' fun y ↦ ?_
  constructor <;> intro hy
  · have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.2 hc).le
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
    exact hmul
  · have hmul := mul_le_mul_of_nonneg_left hy hc.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact hmul

end MoreauRockafellarSum

/-! ### Local Lipschitz Preservation Helpers -/

section LocallyLipschitzHelpers

/-- A finite pointwise minimum of functions locally Lipschitz at `x` is locally Lipschitz at
`x`. -/
theorem isLocallyLipschitzAt_finset_inf' {ι E : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} (hs : s.Nonempty) {h : ι → E → ℝ} {x : E}
    (hh : ∀ j ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (h j) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ s.inf' hs (fun j ↦ h j y)) x := by
  classical
  have hex : ∀ j : ι, ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 x,
      j ∈ s → ∀ y ∈ U, ∀ z ∈ U, |h j y - h j z| ≤ K * ‖y - z‖ := fun j ↦ by
    by_cases hj : j ∈ s
    · obtain ⟨K, hK, U, hU, hlip⟩ := hh j hj
      exact ⟨K, hK, U, hU, fun _ ↦ hlip⟩
    · exact ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun hmem ↦ False.elim (hj hmem)⟩
  choose K hK_nn U hU hlip using hex
  refine ⟨s.sup' hs K, ?_, ⋂ j ∈ s, U j, (Filter.biInter_mem s.finite_toSet).2 fun j _ ↦ hU j,
    fun y hy z hz ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hs
    exact (hK_nn j₀).trans (Finset.le_sup' K hj₀)
  · rw [Set.mem_iInter₂] at hy hz
    have hone : ∀ u v : E, (∀ j ∈ s, u ∈ U j) → (∀ j ∈ s, v ∈ U j) →
        s.inf' hs (fun j ↦ h j u) - s.inf' hs (fun j ↦ h j v) ≤ s.sup' hs K * ‖u - v‖ := by
      intro u v hu hv
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hs (fun j ↦ h j v)
      have hle_u : s.inf' hs (fun j ↦ h j u) ≤ h j₀ u := Finset.inf'_le (fun j ↦ h j u) hj₀
      have hlip₀ := (le_abs_self _).trans (hlip j₀ hj₀ u (hu j₀ hj₀) v (hv j₀ hj₀))
      have hK_le : K j₀ ≤ s.sup' hs K := Finset.le_sup' K hj₀
      calc s.inf' hs (fun j ↦ h j u) - s.inf' hs (fun j ↦ h j v)
          ≤ h j₀ u - h j₀ v := by linarith
        _ ≤ K j₀ * ‖u - v‖ := hlip₀
        _ ≤ s.sup' hs K * ‖u - v‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
    exact abs_sub_le_iff.2 ⟨hone y z hy hz, norm_sub_rev y z ▸ hone z y hz hy⟩

/-- A finite sum of functions locally Lipschitz at `x` is locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_finset_sum {ι E : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (φ i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, φ i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, φ i y) = φ a + fun y ↦ ∑ i ∈ s, φ i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Any function strictly Fréchet differentiable at `x` is locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

/-- Precomposing a function locally Lipschitz at `A x` with a continuous linear map `A` yields a
function locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_comp_continuousLinearMap {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {f : F → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f (A x)) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ f (A y)) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨K * ‖A‖, mul_nonneg hK (norm_nonneg A), A ⁻¹' U,
    A.continuous.continuousAt.preimage_mem_nhds hU, fun y hy z hz ↦ ?_⟩
  calc |f (A y) - f (A z)|
      ≤ K * ‖A y - A z‖ := hlip (A y) hy (A z) hz
    _ = K * ‖A (y - z)‖ := by rw [A.map_sub]
    _ ≤ K * (‖A‖ * ‖y - z‖) := mul_le_mul_of_nonneg_left (A.le_opNorm (y - z)) hK
    _ = (K * ‖A‖) * ‖y - z‖ := (mul_assoc K ‖A‖ ‖y - z‖).symm

/-- Scaling a function locally Lipschitz at `x` by `c : ℝ` preserves `IsLocallyLipschitzAt`. -/
theorem isLocallyLipschitzAt_const_mul {E : Type*} [SeminormedAddCommGroup E]
    (c : ℝ) {f : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ c * f y) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  calc |c * f y - c * f z|
      = |c| * |f y - f z| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := (mul_assoc |c| K ‖y - z‖).symm

/-- Local Lipschitz continuity at `x` is preserved under eventual equality on `𝓝 x`. -/
theorem isLocallyLipschitzAt_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    {f g : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (heq : f =ᶠ[𝓝 x] g) :
    VariationalAnalysis.IsLocallyLipschitzAt g x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨K, hK, U ∩ {y | f y = g y}, Filter.inter_mem hU heq, fun y hy z hz ↦ ?_⟩
  rw [← hy.2, ← hz.2]
  exact hlip y hy.1 z hz.1

end LocallyLipschitzHelpers

end Papers.arxiv_1810_02057

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Motamedinezhad and R. Kargar, "Some new inequalities for univalent functions",
arXiv:1809.03022 (submitted 2018-09-09; updated 2018-12-19), https://arxiv.org/abs/1809.03022.
Original paper copyright (c) 2018 M. M. Motamedinezhad and R. Kargar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import Papers.arxiv_1809_03022.Defs

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Nunokawa

/-!
# Applications of Nunokawa's Lemma to Univalent Functions

This module formalizes Sections 1–2 of Motamedinezhad and Kargar (*Some new inequalities for
univalent functions*, `arXiv:1809.03022`): the power-series form of Nunokawa's lemma, new
sufficient conditions for close-to-convexity and univalence, sharp half-plane and unit-disc bounds
for $\mathcal{M}(3/2)$, $\mathcal{N}(3/2)$, and $\mathcal{S}^*(1/2)$, Chichra's univalence theorem
for $\mathcal{F}_\gamma$ ($\gamma \ge 0$), and formal disproofs/diagnostics for two claims in the
source text.

## Main declarations

- Power-series Nunokawa lemma: `Papers.arxiv_1809_03022.lemma_1_1_nunokawa`.
- First close-to-convexity criterion and disjunct diagnostics:
  `Papers.arxiv_1809_03022.theorem_2_1`,
  `Papers.arxiv_1809_03022.theorem_2_1_first_disjunct_eq_id`,
  `Papers.arxiv_1809_03022.theorem_2_1_second_disjunct_false`.
- Sharp bounds for $\mathcal{M}(3/2)$: `Papers.arxiv_1809_03022.theorem_2_2`,
  `IsUralegaddiStarlike.re_inv_dslope_gt_half_and_norm_dslope_sub_one_lt_one`,
  `Papers.arxiv_1809_03022.theorem_2_2_sharp`.
- Sharp bounds and univalence for $\mathcal{N}(3/2)$: `Papers.arxiv_1809_03022.theorem_2_3`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.re_inv_deriv_gt_half_and_norm_deriv_sub_one_lt_one`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.isCloseToConvex`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.isSchlicht`,
  `Papers.arxiv_1809_03022.theorem_2_3_sharp`.
- Sharp Marx–Strohhäcker bounds for $\mathcal{S}^*(1/2)$: `Papers.arxiv_1809_03022.theorem_2_4`,
  `Papers.arxiv_1809_03022.theorem_2_4_sharp`.
- Literature verification and formalization-notes diagnostics:
  `Papers.arxiv_1809_03022.erratum_class_m_three_halves_not_schlicht`,
  `Papers.arxiv_1809_03022.erratum_boundary_quotient_p_eq_zero`,
  `Papers.arxiv_1809_03022.IsChichra.re_deriv_pos`,
  `Papers.arxiv_1809_03022.IsChichra.isNoshiroWarschawski`,
  `Papers.arxiv_1809_03022.IsChichra.isCloseToConvex`,
  `Papers.arxiv_1809_03022.IsChichra.isSchlicht`.

## Source correspondence

In `main.tex` (`arXiv:1809.03022`, Sections 1 and 2):

- Section 1, line 57 ($\mathcal{M}(3/2) \not\subset \mathcal{S}$, $\mathcal{N}(3/2) \subset
  \mathcal{S}$): `Papers.arxiv_1809_03022.erratum_class_m_three_halves_not_schlicht`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.isSchlicht`.
- Section 1, lines 70–74 (Chichra's univalence theorem for $\mathcal{F}_\gamma$):
  `Papers.arxiv_1809_03022.IsChichra.re_deriv_pos`,
  `Papers.arxiv_1809_03022.IsChichra.isNoshiroWarschawski`,
  `Papers.arxiv_1809_03022.IsChichra.isCloseToConvex`,
  `Papers.arxiv_1809_03022.IsChichra.isSchlicht`.
- Lemma 1.1 (lines 84–109): `Papers.arxiv_1809_03022.lemma_1_1_nunokawa`.
- Theorem 2.1 (lines 119–210): `Papers.arxiv_1809_03022.theorem_2_1`,
  `Papers.arxiv_1809_03022.theorem_2_1_first_disjunct_eq_id`,
  `Papers.arxiv_1809_03022.theorem_2_1_second_disjunct_false`.
- Theorem 2.2 (lines 212–278): `Papers.arxiv_1809_03022.theorem_2_2`,
  `IsUralegaddiStarlike.re_inv_dslope_gt_half_and_norm_dslope_sub_one_lt_one`,
  `Papers.arxiv_1809_03022.theorem_2_2_sharp`,
  `Papers.arxiv_1809_03022.erratum_boundary_quotient_p_eq_zero`.
- Theorem 2.3 (lines 285–299): `Papers.arxiv_1809_03022.theorem_2_3`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.re_inv_deriv_gt_half_and_norm_deriv_sub_one_lt_one`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.isCloseToConvex`,
  `Papers.arxiv_1809_03022.IsUralegaddiConvex.isSchlicht`,
  `Papers.arxiv_1809_03022.theorem_2_3_sharp`.
- Theorem 2.4 (lines 302–317): `Papers.arxiv_1809_03022.theorem_2_4`,
  `Papers.arxiv_1809_03022.theorem_2_4_sharp`.

## Formalization notes

1. **Class $\mathcal{M}(3/2)$ univalence claim (Section 1, line 57):** the paper states that
   $\mathcal{M}(3/2)$ is a subclass of univalent functions. This statement discrepancy fails on the
   paper's own extremal polynomial $z \mapsto z + z^2 \in \mathcal{M}(3/2)$, which takes the same
   value at $-2/5$ and $-3/5$ (`Papers.arxiv_1809_03022.erratum_class_m_three_halves_not_schlicht`).
   By contrast, $\mathcal{N}(3/2) \subset \mathcal{S}$ does hold
   (`Papers.arxiv_1809_03022.IsUralegaddiConvex.isSchlicht`).
2. **Lemma 1.1 notation and hypotheses (lines 84–109):** the denominators in lines 95 and 99 print
   $p(z)$ instead of $p(z_0)$; the nonvanishing hypothesis $c_m \ne 0$ and global nonvanishing of
   $p$ on $\Delta$ are not needed beyond $p(z_0) \ne 0$ for the lower bound of order $m$
   (`Papers.arxiv_1809_03022.lemma_1_1_nunokawa`).
3. **Theorem 2.1 proof-step notes (lines 119–210):** the second disjunct
   `(deriv f z + z * deriv (deriv f) z).re > 1` on `Metric.ball (0 : ℂ) 1` is already false at
   `z = 0` since `deriv f 0 = 1` (`Papers.arxiv_1809_03022.theorem_2_1_second_disjunct_false`),
   while the first disjunct forces `f = id` on `Metric.ball (0 : ℂ) 1`
   (`Papers.arxiv_1809_03022.theorem_2_1_first_disjunct_eq_id`). Moreover, the proof introduces
   $p(z) = 2 / f'(z) - 1$ without excluding zeros of $f'$ or the boundary case $f'(z_0) = 2$ where
   $p(z_0) = 0$.
4. **Theorem 2.2 proof-step notes and removable singularities (lines 212–278, 302–317):** the
   auxiliary function $p(z) = 2 z / f(z) - 1$ assumes $f(z) \ne 0$ on $\Delta \setminus \{0\}$ and
   $p(z_0) \ne 0$ at the boundary point $|f(z_0)/z_0 - 1| = 1$, whereas $f(z_0)/z_0 = 2$ gives
   $p(z_0) = 0$ on the circle $|w - 1| = 1$ (witnessed by $z / (1 - z)$ at $z_0 = 1 / 2$ in
   `Papers.arxiv_1809_03022.erratum_boundary_quotient_p_eq_zero`). Applying
   `Complex.jacks_lemma_of_order` directly to `dslope f 0 - 1` avoids dividing by `p(z₀)`, and
   `dslope f 0` gives the canonical extension of `f(z) / z` at `z = 0`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_1809_03022

/-! ### Private analytic and extremal helpers -/

private lemma exists_min_norm_of_continuousOn {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (Metric.ball 0 1)) (h0 : φ 0 < 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hφz : 0 ≤ φ z) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, 0 < ‖z₀‖ ∧ ‖z₀‖ < 1 ∧
      (∀ u ∈ Metric.ball (0 : ℂ) ‖z₀‖, φ u < 0) ∧
      (∀ u ∈ Metric.closedBall (0 : ℂ) ‖z₀‖, φ u ≤ 0) ∧
      φ z₀ = 0 := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let S : Set ℂ := {u ∈ Metric.closedBall (0 : ℂ) ‖z‖ | 0 ≤ φ u}
  have hφ_cb : ContinuousOn φ (Metric.closedBall 0 ‖z‖) :=
    hφ.mono (closedBall_subset_ball hz_norm)
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : ℂ) ‖z‖).of_isClosed_subset
    (hφ_cb.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) fun _ hu ↦ hu.1
  have hz_S : z ∈ S := ⟨mem_closedBall_zero_iff.mpr le_rfl, hφz⟩
  obtain ⟨z₀, hz₀_S, hz₀_min⟩ := hS_compact.exists_isMinOn ⟨z, hz_S⟩ continuous_norm.continuousOn
  set r : ℝ := ‖z₀‖
  have hr_pos : 0 < r := by
    by_contra hle
    have hz₀0 : z₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg z₀))
    have hge := hz₀_S.2
    rw [hz₀0] at hge
    linarith
  have hr_lt : r < 1 := (mem_closedBall_zero_iff.mp hz₀_S.1).trans_lt hz_norm
  have hball_lt : ∀ u ∈ Metric.ball (0 : ℂ) r, φ u < 0 := fun u hu ↦ by
    by_contra hge; push Not at hge
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) ‖z‖ :=
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans
        (mem_closedBall_zero_iff.mp hz₀_S.1))
    have hmin : r ≤ ‖u‖ := hz₀_min ⟨hu_cb, hge⟩
    linarith [mem_ball_zero_iff.mp hu]
  have hclosed_le : ∀ u ∈ Metric.closedBall (0 : ℂ) r, φ u ≤ 0 := fun u hu ↦ by
    have hcont : ContinuousOn φ (Metric.closedBall 0 r) := hφ.mono (closedBall_subset_ball hr_lt)
    obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hr_pos.ne').symm ▸ hu)
    exact le_of_tendsto
      ((hcont u hu).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
        (Eventually.of_forall fun n ↦ ball_subset_closedBall (hv_mem n))))
      (Eventually.of_forall fun n ↦ (hball_lt (v n) (hv_mem n)).le)
  exact ⟨z₀, mem_ball_zero_iff.mpr hr_lt, hr_pos, hr_lt, hball_lt, hclosed_le,
    le_antisymm (hclosed_le z₀ (mem_closedBall_zero_iff.mpr le_rfl)) hz₀_S.2⟩

private lemma re_div_one_add_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : 1 + w ≠ 0) :
    (w / (1 + w)).re = 1 / 2 := by
  have hns_w : normSq w = 1 := by rw [normSq_eq_norm_sq, hw, one_pow]
  have hns : normSq (1 + w) = 2 * (1 + w.re) := by
    have h : normSq (1 + w) = 1 + 2 * w.re + normSq w := by
      simp only [normSq_apply, add_re, one_re, add_im, one_im, zero_add]; ring
    linarith
  have hpos : 0 < 1 + w.re := by linarith [normSq_pos.mpr hw1]
  rw [div_eq_mul_inv, mul_re, inv_re, inv_im, hns]
  simp only [add_re, one_re, add_im, one_im, zero_add]
  have hns_apply : w.re * w.re + w.im * w.im = 1 := by simpa [normSq_apply] using hns_w
  field_simp [hpos.ne']
  linarith

private lemma exists_radius_add_one_ne_zero {p : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, p z + 1 ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | p z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (hp.continuousOn.add continuousOn_const).isOpen_inter_preimage isOpen_ball isOpen_ne
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ U := by
    intro z hz
    refine ⟨closedBall_subset_ball hr1 hz, fun h0 ↦ ?_⟩
    have hre0 := congrArg re h0
    simp only [add_re, one_re, zero_re] at hre0
    linarith [hre z hz]
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hU_open hsub
  refine ⟨min ((r + 1) / 2) (r + δ), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < r + δ := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  by_cases hzr : ‖z‖ ≤ r
  · exact (hsub (mem_closedBall_zero_iff.mpr hzr)).2
  · have hrz : r < ‖z‖ := lt_of_not_ge hzr
    have hz_pos : 0 < ‖z‖ := hr0.trans hrz
    let w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, norm_real,
        Real.norm_of_nonneg (div_nonneg hr0.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    have hdist : dist z w < δ := by
      rw [dist_eq_norm]
      have hsub_eq : z - w = ((1 - r / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]; push_cast; ring
      have h1r : 0 ≤ 1 - r / ‖z‖ := sub_nonneg.mpr ((div_le_one hz_pos).mpr hrz.le)
      rw [hsub_eq, norm_mul, norm_real, Real.norm_of_nonneg h1r, sub_mul, one_mul,
        div_mul_cancel₀ _ hz_pos.ne']
      linarith
    exact (hthick (mem_thickening_iff.mpr ⟨w, hw_cb, hdist⟩)).2

private lemma sInf_re_inv_one_add_ball :
    sInf ((fun z : ℂ ↦ ((1 + z)⁻¹).re) '' Metric.ball 0 1) = 1 / 2 := by
  have him : (fun z : ℂ ↦ ((1 + z)⁻¹).re) '' Metric.ball 0 1 =
      (fun z : ℂ ↦ ((1 - z)⁻¹).re) '' Metric.ball 0 1 := by
    ext y
    constructor <;> rintro ⟨z, hz, rfl⟩
    · exact ⟨-z, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz,
        by dsimp only; rw [sub_neg_eq_add]⟩
    · exact ⟨-z, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz,
        by dsimp only; rw [← sub_eq_add_neg]⟩
  rw [him, sInf_re_inv_one_sub_ball]

private lemma sSup_norm_ball : sSup ((fun z : ℂ ↦ ‖z‖) '' Metric.ball (0 : ℂ) 1) = 1 := by
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖z‖) '' Metric.ball (0 : ℂ) 1) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (mem_ball_zero_iff.mp hz).le⟩
  refine le_antisymm
    (csSup_le ⟨0, 0, mem_ball_self one_pos, norm_zero⟩ fun _ ⟨z, hz, hy⟩ ↦
      hy ▸ (mem_ball_zero_iff.mp hz).le) ?_
  have hmem : ∀ n : ℕ, ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle := inv_le_one_of_one_le₀ hge1
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hle_seq : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ ≤
      sSup ((fun z : ℂ ↦ ‖z‖) '' Metric.ball (0 : ℂ) 1) := fun n ↦ by
    have hnorm : ‖((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)‖ = 1 - ((n : ℝ) + 2)⁻¹ := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle := inv_le_one_of_one_le₀ hge1
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
    rw [← hnorm]
    exact le_csSup hbdd ⟨_, hmem n, rfl⟩
  have htend : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  exact le_of_tendsto htend (Eventually.of_forall hle_seq)

private lemma exists_real_near_one_re_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 ∧ ((1 + z)⁻¹).re < 1 / 2 + ε ∧ 1 - ε < ‖z‖ := by
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 2 := min_le_right _ _
  let r : ℝ := 1 - δ
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  refine ⟨(r : ℂ), by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt,
    ofReal_ne_zero.mpr hr_pos.ne', ?_, ?_⟩
  · have hsum : (1 : ℂ) + (r : ℂ) = ((2 - δ : ℝ) : ℂ) := by
      dsimp [r]; push_cast; ring
    have h2δ : (3 / 2 : ℝ) ≤ 2 - δ := by linarith
    have hinv_lt : (2 - δ)⁻¹ < 1 / 2 + ε := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      nlinarith
    rwa [hsum, ← ofReal_inv, ofReal_re]
  · rw [norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp [r]; linarith

/-! ### Section 1: Power-series Nunokawa lemma -/

/-- **Power-series form of Nunokawa's lemma.** If `p : ℂ → ℂ` is complex differentiable on
`Metric.ball (0 : ℂ) 1` with `p z - 1 = ∑_{n ≥ m} c_n z^n` (`1 ≤ m`) on `Metric.ball 0 1`,
and `z₀ ∈ Metric.ball (0 : ℂ) 1` satisfies `0 < (p z).re` for `z ∈ Metric.ball 0 ‖z₀‖`,
`(p z₀).re = 0`, and `p z₀ ≠ 0`, then `p z₀ = ±‖p z₀‖ * I` and `z₀ * deriv p z₀ / p z₀ = k * I`
for a real `k` satisfying `k ≥ (m / 2) * (‖p z₀‖ + ‖p z₀‖⁻¹) ≥ m ≥ 1` when `p z₀ = ‖p z₀‖ * I`
and `k ≤ -(m / 2) * (‖p z₀‖ + ‖p z₀‖⁻¹) ≤ -m ≤ -1` when `p z₀ = -‖p z₀‖ * I`. -/
theorem lemma_1_1_nunokawa {p : ℂ → ℂ} {c : ℕ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c (n + m) * z ^ (n + m)) (p z - 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re)
    (hre_z₀ : (p z₀).re = 0) (hpz₀ : p z₀ ≠ 0) :
    ∃ k : ℝ, z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I ∧
      (p z₀ = (‖p z₀‖ : ℂ) * I ∨ p z₀ = -((‖p z₀‖ : ℂ) * I)) ∧
      (p z₀ = (‖p z₀‖ : ℂ) * I →
        (m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹) ≤ k ∧
          (m : ℝ) ≤ (m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹) ∧ (1 : ℝ) ≤ m) ∧
      (p z₀ = -((‖p z₀‖ : ℂ) * I) →
        k ≤ -((m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ∧
          -((m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ≤ -(m : ℝ) ∧ -(m : ℝ) ≤ -1) := by
  obtain ⟨k, hk_eq, hbranch, hpos, hneg⟩ :=
    nunokawa_lemma_of_hasSum hm hp hsum hz₀ hre_pos hre_z₀ hpz₀
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨k, hk_eq, hbranch, fun h ↦ ⟨(hpos h).1, (hpos h).2, hm_real⟩,
    fun h ↦ ⟨(hneg h).1, (hneg h).2, by linarith⟩⟩

/-! ### Section 2: Differential criteria for close-to-convexity and starlike bounds -/

/-- Under `(deriv f z + z * deriv (deriv f) z).re ≤ 1` throughout `Metric.ball (0 : ℂ) 1`, every
normalized analytic function `f` agrees with `id` on `Metric.ball (0 : ℂ) 1`. -/
theorem theorem_2_1_first_disjunct_eq_id {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, (deriv f z + z * deriv (deriv f) z).re ≤ 1) :
    Set.EqOn f id (Metric.ball 0 1) :=
  hf.eqOn_id_of_re_deriv_add_mul_deriv_deriv_le_one hle

/-- For every normalized analytic function `f`, the strict inequality
`1 < (deriv f z + z * deriv (deriv f) z).re` cannot hold throughout `Metric.ball (0 : ℂ) 1`
(contradicted at `z = 0`). -/
theorem theorem_2_1_second_disjunct_false {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 < (deriv f z + z * deriv (deriv f) z).re := by
  intro hgt
  have h0 := hgt 0 (mem_ball_self one_pos)
  simp [hf.deriv_zero] at h0

/-- If `f` is normalized analytic on `Metric.ball (0 : ℂ) 1` and satisfies either
`(deriv f z + z * deriv (deriv f) z).re ≤ 1` or `1 < (deriv f z + z * deriv (deriv f) z).re` on
`Metric.ball (0 : ℂ) 1`, then `deriv f z ≠ 0`, `1 / 2 < ((deriv f z)⁻¹).re`,
`‖deriv f z - 1‖ < 1`, `IsCloseToConvex f`, and `IsSchlicht f`. -/
theorem theorem_2_1 {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hcond : (∀ z ∈ Metric.ball (0 : ℂ) 1, (deriv f z + z * deriv (deriv f) z).re ≤ 1) ∨
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 1 < (deriv f z + z * deriv (deriv f) z).re)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 ∧ (1 / 2 : ℝ) < ((deriv f z)⁻¹).re) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z - 1‖ < 1) ∧
      IsCloseToConvex f ∧ IsSchlicht f := by
  rcases hcond with hle | hgt
  · have heq := theorem_2_1_first_disjunct_eq_id hf hle
    have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = 1 := fun z hz ↦ by
      rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, deriv_id]
    have hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z - 1‖ < 1 := fun z hz ↦ by
      rw [hderiv z hz]; norm_num
    refine ⟨fun z hz ↦ ?_, hnorm, isCloseToConvex_of_norm_deriv_sub_one_lt_one hf hnorm,
      isSchlicht_of_norm_deriv_sub_one_lt_one hf hnorm⟩
    rw [hderiv z hz]
    exact ⟨one_ne_zero, by norm_num⟩
  · exact False.elim (theorem_2_1_second_disjunct_false hf hgt)

/-- If `f` is normalized analytic on `Metric.ball (0 : ℂ) 1` and satisfies
`(z * deriv f z / f z).re < 3 / 2` wherever `z ∈ Metric.ball (0 : ℂ) 1`, `z ≠ 0`, and `f z ≠ 0`,
then `dslope f 0 z ≠ 0`, `1 / 2 < ((dslope f 0 z)⁻¹).re`, and `‖dslope f 0 z - 1‖ < 1` for all
`z ∈ Metric.ball (0 : ℂ) 1` (and correspondingly for `f z / z` away from `0`). -/
theorem theorem_2_2 {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → (z * deriv f z / f z).re < 3 / 2) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z ≠ 0 ∧ (1 / 2 : ℝ) < ((dslope f 0 z)⁻¹).re ∧ ‖dslope f 0 z - 1‖ < 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        f z ≠ 0 ∧ (1 / 2 : ℝ) < (z / f z).re ∧ ‖f z / z - 1‖ < 1) := by
  have hd_ne := hf.dslope_ne_zero_of_re_mul_deriv_div_lt hre
  have hlog_lt := hf.re_logDerivNormalized_lt_of_re_mul_deriv_div_lt (by norm_num : (1 : ℝ) < 3 / 2)
    hre
  have hnorm_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖dslope f 0 z - 1‖ < 1 := by
    intro z hz
    by_contra hle; push Not at hle
    let w : ℂ → ℂ := fun u ↦ dslope f 0 u - 1
    have hw_diff : DifferentiableOn ℂ w (Metric.ball 0 1) :=
      hf.differentiableOn_dslope.sub (differentiableOn_const 1)
    have hw0 : w 0 = 0 := by dsimp [w]; rw [hf.dslope_zero, sub_self]
    have hcont : ContinuousOn (fun u ↦ ‖w u‖ - 1) (Metric.ball 0 1) :=
      hw_diff.continuousOn.norm.sub continuousOn_const
    obtain ⟨z₀, hz₀_ball, hr_pos, hr_lt, _, hclosed_le, hval_zero⟩ :=
      exists_min_norm_of_continuousOn hcont (by simp [hw0]) hz (sub_nonneg.mpr hle)
    have hwz₀_norm : ‖w z₀‖ = 1 := sub_eq_zero.mp hval_zero
    have hmax : IsMaxOn (fun u ↦ ‖w u‖) (Metric.closedBall 0 ‖z₀‖) z₀ := fun u hu ↦
      (sub_nonpos.mp (hclosed_le u hu)).trans_eq hwz₀_norm.symm
    have hwz₀_ne : w z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hw_vanish : ∀ k < 1, iteratedDeriv k w 0 = 0 := fun k hk ↦ by
      cases k with
      | zero => simp [hw0]
      | succ => omega
    obtain ⟨k, hk_ge, hk_eq⟩ := jacks_lemma_of_order hr_pos hr_lt le_rfl hw_diff hw_vanish rfl
      hmax hwz₀_ne
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
    have h1w_ne : 1 + w z₀ ≠ 0 := by simpa [w] using hd_ne z₀ hz₀_ball
    have hd_deriv : deriv (dslope f 0) z₀ = deriv w z₀ := by
      have hsub : dslope f 0 = fun u ↦ w u + 1 := funext fun u ↦ by simp [w]
      rw [hsub]
      have hw_at := (hw_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
      exact (hw_at.add_const (1 : ℂ)).deriv
    have hmul : z₀ * deriv w z₀ = (k : ℂ) * w z₀ := (div_eq_iff hwz₀_ne).mp hk_eq
    have hlog_eq : logDerivNormalized f z₀ = 1 + (k : ℂ) * (w z₀ / (1 + w z₀)) := by
      rw [logDerivNormalized_def, hd_deriv, show dslope f 0 z₀ = 1 + w z₀ by simp [w]]
      field_simp [h1w_ne]
      linear_combination hmul
    have hre_log : (logDerivNormalized f z₀).re = 1 + k / 2 := by
      rw [hlog_eq, add_re, one_re, re_ofReal_mul, re_div_one_add_of_norm_eq_one hwz₀_norm h1w_ne]
      ring
    linarith [hlog_lt z₀ hz₀_ball]
  refine ⟨fun z hz ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · obtain ⟨hne, hhalf⟩ := norm_sub_one_lt_one_iff_re_inv_gt_half.mp (hnorm_lt z hz)
    exact ⟨hne, hhalf, hnorm_lt z hz⟩
  · have hlt := hnorm_lt z hz
    obtain ⟨hne, hhalf⟩ := norm_sub_one_lt_one_iff_re_inv_gt_half.mp hlt
    rw [hf.dslope_eq_div hz0] at hne hhalf hlt
    have hfz : f z ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hinv : (f z / z)⁻¹ = z / f z := by field_simp [hz0, hfz]
    rw [hinv] at hhalf
    exact ⟨hfz, hhalf, hlt⟩

/-- Every function in `IsUralegaddiStarlike (3 / 2)` satisfies `dslope f 0 z ≠ 0`,
`1 / 2 < ((dslope f 0 z)⁻¹).re`, and `‖dslope f 0 z - 1‖ < 1` on `Metric.ball (0 : ℂ) 1`
(and the corresponding estimates for `z / f z` and `f z / z - 1` away from `0`). -/
theorem IsUralegaddiStarlike.re_inv_dslope_gt_half_and_norm_dslope_sub_one_lt_one {f : ℂ → ℂ}
    (hf : IsUralegaddiStarlike (3 / 2) f) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z ≠ 0 ∧ (1 / 2 : ℝ) < ((dslope f 0 z)⁻¹).re ∧ ‖dslope f 0 z - 1‖ < 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        f z ≠ 0 ∧ (1 / 2 : ℝ) < (z / f z).re ∧ ‖f z / z - 1‖ < 1) :=
  theorem_2_2 hf.isNormalizedAnalytic
    ((isUralegaddiStarlike_iff_re_mul_deriv_div_lt (by norm_num)).mp hf).2

/-- Sharpness of the bounds for `IsUralegaddiStarlike (3 / 2)` on `z ↦ z + z ^ 2`:
it belongs to `IsUralegaddiStarlike (3 / 2)`, attains infimum `1 / 2` for
`((dslope f 0 z)⁻¹).re` and supremum `1` for `‖dslope f 0 z - 1‖` on `Metric.ball (0 : ℂ) 1`,
and approaches both bounds at punctured points `z ≠ 0` in `Metric.ball (0 : ℂ) 1`. -/
theorem theorem_2_2_sharp :
    IsUralegaddiStarlike (3 / 2) (fun z : ℂ ↦ z + z ^ 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z + z ^ 2 ≠ 0 →
        (z * deriv (fun w : ℂ ↦ w + w ^ 2) z / (z + z ^ 2)).re < 3 / 2) ∧
      sInf ((fun z : ℂ ↦ ((dslope (fun w : ℂ ↦ w + w ^ 2) 0 z)⁻¹).re) '' Metric.ball 0 1) =
        1 / 2 ∧
      sSup ((fun z : ℂ ↦ ‖dslope (fun w : ℂ ↦ w + w ^ 2) 0 z - 1‖) '' Metric.ball 0 1) = 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 ∧
        (z / (z + z ^ 2)).re < 1 / 2 + ε ∧ 1 - ε < ‖(z + z ^ 2) / z - 1‖ := by
  let f : ℂ → ℂ := fun z ↦ z + z ^ 2
  have hf_star : IsUralegaddiStarlike (3 / 2) f := isUralegaddiStarlike_add_sq
  have hf_re := ((isUralegaddiStarlike_iff_re_mul_deriv_div_lt (by norm_num)).mp hf_star).2
  have hd_eq : ∀ z : ℂ, dslope (fun w : ℂ ↦ w + w ^ 2) 0 z = 1 + z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      have hd0 : HasDerivAt (fun w : ℂ ↦ w + w ^ 2) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℂ)).fun_add (hasDerivAt_pow 2 (0 : ℂ))
      rw [dslope_same, hd0.deriv, add_zero]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      field_simp [hz0]
      ring
  refine ⟨hf_star, hf_re, ?_, ?_, ?_⟩
  · rw [show (fun z : ℂ ↦ ((dslope (fun w : ℂ ↦ w + w ^ 2) 0 z)⁻¹).re) =
        fun z : ℂ ↦ ((1 + z)⁻¹).re from funext fun z ↦ by rw [hd_eq z]]
    exact sInf_re_inv_one_add_ball
  · rw [show (fun z : ℂ ↦ ‖dslope (fun w : ℂ ↦ w + w ^ 2) 0 z - 1‖) =
        fun z : ℂ ↦ ‖z‖ from funext fun z ↦ by rw [hd_eq z, add_sub_cancel_left]]
    exact sSup_norm_ball
  · intro ε hε
    obtain ⟨z, hz_ball, hz0, hre_lt, hnorm_gt⟩ := exists_real_near_one_re_inv_lt hε
    have hq1 : z / (z + z ^ 2) = (1 + z)⁻¹ := by
      rw [show z + z ^ 2 = z * (1 + z) by ring, div_mul_cancel_left₀ hz0]
    have hq2 : (z + z ^ 2) / z - 1 = z := by
      field_simp [hz0]; ring
    exact ⟨z, hz_ball, hz0, by rwa [hq1], by rwa [hq2]⟩

/-- If `f` is normalized analytic on `Metric.ball (0 : ℂ) 1` and satisfies
`(1 + z * deriv (deriv f) z / deriv f z).re < 3 / 2` wherever `z ∈ Metric.ball (0 : ℂ) 1` and
`deriv f z ≠ 0`, then `deriv f z ≠ 0`, `1 / 2 < ((deriv f z)⁻¹).re`, and `‖deriv f z - 1‖ < 1`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem_2_3 {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
      (1 + z * deriv (deriv f) z / deriv f z).re < 3 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z ≠ 0 ∧ (1 / 2 : ℝ) < ((deriv f z)⁻¹).re ∧ ‖deriv f z - 1‖ < 1 := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hc : IsUralegaddiConvex (3 / 2) f :=
    (isUralegaddiConvex_iff_punctured (by norm_num : (1 : ℝ) < 3 / 2)).mpr ⟨hf, hre⟩
  have hg_star : IsUralegaddiStarlike (3 / 2) g :=
    (isUralegaddiConvex_iff.mp hc).2
  have hg_re := (isUralegaddiStarlike_iff_re_mul_deriv_div_lt (by norm_num)).mp hg_star
  have h22 := (theorem_2_2 hg_re.1 hg_re.2).1
  have hd_g : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
        hf.differentiableOn.deriv isOpen_ball
      have hd0 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
        (hf1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      have hg0 : HasDerivAt g (deriv f 0) 0 := by
        simpa [g] using (hasDerivAt_id' (0 : ℂ)).fun_mul hd0
      rw [dslope_same, hg0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      dsimp [g]
      field_simp [hz0]
      ring
  intro z hz
  simpa [hd_g z] using h22 z hz

/-- Every function `f ∈ IsUralegaddiConvex (3 / 2)` satisfies `deriv f z ≠ 0`,
`1 / 2 < ((deriv f z)⁻¹).re`, and `‖deriv f z - 1‖ < 1` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsUralegaddiConvex.re_inv_deriv_gt_half_and_norm_deriv_sub_one_lt_one {f : ℂ → ℂ}
    (hf : IsUralegaddiConvex (3 / 2) f) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z ≠ 0 ∧ (1 / 2 : ℝ) < ((deriv f z)⁻¹).re ∧ ‖deriv f z - 1‖ < 1 :=
  theorem_2_3 hf.isNormalizedAnalytic fun _ hz _ ↦ hf.re_one_add_mul_deriv_div_lt hz

/-- Every function in `IsUralegaddiConvex (3 / 2)` is close-to-convex. -/
theorem IsUralegaddiConvex.isCloseToConvex {f : ℂ → ℂ} (hf : IsUralegaddiConvex (3 / 2) f) :
    IsCloseToConvex f :=
  isCloseToConvex_of_norm_deriv_sub_one_lt_one hf.isNormalizedAnalytic fun z hz ↦
    (hf.re_inv_deriv_gt_half_and_norm_deriv_sub_one_lt_one z hz).2.2

/-- Every function in `IsUralegaddiConvex (3 / 2)` is univalent (`Complex.IsSchlicht`). -/
theorem IsUralegaddiConvex.isSchlicht {f : ℂ → ℂ} (hf : IsUralegaddiConvex (3 / 2) f) :
    IsSchlicht f :=
  hf.isCloseToConvex.isSchlicht

/-- Sharpness of the bounds for `IsUralegaddiConvex (3 / 2)` on `z ↦ z + z ^ 2 / 2`:
it belongs to `IsUralegaddiConvex (3 / 2)`, satisfies the punctured bound, and attains
infimum `1 / 2` for `((deriv f z)⁻¹).re` and supremum `1` for `‖deriv f z - 1‖` on
`Metric.ball (0 : ℂ) 1`. -/
theorem theorem_2_3_sharp :
    IsUralegaddiConvex (3 / 2) (fun z : ℂ ↦ z + z ^ 2 / 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z ≠ 0 →
        (1 + z * deriv (deriv (fun w : ℂ ↦ w + w ^ 2 / 2)) z /
          deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z).re < 3 / 2) ∧
      sInf ((fun z : ℂ ↦ ((deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z)⁻¹).re) '' Metric.ball 0 1) =
        1 / 2 ∧
      sSup ((fun z : ℂ ↦ ‖deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z - 1‖) '' Metric.ball 0 1) = 1 := by
  let f : ℂ → ℂ := fun z ↦ z + z ^ 2 / 2
  have hf_conv : IsUralegaddiConvex (3 / 2) f := isUralegaddiConvex_add_half_sq
  have hf_re := ((isUralegaddiConvex_iff_punctured (by norm_num)).mp hf_conv).2
  have hd_eq : ∀ z : ℂ, deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z = 1 + z := fun z ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
      simpa using ((hasDerivAt_pow 2 z).div_const (2 : ℂ)).congr_deriv (by ring)
    exact ((hasDerivAt_id' z).fun_add hsq).deriv
  refine ⟨hf_conv, hf_re, ?_, ?_⟩
  · rw [Set.image_congr (g := fun z : ℂ ↦ ((1 + z)⁻¹).re) fun z _ ↦ by rw [hd_eq z],
      sInf_re_inv_one_add_ball]
  · rw [Set.image_congr (g := fun z : ℂ ↦ ‖z‖) fun z _ ↦ by
      rw [hd_eq z, add_sub_cancel_left], sSup_norm_ball]

/-- Every starlike function of order `1 / 2` satisfies `dslope f 0 z ≠ 0`,
`1 / 2 < (dslope f 0 z).re`, and `‖(dslope f 0 z)⁻¹ - 1‖ < 1` for all `z ∈ Metric.ball (0 : ℂ) 1`
(and correspondingly for `f z / z` and `z / f z - 1` when `z ≠ 0`). -/
theorem theorem_2_4 {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z ≠ 0 ∧ (1 / 2 : ℝ) < (dslope f 0 z).re ∧ ‖(dslope f 0 z)⁻¹ - 1‖ < 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        f z ≠ 0 ∧ (1 / 2 : ℝ) < (f z / z).re ∧ ‖z / f z - 1‖ < 1) := by
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) < (dslope f 0 z).re :=
    fun _ hz ↦ hf.one_half_lt_re_dslope hz
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  refine ⟨fun z hz ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · obtain ⟨hne, hnorm⟩ := re_gt_half_iff_norm_inv_sub_one_lt_one.mp (hre z hz)
    exact ⟨hne, hre z hz, hnorm⟩
  · have hhalf := hre z hz
    obtain ⟨hne, hnorm⟩ := re_gt_half_iff_norm_inv_sub_one_lt_one.mp hhalf
    rw [hfA.dslope_eq_div hz0] at hne hhalf hnorm
    have hfz : f z ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hinv : (f z / z)⁻¹ = z / f z := by field_simp [hz0, hfz]
    rw [hinv] at hnorm
    exact ⟨hfz, hhalf, hnorm⟩

private lemma dslope_div_one_add {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (fun w : ℂ ↦ w / (1 + w)) 0 z = (1 + z)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    have hadd : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_add 1
    have hd0 : HasDerivAt (fun w : ℂ ↦ w / (1 + w)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).fun_div hadd (by norm_num : (1 : ℂ) + 0 ≠ 0)
    rw [dslope_same, hd0.deriv, add_zero, inv_one]
  · rw [dslope_of_ne _ hz0, slope_def_field]
    have h1z : 1 + z ≠ 0 := fun h0 ↦ by
      have hz_eq : z = -1 := by linear_combination h0
      have hmem := mem_ball_zero_iff.mp hz
      rw [hz_eq, norm_neg, norm_one] at hmem
      exact lt_irrefl 1 hmem
    field_simp [hz0, h1z]
    ring

private lemma isStarlikeOfOrder_half_z_div_one_add :
    IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 + z)) := by
  let f : ℂ → ℂ := fun z ↦ z / (1 + z)
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz h0 ↦ by
    have hz_eq : z = -1 := by linear_combination h0
    have hmem := mem_ball_zero_iff.mp hz
    rw [hz_eq, norm_neg, norm_one] at hmem
    exact lt_irrefl 1 hmem
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id) h1z
  have hadd0 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_add 1
  have hf0_deriv : HasDerivAt f 1 0 := by
    simpa [f] using (hasDerivAt_id' (0 : ℂ)).fun_div hadd0 (by norm_num : (1 : ℂ) + 0 ≠ 0)
  have hf_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) f :=
    ⟨hf_diff, by simp [f], hf0_deriv.deriv⟩
  refine isStarlikeOfOrder_iff.mpr ⟨hf_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [dslope_div_one_add hz]
    exact inv_ne_zero (h1z z hz)
  · have hev : dslope f 0 =ᶠ[𝓝 z] fun w ↦ (1 + w)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ dslope_div_one_add hw
    have hadd_z : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id' z).const_add 1
    have hinv_d : deriv (dslope f 0) z = -(1 + z) ^ (-2 : ℤ) := by
      rw [hev.deriv_eq, (hadd_z.fun_inv (h1z z hz)).deriv]
      rw [zpow_neg, show ((1 + z) ^ (2 : ℤ)) = (1 + z) ^ 2 by norm_cast, div_eq_mul_inv]
      ring
    have hlog_eq : logDerivNormalized f z = (1 + z)⁻¹ := by
      rw [logDerivNormalized_def, hinv_d, dslope_div_one_add hz]
      have hne : 1 + z ≠ 0 := h1z z hz
      rw [zpow_neg, show ((1 + z) ^ (2 : ℤ)) = (1 + z) ^ 2 by norm_cast]
      field_simp [hne]
      ring
    have hneg_ball : -z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
    have hhalf := one_half_lt_re_inv_one_sub hneg_ball
    rw [sub_neg_eq_add] at hhalf
    rwa [hlog_eq]

/-- Sharpness of the Marx–Strohhäcker bounds on `z ↦ z / (1 + z)`: it belongs to
`Complex.IsStarlikeOfOrder (1 / 2)`, attains infimum `1 / 2` for `(dslope f 0 z).re` and supremum
`1` for `‖(dslope f 0 z)⁻¹ - 1‖` on `Metric.ball (0 : ℂ) 1`, and approaches both bounds at
punctured points `z ≠ 0` in `Metric.ball (0 : ℂ) 1`. -/
theorem theorem_2_4_sharp :
    IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 + z)) ∧
      sInf ((fun z : ℂ ↦ (dslope (fun w : ℂ ↦ w / (1 + w)) 0 z).re) '' Metric.ball 0 1) =
        1 / 2 ∧
      sSup ((fun z : ℂ ↦ ‖(dslope (fun w : ℂ ↦ w / (1 + w)) 0 z)⁻¹ - 1‖) '' Metric.ball 0 1) =
        1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 ∧
        ((z / (1 + z)) / z).re < 1 / 2 + ε ∧ 1 - ε < ‖z / (z / (1 + z)) - 1‖ := by
  have hf_star : IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 + z)) :=
    isStarlikeOfOrder_half_z_div_one_add
  refine ⟨hf_star, ?_, ?_, ?_⟩
  · rw [Set.image_congr (g := fun z : ℂ ↦ ((1 + z)⁻¹).re) fun z hz ↦ by
      rw [dslope_div_one_add hz], sInf_re_inv_one_add_ball]
  · rw [Set.image_congr (g := fun z : ℂ ↦ ‖z‖) fun z hz ↦ by
      rw [dslope_div_one_add hz, inv_inv, add_sub_cancel_left], sSup_norm_ball]
  · intro ε hε
    obtain ⟨z, hz_ball, hz0, hre_lt, hnorm_gt⟩ := exists_real_near_one_re_inv_lt hε
    have h1z : 1 + z ≠ 0 := fun h0 ↦ by
      have hz_eq : z = -1 := by linear_combination h0
      have hmem := mem_ball_zero_iff.mp hz_ball
      rw [hz_eq, norm_neg, norm_one] at hmem
      exact lt_irrefl 1 hmem
    have hq1 : (z / (1 + z)) / z = (1 + z)⁻¹ := by field_simp [hz0, h1z]
    have hq2 : z / (z / (1 + z)) - 1 = z := by field_simp [hz0, h1z]; ring
    exact ⟨z, hz_ball, hz0, by rwa [hq1], by rwa [hq2]⟩

/-! ### Formalization-notes and literature verification theorems -/

/-- Counterexample refuting the inclusion $\mathcal{M}(3/2) \subset \mathcal{S}$: the extremal
polynomial `z ↦ z + z ^ 2` belongs to `IsUralegaddiStarlike (3 / 2)` yet fails injectivity
on `Metric.ball (0 : ℂ) 1` (taking equal values at `-2 / 5` and `-3 / 5`), hence is not
`Complex.IsSchlicht`. -/
theorem erratum_class_m_three_halves_not_schlicht :
    IsUralegaddiStarlike (3 / 2) (fun z : ℂ ↦ z + z ^ 2) ∧
      ¬ IsSchlicht (fun z : ℂ ↦ z + z ^ 2) := by
  refine ⟨isUralegaddiStarlike_add_sq, fun hs ↦ ?_⟩
  have h1 : (-2 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h2 : (-3 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have heq : (-2 / 5 : ℂ) + (-2 / 5 : ℂ) ^ 2 = (-3 / 5 : ℂ) + (-3 / 5 : ℂ) ^ 2 := by norm_num
  have hpts := hs.injOn h1 h2 heq
  norm_num at hpts

/-- Boundary zero obstruction for `p(z) = 2 * z / f(z) - 1`: the starlike function of order `1 / 2`
`f(z) = z / (1 - z)` is normalized analytic on `Metric.ball (0 : ℂ) 1`, satisfies
`‖dslope f 0 z - 1‖ < 1` on `Metric.ball (0 : ℂ) (1 / 2)` and `‖dslope f 0 (1 / 2) - 1‖ = 1`, yet
`2 * (1 / 2) / f (1 / 2) - 1 = 0`. -/
theorem erratum_boundary_quotient_p_eq_zero :
    IsNormalizedAnalytic (fun z : ℂ ↦ z / (1 - z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ‖dslope (fun w : ℂ ↦ w / (1 - w)) 0 z - 1‖ < 1) ∧
      ‖dslope (fun w : ℂ ↦ w / (1 - w)) 0 (1 / 2 : ℂ) - 1‖ = 1 ∧
      2 * (1 / 2 : ℂ) / ((1 / 2 : ℂ) / (1 - (1 / 2 : ℂ))) - 1 = 0 := by
  let f : ℂ → ℂ := fun z ↦ z / (1 - z)
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦ by
    have hz_eq : z = 1 := by linear_combination -h0
    have hmem := mem_ball_zero_iff.mp hz
    rw [hz_eq, norm_one] at hmem
    exact lt_irrefl 1 hmem
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id) h1z
  have hsub0 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_sub 1
  have hf0_deriv : HasDerivAt f 1 0 := by
    simpa [f] using (hasDerivAt_id' (0 : ℂ)).fun_div hsub0 (by norm_num : (1 : ℂ) - 0 ≠ 0)
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf0_deriv.deriv⟩
  have hd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z = (1 - z)⁻¹ := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero, sub_zero, inv_one]
    · rw [hfA.dslope_eq_div hz0]; dsimp [f]; field_simp [hz0, h1z z hz]
  refine ⟨hfA, fun z hz ↦ ?_, ?_, by norm_num⟩
  · have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    rw [hd_eq z hz1]
    have hnorm : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have h1z_norm : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (h1z z hz1)
    rw [show (1 - z)⁻¹ - 1 = z / (1 - z) by field_simp [h1z z hz1]; ring, norm_div,
      div_lt_one hpos]
    linarith
  · have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    rw [hd_eq _ hhalf]
    norm_num

/-- **Chichra's derivative real-part positivity:** for every `0 ≤ γ` and every function
`f ∈ IsChichra γ`, `0 < (deriv f z).re` holds throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsChichra.re_deriv_pos {γ : ℝ} {f : ℂ → ℂ} (hγ : 0 ≤ γ) (hf : IsChichra γ f) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z).re := by
  intro z hz
  by_contra hle; push Not at hle
  let p : ℂ → ℂ := deriv f
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hp0 : p 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  have hcont : ContinuousOn (fun u ↦ -(p u).re) (Metric.ball 0 1) :=
    continuous_re.continuousOn.comp hp_diff.continuousOn (mapsTo_univ _ _) |>.neg
  obtain ⟨z₀, hz₀_ball, hr_pos, hr_lt, _, hclosed_le, hval_zero⟩ :=
    exists_min_norm_of_continuousOn hcont (by simp [hp0]) hz (neg_nonneg.mpr hle)
  have hre_cb : ∀ u ∈ Metric.closedBall (0 : ℂ) ‖z₀‖, 0 ≤ (p u).re := fun u hu ↦
    neg_nonpos.mp (hclosed_le u hu)
  have hre_z₀ : (p z₀).re = 0 := neg_eq_zero.mp hval_zero
  obtain ⟨R, hrR, _, hden⟩ := exists_radius_add_one_ne_zero hr_pos hr_lt hp_diff hre_cb
  let ω : ℂ → ℂ := fun u ↦ (p u - 1) / (p u + 1)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    ((hp_diff.mono (ball_subset_ball (by linarith))).sub (differentiableOn_const 1)).div
      ((hp_diff.mono (ball_subset_ball (by linarith))).add (differentiableOn_const 1)) hden
  have hω0 : ω 0 = 0 := by simp [ω, hp0]
  have hden_z₀ : p z₀ + 1 ≠ 0 := hden z₀ (closedBall_subset_ball hrR (mem_closedBall_zero_iff.mpr
    le_rfl))
  have hω_norm_le : ∀ u ∈ Metric.closedBall (0 : ℂ) ‖z₀‖, ‖ω u‖ ≤ 1 := fun u hu ↦ by
    have hden_u : p u + 1 ≠ 0 := hden u (closedBall_subset_ball hrR hu)
    have hsq_diff : normSq (p u + 1) - normSq (p u - 1) = 4 * (p u).re := by
      simp only [normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]; ring
    have hns_le : normSq (p u - 1) ≤ normSq (p u + 1) := by linarith [hre_cb u hu]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hns_le
    have hnorm_le : ‖p u - 1‖ ≤ ‖p u + 1‖ := by
      nlinarith [norm_nonneg (p u - 1), norm_nonneg (p u + 1)]
    rw [norm_div]
    exact div_le_one_of_le₀ hnorm_le (norm_nonneg _)
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    have hsq_diff : normSq (p z₀ + 1) - normSq (p z₀ - 1) = 4 * (p z₀).re := by
      simp only [normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]; ring
    rw [hre_z₀, mul_zero, sub_eq_zero, normSq_eq_norm_sq, normSq_eq_norm_sq] at hsq_diff
    have hnorm_eq : ‖p z₀ + 1‖ = ‖p z₀ - 1‖ := by
      nlinarith [norm_nonneg (p z₀ + 1), norm_nonneg (p z₀ - 1)]
    rw [norm_div, ← hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_z₀)]
  have hmax : IsMaxOn (fun u ↦ ‖ω u‖) (Metric.closedBall 0 ‖z₀‖) z₀ := fun u hu ↦
    (hω_norm_le u hu).trans_eq hωz₀_norm.symm
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hω_vanish : ∀ k < 1, iteratedDeriv k ω 0 = 0 := fun k hk ↦ by
    cases k with
    | zero => simp [hω0]
    | succ => omega
  obtain ⟨k, hk_ge, hk_eq⟩ := jacks_lemma_of_order hr_pos hrR le_rfl hω_diff hω_vanish rfl
    hmax hωz₀_ne
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
  have hp_at : DifferentiableAt ℂ p z₀ := hp_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)
  have hω_hd : HasDerivAt ω
      ((deriv p z₀ * (p z₀ + 1) - (p z₀ - 1) * deriv p z₀) / (p z₀ + 1) ^ 2) z₀ :=
    (hp_at.hasDerivAt.sub_const 1).div (hp_at.hasDerivAt.add_const 1) hden_z₀
  have hderiv_ω : deriv ω z₀ = 2 * deriv p z₀ / (p z₀ + 1) ^ 2 := by
    rw [hω_hd.deriv]; ring
  have hmul_ω : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hωz₀_ne).mp hk_eq
  rw [hderiv_ω] at hmul_ω
  have hzd : z₀ * deriv p z₀ = (k : ℂ) / 2 * (p z₀ ^ 2 - 1) := by
    have hcross : 2 * (z₀ * deriv p z₀) = (k : ℂ) * ((p z₀ - 1) * (p z₀ + 1)) := by
      dsimp [ω] at hmul_ω
      field_simp [hden_z₀] at hmul_ω ⊢
      linear_combination hmul_ω
    linear_combination hcross / 2
  have hp_im : p z₀ = ((p z₀).im : ℂ) * I := by
    simpa [hre_z₀] using (re_add_im (p z₀)).symm
  have hsq_real : p z₀ ^ 2 - 1 = (-((p z₀).im ^ 2 + 1) : ℝ) := by
    nth_rw 1 [hp_im]
    push_cast
    rw [mul_pow, I_sq]
    ring
  have hval_re : (deriv f z₀ + (γ : ℂ) * z₀ * deriv (deriv f) z₀).re =
      -(γ * k * ((p z₀).im ^ 2 + 1) / 2) := by
    rw [show deriv f z₀ + (γ : ℂ) * z₀ * deriv (deriv f) z₀ =
        p z₀ + (γ : ℂ) * (z₀ * deriv p z₀) by dsimp [p]; ring]
    rw [hzd, hsq_real, add_re, hre_z₀, zero_add]
    have hprod_eq : (γ : ℂ) * ((k : ℂ) / 2 * ((-((p z₀).im ^ 2 + 1) : ℝ) : ℂ)) =
        ((-(γ * k * ((p z₀).im ^ 2 + 1) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hprod_eq, ofReal_re]
  have hnonneg : 0 ≤ γ * k * ((p z₀).im ^ 2 + 1) / 2 := by
    have hk_pos : 0 ≤ k := by linarith
    positivity
  linarith [hf.re_deriv_add_mul_pos hz₀_ball]

/-- Every function in `IsChichra γ` with `0 ≤ γ` belongs to `Complex.IsNoshiroWarschawski`.
-/
theorem IsChichra.isNoshiroWarschawski {γ : ℝ} {f : ℂ → ℂ} (hγ : 0 ≤ γ) (hf : IsChichra γ f) :
    IsNoshiroWarschawski f :=
  isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hf.isNormalizedAnalytic, hf.re_deriv_pos hγ⟩

/-- Every function in `IsChichra γ` with `0 ≤ γ` is close-to-convex. -/
theorem IsChichra.isCloseToConvex {γ : ℝ} {f : ℂ → ℂ} (hγ : 0 ≤ γ) (hf : IsChichra γ f) :
    IsCloseToConvex f :=
  (hf.isNoshiroWarschawski hγ).isCloseToConvex

/-- Every function in `IsChichra γ` with `0 ≤ γ` is univalent (`Complex.IsSchlicht`). -/
theorem IsChichra.isSchlicht {γ : ℝ} {f : ℂ → ℂ} (hγ : 0 ≤ γ) (hf : IsChichra γ f) :
    IsSchlicht f :=
  (hf.isCloseToConvex hγ).isSchlicht

end Papers.arxiv_1809_03022

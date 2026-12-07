module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Kshitij Jain, Anna Lubiw,
   Debajyoti Mondal, "Minimum Shared-Power Edge Cut", arXiv:1806.04742,
   https://arxiv.org/abs/1806.04742. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04742.PoincareMiranda
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Path-Accessibility in Rectangles Minus Finite Open Disks

This module proves `exists_local_joinedIn_rect_sdiff_balls`: around every point `p` in
`K = Rect x_l x_r y_b y_t \ ⋃ i, B(c i, ρ i)` (`x_l < x_r, y_b < y_t`), there exists `ε > 0`
such that every point `q ∈ K ∩ B(p, ε)` is joined to `p` by a continuous path inside `K`.
-/

public section

namespace Papers.arxiv_1806_04742

private def mkPlanePt (x y : ℝ) : PlanePt :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma mkPlanePt_zero (x y : ℝ) : (mkPlanePt x y) 0 = x := by simp [mkPlanePt]

@[simp]
private lemma mkPlanePt_one (x y : ℝ) : (mkPlanePt x y) 1 = y := by simp [mkPlanePt]

private lemma continuous_planePt_coord (i : Fin 2) : Continuous (fun p : PlanePt => p i) :=
  PiLp.continuous_apply 2 (fun _ => ℝ) i

private lemma continuous_mkPlanePt : Continuous (fun z : ℝ × ℝ => mkPlanePt z.1 z.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma norm_planePt_sq (p : PlanePt) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_planePt_eq (u v : PlanePt) :
    @inner ℝ PlanePt _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [inner, mul_comm]

section LocalPathAccessibility

private noncomputable def angleVec (θ : ℝ) : PlanePt :=
  mkPlanePt (Real.cos θ) (Real.sin θ)

private lemma continuous_angleVec : Continuous angleVec :=
  continuous_mkPlanePt.comp (Real.continuous_cos.prodMk Real.continuous_sin)

@[simp]
private lemma angleVec_zero_coord (θ : ℝ) : (angleVec θ) 0 = Real.cos θ := by simp [angleVec]

@[simp]
private lemma angleVec_one_coord (θ : ℝ) : (angleVec θ) 1 = Real.sin θ := by simp [angleVec]

private lemma norm_angleVec (θ : ℝ) : ‖angleVec θ‖ = 1 := by
  have hsq : ‖angleVec θ‖ ^ 2 = 1 := by
    rw [norm_planePt_sq, angleVec_zero_coord, angleVec_one_coord, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (angleVec θ)]

private lemma angleVec_add_add_sub (θ δ : ℝ) :
    angleVec (θ + δ) + angleVec (θ - δ) = (2 * Real.cos δ) • angleVec θ := by
  ext i
  fin_cases i <;>
    simp [angleVec, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

private lemma angleVec_add_two_pi (θ : ℝ) : angleVec (θ + 2 * Real.pi) = angleVec θ := by
  ext i; fin_cases i <;> simp [angleVec]

private lemma angleVec_sub_two_pi (θ : ℝ) : angleVec (θ - 2 * Real.pi) = angleVec θ := by
  ext i; fin_cases i <;> simp [angleVec]

private lemma exists_arg_angleVec_eq {w : PlanePt} (hw : ‖w‖ = 1) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, angleVec θ = w := by
  let z : ℂ := ⟨w 0, w 1⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    have h1 := norm_planePt_sq w
    rw [hw] at h1
    simpa [z] using h1.symm
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  ext i
  fin_cases i
  · simp [angleVec, Complex.cos_arg hz_ne, hnorm, z]
  · simp [angleVec, Complex.sin_arg z, hnorm, z]

private lemma ball_diff_ge_of_tangent {p c u : PlanePt} {ρ r : ℝ}
    (hpc : dist p c = ρ) (hu : ‖u‖ = 1) (hr0 : 0 ≤ r) (hr : 2 * @inner ℝ PlanePt _ u (c - p) ≤ r) :
    p + r • u ∉ Metric.ball c ρ := by
  rw [Metric.mem_ball, not_lt, dist_eq_norm]
  suffices hsq : ρ ^ 2 ≤ ‖p + r • u - c‖ ^ 2 by
    have hρ : 0 ≤ ρ := hpc ▸ dist_nonneg
    nlinarith [norm_nonneg (p + r • u - c)]
  have hsub : p + r • u - c = r • u - (c - p) := by abel
  rw [hsub, norm_planePt_sq]
  have hnorm_cp : (c 0 - p 0) ^ 2 + (c 1 - p 1) ^ 2 = ρ ^ 2 := by
    have h1 := norm_planePt_sq (c - p)
    have h2 : ‖c - p‖ = ρ := by rw [← dist_eq_norm, dist_comm, hpc]
    rw [h2] at h1
    simpa using h1.symm
  have hnorm_u : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h1 := norm_planePt_sq u
    rw [hu] at h1
    simpa using h1.symm
  have hinn : u 0 * (c 0 - p 0) + u 1 * (c 1 - p 1) = @inner ℝ PlanePt _ u (c - p) :=
    (inner_planePt_eq u (c - p)).symm
  have hexp : ((r • u - (c - p)) 0) ^ 2 + ((r • u - (c - p)) 1) ^ 2 =
      r ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) - 2 * r * (u 0 * (c 0 - p 0) + u 1 * (c 1 - p 1)) +
        ((c 0 - p 0) ^ 2 + (c 1 - p 1) ^ 2) := by
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexp, hnorm_u, hnorm_cp, hinn]
  nlinarith

private lemma two_inner_le_of_not_mem_ball {p c u : PlanePt} {ρ r : ℝ}
    (hpc : dist p c = ρ) (hu : ‖u‖ = 1) (hr0 : 0 < r)
    (hnot : p + r • u ∉ Metric.ball c ρ) :
    2 * @inner ℝ PlanePt _ u (c - p) ≤ r := by
  rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot
  have hρ : 0 ≤ ρ := hpc ▸ dist_nonneg
  have hsq : ρ ^ 2 ≤ ‖r • u - (c - p)‖ ^ 2 := by
    have hsub : p + r • u - c = r • u - (c - p) := by abel
    rw [← hsub]
    nlinarith [norm_nonneg (p + r • u - c)]
  have hnorm_cp : (c 0 - p 0) ^ 2 + (c 1 - p 1) ^ 2 = ρ ^ 2 := by
    have h1 := norm_planePt_sq (c - p)
    have h2 : ‖c - p‖ = ρ := by rw [← dist_eq_norm, dist_comm, hpc]
    rw [h2] at h1
    simpa using h1.symm
  have hnorm_u : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h1 := norm_planePt_sq u
    rw [hu] at h1
    simpa using h1.symm
  have hinn : u 0 * (c 0 - p 0) + u 1 * (c 1 - p 1) = @inner ℝ PlanePt _ u (c - p) :=
    (inner_planePt_eq u (c - p)).symm
  have hexp : ‖r • u - (c - p)‖ ^ 2 =
      r ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) - 2 * r * (u 0 * (c 0 - p 0) + u 1 * (c 1 - p 1)) +
        ((c 0 - p 0) ^ 2 + (c 1 - p 1) ^ 2) := by
    rw [norm_planePt_sq]
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexp, hnorm_u, hnorm_cp, hinn] at hsq
  nlinarith

private lemma ortho_unit_eq_pm_rot90 {u v : PlanePt} (hu : ‖u‖ = 1) (hv : v ≠ 0)
    (hinn : @inner ℝ PlanePt _ u v = 0) :
    u = (‖v‖⁻¹) • mkPlanePt (-(v 1)) (v 0) ∨
      u = (-‖v‖⁻¹) • mkPlanePt (-(v 1)) (v 0) := by
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne : ‖v‖ ≠ 0 := hv_norm_pos.ne'
  have hnu : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := norm_planePt_sq u; rw [hu] at this; simpa using this.symm
  have hnv : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := (norm_planePt_sq v).symm
  have hi : u 0 * v 0 + u 1 * v 1 = 0 := by rw [← inner_planePt_eq]; exact hinn
  let cross : ℝ := u 1 * v 0 - u 0 * v 1
  have hcross_sq : cross ^ 2 = ‖v‖ ^ 2 := by
    dsimp only [cross]
    calc (u 1 * v 0 - u 0 * v 1) ^ 2
        = (u 1 * v 0 - u 0 * v 1) ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 := by rw [hi]; ring
      _ = ((u 0) ^ 2 + (u 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      _ = 1 * ‖v‖ ^ 2 := by rw [hnu, hnv]
      _ = ‖v‖ ^ 2 := one_mul _
  have hu0_id : u 0 * ‖v‖ ^ 2 = -(v 1) * cross := by
    dsimp only [cross]; rw [← hnv]; linear_combination v 0 * hi
  have hu1_id : u 1 * ‖v‖ ^ 2 = v 0 * cross := by
    dsimp only [cross]; rw [← hnv]; linear_combination v 1 * hi
  have hcr : cross = ‖v‖ ∨ cross = -‖v‖ := sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq
  rcases hcr with hc | hc
  · left
    have h0 : u 0 = ‖v‖⁻¹ * -(v 1) := by
      have h' : u 0 * ‖v‖ ^ 2 = -(v 1) * ‖v‖ := hc ▸ hu0_id
      calc u 0 = (u 0 * ‖v‖ ^ 2) * (‖v‖ ^ 2)⁻¹ := by field_simp [hne]
        _ = (-(v 1) * ‖v‖) * (‖v‖ ^ 2)⁻¹ := by rw [h']
        _ = ‖v‖⁻¹ * -(v 1) := by field_simp [hne]
    have h1 : u 1 = ‖v‖⁻¹ * v 0 := by
      have h' : u 1 * ‖v‖ ^ 2 = v 0 * ‖v‖ := hc ▸ hu1_id
      calc u 1 = (u 1 * ‖v‖ ^ 2) * (‖v‖ ^ 2)⁻¹ := by field_simp [hne]
        _ = (v 0 * ‖v‖) * (‖v‖ ^ 2)⁻¹ := by rw [h']
        _ = ‖v‖⁻¹ * v 0 := by field_simp [hne]
    ext i; fin_cases i
    · simpa [PiLp.smul_apply, smul_eq_mul] using h0
    · simpa [PiLp.smul_apply, smul_eq_mul] using h1
  · right
    have h0 : u 0 = -‖v‖⁻¹ * -(v 1) := by
      have h' : u 0 * ‖v‖ ^ 2 = -(v 1) * -‖v‖ := hc ▸ hu0_id
      calc u 0 = (u 0 * ‖v‖ ^ 2) * (‖v‖ ^ 2)⁻¹ := by field_simp [hne]
        _ = (-(v 1) * -‖v‖) * (‖v‖ ^ 2)⁻¹ := by rw [h']
        _ = -‖v‖⁻¹ * -(v 1) := by field_simp [hne]
    have h1 : u 1 = -‖v‖⁻¹ * v 0 := by
      have h' : u 1 * ‖v‖ ^ 2 = v 0 * -‖v‖ := hc ▸ hu1_id
      calc u 1 = (u 1 * ‖v‖ ^ 2) * (‖v‖ ^ 2)⁻¹ := by field_simp [hne]
        _ = (v 0 * -‖v‖) * (‖v‖ ^ 2)⁻¹ := by rw [h']
        _ = -‖v‖⁻¹ * v 0 := by field_simp [hne]
    ext i; fin_cases i
    · simpa [PiLp.smul_apply, smul_eq_mul] using h0
    · simpa [PiLp.smul_apply, smul_eq_mul] using h1

private lemma angle_interval_of_rect {x_l x_r y_b y_t : ℝ} (hx : x_l < x_r) (hy : y_b < y_t)
    {p w : PlanePt} (hp : p ∈ Rect x_l x_r y_b y_t) (hw : ‖w‖ = 1)
    (hwl : p 0 = x_l → 0 ≤ w 0) (hwr : p 0 = x_r → w 0 ≤ 0)
    (hwb : p 1 = y_b → 0 ≤ w 1) (hwt : p 1 = y_t → w 1 ≤ 0) :
    ∃ (θ₀ θ_lo θ_hi : ℝ),
      θ_lo < θ_hi ∧ θ₀ ∈ Set.Icc θ_lo θ_hi ∧ angleVec θ₀ = w ∧
      (∀ θ ∈ Set.Icc θ_lo θ_hi,
        (p 0 = x_l → 0 ≤ Real.cos θ) ∧ (p 0 = x_r → Real.cos θ ≤ 0) ∧
        (p 1 = y_b → 0 ≤ Real.sin θ) ∧ (p 1 = y_t → Real.sin θ ≤ 0)) ∧
      ((p 0 ≠ x_l ∧ p 0 ≠ x_r ∧ p 1 ≠ y_b ∧ p 1 ≠ y_t ∧
          θ_lo = θ₀ - Real.pi ∧ θ_hi = θ₀ + Real.pi) ∨
        ((angleVec θ_lo = mkPlanePt 1 0 ∨ angleVec θ_lo = mkPlanePt (-1) 0 ∨
            angleVec θ_lo = mkPlanePt 0 1 ∨ angleVec θ_lo = mkPlanePt 0 (-1)) ∧
         (angleVec θ_hi = mkPlanePt 1 0 ∨ angleVec θ_hi = mkPlanePt (-1) 0 ∨
            angleVec θ_hi = mkPlanePt 0 1 ∨ angleVec θ_hi = mkPlanePt 0 (-1)))) := by
  obtain ⟨a₀, ⟨ha_gt, ha_le⟩, hwa⟩ := exists_arg_angleVec_eq hw
  have hcos_a : Real.cos a₀ = w 0 := by rw [← angleVec_zero_coord a₀, hwa]
  have hsin_a : Real.sin a₀ = w 1 := by rw [← angleVec_one_coord a₀, hwa]
  have hp_mem := mem_rect_iff.mp hp
  have hne_x : p 0 = x_l → p 0 ≠ x_r := fun h h' => hx.ne (h.symm.trans h')
  have hne_y : p 1 = y_b → p 1 ≠ y_t := fun h h' => hy.ne (h.symm.trans h')
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcard_0 : angleVec 0 = mkPlanePt 1 0 := by
    ext i; fin_cases i <;> simp [angleVec]
  have hcard_pi2 : angleVec (Real.pi / 2) = mkPlanePt 0 1 := by
    ext i; fin_cases i <;> simp [angleVec]
  have hcard_npi2 : angleVec (-Real.pi / 2) = mkPlanePt 0 (-1) := by
    ext i; fin_cases i <;> simp [angleVec, neg_div]
  have hcard_pi : angleVec Real.pi = mkPlanePt (-1) 0 := by
    ext i; fin_cases i <;> simp [angleVec]
  have hcard_npi : angleVec (-Real.pi) = mkPlanePt (-1) 0 := by
    ext i; fin_cases i <;> simp [angleVec]
  have hcard_3pi2 : angleVec (3 * Real.pi / 2) = mkPlanePt 0 (-1) := by
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.cos_add]
      simp [Real.cos_pi_div_two, Real.sin_pi]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]; ring
    ext i; fin_cases i <;> simp [angleVec, hcos, hsin]
  have hcos_nonneg_iff : ∀ {θ : ℝ}, -Real.pi < θ → θ ≤ Real.pi → 0 ≤ Real.cos θ →
      θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
    intro θ hlt hle h0
    refine ⟨?_, ?_⟩
    · by_contra hbad
      push Not at hbad
      have hneg : Real.cos θ < 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      linarith
    · by_contra hbad
      push Not at hbad
      by_cases hpi_eq : θ = Real.pi
      · subst hpi_eq; simp at h0; linarith
      · have hneg : Real.cos θ < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
            ((lt_of_le_of_ne hle hpi_eq).trans (by linarith))
        linarith
  have hsin_nonneg_iff : ∀ {θ : ℝ}, -Real.pi < θ → θ ≤ Real.pi → 0 ≤ Real.sin θ →
      θ ∈ Set.Icc 0 Real.pi := by
    intro θ hlt hle h0
    refine ⟨?_, hle⟩
    by_contra hbad
    push Not at hbad
    have hpos : 0 < Real.sin (-θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  have hcos_nonpos_lt : ∀ {θ : ℝ}, -Real.pi < θ → θ ≤ Real.pi → Real.cos θ ≤ 0 →
      (-Real.pi < θ ∧ θ ≤ -Real.pi / 2) ∨ (Real.pi / 2 ≤ θ ∧ θ ≤ Real.pi) := by
    intro θ hlt hle h0
    by_cases hpos : θ < Real.pi / 2 ∧ -Real.pi / 2 < θ
    · exfalso
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hpos.2], hpos.1⟩
      linarith
    · push Not at hpos
      by_cases h1 : Real.pi / 2 ≤ θ
      · exact Or.inr ⟨h1, hle⟩
      · exact Or.inl ⟨hlt, hpos (lt_of_not_ge h1)⟩
  have hsin_nonpos_lt : ∀ {θ : ℝ}, -Real.pi < θ → θ ≤ Real.pi → Real.sin θ ≤ 0 →
      θ = Real.pi ∨ (-Real.pi < θ ∧ θ ≤ 0) := by
    intro θ hlt hle h0
    by_cases h1 : 0 < θ ∧ θ < Real.pi
    · exfalso
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
      linarith
    · push Not at h1
      by_cases hle0 : θ ≤ 0
      · exact Or.inr ⟨hlt, hle0⟩
      · push Not at hle0
        exact Or.inl (le_antisymm hle (h1 hle0))
  by_cases hxl : p 0 = x_l
  · by_cases hyb : p 1 = y_b
    · have hc0 := hcos_nonneg_iff ha_gt ha_le (hcos_a ▸ hwl hxl)
      have hs0 := hsin_nonneg_iff ha_gt ha_le (hsin_a ▸ hwb hyb)
      refine ⟨a₀, 0, Real.pi / 2, by linarith, ⟨hs0.1, hc0.2⟩, hwa, ?_,
        Or.inr ⟨Or.inl hcard_0, Or.inr (Or.inr (Or.inl hcard_pi2))⟩⟩
      intro θ hθ
      refine ⟨fun _ => Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩,
        fun h => (hne_x hxl h).elim,
        fun _ => Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩,
        fun h => (hne_y hyb h).elim⟩
    · by_cases hyt : p 1 = y_t
      · have hc0 := hcos_nonneg_iff ha_gt ha_le (hcos_a ▸ hwl hxl)
        rcases hsin_nonpos_lt ha_gt ha_le (hsin_a ▸ hwt hyt) with rfl | ⟨_, hs0⟩
        · exfalso; simp at hcos_a; linarith [hwl hxl]
        · refine ⟨a₀, -Real.pi / 2, 0, by linarith, ⟨by linarith [hc0.1], hs0⟩, hwa, ?_,
            Or.inr ⟨Or.inr (Or.inr (Or.inr hcard_npi2)), Or.inl hcard_0⟩⟩
          intro θ hθ
          refine ⟨fun _ => Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
            fun h => (hne_x hxl h).elim, fun h => (hyb h).elim, fun _ => ?_⟩
          have hsin_neg_nonpos : Real.sin θ ≤ 0 := by
            have := Real.sin_nonneg_of_mem_Icc (x := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
            simpa [Real.sin_neg] using this
          exact hsin_neg_nonpos
      · have hc0 := hcos_nonneg_iff ha_gt ha_le (hcos_a ▸ hwl hxl)
        refine ⟨a₀, -Real.pi / 2, Real.pi / 2, by linarith,
          ⟨by linarith [hc0.1], hc0.2⟩, hwa, ?_,
          Or.inr ⟨Or.inr (Or.inr (Or.inr hcard_npi2)), Or.inr (Or.inr (Or.inl hcard_pi2))⟩⟩
        intro θ hθ
        refine ⟨fun _ => Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩,
          fun h => (hne_x hxl h).elim, fun h => (hyb h).elim, fun h => (hyt h).elim⟩
  · by_cases hxr : p 0 = x_r
    · by_cases hyb : p 1 = y_b
      · have hs0 := hsin_nonneg_iff ha_gt ha_le (hsin_a ▸ hwb hyb)
        rcases hcos_nonpos_lt ha_gt ha_le (hcos_a ▸ hwr hxr) with ⟨_, hle⟩ | ⟨hge, _⟩
        · exfalso; linarith [hs0.1]
        · refine ⟨a₀, Real.pi / 2, Real.pi, by linarith, ⟨hge, hs0.2⟩, hwa, ?_,
            Or.inr ⟨Or.inr (Or.inr (Or.inl hcard_pi2)), Or.inr (Or.inl hcard_pi)⟩⟩
          intro θ hθ
          refine ⟨fun h => (hxl h).elim, fun _ => ?_,
            fun _ => Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩,
            fun h => (hne_y hyb h).elim⟩
          have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - θ)
            ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
          rw [Real.cos_pi_sub] at this
          linarith
      · by_cases hyt : p 1 = y_t
        · have hc_np := hcos_nonpos_lt ha_gt ha_le (hcos_a ▸ hwr hxr)
          have hs_np := hsin_nonpos_lt ha_gt ha_le (hsin_a ▸ hwt hyt)
          rcases hs_np with rfl | ⟨_, hs_le0⟩
          · refine ⟨Real.pi, Real.pi, 3 * Real.pi / 2, by linarith,
              ⟨le_rfl, by linarith⟩, hwa, ?_,
              Or.inr ⟨Or.inr (Or.inl hcard_pi), Or.inr (Or.inr (Or.inr hcard_3pi2))⟩⟩
            intro θ hθ
            refine ⟨fun h => (hxl h).elim, fun _ => ?_, fun h => (hyb h).elim, fun _ => ?_⟩
            · have := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
                ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
              rw [Real.cos_sub_pi] at this
              linarith
            · have := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi)
                ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
              rw [Real.sin_sub_pi] at this
              linarith
          · have ha_npi2 : a₀ ≤ -Real.pi / 2 := by
              rcases hc_np with ⟨_, hle⟩ | ⟨hge, _⟩
              · exact hle
              · exfalso; linarith
            refine ⟨a₀ + 2 * Real.pi, Real.pi, 3 * Real.pi / 2, by linarith,
              ⟨by linarith, by linarith⟩, by rw [angleVec_add_two_pi, hwa], ?_,
              Or.inr ⟨Or.inr (Or.inl hcard_pi), Or.inr (Or.inr (Or.inr hcard_3pi2))⟩⟩
            intro θ hθ
            refine ⟨fun h => (hxl h).elim, fun _ => ?_, fun h => (hyb h).elim, fun _ => ?_⟩
            · have := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
                ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
              rw [Real.cos_sub_pi] at this
              linarith
            · have := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi)
                ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
              rw [Real.sin_sub_pi] at this
              linarith
        · rcases hcos_nonpos_lt ha_gt ha_le (hcos_a ▸ hwr hxr) with ⟨_, hle⟩ | ⟨hge, _⟩
          · refine ⟨a₀ + 2 * Real.pi, Real.pi / 2, 3 * Real.pi / 2, by linarith,
              ⟨by linarith, by linarith⟩, by rw [angleVec_add_two_pi, hwa], ?_,
              Or.inr ⟨Or.inr (Or.inr (Or.inl hcard_pi2)), Or.inr (Or.inr (Or.inr hcard_3pi2))⟩⟩
            intro θ hθ
            refine ⟨fun h => (hxl h).elim, fun _ => ?_,
              fun h => (hyb h).elim, fun h => (hyt h).elim⟩
            have := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
              ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
            rw [Real.cos_sub_pi] at this
            linarith
          · refine ⟨a₀, Real.pi / 2, 3 * Real.pi / 2, by linarith,
              ⟨hge, by linarith⟩, hwa, ?_,
              Or.inr ⟨Or.inr (Or.inr (Or.inl hcard_pi2)), Or.inr (Or.inr (Or.inr hcard_3pi2))⟩⟩
            intro θ hθ
            refine ⟨fun h => (hxl h).elim, fun _ => ?_,
              fun h => (hyb h).elim, fun h => (hyt h).elim⟩
            have := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
              ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
            rw [Real.cos_sub_pi] at this
            linarith
    · by_cases hyb : p 1 = y_b
      · have hs0 := hsin_nonneg_iff ha_gt ha_le (hsin_a ▸ hwb hyb)
        refine ⟨a₀, 0, Real.pi, hpi, hs0, hwa, ?_,
          Or.inr ⟨Or.inl hcard_0, Or.inr (Or.inl hcard_pi)⟩⟩
        intro θ hθ
        exact ⟨fun h => (hxl h).elim, fun h => (hxr h).elim,
          fun _ => Real.sin_nonneg_of_mem_Icc hθ, fun h => (hne_y hyb h).elim⟩
      · by_cases hyt : p 1 = y_t
        · rcases hsin_nonpos_lt ha_gt ha_le (hsin_a ▸ hwt hyt) with rfl | ⟨_, hs_le0⟩
          · refine ⟨-Real.pi, -Real.pi, 0, neg_lt_zero.mpr hpi, ⟨le_rfl, by linarith⟩,
              by simpa [angleVec] using hwa, ?_,
              Or.inr ⟨Or.inr (Or.inl hcard_npi), Or.inl hcard_0⟩⟩
            intro θ hθ
            refine ⟨fun h => (hxl h).elim, fun h => (hxr h).elim,
              fun h => (hyb h).elim, fun _ => ?_⟩
            have := Real.sin_nonneg_of_mem_Icc (x := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
            simpa [Real.sin_neg] using this
          · refine ⟨a₀, -Real.pi, 0, neg_lt_zero.mpr hpi, ⟨by linarith, hs_le0⟩, hwa, ?_,
              Or.inr ⟨Or.inr (Or.inl hcard_npi), Or.inl hcard_0⟩⟩
            intro θ hθ
            refine ⟨fun h => (hxl h).elim, fun h => (hxr h).elim,
              fun h => (hyb h).elim, fun _ => ?_⟩
            have := Real.sin_nonneg_of_mem_Icc (x := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
            simpa [Real.sin_neg] using this
        · refine ⟨a₀, a₀ - Real.pi, a₀ + Real.pi, by linarith,
            ⟨by linarith, by linarith⟩, hwa, ?_,
            Or.inl ⟨hxl, hxr, hyb, hyt, rfl, rfl⟩⟩
          intro _ _
          exact ⟨fun h => (hxl h).elim, fun h => (hxr h).elim,
            fun h => (hyb h).elim, fun h => (hyt h).elim⟩

/-- **Local Path-Accessibility**: around every point `p ∈ K = Rect \ ⋃ i, B(c i, ρ i)` in a
non-degenerate rectangle `x_l < x_r, y_b < y_t`, there exists `ε > 0` such that every point
`q ∈ K ∩ B(p, ε)` is joined to `p` by a continuous path inside `K`. -/
theorem exists_local_joinedIn_rect_sdiff_balls {ι : Type*} [Finite ι]
    {x_l x_r y_b y_t : ℝ} (hx : x_l < x_r) (hy : y_b < y_t)
    (c : ι → PlanePt) (ρ : ι → ℝ) {p : PlanePt}
    (hp : p ∈ Rect x_l x_r y_b y_t \ ⋃ i, Metric.ball (c i) (ρ i)) :
    ∃ ε > 0, ∀ q ∈ (Rect x_l x_r y_b y_t \ ⋃ i, Metric.ball (c i) (ρ i)) ∩ Metric.ball p ε,
      JoinedIn (Rect x_l x_r y_b y_t \ ⋃ i, Metric.ball (c i) (ρ i)) p q := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let K : Set PlanePt := Rect x_l x_r y_b y_t \ ⋃ i, Metric.ball (c i) (ρ i)
  change p ∈ K at hp
  have hp_rect : p ∈ Rect x_l x_r y_b y_t := hp.1
  have hp_free : ∀ i, ρ i ≤ dist p (c i) := fun i => by
    have h1 := hp.2
    simp only [Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at h1
    exact h1 i
  let Ip : Finset ι := Finset.univ.filter fun i => 0 < ρ i ∧ dist p (c i) = ρ i
  let cardinalDirs : Finset PlanePt :=
    {mkPlanePt 1 0, mkPlanePt (-1) 0, mkPlanePt 0 1, mkPlanePt 0 (-1)}
  let pairOrthoDirs : Finset PlanePt :=
    ((Ip ×ˢ Ip).filter fun ij => c ij.1 ≠ c ij.2).biUnion fun ij =>
      let v := c ij.1 - c ij.2
      {(‖v‖⁻¹) • mkPlanePt (-(v 1)) (v 0), (-‖v‖⁻¹) • mkPlanePt (-(v 1)) (v 0)}
  let criticalDirs : Finset PlanePt := cardinalDirs ∪ pairOrthoDirs
  let badVals : Finset ℝ :=
    (criticalDirs ×ˢ Ip).image fun ui => 2 * @inner ℝ PlanePt _ ui.1 (c ui.2 - p)
  let posBadVals : Finset ℝ := badVals.filter fun v => 0 < v
  let gaps : Finset ℝ :=
    ({x_r - p 0, p 0 - x_l, y_t - p 1, p 1 - y_b} ∪
      ((Finset.univ.filter fun j : ι => 0 < ρ j ∧ ρ j < dist p (c j)).image
        fun j => dist p (c j) - ρ j) ∪
      (Ip.image fun i => ρ i / 2) ∪ posBadVals).filter fun v => 0 < v
  have hx_pos : 0 < x_r - p 0 ∨ 0 < p 0 - x_l := by
    have hrm := mem_rect_iff.mp hp_rect
    by_cases h : p 0 = x_l
    · left; linarith
    · right; exact sub_pos.mpr (lt_of_le_of_ne hrm.1 (Ne.symm h))
  have hg_ne : gaps.Nonempty := by
    rcases hx_pos with h | h
    · exact ⟨x_r - p 0, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))), h⟩⟩
    · exact ⟨p 0 - x_l, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))), h⟩⟩
  let ε : ℝ := gaps.min' hg_ne
  have hε_pos : 0 < ε := (Finset.mem_filter.mp (Finset.min'_mem gaps hg_ne)).2
  have hε_le_gap : ∀ {v : ℝ}, v ∈ ({x_r - p 0, p 0 - x_l, y_t - p 1, p 1 - y_b} ∪
      ((Finset.univ.filter fun j : ι => 0 < ρ j ∧ ρ j < dist p (c j)).image
        fun j => dist p (c j) - ρ j) ∪
      (Ip.image fun i => ρ i / 2) ∪ posBadVals) → 0 < v → ε ≤ v := fun {v} hv hvp =>
    Finset.min'_le gaps v (Finset.mem_filter.mpr ⟨hv, hvp⟩)
  have hε_xr : p 0 < x_r → ε ≤ x_r - p 0 := fun h =>
    hε_le_gap (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self _ _)))) (sub_pos.mpr h)
  have hε_xl : x_l < p 0 → ε ≤ p 0 - x_l := fun h =>
    hε_le_gap (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))) (sub_pos.mpr h)
  have hε_yt : p 1 < y_t → ε ≤ y_t - p 1 := fun h =>
    hε_le_gap (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      (sub_pos.mpr h)
  have hε_yb : y_b < p 1 → ε ≤ p 1 - y_b := fun h =>
    hε_le_gap (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))))) (sub_pos.mpr h)
  have hε_out : ∀ j, j ∉ Ip → 0 < ρ j → ε ≤ dist p (c j) - ρ j := fun j hj hρj => by
    have hneq : ρ j ≠ dist p (c j) := fun h =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρj, h.symm⟩)
    have hlt : ρ j < dist p (c j) := lt_of_le_of_ne (hp_free j) hneq
    refine hε_le_gap
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))
      (sub_pos.mpr hlt)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρj, hlt⟩, rfl⟩
  have hε_not_bad : ∀ {u : PlanePt} {i : ι}, u ∈ criticalDirs → i ∈ Ip →
      0 < 2 * @inner ℝ PlanePt _ u (c i - p) →
      ε ≤ 2 * @inner ℝ PlanePt _ u (c i - p) := fun {u} {i} hu hi hpos =>
    hε_le_gap (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u, i), Finset.mem_product.mpr ⟨hu, hi⟩, rfl⟩, hpos⟩)) hpos
  let rReq : PlanePt → ℝ := fun u =>
    Ip.fold max 0 fun i => 2 * @inner ℝ PlanePt _ u (c i - p)
  have hrReq_nonneg : ∀ u, 0 ≤ rReq u := fun u => by
    suffices h : ∀ S : Finset ι, 0 ≤ S.fold max 0 fun i => 2 * @inner ℝ PlanePt _ u (c i - p) from
      h Ip
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [Finset.fold_insert hi]; exact le_max_of_le_right ih
  have hrReq_ge : ∀ u, ∀ i ∈ Ip, 2 * @inner ℝ PlanePt _ u (c i - p) ≤ rReq u := fun u i hi => by
    suffices h : ∀ S : Finset ι, i ∈ S →
        2 * @inner ℝ PlanePt _ u (c i - p) ≤ S.fold max 0 fun j =>
          2 * @inner ℝ PlanePt _ u (c j - p) from h Ip hi
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp at hS
    | @insert j T hj ih =>
      rw [Finset.fold_insert hj]
      rcases Finset.mem_insert.mp hS with rfl | hT
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hT)
  have hrReq_eq_zero_or_exists : ∀ u, rReq u = 0 ∨
      ∃ i ∈ Ip, rReq u = 2 * @inner ℝ PlanePt _ u (c i - p) := fun u => by
    suffices h : ∀ S : Finset ι,
        S.fold max 0 (fun i => 2 * @inner ℝ PlanePt _ u (c i - p)) = 0 ∨
          ∃ i ∈ S, S.fold max 0 (fun j => 2 * @inner ℝ PlanePt _ u (c j - p)) =
            2 * @inner ℝ PlanePt _ u (c i - p) from h Ip
    intro S
    induction S using Finset.induction_on with
    | empty => left; simp
    | @insert i T hi ih =>
      rw [Finset.fold_insert hi]
      rcases le_total (2 * @inner ℝ PlanePt _ u (c i - p)) (T.fold max 0 _) with hle | hge
      · rw [max_eq_right hle]
        rcases ih with hz | ⟨j, hj, heq⟩
        · exact Or.inl hz
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, heq⟩
      · rw [max_eq_left hge]
        exact Or.inr ⟨i, Finset.mem_insert_self i T, rfl⟩
  have hrReq_cont : Continuous rReq := by
    suffices h : ∀ S : Finset ι,
        Continuous fun u => S.fold max 0 fun j => 2 * @inner ℝ PlanePt _ u (c j - p) from h Ip
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i T hi ih =>
      have hfn : (fun u => (insert i T).fold max 0 fun j => 2 * @inner ℝ PlanePt _ u (c j - p)) =
          fun u => max (2 * @inner ℝ PlanePt _ u (c i - p))
            (T.fold max 0 fun j => 2 * @inner ℝ PlanePt _ u (c j - p)) := by
        funext u; exact Finset.fold_insert hi
      rw [hfn]
      exact (continuous_const.mul (continuous_id.inner continuous_const)).max ih
  have hrReq_mem_K : ∀ {u : PlanePt} {r : ℝ}, ‖u‖ = 1 → rReq u ≤ r → r < ε →
      (p 0 = x_l → 0 ≤ u 0) → (p 0 = x_r → u 0 ≤ 0) →
      (p 1 = y_b → 0 ≤ u 1) → (p 1 = y_t → u 1 ≤ 0) →
      p + r • u ∈ K := by
    intro u r hu hr_ge hr_lt hwl hwr hwb hwt
    have hr0 : 0 ≤ r := (hrReq_nonneg u).trans hr_ge
    have hp_rm := mem_rect_iff.mp hp_rect
    have hu_bnd : ∀ j, |u j| ≤ 1 := fun j => by
      have hns := norm_planePt_sq u
      rw [hu] at hns
      have hu0 : |u 0| ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
         by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
      have hu1 : |u 1| ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
         by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
      fin_cases j
      · exact hu0
      · exact hu1
    have hrect_q : p + r • u ∈ Rect x_l x_r y_b y_t := by
      rw [mem_rect_iff]
      have hx0_le : x_l ≤ (p + r • u) 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases h : p 0 = x_l
        · linarith [mul_nonneg hr0 (hwl h)]
        · have := hε_xl (lt_of_le_of_ne hp_rm.1 (Ne.symm h))
          have hu_ge : -1 ≤ u 0 := by nlinarith [hu_bnd 0, abs_le.mp (hu_bnd 0)]
          nlinarith
      have hx1_le : (p + r • u) 0 ≤ x_r := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases h : p 0 = x_r
        · linarith [mul_nonpos_of_nonneg_of_nonpos hr0 (hwr h)]
        · have := hε_xr (lt_of_le_of_ne hp_rm.2.1 h)
          have hu_le : u 0 ≤ 1 := by nlinarith [hu_bnd 0, abs_le.mp (hu_bnd 0)]
          nlinarith
      have hy0_le : y_b ≤ (p + r • u) 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases h : p 1 = y_b
        · linarith [mul_nonneg hr0 (hwb h)]
        · have := hε_yb (lt_of_le_of_ne hp_rm.2.2.1 (Ne.symm h))
          have hu_ge : -1 ≤ u 1 := by nlinarith [hu_bnd 1, abs_le.mp (hu_bnd 1)]
          nlinarith
      have hy1_le : (p + r • u) 1 ≤ y_t := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases h : p 1 = y_t
        · linarith [mul_nonpos_of_nonneg_of_nonpos hr0 (hwt h)]
        · have := hε_yt (lt_of_le_of_ne hp_rm.2.2.2 h)
          have hu_le : u 1 ≤ 1 := by nlinarith [hu_bnd 1, abs_le.mp (hu_bnd 1)]
          nlinarith
      exact ⟨hx0_le, hx1_le, hy0_le, hy1_le⟩
    refine ⟨hrect_q, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj
    by_cases hρj : ρ j ≤ 0
    · rw [Metric.mem_ball] at hj
      have hd := dist_nonneg (x := p + r • u) (y := c j)
      linarith
    · push Not at hρj
      by_cases hjI : j ∈ Ip
      · have hj_eq := (Finset.mem_filter.mp hjI).2.2
        exact ball_diff_ge_of_tangent hj_eq hu hr0 ((hrReq_ge u j hjI).trans hr_ge) hj
      · have hdist_p : dist (p + r • u) p = r := by
          rw [dist_eq_norm]; simp [norm_smul, hu, abs_of_nonneg hr0]
        have htri := dist_triangle p (p + r • u) (c j)
        rw [dist_comm p (p + r • u), hdist_p] at htri
        rw [Metric.mem_ball] at hj
        have hgap := hε_out j hjI hρj
        linarith
  refine ⟨ε, hε_pos, fun q ⟨hq_K, hq_ball⟩ => ?_⟩
  by_cases hqp : q = p
  · subst hqp; exact JoinedIn.refl hp
  rw [Metric.mem_ball, dist_eq_norm] at hq_ball
  let d : PlanePt := q - p
  let r₀ : ℝ := ‖d‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
  have hr₀_lt : r₀ < ε := hq_ball
  let w : PlanePt := r₀⁻¹ • d
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w, r₀]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr₀_pos.ne']
  have hq_eq : q = p + r₀ • w := by
    dsimp only [w, d, r₀]
    rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    abel
  have hq_rect := mem_rect_iff.mp hq_K.1
  have hp_rm := mem_rect_iff.mp hp_rect
  have hwl : p 0 = x_l → 0 ≤ w 0 := fun h => by
    dsimp only [w, d]
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr₀_pos.le) (by simp; linarith [hq_rect.1])
  have hwr : p 0 = x_r → w 0 ≤ 0 := fun h => by
    dsimp only [w, d]
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr₀_pos.le)
      (by simp; linarith [hq_rect.2.1])
  have hwb : p 1 = y_b → 0 ≤ w 1 := fun h => by
    dsimp only [w, d]
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr₀_pos.le) (by simp; linarith [hq_rect.2.2.1])
  have hwt : p 1 = y_t → w 1 ≤ 0 := fun h => by
    dsimp only [w, d]
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr₀_pos.le)
      (by simp; linarith [hq_rect.2.2.2])
  have hw_rReq : rReq w ≤ r₀ := by
    rcases hrReq_eq_zero_or_exists w with hz | ⟨i, hi, heq⟩
    · rw [hz]; exact hr₀_pos.le
    · rw [heq]
      have hnot : p + r₀ • w ∉ Metric.ball (c i) (ρ i) := by
        rw [← hq_eq]
        have := hq_K.2
        simp only [Set.mem_iUnion, not_exists] at this
        exact this i
      exact two_inner_le_of_not_mem_ball (Finset.mem_filter.mp hi).2.2 hw_norm hr₀_pos hnot
  obtain ⟨θ₀, θ_lo, θ_hi, hθ_lt, hθ₀_mem, hθ₀_vec, hθ_tan, hθ_ends⟩ :=
    angle_interval_of_rect hx hy hp_rect hw_norm hwl hwr hwb hwt
  let g : ℝ → ℝ := fun θ => rReq (angleVec θ)
  have hg_cont : Continuous g := hrReq_cont.comp continuous_angleVec
  have hgθ₀ : g θ₀ ≤ r₀ := by dsimp only [g]; rwa [hθ₀_vec]
  let R' : ℝ := (r₀ + ε) / 2
  have hr₀_lt_R' : r₀ < R' := by dsimp only [R']; linarith
  have hR'_lt_ε : R' < ε := by dsimp only [R']; linarith
  have hδ_lemma : ∀ θs : ℝ, ∀ δ_max : ℝ, 0 < δ_max → 0 < g θs → g θs < ε →
      (∃ δ > 0, δ < Real.pi / 2 ∧ δ < δ_max ∧
        (g (θs + δ) < g θs ∨ g (θs - δ) < g θs)) := by
    intro θs δ_max hδ_max hm_pos hm_lt
    rcases hrReq_eq_zero_or_exists (angleVec θs) with hz | ⟨i₀, hi₀, heq₀⟩
    · exact (hm_pos.ne' hz).elim
    have hdiff_lt : ∀ j ∈ Ip, c j ≠ c i₀ →
        2 * @inner ℝ PlanePt _ (angleVec θs) (c j - p) < g θs := fun j hj hne => by
      have hle := hrReq_ge (angleVec θs) j hj
      by_contra hnot
      have heq_j : 2 * @inner ℝ PlanePt _ (angleVec θs) (c j - p) = g θs :=
        le_antisymm hle (not_lt.mp hnot)
      have hinn0 : @inner ℝ PlanePt _ (angleVec θs) (c i₀ - c j) = 0 := by
        have h1 : @inner ℝ PlanePt _ (angleVec θs) (c i₀ - p) =
            @inner ℝ PlanePt _ (angleVec θs) (c j - p) := by linarith
        have hsub : c i₀ - c j = (c i₀ - p) - (c j - p) := by abel
        rw [hsub, inner_sub_right, h1, sub_self]
      have hortho := ortho_unit_eq_pm_rot90 (norm_angleVec θs) (sub_ne_zero.mpr hne.symm) hinn0
      have hmem_pair : angleVec θs ∈ pairOrthoDirs := by
        refine Finset.mem_biUnion.mpr ⟨(i₀, j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₀, hj⟩, hne.symm⟩, ?_⟩
        rcases hortho with h | h <;> simp [h]
      have hbad := hε_not_bad (Finset.mem_union_right _ hmem_pair) hi₀ (heq₀ ▸ hm_pos)
      linarith
    have hcont_inner : ∀ j : ι,
        Continuous fun θ => 2 * @inner ℝ PlanePt _ (angleVec θ) (c j - p) :=
      fun j => continuous_const.mul (continuous_angleVec.inner continuous_const)
    have hδ_fin : ∀ S : Finset ι, (∀ j ∈ S, j ∈ Ip → c j ≠ c i₀ →
        2 * @inner ℝ PlanePt _ (angleVec θs) (c j - p) < g θs) →
        ∃ δ > 0, ∀ j ∈ S, ∀ hj : j ∈ Ip, ∀ hne : c j ≠ c i₀, ∀ t, |t - θs| < δ →
          2 * @inner ℝ PlanePt _ (angleVec t) (c j - p) < g θs := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert j T hjT ih =>
        intro hS
        obtain ⟨δ₁, hδ₁, hT⟩ := ih fun k hk => hS k (Finset.mem_insert_of_mem hk)
        by_cases hcond : j ∈ Ip ∧ c j ≠ c i₀
        · obtain ⟨δ₂, hδ₂, hj_spec⟩ := Metric.continuousAt_iff.mp (hcont_inner j).continuousAt
            (g θs - 2 * @inner ℝ PlanePt _ (angleVec θs) (c j - p))
            (sub_pos.mpr (hS j (Finset.mem_insert_self j T) hcond.1 hcond.2))
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk hkI hkne t ht => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkT
          · have hdist := hj_spec (show dist t θs < δ₂ by
              rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _))
            rw [Real.dist_eq, abs_lt] at hdist
            linarith
          · exact hT k hkT hkI hkne t (lt_of_lt_of_le ht (min_le_left _ _))
        · refine ⟨δ₁, hδ₁, fun k hk hkI hkne t ht => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkT
          · exact (hcond ⟨hkI, hkne⟩).elim
          · exact hT k hkT hkI hkne t ht
    obtain ⟨δ₁, hδ₁, hIp⟩ := hδ_fin Ip fun j _ hj hne => hdiff_lt j hj hne
    let δ := min (δ₁ / 2) (min (Real.pi / 4) (δ_max / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hδ_pi2 : δ < Real.pi / 2 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [Real.pi_pos])
    have hδ_lt_max : δ < δ_max :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨δ, hδ_pos, hδ_pi2, hδ_lt_max, ?_⟩
    have hsum_vec := angleVec_add_add_sub θs δ
    have hsum_inn : @inner ℝ PlanePt _ (angleVec (θs + δ)) (c i₀ - p) +
        @inner ℝ PlanePt _ (angleVec (θs - δ)) (c i₀ - p) =
        2 * Real.cos δ * @inner ℝ PlanePt _ (angleVec θs) (c i₀ - p) := by
      rw [← inner_add_left, hsum_vec, inner_smul_left, starRingEnd_apply, star_trivial]
    have hcos_lt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hδ_pos.le, hδ_pi2.le.trans (by linarith [Real.pi_pos])⟩ hδ_pos
    have hi₀_pos : 0 < @inner ℝ PlanePt _ (angleVec θs) (c i₀ - p) := by linarith
    have hlt_both : 2 * @inner ℝ PlanePt _ (angleVec (θs + δ)) (c i₀ - p) +
        2 * @inner ℝ PlanePt _ (angleVec (θs - δ)) (c i₀ - p) < 2 * g θs := by
      nlinarith
    have hside : 2 * @inner ℝ PlanePt _ (angleVec (θs + δ)) (c i₀ - p) < g θs ∨
        2 * @inner ℝ PlanePt _ (angleVec (θs - δ)) (c i₀ - p) < g θs := by
      by_contra hnot
      push Not at hnot
      linarith
    have hbranch : ∀ t : ℝ, |t - θs| < δ₁ →
        2 * @inner ℝ PlanePt _ (angleVec t) (c i₀ - p) < g θs → g t < g θs := by
      intro t ht hlt_i₀
      rcases hrReq_eq_zero_or_exists (angleVec t) with hz | ⟨j, hj, heqj⟩
      · linarith
      · dsimp only [g]; rw [heqj]
        by_cases hcj : c j = c i₀
        · rwa [hcj]
        · exact hIp j hj hj hcj t ht
    rcases hside with hplus | hminus
    · left
      exact hbranch (θs + δ)
        (by rw [add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt_δ₁) hplus
    · right
      exact hbranch (θs - δ)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_δ₁) hminus
  have hθs_exists : ∃ θs : ℝ, g θs = 0 ∧
      (∀ t ∈ Set.uIcc θs θ₀, g t ≤ R' ∧
        (p 0 = x_l → 0 ≤ Real.cos t) ∧ (p 0 = x_r → Real.cos t ≤ 0) ∧
        (p 1 = y_b → 0 ≤ Real.sin t) ∧ (p 1 = y_t → Real.sin t ≤ 0)) := by
    let runBound : ∀ (lo hi : ℝ), lo < hi → θ₀ ∈ Set.Icc lo hi →
        (∀ t ∈ Set.Icc lo hi,
          (p 0 = x_l → 0 ≤ Real.cos t) ∧ (p 0 = x_r → Real.cos t ≤ 0) ∧
          (p 1 = y_b → 0 ≤ Real.sin t) ∧ (p 1 = y_t → Real.sin t ≤ 0)) →
        ((hi - lo = 2 * Real.pi ∧ ∀ t ∈ Set.Icc lo hi, g t ≤ R') ∨
          (R' < g lo ∧ R' < g hi) ∨
          (angleVec lo ∈ cardinalDirs ∧ angleVec hi ∈ cardinalDirs)) →
        ∃ θs : ℝ, g θs = 0 ∧
          (∀ t ∈ Set.uIcc θs θ₀, g t ≤ R' ∧
            (p 0 = x_l → 0 ≤ Real.cos t) ∧ (p 0 = x_r → Real.cos t ≤ 0) ∧
            (p 1 = y_b → 0 ≤ Real.sin t) ∧ (p 1 = y_t → Real.sin t ≤ 0)) := by
      intro lo hi hlt hθ₀_in htan_in hbd
      let Lset : Set ℝ := {x ∈ Set.Icc lo θ₀ | ∀ t ∈ Set.Icc x θ₀, g t ≤ R'}
      let Rset : Set ℝ := {x ∈ Set.Icc θ₀ hi | ∀ t ∈ Set.Icc θ₀ x, g t ≤ R'}
      have hθ₀_L : θ₀ ∈ Lset := ⟨⟨hθ₀_in.1, le_rfl⟩, fun t ht => by
        have : t = θ₀ := le_antisymm ht.2 ht.1; subst this; exact hgθ₀.trans hr₀_lt_R'.le⟩
      have hθ₀_R : θ₀ ∈ Rset := ⟨⟨le_rfl, hθ₀_in.2⟩, fun t ht => by
        have : t = θ₀ := le_antisymm ht.2 ht.1; subst this; exact hgθ₀.trans hr₀_lt_R'.le⟩
      have hL_ne : Lset.Nonempty := ⟨θ₀, hθ₀_L⟩
      have hR_ne : Rset.Nonempty := ⟨θ₀, hθ₀_R⟩
      let a : ℝ := sInf Lset
      let b : ℝ := sSup Rset
      have ha_ge : lo ≤ a := le_csInf hL_ne fun _ hx => hx.1.1
      have ha_le : a ≤ θ₀ := csInf_le ⟨lo, fun _ hx => hx.1.1⟩ hθ₀_L
      have hb_ge : θ₀ ≤ b := le_csSup ⟨hi, fun _ hx => hx.1.2⟩ hθ₀_R
      have hb_le : b ≤ hi := csSup_le hR_ne fun _ hx => hx.1.2
      have ha_mem : ∀ t ∈ Set.Icc a θ₀, g t ≤ R' := fun t ht => by
        by_cases hta : t = a
        · subst hta
          by_contra hgt
          push Not at hgt
          obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g a - R')
            (sub_pos.mpr hgt)
          obtain ⟨x, hxL, hxlt⟩ := exists_lt_of_csInf_lt hL_ne (by linarith : a < a + δ)
          have hxg : g x ≤ R' := hxL.2 x ⟨le_rfl, hxL.1.2⟩
          have hax : a ≤ x := csInf_le ⟨lo, fun _ hz => hz.1.1⟩ hxL
          have hdist := hδ_gt
            (show dist x a < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [Real.dist_eq, abs_lt] at hdist
          linarith
        · obtain ⟨x, hxL, hxlt⟩ := exists_lt_of_csInf_lt hL_ne (lt_of_le_of_ne ht.1 (Ne.symm hta))
          exact hxL.2 t ⟨hxlt.le, ht.2⟩
      have hb_mem : ∀ t ∈ Set.Icc θ₀ b, g t ≤ R' := fun t ht => by
        by_cases htb : t = b
        · subst htb
          by_contra hgt
          push Not at hgt
          obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g b - R')
            (sub_pos.mpr hgt)
          obtain ⟨x, hxR, hxlt⟩ := exists_lt_of_lt_csSup hR_ne (by linarith : b - δ < b)
          have hxg : g x ≤ R' := hxR.2 x ⟨hxR.1.1, le_rfl⟩
          have hbx : x ≤ b := le_csSup ⟨hi, fun _ hz => hz.1.2⟩ hxR
          have hdist := hδ_gt
            (show dist x b < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [Real.dist_eq, abs_lt] at hdist
          linarith
        · obtain ⟨x, hxR, hxlt⟩ := exists_lt_of_lt_csSup hR_ne (lt_of_le_of_ne ht.2 htb)
          exact hxR.2 t ⟨ht.1, hxlt.le⟩
      have hab_mem : ∀ t ∈ Set.Icc a b, g t ≤ R' := fun t ht => by
        rcases le_total t θ₀ with h1 | h2
        · exact ha_mem t ⟨ht.1, h1⟩
        · exact hb_mem t ⟨h2, ht.2⟩
      obtain ⟨θs, hθs_mem, hθs_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
        ⟨θ₀, ⟨ha_le, hb_ge⟩⟩ hg_cont.continuousOn
      have hθs_lt_R' : g θs < R' :=
        (hθs_min ⟨ha_le, hb_ge⟩ |>.trans hgθ₀).trans_lt hr₀_lt_R'
      have hm_lt : g θs < ε := hθs_lt_R'.trans hR'_lt_ε
      have ha_open : lo < a → a < θs := fun ha_strict => by
        by_contra hle
        have heq : θs = a := le_antisymm (not_lt.mp hle) hθs_mem.1
        obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := θs))
          (R' - g θs) (sub_pos.mpr hθs_lt_R')
        let x' := max lo (θs - δ / 2)
        have hx'L : x' ∈ Lset := by
          refine ⟨⟨le_max_left _ _, max_le hθ₀_in.1 (by linarith [heq, ha_le, hδ_pos])⟩,
            fun t ht => ?_⟩
          rcases le_total t θs with h1 | h2
          · have hx't : θs - δ / 2 ≤ t := (le_max_right lo (θs - δ / 2)).trans ht.1
            have hdist : dist t θs < δ := by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            have := hδ_spec hdist
            rw [Real.dist_eq, abs_lt] at this
            linarith
          · exact ha_mem t ⟨by linarith [heq], ht.2⟩
        have hle_x' : a ≤ x' := csInf_le ⟨lo, fun _ hz => hz.1.1⟩ hx'L
        have hx'_lt : x' < θs := max_lt (by linarith [heq, ha_strict]) (by linarith)
        linarith
      have hb_open : b < hi → θs < b := fun hb_strict => by
        by_contra hle
        have heq : θs = b := le_antisymm hθs_mem.2 (not_lt.mp hle)
        obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := θs))
          (R' - g θs) (sub_pos.mpr hθs_lt_R')
        let x' := min hi (θs + δ / 2)
        have hx'R : x' ∈ Rset := by
          refine ⟨⟨le_min hθ₀_in.2 (by linarith [heq, hb_ge, hδ_pos]), min_le_left _ _⟩,
            fun t ht => ?_⟩
          rcases le_total t θs with h1 | h2
          · exact hb_mem t ⟨ht.1, by linarith [heq]⟩
          · have htx' : t ≤ θs + δ / 2 := ht.2.trans (min_le_right hi (θs + δ / 2))
            have hdist : dist t θs < δ := by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            have := hδ_spec hdist
            rw [Real.dist_eq, abs_lt] at this
            linarith
        have hx'_le : x' ≤ b := le_csSup ⟨hi, fun _ hz => hz.1.2⟩ hx'R
        have hx'_gt : θs < x' := lt_min (by linarith [heq, hb_strict]) (by linarith)
        linarith
      have hθs_zero : g θs = 0 := by
        by_contra hne0
        have hm_pos : 0 < g θs := lt_of_le_of_ne (hrReq_nonneg (angleVec θs)) (Ne.symm hne0)
        rcases hrReq_eq_zero_or_exists (angleVec θs) with hz | ⟨i₀, hi₀, heq₀⟩
        · exact hm_pos.ne' hz
        have hnot_card : angleVec θs ∉ cardinalDirs := fun hmem => by
          have := hε_not_bad (Finset.mem_union_left _ hmem) hi₀ (heq₀ ▸ hm_pos)
          linarith
        have hinterior_contra : θs ≠ lo → θs ≠ hi → False := fun hne_lo hne_hi => by
          have ha_lt_θ : a < θs := by
            rcases eq_or_lt_of_le ha_ge with h_eq | ha_strict
            · exact lt_of_le_of_ne hθs_mem.1 (fun h => hne_lo (h_eq.trans h).symm)
            · exact ha_open ha_strict
          have hθ_lt_b : θs < b := by
            rcases eq_or_lt_of_le hb_le with h_eq | hb_strict
            · exact lt_of_le_of_ne hθs_mem.2 (fun h => hne_hi (h.trans h_eq))
            · exact hb_open hb_strict
          let δ_max := min (θs - a) (b - θs)
          have hδ_max_pos : 0 < δ_max := lt_min (sub_pos.mpr ha_lt_θ) (sub_pos.mpr hθ_lt_b)
          obtain ⟨δ, hδ_pos, _, hδ_lt_max, hdec⟩ :=
            hδ_lemma θs δ_max hδ_max_pos hm_pos hm_lt
          have hplus_mem : θs + δ ∈ Set.Icc a b :=
            ⟨by linarith [hθs_mem.1],
             by linarith [hδ_lt_max.trans_le (min_le_right (θs - a) (b - θs))]⟩
          have hminus_mem : θs - δ ∈ Set.Icc a b :=
            ⟨by linarith [hδ_lt_max.trans_le (min_le_left (θs - a) (b - θs))],
             by linarith [hθs_mem.2]⟩
          rcases hdec with hlt | hlt
          · exact absurd (hθs_min hplus_mem) (not_le.mpr hlt)
          · exact absurd (hθs_min hminus_mem) (not_le.mpr hlt)
        rcases hbd with ⟨hlen, h_all⟩ | ⟨hglo, hghi⟩ | ⟨hc_lo, hc_hi⟩
        · obtain ⟨δ, _, _, _, hdec⟩ := hδ_lemma θs 1 one_pos hm_pos hm_lt
          have ha_eq : a = lo := le_antisymm (csInf_le ⟨lo, fun _ hx => hx.1.1⟩
            ⟨⟨le_rfl, hθ₀_in.1⟩, fun t ht => h_all t ⟨ht.1, ht.2.trans hθ₀_in.2⟩⟩) ha_ge
          have hb_eq : b = hi := le_antisymm hb_le (le_csSup ⟨hi, fun _ hx => hx.1.2⟩
            ⟨⟨hθ₀_in.2, le_rfl⟩, fun t ht => h_all t ⟨hθ₀_in.1.trans ht.1, ht.2⟩⟩)
          have hmin_all : ∀ t : ℝ, g θs ≤ g t := fun t => by
            let k : ℤ := Int.floor ((t - lo) / (2 * Real.pi))
            have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
            have hk_le : (k : ℝ) ≤ (t - lo) / (2 * Real.pi) := Int.floor_le _
            have hlt_k1 : (t - lo) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
            let t' := t - (k : ℝ) * (2 * Real.pi)
            have ht'_in : t' ∈ Set.Icc lo hi := by
              have h1 : 0 ≤ (t - lo) - (k : ℝ) * (2 * Real.pi) := by
                have := mul_le_mul_of_nonneg_right hk_le h2pi.le
                rw [div_mul_cancel₀ _ h2pi.ne'] at this
                linarith
              have h2 : (t - lo) - (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
                have := mul_lt_mul_of_pos_right hlt_k1 h2pi
                rw [div_mul_cancel₀ _ h2pi.ne'] at this
                linarith
              exact ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩
            have hgt_eq : g t' = g t := by
              dsimp only [g, t', angleVec]
              have hcos : Real.cos (t - (k : ℝ) * (2 * Real.pi)) = Real.cos t := by
                simpa [sub_eq_add_neg, neg_mul] using Real.cos_sub_int_mul_two_pi t k
              have hsin : Real.sin (t - (k : ℝ) * (2 * Real.pi)) = Real.sin t := by
                simpa [sub_eq_add_neg, neg_mul] using Real.sin_sub_int_mul_two_pi t k
              congr 1; ext i; fin_cases i <;> simp [mkPlanePt, hcos, hsin]
            rw [← hgt_eq]
            exact hθs_min ⟨ha_eq ▸ ht'_in.1, hb_eq ▸ ht'_in.2⟩
          rcases hdec with hlt | hlt
          · exact absurd (hmin_all (θs + δ)) (not_le.mpr hlt)
          · exact absurd (hmin_all (θs - δ)) (not_le.mpr hlt)
        · exact hinterior_contra
            (fun h => absurd (h ▸ hglo) (not_lt.mpr hθs_lt_R'.le))
            (fun h => absurd (h ▸ hghi) (not_lt.mpr hθs_lt_R'.le))
        · exact hinterior_contra
            (fun h => hnot_card (h ▸ hc_lo))
            (fun h => hnot_card (h ▸ hc_hi))
      refine ⟨θs, hθs_zero, fun t ht => ?_⟩
      have ht_ab : t ∈ Set.Icc a b := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hθs_mem.1.trans h1, h2.trans hb_ge⟩
        · exact ⟨ha_le.trans h1, h2.trans hθs_mem.2⟩
      exact ⟨hab_mem t ht_ab, htan_in t ⟨ha_ge.trans ht_ab.1, ht_ab.2.trans hb_le⟩⟩
    rcases hθ_ends with ⟨hxl, hxr, hyb, hyt, hlo, hhi⟩ | ⟨hcard_lo, hcard_hi⟩
    · by_cases h_all : ∀ t ∈ Set.Icc θ_lo θ_hi, g t ≤ R'
      · exact runBound θ_lo θ_hi hθ_lt hθ₀_mem hθ_tan (Or.inl ⟨by linarith, h_all⟩)
      · push Not at h_all
        obtain ⟨tbad, htbad_in, htbad_gt⟩ := h_all
        let lo' := tbad - 2 * Real.pi
        let hi' := tbad + 2 * Real.pi
        have hlo'_lt : lo' < θ₀ := by
          have : θ_hi = θ₀ + Real.pi := hhi
          linarith [htbad_in.2, Real.pi_pos]
        have hlt_hi' : θ₀ < hi' := by
          have : θ_lo = θ₀ - Real.pi := hlo
          linarith [htbad_in.1, Real.pi_pos]
        have hg_lo' : R' < g lo' := by simpa [g, lo', angleVec_sub_two_pi] using htbad_gt
        have hg_hi' : R' < g hi' := by simpa [g, hi', angleVec_add_two_pi] using htbad_gt
        exact runBound lo' hi' (hlo'_lt.trans hlt_hi') ⟨hlo'_lt.le, hlt_hi'.le⟩
          (fun _ _ => ⟨fun h => (hxl h).elim, fun h => (hxr h).elim,
            fun h => (hyb h).elim, fun h => (hyt h).elim⟩)
          (Or.inr (Or.inl ⟨hg_lo', hg_hi'⟩))
    · exact runBound θ_lo θ_hi hθ_lt hθ₀_mem hθ_tan
        (Or.inr (Or.inr ⟨by rcases hcard_lo with h | h | h | h <;> simp [cardinalDirs, h],
          by rcases hcard_hi with h | h | h | h <;> simp [cardinalDirs, h]⟩))
  obtain ⟨θs, hθs_zero, hθs_path⟩ := hθs_exists
  change JoinedIn K p q
  have hp_mem_path : JoinedIn K (p + g θ₀ • angleVec θ₀) q := by
    let seg : ℝ → PlanePt := fun t => p + ((1 - t) * g θ₀ + t * r₀) • w
    have hseg_cont : Continuous seg :=
      continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const |>.add
        (continuous_id.mul continuous_const)).smul continuous_const)
    refine JoinedIn.ofLine hseg_cont.continuousOn (by simp [seg, hθ₀_vec, g])
      (by simp [seg, hq_eq]) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [seg]
    have ht1 : g θ₀ ≤ (1 - t) * g θ₀ + t * r₀ := by nlinarith [ht.1, ht.2, hgθ₀]
    have ht2 : (1 - t) * g θ₀ + t * r₀ ≤ r₀ := by nlinarith [ht.1, ht.2, hgθ₀]
    rw [← hθ₀_vec]
    exact hrReq_mem_K (norm_angleVec θ₀) ht1 (ht2.trans_lt hr₀_lt)
      (by simpa [hθ₀_vec] using hwl) (by simpa [hθ₀_vec] using hwr)
      (by simpa [hθ₀_vec] using hwb) (by simpa [hθ₀_vec] using hwt)
  have hp_arc : JoinedIn K p (p + g θ₀ • angleVec θ₀) := by
    let α : ℝ → PlanePt := fun t =>
      let θ := (1 - t) * θs + t * θ₀
      p + g θ • angleVec θ
    have hα_cont : Continuous α := by
      have hθ_cont : Continuous fun t : ℝ => (1 - t) * θs + t * θ₀ :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact continuous_const.add ((hg_cont.comp hθ_cont).smul (continuous_angleVec.comp hθ_cont))
    refine JoinedIn.ofLine hα_cont.continuousOn (by simp [α, hθs_zero]) (by simp [α]) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [α]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    let θ : ℝ := (1 - t) * θs + t * θ₀
    have hθ_uIcc : θ ∈ Set.uIcc θs θ₀ := by
      rcases le_total θs θ₀ with h | h
      · exact Set.mem_uIcc.mpr (Or.inl ⟨by
            have : θ - θs = t * (θ₀ - θs) := by dsimp [θ]; ring
            have := mul_nonneg ht0 (sub_nonneg.mpr h)
            linarith, by
            have : θ₀ - θ = (1 - t) * (θ₀ - θs) := by dsimp [θ]; ring
            have := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h)
            linarith⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨by
            have : θ - θ₀ = (1 - t) * (θs - θ₀) := by dsimp [θ]; ring
            have := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h)
            linarith, by
            have : θs - θ = t * (θs - θ₀) := by dsimp [θ]; ring
            have := mul_nonneg ht0 (sub_nonneg.mpr h)
            linarith⟩)
    obtain ⟨hg_le, htan1, htan2, htan3, htan4⟩ := hθs_path θ hθ_uIcc
    exact hrReq_mem_K (norm_angleVec θ) le_rfl (hg_le.trans_lt hR'_lt_ε)
      htan1 htan2 htan3 htan4
  exact hp_arc.trans hp_mem_path

end LocalPathAccessibility

end Papers.arxiv_1806_04742

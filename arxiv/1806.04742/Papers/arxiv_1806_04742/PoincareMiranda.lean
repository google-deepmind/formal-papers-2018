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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Grid.DiscreteBrouwer

/-!
# 2D Poincaré–Miranda Theorem and Rectangular Planar Crossing Obstruction

This module formalizes the 2D Poincaré–Miranda theorem (`poincare_miranda_2d`, proved from
`PaperLib.Combinatorics.Grid.exists_zero_of_odd_boundary_badCubes`) and the planar crossing
obstruction (`no_horizontal_curve_when_vertical_crossing`) used in the rectangular
barrier-coverage equivalence for `arXiv:1806.04742v1` (Section 3, `main.tex:233–235, 284–304`).
-/

public section

namespace Papers.arxiv_1806_04742

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev PlanePt : Type := EuclideanSpace ℝ (Fin 2)

/-- Closed axis-aligned rectangle `[x_l, x_r] × [y_b, y_t]` in `ℝ²`. -/
def Rect (x_l x_r y_b y_t : ℝ) : Set PlanePt :=
  {p : PlanePt | p 0 ∈ Set.Icc x_l x_r ∧ p 1 ∈ Set.Icc y_b y_t}

/-- Membership characterization for `Rect`. -/
theorem mem_rect_iff {x_l x_r y_b y_t : ℝ} {p : PlanePt} :
    p ∈ Rect x_l x_r y_b y_t ↔ x_l ≤ p 0 ∧ p 0 ≤ x_r ∧ y_b ≤ p 1 ∧ p 1 ≤ y_t := by
  simp only [Rect, Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

private def mkPlanePt (x y : ℝ) : PlanePt :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma mkPlanePt_zero (x y : ℝ) : (mkPlanePt x y) 0 = x := by simp [mkPlanePt]

@[simp]
private lemma mkPlanePt_one (x y : ℝ) : (mkPlanePt x y) 1 = y := by simp [mkPlanePt]

private lemma planePt_eq_mkPlanePt (p : PlanePt) : p = mkPlanePt (p 0) (p 1) := by
  ext i; fin_cases i <;> simp [mkPlanePt]

private lemma continuous_planePt_coord (i : Fin 2) : Continuous (fun p : PlanePt => p i) :=
  PiLp.continuous_apply 2 (fun _ => ℝ) i

private lemma continuous_mkPlanePt : Continuous (fun z : ℝ × ℝ => mkPlanePt z.1 z.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma isClosed_rect (x_l x_r y_b y_t : ℝ) : IsClosed (Rect x_l x_r y_b y_t) :=
  (isClosed_Icc.preimage (continuous_planePt_coord 0)).inter
    (isClosed_Icc.preimage (continuous_planePt_coord 1))

private lemma isCompact_rect (x_l x_r y_b y_t : ℝ) : IsCompact (Rect x_l x_r y_b y_t) := by
  have heq : Rect x_l x_r y_b y_t =
      (fun z : ℝ × ℝ => mkPlanePt z.1 z.2) '' (Set.Icc x_l x_r ×ˢ Set.Icc y_b y_t) := by
    ext p
    simp only [Set.mem_image, Set.mem_prod, mem_rect_iff]
    constructor
    · intro hp
      refine ⟨(p 0, p 1), ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩, (planePt_eq_mkPlanePt p).symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simp [hx.1, hx.2, hy.1, hy.2]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_mkPlanePt

private lemma dist_planePt_eq (p q : PlanePt) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp [sq_abs]

private lemma norm_planePt_sq (p : PlanePt) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_planePt_eq (u v : PlanePt) :
    @inner ℝ PlanePt _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [inner, mul_comm]

section PoincareMiranda

open Combinatorics.Grid
open PaperLib.Combinatorics.Grid

private lemma isLInfClose_pm_stdBasis (u v : Fin 2 → ℤ)
    (hu : u = stdBasisVec 2 0 ∨ u = -stdBasisVec 2 0 ∨
      u = stdBasisVec 2 1 ∨ u = -stdBasisVec 2 1)
    (hv : v = stdBasisVec 2 0 ∨ v = -stdBasisVec 2 0 ∨
      v = stdBasisVec 2 1 ∨ v = -stdBasisVec 2 1)
    (hne : u ≠ -v) : IsLInfClose u v := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact (hne (by decide)).elim
    | (intro j; fin_cases j <;> decide)

private lemma pm_stdBasis_ne_zero (u : Fin 2 → ℤ)
    (hu : u = stdBasisVec 2 0 ∨ u = -stdBasisVec 2 0 ∨
      u = stdBasisVec 2 1 ∨ u = -stdBasisVec 2 1) : u ≠ 0 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

private lemma pm_stdBasis_isDirectionVector (u : Fin 2 → ℤ)
    (hu : u = stdBasisVec 2 0 ∨ u = -stdBasisVec 2 0 ∨
      u = stdBasisVec 2 1 ∨ u = -stdBasisVec 2 1) : IsDirectionVector u := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact isDirectionVector_stdBasisVec 0
  · exact isDirectionVector_neg_stdBasisVec 0
  · exact isDirectionVector_stdBasisVec 1
  · exact isDirectionVector_neg_stdBasisVec 1

/-- **2D Poincaré–Miranda Theorem**: any continuous map `F : [0, 1]² → ℝ²` that pushes the
left/right sides in opposite horizontal directions (`F(0, y).1 ≤ 0 ≤ F(1, y).1`) and the
bottom/top sides in opposite vertical directions (`F(x, 0).2 ≤ 0 ≤ F(x, 1).2`) has a zero in
`[0, 1]²`. Proved directly from `PaperLib.Combinatorics.Grid.exists_zero_of_odd_boundary_badCubes`.
-/
theorem poincare_miranda_2d (F : ℝ × ℝ → ℝ × ℝ)
    (hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hx0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, (F (0, y)).1 ≤ 0)
    (hx1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (F (1, y)).1)
    (hy0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (F (x, 0)).2 ≤ 0)
    (hy1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (F (x, 1)).2) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F p = (0, 0) := by
  classical
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  by_contra hno
  push Not at hno
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  let normInf : ℝ × ℝ → ℝ := fun z => max |(F z).1| |(F z).2|
  have hnorm_cont : ContinuousOn normInf S :=
    (Continuous.max continuous_fst.abs continuous_snd.abs).comp_continuousOn hcont
  obtain ⟨pMin, hpMin, hmin⟩ := hS_comp.exists_isMinOn hS_ne hnorm_cont
  let δ : ℝ := normInf pMin
  have hδ_pos : 0 < δ := by
    have hne0 := hno pMin hpMin
    dsimp only [δ, normInf]
    by_contra hle
    push Not at hle
    have h1 : (F pMin).1 = 0 := abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle)
    have h2 : (F pMin).2 = 0 := abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle)
    exact hne0 (Prod.ext h1 h2)
  have huc : UniformContinuousOn F S := hS_comp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη_spec⟩ := huc δ hδ_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / η)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 1 / η := one_div_pos.mpr hη_pos
    linarith
  have hN_inv : (1 : ℝ) / (N : ℝ) < η := by
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    exact (div_lt_iff₀ hNR).mpr (by
      have := mul_lt_mul_of_pos_right hN_gt hη_pos
      rw [div_mul_cancel₀ _ hη_pos.ne'] at this
      linarith)
  let e0 : Fin 2 → ℤ := stdBasisVec 2 0
  let e1 : Fin 2 → ℤ := stdBasisVec 2 1
  let sample : (Fin 2 → ℤ) → ℝ × ℝ := fun x => ((x 0 : ℝ) / (N : ℝ), (x 1 : ℝ) / (N : ℝ))
  let g : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun x =>
    if x 1 = -1 then -e1
    else if x 1 = (N : ℤ) + 1 then e1
    else if x 0 = -1 then -e0
    else if x 0 = (N : ℤ) + 1 then e0
    else
      let p := sample x
      if (F p).1 ≤ -δ then -e0
      else if δ ≤ (F p).1 then e0
      else if (F p).2 ≤ -δ then -e1
      else e1
  have hg_mem : ∀ x, g x = e0 ∨ g x = -e0 ∨ g x = e1 ∨ g x = -e1 := fun x => by
    dsimp only [g]; split_ifs <;> simp
  have hsample_mem : ∀ {x : Fin 2 → ℤ},
      0 ≤ x 0 → x 0 ≤ (N : ℤ) → 0 ≤ x 1 → x 1 ≤ (N : ℤ) → sample x ∈ S := by
    intro x hx0_lo hx0_hi hx1_lo hx1_hi
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have ha0 : (0 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hx0_lo
    have ha1 : (x 0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx0_hi
    have hb0 : (0 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hx1_lo
    have hb1 : (x 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx1_hi
    exact ⟨⟨div_nonneg ha0 hNR.le, (div_le_one hNR).mpr ha1⟩,
      ⟨div_nonneg hb0 hNR.le, (div_le_one hNR).mpr hb1⟩⟩
  have hnorm_ge : ∀ x, 0 ≤ x 0 → x 0 ≤ (N : ℤ) → 0 ≤ x 1 → x 1 ≤ (N : ℤ) →
      δ ≤ normInf (sample x) := fun x h1 h2 h3 h4 => hmin (hsample_mem h1 h2 h3 h4)
  let C : GridCube 2 := ⟨fun _ => -1, fun _ => (N : ℤ) + 1⟩
  have hside : ∀ j : Fin 2, C.low j < C.high j := fun j => by
    dsimp only [C]; omega
  have hclose_sample : ∀ {x y : Fin 2 → ℤ},
      0 ≤ x 0 → x 0 ≤ (N : ℤ) → 0 ≤ x 1 → x 1 ≤ (N : ℤ) →
      0 ≤ y 0 → y 0 ≤ (N : ℤ) → 0 ≤ y 1 → y 1 ≤ (N : ℤ) →
      IsLInfClose x y → dist (F (sample x)) (F (sample y)) < δ := by
    intro x y hx0l hx0h hx1l hx1h hy0l hy0h hy1l hy1h hcl
    refine hη_spec (sample x) (hsample_mem hx0l hx0h hx1l hx1h)
      (sample y) (hsample_mem hy0l hy0h hy1l hy1h) ?_
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have h0 : |((x 0 : ℝ) - (y 0 : ℝ))| ≤ 1 := by exact_mod_cast (hcl 0)
    have h1 : |((x 1 : ℝ) - (y 1 : ℝ))| ≤ 1 := by exact_mod_cast (hcl 1)
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNR]
      exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hNR).mpr h0) hN_inv
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNR]
      exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hNR).mpr h1) hN_inv
  have hdp : IsDirectionPreservingOn (C.points : Set (Fin 2 → ℤ)) g := by
    refine ⟨fun x _ => pm_stdBasis_isDirectionVector (g x) (hg_mem x), ?_⟩
    intro x hx y hy hcl
    refine isLInfClose_pm_stdBasis (g x) (g y) (hg_mem x) (hg_mem y) ?_
    rw [Finset.mem_coe, GridCube.mem_points] at hx hy
    obtain ⟨hx0l, hx0h⟩ := hx 0
    obtain ⟨hx1l, hx1h⟩ := hx 1
    obtain ⟨hy0l, hy0h⟩ := hy 0
    obtain ⟨hy1l, hy1h⟩ := hy 1
    dsimp only [C] at hx0l hx0h hx1l hx1h hy0l hy0h hy1l hy1h
    have hdx : |x 0 - y 0| ≤ 1 := hcl 0
    have hdy : |x 1 - y 1| ≤ 1 := hcl 1
    have hpair_e0 : ∀ u v : Fin 2 → ℤ,
        -1 ≤ u 0 → u 0 ≤ (N : ℤ) + 1 → -1 ≤ u 1 → u 1 ≤ (N : ℤ) + 1 →
        -1 ≤ v 0 → v 0 ≤ (N : ℤ) + 1 → -1 ≤ v 1 → v 1 ≤ (N : ℤ) + 1 →
        |u 0 - v 0| ≤ 1 → |u 1 - v 1| ≤ 1 → g u = -e0 → g v = e0 → False := by
      intro u v hu0l hu0h hu1l hu1h hv0l hv0h hv1l hv1h hdu0 hdu1 hgu hgv
      obtain ⟨hdu0l, hdu0r⟩ := abs_le.mp hdu0
      obtain ⟨hdu1l, hdu1r⟩ := abs_le.mp hdu1
      have hu1_in : 0 ≤ u 1 ∧ u 1 ≤ (N : ℤ) := by
        by_contra hnot
        have : u 1 = -1 ∨ u 1 = (N : ℤ) + 1 := by omega
        rcases this with h | h
        · simp only [g, h, ↓reduceIte] at hgu
          exact absurd hgu (by dsimp [e0, e1]; decide)
        · simp only [g, h, show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgu
          exact absurd hgu (by dsimp [e0, e1]; decide)
      have hv1_in : 0 ≤ v 1 ∧ v 1 ≤ (N : ℤ) := by
        by_contra hnot
        have : v 1 = -1 ∨ v 1 = (N : ℤ) + 1 := by omega
        rcases this with h | h
        · simp only [g, h, ↓reduceIte] at hgv
          exact absurd hgv (by dsimp [e0, e1]; decide)
        · simp only [g, h, show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgv
          exact absurd hgv (by dsimp [e0, e1]; decide)
      have hu0_ne_top : u 0 ≠ (N : ℤ) + 1 := by
        intro h
        simp only [g, show u 1 ≠ -1 by omega, show u 1 ≠ (N : ℤ) + 1 by omega,
          h, show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgu
        exact absurd hgu (by dsimp [e0]; decide)
      have hv0_ne_bot : v 0 ≠ -1 := by
        intro h
        simp only [g, show v 1 ≠ -1 by omega, show v 1 ≠ (N : ℤ) + 1 by omega,
          h, ↓reduceIte] at hgv
        exact absurd hgv (by dsimp [e0]; decide)
      have hu_ge0 : 0 ≤ u 0 → (F (sample u)).1 ≤ -δ := by
        intro h0
        simp only [g, show u 1 ≠ -1 by omega, show u 1 ≠ (N : ℤ) + 1 by omega,
          show u 0 ≠ -1 by omega, hu0_ne_top, ↓reduceIte] at hgu
        split_ifs at hgu with ha hb hc
        · exact ha
        · exact absurd hgu (by dsimp [e0]; decide)
        · exact absurd hgu (by dsimp [e0, e1]; decide)
        · exact absurd hgu (by dsimp [e0, e1]; decide)
      have hv_leN : v 0 ≤ (N : ℤ) → δ ≤ (F (sample v)).1 := by
        intro hN
        simp only [g, show v 1 ≠ -1 by omega, show v 1 ≠ (N : ℤ) + 1 by omega,
          hv0_ne_bot, show v 0 ≠ (N : ℤ) + 1 by omega, ↓reduceIte] at hgv
        split_ifs at hgv with ha hb hc
        · exact absurd hgv (by dsimp [e0]; decide)
        · exact hb
        · exact absurd hgv (by dsimp [e0, e1]; decide)
        · exact absurd hgv (by dsimp [e0, e1]; decide)
      by_cases hu0m : u 0 = -1
      · have hv0_0 : v 0 = 0 := by omega
        have hv_samp := hsample_mem (by omega) (by omega) hv1_in.1 hv1_in.2
        have hF0 := hx0 ((v 1 : ℝ) / (N : ℝ)) hv_samp.2
        have hv_bnd := hv_leN (by omega)
        have hsv0 : sample v = (0, (v 1 : ℝ) / (N : ℝ)) := by simp [sample, hv0_0]
        rw [hsv0] at hv_bnd
        linarith
      · by_cases hv0p : v 0 = (N : ℤ) + 1
        · have hu0_N : u 0 = (N : ℤ) := by omega
          have hu_samp := hsample_mem (by omega) (by omega) hu1_in.1 hu1_in.2
          have hF1 := hx1 ((u 1 : ℝ) / (N : ℝ)) hu_samp.2
          have hu_bnd := hu_ge0 (by omega)
          have hsu1 : sample u = (1, (u 1 : ℝ) / (N : ℝ)) := by
            have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            simp [sample, hu0_N, div_self hNR]
          rw [hsu1] at hu_bnd
          linarith
        · have hdist := hclose_sample (by omega) (by omega) hu1_in.1 hu1_in.2
            (by omega) (by omega) hv1_in.1 hv1_in.2
            (fun j => by fin_cases j <;> dsimp <;> omega)
          have hu_bnd := hu_ge0 (by omega)
          have hv_bnd := hv_leN (by omega)
          rw [Prod.dist_eq, max_lt_iff] at hdist
          have h1 : |(F (sample u)).1 - (F (sample v)).1| < δ := by
            simpa [Real.dist_eq] using hdist.1
          have h2 : 2 * δ ≤ |(F (sample u)).1 - (F (sample v)).1| := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          linarith
    have hpair_e1 : ∀ u v : Fin 2 → ℤ,
        -1 ≤ u 0 → u 0 ≤ (N : ℤ) + 1 → -1 ≤ u 1 → u 1 ≤ (N : ℤ) + 1 →
        -1 ≤ v 0 → v 0 ≤ (N : ℤ) + 1 → -1 ≤ v 1 → v 1 ≤ (N : ℤ) + 1 →
        |u 0 - v 0| ≤ 1 → |u 1 - v 1| ≤ 1 → g u = -e1 → g v = e1 → False := by
      intro u v hu0l hu0h hu1l hu1h hv0l hv0h hv1l hv1h hdu0 hdu1 hgu hgv
      obtain ⟨hdu0l, hdu0r⟩ := abs_le.mp hdu0
      obtain ⟨hdu1l, hdu1r⟩ := abs_le.mp hdu1
      have hu1_ne_top : u 1 ≠ (N : ℤ) + 1 := by
        intro h
        simp only [g, h, show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgu
        exact absurd hgu (by dsimp [e1]; decide)
      have hv1_ne_bot : v 1 ≠ -1 := by
        intro h
        simp only [g, h, ↓reduceIte] at hgv
        exact absurd hgv (by dsimp [e1]; decide)
      by_cases hu1m : u 1 = -1
      · have hv1_0 : v 1 = 0 := by omega
        have hv0_in : 0 ≤ v 0 ∧ v 0 ≤ (N : ℤ) := by
          by_contra hnot
          have : v 0 = -1 ∨ v 0 = (N : ℤ) + 1 := by omega
          rcases this with h | h
          · simp only [g, hv1_0, show (0 : ℤ) ≠ -1 by omega,
              show (0 : ℤ) ≠ (N : ℤ) + 1 by omega, h, ↓reduceIte] at hgv
            exact absurd hgv (by dsimp [e0, e1]; decide)
          · simp only [g, hv1_0, show (0 : ℤ) ≠ -1 by omega,
              show (0 : ℤ) ≠ (N : ℤ) + 1 by omega, h,
              show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgv
            exact absurd hgv (by dsimp [e0, e1]; decide)
        have hv_bnd : δ ≤ (F (sample v)).2 := by
          simp only [g, show v 1 ≠ -1 by omega, show v 1 ≠ (N : ℤ) + 1 by omega,
            show v 0 ≠ -1 by omega, show v 0 ≠ (N : ℤ) + 1 by omega, ↓reduceIte] at hgv
          split_ifs at hgv with ha hb hc
          · exact absurd hgv (by dsimp [e0, e1]; decide)
          · exact absurd hgv (by dsimp [e0, e1]; decide)
          · exact absurd hgv (by dsimp [e1]; decide)
          · have hge := hnorm_ge v hv0_in.1 hv0_in.2 (by omega) (by omega)
            dsimp only [normInf] at hge
            have hnot_fst : |(F (sample v)).1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
            have h2ge : δ ≤ |(F (sample v)).2| := by
              rcases le_max_iff.mp hge with h | h
              · linarith
              · exact h
            rcases abs_cases (F (sample v)).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have hv_samp := hsample_mem hv0_in.1 hv0_in.2 (by omega) (by omega)
        have hF0 := hy0 ((v 0 : ℝ) / (N : ℝ)) hv_samp.1
        have hsv0 : sample v = ((v 0 : ℝ) / (N : ℝ), 0) := by simp [sample, hv1_0]
        rw [hsv0] at hv_bnd
        linarith
      · by_cases hv1p : v 1 = (N : ℤ) + 1
        · have hu1_N : u 1 = (N : ℤ) := by omega
          have hu0_in : 0 ≤ u 0 ∧ u 0 ≤ (N : ℤ) := by
            by_contra hnot
            have : u 0 = -1 ∨ u 0 = (N : ℤ) + 1 := by omega
            rcases this with h | h
            · simp only [g, hu1_N, show (N : ℤ) ≠ -1 by omega,
                show (N : ℤ) ≠ (N : ℤ) + 1 by omega, h, ↓reduceIte] at hgu
              exact absurd hgu (by dsimp [e0, e1]; decide)
            · simp only [g, hu1_N, show (N : ℤ) ≠ -1 by omega,
                show (N : ℤ) ≠ (N : ℤ) + 1 by omega, h,
                show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgu
              exact absurd hgu (by dsimp [e0, e1]; decide)
          have hu_bnd : (F (sample u)).2 ≤ -δ := by
            simp only [g, show u 1 ≠ -1 by omega, show u 1 ≠ (N : ℤ) + 1 by omega,
              show u 0 ≠ -1 by omega, show u 0 ≠ (N : ℤ) + 1 by omega, ↓reduceIte] at hgu
            split_ifs at hgu with ha hb hc
            · exact absurd hgu (by dsimp [e0, e1]; decide)
            · exact absurd hgu (by dsimp [e0, e1]; decide)
            · exact hc
            · exact absurd hgu (by dsimp [e1]; decide)
          have hu_samp := hsample_mem hu0_in.1 hu0_in.2 (by omega) (by omega)
          have hF1 := hy1 ((u 0 : ℝ) / (N : ℝ)) hu_samp.1
          have hsu1 : sample u = ((u 0 : ℝ) / (N : ℝ), 1) := by
            have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            simp [sample, hu1_N, div_self hNR]
          rw [hsu1] at hu_bnd
          linarith
        · have hu0_in : 0 ≤ u 0 ∧ u 0 ≤ (N : ℤ) := by
            by_contra hnot
            have : u 0 = -1 ∨ u 0 = (N : ℤ) + 1 := by omega
            rcases this with h | h
            · simp only [g, hu1m, hu1_ne_top, h, ↓reduceIte] at hgu
              exact absurd hgu (by dsimp [e0, e1]; decide)
            · simp only [g, hu1m, hu1_ne_top, h,
                show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgu
              exact absurd hgu (by dsimp [e0, e1]; decide)
          have hv0_in : 0 ≤ v 0 ∧ v 0 ≤ (N : ℤ) := by
            by_contra hnot
            have : v 0 = -1 ∨ v 0 = (N : ℤ) + 1 := by omega
            rcases this with h | h
            · simp only [g, hv1_ne_bot, hv1p, h, ↓reduceIte] at hgv
              exact absurd hgv (by dsimp [e0, e1]; decide)
            · simp only [g, hv1_ne_bot, hv1p, h,
                show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hgv
              exact absurd hgv (by dsimp [e0, e1]; decide)
          have hu_bnd : (F (sample u)).2 ≤ -δ := by
            simp only [g, hu1m, hu1_ne_top,
              show u 0 ≠ -1 by omega, show u 0 ≠ (N : ℤ) + 1 by omega, ↓reduceIte] at hgu
            split_ifs at hgu with ha hb hc
            · exact absurd hgu (by dsimp [e0, e1]; decide)
            · exact absurd hgu (by dsimp [e0, e1]; decide)
            · exact hc
            · exact absurd hgu (by dsimp [e1]; decide)
          have hv_bnd : δ ≤ (F (sample v)).2 := by
            simp only [g, hv1_ne_bot, hv1p,
              show v 0 ≠ -1 by omega, show v 0 ≠ (N : ℤ) + 1 by omega, ↓reduceIte] at hgv
            split_ifs at hgv with ha hb hc
            · exact absurd hgv (by dsimp [e0, e1]; decide)
            · exact absurd hgv (by dsimp [e0, e1]; decide)
            · exact absurd hgv (by dsimp [e1]; decide)
            · have hge := hnorm_ge v hv0_in.1 hv0_in.2 (by omega) (by omega)
              dsimp only [normInf] at hge
              have hnot_fst : |(F (sample v)).1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
              have h2ge : δ ≤ |(F (sample v)).2| := by
                rcases le_max_iff.mp hge with h | h
                · linarith
                · exact h
              rcases abs_cases (F (sample v)).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
          have hdist := hclose_sample hu0_in.1 hu0_in.2 (by omega) (by omega)
            hv0_in.1 hv0_in.2 (by omega) (by omega)
            (fun j => by fin_cases j <;> dsimp <;> omega)
          rw [Prod.dist_eq, max_lt_iff] at hdist
          have h2 : |(F (sample u)).2 - (F (sample v)).2| < δ := by
            simpa [Real.dist_eq] using hdist.2
          have h3 : 2 * δ ≤ |(F (sample u)).2 - (F (sample v)).2| := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          linarith
    intro heq
    rcases hg_mem x with hgx | hgx | hgx | hgx
    · have hgy : g y = -e0 := by rw [← neg_neg (g y), ← heq, hgx]
      exact hpair_e0 y x hy0l hy0h hy1l hy1h hx0l hx0h hx1l hx1h
        (by simpa [abs_sub_comm] using hdx) (by simpa [abs_sub_comm] using hdy) hgy hgx
    · have hgy : g y = e0 := by
        have := congrArg Neg.neg heq
        simpa [hgx] using this.symm
      exact hpair_e0 x y hx0l hx0h hx1l hx1h hy0l hy0h hy1l hy1h hdx hdy hgx hgy
    · have hgy : g y = -e1 := by rw [← neg_neg (g y), ← heq, hgx]
      exact hpair_e1 y x hy0l hy0h hy1l hy1h hx0l hx0h hx1l hx1h
        (by simpa [abs_sub_comm] using hdx) (by simpa [abs_sub_comm] using hdy) hgy hgx
    · have hgy : g y = e1 := by
        have := congrArg Neg.neg heq
        simpa [hgx] using this.symm
      exact hpair_e1 x y hx0l hx0h hx1l hx1h hy0l hy0h hy1l hy1h hdx hdy hgx hgy
  let F₀ : UnitCube 2 := ⟨fun j => if j = 0 then (N : ℤ) + 1 else (N : ℤ), {1}⟩
  have hF₀_mem : F₀ ∈ C.boundaryFacets := by
    rw [GridCube.mem_boundaryFacets_iff hside]
    refine ⟨0, Finset.ext fun k => by
        simp only [F₀, Fin.isValue, Finset.mem_singleton, Finset.mem_erase, ne_eq,
          Finset.mem_univ, and_true]
        fin_cases k <;> decide,
      Or.inr rfl, fun k hk => ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · change -1 ≤ (N : ℤ) ∧ (N : ℤ) ≤ (N : ℤ) + 1 - 1; omega
  have hF₀_bad : IsBadCube g 1 F₀ := by
    rw [isBadCube_succ_iff]
    let p₀ : Fin 2 → ℤ := fun j => if j = 0 then (N : ℤ) + 1 else (N : ℤ)
    let p₁ : Fin 2 → ℤ := fun j => if j = 0 then (N : ℤ) + 1 else (N : ℤ) + 1
    have hp₀_eq : F₀.base = p₀ := rfl
    have hp₁_eq : Function.update F₀.base 1 (F₀.base 1 + 1) = p₁ := by
      ext j; fin_cases j <;> simp [F₀, p₁]
    have hgp₀ : g p₀ = e0 := by
      simp [g, p₀, show (N : ℤ) ≠ -1 by omega, show (N : ℤ) ≠ (N : ℤ) + 1 by omega,
        show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega]
    have hgp₁ : g p₁ = e1 := by
      simp [g, p₁, show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega]
    have hverts : F₀.vertices = {p₀, p₁} := by
      ext v
      simp only [UnitCube.mem_vertices, Fin.forall_fin_two, F₀, Finset.mem_singleton,
        Finset.mem_insert, show (0 : Fin 2) ≠ 1 from by decide,
        show (1 : Fin 2) = 0 ↔ False from by decide, ↓reduceIte]
      constructor
      · intro ⟨h0, h1⟩
        rcases h1 with h1 | h1
        · left; ext j; fin_cases j <;> simp [p₀, h0, h1]
        · right; ext j; fin_cases j <;> simp [p₁, h0, h1]
      · rintro (rfl | rfl)
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr rfl⟩
    have himg : F₀.vertices.image g = firstBasisVecs 2 2 := by
      rw [hverts, Finset.image_insert, Finset.image_singleton, hgp₀, hgp₁]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_firstBasisVecs]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
      · rintro ⟨k, _, rfl⟩
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hfac : F₀.facets.filter (IsBadCube g 0) = {F₀.facet 1 false} := by
      ext G
      simp only [Finset.mem_filter, UnitCube.mem_facets, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, hG⟩, hbad⟩
        have hj1 : j = 1 := by simpa [F₀] using hj
        subst hj1
        rcases hG with rfl | rfl
        · rfl
        · exfalso
          rw [isBadCube_zero_iff] at hbad
          have hbase_eq : (F₀.facet 1 true).base = p₁ := hp₁_eq
          obtain ⟨_, _, hbase_g⟩ := hbad
          change g (F₀.facet 1 true).base = e0 at hbase_g
          rw [hbase_eq, hgp₁] at hbase_g
          exact absurd hbase_g (by dsimp [e0, e1]; decide)
      · rintro rfl
        refine ⟨⟨1, by simp [F₀], Or.inl rfl⟩, ?_⟩
        rw [isBadCube_zero_iff]
        refine ⟨by simp [F₀], by decide, ?_⟩
        change g (Function.update F₀.base 1 (F₀.base 1)) = e0
        simpa [show Function.update F₀.base 1 (F₀.base 1) = p₀ from by
          ext j; fin_cases j <;> simp [F₀, p₀]] using hgp₀
    refine ⟨by decide, by simp [F₀], himg, ?_⟩
    rw [hfac, Finset.card_singleton]
    exact odd_one
  have hfilter_eq : C.boundaryFacets.filter (IsBadCube g 1) = {F₀} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hbad⟩
      rw [GridCube.mem_boundaryFacets_iff hside] at hmem
      obtain ⟨j, hj_dirs, hj_base, hj_other⟩ := hmem
      have himg := hbad.vertices_image_eq_of_succ
      have he0_mem : e0 ∈ F.vertices.image g := by
        rw [himg]; simp [e0]
      have he1_mem : e1 ∈ F.vertices.image g := by
        rw [himg]; simp [e1]
      obtain ⟨v0, hv0_mem, hv0_g⟩ := Finset.mem_image.mp he0_mem
      obtain ⟨v1, hv1_mem, hv1_g⟩ := Finset.mem_image.mp he1_mem
      fin_cases j
      · have hother := hj_other 1 (by decide)
        dsimp only [C] at hj_base hother
        have h0not : (0 : Fin 2) ∉ F.dirs := by rw [hj_dirs]; decide
        have hv0_0 : v0 0 = F.base 0 := by
          have := (UnitCube.mem_vertices.mp hv0_mem) 0
          split_ifs at this
          exact this
        have hv1_0 : v1 0 = F.base 0 := by
          have := (UnitCube.mem_vertices.mp hv1_mem) 0
          split_ifs at this
          exact this
        rcases hj_base with hbot | htop
        · exfalso
          have h0 : v0 0 = -1 := hv0_0.trans hbot
          dsimp only [g] at hv0_g
          split_ifs at hv0_g
          all_goals exact absurd hv0_g (by dsimp [e0, e1]; decide)
        · have hv1_1_gt : v1 1 = (N : ℤ) + 1 := by
            by_contra hne
            have h1_not_m1 : v1 1 ≠ -1 := by
              intro hm1
              simp only [g, hm1, ↓reduceIte] at hv1_g
              exact absurd hv1_g (by dsimp [e1]; decide)
            have h1_0 : v1 0 = (N : ℤ) + 1 := hv1_0.trans htop
            simp only [g, h1_not_m1, hne, h1_0,
              show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hv1_g
            exact absurd hv1_g (by dsimp [e0, e1]; decide)
          have h1in : (1 : Fin 2) ∈ F.dirs := by rw [hj_dirs]; decide
          have hv1_mem' := (UnitCube.mem_vertices.mp hv1_mem) 1
          split_ifs at hv1_mem'
          have hbase1 : F.base 1 = (N : ℤ) := by omega
          refine UnitCube.ext (funext fun k => ?_) ?_
          · fin_cases k
            · exact htop
            · exact hbase1
          · exact hj_dirs.trans (Finset.ext fun k => by
              simp only [F₀, Fin.isValue, Finset.mem_erase, ne_eq, Finset.mem_univ,
                and_true, Finset.mem_singleton]
              fin_cases k <;> decide)
      · have hother := hj_other 0 (by decide)
        dsimp only [C] at hj_base hother
        have h1not : (1 : Fin 2) ∉ F.dirs := by rw [hj_dirs]; decide
        have hv0_1 : v0 1 = F.base 1 := by
          have := (UnitCube.mem_vertices.mp hv0_mem) 1
          split_ifs at this
          exact this
        exfalso
        rcases hj_base with hbot | htop
        · have h1 : v0 1 = -1 := hv0_1.trans hbot
          simp only [g, h1, ↓reduceIte] at hv0_g
          exact absurd hv0_g (by dsimp [e0, e1]; decide)
        · have h1 : v0 1 = (N : ℤ) + 1 := hv0_1.trans htop
          simp only [g, h1, show ((N : ℤ) + 1 : ℤ) ≠ -1 by omega, ↓reduceIte] at hv0_g
          exact absurd hv0_g (by dsimp [e0, e1]; decide)
    · rintro rfl
      exact ⟨hF₀_mem, hF₀_bad⟩
  have hodd : Odd (C.boundaryFacets.filter (IsBadCube g (2 - 1))).card := by
    change Odd (C.boundaryFacets.filter (IsBadCube g 1)).card
    rw [hfilter_eq, Finset.card_singleton]
    exact odd_one
  obtain ⟨x, _, hx0_eq⟩ := exists_zero_of_odd_boundary_badCubes hside hdp hodd
  exact pm_stdBasis_ne_zero (g x) (hg_mem x) hx0_eq

/-- **Planar Crossing Obstruction**: if a continuous path `α` inside `U` connects `{x = x_l}` to
`{x = x_r}` while staying in the strip `y_b ≤ y ≤ y_t`, then no continuous path `γ` inside
`Rect x_l x_r y_b y_t \ U` can connect `{y = y_b}` to `{y = y_t}`. -/
theorem no_horizontal_curve_when_vertical_crossing {x_l x_r y_b y_t : ℝ} {U : Set PlanePt}
    {a_x b_x a_y b_y : PlanePt} (α : Path a_x b_x) (γ : Path a_y b_y)
    (hax : a_x 0 = x_l) (hbx : b_x 0 = x_r)
    (hα_strip : ∀ t : unitInterval, y_b ≤ (α t) 1 ∧ (α t) 1 ≤ y_t)
    (hα_mem : ∀ t : unitInterval, α t ∈ U)
    (hay : a_y 1 = y_b) (hby : b_y 1 = y_t)
    (hγ_rect : ∀ t : unitInterval, γ t ∈ Rect x_l x_r y_b y_t)
    (hγ_free : ∀ t : unitInterval, γ t ∉ U) : False := by
  let clamp : ℝ → unitInterval := fun t => ⟨max 0 (min 1 t),
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (clamp t : ℝ) = t := fun ht => by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let F : ℝ × ℝ → ℝ × ℝ := fun uv =>
    ((α (clamp uv.1)) 0 - (γ (clamp uv.2)) 0, (γ (clamp uv.2)) 1 - (α (clamp uv.1)) 1)
  have hcontF : Continuous F := by
    have ha : Continuous (fun uv : ℝ × ℝ => α (clamp uv.1)) :=
      α.continuous.comp (hclamp_cont.comp continuous_fst)
    have hg : Continuous (fun uv : ℝ × ℝ => γ (clamp uv.2)) :=
      γ.continuous.comp (hclamp_cont.comp continuous_snd)
    exact ((continuous_planePt_coord 0 |>.comp ha).sub
      (continuous_planePt_coord 0 |>.comp hg)).prodMk
      ((continuous_planePt_coord 1 |>.comp hg).sub
        (continuous_planePt_coord 1 |>.comp ha))
  have hx0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, (F (0, y)).1 ≤ 0 := fun y hy => by
    have h0 : clamp 0 = 0 := by ext; simp [clamp]
    dsimp only [F]
    rw [h0, α.source, hax]
    have := (mem_rect_iff.mp (hγ_rect (clamp y))).1
    linarith
  have hx1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (F (1, y)).1 := fun y hy => by
    have h1 : clamp 1 = 1 := by ext; simp [clamp]
    dsimp only [F]
    rw [h1, α.target, hbx]
    have := (mem_rect_iff.mp (hγ_rect (clamp y))).2.1
    linarith
  have hy0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (F (x, 0)).2 ≤ 0 := fun x hx => by
    have h0 : clamp 0 = 0 := by ext; simp [clamp]
    dsimp only [F]
    rw [h0, γ.source, hay]
    have := (hα_strip (clamp x)).1
    linarith
  have hy1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (F (x, 1)).2 := fun x hx => by
    have h1 : clamp 1 = 1 := by ext; simp [clamp]
    dsimp only [F]
    rw [h1, γ.target, hby]
    have := (hα_strip (clamp x)).2
    linarith
  obtain ⟨⟨u, v⟩, ⟨_, _⟩, hF0⟩ := poincare_miranda_2d F hcontF.continuousOn hx0 hx1 hy0 hy1
  have hfst := congrArg Prod.fst hF0
  have hsnd := congrArg Prod.snd hF0
  dsimp only [F] at hfst hsnd
  have heq0 : (α (clamp u)) 0 = (γ (clamp v)) 0 := by linarith
  have heq1 : (α (clamp u)) 1 = (γ (clamp v)) 1 := by linarith
  have heq : α (clamp u) = γ (clamp v) := by
    ext i
    fin_cases i
    · exact heq0
    · exact heq1
  exact hγ_free (clamp v) (heq ▸ hα_mem (clamp u))

end PoincareMiranda

end Papers.arxiv_1806_04742

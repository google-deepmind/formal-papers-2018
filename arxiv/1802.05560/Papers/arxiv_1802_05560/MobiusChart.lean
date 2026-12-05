module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Set.Basic

/-!
# Möbius Strip Coordinate Charts and Local Inverses (`arXiv:1802.05560v1`)

Smooth coordinate parameterization `mobiusChart`, slit-plane inverse charts `mobiusInvMap` and
`mobiusInvMapShift`, periodicity, and Jacobian injectivity for the open Möbius strip in
$\mathbb{R}^3$, supporting the non-orientable counterexample to Lemma 1 in
`GlobalCounterexamples.lean`.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.mobiusChart`, `Papers.arxiv_1802_05560.mobiusChart_def`: smooth
  immersion $(u, v) \mapsto ((2 + v\cos(u/2))\cos u,\, (2 + v\cos(u/2))\sin u,\, v\sin(u/2))$.
- `Papers.arxiv_1802_05560.mobiusChart_period`,
  `Papers.arxiv_1802_05560.mobiusChart_reduce_on`: half-twist periodicity under
  $(u + 2\pi, -v) \mapsto (u, v)$.
- `Papers.arxiv_1802_05560.contDiff_mobiusChart`,
  `Papers.arxiv_1802_05560.mobiusChart_fderiv_apply`,
  `Papers.arxiv_1802_05560.mobiusChart_fderiv_inj`: $C^\omega$ smoothness and full-rank
  Jacobian injectivity of `mobiusChart` on $|v| < 1/2$.
- `Papers.arxiv_1802_05560.mobiusInvMap`,
  `Papers.arxiv_1802_05560.mobiusInvMapShift`,
  `Papers.arxiv_1802_05560.continuousOn_mobiusInvMap`,
  `Papers.arxiv_1802_05560.continuousOn_mobiusInvMapShift`,
  `Papers.arxiv_1802_05560.mobiusInvMap_left_inv`,
  `Papers.arxiv_1802_05560.mobiusInvMapShift_left_inv`: continuous local inverses on the two
  overlapping slit-plane domains $(-\pi, \pi) \times (-1/2, 1/2)$ and
  $(0, 2\pi) \times (-1/2, 1/2)$.

## Source correspondence

- Helper chart geometry supporting the counterexample to Lemma 1 in `GlobalCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Smooth Möbius strip parameterization, periodicity, and slit-plane inverses -/

section MobiusChartAPI

/-- Smooth Möbius strip parameterization in $\mathbb{R}^3$:
$(u, v) \mapsto ((2 + v\cos(u/2))\cos u,\, (2 + v\cos(u/2))\sin u,\, v\sin(u/2))$. -/
noncomputable def mobiusChart (p : EuclideanSpace ℝ (Fin (3 - 1))) : EuclideanSpace ℝ (Fin 3) :=
  let u := p 0
  let v := p 1
  WithLp.toLp 2 ![
    (2 + v * Real.cos (u / 2)) * Real.cos u,
    (2 + v * Real.cos (u / 2)) * Real.sin u,
    v * Real.sin (u / 2)
  ]

/-- Unfolding lemma for `mobiusChart`. -/
lemma mobiusChart_def (p : EuclideanSpace ℝ (Fin 2)) :
    mobiusChart p = WithLp.toLp 2 ![
      (2 + p 1 * Real.cos (p 0 / 2)) * Real.cos (p 0),
      (2 + p 1 * Real.cos (p 0 / 2)) * Real.sin (p 0),
      p 1 * Real.sin (p 0 / 2)
    ] := rfl

/-- Half-twist periodicity of `mobiusChart`: shifting $u$ by $2\pi$ negates $v$. -/
lemma mobiusChart_period (u v : ℝ) :
    mobiusChart (WithLp.toLp 2 ![u + 2 * Real.pi, -v]) =
      mobiusChart (WithLp.toLp 2 ![u, v]) := by
  ext i
  have h1 : (u + 2 * Real.pi) / 2 = u / 2 + Real.pi := by ring
  fin_cases i
  · simp [mobiusChart_def, h1, Real.cos_add_pi, Real.cos_add_two_pi]
  · simp [mobiusChart_def, h1, Real.cos_add_pi, Real.sin_add_two_pi]
  · simp [mobiusChart_def, h1, Real.sin_add_pi]

/-- Reduction of any $(u, v)$ to a parameter pair $(u', v')$ with $u' \in [a, a + 2\pi)$ and
$|v'| = |v|$ giving the same point under `mobiusChart`. -/
lemma mobiusChart_reduce_on (a : ℝ) (u v : ℝ) :
    ∃ u' ∈ Ico a (a + 2 * Real.pi), ∃ v',
      (|v'| = |v| ∧ mobiusChart (WithLp.toLp 2 ![u, v]) =
        mobiusChart (WithLp.toLp 2 ![u', v'])) := by
  let m : ℤ := Int.floor ((u - a) / (2 * Real.pi))
  let u' : ℝ := u - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hm_le : (m : ℝ) ≤ (u - a) / (2 * Real.pi) := Int.floor_le _
  have hm_lt : (u - a) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hu'_lo : a ≤ u' := by
    have h1 : (m : ℝ) * (2 * Real.pi) ≤ u - a := (le_div_iff₀ h2pi_pos).mp hm_le
    dsimp [u']; linarith
  have hu'_hi : u' < a + 2 * Real.pi := by
    have h1 : u - a < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hm_lt
    dsimp [u']; linarith
  let v' : ℝ := if Even m then v else -v
  have hv'_abs : |v'| = |v| := by dsimp [v']; split_ifs <;> simp
  have hstep : ∀ k : ℤ, ∀ w : ℝ,
      mobiusChart (WithLp.toLp 2 ![w + (k : ℝ) * (2 * Real.pi),
        if Even k then v' else -v']) = mobiusChart (WithLp.toLp 2 ![w, v']) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have hev : Even ((n : ℤ) + 1) ↔ ¬ Even (n : ℤ) := Int.even_add_one
      have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      by_cases hn : Even (n : ℤ)
      · have hn1 : ¬ Even ((n : ℤ) + 1) := hev.not.mpr (not_not.mpr hn)
        have h_ite : (if Even ((n : ℤ) + 1) then v' else -v') = -v' := by simp [hn1]
        have h_ite0 : (if Even (n : ℤ) then v' else -v') = v' := by simp [hn]
        rw [h_ite, hcast, show w + ((n : ℝ) + 1) * (2 * Real.pi) =
          (w + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, mobiusChart_period]
        have ihw := ih w
        rwa [h_ite0] at ihw
      · have hn1 : Even ((n : ℤ) + 1) := hev.mpr hn
        have h_ite : (if Even ((n : ℤ) + 1) then v' else -v') = v' := by simp [hn1]
        have h_ite0 : (if Even (n : ℤ) then v' else -v') = -v' := by simp [hn]
        rw [h_ite, hcast, show w + ((n : ℝ) + 1) * (2 * Real.pi) =
          (w + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring]
        have hper := mobiusChart_period (w + (n : ℝ) * (2 * Real.pi)) (-v')
        rw [neg_neg] at hper
        have ihw := ih w
        rw [h_ite0] at ihw
        exact hper.trans ihw
    | pred n ih =>
      intro w
      have hper := mobiusChart_period (w + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi))
        (if Even (-n - 1 : ℤ) then v' else -v')
      have hev : Even (-n - 1 : ℤ) ↔ ¬ Even (-n : ℤ) := by
        have h1 := Int.even_add_one (n := (-n - 1 : ℤ))
        rw [show (-n - 1 : ℤ) + 1 = -n by ring] at h1
        tauto
      have h_eq_w : (w + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          w + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h_eq_w] at hper
      by_cases hn : Even (-n : ℤ)
      · have hn1 : ¬ Even (-n - 1 : ℤ) := hev.not.mpr (not_not.mpr hn)
        have h_ite : (if Even (-n - 1 : ℤ) then v' else -v') = -v' := by simp [hn1]
        have h_ite0 : (if Even (-n : ℤ) then v' else -v') = v' := by simp [hn]
        rw [h_ite] at hper ⊢
        rw [neg_neg] at hper
        have ihw := ih w
        rw [h_ite0] at ihw
        exact hper.symm.trans ihw
      · have hn1 : Even (-n - 1 : ℤ) := hev.mpr hn
        have h_ite : (if Even (-n - 1 : ℤ) then v' else -v') = v' := by simp [hn1]
        have h_ite0 : (if Even (-n : ℤ) then v' else -v') = -v' := by simp [hn]
        rw [h_ite] at hper ⊢
        have ihw := ih w
        rw [h_ite0] at ihw
        exact hper.symm.trans ihw
  have hm_par : (if Even m then v' else -v') = v := by
    dsimp [v']; split_ifs <;> simp
  have hres := hstep m u'
  have hu'_add : u' + (m : ℝ) * (2 * Real.pi) = u := by dsimp [u']; ring
  rw [hm_par, hu'_add] at hres
  exact ⟨u', ⟨hu'_lo, hu'_hi⟩, v', hv'_abs, hres⟩

/-- `mobiusChart` is globally $C^\infty$ smooth (`⊤`). -/
lemma contDiff_mobiusChart : ContDiff ℝ ⊤ mobiusChart := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : ContDiff ℝ ⊤ p₀ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hp₁ : ContDiff ℝ ⊤ p₁ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hhalf : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 / 2) :=
    hp₀.div_const 2
  have hc0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (2 + p 1 * Real.cos (p 0 / 2)) * Real.cos (p 0)) :=
    (contDiff_const.add (hp₁.mul hhalf.cos)).mul hp₀.cos
  have hc1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (2 + p 1 * Real.cos (p 0 / 2)) * Real.sin (p 0)) :=
    (contDiff_const.add (hp₁.mul hhalf.cos)).mul hp₀.sin
  have hc2 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 * Real.sin (p 0 / 2)) :=
    hp₁.mul hhalf.sin
  rw [show mobiusChart = fun p ↦ WithLp.toLp 2 ![
      (2 + p 1 * Real.cos (p 0 / 2)) * Real.cos (p 0),
      (2 + p 1 * Real.cos (p 0 / 2)) * Real.sin (p 0),
      p 1 * Real.sin (p 0 / 2)] from funext fun p ↦ rfl]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

/-- Continuous local inverse of `mobiusChart` on the first slit-plane chart
$(-\pi, \pi) \times (-1/2, 1/2)$. -/
noncomputable def mobiusInvMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  let θ : ℝ := Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
  let r : ℝ := √(x 0 ^ 2 + x 1 ^ 2)
  let v : ℝ := (r - 2) * Real.cos (θ / 2) + x 2 * Real.sin (θ / 2)
  WithLp.toLp 2 ![θ, v]

/-- Continuous local inverse of `mobiusChart` on the shifted slit-plane chart
$(0, 2\pi) \times (-1/2, 1/2)$. -/
noncomputable def mobiusInvMapShift (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ : ℝ := Complex.arg (-((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) + Real.pi
  let r : ℝ := √(x 0 ^ 2 + x 1 ^ 2)
  let v : ℝ := (r - 2) * Real.cos (θ / 2) + x 2 * Real.sin (θ / 2)
  WithLp.toLp 2 ![θ, v]

/-- Openness of the preimage of `Complex.slitPlane` under $s \cdot (x_1 + i x_2)$. -/
lemma isOpen_preimage_slitPlane (s : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 3) |
      s • ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ∈ Complex.slitPlane} := by
  let p₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      s • ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) :=
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ s).smul
      ((Complex.continuous_ofReal.comp p₀.continuous).add
        ((Complex.continuous_ofReal.comp p₁.continuous).mul continuous_const))
  exact Complex.isOpen_slitPlane.preimage hc

/-- `mobiusInvMap` is continuous on the slit-plane open set
$\{x \in \mathbb{R}^3 \mid x_1 + i x_2 \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
lemma continuousOn_mobiusInvMap :
    ContinuousOn mobiusInvMap {x | (x 0 : ℂ) + (x 1 : ℂ) * Complex.I ∈ Complex.slitPlane} := by
  let zfun : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  let p₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p₂ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hzfun_cont : Continuous zfun :=
    (Complex.continuous_ofReal.comp p₀.continuous).add
      ((Complex.continuous_ofReal.comp p₁.continuous).mul continuous_const)
  have hθ_cont : ContinuousOn (fun x ↦ Complex.arg (zfun x))
      {x | zfun x ∈ Complex.slitPlane} :=
    Complex.continuousOn_arg.comp hzfun_cont.continuousOn (fun _ hx ↦ hx)
  have hr_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ √(x 0 ^ 2 + x 1 ^ 2)) :=
    ((p₀.continuous.pow 2).add (p₁.continuous.pow 2)).sqrt
  have hv_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (√(x 0 ^ 2 + x 1 ^ 2) - 2) * Real.cos (Complex.arg (zfun x) / 2) +
        x 2 * Real.sin (Complex.arg (zfun x) / 2)) {x | zfun x ∈ Complex.slitPlane} :=
    ((hr_cont.sub continuous_const).continuousOn.mul
      (Real.continuous_cos.comp_continuousOn (hθ_cont.div_const 2))).add
      (p₂.continuous.continuousOn.mul
        (Real.continuous_sin.comp_continuousOn (hθ_cont.div_const 2)))
  change ContinuousOn (fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![Complex.arg (zfun x),
      (√(x 0 ^ 2 + x 1 ^ 2) - 2) * Real.cos (Complex.arg (zfun x) / 2) +
        x 2 * Real.sin (Complex.arg (zfun x) / 2)]) {x | zfun x ∈ Complex.slitPlane}
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact hθ_cont
  · exact hv_cont

/-- `mobiusInvMapShift` is continuous on the reflected slit-plane open set
$\{x \in \mathbb{R}^3 \mid -(x_1 + i x_2) \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
lemma continuousOn_mobiusInvMapShift :
    ContinuousOn mobiusInvMapShift
      {x | -((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ∈ Complex.slitPlane} := by
  let zfun : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ -((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
  let p₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p₂ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hzfun_cont : Continuous zfun :=
    ((Complex.continuous_ofReal.comp p₀.continuous).add
      ((Complex.continuous_ofReal.comp p₁.continuous).mul continuous_const)).neg
  have hθ_cont : ContinuousOn (fun x ↦ Complex.arg (zfun x) + Real.pi)
      {x | zfun x ∈ Complex.slitPlane} :=
    (Complex.continuousOn_arg.comp hzfun_cont.continuousOn (fun _ hx ↦ hx)).add continuousOn_const
  have hr_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ √(x 0 ^ 2 + x 1 ^ 2)) :=
    ((p₀.continuous.pow 2).add (p₁.continuous.pow 2)).sqrt
  have hv_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (√(x 0 ^ 2 + x 1 ^ 2) - 2) * Real.cos ((Complex.arg (zfun x) + Real.pi) / 2) +
        x 2 * Real.sin ((Complex.arg (zfun x) + Real.pi) / 2))
      {x | zfun x ∈ Complex.slitPlane} :=
    ((hr_cont.sub continuous_const).continuousOn.mul
      (Real.continuous_cos.comp_continuousOn (hθ_cont.div_const 2))).add
      (p₂.continuous.continuousOn.mul
        (Real.continuous_sin.comp_continuousOn (hθ_cont.div_const 2)))
  change ContinuousOn (fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![Complex.arg (zfun x) + Real.pi,
      (√(x 0 ^ 2 + x 1 ^ 2) - 2) * Real.cos ((Complex.arg (zfun x) + Real.pi) / 2) +
        x 2 * Real.sin ((Complex.arg (zfun x) + Real.pi) / 2)]) {x | zfun x ∈ Complex.slitPlane}
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact hθ_cont
  · exact hv_cont

/-- Positivity of the cylindrical radius $2 + v\cos(u/2)$ whenever $|v| < 1/2$. -/
lemma radial_pos_of_mobius (u : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < 2 + v * Real.cos (u / 2) := by
  have hcos : |Real.cos (u / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hv_abs : |v| < 1 / 2 := abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hmul : |v * Real.cos (u / 2)| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg v) hcos
  linarith [(abs_lt.mp (hmul.trans_lt hv_abs)).1]

private lemma radial_norm_mobiusChart (u : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    √((mobiusChart (WithLp.toLp 2 ![u, v]) 0) ^ 2 +
      (mobiusChart (WithLp.toLp 2 ![u, v]) 1) ^ 2) = 2 + v * Real.cos (u / 2) := by
  have hpos := radial_pos_of_mobius u hv
  simp only [mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : ((2 + v * Real.cos (u / 2)) * Real.cos u) ^ 2 +
      ((2 + v * Real.cos (u / 2)) * Real.sin u) ^ 2 = (2 + v * Real.cos (u / 2)) ^ 2 := by
    calc ((2 + v * Real.cos (u / 2)) * Real.cos u) ^ 2 +
          ((2 + v * Real.cos (u / 2)) * Real.sin u) ^ 2
        = (2 + v * Real.cos (u / 2)) ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
      _ = (2 + v * Real.cos (u / 2)) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (2 + v * Real.cos (u / 2)) ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hpos.le]

/-- Image of $(-\pi, \pi) \times (-1/2, 1/2)$ under `mobiusChart` lies in the positive
slit-plane region. -/
lemma mobiusChart_mem_slitPlane {p : EuclideanSpace ℝ (Fin 2)}
    (hu : p 0 ∈ Ioo (-Real.pi) Real.pi) (hv : p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ((mobiusChart p 0 : ℂ) + (mobiusChart p 1 : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  let u : ℝ := p 0
  let v : ℝ := p 1
  have hp_eq : p = WithLp.toLp 2 ![u, v] := by ext i; fin_cases i <;> rfl
  have hpos := radial_pos_of_mobius u hv
  rw [Complex.mem_slitPlane_iff]
  simp only [hp_eq, mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  by_cases hsin : Real.sin u = 0
  · left
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hm0 : m = 0 := by
      have hm_lt1 : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos, hu.1, hm]
      have hm_lt2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hu.2, hm]
      have hm_z1 : (-1 : ℤ) < m := by exact_mod_cast hm_lt1
      have hm_z2 : m < 1 := by exact_mod_cast hm_lt2
      omega
    have hu0 : u = 0 := by rw [← hm, hm0]; simp
    rw [hu0, Real.cos_zero, mul_one]
    simpa [hu0] using hpos
  · right
    exact mul_ne_zero hpos.ne' hsin

/-- Image of $(0, 2\pi) \times (-1/2, 1/2)$ under `mobiusChart` lies in the reflected
slit-plane region. -/
lemma mobiusChart_neg_mem_slitPlane {p : EuclideanSpace ℝ (Fin 2)}
    (hu : p 0 ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hv : p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    -(((mobiusChart p 0 : ℂ) + (mobiusChart p 1 : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
  let u : ℝ := p 0
  let v : ℝ := p 1
  have hp_eq : p = WithLp.toLp 2 ![u, v] := by ext i; fin_cases i <;> rfl
  have hpos := radial_pos_of_mobius u hv
  rw [Complex.mem_slitPlane_iff]
  simp only [hp_eq, mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.neg_im,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  by_cases hsin : Real.sin u = 0
  · left
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hm1 : m = 1 := by
      have hm_gt0 : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos, hu.1, hm]
      have hm_lt2 : (m : ℝ) < 2 := by nlinarith [Real.pi_pos, hu.2, hm]
      have hm_z1 : (0 : ℤ) < m := by exact_mod_cast hm_gt0
      have hm_z2 : m < 2 := by exact_mod_cast hm_lt2
      omega
    have hu_pi : u = Real.pi := by rw [← hm, hm1]; simp
    rw [hu_pi, Real.cos_pi]
    linarith [show 0 < 2 + v * Real.cos (Real.pi / 2) from hu_pi ▸ hpos]
  · right
    exact neg_ne_zero.mpr (mul_ne_zero hpos.ne' hsin)

/-- Left inverse property `mobiusInvMap (mobiusChart p) = p` on
$(-\pi, \pi) \times (-1/2, 1/2)$. -/
lemma mobiusInvMap_left_inv {p : EuclideanSpace ℝ (Fin 2)}
    (hu : p 0 ∈ Ioo (-Real.pi) Real.pi) (hv : p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    mobiusInvMap (mobiusChart p) = p := by
  let u : ℝ := p 0
  let v : ℝ := p 1
  have hp_eq : p = WithLp.toLp 2 ![u, v] := by ext i; fin_cases i <;> rfl
  have hpos := radial_pos_of_mobius u hv
  have hrad := radial_norm_mobiusChart u hv
  have harg : Complex.arg (((mobiusChart p 0 : ℂ)) + (mobiusChart p 1 : ℂ) * Complex.I) = u := by
    have hcx : ((mobiusChart p 0 : ℂ)) + (mobiusChart p 1 : ℂ) * Complex.I =
        ((2 + v * Real.cos (u / 2) : ℝ) : ℂ) *
          (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [hp_eq, mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hcx]
    exact Complex.arg_mul_cos_add_sin_mul_I hpos ⟨hu.1, hu.2.le⟩
  have hv_eq : (mobiusInvMap (mobiusChart p)) 1 = v := by
    dsimp only [mobiusInvMap]
    rw [harg]
    have hrad' : √(mobiusChart p 0 ^ 2 + mobiusChart p 1 ^ 2) = 2 + v * Real.cos (u / 2) := by
      rw [hp_eq]
      exact hrad
    rw [hrad']
    have hz : mobiusChart p 2 = v * Real.sin (u / 2) := by rw [hp_eq]; rfl
    rw [hz]
    calc (2 + v * Real.cos (u / 2) - 2) * Real.cos (u / 2) +
          v * Real.sin (u / 2) * Real.sin (u / 2)
        = v * (Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2) := by ring
      _ = v * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = v := mul_one v
  ext i
  fin_cases i
  · exact harg
  · exact hv_eq

/-- Left inverse property `mobiusInvMapShift (mobiusChart p) = p` on
$(0, 2\pi) \times (-1/2, 1/2)$. -/
lemma mobiusInvMapShift_left_inv {p : EuclideanSpace ℝ (Fin 2)}
    (hu : p 0 ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hv : p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    mobiusInvMapShift (mobiusChart p) = p := by
  let u : ℝ := p 0
  let v : ℝ := p 1
  have hp_eq : p = WithLp.toLp 2 ![u, v] := by ext i; fin_cases i <;> rfl
  have hpos := radial_pos_of_mobius u hv
  have hrad := radial_norm_mobiusChart u hv
  have harg : Complex.arg (-(((mobiusChart p 0 : ℂ)) + (mobiusChart p 1 : ℂ) * Complex.I)) +
      Real.pi = u := by
    have hu' : u - Real.pi ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    let w : ℝ := u - Real.pi
    have hcx : -(((mobiusChart p 0 : ℂ)) + (mobiusChart p 1 : ℂ) * Complex.I) =
        ((2 + v * Real.cos (u / 2) : ℝ) : ℂ) *
          (Complex.cos (w : ℂ) + Complex.sin (w : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos : Real.cos w = -Real.cos u := by
        have : w = (u + Real.pi) - 2 * Real.pi := by ring
        rw [this, Real.cos_sub_two_pi, Real.cos_add_pi]
      have hsin : Real.sin w = -Real.sin u := by
        have : w = (u + Real.pi) - 2 * Real.pi := by ring
        rw [this, Real.sin_sub_two_pi, Real.sin_add_pi]
      rw [hcos, hsin]
      simp only [hp_eq, mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hcx, Complex.arg_mul_cos_add_sin_mul_I hpos hu']
    ring
  have hv_eq : (mobiusInvMapShift (mobiusChart p)) 1 = v := by
    dsimp only [mobiusInvMapShift]
    rw [harg]
    have hrad' : √(mobiusChart p 0 ^ 2 + mobiusChart p 1 ^ 2) = 2 + v * Real.cos (u / 2) := by
      rw [hp_eq]
      exact hrad
    rw [hrad']
    have hz : mobiusChart p 2 = v * Real.sin (u / 2) := by rw [hp_eq]; rfl
    rw [hz]
    calc (2 + v * Real.cos (u / 2) - 2) * Real.cos (u / 2) +
          v * Real.sin (u / 2) * Real.sin (u / 2)
        = v * (Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2) := by ring
      _ = v * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = v := mul_one v
  ext i
  fin_cases i
  · exact harg
  · exact hv_eq

/-- Partial derivatives of `mobiusChart` along the coordinate basis vectors $e_0, e_1$. -/
lemma mobiusChart_fderiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    let u := p 0
    let v := p 1
    fderiv ℝ mobiusChart p (stdBasisVec 0) =
      WithLp.toLp 2 ![
        -(v / 2) * Real.sin (u / 2) * Real.cos u - (2 + v * Real.cos (u / 2)) * Real.sin u,
        -(v / 2) * Real.sin (u / 2) * Real.sin u + (2 + v * Real.cos (u / 2)) * Real.cos u,
        (v / 2) * Real.cos (u / 2)
      ] ∧
    fderiv ℝ mobiusChart p (stdBasisVec 1) =
      WithLp.toLp 2 ![
        Real.cos (u / 2) * Real.cos u,
        Real.cos (u / 2) * Real.sin u,
        Real.sin (u / 2)
      ] := by
  intro u v
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hhalf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 / 2) ((1 / 2 : ℝ) • p₀) p := by
    have h1 := ((1 / 2 : ℝ) • p₀).hasFDerivAt (x := p)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by simp [p₀]; ring)
  have hcos_h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (q 0 / 2))
      ((-Real.sin (u / 2) * (1 / 2)) • p₀) p := by
    have h1 := (Real.hasDerivAt_cos (u / 2)).comp_hasFDerivAt p hhalf
    refine h1.congr_fderiv ?_
    ext w; simp [u]; ring
  have hsin_h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (q 0 / 2))
      ((Real.cos (u / 2) * (1 / 2)) • p₀) p := by
    have h1 := (Real.hasDerivAt_sin (u / 2)).comp_hasFDerivAt p hhalf
    refine h1.congr_fderiv ?_
    ext w; simp [u]; ring
  have hcos_u : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (q 0))
      ((-Real.sin u) • p₀) p := by
    have h1 := (Real.hasDerivAt_cos u).comp_hasFDerivAt p p₀.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext w; simp [u]
  have hsin_u : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (q 0))
      ((Real.cos u) • p₀) p := by
    have h1 := (Real.hasDerivAt_sin u).comp_hasFDerivAt p p₀.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext w; simp [u]
  have hr : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 + q 1 * Real.cos (q 0 / 2))
      ((Real.cos (u / 2)) • p₁ + (-(v / 2) * Real.sin (u / 2)) • p₀) p := by
    have hmul := p₁.hasFDerivAt.mul hcos_h
    refine (hmul.const_add 2).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply]
    dsimp only [u, v]
    ring
  have hc0 : HasFDerivAt (fun q ↦ (2 + q 1 * Real.cos (q 0 / 2)) * Real.cos (q 0))
      (((-(v / 2) * Real.sin (u / 2) * Real.cos u -
          (2 + v * Real.cos (u / 2)) * Real.sin u) • p₀) +
        ((Real.cos (u / 2) * Real.cos u) • p₁)) p := by
    refine (hr.mul hcos_u).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply]
    dsimp only [u, v]
    ring
  have hc1 : HasFDerivAt (fun q ↦ (2 + q 1 * Real.cos (q 0 / 2)) * Real.sin (q 0))
      (((-(v / 2) * Real.sin (u / 2) * Real.sin u +
          (2 + v * Real.cos (u / 2)) * Real.cos u) • p₀) +
        ((Real.cos (u / 2) * Real.sin u) • p₁)) p := by
    refine (hr.mul hsin_u).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply]
    dsimp only [u, v]
    ring
  have hc2 : HasFDerivAt (fun q ↦ q 1 * Real.sin (q 0 / 2))
      ((((v / 2) * Real.cos (u / 2)) • p₀) + ((Real.sin (u / 2)) • p₁)) p := by
    refine (p₁.hasFDerivAt.mul hsin_h).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply]
    dsimp only [u, v]
    ring
  let e3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasFDerivAt (fun q (i : Fin 3) ↦ mobiusChart q i)
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => (((-(v / 2) * Real.sin (u / 2) * Real.cos u -
            (2 + v * Real.cos (u / 2)) * Real.sin u) • p₀) +
          ((Real.cos (u / 2) * Real.cos u) • p₁))
        | 1 => (((-(v / 2) * Real.sin (u / 2) * Real.sin u +
            (2 + v * Real.cos (u / 2)) * Real.cos u) • p₀) +
          ((Real.cos (u / 2) * Real.sin u) • p₁))
        | 2 => ((((v / 2) * Real.cos (u / 2)) • p₀) + ((Real.sin (u / 2)) • p₁))) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hmob : HasFDerivAt mobiusChart
      (e3.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => (((-(v / 2) * Real.sin (u / 2) * Real.cos u -
            (2 + v * Real.cos (u / 2)) * Real.sin u) • p₀) +
          ((Real.cos (u / 2) * Real.cos u) • p₁))
        | 1 => (((-(v / 2) * Real.sin (u / 2) * Real.sin u +
            (2 + v * Real.cos (u / 2)) * Real.cos u) • p₀) +
          ((Real.cos (u / 2) * Real.sin u) • p₁))
        | 2 => ((((v / 2) * Real.cos (u / 2)) • p₀) + ((Real.sin (u / 2)) • p₁)))) p :=
    e3.toContinuousLinearMap.hasFDerivAt.comp p hpi
  rw [hmob.fderiv]
  constructor
  · ext i; fin_cases i <;> simp [e3, p₀, p₁, stdBasisVec_apply]
  · ext i; fin_cases i <;> simp [e3, p₀, p₁, stdBasisVec_apply]

/-- Injectivity of `fderiv ℝ mobiusChart p` whenever $|p_1| < 1/2$. -/
lemma mobiusChart_fderiv_inj {p : EuclideanSpace ℝ (Fin 2)}
    (hv : p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Function.Injective (fderiv ℝ mobiusChart p) := by
  let u := p 0
  let v := p 1
  have hpos := radial_pos_of_mobius u hv
  obtain ⟨h0, h1⟩ := mobiusChart_fderiv_apply p
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hw' : w 0 • fderiv ℝ mobiusChart p (stdBasisVec 0) +
      w 1 • fderiv ℝ mobiusChart p (stdBasisVec 1) = 0 := by
    have hsum : w = w 0 • stdBasisVec 0 + w 1 • stdBasisVec 1 := by
      ext i; fin_cases i <;> simp [stdBasisVec_apply]
    conv_lhs => rw [← map_smul, ← map_smul, ← map_add, ← hsum]
    exact hw
  rw [h0, h1] at hw'
  have hc0 : w 0 * (-(v / 2) * Real.sin (u / 2) * Real.cos u -
      (2 + v * Real.cos (u / 2)) * Real.sin u) +
      w 1 * (Real.cos (u / 2) * Real.cos u) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hw'
    simpa using this
  have hc1 : w 0 * (-(v / 2) * Real.sin (u / 2) * Real.sin u +
      (2 + v * Real.cos (u / 2)) * Real.cos u) +
      w 1 * (Real.cos (u / 2) * Real.sin u) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hw'
    simpa using this
  have hc2 : w 0 * ((v / 2) * Real.cos (u / 2)) + w 1 * Real.sin (u / 2) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hw'
    simpa using this
  have hw0_mul : w 0 * (2 + v * Real.cos (u / 2)) = 0 := by
    have hsincos := Real.sin_sq_add_cos_sq u
    calc w 0 * (2 + v * Real.cos (u / 2))
        = w 0 * (2 + v * Real.cos (u / 2)) * (Real.sin u ^ 2 + Real.cos u ^ 2) := by
          rw [hsincos, mul_one]
      _ = -(w 0 * (-(v / 2) * Real.sin (u / 2) * Real.cos u -
            (2 + v * Real.cos (u / 2)) * Real.sin u) +
            w 1 * (Real.cos (u / 2) * Real.cos u)) * Real.sin u +
          (w 0 * (-(v / 2) * Real.sin (u / 2) * Real.sin u +
            (2 + v * Real.cos (u / 2)) * Real.cos u) +
            w 1 * (Real.cos (u / 2) * Real.sin u)) * Real.cos u := by ring
      _ = 0 := by rw [hc0, hc1]; ring
  have hw0 : w 0 = 0 := (mul_eq_zero.mp hw0_mul).resolve_right hpos.ne'
  rw [hw0, zero_mul, zero_add] at hc0 hc1 hc2
  have hcos_w1 : w 1 * Real.cos (u / 2) = 0 := by
    have hcs : Real.cos u * Real.cos u + Real.sin u * Real.sin u = 1 := by
      linarith [Real.sin_sq_add_cos_sq u]
    calc w 1 * Real.cos (u / 2)
        = w 1 * Real.cos (u / 2) * (Real.cos u * Real.cos u + Real.sin u * Real.sin u) := by
          rw [hcs, mul_one]
      _ = (w 1 * (Real.cos (u / 2) * Real.cos u)) * Real.cos u +
          (w 1 * (Real.cos (u / 2) * Real.sin u)) * Real.sin u := by ring
      _ = 0 := by rw [hc0, hc1]; ring
  have hw1 : w 1 = 0 := by
    have hsq : w 1 ^ 2 = 0 := by
      have hsincos := Real.cos_sq_add_sin_sq (u / 2)
      calc w 1 ^ 2 = w 1 ^ 2 * (Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2) := by
            rw [hsincos, mul_one]
        _ = (w 1 * Real.cos (u / 2)) ^ 2 + (w 1 * Real.sin (u / 2)) ^ 2 := by ring
        _ = 0 := by rw [hcos_w1, hc2]; ring
    exact sq_eq_zero_iff.mp hsq
  ext i
  fin_cases i
  · exact hw0
  · exact hw1

end MobiusChartAPI

end Papers.arxiv_1802_05560

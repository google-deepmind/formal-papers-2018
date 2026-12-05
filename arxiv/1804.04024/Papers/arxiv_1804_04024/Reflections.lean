module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Doyle, Shikhin Sethi, "Conway's
   doughnuts", arXiv:1804.04024 (v1), https://arxiv.org/abs/1804.04024. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   the companion `README.md`.
-/

public import Papers.arxiv_1804_04024.Holonomy
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reflections on Holonomy: Circle Packings, Triangle Centers, Isogonal Conjugates, and Cyclic Quads

Geometric applications of Smillie's holonomy method and the EZ Holonomy Lemma from Section 7 of
Peter Doyle and Shikhin Sethi, *Conway's doughnuts* (`arXiv:1804.04024v1`):

- `two_shape_six_ring_exists`, `exp_circle_packing_triangles_exist`: two-shape 6-rings and
  realization of tangent-circle packing triangles with radii `1, a, b, a b`.
- `orthocenter_diagram_exists`, `circumcenter_diagram_exists`: 6-right-triangle holonomy
  constructions of `Affine.Triangle.orthocenter` and `Affine.Simplex.circumcenter`, plus the
  Inscribed Angle Theorem.
- `isogonal_conjugate_diagram_exists`: existence and uniqueness of the isogonal conjugate diagram.
- `chopsticks_drawn_counterexample`, `chopsticks_repaired_cyclic_quadrilateral`: counterexample to
  the drawn labeling of Figure 17 and the repaired cyclic-quadrilateral gluing theorem on the
  same four vertices.

## Source correspondence

- `dough.tex` Section 7 (lines 497--576): Figures 11--17.

## Formalization notes

In `arXiv:1804.04024v1`, Figure 17 labels the front triangles `\Delta(a, a, 2\bar{a})`
(side ratio `\cos b / \cos a`) and the back triangles `\Delta(d, b, a+c), \Delta(a, c, b+d), \dots`
(side ratio `\sin d / \sin c`), neither matching the caption's `\sin b / \sin a`. Both the
counterexample and repaired theorem are proved below.
-/

public section

namespace Papers.arxiv_1804_04024

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

section PlaneGeometry

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]
  [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-! ### Private Geometric Helpers -/

private lemma mkValid {A B C : ℝ} (h1 : 0 < A) (h2 : 0 < B) (h3 : 0 < C)
    (h4 : A + B + C = Real.pi) : IsValidTriangleAngles A B C :=
  (isValidTriangleAngles_iff A B C).mpr ⟨h1, h2, h3, h4⟩

omit [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] in
private lemma sbtw_eq_midpoint_of_dist_eq {a m b : P}
    (h : Sbtw ℝ a m b) (hd : dist a m = dist m b) : m = midpoint ℝ a b := by
  rcases h.1 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have h1 : dist a (AffineMap.lineMap a b t) = t * dist a b := by
    rw [dist_comm, dist_lineMap_left, Real.norm_of_nonneg ht0, dist_comm]
  have h2 : dist (AffineMap.lineMap a b t) b = (1 - t) * dist a b := by
    rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
  rw [h1, h2] at hd
  have ht : t = 1 / 2 := by
    rcases mul_eq_zero.mp (show (2 * t - 1) * dist a b = 0 by linarith) with h0 | h0
    · linarith
    · exact absurd h0 (dist_ne_zero.mpr h.left_ne_right)
  rw [ht, one_div, ← invOf_eq_inv (2 : ℝ)]; rfl

private lemma sbtw_of_oangle_add_eq_pi {O p₁ p₂ p₃ : P} {α β : ℝ}
    (h1 : p₁ ≠ O) (h2 : p₂ ≠ O) (h3 : p₃ ≠ O)
    (h12 : ∡ p₁ O p₂ = (α : Real.Angle)) (h23 : ∡ p₂ O p₃ = (β : Real.Angle))
    (hsum : α + β = Real.pi) : Sbtw ℝ p₁ O p₃ := by
  rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw, ← EuclideanGeometry.oangle_add h1 h2 h3,
    h12, h23, ← Real.Angle.coe_add, hsum]

omit [Module.Oriented ℝ V (Fin 2)] in
private lemma mem_altitude_of_perp_sbtw (t : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {H F : P} (hFH : Sbtw ℝ F H (t.points i)) (hFjk : Sbtw ℝ (t.points j) F (t.points k))
    (hperp : ∠ H F (t.points j) = Real.pi / 2) : H ∈ t.altitude i := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by
    rw [Fact.out (p := Module.finrank ℝ V = 2)]; omega)
  rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff, t.affineSpan_eq_top Fact.out]
  refine ⟨?_, AffineSubspace.mem_top ℝ V H⟩
  rw [AffineSubspace.mem_mk']
  have hcompl : ({i}ᶜ : Set (Fin 3)) = {j, k} := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all
  rw [hcompl, Set.image_pair, direction_affineSpan, vectorSpan_pair,
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hinner0 : ⟪H -ᵥ F, t.points j -ᵥ F⟫ = 0 := by
    rwa [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  rcases hFH.1 with ⟨s, _, hs⟩; rcases hFjk.1 with ⟨u, _, hu⟩
  have hs_ne : s ≠ 0 := fun h ↦ hFH.left_ne (by simpa [h] using hs)
  have hu_ne : u ≠ 0 := fun h ↦ hFjk.left_ne (by simpa [h] using hu)
  have hHF : H -ᵥ F = s • (t.points i -ᵥ F) := by rw [← hs, AffineMap.lineMap_vsub_left]
  have hHi : H -ᵥ t.points i = (s - 1) • (t.points i -ᵥ F) := by
    rw [← hs, AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev (t.points i) F, smul_neg,
      ← neg_smul, neg_sub]
  have hjF : t.points j -ᵥ F = u • (t.points j -ᵥ t.points k) := by
    rw [← hu, ← neg_vsub_eq_vsub_rev, AffineMap.lineMap_vsub_left, ← smul_neg, neg_vsub_eq_vsub_rev]
  rw [hHF, hjF, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hinner0
  have hcore : ⟪t.points i -ᵥ F, t.points j -ᵥ t.points k⟫ = 0 :=
    ((mul_eq_zero.mp hinner0).resolve_left hs_ne |> mul_eq_zero.mp).resolve_left hu_ne
  rw [hHi, inner_smul_left]; simp [hcore]

private lemma exists_six_subdivided_on_triangle {V₁ V₂ V₃ : P}
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)
    (hV : HasTriangleShape V₁ V₂ V₃ (a₀ + b₅) (b₁ + a₂) (b₃ + a₄))
    (hv0 : IsValidTriangleAngles a₀ b₀ c₀) (hv1 : IsValidTriangleAngles a₁ b₁ c₁)
    (hv2 : IsValidTriangleAngles a₂ b₂ c₂) (hv3 : IsValidTriangleAngles a₃ b₃ c₃)
    (hv4 : IsValidTriangleAngles a₄ b₄ c₄) (hv5 : IsValidTriangleAngles a₅ b₅ c₅)
    (hsum : c₀ + c₁ + c₂ + c₃ + c₄ + c₅ = 2 * Real.pi)
    (hperm : ∃ σ : Equiv.Perm (Fin 6),
      ∀ i : Fin 6, ![a₀, a₁, a₂, a₃, a₄, a₅] i = ![b₀, b₁, b₂, b₃, b₄, b₅] (σ i))
    (hs1 : b₀ + a₁ = Real.pi) (hs3 : b₂ + a₃ = Real.pi) (hs5 : b₄ + a₅ = Real.pi) :
    ∃ C P₁ P₂ P₃ : P,
      HasTriangleShape V₁ P₃ C a₀ b₀ c₀ ∧ HasTriangleShape P₃ V₂ C a₁ b₁ c₁ ∧
      HasTriangleShape V₂ P₁ C a₂ b₂ c₂ ∧ HasTriangleShape P₁ V₃ C a₃ b₃ c₃ ∧
      HasTriangleShape V₃ P₂ C a₄ b₄ c₄ ∧ HasTriangleShape P₂ V₁ C a₅ b₅ c₅ ∧
      Sbtw ℝ V₁ P₃ V₂ ∧ Sbtw ℝ V₂ P₁ V₃ ∧ Sbtw ℝ V₃ P₂ V₁ := by
  let a' : Fin 6 → ℝ := ![a₀, a₁, a₂, a₃, a₄, a₅]
  let b' : Fin 6 → ℝ := ![b₀, b₁, b₂, b₃, b₄, b₅]
  let c' : Fin 6 → ℝ := ![c₀, c₁, c₂, c₃, c₄, c₅]
  have hvalid : ∀ i : Fin 6, IsValidTriangleAngles (a' i) (b' i) (c' i) := fun i ↦ by
    fin_cases i <;> assumption
  obtain ⟨_, _, Q, ⟨_, hQ⟩, _⟩ := ez_holonomy (by omega : 0 < 6) hV.ne₁₂ hvalid
    (by rw [holonomyAngle_def, Fin.sum_univ_six]; exact hsum) hperm
  have h0 : HasTriangleShape (Q 0) (Q 1) V₂ a₀ b₀ c₀ := hQ 0
  have h1 : HasTriangleShape (Q 1) (Q 2) V₂ a₁ b₁ c₁ := hQ 1
  have h2 : HasTriangleShape (Q 2) (Q 3) V₂ a₂ b₂ c₂ := hQ 2
  have h3 : HasTriangleShape (Q 3) (Q 4) V₂ a₃ b₃ c₃ := hQ 3
  have h4 : HasTriangleShape (Q 4) (Q 5) V₂ a₄ b₄ c₄ := hQ 4
  have h5 : HasTriangleShape (Q 5) (Q 0) V₂ a₅ b₅ c₅ := hQ 5
  have hsb1 := sbtw_of_adjacent_shapes h0 h1 hs1
  have hsb3 := sbtw_of_adjacent_shapes h2 h3 hs3
  have hsb5 := sbtw_of_adjacent_shapes h4 h5 hs5
  have hQshape : HasTriangleShape (Q 0) (Q 2) (Q 4) (a₀ + b₅) (b₁ + a₂) (b₃ + a₄) :=
    (hasTriangleShape_iff _ _ _ _ _ _).mpr ⟨hV.valid,
      by rw [← hsb1.oangle_eq_left, ← hsb5.symm.oangle_eq_right,
        ← EuclideanGeometry.oangle_add h0.ne₂₁ h0.ne₃₁ h5.ne₁₂,
        h0.oangle₁, h5.oangle₂, Real.Angle.coe_add],
      by rw [← hsb3.oangle_eq_left, ← hsb1.symm.oangle_eq_right,
        ← EuclideanGeometry.oangle_add h2.ne₂₁ h2.ne₃₁ h1.ne₁₂,
        h2.oangle₁, h1.oangle₂, ← Real.Angle.coe_add, add_comm],
      by rw [← hsb5.oangle_eq_left, ← hsb3.symm.oangle_eq_right,
        ← EuclideanGeometry.oangle_add h4.ne₂₁ h4.ne₃₁ h3.ne₁₂,
        h4.oangle₁, h3.oangle₂, ← Real.Angle.coe_add, add_comm]⟩
  obtain ⟨r, hr, θ, hf0, hf2, hf4⟩ := exists_directSim_of_hasTriangleShape hQshape hV
  let f : P → P := directSim r θ (Q 0) V₁
  have ht0 : HasTriangleShape V₁ (f (Q 1)) (f V₂) a₀ b₀ c₀ := by
    simpa [f, hf0] using directSim_hasTriangleShape hr θ (Q 0) V₁ h0
  have ht1 : HasTriangleShape (f (Q 1)) V₂ (f V₂) a₁ b₁ c₁ := by
    simpa [f, hf2] using directSim_hasTriangleShape hr θ (Q 0) V₁ h1
  have ht2 : HasTriangleShape V₂ (f (Q 3)) (f V₂) a₂ b₂ c₂ := by
    simpa [f, hf2] using directSim_hasTriangleShape hr θ (Q 0) V₁ h2
  have ht3 : HasTriangleShape (f (Q 3)) V₃ (f V₂) a₃ b₃ c₃ := by
    simpa [f, hf4] using directSim_hasTriangleShape hr θ (Q 0) V₁ h3
  have ht4 : HasTriangleShape V₃ (f (Q 5)) (f V₂) a₄ b₄ c₄ := by
    simpa [f, hf4] using directSim_hasTriangleShape hr θ (Q 0) V₁ h4
  have ht5 : HasTriangleShape (f (Q 5)) V₁ (f V₂) a₅ b₅ c₅ := by
    simpa [f, hf0] using directSim_hasTriangleShape hr θ (Q 0) V₁ h5
  exact ⟨f V₂, f (Q 3), f (Q 5), f (Q 1), ht0, ht1, ht2, ht3, ht4, ht5,
    sbtw_of_adjacent_shapes ht0 ht1 hs1, sbtw_of_adjacent_shapes ht2 ht3 hs3,
    sbtw_of_adjacent_shapes ht4 ht5 hs5⟩

private lemma hasTriangleShape_outer_of_three_ring
    {p₁ p₂ p₃ O : P} {α₁ α₂ γ₁ β₁ β₂ γ₂ δ₁ δ₂ γ₃ : ℝ}
    (h1 : HasTriangleShape p₁ p₂ O α₁ α₂ γ₁) (h2 : HasTriangleShape p₂ p₃ O β₁ β₂ γ₂)
    (h3 : HasTriangleShape p₃ p₁ O δ₁ δ₂ γ₃)
    (hvalid : IsValidTriangleAngles (α₁ + δ₂) (α₂ + β₁) (β₂ + δ₁)) :
    HasTriangleShape p₁ p₂ p₃ (α₁ + δ₂) (α₂ + β₁) (β₂ + δ₁) :=
  (hasTriangleShape_iff _ _ _ _ _ _).mpr ⟨hvalid,
    by rw [← EuclideanGeometry.oangle_add h1.ne₂₁ h1.ne₃₁ h3.ne₁₂, h1.oangle₁, h3.oangle₂,
      Real.Angle.coe_add],
    by rw [← EuclideanGeometry.oangle_add h2.ne₂₁ h2.ne₃₁ h1.ne₁₂, h2.oangle₁, h1.oangle₂,
      ← Real.Angle.coe_add, add_comm],
    by rw [← EuclideanGeometry.oangle_add h3.ne₂₁ h3.ne₃₁ h2.ne₁₂, h3.oangle₁, h2.oangle₂,
      ← Real.Angle.coe_add, add_comm]⟩

private lemma exists_triangle_of_side_lengths [Nonempty P] {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x < y + z) (hyz : y < z + x) (hzx : z < x + y) :
    ∃ A B C : ℝ, ∃ p₁ p₂ p₃ : P,
      HasTriangleShape p₁ p₂ p₃ A B C ∧
      dist p₁ p₂ = z ∧ dist p₂ p₃ = x ∧ dist p₃ p₁ = y := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by
    rw [Fact.out (p := Module.finrank ℝ V = 2)]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨e, he_norm⟩ : ∃ e : V, ‖e‖ = 1 :=
    ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he_norm
  obtain ⟨p₁⟩ := ‹Nonempty P›
  set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
  set c : ℝ := (y ^ 2 + z ^ 2 - x ^ 2) / (2 * y * z)
  have hden : 0 < 2 * y * z := by positivity
  have hc_lt : c < 1 := (div_lt_one hden).mpr (by nlinarith [sq_nonneg (y - z)])
  have hc_gt : -1 < c := (lt_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (y + z)])
  set A : ℝ := Real.arccos c
  have hA_pos : 0 < A := Real.arccos_pos.mpr hc_lt
  have hA_lt : A < Real.pi := Real.arccos_lt_pi.mpr hc_gt
  have hcosA : Real.cos A = c := Real.cos_arccos hc_gt.le hc_lt.le
  set p₂ : P := z • e +ᵥ p₁
  set p₃ : P := y • o.rotation (A : Real.Angle) e +ᵥ p₁
  have hze : ‖z • e‖ = z := by rw [norm_smul, Real.norm_of_nonneg hz.le, he_norm, mul_one]
  have hye : ‖y • o.rotation (A : Real.Angle) e‖ = y := by
    rw [norm_smul, Real.norm_of_nonneg hy.le, LinearIsometryEquiv.norm_map, he_norm, mul_one]
  have hd12 : dist p₁ p₂ = z := by rw [dist_comm, dist_eq_norm_vsub, vadd_vsub, hze]
  have hd31 : dist p₃ p₁ = y := by rw [dist_eq_norm_vsub, vadd_vsub, hye]
  have hinner_rot : ⟪e, o.rotation (A : Real.Angle) e⟫ = c := by
    rw [o.rotation_apply, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm, real_inner_comm, o.inner_rightAngleRotation_self]
    simp [hcosA]
  have hd23 : dist p₂ p₃ = x := by
    have hsq : dist p₂ p₃ ^ 2 = x ^ 2 := by
      have hvsub : p₂ -ᵥ p₃ = z • e - y • o.rotation (A : Real.Angle) e := by simp [p₂, p₃]
      rw [dist_eq_norm_vsub, hvsub, norm_sub_sq_real, hze, hye, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hinner_rot]
      have hden0 : 2 * y * z ≠ 0 := hden.ne'; dsimp only [c]; field_simp [hden0]; ring
    nlinarith [dist_nonneg (x := p₂) (y := p₃)]
  have hoA : ∡ p₂ p₁ p₃ = (A : Real.Angle) := by
    change o.oangle (p₂ -ᵥ p₁) (p₃ -ᵥ p₁) = (A : Real.Angle)
    simp only [p₂, p₃, vadd_vsub]
    rw [o.oangle_smul_left_of_pos _ _ hz, o.oangle_smul_right_of_pos _ _ hy,
      o.oangle_rotation_self_right he_ne]
  have hsign1 : (∡ p₂ p₁ p₃).sign = 1 := by
    rw [hoA, Real.Angle.sign, Real.Angle.sin_coe]
    exact sign_pos (Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt)
  have h12 : p₁ ≠ p₂ := fun h ↦ by rw [h, dist_self] at hd12; linarith
  have h23 : p₂ ≠ p₃ := fun h ↦ by rw [h, dist_self] at hd23; linarith
  have h31 : p₃ ≠ p₁ := fun h ↦ by rw [h, dist_self] at hd31; linarith
  have hsign2 : (∡ p₃ p₂ p₁).sign = 1 := by rw [← EuclideanGeometry.oangle_rotate_sign, hsign1]
  have hsign3 : (∡ p₁ p₃ p₂).sign = 1 := by rw [← EuclideanGeometry.oangle_rotate_sign, hsign2]
  have hA_eq : ∠ p₂ p₁ p₃ = A := by
    rw [EuclideanGeometry.angle_eq_abs_oangle_toReal h12.symm h31, hoA,
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hA_lt.le⟩,
      abs_of_pos hA_pos]
  have hposB := (Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr hsign2).1
  have hposC := (Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr hsign3).1
  have hB_eq : ∠ p₃ p₂ p₁ = (∡ p₃ p₂ p₁).toReal := by
    rw [EuclideanGeometry.angle_eq_abs_oangle_toReal h23.symm h12, abs_of_pos hposB]
  have hC_eq : ∠ p₁ p₃ p₂ = (∡ p₁ p₃ p₂).toReal := by
    rw [EuclideanGeometry.angle_eq_abs_oangle_toReal h31.symm h23, abs_of_pos hposC]
  refine ⟨A, ∠ p₃ p₂ p₁, ∠ p₁ p₃ p₂, p₁, p₂, p₃, (hasTriangleShape_iff _ _ _ _ _ _).mpr
    ⟨mkValid hA_pos (hB_eq ▸ hposB) (hC_eq ▸ hposC) ?_, hoA,
      by rw [hB_eq, Real.Angle.coe_toReal], by rw [hC_eq, Real.Angle.coe_toReal]⟩, hd12, hd23, hd31⟩
  linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi p₁ h23, hA_eq]

private lemma exists_four_ring_ez {O P₀ : P} (h0 : P₀ ≠ O)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ)
    (hv0 : IsValidTriangleAngles a₀ b₀ c₀) (hv1 : IsValidTriangleAngles a₁ b₁ c₁)
    (hv2 : IsValidTriangleAngles a₂ b₂ c₂) (hv3 : IsValidTriangleAngles a₃ b₃ c₃)
    (hs : c₀ + c₁ + c₂ + c₃ = 2 * Real.pi)
    (hp : ∃ σ : Equiv.Perm (Fin 4),
      ∀ i : Fin 4, ![a₀, a₁, a₂, a₃] i = ![b₀, b₁, b₂, b₃] (σ i)) :
    ∃ Q₁ Q₂ Q₃ : P,
      HasTriangleShape P₀ Q₁ O a₀ b₀ c₀ ∧ HasTriangleShape Q₁ Q₂ O a₁ b₁ c₁ ∧
      HasTriangleShape Q₂ Q₃ O a₂ b₂ c₂ ∧ HasTriangleShape Q₃ P₀ O a₃ b₃ c₃ := by
  let a : Fin 4 → ℝ := ![a₀, a₁, a₂, a₃]; let b : Fin 4 → ℝ := ![b₀, b₁, b₂, b₃]
  let c : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
  have hvalid : ∀ i : Fin 4, IsValidTriangleAngles (a i) (b i) (c i) := fun i ↦ by
    fin_cases i <;> assumption
  obtain ⟨_, _, U, ⟨hU0, hU⟩, _⟩ := ez_holonomy (by omega : 0 < 4) h0 hvalid
    (by rw [holonomyAngle_def, Fin.sum_univ_four]; exact hs) hp
  have h0' : U 0 = P₀ := hU0
  exact ⟨U 1, U 2, U 3, by simpa [h0', a, b, c] using hU 0, hU 1, hU 2,
    by simpa [h0', a, b, c] using hU 3⟩

/-! ### 1. Exponential Circle Packings and Two-Shape Six-Rings -/

/-- Any two valid triangle shapes `\Delta(A, B, C)` and `\Delta(D, E, F)` assemble uniquely into a
closed six-triangle ring around a vertex `O` starting from any initial spoke `P₀ ≠ O`. -/
theorem two_shape_six_ring_exists {A B C D E F : ℝ}
    (hABC : IsValidTriangleAngles A B C) (hDEF : IsValidTriangleAngles D E F)
    {O P₀ : P} (h0 : P₀ ≠ O) :
    ∃! Q : Fin 6 → P, Q 0 = P₀ ∧
      HasTriangleShape (Q 0) (Q 1) O B C A ∧ HasTriangleShape (Q 1) (Q 2) O D E F ∧
      HasTriangleShape (Q 2) (Q 3) O C A B ∧ HasTriangleShape (Q 3) (Q 4) O E F D ∧
      HasTriangleShape (Q 4) (Q 5) O A B C ∧ HasTriangleShape (Q 5) (Q 0) O F D E := by
  let a : Fin 6 → ℝ := ![B, D, C, E, A, F]; let b : Fin 6 → ℝ := ![C, E, A, F, B, D]
  let c : Fin 6 → ℝ := ![A, F, B, D, C, E]
  have hvalid : ∀ i : Fin 6, IsValidTriangleAngles (a i) (b i) (c i) := fun i ↦ by
    fin_cases i
    · exact hABC.cyclic
    · exact hDEF
    · exact hABC.cyclic.cyclic
    · exact hDEF.cyclic
    · exact hABC
    · exact hDEF.cyclic.cyclic
  obtain ⟨_, _, Q, ⟨hQ0, hQ⟩, huniq⟩ := ez_holonomy (by omega : 0 < 6) h0 hvalid
    (by
      rw [holonomyAngle_def, Fin.sum_univ_six]; dsimp [c]
      linarith [hABC.sum_eq_pi, hDEF.sum_eq_pi])
    ⟨Equiv.addRight (4 : Fin 6), fun i ↦ by fin_cases i <;> rfl⟩
  refine ⟨Q, ⟨hQ0, hQ 0, hQ 1, hQ 2, hQ 3, hQ 4, hQ 5⟩, ?_⟩
  rintro Q' ⟨hQ'0, h0', h1', h2', h3', h4', h5'⟩
  exact huniq Q' ⟨hQ'0, fun i ↦ by fin_cases i <;> assumption⟩

/-- For any positive radii parameters `a, b > 0`, there exist valid triangle shapes realized by
Euclidean triangles with side lengths `(1 + a, a + b, b + 1)` and `(b + a b, a + a b, a + b)`
(corresponding to mutually tangent circles of radii `1, a, b, a b`), which consequently assemble
into a closed six-triangle ring around any vertex. -/
theorem exp_circle_packing_triangles_exist [Nonempty P] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A B C D E F : ℝ,
      IsValidTriangleAngles A B C ∧ IsValidTriangleAngles D E F ∧
      (∃ p₁ p₂ p₃ : P, HasTriangleShape p₁ p₂ p₃ A B C ∧
        dist p₁ p₂ = 1 + a ∧ dist p₂ p₃ = a + b ∧ dist p₃ p₁ = b + 1) ∧
      (∃ q₁ q₂ q₃ : P, HasTriangleShape q₁ q₂ q₃ D E F ∧
        dist q₁ q₂ = b + a * b ∧ dist q₃ q₁ = a + a * b ∧ dist q₂ q₃ = a + b) ∧
      (∀ (O P₀ : P), P₀ ≠ O →
        ∃! Q : Fin 6 → P, Q 0 = P₀ ∧
          HasTriangleShape (Q 0) (Q 1) O B C A ∧ HasTriangleShape (Q 1) (Q 2) O D E F ∧
          HasTriangleShape (Q 2) (Q 3) O C A B ∧ HasTriangleShape (Q 3) (Q 4) O E F D ∧
          HasTriangleShape (Q 4) (Q 5) O A B C ∧ HasTriangleShape (Q 5) (Q 0) O F D E) := by
  obtain ⟨A, B, C, p₁, p₂, p₃, hABC, h12, h23, h31⟩ :=
    exists_triangle_of_side_lengths (P := P) (x := a + b) (y := b + 1) (z := 1 + a)
      (by positivity) (by positivity) (by positivity) (by linarith) (by linarith) (by linarith)
  obtain ⟨D, E, F, q₁, q₂, q₃, hDEF, hq12, hq23, hq31⟩ :=
    exists_triangle_of_side_lengths (P := P) (x := a + b) (y := a + a * b) (z := b + a * b)
      (by positivity) (by positivity) (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)
  exact ⟨A, B, C, D, E, F, hABC.valid, hDEF.valid, ⟨p₁, p₂, p₃, hABC, h12, h23, h31⟩,
    ⟨q₁, q₂, q₃, hDEF, hq12, hq31, hq23⟩,
    fun O P₀ h0 ↦ two_shape_six_ring_exists hABC.valid hDEF.valid h0⟩

/-! ### 2. Orthocenter and Circumcenter Diagrams -/

/-- Holonomy construction of the orthocenter diagram of an acute triangle with angles
`(a + c, a + b, b + c)` where `a, b, c > 0` and `a + b + c = \pi / 2`. The central point `H`
coincides with `Affine.Triangle.orthocenter`. -/
theorem orthocenter_diagram_exists {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / 2)
    {V₁ V₂ V₃ : P} (hV : HasTriangleShape V₁ V₂ V₃ (a + c) (a + b) (b + c)) :
    ∃ H F₁ F₂ F₃ : P,
      HasTriangleShape V₁ F₃ H c (Real.pi / 2) (a + b) ∧
      HasTriangleShape F₃ V₂ H (Real.pi / 2) b (a + c) ∧
      HasTriangleShape V₂ F₁ H a (Real.pi / 2) (b + c) ∧
      HasTriangleShape F₁ V₃ H (Real.pi / 2) c (a + b) ∧
      HasTriangleShape V₃ F₂ H b (Real.pi / 2) (a + c) ∧
      HasTriangleShape F₂ V₁ H (Real.pi / 2) a (b + c) ∧
      Sbtw ℝ V₁ F₃ V₂ ∧ Sbtw ℝ V₂ F₁ V₃ ∧ Sbtw ℝ V₃ F₂ V₁ ∧
      H = hV.toTriangle.orthocenter := by
  have hV' : HasTriangleShape V₁ V₂ V₃ (c + a) (b + a) (c + b) := by simpa [add_comm] using hV
  obtain ⟨H, F₁, F₂, F₃, ht0, ht1, ht2, ht3, ht4, ht5, hsb3, hsb1, hsb2⟩ :=
    exists_six_subdivided_on_triangle c (Real.pi / 2) (a + b) (Real.pi / 2) b (a + c)
      a (Real.pi / 2) (b + c) (Real.pi / 2) c (a + b)
      b (Real.pi / 2) (a + c) (Real.pi / 2) a (b + c) hV'
      (mkValid hc (by linarith) (by linarith) (by linarith))
      (mkValid (by linarith) hb (by linarith) (by linarith))
      (mkValid ha (by linarith) (by linarith) (by linarith))
      (mkValid (by linarith) hc (by linarith) (by linarith))
      (mkValid hb (by linarith) (by linarith) (by linarith))
      (mkValid (by linarith) ha (by linarith) (by linarith))
      (by linarith) ⟨Equiv.addRight (3 : Fin 6), fun i ↦ by fin_cases i <;> rfl⟩
      (by ring) (by ring) (by ring)
  have hF3HV3 : Sbtw ℝ F₃ H V₃ := sbtw_of_oangle_add_eq_pi ht1.ne₁₃ ht2.ne₂₃ ht3.ne₂₃
    (by rw [← EuclideanGeometry.oangle_add ht1.ne₁₃ ht1.ne₂₃ ht2.ne₂₃, ht1.oangle₃, ht2.oangle₃,
      ← Real.Angle.coe_add]) ht3.oangle₃ (by linarith)
  have hF1HV1 : Sbtw ℝ F₁ H V₁ := sbtw_of_oangle_add_eq_pi ht3.ne₁₃ ht4.ne₂₃ ht5.ne₂₃
    (by rw [← EuclideanGeometry.oangle_add ht3.ne₁₃ ht3.ne₂₃ ht4.ne₂₃, ht3.oangle₃, ht4.oangle₃,
      ← Real.Angle.coe_add]) ht5.oangle₃ (by linarith)
  have hmem2 : H ∈ hV.toTriangle.altitude 2 :=
    mem_altitude_of_perp_sbtw hV.toTriangle (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)
      (by simpa using hF3HV3) (by simpa using hsb3) (by simpa using ht0.angle₂)
  have hmem0 : H ∈ hV.toTriangle.altitude 0 :=
    mem_altitude_of_perp_sbtw hV.toTriangle (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
      (by simpa using hF1HV1) (by simpa using hsb1) (by simpa using ht2.angle₂)
  exact ⟨H, F₁, F₂, F₃, ht0, ht1, ht2, ht3, ht4, ht5, hsb3, hsb1, hsb2,
    Affine.Triangle.eq_orthocenter_of_forall_mem_altitude (by decide : (0 : Fin 3) ≠ 2) hmem0 hmem2⟩

/-- Holonomy construction of the circumcenter diagram of an acute triangle with angles
`(a + c, a + b, b + c)` where `a, b, c > 0` and `a + b + c = \pi / 2`. The central point `O`
coincides with `Affine.Simplex.circumcenter`, the feet are edge midpoints, and the central angles
satisfy the Inscribed Angle Theorem. -/
theorem circumcenter_diagram_exists {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = Real.pi / 2)
    {V₁ V₂ V₃ : P} (hV : HasTriangleShape V₁ V₂ V₃ (a + c) (a + b) (b + c)) :
    ∃ O M₁ M₂ M₃ : P,
      HasTriangleShape V₁ M₃ O a (Real.pi / 2) (b + c) ∧
      HasTriangleShape M₃ V₂ O (Real.pi / 2) a (b + c) ∧
      HasTriangleShape V₂ M₁ O b (Real.pi / 2) (a + c) ∧
      HasTriangleShape M₁ V₃ O (Real.pi / 2) b (a + c) ∧
      HasTriangleShape V₃ M₂ O c (Real.pi / 2) (a + b) ∧
      HasTriangleShape M₂ V₁ O (Real.pi / 2) c (a + b) ∧
      M₃ = midpoint ℝ V₁ V₂ ∧ M₁ = midpoint ℝ V₂ V₃ ∧ M₂ = midpoint ℝ V₃ V₁ ∧
      dist O V₁ = dist O V₂ ∧ dist O V₂ = dist O V₃ ∧
      O = hV.toTriangle.circumcenter ∧
      ∠ V₁ O V₂ = 2 * ∠ V₁ V₃ V₂ ∧ ∠ V₂ O V₃ = 2 * ∠ V₂ V₁ V₃ ∧ ∠ V₃ O V₁ = 2 * ∠ V₃ V₂ V₁ := by
  obtain ⟨O, M₁, M₂, M₃, ht0, ht1, ht2, ht3, ht4, ht5, hsb3, hsb1, hsb2⟩ :=
    exists_six_subdivided_on_triangle a (Real.pi / 2) (b + c) (Real.pi / 2) a (b + c)
      b (Real.pi / 2) (a + c) (Real.pi / 2) b (a + c)
      c (Real.pi / 2) (a + b) (Real.pi / 2) c (a + b) hV
      (mkValid ha (by linarith) (by linarith) (by linarith))
      (mkValid (by linarith) ha (by linarith) (by linarith))
      (mkValid hb (by linarith) (by linarith) (by linarith))
      (mkValid (by linarith) hb (by linarith) (by linarith))
      (mkValid hc (by linarith) (by linarith) (by linarith))
      (mkValid (by linarith) hc (by linarith) (by linarith))
      (by linarith)
      ⟨⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩,
        fun i ↦ by fin_cases i <;> rfl⟩
      (by ring) (by ring) (by ring)
  have heq_side : ∀ {X M Y : P} {α γ : ℝ},
      HasTriangleShape X M O α (Real.pi / 2) γ → HasTriangleShape M Y O (Real.pi / 2) α γ →
      Sbtw ℝ X M Y → dist O X = dist O Y ∧ M = midpoint ℝ X Y := by
    intro X M Y α γ hL hR hsb
    have hMO := hL.dist_eq_mul_sin_div_sin; have hYO := hR.dist_eq_mul_sin_div_sin
    have hXM := hL.cyclic.cyclic.dist_eq_mul_sin_div_sin
    have hMY := hR.cyclic.cyclic.dist_eq_mul_sin_div_sin
    have hsinα := hL.valid.sin_ne_zero₁
    have hdXY : dist O X = dist O Y := by
      rw [Real.sin_pi_div_two] at hMO hYO
      rw [dist_comm O X, dist_comm O Y, hYO, hMO]; field_simp [hsinα]
    have hdM : dist X M = dist M Y := by
      rw [Real.sin_pi_div_two] at hMY hMO
      rw [hXM, hMY, dist_comm O M, hMO, ← hdXY, dist_comm X O]; field_simp [hsinα]
    exact ⟨hdXY, sbtw_eq_midpoint_of_dist_eq hsb hdM⟩
  obtain ⟨hd12, hM3⟩ := heq_side ht0 ht1 hsb3
  obtain ⟨hd23, hM1⟩ := heq_side ht2 ht3 hsb1
  obtain ⟨_, hM2⟩ := heq_side ht4 ht5 hsb2
  have hcirc : O = hV.toTriangle.circumcenter := by
    have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ V = 2)]; omega)
    refine Affine.Simplex.eq_circumcenter_of_dist_eq hV.toTriangle
      (by rw [hV.toTriangle.affineSpan_eq_top Fact.out]; exact AffineSubspace.mem_top ℝ V O)
      (r := dist O V₁) (fun i ↦ ?_)
    fin_cases i
    · simp [dist_comm]
    · simp only [Fin.mk_one, HasTriangleShape.toTriangle_points_one]; rw [dist_comm, ← hd12]
    · simp only [Fin.reduceFinMk, HasTriangleShape.toTriangle_points_two]
      rw [dist_comm, ← hd23, ← hd12]
  have hinsc : ∀ {X M Y : P} {α γ : ℝ},
      HasTriangleShape X M O α (Real.pi / 2) γ → HasTriangleShape M Y O (Real.pi / 2) α γ →
      0 < γ → 2 * γ < Real.pi → ∠ X O Y = 2 * γ := by
    intro X M Y α γ hL hR hγ0 hγpi
    have ho : ∡ X O Y = ((2 * γ : ℝ) : Real.Angle) := by
      rw [← EuclideanGeometry.oangle_add hL.ne₁₃ hL.ne₂₃ hR.ne₂₃, hL.oangle₃, hR.oangle₃,
        ← Real.Angle.coe_add, two_mul]
    rw [EuclideanGeometry.angle_eq_abs_oangle_toReal hL.ne₁₃ hR.ne₂₃, ho,
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hγpi.le⟩,
      abs_of_pos (by linarith)]
  exact ⟨O, M₁, M₂, M₃, ht0, ht1, ht2, ht3, ht4, ht5, hM3, hM1, hM2, hd12, hd23, hcirc,
    by rw [hV.angle₃]; exact hinsc ht0 ht1 (by linarith) (by linarith),
    by rw [hV.angle₁]; exact hinsc ht2 ht3 (by linarith) (by linarith),
    by rw [hV.angle₂]; exact hinsc ht4 ht5 (by linarith) (by linarith)⟩

/-! ### 3. Isogonal Conjugates -/

/-- Existence and uniqueness of the isogonal conjugate diagram: if `(V_A, V_B, V_C)` is subdivided
around `Q` into three triangles with corner angles `(a₁, a₂)`, `(b₁, b₂)`, `(c₁, c₂)` summing to
`\pi`, then there exists a unique point `Q'` giving the reflected corner angles
`(c₂, b₁)`, `(a₂, c₁)`, `(b₂, a₁)`. -/
theorem isogonal_conjugate_diagram_exists {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = Real.pi) {V_A V_B V_C Q : P}
    (h1 : HasTriangleShape V_A V_B Q a₁ a₂ (Real.pi - a₁ - a₂))
    (h2 : HasTriangleShape V_B V_C Q b₁ b₂ (Real.pi - b₁ - b₂))
    (h3 : HasTriangleShape V_C V_A Q c₁ c₂ (Real.pi - c₁ - c₂)) :
    ∃! Q' : P,
      HasTriangleShape V_A V_B Q' c₂ b₁ (Real.pi - c₂ - b₁) ∧
      HasTriangleShape V_B V_C Q' a₂ c₁ (Real.pi - a₂ - c₁) ∧
      HasTriangleShape V_C V_A Q' b₂ a₁ (Real.pi - b₂ - a₁) := by
  have hprod : Real.sin a₁ * Real.sin b₁ * Real.sin c₁ =
      Real.sin a₂ * Real.sin b₂ * Real.sin c₂ := by
    have hloop : dist V_A Q = (Real.sin c₁ / Real.sin c₂) *
        ((Real.sin b₁ / Real.sin b₂) * ((Real.sin a₁ / Real.sin a₂) * dist V_A Q)) := by
      rw [← h1.dist_eq_mul_sin_div_sin, ← h2.dist_eq_mul_sin_div_sin, ← h3.dist_eq_mul_sin_div_sin]
    have hfac : (Real.sin c₁ / Real.sin c₂) * (Real.sin b₁ / Real.sin b₂) *
        (Real.sin a₁ / Real.sin a₂) = 1 := by
      rcases mul_eq_zero.mp (show ((Real.sin c₁ / Real.sin c₂) * (Real.sin b₁ / Real.sin b₂) *
          (Real.sin a₁ / Real.sin a₂) - 1) * dist V_A Q = 0 by linarith) with h0 | h0
      · linarith
      · exact absurd h0 (dist_ne_zero.mpr h1.ne₁₃)
    have hs1 := h1.valid.sin_ne_zero₂; have hs2 := h2.valid.sin_ne_zero₂
    have hs3 := h3.valid.sin_ne_zero₂; field_simp [hs1, hs2, hs3] at hfac; linarith
  let a' : Fin 3 → ℝ := ![c₂, a₂, b₂]; let b' : Fin 3 → ℝ := ![b₁, c₁, a₁]
  let c' : Fin 3 → ℝ := ![Real.pi - c₂ - b₁, Real.pi - a₂ - c₁, Real.pi - b₂ - a₁]
  have hvalid : ∀ i : Fin 3, IsValidTriangleAngles (a' i) (b' i) (c' i) := fun i ↦ by
    fin_cases i <;> exact mkValid (by dsimp [a']; linarith) (by dsimp [b']; linarith)
      (by dsimp [c']; linarith) (by dsimp [a', b', c']; linarith)
  obtain ⟨W, ⟨_, hW⟩, _⟩ := exists_unique_triangle_ring_of_holonomy (by omega : 0 < 3) h1.ne₁₃
    hvalid (by rw [holonomyAngle_def, Fin.sum_univ_three]; dsimp [c']; linarith)
    (by rw [holonomyScale_eq_one_iff (fun i ↦ (hvalid i).sin_ne_zero₂), Fin.prod_univ_three,
      Fin.prod_univ_three]; dsimp [a', b']; linarith)
  have hVouter := hasTriangleShape_outer_of_three_ring h1 h2 h3
    (mkValid (by linarith) (by linarith) (by linarith) (by linarith))
  have hWouter : HasTriangleShape (W 0) (W 1) (W 2) (a₁ + c₂) (a₂ + b₁) (b₂ + c₁) := by
    simpa [a', b', add_comm] using hasTriangleShape_outer_of_three_ring (hW 0) (hW 1) (hW 2)
      (by dsimp [a', b']; exact mkValid (by linarith) (by linarith) (by linarith) (by linarith))
  obtain ⟨r, hr, θ, hf0, hf1, hf2⟩ := exists_directSim_of_hasTriangleShape hWouter hVouter
  let Q' : P := directSim r θ (W 0) V_A Q
  have hQ'0 : HasTriangleShape V_A V_B Q' c₂ b₁ (Real.pi - c₂ - b₁) := by
    simpa [Q', hf0, hf1, a', b', c'] using directSim_hasTriangleShape hr θ (W 0) V_A (hW 0)
  refine ⟨Q', ⟨hQ'0, ?_, ?_⟩, fun Q'' hQ'' ↦ hasTriangleShape_unique₃ hQ''.1 hQ'0⟩
  · simpa [Q', hf1, hf2, a', b', c'] using directSim_hasTriangleShape hr θ (W 0) V_A (hW 1)
  · simpa [Q', hf2, hf0, a', b', c'] using directSim_hasTriangleShape hr θ (W 0) V_A (hW 2)

/-! ### 4. Cyclic Quadrilateral: Drawn-Diagram Counterexample and Repaired Theorem -/

private lemma side_ratio_isosceles_pair {O V₁ V₂ V₃ : P} {α β : ℝ}
    (h1 : HasTriangleShape V₁ V₂ O α α (Real.pi - 2 * α))
    (h2 : HasTriangleShape V₂ V₃ O β β (Real.pi - 2 * β)) :
    dist V₂ V₃ / dist V₁ V₂ = Real.cos β / Real.cos α := by
  have hrad2 : dist V₃ O = dist V₂ O := by
    have hd := h2.dist_eq_mul_sin_div_sin; rwa [div_self h2.valid.sin_ne_zero₁, one_mul] at hd
  have hcosα : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h1.valid.pos₁, Real.pi_pos], by linarith [h1.valid.pos₃]⟩).ne'
  have h1_len : dist V₁ V₂ = 2 * Real.cos α * dist O V₂ := by
    rw [h1.cyclic.cyclic.dist_eq_mul_sin_div_sin, Real.sin_pi_sub, Real.sin_two_mul]
    have hs := h1.valid.sin_ne_zero₁; field_simp [hs]
  have h2_len : dist V₂ V₃ = 2 * Real.cos β * dist O V₂ := by
    rw [h2.cyclic.cyclic.dist_eq_mul_sin_div_sin, Real.sin_pi_sub, Real.sin_two_mul,
      dist_comm O V₃, hrad2, dist_comm V₂ O]
    have hs := h2.valid.sin_ne_zero₁; field_simp [hs]
  have hdO2 := dist_ne_zero.mpr h1.ne₃₂; rw [h2_len, h1_len]; field_simp [hcosα, hdO2]

private lemma side_ratio_chord_pair {X W₁ W₂ W₃ : P} {a b c d : ℝ}
    (hsum : a + b + c + d = Real.pi)
    (h1 : HasTriangleShape W₁ W₂ X d b (a + c)) (h2 : HasTriangleShape W₂ W₃ X a c (b + d)) :
    dist W₂ W₃ / dist W₁ W₂ = Real.sin d / Real.sin c := by
  have h2s := h2.cyclic.dist_eq_mul_sin_div_sin
  rw [show b + d = Real.pi - (a + c) by linarith, Real.sin_pi_sub] at h2s
  have hsac := h1.valid.sin_ne_zero₃; have hsd := h1.valid.sin_ne_zero₁
  have hsc := h2.valid.sin_ne_zero₂; have hdX2 := dist_ne_zero.mpr h1.ne₃₂
  have h2_len : dist W₂ W₃ = (Real.sin (a + c) / Real.sin c) * dist X W₂ := by
    rw [dist_comm W₂ W₃]; field_simp [hsac, hsc] at h2s ⊢; linarith
  rw [h2_len, h1.cyclic.cyclic.dist_eq_mul_sin_div_sin]; field_simp [hsac, hsd, hsc, hdX2]

/-- Repaired cyclic-quadrilateral gluing theorem: for all `a, b, c, d ∈ (0, \pi / 2)` with
`a + b + c + d = \pi` and any center `O` and initial vertex `V₁ ≠ O`, there exist `V₂, V₃, V₄, X`
such that the repaired front (around circumcenter `O` with central angles `2a, 2b, 2c, 2d`) and
repaired back (around diagonal intersection `X` with shapes `\Delta(b, d, a+c)`,
`\Delta(c, a, b+d)`, `\Delta(d, b, a+c)`, `\Delta(a, c, b+d)`) share the exact same vertices
`V₁, V₂, V₃, V₄`, have side ratios `\sin b / \sin a`, `\sin c / \sin a`, `\sin d / \sin a`, and
satisfy the inscribed-angle equalities for all four chords. -/
theorem chopsticks_repaired_cyclic_quadrilateral {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha' : a < Real.pi / 2) (hb' : b < Real.pi / 2)
    (hc' : c < Real.pi / 2) (hd' : d < Real.pi / 2)
    (hsum : a + b + c + d = Real.pi) {O V₁ : P} (h0 : V₁ ≠ O) :
    ∃ V₂ V₃ V₄ X : P,
      HasTriangleShape V₁ V₂ O (Real.pi / 2 - a) (Real.pi / 2 - a) (2 * a) ∧
      HasTriangleShape V₂ V₃ O (Real.pi / 2 - b) (Real.pi / 2 - b) (2 * b) ∧
      HasTriangleShape V₃ V₄ O (Real.pi / 2 - c) (Real.pi / 2 - c) (2 * c) ∧
      HasTriangleShape V₄ V₁ O (Real.pi / 2 - d) (Real.pi / 2 - d) (2 * d) ∧
      dist O V₁ = dist O V₂ ∧ dist O V₂ = dist O V₃ ∧ dist O V₃ = dist O V₄ ∧
      HasTriangleShape V₁ V₂ X b d (a + c) ∧ HasTriangleShape V₂ V₃ X c a (b + d) ∧
      HasTriangleShape V₃ V₄ X d b (a + c) ∧ HasTriangleShape V₄ V₁ X a c (b + d) ∧
      Sbtw ℝ V₁ X V₃ ∧ Sbtw ℝ V₂ X V₄ ∧
      dist V₂ V₃ / dist V₁ V₂ = Real.sin b / Real.sin a ∧
      dist V₃ V₄ / dist V₁ V₂ = Real.sin c / Real.sin a ∧
      dist V₄ V₁ / dist V₁ V₂ = Real.sin d / Real.sin a ∧
      ∠ V₁ V₃ V₂ = a ∧ ∠ V₁ V₄ V₂ = a ∧ ∠ V₂ V₄ V₃ = b ∧ ∠ V₂ V₁ V₃ = b ∧
      ∠ V₃ V₁ V₄ = c ∧ ∠ V₃ V₂ V₄ = c ∧ ∠ V₄ V₂ V₁ = d ∧ ∠ V₄ V₃ V₁ = d := by
  obtain ⟨V₂, V₃, V₄, hf0, hf1, hf2, hf3⟩ := exists_four_ring_ez h0
    (Real.pi / 2 - a) (Real.pi / 2 - a) (2 * a) (Real.pi / 2 - b) (Real.pi / 2 - b) (2 * b)
    (Real.pi / 2 - c) (Real.pi / 2 - c) (2 * c) (Real.pi / 2 - d) (Real.pi / 2 - d) (2 * d)
    (mkValid (by linarith) (by linarith) (by linarith) (by linarith))
    (mkValid (by linarith) (by linarith) (by linarith) (by linarith))
    (mkValid (by linarith) (by linarith) (by linarith) (by linarith))
    (mkValid (by linarith) (by linarith) (by linarith) (by linarith))
    (by linarith) ⟨Equiv.refl _, fun _ ↦ rfl⟩
  have hisos : ∀ {X Y : P} {θ : ℝ},
      HasTriangleShape X Y O (Real.pi / 2 - θ) (Real.pi / 2 - θ) (2 * θ) →
      dist O X = dist O Y ∧ dist X Y = 2 * Real.sin θ * dist O X := by
    intro X Y θ h
    have hrad : dist Y O = dist X O := by
      have hd := h.dist_eq_mul_sin_div_sin; rwa [div_self h.valid.sin_ne_zero₁, one_mul] at hd
    have hc0 : Real.cos θ ≠ 0 := by
      have := h.valid.sin_ne_zero₁; rwa [Real.sin_pi_div_two_sub] at this
    refine ⟨by simpa [dist_comm] using hrad.symm, ?_⟩
    rw [h.cyclic.cyclic.dist_eq_mul_sin_div_sin, Real.sin_pi_div_two_sub, Real.sin_two_mul,
      dist_comm O Y, hrad, dist_comm X O]; field_simp [hc0]
  obtain ⟨hr12, hl12⟩ := hisos hf0; obtain ⟨hr23, hl23⟩ := hisos hf1
  obtain ⟨hr34, hl34⟩ := hisos hf2; obtain ⟨_, hl41⟩ := hisos hf3
  have hdO1 := dist_ne_zero.mpr h0.symm
  have hsa := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have hsb := (Real.sin_pos_of_pos_of_lt_pi hb (by linarith)).ne'
  have hratio_ba : dist V₂ V₃ / dist V₁ V₂ = Real.sin b / Real.sin a := by
    rw [hl23, hl12, ← hr12]; field_simp [hdO1, hsa]
  have hratio_ca : dist V₃ V₄ / dist V₁ V₂ = Real.sin c / Real.sin a := by
    rw [hl34, hl12, ← hr23, ← hr12]; field_simp [hdO1, hsa]
  have hratio_da : dist V₄ V₁ / dist V₁ V₂ = Real.sin d / Real.sin a := by
    rw [hl41, hl12, ← hr34, ← hr23, ← hr12]; field_simp [hdO1, hsa]
  obtain ⟨W₂, W₃, W₄, hw0, hw1, hw2, hw3⟩ := exists_four_ring_ez h0
    b d (a + c) c a (b + d) d b (a + c) a c (b + d)
    (mkValid hb hd (by linarith) (by linarith)) (mkValid hc ha (by linarith) (by linarith))
    (mkValid hd hb (by linarith) (by linarith)) (mkValid ha hc (by linarith) (by linarith))
    (by linarith) ⟨Equiv.addRight (2 : Fin 4), fun i ↦ by fin_cases i <;> rfl⟩
  have hback_tri : ∀ {P₁ P₂ P₃ : P} {α β γ δ : ℝ},
      0 < α → 0 < β → 0 < γ → 0 < δ → α + β + γ + δ = Real.pi →
      HasTriangleShape P₁ P₂ O β δ (α + γ) → HasTriangleShape P₂ P₃ O γ α (β + δ) →
      HasTriangleShape P₁ P₂ P₃ β (γ + δ) α := by
    intro P₁ P₂ P₃ α β γ δ hα hβ hγ hδ hs hA hB
    have hsb := sbtw_of_oangle_add_eq_pi hA.ne₁₃ hA.ne₂₃ hB.ne₂₃ hA.oangle₃ hB.oangle₃ (by linarith)
    exact (hasTriangleShape_iff _ _ _ _ _ _).mpr ⟨mkValid hβ (by linarith) hα (by linarith),
      by rw [← hsb.oangle_eq_right, hA.oangle₁],
      by rw [← EuclideanGeometry.oangle_add hB.ne₂₁ hB.ne₃₁ hA.ne₁₂, hB.oangle₁, hA.oangle₂,
        Real.Angle.coe_add],
      by rw [← hsb.symm.oangle_eq_left, hB.oangle₂]⟩
  have hfront_tri : ∀ {P₁ P₂ P₃ : P} {α β γ δ : ℝ},
      0 < α → 0 < β → 0 < γ → 0 < δ → α + β + γ + δ = Real.pi →
      HasTriangleShape P₁ P₂ O (Real.pi / 2 - α) (Real.pi / 2 - α) (2 * α) →
      HasTriangleShape P₂ P₃ O (Real.pi / 2 - β) (Real.pi / 2 - β) (2 * β) →
      dist P₂ P₃ / dist P₁ P₂ = Real.sin β / Real.sin α →
      HasTriangleShape P₁ P₂ P₃ β (γ + δ) α := by
    intro P₁ P₂ P₃ α β γ δ hα hβ hγ hδ hs hA hB hrat
    set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
    have ho2 : ∡ P₃ P₂ P₁ = ((γ + δ : ℝ) : Real.Angle) := by
      rw [← EuclideanGeometry.oangle_add hB.ne₂₁ hB.ne₃₁ hA.ne₁₂, hB.oangle₁, hA.oangle₂,
        ← Real.Angle.coe_add]; congr 1; linarith
    have hrot := (o.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
      (vsub_ne_zero.mpr hB.ne₂₁) (vsub_ne_zero.mpr hA.ne₁₂) ((γ + δ : ℝ) : Real.Angle)).mp ho2
    have hnorm_rat : ‖P₁ -ᵥ P₂‖ / ‖P₃ -ᵥ P₂‖ = Real.sin α / Real.sin β := by
      rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm P₃ P₂]
      have h12 := dist_ne_zero.mpr hA.ne₁₂; have h23 := dist_ne_zero.mpr hB.ne₁₂
      have hsα := (Real.sin_pos_of_pos_of_lt_pi hα (by linarith)).ne'
      have hsβ := (Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)).ne'
      field_simp [h12, h23, hsα, hsβ] at hrat ⊢; linarith
    rw [hnorm_rat] at hrot
    exact (hasTriangleShape_of_vsub_eq (mkValid hα hβ (by linarith) (by linarith)) hB.ne₂₁
      hrot).cyclic
  have hW012 := hback_tri ha hb hc hd hsum hw0 hw1
  have hW123 := hback_tri hb hc hd ha (by linarith) hw1 (by simpa [add_comm] using hw2)
  have hV012 := hfront_tri ha hb hc hd hsum hf0 hf1 hratio_ba
  have hV123 := hfront_tri hb hc hd ha (by linarith) hf1 hf2
    (by rw [hl34, hl23, ← hr23, ← hr12]; field_simp [hdO1, hsb])
  obtain ⟨r, hr, θ, hg0, hg1, hg2⟩ := exists_directSim_of_hasTriangleShape hW012 hV012
  let g : P → P := directSim r θ V₁ V₁
  have hg3 : g W₄ = V₄ := by
    have hmap := directSim_hasTriangleShape hr θ V₁ V₁ hW123
    rw [hg1, hg2] at hmap; exact hasTriangleShape_unique₃ hmap hV123
  let X : P := g O
  have hb0 : HasTriangleShape V₁ V₂ X b d (a + c) := by
    simpa [g, X, hg0, hg1] using directSim_hasTriangleShape hr θ V₁ V₁ hw0
  have hb1 : HasTriangleShape V₂ V₃ X c a (b + d) := by
    simpa [g, X, hg1, hg2] using directSim_hasTriangleShape hr θ V₁ V₁ hw1
  have hb2 : HasTriangleShape V₃ V₄ X d b (a + c) := by
    simpa [g, X, hg2, hg3] using directSim_hasTriangleShape hr θ V₁ V₁ hw2
  have hb3 : HasTriangleShape V₄ V₁ X a c (b + d) := by
    simpa [g, X, hg3, hg0] using directSim_hasTriangleShape hr θ V₁ V₁ hw3
  have hX13 := sbtw_of_oangle_add_eq_pi hb0.ne₁₃ hb0.ne₂₃ hb1.ne₂₃ hb0.oangle₃ hb1.oangle₃
    (by linarith)
  have hX24 := sbtw_of_oangle_add_eq_pi hb1.ne₁₃ hb1.ne₂₃ hb2.ne₂₃ hb1.oangle₃ hb2.oangle₃
    (by linarith)
  exact ⟨V₂, V₃, V₄, X, hf0, hf1, hf2, hf3, hr12, hr23, hr34,
    hb0, hb1, hb2, hb3, hX13, hX24, hratio_ba, hratio_ca, hratio_da,
    by rw [← hX13.symm.angle_eq_left, hb1.angle₂], by rw [← hX24.symm.angle_eq_right, hb3.angle₁],
    by rw [← hX24.symm.angle_eq_left, hb2.angle₂], by rw [← hX13.angle_eq_right, hb0.angle₁],
    by rw [← hX13.angle_eq_left, hb3.angle₂], by rw [← hX24.angle_eq_right, hb1.angle₁],
    by rw [← hX24.angle_eq_left, hb0.angle₂], by rw [← hX13.symm.angle_eq_right, hb2.angle₁]⟩

end PlaneGeometry

/-- Concrete counterexample on `ℂ` with `(a, b, c, d) = (\pi/6, \pi/4, \pi/4, \pi/3)` showing that
the front and back quadrilaterals as labeled in the drawn cyclic-quadrilateral figure each exist by
EZ holonomy, have side ratios `\cos b / \cos a` and `\sin d / \sin c` respectively, neither equals
`\sin b / \sin a`, and the two ratios are unequal so the drawn front and back cannot be glued
edge-to-edge. -/
theorem chopsticks_drawn_counterexample :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
    let _ : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩
    let a : ℝ := Real.pi / 6
    let b : ℝ := Real.pi / 4
    let c : ℝ := Real.pi / 4
    let d : ℝ := Real.pi / 3
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a < Real.pi / 2 ∧ b < Real.pi / 2 ∧ c < Real.pi / 2 ∧ d < Real.pi / 2 ∧
    a + b + c + d = Real.pi ∧
    ∃ O V₁ V₂ V₃ V₄ X W₁ W₂ W₃ W₄ : ℂ,
      HasTriangleShape V₁ V₂ O a a (Real.pi - 2 * a) ∧
      HasTriangleShape V₂ V₃ O b b (Real.pi - 2 * b) ∧
      HasTriangleShape V₃ V₄ O c c (Real.pi - 2 * c) ∧
      HasTriangleShape V₄ V₁ O d d (Real.pi - 2 * d) ∧
      HasTriangleShape W₁ W₂ X d b (a + c) ∧ HasTriangleShape W₂ W₃ X a c (b + d) ∧
      HasTriangleShape W₃ W₄ X b d (a + c) ∧ HasTriangleShape W₄ W₁ X c a (b + d) ∧
      dist V₂ V₃ / dist V₁ V₂ = Real.cos b / Real.cos a ∧
      dist V₂ V₃ / dist V₁ V₂ ≠ Real.sin b / Real.sin a ∧
      dist W₂ W₃ / dist W₁ W₂ = Real.sin d / Real.sin c ∧
      dist W₂ W₃ / dist W₁ W₂ ≠ Real.sin b / Real.sin a ∧
      dist V₂ V₃ / dist V₁ V₂ ≠ dist W₂ W₃ / dist W₁ W₂ := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  let _ : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩
  set a : ℝ := Real.pi / 6; set b : ℝ := Real.pi / 4
  set c : ℝ := Real.pi / 4; set d : ℝ := Real.pi / 3
  have hpi := Real.pi_pos
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hd : 0 < d := by positivity
  have ha' : a < Real.pi / 2 := by dsimp [a]; linarith
  have hb' : b < Real.pi / 2 := by dsimp [b]; linarith
  have hc' : c < Real.pi / 2 := by dsimp [c]; linarith
  have hd' : d < Real.pi / 2 := by dsimp [d]; linarith
  have hsum : a + b + c + d = Real.pi := by dsimp [a, b, c, d]; ring
  obtain ⟨V₂, V₃, V₄, hV0, hV1, hV2, hV3⟩ := exists_four_ring_ez (O := (0 : ℂ)) (P₀ := (1 : ℂ))
    one_ne_zero a a (Real.pi - 2 * a) b b (Real.pi - 2 * b)
    c c (Real.pi - 2 * c) d d (Real.pi - 2 * d)
    (mkValid ha ha (by linarith) (by linarith)) (mkValid hb hb (by linarith) (by linarith))
    (mkValid hc hc (by linarith) (by linarith)) (mkValid hd hd (by linarith) (by linarith))
    (by linarith) ⟨Equiv.refl _, fun _ ↦ rfl⟩
  obtain ⟨W₂, W₃, W₄, hW0, hW1, hW2, hW3⟩ := exists_four_ring_ez (O := (0 : ℂ)) (P₀ := (1 : ℂ))
    one_ne_zero d b (a + c) a c (b + d) b d (a + c) c a (b + d)
    (mkValid hd hb (by linarith) (by linarith)) (mkValid ha hc (by linarith) (by linarith))
    (mkValid hb hd (by linarith) (by linarith)) (mkValid hc ha (by linarith) (by linarith))
    (by linarith) ⟨Equiv.addRight (2 : Fin 4), fun i ↦ by fin_cases i <;> rfl⟩
  have hfront := side_ratio_isosceles_pair hV0 hV1
  have hback := side_ratio_chord_pair hsum hW0 hW1
  have hfront_sq : (Real.cos b / Real.cos a) ^ 2 = 2 / 3 := by
    rw [show b = Real.pi / 4 from rfl, show a = Real.pi / 6 from rfl, Real.cos_pi_div_four,
      Real.cos_pi_div_six, div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have hback_sq : (Real.sin d / Real.sin c) ^ 2 = 3 / 2 := by
    rw [show d = Real.pi / 3 from rfl, show c = Real.pi / 4 from rfl, Real.sin_pi_div_three,
      Real.sin_pi_div_four, div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have htarget_sq : (Real.sin b / Real.sin a) ^ 2 = 2 := by
    rw [show b = Real.pi / 4 from rfl, show a = Real.pi / 6 from rfl, Real.sin_pi_div_four,
      Real.sin_pi_div_six, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨ha, hb, hc, hd, ha', hb', hc', hd', hsum,
    0, 1, V₂, V₃, V₄, 0, 1, W₂, W₃, W₄,
    hV0, hV1, hV2, hV3, hW0, hW1, hW2, hW3, hfront, ?_, hback, ?_, ?_⟩
  · rw [hfront]; intro h; have := congrArg (· ^ 2) h; linarith
  · rw [hback]; intro h; have := congrArg (· ^ 2) h; linarith
  · rw [hfront, hback]; intro h; have := congrArg (· ^ 2) h; linarith

end Papers.arxiv_1804_04024

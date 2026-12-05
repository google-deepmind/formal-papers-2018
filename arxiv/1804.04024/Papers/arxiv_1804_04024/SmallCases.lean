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
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter

import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Orientation

/-!
# Small Cases: Bisector Theorem, Morley's Theorem, and Conway's Theorem

Formalizes Sections 2--4 (Theorems 1, 3, and 4; Figures 1--5; `dough.tex` lines 167--296) of
Peter Doyle and Shikhin Sethi, *Conway's doughnuts* (`arXiv:1804.04024v1`): the Bisector Theorem
(`n = 2`), Morley's Theorem (`n = 3`), Conway's Theorem (`n = 4`), Conway's icosahedron, and its
variation relating the central circumcenter to the outer incenter, plus a concrete `30°–60°–90°`
realization on `ℂ`.
-/

public section

namespace Papers.arxiv_1804_04024

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

section SmallCases

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]
  [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-! ### Auxiliary Angle and Holonomy Helpers -/

private lemma mkValid (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : A + B + C = Real.pi) : IsValidTriangleAngles A B C :=
  (isValidTriangleAngles_iff A B C).mpr ⟨hA, hB, hC, h⟩

private lemma oangle_add₂ {v p₁ p₂ p₃ : P} {θ₁ θ₂ : ℝ}
    (h1 : p₁ ≠ v) (h2 : p₂ ≠ v) (h3 : p₃ ≠ v)
    (ha1 : ∡ p₁ v p₂ = (θ₁ : Real.Angle)) (ha2 : ∡ p₂ v p₃ = (θ₂ : Real.Angle)) :
    ∡ p₁ v p₃ = ((θ₁ + θ₂ : ℝ) : Real.Angle) := by
  rw [← EuclideanGeometry.oangle_add h1 h2 h3, ha1, ha2, Real.Angle.coe_add]

private lemma oangle_add₃ {v p₁ p₂ p₃ p₄ : P} {θ₁ θ₂ θ₃ : ℝ}
    (h1 : p₁ ≠ v) (h2 : p₂ ≠ v) (h3 : p₃ ≠ v) (h4 : p₄ ≠ v)
    (ha1 : ∡ p₁ v p₂ = (θ₁ : Real.Angle)) (ha2 : ∡ p₂ v p₃ = (θ₂ : Real.Angle))
    (ha3 : ∡ p₃ v p₄ = (θ₃ : Real.Angle)) :
    ∡ p₁ v p₄ = ((θ₁ + θ₂ + θ₃ : ℝ) : Real.Angle) :=
  oangle_add₂ h1 h3 h4 (oangle_add₂ h1 h2 h3 ha1 ha2) ha3

private lemma oangle_add₄ {v p₁ p₂ p₃ p₄ p₅ : P} {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h1 : p₁ ≠ v) (h2 : p₂ ≠ v) (h3 : p₃ ≠ v) (h4 : p₄ ≠ v) (h5 : p₅ ≠ v)
    (ha1 : ∡ p₁ v p₂ = (θ₁ : Real.Angle)) (ha2 : ∡ p₂ v p₃ = (θ₂ : Real.Angle))
    (ha3 : ∡ p₃ v p₄ = (θ₃ : Real.Angle)) (ha4 : ∡ p₄ v p₅ = (θ₄ : Real.Angle)) :
    ∡ p₁ v p₅ = ((θ₁ + θ₂ + θ₃ + θ₄ : ℝ) : Real.Angle) :=
  oangle_add₂ h1 h4 h5 (oangle_add₃ h1 h2 h3 h4 ha1 ha2 ha3) ha4

private lemma close_outer_ring4 {O V_A V_B X Y : P} {a b γ δ θ α' β' ω : ℝ}
    (hVB : HasTriangleShape V_B X O b γ α') (hMid : HasTriangleShape X Y O δ δ θ)
    (hVA : HasTriangleShape Y V_A O γ a β') (hClose : IsValidTriangleAngles a b ω)
    (hAngleSum : α' + θ + β' + ω = 2 * Real.pi) :
    HasTriangleShape V_A V_B O a b ω := by
  let Q : Fin 4 → P := ![V_B, X, Y, V_A]
  let av : Fin 4 → ℝ := ![b, δ, γ, a]
  let bv : Fin 4 → ℝ := ![γ, δ, a, b]
  let cv : Fin 4 → ℝ := ![α', θ, β', ω]
  exact hasTriangleShape_closing_of_ez_holonomy (O := O) (m := 4) (Q := Q) (a := av) (b := bv)
    (c := cv) (by decide) (by exact hVB.ne₁₃)
    (fun i ↦ by fin_cases i; exacts [hVB.valid, hMid.valid, hVA.valid, hClose])
    (by rw [holonomyAngle_def, Fin.sum_univ_four]; exact hAngleSum)
    ⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap 2 3, fun i ↦ by fin_cases i <;> rfl⟩
    (fun i hi ↦ by fin_cases i; exacts [hVB, hMid, hVA, (by dsimp at hi; omega)])

/-! ### The Bisector Theorem (`n = 2`) -/

/-- For positive angles `a, b, c` summing to `\pi / 2`, there exist points `(V_A, V_B, V_C, I)`
forming a triangle of shape `\Delta(2a, 2b, 2c)` partitioned around `I` into
`\Delta(a, b, c + \pi/2)`, `\Delta(b, c, a + \pi/2)`, and `\Delta(c, a, b + \pi/2)`. -/
theorem bisector_diagram_exists [Nonempty P] {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 2) :
    ∃ V_A V_B V_C I : P,
      HasTriangleShape V_A V_B V_C (2 * a) (2 * b) (2 * c) ∧
      HasTriangleShape V_A V_B I a b (c + Real.pi / 2) ∧
      HasTriangleShape V_B V_C I b c (a + Real.pi / 2) ∧
      HasTriangleShape V_C V_A I c a (b + Real.pi / 2) := by
  have hpi := Real.pi_pos
  obtain ⟨P₀, _, O, hseed⟩ := exists_hasTriangleShape (P := P)
    (mkValid a b (c + Real.pi / 2) ha hb (by linarith) (by linarith))
  let av : Fin 3 → ℝ := ![a, b, c]
  let bv : Fin 3 → ℝ := ![b, c, a]
  let cv : Fin 3 → ℝ := ![c + Real.pi / 2, a + Real.pi / 2, b + Real.pi / 2]
  obtain ⟨_, _, Q, ⟨_, hQ⟩, _⟩ := ez_holonomy (a := av) (b := bv) (c := cv) (by decide : 0 < 3)
    hseed.ne₁₃
    (fun i ↦ by fin_cases i <;> dsimp [av, bv, cv] <;>
      exact mkValid _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
    (by rw [holonomyAngle_def, Fin.sum_univ_three]; dsimp [cv]; linarith)
    ⟨Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2, fun i ↦ by fin_cases i <;> rfl⟩
  have h0 : HasTriangleShape (Q 0) (Q 1) O a b (c + Real.pi / 2) := hQ 0
  have h1 : HasTriangleShape (Q 1) (Q 2) O b c (a + Real.pi / 2) := hQ 1
  have h2 : HasTriangleShape (Q 2) (Q 0) O c a (b + Real.pi / 2) := hQ 2
  refine ⟨Q 0, Q 1, Q 2, O, (hasTriangleShape_iff _ _ _ _ _ _).mpr
    ⟨mkValid (2 * a) (2 * b) (2 * c) (by linarith) (by linarith) (by linarith) (by linarith),
      by simpa [two_mul] using oangle_add₂ h0.ne₂₁ h0.ne₃₁ h2.ne₁₂ h0.oangle₁ h2.oangle₂,
      by simpa [two_mul] using oangle_add₂ h1.ne₂₁ h1.ne₃₁ h0.ne₁₂ h1.oangle₁ h0.oangle₂,
      by simpa [two_mul] using oangle_add₂ h2.ne₂₁ h2.ne₃₁ h1.ne₁₂ h2.oangle₁ h1.oangle₂⟩,
    h0, h1, h2⟩

/-- **Bisector Theorem**: given a triangle `(V_A, V_B, V_C)` of shape `\Delta(2a, 2b, 2c)` with
`a + b + c = \pi / 2`, there is a unique point `I` forming the three angle-bisector subtriangles
around `I`. -/
theorem bisector_theorem {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 2)
    (hABC : HasTriangleShape V_A V_B V_C (2 * a) (2 * b) (2 * c)) :
    ∃! I : P,
      HasTriangleShape V_A V_B I a b (c + Real.pi / 2) ∧
      HasTriangleShape V_B V_C I b c (a + Real.pi / 2) ∧
      HasTriangleShape V_C V_A I c a (b + Real.pi / 2) := by
  have : Nonempty P := ⟨V_A⟩
  obtain ⟨A', B', C', I', hABC', h0', h1', h2'⟩ := bisector_diagram_exists (P := P) ha hb hc hsum
  obtain ⟨r, hr, θ, hA, hB, hC⟩ := exists_directSim_of_hasTriangleShape hABC' hABC
  have h0 : HasTriangleShape V_A V_B (directSim r θ A' V_A I') a b (c + Real.pi / 2) := by
    simpa only [hA, hB] using directSim_hasTriangleShape hr θ A' V_A h0'
  exact ⟨directSim r θ A' V_A I', ⟨h0,
    (by simpa only [hB, hC] using directSim_hasTriangleShape hr θ A' V_A h1'),
    (by simpa only [hC, hA] using directSim_hasTriangleShape hr θ A' V_A h2')⟩,
    fun _ ⟨hAB, _, _⟩ ↦ hasTriangleShape_unique₃ hAB h0⟩

/-- The interior vertex `I` of the Bisector Theorem diagram coincides with the canonical Euclidean
incenter of the triangle `(V_A, V_B, V_C)`. -/
theorem bisector_point_eq_incenter {V_A V_B V_C I : P} {a b c : ℝ}
    (hABC : HasTriangleShape V_A V_B V_C (2 * a) (2 * b) (2 * c))
    (hAB : HasTriangleShape V_A V_B I a b (c + Real.pi / 2))
    (hBC : HasTriangleShape V_B V_C I b c (a + Real.pi / 2))
    (hCA : HasTriangleShape V_C V_A I c a (b + Real.pi / 2)) :
    I = hABC.toTriangle.incenter :=
  hABC.toTriangle.eq_incenter_of_oangle_eq (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
    (by simpa using hAB.oangle₁.trans hCA.oangle₂.symm)
    (by simpa using hBC.oangle₁.trans hAB.oangle₂.symm)

/-! ### Morley's Theorem (`n = 3`) -/

/-- **Morley's Theorem (7-triangle diagram)**: for any triangle `(V_A, V_B, V_C)` of shape
`\Delta(3a, 3b, 3c)` with `a + b + c = \pi / 3`, there exist interior trisector vertices
`M_C, M_A, M_B` realizing all 7 triangles of Morley's diagram. -/
theorem morley_diagram_exists {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 3)
    (hABC : HasTriangleShape V_A V_B V_C (3 * a) (3 * b) (3 * c)) :
    ∃ M_C M_A M_B : P,
      HasTriangleShape M_C M_A M_B (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ∧
      HasTriangleShape V_A V_B M_C a b (c + 2 * Real.pi / 3) ∧
      HasTriangleShape V_B V_C M_A b c (a + 2 * Real.pi / 3) ∧
      HasTriangleShape V_C V_A M_B c a (b + 2 * Real.pi / 3) ∧
      HasTriangleShape V_A M_C M_B a (b + Real.pi / 3) (c + Real.pi / 3) ∧
      HasTriangleShape V_B M_A M_C b (c + Real.pi / 3) (a + Real.pi / 3) ∧
      HasTriangleShape V_C M_B M_A c (a + Real.pi / 3) (b + Real.pi / 3) := by
  have : Nonempty P := ⟨V_A⟩
  have hpi := Real.pi_pos
  obtain ⟨MC', MA', MB', hEq'⟩ := exists_hasTriangleShape (P := P)
    (mkValid (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (by linarith) (by linarith) (by linarith)
      (by ring))
  let VA' := glueVertex MC' MB' (c + Real.pi / 3) a (b + Real.pi / 3)
  let VB' := glueVertex MA' MC' (a + Real.pi / 3) b (c + Real.pi / 3)
  let VC' := glueVertex MB' MA' (b + Real.pi / 3) c (a + Real.pi / 3)
  have hVA' : HasTriangleShape VA' MC' MB' a (b + Real.pi / 3) (c + Real.pi / 3) :=
    (hasTriangleShape_glueVertex (mkValid (c + Real.pi / 3) a (b + Real.pi / 3)
      (by linarith) ha (by linarith) (by linarith)) hEq'.ne₃₁).cyclic
  have hVB' : HasTriangleShape VB' MA' MC' b (c + Real.pi / 3) (a + Real.pi / 3) :=
    (hasTriangleShape_glueVertex (mkValid (a + Real.pi / 3) b (c + Real.pi / 3)
      (by linarith) hb (by linarith) (by linarith)) hEq'.ne₁₂).cyclic
  have hVC' : HasTriangleShape VC' MB' MA' c (a + Real.pi / 3) (b + Real.pi / 3) :=
    (hasTriangleShape_glueVertex (mkValid (b + Real.pi / 3) c (a + Real.pi / 3)
      (by linarith) hc (by linarith) (by linarith)) hEq'.ne₂₃).cyclic
  have hAB' := close_outer_ring4 hVB' hEq'.cyclic hVA'.cyclic.cyclic
    (mkValid a b (c + 2 * Real.pi / 3) ha hb (by linarith) (by linarith)) (by linarith)
  have hBC' := close_outer_ring4 hVC' hEq'.cyclic.cyclic hVB'.cyclic.cyclic
    (mkValid b c (a + 2 * Real.pi / 3) hb hc (by linarith) (by linarith)) (by linarith)
  have hCA' := close_outer_ring4 hVA' hEq' hVC'.cyclic.cyclic
    (mkValid c a (b + 2 * Real.pi / 3) hc ha (by linarith) (by linarith)) (by linarith)
  have hABC' : HasTriangleShape VA' VB' VC' (3 * a) (3 * b) (3 * c) :=
    (hasTriangleShape_iff _ _ _ _ _ _).mpr
      ⟨mkValid (3 * a) (3 * b) (3 * c) (by linarith) (by linarith) (by linarith) (by linarith),
        by rw [show 3 * a = a + a + a by ring]
           exact oangle_add₃ hAB'.ne₂₁ hAB'.ne₃₁ hVA'.ne₃₁ hCA'.ne₁₂
             hAB'.oangle₁ hVA'.oangle₁ hCA'.oangle₂,
        by rw [show 3 * b = b + b + b by ring]
           exact oangle_add₃ hBC'.ne₂₁ hBC'.ne₃₁ hVB'.ne₃₁ hAB'.ne₁₂
             hBC'.oangle₁ hVB'.oangle₁ hAB'.oangle₂,
        by rw [show 3 * c = c + c + c by ring]
           exact oangle_add₃ hCA'.ne₂₁ hCA'.ne₃₁ hVC'.ne₃₁ hBC'.ne₁₂
             hCA'.oangle₁ hVC'.oangle₁ hBC'.oangle₂⟩
  obtain ⟨r, hr, θ, hA, hB, hC⟩ := exists_directSim_of_hasTriangleShape hABC' hABC
  exact ⟨directSim r θ VA' V_A MC', directSim r θ VA' V_A MA', directSim r θ VA' V_A MB',
    directSim_hasTriangleShape hr θ VA' V_A hEq',
    (by simpa only [hA, hB] using directSim_hasTriangleShape hr θ VA' V_A hAB'),
    (by simpa only [hB, hC] using directSim_hasTriangleShape hr θ VA' V_A hBC'),
    (by simpa only [hC, hA] using directSim_hasTriangleShape hr θ VA' V_A hCA'),
    (by simpa only [hA] using directSim_hasTriangleShape hr θ VA' V_A hVA'),
    (by simpa only [hB] using directSim_hasTriangleShape hr θ VA' V_A hVB'),
    (by simpa only [hC] using directSim_hasTriangleShape hr θ VA' V_A hVC')⟩

/-- **Morley's Trisector Theorem**: for any positively oriented Euclidean triangle `(V_A, V_B, V_C)`
with angles `A, B, C`, the intersection points `M_C, M_A, M_B` of adjacent angle trisectors form an
equilateral triangle. -/
theorem morley_trisector_theorem {V_A V_B V_C : P} {A B C : ℝ}
    (hABC : HasTriangleShape V_A V_B V_C A B C) :
    ∃ M_C M_A M_B : P,
      HasTriangleShape V_A V_B M_C (A / 3) (B / 3) (C / 3 + 2 * Real.pi / 3) ∧
      HasTriangleShape V_B V_C M_A (B / 3) (C / 3) (A / 3 + 2 * Real.pi / 3) ∧
      HasTriangleShape V_C V_A M_B (C / 3) (A / 3) (B / 3 + 2 * Real.pi / 3) ∧
      dist M_C M_A = dist M_A M_B ∧
      dist M_A M_B = dist M_B M_C ∧
      HasTriangleShape M_C M_A M_B (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  have hABC' : HasTriangleShape V_A V_B V_C (3 * (A / 3)) (3 * (B / 3)) (3 * (C / 3)) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hABC
  obtain ⟨M_C, M_A, M_B, hEq, hAB, hBC, hCA, -, -, -⟩ :=
    morley_diagram_exists (by linarith [hABC.valid.pos₁]) (by linarith [hABC.valid.pos₂])
      (by linarith [hABC.valid.pos₃]) (by linarith [hABC.valid.sum_eq_pi]) hABC'
  have hsin : Real.sin (Real.pi / 3) ≠ 0 := hEq.valid.sin_ne_zero₁
  exact ⟨M_C, M_A, M_B, hAB, hBC, hCA,
    (by simpa [div_self hsin, dist_comm M_B M_A] using hEq.cyclic.cyclic.dist_eq_mul_sin_div_sin),
    (by simpa [div_self hsin, dist_comm M_C M_B] using hEq.dist_eq_mul_sin_div_sin), hEq⟩

/-! ### Conway's Theorem (`n = 4`) -/

private lemma conway_close_corner {V_A H₀ H₁ H₃ H₄ H₅ : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 4)
    (hCentral : HasTriangleShape H₁ H₃ H₅ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4))
    (hCap0 : HasTriangleShape H₅ H₀ H₁ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4))
    (hCap2 : HasTriangleShape H₃ H₄ H₅ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4))
    (hCorner1 : HasTriangleShape V_A H₀ H₅ a (b + Real.pi / 4) (c + Real.pi / 2)) :
    HasTriangleShape V_A H₅ H₄ a (b + Real.pi / 2) (c + Real.pi / 4) := by
  let Q : Fin 5 → P := ![V_A, H₀, H₁, H₃, H₄]
  let av : Fin 5 → ℝ := ![a, Real.pi / 2, b + Real.pi / 4, Real.pi / 4, c + Real.pi / 4]
  let bv : Fin 5 → ℝ := ![b + Real.pi / 4, Real.pi / 4, c + Real.pi / 4, Real.pi / 2, a]
  let cv : Fin 5 → ℝ :=
    ![c + Real.pi / 2, Real.pi / 4, a + Real.pi / 4, Real.pi / 4, b + Real.pi / 2]
  exact (hasTriangleShape_closing_of_ez_holonomy (O := H₅) (m := 5) (Q := Q) (a := av) (b := bv)
    (c := cv) (by decide) (by exact hCorner1.ne₁₃)
    (fun i ↦ by fin_cases i; exacts [hCorner1.valid, hCap0.cyclic.valid, hCentral.valid,
      hCap2.valid, (mkValid (c + Real.pi / 4) a (b + Real.pi / 2)
        (by linarith [Real.pi_pos]) ha (by linarith [Real.pi_pos]) (by linarith))])
    (by rw [holonomyAngle_def, Fin.sum_univ_five]; dsimp [cv]; linarith)
    ⟨⟨![4, 3, 0, 1, 2], ![2, 3, 4, 1, 0], by decide, by decide⟩, fun i ↦ by fin_cases i <;> rfl⟩
    (fun i hi ↦ by fin_cases i; exacts [hCorner1, hCap0.cyclic, hCentral, hCap2,
      (by dsimp at hi; omega)])).cyclic

/-- **Conway's Theorem**: for any triangle `(V_A, V_B, V_C)` of shape `\Delta(4a, 4b, 4c)` with
`a + b + c = \pi / 4`, there exist six inner hexagon vertices `H₀, H₁, H₂, H₃, H₄, H₅` realizing
all 13 triangles of Conway's quadrisector diagram. -/
theorem conway_theorem {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 4)
    (hABC : HasTriangleShape V_A V_B V_C (4 * a) (4 * b) (4 * c)) :
    ∃ H₀ H₁ H₂ H₃ H₄ H₅ : P,
      HasTriangleShape H₁ H₃ H₅ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) ∧
      HasTriangleShape H₅ H₀ H₁ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) ∧
      HasTriangleShape H₁ H₂ H₃ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) ∧
      HasTriangleShape H₃ H₄ H₅ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) ∧
      HasTriangleShape V_A H₀ H₅ a (b + Real.pi / 4) (c + Real.pi / 2) ∧
      HasTriangleShape V_A H₅ H₄ a (b + Real.pi / 2) (c + Real.pi / 4) ∧
      HasTriangleShape V_B H₂ H₁ b (c + Real.pi / 4) (a + Real.pi / 2) ∧
      HasTriangleShape V_B H₁ H₀ b (c + Real.pi / 2) (a + Real.pi / 4) ∧
      HasTriangleShape V_C H₄ H₃ c (a + Real.pi / 4) (b + Real.pi / 2) ∧
      HasTriangleShape V_C H₃ H₂ c (a + Real.pi / 2) (b + Real.pi / 4) ∧
      HasTriangleShape V_A V_B H₀ a b (c + 3 * Real.pi / 4) ∧
      HasTriangleShape V_B V_C H₂ b c (a + 3 * Real.pi / 4) ∧
      HasTriangleShape V_C V_A H₄ c a (b + 3 * Real.pi / 4) := by
  have : Nonempty P := ⟨V_A⟩
  have hpi := Real.pi_pos
  have hIso := mkValid (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) (by linarith) (by linarith)
    (by linarith) (by ring)
  obtain ⟨H₁', H₃', H₅', hCent'⟩ := exists_hasTriangleShape (P := P)
    (mkValid (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4)
      (by linarith) (by linarith) (by linarith) (by linarith))
  let H₀' := glueVertex H₁' H₅' (Real.pi / 4) (Real.pi / 2) (Real.pi / 4)
  let H₂' := glueVertex H₃' H₁' (Real.pi / 4) (Real.pi / 2) (Real.pi / 4)
  let H₄' := glueVertex H₅' H₃' (Real.pi / 4) (Real.pi / 2) (Real.pi / 4)
  have hCap0' := hasTriangleShape_glueVertex hIso hCent'.ne₃₁
  have hCap1' := hasTriangleShape_glueVertex hIso hCent'.ne₁₂
  have hCap2' := hasTriangleShape_glueVertex hIso hCent'.ne₂₃
  let VA' := glueVertex H₀' H₅' (c + Real.pi / 2) a (b + Real.pi / 4)
  let VB' := glueVertex H₂' H₁' (a + Real.pi / 2) b (c + Real.pi / 4)
  let VC' := glueVertex H₄' H₃' (b + Real.pi / 2) c (a + Real.pi / 4)
  have hVA1' : HasTriangleShape VA' H₀' H₅' a (b + Real.pi / 4) (c + Real.pi / 2) :=
    (hasTriangleShape_glueVertex (mkValid (c + Real.pi / 2) a (b + Real.pi / 4)
      (by linarith) ha (by linarith) (by linarith)) hCap0'.ne₁₂).cyclic
  have hVB1' : HasTriangleShape VB' H₂' H₁' b (c + Real.pi / 4) (a + Real.pi / 2) :=
    (hasTriangleShape_glueVertex (mkValid (a + Real.pi / 2) b (c + Real.pi / 4)
      (by linarith) hb (by linarith) (by linarith)) hCap1'.ne₁₂).cyclic
  have hVC1' : HasTriangleShape VC' H₄' H₃' c (a + Real.pi / 4) (b + Real.pi / 2) :=
    (hasTriangleShape_glueVertex (mkValid (b + Real.pi / 2) c (a + Real.pi / 4)
      (by linarith) hc (by linarith) (by linarith)) hCap2'.ne₁₂).cyclic
  have hVA2' := conway_close_corner ha hb hc hsum hCent' hCap0' hCap2' hVA1'
  have hVB2' := conway_close_corner hb hc ha (by linarith) hCent'.cyclic hCap1' hCap0' hVB1'
  have hVC2' := conway_close_corner hc ha hb (by linarith) hCent'.cyclic.cyclic hCap2' hCap1' hVC1'
  have hAB' := close_outer_ring4 hVB2' hCap0'.cyclic.cyclic hVA1'.cyclic.cyclic
    (mkValid a b (c + 3 * Real.pi / 4) ha hb (by linarith) (by linarith)) (by linarith)
  have hBC' := close_outer_ring4 hVC2' hCap1'.cyclic.cyclic hVB1'.cyclic.cyclic
    (mkValid b c (a + 3 * Real.pi / 4) hb hc (by linarith) (by linarith)) (by linarith)
  have hCA' := close_outer_ring4 hVA2' hCap2'.cyclic.cyclic hVC1'.cyclic.cyclic
    (mkValid c a (b + 3 * Real.pi / 4) hc ha (by linarith) (by linarith)) (by linarith)
  have hABC' : HasTriangleShape VA' VB' VC' (4 * a) (4 * b) (4 * c) :=
    (hasTriangleShape_iff _ _ _ _ _ _).mpr
      ⟨mkValid (4 * a) (4 * b) (4 * c) (by linarith) (by linarith) (by linarith) (by linarith),
        by rw [show 4 * a = a + a + a + a by ring]
           exact oangle_add₄ hAB'.ne₂₁ hAB'.ne₃₁ hVA1'.ne₃₁ hVA2'.ne₃₁ hCA'.ne₁₂
             hAB'.oangle₁ hVA1'.oangle₁ hVA2'.oangle₁ hCA'.oangle₂,
        by rw [show 4 * b = b + b + b + b by ring]
           exact oangle_add₄ hBC'.ne₂₁ hBC'.ne₃₁ hVB1'.ne₃₁ hVB2'.ne₃₁ hAB'.ne₁₂
             hBC'.oangle₁ hVB1'.oangle₁ hVB2'.oangle₁ hAB'.oangle₂,
        by rw [show 4 * c = c + c + c + c by ring]
           exact oangle_add₄ hCA'.ne₂₁ hCA'.ne₃₁ hVC1'.ne₃₁ hVC2'.ne₃₁ hBC'.ne₁₂
             hCA'.oangle₁ hVC1'.oangle₁ hVC2'.oangle₁ hBC'.oangle₂⟩
  obtain ⟨r, hr, θ, hA, hB, hC⟩ := exists_directSim_of_hasTriangleShape hABC' hABC
  exact ⟨directSim r θ VA' V_A H₀', directSim r θ VA' V_A H₁', directSim r θ VA' V_A H₂',
    directSim r θ VA' V_A H₃', directSim r θ VA' V_A H₄', directSim r θ VA' V_A H₅',
    directSim_hasTriangleShape hr θ VA' V_A hCent',
    directSim_hasTriangleShape hr θ VA' V_A hCap0',
    directSim_hasTriangleShape hr θ VA' V_A hCap1',
    directSim_hasTriangleShape hr θ VA' V_A hCap2',
    (by simpa only [hA] using directSim_hasTriangleShape hr θ VA' V_A hVA1'),
    (by simpa only [hA] using directSim_hasTriangleShape hr θ VA' V_A hVA2'),
    (by simpa only [hB] using directSim_hasTriangleShape hr θ VA' V_A hVB1'),
    (by simpa only [hB] using directSim_hasTriangleShape hr θ VA' V_A hVB2'),
    (by simpa only [hC] using directSim_hasTriangleShape hr θ VA' V_A hVC1'),
    (by simpa only [hC] using directSim_hasTriangleShape hr θ VA' V_A hVC2'),
    (by simpa only [hA, hB] using directSim_hasTriangleShape hr θ VA' V_A hAB'),
    (by simpa only [hB, hC] using directSim_hasTriangleShape hr θ VA' V_A hBC'),
    (by simpa only [hC, hA] using directSim_hasTriangleShape hr θ VA' V_A hCA')⟩

/-! ### Conway's Icosahedron -/

private lemma rightIsosceles_midpoint_shapes {p₁ p₂ p₃ : P}
    (h : HasTriangleShape p₁ p₂ p₃ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4)) :
    HasTriangleShape p₁ p₂ (midpoint ℝ p₁ p₃) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
    HasTriangleShape p₂ p₃ (midpoint ℝ p₁ p₃) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := by
  set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
  set m : P := midpoint ℝ p₁ p₃
  set u : V := p₁ -ᵥ p₃
  have hpi := Real.pi_pos
  have hvalid := mkValid (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)
    (by linarith) (by linarith) (by linarith) (by ring)
  have h1m : p₁ -ᵥ m = (2⁻¹ : ℝ) • u := by simp [m, u, invOf_eq_inv]
  have hm3 : m -ᵥ p₃ = (2⁻¹ : ℝ) • u := by simp [m, u, invOf_eq_inv]
  have hp2m : p₂ -ᵥ m = (Real.sin (Real.pi / 4) / Real.sin (Real.pi / 4)) •
      o.rotation (Real.pi / 2 : ℝ) (p₁ -ᵥ m) := by
    have hv := h.vsub_eq_smul_rotation
    rw [o.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.sin_pi_div_four,
      Real.cos_pi_div_four, Real.sin_pi_div_two, div_one, smul_add, smul_smul, smul_smul] at hv
    have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 2⁻¹ := by
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]
    rw [hsq] at hv
    rw [← vsub_sub_vsub_cancel_right p₂ m p₃, hv, hm3, add_sub_cancel_left,
      div_self hvalid.sin_ne_zero₁, one_smul, o.rotation_pi_div_two, h1m, map_smul]
  have hleft := hasTriangleShape_of_vsub_eq hvalid (sbtw_midpoint_of_ne ℝ h.ne₁₃).left_ne hp2m
  refine ⟨hleft, hasTriangleShape_of_vsub_eq hvalid hleft.ne₂₃ ?_⟩
  rw [hp2m, div_self hvalid.sin_ne_zero₁, one_smul, one_smul, o.rotation_rotation,
    ← Real.Angle.coe_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
    o.rotation_pi_apply, h1m, ← hm3, neg_vsub_eq_vsub_rev]

private lemma medial_triangle_shapes {p₁ p₂ p₃ : P} {A B C : ℝ}
    (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    HasTriangleShape p₁ (midpoint ℝ p₁ p₂) (midpoint ℝ p₃ p₁) A B C ∧
    HasTriangleShape (midpoint ℝ p₁ p₂) p₂ (midpoint ℝ p₂ p₃) A B C ∧
    HasTriangleShape (midpoint ℝ p₃ p₁) (midpoint ℝ p₂ p₃) p₃ A B C ∧
    HasTriangleShape (midpoint ℝ p₂ p₃) (midpoint ℝ p₃ p₁) (midpoint ℝ p₁ p₂) A B C := by
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  have hsim0 : ∀ x y : P, directSim (2⁻¹ : ℝ) 0 x x y = midpoint ℝ x y := fun x y ↦
    vsub_left_cancel (p := x) (by rw [directSim_def, Orientation.rotation_zero,
      LinearIsometryEquiv.coe_refl, id_eq, vadd_vsub, midpoint_vsub_left, invOf_eq_inv])
  have hm1 : directSim (2⁻¹ : ℝ) (Real.pi : Real.Angle) p₁ (midpoint ℝ p₂ p₃) p₂ =
      midpoint ℝ p₃ p₁ := vsub_left_cancel (p := midpoint ℝ p₂ p₃) (by
    rw [directSim_def, Orientation.rotation_pi_apply, vadd_vsub, midpoint_comm p₃ p₁,
      midpoint_vsub_midpoint, vsub_self, midpoint_eq_smul_add, invOf_eq_inv,
      add_zero, neg_vsub_eq_vsub_rev])
  have hm2 : directSim (2⁻¹ : ℝ) (Real.pi : Real.Angle) p₁ (midpoint ℝ p₂ p₃) p₃ =
      midpoint ℝ p₁ p₂ := vsub_left_cancel (p := midpoint ℝ p₂ p₃) (by
    rw [directSim_def, Orientation.rotation_pi_apply, vadd_vsub, midpoint_comm p₁ p₂,
      midpoint_vsub_midpoint, vsub_self, midpoint_eq_smul_add, invOf_eq_inv,
      zero_add, neg_vsub_eq_vsub_rev])
  exact ⟨
    (by simpa only [directSim_self, hsim0, midpoint_comm p₁ p₃] using
      directSim_hasTriangleShape hhalf 0 p₁ p₁ h),
    (by simpa only [directSim_self, hsim0, midpoint_comm p₂ p₁] using
      directSim_hasTriangleShape hhalf 0 p₂ p₂ h),
    (by simpa only [directSim_self, hsim0, midpoint_comm p₃ p₂] using
      directSim_hasTriangleShape hhalf 0 p₃ p₃ h),
    (by simpa only [directSim_self, hm1, hm2] using
      directSim_hasTriangleShape hhalf (Real.pi : Real.Angle) p₁ (midpoint ℝ p₂ p₃) h)⟩

/-- **Conway's Icosahedron**: subdividing the central triangle of Conway's Theorem into its 4
medial subtriangles and splitting the 3 right isosceles triangles at their hypotenuse midpoints
yields the 19-triangle planar icosahedron configuration. -/
theorem conway_icosahedron_exists {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 4)
    (hABC : HasTriangleShape V_A V_B V_C (4 * a) (4 * b) (4 * c)) :
    ∃ H₀ H₁ H₂ H₃ H₄ H₅ : P,
      let M₀ := midpoint ℝ H₅ H₁
      let M₁ := midpoint ℝ H₁ H₃
      let M₂ := midpoint ℝ H₃ H₅
      HasTriangleShape H₅ H₀ M₀ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₀ H₁ M₀ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₁ H₂ M₁ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₂ H₃ M₁ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₃ H₄ M₂ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₄ H₅ M₂ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₁ M₁ M₀ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) ∧
      HasTriangleShape M₁ H₃ M₂ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) ∧
      HasTriangleShape M₀ M₂ H₅ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) ∧
      HasTriangleShape M₂ M₀ M₁ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) ∧
      HasTriangleShape V_A H₀ H₅ a (b + Real.pi / 4) (c + Real.pi / 2) ∧
      HasTriangleShape V_A H₅ H₄ a (b + Real.pi / 2) (c + Real.pi / 4) ∧
      HasTriangleShape V_B H₂ H₁ b (c + Real.pi / 4) (a + Real.pi / 2) ∧
      HasTriangleShape V_B H₁ H₀ b (c + Real.pi / 2) (a + Real.pi / 4) ∧
      HasTriangleShape V_C H₄ H₃ c (a + Real.pi / 4) (b + Real.pi / 2) ∧
      HasTriangleShape V_C H₃ H₂ c (a + Real.pi / 2) (b + Real.pi / 4) ∧
      HasTriangleShape V_A V_B H₀ a b (c + 3 * Real.pi / 4) ∧
      HasTriangleShape V_B V_C H₂ b c (a + 3 * Real.pi / 4) ∧
      HasTriangleShape V_C V_A H₄ c a (b + 3 * Real.pi / 4) := by
  obtain ⟨H₀, H₁, H₂, H₃, H₄, H₅, hCent, hCap0, hCap1, hCap2,
    hVA1, hVA2, hVB1, hVB2, hVC1, hVC2, hAB, hBC, hCA⟩ := conway_theorem ha hb hc hsum hABC
  obtain ⟨hS0a, hS0b⟩ := rightIsosceles_midpoint_shapes hCap0
  obtain ⟨hS1a, hS1b⟩ := rightIsosceles_midpoint_shapes hCap1
  obtain ⟨hS2a, hS2b⟩ := rightIsosceles_midpoint_shapes hCap2
  obtain ⟨hM1, hM2, hM3, hM4⟩ := medial_triangle_shapes hCent
  exact ⟨H₀, H₁, H₂, H₃, H₄, H₅, hS0a, hS0b, hS1a, hS1b, hS2a, hS2b, hM1, hM2, hM3, hM4,
    hVA1, hVA2, hVB1, hVB2, hVC1, hVC2, hAB, hBC, hCA⟩

/-! ### Variation on Conway's Icosahedron -/

private lemma midpoint_and_dist_eq_of_right_pair {p₁ m p₂ I : P} {α γ : ℝ}
    (h1 : HasTriangleShape p₁ m I α (Real.pi / 2) γ)
    (h2 : HasTriangleShape m p₂ I (Real.pi / 2) α γ) :
    m = midpoint ℝ p₁ p₂ ∧ dist p₁ I = dist p₂ I := by
  set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
  have h1m : p₁ -ᵥ m = -(p₂ -ᵥ m) := by
    have hrot := congrArg (o.rotation (Real.pi / 2 : ℝ)) h2.cyclic.vsub_eq_smul_rotation
    rw [map_smul, o.rotation_rotation, ← Real.Angle.coe_add,
      show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, o.rotation_pi_apply] at hrot
    have hv1 := h1.cyclic.cyclic.vsub_eq_smul_rotation
    rw [hrot, smul_smul, show Real.sin γ / Real.sin α * (Real.sin α / Real.sin γ) = 1 by
      field_simp [h1.valid.sin_ne_zero₁, h1.valid.sin_ne_zero₃], one_smul] at hv1
    exact hv1
  refine ⟨vsub_left_cancel (p := p₁) ?_,
    mul_left_cancel₀ h1.valid.sin_ne_zero₁ (by linarith [h1.dist_mul_sin₂, h2.dist_mul_sin₂])⟩
  have hmp : m -ᵥ p₁ = p₂ -ᵥ m := by rw [← neg_vsub_eq_vsub_rev, h1m, neg_neg]
  rw [midpoint_vsub_left, invOf_eq_inv, ← vsub_add_vsub_cancel p₂ m p₁, ← hmp, ← two_smul ℝ,
    smul_smul]; norm_num

private lemma conway_central_circumcenter_subdivision {H₁ H₃ H₅ : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 4)
    (hCentral : HasTriangleShape H₁ H₃ H₅ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4)) :
    let M₀ := midpoint ℝ H₅ H₁
    let M₁ := midpoint ℝ H₁ H₃
    let M₂ := midpoint ℝ H₃ H₅
    let I := hCentral.toTriangle.circumcenter
    HasTriangleShape H₅ M₀ I (a + b) (Real.pi / 2) (c + Real.pi / 4) ∧
    HasTriangleShape M₀ H₁ I (Real.pi / 2) (a + b) (c + Real.pi / 4) ∧
    HasTriangleShape H₁ M₁ I (b + c) (Real.pi / 2) (a + Real.pi / 4) ∧
    HasTriangleShape M₁ H₃ I (Real.pi / 2) (b + c) (a + Real.pi / 4) ∧
    HasTriangleShape H₃ M₂ I (a + c) (Real.pi / 2) (b + Real.pi / 4) ∧
    HasTriangleShape M₂ H₅ I (Real.pi / 2) (a + c) (b + Real.pi / 4) := by
  have : Nonempty P := ⟨H₁⟩
  have hpi := Real.pi_pos
  obtain ⟨P₀, _, O, hseed⟩ := exists_hasTriangleShape (P := P)
    (mkValid (a + b) (Real.pi / 2) (c + Real.pi / 4) (by linarith) (by linarith) (by linarith)
      (by linarith))
  let av : Fin 6 → ℝ := ![a + b, Real.pi / 2, b + c, Real.pi / 2, a + c, Real.pi / 2]
  let bv : Fin 6 → ℝ := ![Real.pi / 2, a + b, Real.pi / 2, b + c, Real.pi / 2, a + c]
  let cv : Fin 6 → ℝ :=
    ![c + Real.pi / 4, c + Real.pi / 4, a + Real.pi / 4, a + Real.pi / 4,
      b + Real.pi / 4, b + Real.pi / 4]
  obtain ⟨_, _, Q, ⟨_, hQ⟩, _⟩ := ez_holonomy (a := av) (b := bv) (c := cv) (by decide : 0 < 6)
    hseed.ne₁₃
    (fun i ↦ by fin_cases i <;> dsimp [av, bv, cv] <;>
      exact mkValid _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
    (by rw [holonomyAngle_def, Fin.sum_univ_six]; dsimp [cv]; linarith)
    ⟨⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩,
      fun i ↦ by fin_cases i <;> rfl⟩
  have h0 : HasTriangleShape (Q 0) (Q 1) O (a + b) (Real.pi / 2) (c + Real.pi / 4) := hQ 0
  have h1 : HasTriangleShape (Q 1) (Q 2) O (Real.pi / 2) (a + b) (c + Real.pi / 4) := hQ 1
  have h2 : HasTriangleShape (Q 2) (Q 3) O (b + c) (Real.pi / 2) (a + Real.pi / 4) := hQ 2
  have h3 : HasTriangleShape (Q 3) (Q 4) O (Real.pi / 2) (b + c) (a + Real.pi / 4) := hQ 3
  have h4 : HasTriangleShape (Q 4) (Q 5) O (a + c) (Real.pi / 2) (b + Real.pi / 4) := hQ 4
  have h5 : HasTriangleShape (Q 5) (Q 0) O (Real.pi / 2) (a + c) (b + Real.pi / 4) := hQ 5
  obtain ⟨hm0, hd0⟩ := midpoint_and_dist_eq_of_right_pair h0 h1
  obtain ⟨hm1, hd1⟩ := midpoint_and_dist_eq_of_right_pair h2 h3
  obtain ⟨hm2, _⟩ := midpoint_and_dist_eq_of_right_pair h4 h5
  have hsb0 := sbtw_of_adjacent_shapes h0 h1 (by linarith)
  have hsb1 := sbtw_of_adjacent_shapes h2 h3 (by linarith)
  have hsb2 := sbtw_of_adjacent_shapes h4 h5 (by linarith)
  have hCent' : HasTriangleShape (Q 2) (Q 4) (Q 0)
      (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4) :=
    (hasTriangleShape_iff _ _ _ _ _ _).mpr ⟨hCentral.valid,
      by rw [← hsb1.oangle_eq_left, ← hsb0.symm.oangle_eq_right,
           show b + Real.pi / 4 = b + c + (a + b) by linarith]
         exact oangle_add₂ h2.ne₂₁ h2.ne₃₁ h1.ne₁₂ h2.oangle₁ h1.oangle₂,
      by rw [← hsb2.oangle_eq_left, ← hsb1.symm.oangle_eq_right,
           show c + Real.pi / 4 = a + c + (b + c) by linarith]
         exact oangle_add₂ h4.ne₂₁ h4.ne₃₁ h3.ne₁₂ h4.oangle₁ h3.oangle₂,
      by rw [← hsb0.oangle_eq_left, ← hsb2.symm.oangle_eq_right,
           show a + Real.pi / 4 = a + b + (a + c) by linarith]
         exact oangle_add₂ h0.ne₂₁ h0.ne₃₁ h5.ne₁₂ h0.oangle₁ h5.oangle₂⟩
  obtain ⟨r, hr, θ, hmap1, hmap3, hmap5⟩ := exists_directSim_of_hasTriangleShape hCent' hCentral
  have hM0 : directSim r θ (Q 2) H₁ (Q 1) = midpoint ℝ H₅ H₁ := by
    rw [hm0, directSim_midpoint, hmap5, hmap1]
  have hM1 : directSim r θ (Q 2) H₁ (Q 3) = midpoint ℝ H₁ H₃ := by
    rw [hm1, directSim_midpoint, hmap1, hmap3]
  have hM2 : directSim r θ (Q 2) H₁ (Q 5) = midpoint ℝ H₃ H₅ := by
    rw [hm2, directSim_midpoint, hmap3, hmap5]
  have hI_eq : directSim r θ (Q 2) H₁ O = hCentral.toTriangle.circumcenter := by
    have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
    have hmem : directSim r θ (Q 2) H₁ O ∈ affineSpan ℝ (Set.range hCentral.toTriangle.points) := by
      rw [hCentral.toTriangle.affineSpan_eq_top (by rw [Fact.out (p := Module.finrank ℝ V = 2)])]
      trivial
    refine hCentral.toTriangle.eq_circumcenter_of_dist_eq hmem (r := r * dist (Q 2) O) (fun i ↦ ?_)
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, HasTriangleShape.toTriangle_points_zero]
      simpa only [hmap1] using directSim_dist hr θ (Q 2) H₁ (Q 2) O
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, HasTriangleShape.toTriangle_points_one, hd1]
      simpa only [hmap3] using directSim_dist hr θ (Q 2) H₁ (Q 4) O
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, HasTriangleShape.toTriangle_points_two, ← hd0]
      simpa only [hmap5] using directSim_dist hr θ (Q 2) H₁ (Q 0) O
  exact ⟨
    (by simpa only [hmap5, hM0, hI_eq] using directSim_hasTriangleShape hr θ (Q 2) H₁ h0),
    (by simpa only [hM0, hmap1, hI_eq] using directSim_hasTriangleShape hr θ (Q 2) H₁ h1),
    (by simpa only [hmap1, hM1, hI_eq] using directSim_hasTriangleShape hr θ (Q 2) H₁ h2),
    (by simpa only [hM1, hmap3, hI_eq] using directSim_hasTriangleShape hr θ (Q 2) H₁ h3),
    (by simpa only [hmap3, hM2, hI_eq] using directSim_hasTriangleShape hr θ (Q 2) H₁ h4),
    (by simpa only [hM2, hmap5, hI_eq] using directSim_hasTriangleShape hr θ (Q 2) H₁ h5)⟩

private lemma conway_sbtw_bisector {V_A H₃ H₄ H₅ M₂ I : P} {a b c : ℝ}
    (hsum : a + b + c = Real.pi / 4) (hM2 : M₂ = midpoint ℝ H₃ H₅)
    (hCap2 : HasTriangleShape H₃ H₄ H₅ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4))
    (hVA2 : HasTriangleShape V_A H₅ H₄ a (b + Real.pi / 2) (c + Real.pi / 4))
    (hR5 : HasTriangleShape M₂ H₅ I (Real.pi / 2) (a + c) (b + Real.pi / 4)) :
    Sbtw ℝ V_A H₅ I := by
  rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw]
  have hsbM2 : Sbtw ℝ H₃ M₂ H₅ := hM2 ▸ sbtw_midpoint_of_ne ℝ hCap2.ne₁₃
  have h1 : ∡ I H₅ H₃ = ((a + c : ℝ) : Real.Angle) := by
    rw [← hsbM2.symm.oangle_eq_right]; exact hR5.oangle₂
  have htot : ∡ I H₅ V_A = (Real.pi : Real.Angle) := by
    rw [show Real.pi = a + c + Real.pi / 4 + (b + Real.pi / 2) by linarith]
    exact oangle_add₃ hR5.ne₃₂ hCap2.ne₁₃ hCap2.ne₂₃ hVA2.ne₁₂ h1 hCap2.oangle₃ hVA2.oangle₂
  rw [oangle_rev, htot, Real.Angle.neg_coe_pi]

private lemma conway_bisector_subtriangle {V_A V_B H₀ H₁ H₅ I : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 4)
    (hAB : HasTriangleShape V_A V_B H₀ a b (c + 3 * Real.pi / 4))
    (hVA1 : HasTriangleShape V_A H₀ H₅ a (b + Real.pi / 4) (c + Real.pi / 2))
    (hVB2 : HasTriangleShape V_B H₁ H₀ b (c + Real.pi / 2) (a + Real.pi / 4))
    (hsbA : Sbtw ℝ V_A H₅ I) (hsbB : Sbtw ℝ V_B H₁ I) :
    HasTriangleShape V_A V_B I (2 * a) (2 * b) (2 * c + Real.pi / 2) := by
  have hvalid := mkValid (2 * a) (2 * b) (2 * c + Real.pi / 2)
    (by linarith) (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hA : ∡ V_B V_A I = ((2 * a : ℝ) : Real.Angle) := by
    rw [← hsbA.oangle_eq_right]
    simpa [two_mul] using oangle_add₂ hAB.ne₂₁ hAB.ne₃₁ hVA1.ne₃₁ hAB.oangle₁ hVA1.oangle₁
  have hB : ∡ I V_B V_A = ((2 * b : ℝ) : Real.Angle) := by
    rw [← hsbB.oangle_eq_left]
    simpa [two_mul] using oangle_add₂ hVB2.ne₂₁ hVB2.ne₃₁ hAB.ne₁₂ hVB2.oangle₁ hAB.oangle₂
  refine (hasTriangleShape_iff _ _ _ _ _ _).mpr ⟨hvalid, hA, hB, ?_⟩
  have htri := EuclideanGeometry.oangle_add_oangle_add_oangle_eq_pi
    hsbB.left_ne_right hAB.ne₁₂ hsbA.left_ne_right.symm
  rw [hA, hB, ← hvalid.sum_eq_pi, Real.Angle.coe_add, Real.Angle.coe_add,
    add_comm ((2 * b : ℝ) : Real.Angle) ((2 * a : ℝ) : Real.Angle)] at htri
  exact add_left_cancel htri

/-- **Variation on Conway's Icosahedron**: subdividing the central triangle of Conway's Theorem
into six right triangles around its circumcenter `I` produces a subdivision of the angle bisector
diagram (`Sbtw` along all three angle bisectors), and the circumcenter of the central triangle
coincides with the incenter of the outer triangle `(V_A, V_B, V_C)`. -/
theorem conway_icosahedron_variation_exists {V_A V_B V_C : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = Real.pi / 4)
    (hABC : HasTriangleShape V_A V_B V_C (4 * a) (4 * b) (4 * c)) :
    ∃ (H₀ H₁ H₂ H₃ H₄ H₅ : P)
      (hCentral : HasTriangleShape H₁ H₃ H₅ (b + Real.pi / 4) (c + Real.pi / 4) (a + Real.pi / 4)),
      let M₀ := midpoint ℝ H₅ H₁
      let M₁ := midpoint ℝ H₁ H₃
      let M₂ := midpoint ℝ H₃ H₅
      let I := hCentral.toTriangle.circumcenter
      HasTriangleShape H₅ M₀ I (a + b) (Real.pi / 2) (c + Real.pi / 4) ∧
      HasTriangleShape M₀ H₁ I (Real.pi / 2) (a + b) (c + Real.pi / 4) ∧
      HasTriangleShape H₁ M₁ I (b + c) (Real.pi / 2) (a + Real.pi / 4) ∧
      HasTriangleShape M₁ H₃ I (Real.pi / 2) (b + c) (a + Real.pi / 4) ∧
      HasTriangleShape H₃ M₂ I (a + c) (Real.pi / 2) (b + Real.pi / 4) ∧
      HasTriangleShape M₂ H₅ I (Real.pi / 2) (a + c) (b + Real.pi / 4) ∧
      HasTriangleShape H₅ H₀ M₀ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₀ H₁ M₀ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₁ H₂ M₁ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₂ H₃ M₁ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₃ H₄ M₂ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape H₄ H₅ M₂ (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      HasTriangleShape V_A H₀ H₅ a (b + Real.pi / 4) (c + Real.pi / 2) ∧
      HasTriangleShape V_A H₅ H₄ a (b + Real.pi / 2) (c + Real.pi / 4) ∧
      HasTriangleShape V_B H₂ H₁ b (c + Real.pi / 4) (a + Real.pi / 2) ∧
      HasTriangleShape V_B H₁ H₀ b (c + Real.pi / 2) (a + Real.pi / 4) ∧
      HasTriangleShape V_C H₄ H₃ c (a + Real.pi / 4) (b + Real.pi / 2) ∧
      HasTriangleShape V_C H₃ H₂ c (a + Real.pi / 2) (b + Real.pi / 4) ∧
      HasTriangleShape V_A V_B H₀ a b (c + 3 * Real.pi / 4) ∧
      HasTriangleShape V_B V_C H₂ b c (a + 3 * Real.pi / 4) ∧
      HasTriangleShape V_C V_A H₄ c a (b + 3 * Real.pi / 4) ∧
      Sbtw ℝ V_A H₅ I ∧ Sbtw ℝ V_B H₁ I ∧ Sbtw ℝ V_C H₃ I ∧
      HasTriangleShape V_A V_B I (2 * a) (2 * b) (2 * c + Real.pi / 2) ∧
      HasTriangleShape V_B V_C I (2 * b) (2 * c) (2 * a + Real.pi / 2) ∧
      HasTriangleShape V_C V_A I (2 * c) (2 * a) (2 * b + Real.pi / 2) ∧
      hCentral.toTriangle.circumcenter = hABC.toTriangle.incenter := by
  obtain ⟨H₀, H₁, H₂, H₃, H₄, H₅, hCent, hCap0, hCap1, hCap2,
    hVA1, hVA2, hVB1, hVB2, hVC1, hVC2, hAB, hBC, hCA⟩ := conway_theorem ha hb hc hsum hABC
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5⟩ :=
    conway_central_circumcenter_subdivision ha hb hc hsum hCent
  obtain ⟨hS0a, hS0b⟩ := rightIsosceles_midpoint_shapes hCap0
  obtain ⟨hS1a, hS1b⟩ := rightIsosceles_midpoint_shapes hCap1
  obtain ⟨hS2a, hS2b⟩ := rightIsosceles_midpoint_shapes hCap2
  have hsbA := conway_sbtw_bisector hsum rfl hCap2 hVA2 hR5
  have hsbB := conway_sbtw_bisector (by linarith) rfl hCap0 hVB2 (add_comm a b ▸ hR1)
  have hsbC := conway_sbtw_bisector (by linarith) rfl hCap1 hVC2 (add_comm b c ▸ hR3)
  have hBisAB := conway_bisector_subtriangle ha hb hc hsum hAB hVA1 hVB2 hsbA hsbB
  have hBisBC := conway_bisector_subtriangle hb hc ha (by linarith) hBC hVB1 hVC2 hsbB hsbC
  have hBisCA := conway_bisector_subtriangle hc ha hb (by linarith) hCA hVC1 hVA2 hsbC hsbA
  have hABC2 : HasTriangleShape V_A V_B V_C (2 * (2 * a)) (2 * (2 * b)) (2 * (2 * c)) := by
    convert hABC using 1 <;> ring
  have htri_eq : hABC2.toTriangle = hABC.toTriangle := by
    ext i; fin_cases i; exacts
      [hABC2.toTriangle_points_zero.trans hABC.toTriangle_points_zero.symm,
       hABC2.toTriangle_points_one.trans hABC.toTriangle_points_one.symm,
       hABC2.toTriangle_points_two.trans hABC.toTriangle_points_two.symm]
  exact ⟨H₀, H₁, H₂, H₃, H₄, H₅, hCent, hR0, hR1, hR2, hR3, hR4, hR5,
    hS0a, hS0b, hS1a, hS1b, hS2a, hS2b, hVA1, hVA2, hVB1, hVB2, hVC1, hVC2,
    hAB, hBC, hCA, hsbA, hsbB, hsbC, hBisAB, hBisBC, hBisCA,
    htri_eq ▸ bisector_point_eq_incenter hABC2 hBisAB hBisBC hBisCA⟩

end SmallCases

/-! ### Concrete Realization on `ℂ` -/

/-- Concrete realization of Conway's Theorem and the Conway icosahedron variation on `ℂ` for the
`30°–60°–90°` triangle `(√3, i, 0)` with `a = \pi / 24`, `b = \pi / 12`, `c = \pi / 8`. -/
theorem conway_30_60_90_complex :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
    let _ : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩
    ∃ hABC : HasTriangleShape (Real.sqrt 3 : ℂ) Complex.I (0 : ℂ)
        (4 * (Real.pi / 24)) (4 * (Real.pi / 12)) (4 * (Real.pi / 8)),
      (∃ H₀ H₁ H₂ H₃ H₄ H₅ : ℂ,
        HasTriangleShape H₅ H₀ H₁ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) ∧
        HasTriangleShape H₁ H₂ H₃ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) ∧
        HasTriangleShape H₃ H₄ H₅ (Real.pi / 4) (Real.pi / 2) (Real.pi / 4)) ∧
      ∃ (H₁ H₃ H₅ : ℂ) (hCentral : HasTriangleShape H₁ H₃ H₅
          (Real.pi / 12 + Real.pi / 4) (Real.pi / 8 + Real.pi / 4) (Real.pi / 24 + Real.pi / 4)),
        hCentral.toTriangle.circumcenter = hABC.toTriangle.incenter := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  let _ : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩
  have hpi := Real.pi_pos
  have ha : (0 : ℝ) < Real.pi / 24 := by linarith
  have hb : (0 : ℝ) < Real.pi / 12 := by linarith
  have hc : (0 : ℝ) < Real.pi / 8 := by linarith
  have hsum : Real.pi / 24 + Real.pi / 12 + Real.pi / 8 = Real.pi / 4 := by ring
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hABC : HasTriangleShape (Real.sqrt 3 : ℂ) Complex.I (0 : ℂ)
      (4 * (Real.pi / 24)) (4 * (Real.pi / 12)) (4 * (Real.pi / 8)) := by
    refine hasTriangleShape_of_vsub_eq
      (mkValid _ _ _ (by linarith) (by linarith) (by linarith) (by ring)) hne ?_
    rw [show 4 * (Real.pi / 24) = Real.pi / 6 by ring,
      show 4 * (Real.pi / 12) = Real.pi / 3 by ring,
      show 4 * (Real.pi / 8) = Real.pi / 2 by ring,
      vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, Real.sin_pi_div_six, Real.sin_pi_div_three]
    change Complex.I = ((1 / 2 : ℝ) / (Real.sqrt 3 / 2)) •
      Complex.orientation.rotation (Real.pi / 2 : ℝ) (Real.sqrt 3 : ℂ)
    rw [Complex.orientation.rotation_pi_div_two, Complex.rightAngleRotation, Complex.real_smul]
    push_cast; field_simp [hne]
  obtain ⟨H₀', H₁', H₂', H₃', H₄', H₅', -, hCap0', hCap1', hCap2', -⟩ :=
    conway_theorem ha hb hc hsum hABC
  obtain ⟨_, H₁, _, H₃, _, H₅, hCent, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, hInc⟩ :=
    conway_icosahedron_variation_exists ha hb hc hsum hABC
  exact ⟨hABC, ⟨H₀', H₁', H₂', H₃', H₄', H₅', hCap0', hCap1', hCap2'⟩, H₁, H₃, H₅, hCent, hInc⟩

end Papers.arxiv_1804_04024

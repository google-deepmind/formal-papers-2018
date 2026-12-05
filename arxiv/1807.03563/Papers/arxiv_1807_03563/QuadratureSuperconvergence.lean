module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v1),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03563.QuadratureAccuracy

import Mathlib.Analysis.Calculus.Taylor

/-!
# Even-`p` Superconvergence Analysis and Counterexample Witnesses (`arXiv:1807.03563v1`)

Formalization of the even-$p$ order-upgrade remark (`Quadrature.tex:350–352`) of Falini,
Giannelli, Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM with hierarchical B-splines based
on quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`), proved under standard Lean
axioms:

1. **B-Spline & Nodal Quasi-Interpolant Reflection Symmetries**:
   * General knot-reversal symmetry (`basis_rev_eq_of_knot_symm`), cardinal reference B-spline
     symmetry (`cardinalBSpline_symm`), interior level-`ℓ` uniform hierarchical B-spline
     symmetry $B^{\mathcal{H}}_{\ell, d + i}(c_1 + c_2 - t) = B^{\mathcal{H}}_{\ell, d + i}(t)$
     (`hierarchicalBasis_uniform_interior_symm`), and odd-function antisymmetry of the uniform
     nodal quasi-interpolant (`nodalSplineQuasiInterp_symm_of_odd`).
2. **Even-$p$ Order Upgrade (`Quadrature.tex:350–352`)**:
   * Whenever $p$ is even and $B \in \mathrm{splineSpace}\,\Xi_B$ is symmetric about
     $(c_1 + c_2)/2$ a.e. on $(c_1, c_2)$, `\eqref{Q2}` integrates $B \cdot P$ exactly for every
     polynomial $P$ of degree $\le p + 1$ (`regularBsplineQuad_eval_poly_of_even_of_symm`).
   * Consequently, for every interior uniform hierarchical B-spline $j = d + i$ and
     $g \in C^{p+2}[c_1, c_2]$, `regularQuadError` achieves upgraded $O(h_{\ell_i}^{p+3})$
     accuracy (`abs_regularQuadError_le_of_even_of_symm`).
   * For `\eqref{Q3}`, when $B$ is symmetric about $(c_1 + c_2)/2$ a.e. **and** the source
     point sits at the midpoint $s = (c_1 + c_2)/2$ (`singularSplitKernel_midpoint_symm`),
     `\eqref{Q3}` integrates $K_2(s, \cdot) B \cdot P$ exactly up to degree $p + 1$
     (`singularBsplineQuad_eval_poly_of_even_of_symm`) and achieves $O(h_{\ell_i}^{p+3}
     |\log h_{\ell_i}|)$ accuracy (`abs_singularQuadError_le_midpoint_of_even_of_symm`).
3. **Asymmetric Boundary & Endpoint-Singularity Witnesses (`Quadrature.tex:350–352`)**:
   * Explicit non-exactness witnesses on $[0, 1]$ with $p = 2, n = 2$ for
     $g(t) = (t - 1/2)^3$ (`deg = p + 1 = 3`):
     - `boundary_regularQuadError_two_two_cube_ne_zero`: the nonsymmetric clamped left-boundary
       quadratic B-spline $B(t) = (1 - t)^2$ yields `regularQuadError = 1 / 120 ≠ 0`.
     - `singularQuadError_open_zero_one_cube_ne_zero`: even with symmetric $B \equiv 1$ (`d = 0`),
       placing $s = 0$ at an endpoint breaks symmetry of $\log|s - t|$ and yields
       `singularQuadError = -1 / 48 ≠ 0`.
     - `singularQuadError_open_endpoint_scaling`: for every cell width $h > 0$ on $[0, h]$ with
       $g_h(t) = (t - h/2)^3$ ($\|D^3 g_h\|_\infty = 6$), `singularQuadError` at $s = 0$ equals
       $-h^4 / 48 = \Theta(h^{p+2})$, confirming absence of an unqualified $O(h^{p+3}|\log h|)$
       gain at asymmetric source points.

## Main declarations

* `Papers.«arxiv-1807.03563».basis_rev_eq_of_knot_symm`,
  `Papers.«arxiv-1807.03563».cardinalBSpline_symm`,
  `Papers.«arxiv-1807.03563».hierarchicalBasis_uniform_interior_symm`,
  `Papers.«arxiv-1807.03563».nodalSplineQuasiInterp_symm_of_odd`,
  `Papers.«arxiv-1807.03563».singularSplitKernel_midpoint_symm`
* `Papers.«arxiv-1807.03563».regularBsplineQuad_eval_poly_of_even_of_symm`,
  `Papers.«arxiv-1807.03563».abs_regularQuadError_le_of_even_of_symm`,
  `Papers.«arxiv-1807.03563».singularBsplineQuad_eval_poly_of_even_of_symm`,
  `Papers.«arxiv-1807.03563».abs_singularQuadError_le_midpoint_of_even_of_symm`
* `Papers.«arxiv-1807.03563».boundary_regularQuadError_two_two_cube_ne_zero`,
  `Papers.«arxiv-1807.03563».singularQuadError_open_zero_one_cube_ne_zero`,
  `Papers.«arxiv-1807.03563».singularQuadError_open_endpoint_scaling`

## Source correspondence

* `Quadrature.tex` (`arXiv:1807.03563v1`, lines 350–352):
  Remark on single-order accuracy gain for even $p$.
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ContDiff Interval Real Topology

namespace Papers.arxiv_1807_03563

/-! ### 1. B-Spline and Quasi-Interpolant Reflection Symmetries -/

theorem basis_rev_eq_of_knot_symm {k k' : ℕ → ℝ} {C : ℝ} {M : ℕ}
    (hsymm : ∀ q ≤ M, k' q = C - k (M - q)) :
    ∀ (p I : ℕ) {x : ℝ}, I + p + 1 ≤ M → (∀ q ≤ M, x ≠ k' q) →
      BSpline.basis k' p I x = BSpline.basis k p (M - (I + p + 1)) (C - x)
  | 0, I, x, hle, hne => by
    have hI : k' I = C - k (M - I) := hsymm I (by omega)
    have hI1 : k' (I + 1) = C - k (M - (I + 1)) := hsymm (I + 1) hle
    have hne0 : x ≠ k' I := hne I (by omega)
    have hne1 : x ≠ k' (I + 1) := hne (I + 1) hle
    rw [BSpline.basis_zero_apply, BSpline.basis_zero_apply,
      show M - (I + 0 + 1) = M - (I + 1) by omega,
      show M - (I + 1) + 1 = M - I by omega]
    by_cases hc : k' I ≤ x ∧ x < k' (I + 1)
    · have hk1 : k (M - (I + 1)) ≤ C - x := by rw [hI1] at hc; linarith [hc.2]
      have hk2 : C - x < k (M - I) := by
        have hlt : k' I < x := lt_of_le_of_ne hc.1 hne0.symm
        rw [hI] at hlt; linarith
      simp only [hc, hk1, hk2, and_self, ↓reduceIte]
    · have hnc : ¬ (k (M - (I + 1)) ≤ C - x ∧ C - x < k (M - I)) := by
        rintro ⟨ha, hb⟩
        apply hc
        refine ⟨?_, ?_⟩
        · rw [hI]; linarith
        · have hne' : C - x ≠ k (M - (I + 1)) := fun heq ↦ hne1 (by rw [hI1]; linarith)
          have hlt := lt_of_le_of_ne ha hne'.symm
          rw [hI1]; linarith
      simp only [hc, hnc, ↓reduceIte]
  | p + 1, I, x, hle, hne => by
    let J := M - (I + p + 2)
    have h1 := basis_rev_eq_of_knot_symm hsymm p I (by omega) hne
    have h2 := basis_rev_eq_of_knot_symm hsymm p (I + 1) (by omega) hne
    have hJ : M - (I + p + 1) = J + 1 := by omega
    have hJ' : M - (I + 1 + p + 1) = J := by omega
    rw [hJ] at h1; rw [hJ'] at h2
    have hk_J : k' (I + p + 2) = C - k J := hsymm (I + p + 2) hle
    have hk_J1 : k' (I + p + 1) = C - k (J + 1) := by
      simpa only [hJ] using hsymm (I + p + 1) (by omega)
    have hk_Jp1 : k' (I + 1) = C - k (J + p + 1) := by
      have hidx : M - (I + 1) = J + p + 1 := by omega
      simpa only [hidx] using hsymm (I + 1) (by omega)
    have hk_Jp2 : k' I = C - k (J + p + 2) := by
      have hidx : M - I = J + p + 2 := by omega
      simpa only [hidx] using hsymm I (by omega)
    have hM : M - (I + (p + 1) + 1) = J := by omega
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, hM, add_comm]
    congr 1
    · have heq_k : k' (I + p + 2) = k' (I + 1) ↔ k (J + p + 1) = k J := by
        rw [hk_J, hk_Jp1]; constructor <;> intro h <;> linarith
      by_cases h : k' (I + p + 2) = k' (I + 1)
      · simp only [h, heq_k.mp h, ↓reduceIte]
      · simp only [h, mt heq_k.mpr h, ↓reduceIte]
        rw [h2, hk_J, hk_Jp1]
        have hd : (C - k J) - (C - k (J + p + 1)) = k (J + p + 1) - k J := by ring
        have hn' : (C - k J) - x = (C - x) - k J := by ring
        rw [hd, hn']
    · have heq_k : k' (I + p + 1) = k' I ↔ k (J + p + 2) = k (J + 1) := by
        rw [hk_J1, hk_Jp2]; constructor <;> intro h <;> linarith
      by_cases h : k' (I + p + 1) = k' I
      · simp only [h, heq_k.mp h, ↓reduceIte]
      · simp only [h, mt heq_k.mpr h, ↓reduceIte]
        rw [h1, hk_J1, hk_Jp2]
        have hd : (C - k (J + 1)) - (C - k (J + p + 2)) = k (J + p + 2) - k (J + 1) := by ring
        have hn' : x - (C - k (J + p + 2)) = k (J + p + 2) - (C - x) := by ring
        rw [hd, hn']

/-- Reflection symmetry of the cardinal reference B-spline $b_0((d + 1) - u) = b_0(u)$ off the
integer breakpoints $\{0, \dots, d + 1\}$. -/
theorem cardinalBSpline_symm (d : ℕ) {u : ℝ} (hu : ∀ q ≤ d + 1, u ≠ (q : ℝ)) :
    BSpline.basis (fun j : ℕ ↦ (j : ℝ)) d 0 ((d + 1 : ℝ) - u) =
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) d 0 u := by
  symm
  have h := basis_rev_eq_of_knot_symm (k := fun j : ℕ ↦ (j : ℝ)) (k' := fun j : ℕ ↦ (j : ℝ))
    (C := (d + 1 : ℝ)) (M := d + 1) (fun q hq ↦ by
      rw [Nat.cast_sub hq]; push_cast; ring) d 0 (by omega) hu
  simpa only [zero_add, Nat.sub_self] using h

/-- Reflection symmetry of every interior level-`ℓ` uniform hierarchical B-spline
$B^{\mathcal{H}}_{\ell, d + i}(c_1 + c_2 - t) = B^{\mathcal{H}}_{\ell, d + i}(t)$ off its
interior breakpoints. -/
theorem hierarchicalBasis_uniform_interior_symm {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + d + 1 ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ))
    {t : ℝ} (ht : ∀ q ≤ d + 1,
      (t - a) / dyadicCellSize h₀ ℓ - (i : ℝ) ≠ (q : ℝ)) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    BSpline.hierarchicalBasis k₀ d m₀ ℓ (d + i) (kℓ (d + i) + kℓ (2 * d + i + 1) - t) =
      BSpline.hierarchicalBasis k₀ d m₀ ℓ (d + i) t := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set h := dyadicCellSize h₀ ℓ
  have h1 : kℓ (d + i) = a + (i : ℝ) * h := by
    dsimp only [kℓ, h]
    rw [BSpline.iteratedBisectKnot_uniform hk₀ hunif ℓ (by omega), dyadicCellSize_def]
  have h2 : kℓ (2 * d + i + 1) = a + ((i + d + 1 : ℕ) : ℝ) * h := by
    dsimp only [kℓ, h]
    rw [show 2 * d + i + 1 = d + (i + d + 1) by omega,
      BSpline.iteratedBisectKnot_uniform hk₀ hunif ℓ hi, dyadicCellSize_def]
  have harg : (kℓ (d + i) + kℓ (2 * d + i + 1) - t - a) / h - (i : ℝ) =
      (d + 1 : ℝ) - ((t - a) / h - (i : ℝ)) := by
    rw [h1, h2]
    have hh_ne : h ≠ 0 := (dyadicCellSize_pos hh₀ ℓ).ne'
    push_cast; field_simp [hh_ne]; ring
  dsimp only [kℓ]
  rw [hierarchicalBasis_uniform_interior_eq_cardinal hk₀ hh₀ hunif hi,
    hierarchicalBasis_uniform_interior_eq_cardinal hk₀ hh₀ hunif hi]
  dsimp only [h] at harg
  rw [harg]
  exact cardinalBSpline_symm d ht

theorem nodalSplineQuasiInterp_symm_of_odd {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc c₁ c₂, g (c₁ + c₂ - t) = -g t) :
    ∀ᵐ t ∂volume, t ∈ Set.Ioo c₁ c₂ →
      Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g (c₁ + c₂ - t) =
        - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t := by
  set Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
  have hΞ₁ := Quadrature.isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hc
  let E : Finset ℝ := (Finset.range (n + 2 * p + 1)).image Ξ₁.expandedKnot
  have hnull : volume (E : Set ℝ) = 0 := E.finite_toSet.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht ht_oo
  have ht_lt : t < Ξ₁.lastKnot := by
    rw [Quadrature.lastKnot_uniformOpenKnotVector]; exact ht_oo.2
  have ht_rev_lt : c₁ + c₂ - t < Ξ₁.lastKnot := by
    rw [Quadrature.lastKnot_uniformOpenKnotVector]; linarith [ht_oo.1]
  have hne_knots : ∀ q ≤ n + 2 * p, t ≠ Ξ₁.expandedKnot q := fun q hq heq ↦
    ht (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), heq.symm⟩))
  have hsymm_k : ∀ q ≤ n + 2 * p,
      Ξ₁.expandedKnot q = (c₁ + c₂) - Ξ₁.expandedKnot (n + 2 * p - q) := fun q hq ↦ by
    rw [Quadrature.expandedKnot_uniformOpenKnotVector hn,
      Quadrature.expandedKnot_uniformOpenKnotVector hn]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hnat : min n (n + 2 * p - q - p) = n - min n (q - p) := by omega
    rw [hnat, Nat.cast_sub (Nat.min_le_left n (q - p))]
    field_simp [hn_ne]; ring
  have hbasis_symm : ∀ m : Fin (n + p),
      BSpline.clampedBasisFun Ξ₁ m.val (c₁ + c₂ - t) =
        BSpline.clampedBasisFun Ξ₁ (Fin.rev m).val t := fun m ↦ by
    rw [BSpline.clampedBasisFun_eq_basis_of_lt hΞ₁ _ ht_rev_lt,
      BSpline.clampedBasisFun_eq_basis_of_lt hΞ₁ _ ht_lt,
      Quadrature.uniformOpenKnotVector_degree]
    symm
    have h := basis_rev_eq_of_knot_symm hsymm_k p (Fin.rev m).val (by rw [Fin.val_rev]; omega)
      hne_knots
    rwa [show n + 2 * p - ((Fin.rev m).val + p + 1) = m.val by rw [Fin.val_rev]; omega] at h
  have hcoeff_symm : ∀ m : Fin (n + p),
      Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g (Fin.rev m) =
        - Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g m := fun m ↦ by
    rw [Quadrature.nodalSplineQuasiInterpCoeff_apply, Quadrature.nodalSplineQuasiInterpCoeff_apply,
      ← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
    simp only [Fin.revPerm_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Quadrature.uniformBreakpoint_rev hn c₁ c₂ r,
      hg _ (Quadrature.uniformBreakpoint_mem_Icc n hc.le r),
      Quadrature.splineQuasiInterpMatrix_symm hn hpn r m]
    ring
  rw [Quadrature.nodalSplineQuasiInterp_apply, Quadrature.nodalSplineQuasiInterp_apply,
    ← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
  simp only [Fin.revPerm_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hcoeff_symm m, hbasis_symm (Fin.rev m), Fin.rev_rev]
  ring

/-! ### 2. Even-`p` Polynomial Exactness and $O(h^{p+3})$ Superconvergence -/

/-- **Even-$p$ polynomial exactness of `\eqref{Q2}` (`Quadrature.tex:350–352`)**: whenever `Even p`,
`1 ≤ n`, `p ≤ n`, `c₁ < c₂`, and `B ∈ BSpline.splineSpace Ξ_B` is symmetric about `(c₁ + c₂)/2`
a.e. on `(c₁, c₂)` (e.g. every interior uniform B-spline), `regularBsplineQuad` integrates
`B * P.eval` **exactly** for every polynomial `P` of degree `≤ p + 1`. -/
theorem regularBsplineQuad_eval_poly_of_even_of_symm {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B)
    (hB_symm : ∀ᵐ t ∂volume, t ∈ Set.Ioo c₁ c₂ → B (c₁ + c₂ - t) = B t)
    {P : ℝ[X]} (hP : P.natDegree ≤ p + 1) :
    regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ P.eval t) =
      regularBsplineIntegral B (fun t ↦ P.eval t) c₁ c₂ := by
  let mid : ℝ := (c₁ + c₂) / 2
  let Q₀ : ℝ[X] := (X - C mid) ^ (p + 1)
  have hQ₀_monic : Q₀.Monic := (Polynomial.monic_X_sub_C mid).pow (p + 1)
  have hQ₀_deg : Q₀.natDegree = p + 1 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let c : ℝ := P.coeff (p + 1)
  let R : ℝ[X] := P - C c * Q₀
  have hR_deg : R.natDegree ≤ p := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    simp only [R, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
    · have hlead : Q₀.coeff (p + 1) = 1 := by rw [← hQ₀_deg]; exact hQ₀_monic.leadingCoeff
      rw [hlead, mul_one, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₀_deg ▸ hgt), mul_zero, sub_zero]
  have hodd : Odd (p + 1) := hp.add_one
  let q : ℝ → ℝ := fun t ↦ (t - mid) ^ (p + 1)
  have hq_odd : ∀ t : ℝ, q (c₁ + c₂ - t) = -q t := fun t ↦ by
    dsimp [q, mid]
    rw [show (c₁ + c₂ - t - (c₁ + c₂) / 2 : ℝ) = -(t - (c₁ + c₂) / 2) by ring, hodd.neg_pow]
  have hB_int : IntervalIntegrable B volume c₁ c₂ := by
    have hi := intervalIntegrable_of_mem_splineSpace hΞ_B hB
    rwa [hf, hl] at hi
  have hB_meas := measurable_of_mem_splineSpace hB
  obtain ⟨M_B, hMB_nn, hMB⟩ := exists_bound_of_mem_splineSpace hΞ_B hB
  have hquad_q : regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B q =
      regularBsplineIntegral B q c₁ c₂ := by
    rw [regularBsplineQuad_eq_integral_mul_quasiInterp hn hc hΞ_B hf hl hB]
    have hcont_q : Continuous q := by dsimp [q]; fun_prop
    have hqi_symm := nodalSplineQuasiInterp_symm_of_odd hn hpn hc (fun t _ ↦ hq_odd t)
    have hint_Bqi := intervalIntegrable_mul_of_abs_le hMB_nn
      (intervalIntegrable_nodalSplineQuasiInterp (p := p) hn hc q) hB_meas hMB
    have hint_Bq := intervalIntegrable_mul_of_abs_le hMB_nn
      (hcont_q.intervalIntegrable c₁ c₂) hB_meas hMB
    let I := ∫ t in c₁..c₂, B t * (q t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ B t * (q t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t)) (c₁ + c₂)
      (a := c₁) (b := c₂)
    simp only [add_sub_cancel_left, add_sub_cancel_right] at hcomp
    have hnull_end : volume ({c₁, c₂} : Set ℝ) = 0 :=
      (Set.toFinite {c₁, c₂}).measure_zero volume
    have hI_neg : I = -I := by
      calc I = ∫ t in c₁..c₂,
            B (c₁ + c₂ - t) * (q (c₁ + c₂ - t) -
              Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q (c₁ + c₂ - t)) := hcomp.symm
        _ = ∫ t in c₁..c₂,
            -(B t * (q t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t)) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hB_symm, hqi_symm, compl_mem_ae_iff.mpr hnull_end] with t hB1 hq1 hne ht
          rw [Set.uIoc_of_le hc.le] at ht
          have htoo : t ∈ Set.Ioo c₁ c₂ := ⟨ht.1, lt_of_le_of_ne ht.2 fun heq ↦
            hne (by simp [heq])⟩
          rw [hB1 htoo, hq1 htoo, hq_odd t]
          ring
        _ = -I := intervalIntegral.integral_neg
    have hI0 : I = 0 := by linarith
    have heq0 : (∫ t in c₁..c₂, B t * q t) -
        (∫ t in c₁..c₂, B t * Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t) = 0 := by
      rw [← intervalIntegral.integral_sub hint_Bq hint_Bqi]
      simpa [I, mul_sub] using hI0
    simp only [regularBsplineIntegral_apply]
    exact (sub_eq_zero.mp heq0).symm
  have hP_decomp : (fun t ↦ P.eval t) = fun t ↦ R.eval t + c * q t := by
    ext t
    have hPR : P = R + C c * Q₀ := by simp [R]
    conv_lhs => rw [hPR]
    simp [Q₀, q]
  rw [hP_decomp]
  have hcont_R : Continuous fun t ↦ R.eval t :=
    Polynomial.induction_on' R (fun p₁ p₂ _ _ ↦ by simp only [eval_add]; fun_prop)
      fun _ _ ↦ by simp only [eval_monomial]; fun_prop
  have hcont_q : Continuous q := by dsimp [q]; fun_prop
  have hlin_quad : regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B)
      B (fun t ↦ R.eval t + c * q t) =
      regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ R.eval t) +
        c * regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B q := by
    simp only [regularBsplineQuad_apply, dotProduct, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin_int : regularBsplineIntegral B (fun t ↦ R.eval t + c * q t) c₁ c₂ =
      regularBsplineIntegral B (fun t ↦ R.eval t) c₁ c₂ +
        c * regularBsplineIntegral B q c₁ c₂ := by
    simp only [regularBsplineIntegral_apply]
    have h1 : IntervalIntegrable (fun t ↦ B t * R.eval t) volume c₁ c₂ :=
      hB_int.mul_continuousOn hcont_R.continuousOn
    have h2 : IntervalIntegrable (fun t ↦ B t * q t) volume c₁ c₂ :=
      hB_int.mul_continuousOn hcont_q.continuousOn
    rw [show (fun t ↦ B t * (R.eval t + c * q t)) =
        fun t ↦ B t * R.eval t + c * (B t * q t) by ext t; ring]
    rw [intervalIntegral.integral_add h1 (h2.const_mul c), intervalIntegral.integral_const_mul]
  rw [hlin_quad, hlin_int,
    regularBsplineQuad_eval_poly hn hpn hc hΞ_B hf hl hB hR_deg, hquad_q]

/-- **Upgraded even-$p$ regular quadrature error bound (`Quadrature.tex:350–352`)**: for `Even p`
and any interior uniform hierarchical B-spline `j := d + i`, `regularQuadError` improves by one full
order from $O(h_{\ell_i}^{p+2})$ to $O(h_{\ell_i}^{p+3})$ on $g \in C^{p+2}$. -/
theorem abs_regularQuadError_le_of_even_of_symm {k₀ : ℕ → ℝ} {d m₀ n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + d + 1 ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ))
    {g : ℝ → ℝ} {B_g : ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
      (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))))
    (hBg : ∀ t ∈ Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1)),
      ‖iteratedDerivWithin (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))) t‖ ≤ B_g) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ (d + i)
    let c₂ := kℓ (2 * d + i + 1)
    let Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ (d + i)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
    let B := localHierarchicalSpline k₀ d m₀ ℓ (d + i)
    let h := dyadicCellSize h₀ ℓ
    let C_even := (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
      |Quadrature.splineQuasiInterpMatrix n p r m|) * (d + 1 : ℝ) ^ (p + 2) /
      (((p + 1).factorial : ℕ) : ℝ)
    |regularQuadError n p c₁ c₂ Ξ_prod B g| ≤ C_even * h ^ (p + 3) * B_g := by
  set j := d + i
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ) := by
    rw [BSpline.numBasis_def]; rw [BSpline.numSpans_def] at hi; omega
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set c₁ := kℓ (d + i)
  set c₂ := kℓ (2 * d + i + 1)
  have h2d : d + i + d + 1 = 2 * d + i + 1 := by omega
  set Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ j
  set Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
  set B := localHierarchicalSpline k₀ d m₀ ℓ j
  set h := dyadicCellSize h₀ ℓ
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hc : c₁ < c₂ := by simpa [j, h2d] using hsub.2.2.2.1
  have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj
  have hmem := localHierarchicalSpline_mem_splineSpace hk₀ hj
  have hf : Ξ_B.firstKnot = c₁ := firstKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hl : Ξ_B.lastKnot = c₂ := by
    simpa [j, h2d] using lastKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hB_symm : ∀ᵐ t ∂volume, t ∈ Set.Ioo c₁ c₂ → B (c₁ + c₂ - t) = B t := by
    let G : Finset ℝ := (Finset.range (d + 2)).image
      (fun q : ℕ ↦ a + ((i + q : ℕ) : ℝ) * h)
    have hnull : volume (G : Set ℝ) = 0 := G.finite_toSet.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht htoo
    have ht_lt1 : t < c₂ := htoo.2
    have ht_lt2 : c₁ + c₂ - t < c₂ := by linarith [htoo.1]
    dsimp only [B]
    rw [localHierarchicalSpline_eq_hierarchicalBasis_of_lt hk₀ hh₀ hunif hj
          (by dsimp only [j]; rw [h2d]; exact ht_lt2),
      localHierarchicalSpline_eq_hierarchicalBasis_of_lt hk₀ hh₀ hunif hj
          (by dsimp only [j]; rw [h2d]; exact ht_lt1)]
    refine hierarchicalBasis_uniform_interior_symm hk₀ hh₀ hunif hi fun q hq heq ↦ ?_
    apply ht
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩)
    have hh_ne : h ≠ 0 := (dyadicCellSize_pos hh₀ ℓ).ne'
    have hq_eq : (t - a) / h = ((i + q : ℕ) : ℝ) := by push_cast; linarith
    calc a + ((i + q : ℕ) : ℝ) * h = a + ((t - a) / h) * h := by rw [hq_eq]
      _ = t := by field_simp [hh_ne]; ring
  let T : ℝ[X] := ∑ k ∈ Finset.range (p + 2),
    C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc c₁ c₂) c₁) * (X - C c₁) ^ k
  have hT_deg : T.natDegree ≤ p + 1 := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le
    fun k hk ↦ (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hT_eval : ∀ s : ℝ, T.eval s = taylorWithinEval g (p + 1) (Set.Icc c₁ c₂) c₁ s := fun s ↦ by
    rw [taylor_within_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]; ring
  set M : ℝ := B_g * (c₂ - c₁) ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ)
  have hrem : ∀ s ∈ Set.Icc c₁ c₂, |g s - T.eval s| ≤ M := fun s hs ↦ by
    rw [hT_eval, ← Real.norm_eq_abs]
    have hbd := taylor_mean_remainder_bound (n := p + 1) hg hs
      (by rw [show (p + 1 + 1 : ℕ) = p + 2 by omega]; exact hBg)
    refine hbd.trans ?_
    have hBg_nn : 0 ≤ B_g := (norm_nonneg _).trans (hBg c₁ (Set.left_mem_Icc.mpr hc.le))
    dsimp [M]; gcongr
    · exact sub_nonneg.mpr hs.1
    · linarith [hs.2]
  have hBg_nn : 0 ≤ B_g := (norm_nonneg _).trans (hBg c₁ (Set.left_mem_Icc.mpr hc.le))
  have hM_nn : 0 ≤ M := by positivity
  have hrem_qi : ∀ x ∈ Set.Icc c₁ c₂,
      |g x - T.eval x - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x| ≤
        (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
          |Quadrature.splineQuasiInterpMatrix n p r m|) * M := by
    intro x hx
    have hqi_bd : |Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x| ≤
        (∑ m : Fin (n + p), ∑ r : Fin (n + 1),
          |Quadrature.splineQuasiInterpMatrix n p r m|) * M := by
      rw [Quadrature.nodalSplineQuasiInterp_apply, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      have hk₁ := (Quadrature.isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hc).isAdmissible
      have hm₁ := (Quadrature.uniformOpenKnotVector n p c₁ c₂).expandedKnot_monotone hk₁
      rw [abs_mul, BSpline.clampedBasisFun_apply,
        abs_of_nonneg (BSpline.clampedBasis_nonneg hm₁ _ _ _ _)]
      have hcoeff : |Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ (fun s ↦ g s - T.eval s) m| ≤
          (∑ r : Fin (n + 1), |Quadrature.splineQuasiInterpMatrix n p r m|) * M := by
        rw [Quadrature.nodalSplineQuasiInterpCoeff_apply, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (hrem _ (Quadrature.uniformBreakpoint_mem_Icc n hc.le r)) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (BSpline.clampedBasis_le_one hm₁ _ _ _ _)
        (abs_nonneg _)).trans (by simpa only [mul_one, Finset.sum_mul] using hcoeff)
    calc |(g x - T.eval x) - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x|
        ≤ |g x - T.eval x| +
            |Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x| := abs_sub _ _
      _ ≤ M + (∑ m : Fin (n + p), ∑ r : Fin (n + 1),
            |Quadrature.splineQuasiInterpMatrix n p r m|) * M := add_le_add (hrem x hx) hqi_bd
      _ = _ := by ring
  have hT_exact := regularBsplineQuad_eval_poly_of_even_of_symm hp hn hpn hc hcl hf hl hmem
    hB_symm hT_deg
  have hT_cont : Continuous fun t : ℝ ↦ T.eval t :=
    Polynomial.induction_on' T (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [eval_add]; fun_prop)
      fun _ _ ↦ by simp only [eval_monomial]; fun_prop
  have hB_meas := measurable_of_mem_splineSpace hmem
  have hmono := Ξ_B.expandedKnot_monotone hcl.isAdmissible
  have hB_nn : ∀ t, 0 ≤ B t := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_nonneg hmono _ _ _ _
  have hB_le : ∀ t, B t ≤ 1 := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_le_one hmono _ _ _ _
  have hg_sub_cont : ContinuousOn (fun t ↦ g t - T.eval t) (Set.Icc c₁ c₂) :=
    hg.continuousOn.sub hT_cont.continuousOn
  have herr_sub := regularQuadError_sub_poly hc.le hcl hmem hg.continuousOn hT_exact
  have herr_eq : regularQuadError n p c₁ c₂ Ξ_prod B g =
      ∫ t in c₁..c₂, B t *
        ((g t - T.eval t) -
          Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) t) := by
    rw [herr_sub]
    exact regularQuadError_eq_integral_sub_quasiInterp (p := p) hn hc hcl hf hl hmem hg_sub_cont
  set S_mat : ℝ := 1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
    |Quadrature.splineQuasiInterpMatrix n p r m|
  have hS_nn : 0 ≤ S_mat := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hint_err : IntervalIntegrable
      (fun t ↦ B t * ((g t - T.eval t) -
        Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) t))
      volume c₁ c₂ :=
    intervalIntegrable_mul_of_abs_le zero_le_one
      ((hg_sub_cont.intervalIntegrable_of_Icc hc.le).sub
        (intervalIntegrable_nodalSplineQuasiInterp (p := p) hn hc _))
      hB_meas (fun t ↦ by rw [abs_of_nonneg (hB_nn t)]; exact hB_le t)
  have hB_int : IntervalIntegrable B volume c₁ c₂ := by
    have hi := intervalIntegrable_of_mem_splineSpace hcl hmem
    rwa [hf, hl] at hi
  have hint_B_le : ∫ t in c₁..c₂, B t ≤ h := by
    have hiB := integral_localHierarchicalSpline_le hk₀ hh₀ hunif hj
    dsimp only [c₁, c₂, B, h, kℓ]
    dsimp only [j] at hiB
    rw [h2d] at hiB
    exact hiB
  have hM_le : M ≤ B_g * (d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ) := by
    dsimp only [M]
    have hle_diff : c₂ - c₁ ≤ (d + 1 : ℝ) * h := by
      dsimp only [c₁, c₂, h, kℓ]
      simpa only [j, h2d] using hsub.2.2.1
    have hpow : (c₂ - c₁) ^ (p + 2) ≤ ((d + 1 : ℝ) * h) ^ (p + 2) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hc.le) hle_diff _
    rw [mul_pow] at hpow
    calc B_g * (c₂ - c₁) ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ)
        ≤ B_g * ((d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2)) / (((p + 1).factorial : ℕ) : ℝ) := by
          gcongr
      _ = B_g * (d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ) := by ring
  dsimp only
  have hgoal_lhs :
      regularQuadError n p (kℓ j) (kℓ (2 * d + i + 1))
        (bsplineProductKnotVector n p (kℓ j) (kℓ (2 * d + i + 1)) Ξ_B) B g =
      regularQuadError n p c₁ c₂ Ξ_prod B g := rfl
  rw [hgoal_lhs, herr_eq, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hc.le).trans ?_
  have hmono_int := intervalIntegral.integral_mono_on hc.le hint_err.norm
    (hB_int.mul_const (S_mat * M)) fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn t)]
      exact mul_le_mul_of_nonneg_left (hrem_qi t ht) (hB_nn t)
  rw [intervalIntegral.integral_mul_const] at hmono_int
  have hSM_nn : 0 ≤ S_mat * M := mul_nonneg hS_nn hM_nn
  have hh_nn : 0 ≤ h := (dyadicCellSize_pos hh₀ ℓ).le
  calc ∫ t in c₁..c₂, ‖B t * ((g t - T.eval t) -
          Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) t)‖
      ≤ (∫ t in c₁..c₂, B t) * (S_mat * M) := hmono_int
    _ ≤ h * (S_mat * (B_g * (d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2) /
          (((p + 1).factorial : ℕ) : ℝ))) :=
        mul_le_mul hint_B_le (mul_le_mul_of_nonneg_left hM_le hS_nn) hSM_nn hh_nn
    _ = (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
          |Quadrature.splineQuasiInterpMatrix n p r m|) * (d + 1 : ℝ) ^ (p + 2) /
          (((p + 1).factorial : ℕ) : ℝ) * h ^ (p + 3) * B_g := by
        dsimp only [S_mat]
        rw [show p + 3 = (p + 2) + 1 by omega, pow_succ]
        ring

/-! ### 3. Asymmetric Boundary & Endpoint-Singularity Non-Exactness Witnesses -/

private lemma nodalSplineQuasiInterp_two_two_cube_centered (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Quadrature.nodalSplineQuasiInterp 2 2 0 1 (fun t : ℝ ↦ (t - 1 / 2) ^ 3) x =
      (1 / 4 : ℝ) * (x - 1 / 2) := by
  let L : ℝ[X] := C (1 / 4 : ℝ) * (X - C (1 / 2 : ℝ))
  have hL_deg : L.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Polynomial.natDegree_X_sub_C]; omega)
  have hcongr : ∀ r : Fin (2 + 1),
      (Quadrature.uniformBreakpoint 2 0 1 r - 1 / 2 : ℝ) ^ 3 =
        L.eval (Quadrature.uniformBreakpoint 2 0 1 r) := fun r ↦ by
    fin_cases r <;> simp [L, Quadrature.uniformBreakpoint_apply] <;> norm_num
  rw [Quadrature.nodalSplineQuasiInterp_congr 2 2 0 1 (g₂ := fun t ↦ L.eval t) hcongr,
    Quadrature.nodalSplineQuasiInterp_eval_poly (by decide) le_rfl zero_lt_one hL_deg hx]
  simp [L]

/-- **Boundary non-upgrade witness for `\eqref{Q2}` (`Quadrature.tex:350–352`)**: on `[0, 1]` with
`d = p = 2, n = 2`, the nonsymmetric clamped left-boundary quadratic B-spline $B(t) = (1 - t)^2$
does not integrate $t \mapsto (t - 1/2)^3$ (`deg = p + 1 = 3`) exactly under `\eqref{Q2}`
(`regularQuadError = 1 / 120 ≠ 0`). -/
theorem boundary_regularQuadError_two_two_cube_ne_zero :
    let Ξ_B := Quadrature.uniformOpenKnotVector 1 2 0 1
    let Ξ_prod := bsplineProductKnotVector 2 2 0 1 Ξ_B
    let B := BSpline.clampedBasisFun Ξ_B 0
    regularQuadError 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) = 1 / 120 ∧
      regularQuadError 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) ≠ 0 := by
  intro Ξ_B Ξ_prod B
  have hΞ : Ξ_B.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector zero_lt_one
  have hB : B ∈ BSpline.splineSpace Ξ_B := BSpline.clampedBasisFun_mem_splineSpace Ξ_B ⟨0, by
    rw [Quadrature.numBasis_uniformOpenKnotVector le_rfl]; decide⟩
  have herr_eq := regularQuadError_eq_integral_sub_quasiInterp (n := 2) (p := 2) (by decide)
    zero_lt_one hΞ (Quadrature.firstKnot_uniformOpenKnotVector 1 2 0 1)
    (Quadrature.lastKnot_uniformOpenKnotVector 1 2 0 1) hB
    (by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 2) ^ 3).continuousOn
  have hB_poly : ∀ t ∈ Set.Ico (0 : ℝ) 1, B t = (1 - t) ^ 2 := fun t ht ↦ by
    have hk : ∀ q ≤ 3, Ξ_B.expandedKnot q = if q ≤ 2 then 0 else 1 := fun q hq ↦ by
      rw [Quadrature.expandedKnot_uniformOpenKnotVector le_rfl]
      rcases le_or_gt q 2 with h | h
      · simp [h, show q - 2 = 0 by omega]
      · simp [show ¬ q ≤ 2 by omega, show min 1 (q - 2) = 1 by omega]
    have hlt1 : t < 1 := (Set.mem_Ico.mp ht).2
    rw [show B = BSpline.clampedBasisFun Ξ_B 0 by rfl,
      BSpline.clampedBasisFun_eq_basis_of_lt hΞ 0
        (by rw [Quadrature.lastKnot_uniformOpenKnotVector]; exact hlt1),
      Quadrature.uniformOpenKnotVector_degree,
      BSpline.basis_succ_apply, BSpline.basis_succ_apply, BSpline.basis_succ_apply]
    simp only [BSpline.basis_zero_apply]
    norm_num
    rw [hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]
    have ht0 : 0 ≤ t ∧ t < 1 := Set.mem_Ico.mp ht
    norm_num
    simp only [ht0, and_self, ↓reduceIte]
    ring
  have hae : (∫ t in (0 : ℝ)..1, B t * ((t - 1 / 2) ^ 3 -
        Quadrature.nodalSplineQuasiInterp 2 2 0 1 (fun s ↦ (s - 1 / 2) ^ 3) t)) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * ((t - 1 / 2) ^ 3 - (1 / 4) * (t - 1 / 2)) := by
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := (Set.finite_singleton 1).measure_zero volume
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hlt : t < 1 := lt_of_le_of_ne hmem.2 (fun heq ↦ ht (Set.mem_singleton_iff.mpr heq))
    rw [hB_poly t ⟨hmem.1.le, hlt⟩,
      nodalSplineQuasiInterp_two_two_cube_centered t ⟨hmem.1.le, hlt.le⟩]
  have hint_val : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 * ((t - 1 / 2) ^ 3 - (1 / 4) * (t - 1 / 2))) = 1 / 120 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ (1 - t) ^ 2 * ((t - 1 / 2) ^ 3 - (1 / 4) * (t - 1 / 2))) 1 (a := (0 : ℝ))
      (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    have hexp : (fun u : ℝ ↦ (1 - (1 - u)) ^ 2 * (((1 - u) - 1 / 2) ^ 3 -
          (1 / 4) * ((1 - u) - 1 / 2))) =
        fun u : ℝ ↦ -u ^ 5 + (3 / 2 : ℝ) * u ^ 4 - (1 / 2 : ℝ) * u ^ 3 := by ext u; ring
    rw [hexp, intervalIntegral.integral_sub
        (((by fun_prop : Continuous fun u : ℝ ↦ -u ^ 5).intervalIntegrable _ _).add
          ((by fun_prop : Continuous fun u : ℝ ↦ (3 / 2 : ℝ) * u ^ 4).intervalIntegrable _ _))
        ((by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u : ℝ ↦ -u ^ 5).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ (3 / 2 : ℝ) * u ^ 4).intervalIntegrable _ _),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  have heq : regularQuadError 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) = 1 / 120 := by
    rw [herr_eq, hae, hint_val]
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- **Endpoint-singularity non-exactness witness for `\eqref{Q3}` (`Quadrature.tex:350–352`)**:
even for symmetric $B \equiv 1$ (`d = 0`) and even $p = 2, n = 2$, placing $s = 0$ at an endpoint
breaks symmetry of the logarithmic weight $\log|s - t|$, so `singularQuadError = -1 / 48 ≠ 0` on
$t \mapsto (t - 1/2)^3$ (`deg = p + 1 = 3`). -/
theorem singularQuadError_open_zero_one_cube_ne_zero :
    let Ξ_B := Quadrature.uniformOpenKnotVector 1 0 0 1
    let Ξ_prod := bsplineProductKnotVector 2 2 0 1 Ξ_B
    let B := BSpline.clampedBasisFun Ξ_B 0
    singularQuadError false 0 1 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) 0 = -1 / 48 ∧
      singularQuadError false 0 1 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) 0 ≠ 0 := by
  intro Ξ_B Ξ_prod B
  have hΞ : Ξ_B.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector zero_lt_one
  have hB : B ∈ BSpline.splineSpace Ξ_B := BSpline.clampedBasisFun_mem_splineSpace Ξ_B ⟨0, by
    rw [Quadrature.numBasis_uniformOpenKnotVector le_rfl]; decide⟩
  have herr_eq := singularQuadError_eq_integral_sub_quasiInterp false (by simp) (a := 0) (b := 1)
    (n := 2) (p := 2) (by decide) zero_lt_one hΞ
    (Quadrature.firstKnot_uniformOpenKnotVector 1 0 0 1)
    (Quadrature.lastKnot_uniformOpenKnotVector 1 0 0 1) hB
    (by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 2) ^ 3).continuousOn 0
  have hB_one : ∀ t ∈ Set.Ico (0 : ℝ) 1, B t = 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t ∧ t < 1 := Set.mem_Ico.mp ht
    rw [show B = BSpline.clampedBasisFun Ξ_B 0 by rfl,
      BSpline.clampedBasisFun_eq_basis_of_lt hΞ 0
        (by rw [Quadrature.lastKnot_uniformOpenKnotVector]; exact ht0.2),
      Quadrature.uniformOpenKnotVector_degree, BSpline.basis_zero_apply]
    have h0 : Ξ_B.expandedKnot 0 = 0 := by
      rw [Quadrature.expandedKnot_uniformOpenKnotVector le_rfl]; simp
    have h1 : Ξ_B.expandedKnot 1 = 1 := by
      rw [Quadrature.expandedKnot_uniformOpenKnotVector le_rfl]; simp
    simp only [h0, h1, ht0, and_self, ↓reduceIte]
  have hae : (∫ t in (0 : ℝ)..1, singularSplitKernel false 0 1 0 t * B t * ((t - 1 / 2) ^ 3 -
        Quadrature.nodalSplineQuasiInterp 2 2 0 1 (fun s ↦ (s - 1 / 2) ^ 3) t)) =
      ∫ t in (0 : ℝ)..1, Real.log |t| * (t ^ 3 - (3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t) := by
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := (Set.finite_singleton 1).measure_zero volume
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hlt : t < 1 := lt_of_le_of_ne hmem.2 (fun heq ↦ ht (Set.mem_singleton_iff.mpr heq))
    rw [hB_one t ⟨hmem.1.le, hlt⟩,
      nodalSplineQuasiInterp_two_two_cube_centered t ⟨hmem.1.le, hlt.le⟩]
    simp only [singularSplitKernel_apply, distSplit_false, openDistSplit_apply, zero_sub, abs_neg]
    ring
  have hint_val : (∫ t in (0 : ℝ)..1,
      Real.log |t| * (t ^ 3 - (3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t)) = -1 / 48 := by
    have hi3 := intervalIntegrable_log_abs_mul_pow 3 0 1
    have hi2 := (intervalIntegrable_log_abs_mul_pow 2 0 1).const_mul (3 / 2 : ℝ)
    have hi1 := (intervalIntegrable_log_abs_mul_pow 1 0 1).const_mul (1 / 2 : ℝ)
    have heq_f : (fun t : ℝ ↦ Real.log |t| * (t ^ 3 - (3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t)) =
        fun t : ℝ ↦ (Real.log |t| * t ^ 3 - (3 / 2 : ℝ) * (Real.log |t| * t ^ 2)) +
          (1 / 2 : ℝ) * (Real.log |t| * t ^ 1) := by ext t; ring
    rw [heq_f, intervalIntegral.integral_add (hi3.sub hi2) hi1,
      intervalIntegral.integral_sub hi3 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_log_abs_mul_pow 3 0 1, integral_log_abs_mul_pow 2 0 1,
      integral_log_abs_mul_pow 1 0 1]
    simp only [logPowPrimitive_apply, abs_one, Real.log_one, one_pow]
    norm_num
  have heq :
      singularQuadError false 0 1 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) 0 = -1 / 48 := by
    rw [herr_eq, hae, hint_val]
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Midpoint reflection symmetry $K_2\bigl(\frac{c_1 + c_2}{2}, c_1 + c_2 - t\bigr) =
K_2\bigl(\frac{c_1 + c_2}{2}, t\bigr)$ of the singular logarithmic kernel for both open and closed
curves. -/
theorem singularSplitKernel_midpoint_symm (isClosed : Bool) (a b c₁ c₂ t : ℝ) :
    singularSplitKernel isClosed a b ((c₁ + c₂) / 2) (c₁ + c₂ - t) =
      singularSplitKernel isClosed a b ((c₁ + c₂) / 2) t := by
  have hdiff : (c₁ + c₂) / 2 - (c₁ + c₂ - t) = -((c₁ + c₂) / 2 - t) := by ring
  cases isClosed <;>
    simp only [singularSplitKernel_apply, distSplit_false, distSplit_true,
      openDistSplit_apply, closedDistSplit_apply, hdiff, abs_neg, neg_sq]

/-- **Even-$p$ polynomial exactness of `\eqref{Q3}` at the cell midpoint
(`Quadrature.tex:350–352`)**:
whenever `Even p`, `1 ≤ n`, `p ≤ n`, `c₁ < c₂`, and `B ∈ BSpline.splineSpace Ξ_B` is symmetric
about `(c₁ + c₂)/2` a.e. on `(c₁, c₂)`, `singularBsplineQuad` evaluated at `s = (c₁ + c₂)/2`
integrates $K_2(s, \cdot) B(\cdot) P(\cdot)$ **exactly** for every polynomial $P$ of degree
$\le p + 1$. -/
theorem singularBsplineQuad_eval_poly_of_even_of_symm (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {n p : ℕ} (hp : Even p) (hn : 1 ≤ n) (hpn : p ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B)
    (hB_symm : ∀ᵐ t ∂volume, t ∈ Set.Ioo c₁ c₂ → B (c₁ + c₂ - t) = B t)
    {P : ℝ[X]} (hP : P.natDegree ≤ p + 1) :
    singularBsplineQuad isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B
        (fun t ↦ P.eval t) ((c₁ + c₂) / 2) =
      singularBsplineIntegral isClosed a b B (fun t ↦ P.eval t) c₁ c₂ ((c₁ + c₂) / 2) := by
  let mid : ℝ := (c₁ + c₂) / 2
  let Q₀ : ℝ[X] := (X - C mid) ^ (p + 1)
  have hQ₀_monic : Q₀.Monic := (Polynomial.monic_X_sub_C mid).pow (p + 1)
  have hQ₀_deg : Q₀.natDegree = p + 1 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let c : ℝ := P.coeff (p + 1)
  let R : ℝ[X] := P - C c * Q₀
  have hR_deg : R.natDegree ≤ p := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    simp only [R, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
    · have hlead : Q₀.coeff (p + 1) = 1 := by rw [← hQ₀_deg]; exact hQ₀_monic.leadingCoeff
      rw [hlead, mul_one, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₀_deg ▸ hgt), mul_zero, sub_zero]
  have hodd : Odd (p + 1) := hp.add_one
  let q : ℝ → ℝ := fun t ↦ (t - mid) ^ (p + 1)
  have hq_odd : ∀ t : ℝ, q (c₁ + c₂ - t) = -q t := fun t ↦ by
    dsimp [q, mid]
    rw [show (c₁ + c₂ - t - (c₁ + c₂) / 2 : ℝ) = -(t - (c₁ + c₂) / 2) by ring, hodd.neg_pow]
  have hint_f : ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable (fun t ↦ singularSplitKernel isClosed a b mid t * B t * f t)
        volume c₁ c₂ := fun {f} hf_cont ↦ by
    obtain ⟨C_f, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
    refine intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hΞ_B hB
      hf_cont.aestronglyMeasurable (le_max_left 0 C_f) (fun t ht ↦ ?_) mid
    rw [Set.uIcc_of_le hc.le] at ht
    exact le_max_of_le_right (by simpa only [Real.norm_eq_abs] using hCf t ht)
  have hcont_q : Continuous q := by dsimp [q]; fun_prop
  have hquad_q : singularBsplineQuad isClosed a b n p c₁ c₂
        (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B q mid =
      singularBsplineIntegral isClosed a b B q c₁ c₂ mid := by
    rw [singularBsplineQuad_eq_integral_mul_quasiInterp isClosed hab hn hc hΞ_B hf hl hB q mid]
    have hqi_symm := nodalSplineQuasiInterp_symm_of_odd hn hpn hc (fun t _ ↦ hq_odd t)
    obtain ⟨M_q, hMq_nn, hMq⟩ := exists_bound_nodalSplineQuasiInterp n p hc q
    have hint_Bqi := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hΞ_B hB
      (c₁ := c₁) (c₂ := c₂) (measurable_nodalSplineQuasiInterp n p c₁ c₂ q).aestronglyMeasurable
      hMq_nn (fun t _ ↦ hMq t) mid
    have hint_Bq := hint_f hcont_q
    let I := ∫ t in c₁..c₂, singularSplitKernel isClosed a b mid t * B t *
      (q t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ singularSplitKernel isClosed a b mid t * B t *
        (q t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t))
      (c₁ + c₂) (a := c₁) (b := c₂)
    simp only [add_sub_cancel_left, add_sub_cancel_right] at hcomp
    have hnull_end : volume ({c₁, c₂} : Set ℝ) = 0 :=
      (Set.toFinite {c₁, c₂}).measure_zero volume
    have hI_neg : I = -I := by
      calc I = ∫ t in c₁..c₂,
            singularSplitKernel isClosed a b mid (c₁ + c₂ - t) * B (c₁ + c₂ - t) *
              (q (c₁ + c₂ - t) -
                Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q (c₁ + c₂ - t)) := hcomp.symm
        _ = ∫ t in c₁..c₂,
            -(singularSplitKernel isClosed a b mid t * B t *
              (q t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t)) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hB_symm, hqi_symm, compl_mem_ae_iff.mpr hnull_end] with t hB1 hq1 hne ht
          rw [Set.uIoc_of_le hc.le] at ht
          have htoo : t ∈ Set.Ioo c₁ c₂ := ⟨ht.1, lt_of_le_of_ne ht.2 fun heq ↦
            hne (by simp [heq])⟩
          rw [singularSplitKernel_midpoint_symm, hB1 htoo, hq1 htoo, hq_odd t]
          ring
        _ = -I := intervalIntegral.integral_neg
    have hI0 : I = 0 := by linarith
    have heq0 : (∫ t in c₁..c₂, singularSplitKernel isClosed a b mid t * B t * q t) -
        (∫ t in c₁..c₂, singularSplitKernel isClosed a b mid t * B t *
          Quadrature.nodalSplineQuasiInterp n p c₁ c₂ q t) = 0 := by
      rw [← intervalIntegral.integral_sub hint_Bq hint_Bqi]
      simpa [I, mul_sub] using hI0
    simp only [singularBsplineIntegral_apply]
    exact (sub_eq_zero.mp heq0).symm
  have hP_decomp : (fun t ↦ P.eval t) = fun t ↦ R.eval t + c * q t := by
    ext t
    have hPR : P = R + C c * Q₀ := by simp [R]
    conv_lhs => rw [hPR]
    simp [Q₀, q]
  rw [hP_decomp]
  have hcont_R : Continuous fun t ↦ R.eval t :=
    Polynomial.induction_on' R (fun p₁ p₂ _ _ ↦ by simp only [eval_add]; fun_prop)
      fun _ _ ↦ by simp only [eval_monomial]; fun_prop
  have hlin_quad : singularBsplineQuad isClosed a b n p c₁ c₂
        (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ R.eval t + c * q t) mid =
      singularBsplineQuad isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B)
          B (fun t ↦ R.eval t) mid +
        c * singularBsplineQuad isClosed a b n p c₁ c₂
          (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B q mid := by
    simp only [singularBsplineQuad_apply, dotProduct, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin_int : singularBsplineIntegral isClosed a b B (fun t ↦ R.eval t + c * q t) c₁ c₂ mid =
      singularBsplineIntegral isClosed a b B (fun t ↦ R.eval t) c₁ c₂ mid +
        c * singularBsplineIntegral isClosed a b B q c₁ c₂ mid := by
    simp only [singularBsplineIntegral_apply]
    have h1 := hint_f hcont_R
    have h2 := hint_f hcont_q
    rw [show (fun t ↦ singularSplitKernel isClosed a b mid t * B t * (R.eval t + c * q t)) =
        fun t ↦ singularSplitKernel isClosed a b mid t * B t * R.eval t +
          c * (singularSplitKernel isClosed a b mid t * B t * q t) by ext t; ring]
    rw [intervalIntegral.integral_add h1 (h2.const_mul c), intervalIntegral.integral_const_mul]
  rw [hlin_quad, hlin_int,
    singularBsplineQuad_eval_poly isClosed hab hn hpn hc hΞ_B hf hl hB hR_deg mid, hquad_q]

/-- **Upgraded even-$p$ singular quadrature error bound at the cell midpoint
(`Quadrature.tex:350–352`)**: for `Even p`, `h_ℓ ≤ 1 / 2`, any interior uniform hierarchical
B-spline `j := d + i`, and $g \in C^{p+2}$, `singularQuadError` evaluated at the symmetric midpoint
`s = (c₁ + c₂)/2` improves by one full order from $O(h_{\ell_i}^{p+2} |\log h_{\ell_i}|)$ to
$O(h_{\ell_i}^{p+3} |\log h_{\ell_i}|)$. -/
theorem abs_singularQuadError_le_midpoint_of_even_of_symm (isClosed : Bool) {k₀ : ℕ → ℝ}
    {d m₀ n p : ℕ} (hp : Even p) (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + d + 1 ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ))
    (hh_small : dyadicCellSize h₀ ℓ ≤ 1 / 2)
    {g : ℝ → ℝ} {B_g : ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
      (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))))
    (hBg : ∀ t ∈ Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1)),
      ‖iteratedDerivWithin (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))) t‖ ≤ B_g) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ (d + i)
    let c₂ := kℓ (2 * d + i + 1)
    let Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ (d + i)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
    let B := localHierarchicalSpline k₀ d m₀ ℓ (d + i)
    let h := dyadicCellSize h₀ ℓ
    let C_even_sing :=
      ((1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
        |Quadrature.splineQuasiInterpMatrix n p r m|) * (d + 1 : ℝ) ^ (p + 2) /
        (((p + 1).factorial : ℕ) : ℝ)) *
      (prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a)))
    |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g ((c₁ + c₂) / 2)| ≤
      C_even_sing * h ^ (p + 3) * |Real.log h| * B_g := by
  set j := d + i
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ) := by
    rw [BSpline.numBasis_def]; rw [BSpline.numSpans_def] at hi; omega
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set c₁ := kℓ (d + i)
  set c₂ := kℓ (2 * d + i + 1)
  have h2d : d + i + d + 1 = 2 * d + i + 1 := by omega
  set Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ j
  set Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
  set B := localHierarchicalSpline k₀ d m₀ ℓ j
  set h := dyadicCellSize h₀ ℓ
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hc : c₁ < c₂ := by simpa [j, h2d] using hsub.2.2.2.1
  have hsub_Icc : Set.Icc c₁ c₂ ⊆ Set.Icc a b := by simpa [j, h2d] using hsub.2.2.2.2
  have hab' : a < b := by
    have h1 := (hsub_Icc (Set.left_mem_Icc.mpr hc.le)).1
    have h2 := (hsub_Icc (Set.right_mem_Icc.mpr hc.le)).2
    linarith
  have hab : isClosed = true → a < b := fun _ ↦ hab'
  have hmid : (c₁ + c₂) / 2 ∈ Set.Icc a b :=
    hsub_Icc ⟨by linarith, by linarith⟩
  have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj
  have hmem := localHierarchicalSpline_mem_splineSpace hk₀ hj
  have hf : Ξ_B.firstKnot = c₁ := firstKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hl : Ξ_B.lastKnot = c₂ := by
    simpa [j, h2d] using lastKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hB_symm : ∀ᵐ t ∂volume, t ∈ Set.Ioo c₁ c₂ → B (c₁ + c₂ - t) = B t := by
    let G : Finset ℝ := (Finset.range (d + 2)).image
      (fun q : ℕ ↦ a + ((i + q : ℕ) : ℝ) * h)
    have hnull : volume (G : Set ℝ) = 0 := G.finite_toSet.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht htoo
    have ht_lt1 : t < c₂ := htoo.2
    have ht_lt2 : c₁ + c₂ - t < c₂ := by linarith [htoo.1]
    dsimp only [B]
    rw [localHierarchicalSpline_eq_hierarchicalBasis_of_lt hk₀ hh₀ hunif hj
          (by dsimp only [j]; rw [h2d]; exact ht_lt2),
      localHierarchicalSpline_eq_hierarchicalBasis_of_lt hk₀ hh₀ hunif hj
          (by dsimp only [j]; rw [h2d]; exact ht_lt1)]
    refine hierarchicalBasis_uniform_interior_symm hk₀ hh₀ hunif hi fun q hq heq ↦ ?_
    apply ht
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩)
    have hh_ne : h ≠ 0 := (dyadicCellSize_pos hh₀ ℓ).ne'
    have hq_eq : (t - a) / h = ((i + q : ℕ) : ℝ) := by push_cast; linarith
    calc a + ((i + q : ℕ) : ℝ) * h = a + ((t - a) / h) * h := by rw [hq_eq]
      _ = t := by field_simp [hh_ne]; ring
  let T : ℝ[X] := ∑ k ∈ Finset.range (p + 2),
    C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc c₁ c₂) c₁) * (X - C c₁) ^ k
  have hT_deg : T.natDegree ≤ p + 1 := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le
    fun k hk ↦ (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hT_eval : ∀ s : ℝ, T.eval s = taylorWithinEval g (p + 1) (Set.Icc c₁ c₂) c₁ s := fun s ↦ by
    rw [taylor_within_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]; ring
  set M : ℝ := B_g * (c₂ - c₁) ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ)
  have hBg_nn : 0 ≤ B_g := (norm_nonneg _).trans (hBg c₁ (Set.left_mem_Icc.mpr hc.le))
  have hM_nn : 0 ≤ M := by positivity
  have hrem : ∀ s ∈ Set.Icc c₁ c₂, |g s - T.eval s| ≤ M := fun s hs ↦ by
    rw [hT_eval, ← Real.norm_eq_abs]
    have hbd := taylor_mean_remainder_bound (n := p + 1) hg hs
      (by rw [show (p + 1 + 1 : ℕ) = p + 2 by omega]; exact hBg)
    refine hbd.trans ?_
    dsimp [M]; gcongr
    · exact sub_nonneg.mpr hs.1
    · linarith [hs.2]
  have hrem_qi : ∀ x ∈ Set.Icc c₁ c₂,
      |g x - T.eval x - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x| ≤
        (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
          |Quadrature.splineQuasiInterpMatrix n p r m|) * M := by
    intro x hx
    have hqi_bd : |Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x| ≤
        (∑ m : Fin (n + p), ∑ r : Fin (n + 1),
          |Quadrature.splineQuasiInterpMatrix n p r m|) * M := by
      rw [Quadrature.nodalSplineQuasiInterp_apply, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      have hk₁ := (Quadrature.isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hc).isAdmissible
      have hm₁ := (Quadrature.uniformOpenKnotVector n p c₁ c₂).expandedKnot_monotone hk₁
      rw [abs_mul, BSpline.clampedBasisFun_apply,
        abs_of_nonneg (BSpline.clampedBasis_nonneg hm₁ _ _ _ _)]
      have hcoeff : |Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ (fun s ↦ g s - T.eval s) m| ≤
          (∑ r : Fin (n + 1), |Quadrature.splineQuasiInterpMatrix n p r m|) * M := by
        rw [Quadrature.nodalSplineQuasiInterpCoeff_apply, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (hrem _ (Quadrature.uniformBreakpoint_mem_Icc n hc.le r)) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (BSpline.clampedBasis_le_one hm₁ _ _ _ _)
        (abs_nonneg _)).trans (by simpa only [mul_one, Finset.sum_mul] using hcoeff)
    calc |(g x - T.eval x) - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x|
        ≤ |g x - T.eval x| +
            |Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) x| := abs_sub _ _
      _ ≤ M + (∑ m : Fin (n + p), ∑ r : Fin (n + 1),
            |Quadrature.splineQuasiInterpMatrix n p r m|) * M := add_le_add (hrem x hx) hqi_bd
      _ = _ := by ring
  have hT_exact := singularBsplineQuad_eval_poly_of_even_of_symm isClosed hab hp hn hpn hc hcl
    hf hl hmem hB_symm hT_deg
  have hT_cont : Continuous fun t : ℝ ↦ T.eval t :=
    Polynomial.induction_on' T (fun p₁ p₂ _ _ ↦ by simp only [eval_add]; fun_prop)
      fun _ _ ↦ by simp only [eval_monomial]; fun_prop
  have hmono := Ξ_B.expandedKnot_monotone hcl.isAdmissible
  have hB_nn : ∀ t, 0 ≤ B t := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_nonneg hmono _ _ _ _
  have hB_le : ∀ t, B t ≤ 1 := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_le_one hmono _ _ _ _
  have hg_sub_cont : ContinuousOn (fun t ↦ g t - T.eval t) (Set.Icc c₁ c₂) :=
    hg.continuousOn.sub hT_cont.continuousOn
  have herr_sub := singularQuadError_sub_poly isClosed hab hc.le hcl hmem hg.continuousOn
    ((c₁ + c₂) / 2) hT_exact
  have herr_eq : singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g ((c₁ + c₂) / 2) =
      ∫ t in c₁..c₂, singularSplitKernel isClosed a b ((c₁ + c₂) / 2) t * B t *
        ((g t - T.eval t) -
          Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s) t) := by
    rw [herr_sub]
    exact singularQuadError_eq_integral_sub_quasiInterp isClosed hab (p := p) hn hc hcl hf hl
      hmem hg_sub_cont ((c₁ + c₂) / 2)
  set S_mat : ℝ := 1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
    |Quadrature.splineQuasiInterpMatrix n p r m|
  have hS_nn : 0 ≤ S_mat := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hSM_nn : 0 ≤ S_mat * M := mul_nonneg hS_nn hM_nn
  have hg_sub_meas : AEStronglyMeasurable (fun t ↦ g t - T.eval t) (volume.restrict (Ι c₁ c₂)) :=
    (hg_sub_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [Set.uIoc_of_le hc.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have hqi_meas : AEStronglyMeasurable
      (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ (fun s ↦ g s - T.eval s))
      (volume.restrict (Ι c₁ c₂)) :=
    (measurable_nodalSplineQuasiInterp n p c₁ c₂ _).aestronglyMeasurable
  have hint_err := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hcl hmem
    (hg_sub_meas.sub hqi_meas) hSM_nn
    (fun t ht ↦ by rw [Set.uIcc_of_le hc.le] at ht; exact hrem_qi t ht) ((c₁ + c₂) / 2)
  have hk_int := intervalIntegrable_singularSplitKernel isClosed hab ((c₁ + c₂) / 2) c₁ c₂
  have hh_pos : 0 < h := dyadicCellSize_pos hh₀ ℓ
  have hL_ge : h ≤ c₂ - c₁ := by dsimp only [c₁, c₂, h, kℓ]; simpa only [j, h2d] using hsub.2.1
  have hL_le : c₂ - c₁ ≤ (d + 1 : ℝ) * h := by
    dsimp only [c₁, c₂, h, kℓ]; simpa only [j, h2d] using hsub.2.2.1
  have hK_abs_le := intervalIntegral_abs_singularSplitKernel_le isClosed hab hmid hc hsub_Icc
    hh_pos hh_small hL_ge hL_le
  have hM_le : M ≤ B_g * (d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ) := by
    dsimp only [M]
    have hpow : (c₂ - c₁) ^ (p + 2) ≤ ((d + 1 : ℝ) * h) ^ (p + 2) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hc.le) hL_le _
    rw [mul_pow] at hpow
    calc B_g * (c₂ - c₁) ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ)
        ≤ B_g * ((d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2)) / (((p + 1).factorial : ℕ) : ℝ) := by
          gcongr
      _ = B_g * (d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ) := by ring
  have hnorm_le : |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g ((c₁ + c₂) / 2)| ≤
      (∫ t in c₁..c₂, |singularSplitKernel isClosed a b ((c₁ + c₂) / 2) t|) * (S_mat * M) := by
    rw [herr_eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hc.le).trans ?_
    have hint_rhs : IntervalIntegrable
        (fun t ↦ |singularSplitKernel isClosed a b ((c₁ + c₂) / 2) t| * (S_mat * M))
        volume c₁ c₂ := hk_int.norm.const_mul _ |>.congr fun t _ ↦ by
      rw [Real.norm_eq_abs, mul_comm]
    refine (intervalIntegral.integral_mono_on hc.le hint_err.norm hint_rhs fun t ht ↦ ?_).trans_eq
      (intervalIntegral.integral_mul_const (S_mat * M) _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hB_nn t)]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hB_le t)) (hrem_qi t ht)
      (abs_nonneg _) (abs_nonneg _)
  have hlog_pos1 := prop1LogFactor_pos d 1 (b - a)
  have hlog_pos2 := prop1LogFactor_pos d (b - a) (2 * (b - a))
  dsimp only
  have hgoal_lhs :
      singularQuadError isClosed a b n p (kℓ j) (kℓ (2 * d + i + 1))
        (bsplineProductKnotVector n p (kℓ j) (kℓ (2 * d + i + 1)) Ξ_B) B g
        ((kℓ j + kℓ (2 * d + i + 1)) / 2) =
      singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g ((c₁ + c₂) / 2) := rfl
  rw [hgoal_lhs]
  calc |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g ((c₁ + c₂) / 2)|
      ≤ (∫ t in c₁..c₂, |singularSplitKernel isClosed a b ((c₁ + c₂) / 2) t|) * (S_mat * M) :=
        hnorm_le
    _ ≤ ((prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a))) *
          h * |Real.log h|) *
          (S_mat * (B_g * (d + 1 : ℝ) ^ (p + 2) * h ^ (p + 2) /
            (((p + 1).factorial : ℕ) : ℝ))) :=
        mul_le_mul hK_abs_le (mul_le_mul_of_nonneg_left hM_le hS_nn) hSM_nn (by positivity)
    _ = ((S_mat * (d + 1 : ℝ) ^ (p + 2) / (((p + 1).factorial : ℕ) : ℝ)) *
          (prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a)))) *
          h ^ (p + 3) * |Real.log h| * B_g := by
        rw [show p + 3 = (p + 2) + 1 by omega, pow_succ]; ring

/-- **Exact $O(h^{p+2})$ scaling witness without order upgrade at endpoint $s = 0$**: for every
cell width $h > 0$, even with $p = 2, n = 2$, symmetric $B \equiv 1$ (`d = 0`), and
$g_h(t) = (t - h/2)^3$ ($\|D^3 g_h\|_\infty = 6$), `singularQuadError` at $s = 0$ equals
$-h^4 / 48 = \Theta(h^{p+2})$ (all $\log h$ terms cancel, confirming absence of an
unqualified $O(h^{p+3}|\log h|)$ gain at asymmetric source locations). -/
theorem singularQuadError_open_endpoint_scaling {h : ℝ} (hh : 0 < h) :
    let Ξ_B := Quadrature.uniformOpenKnotVector 1 0 0 h
    let Ξ_prod := bsplineProductKnotVector 2 2 0 h Ξ_B
    let B := BSpline.clampedBasisFun Ξ_B 0
    singularQuadError false 0 h 2 2 0 h Ξ_prod B (fun t ↦ (t - h / 2) ^ 3) 0 = -h ^ 4 / 48 ∧
      singularQuadError false 0 h 2 2 0 h Ξ_prod B (fun t ↦ (t - h / 2) ^ 3) 0 ≠ 0 := by
  intro Ξ_B Ξ_prod B
  have hΞ : Ξ_B.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector hh
  have hB : B ∈ BSpline.splineSpace Ξ_B := BSpline.clampedBasisFun_mem_splineSpace Ξ_B ⟨0, by
    rw [Quadrature.numBasis_uniformOpenKnotVector le_rfl]; decide⟩
  have hqi : ∀ x ∈ Set.Icc (0 : ℝ) h,
      Quadrature.nodalSplineQuasiInterp 2 2 0 h (fun t : ℝ ↦ (t - h / 2) ^ 3) x =
        (h ^ 2 / 4) * (x - h / 2) := fun x hx ↦ by
    let L : ℝ[X] := C (h ^ 2 / 4) * (X - C (h / 2))
    have hL_deg : L.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
    have hcongr : ∀ r : Fin (2 + 1),
        (Quadrature.uniformBreakpoint 2 0 h r - h / 2 : ℝ) ^ 3 =
          L.eval (Quadrature.uniformBreakpoint 2 0 h r) := fun r ↦ by
      fin_cases r <;> simp [L, Quadrature.uniformBreakpoint_apply] <;> ring
    rw [Quadrature.nodalSplineQuasiInterp_congr 2 2 0 h (g₂ := fun t ↦ L.eval t) hcongr,
      Quadrature.nodalSplineQuasiInterp_eval_poly (by decide) le_rfl hh hL_deg hx]
    simp [L]
  have herr_eq := singularQuadError_eq_integral_sub_quasiInterp false (by simp) (a := 0) (b := h)
    (n := 2) (p := 2) (by decide) hh hΞ (Quadrature.firstKnot_uniformOpenKnotVector 1 0 0 h)
    (Quadrature.lastKnot_uniformOpenKnotVector 1 0 0 h) hB
    (by fun_prop : Continuous fun t : ℝ ↦ (t - h / 2) ^ 3).continuousOn 0
  have hB_one : ∀ t ∈ Set.Ico (0 : ℝ) h, B t = 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t ∧ t < h := Set.mem_Ico.mp ht
    rw [show B = BSpline.clampedBasisFun Ξ_B 0 by rfl,
      BSpline.clampedBasisFun_eq_basis_of_lt hΞ 0
        (by rw [Quadrature.lastKnot_uniformOpenKnotVector]; exact ht0.2),
      Quadrature.uniformOpenKnotVector_degree, BSpline.basis_zero_apply]
    have h0 : Ξ_B.expandedKnot 0 = 0 := by
      rw [Quadrature.expandedKnot_uniformOpenKnotVector le_rfl]; simp
    have h1 : Ξ_B.expandedKnot 1 = h := by
      rw [Quadrature.expandedKnot_uniformOpenKnotVector le_rfl]; simp
    simp only [h0, h1, ht0, and_self, ↓reduceIte]
  have hae : (∫ t in (0 : ℝ)..h, singularSplitKernel false 0 h 0 t * B t * ((t - h / 2) ^ 3 -
        Quadrature.nodalSplineQuasiInterp 2 2 0 h (fun s ↦ (s - h / 2) ^ 3) t)) =
      ∫ t in (0 : ℝ)..h, Real.log |t| * (t ^ 3 - (3 * h / 2) * t ^ 2 + (h ^ 2 / 2) * t) := by
    have hnull : volume ({h} : Set ℝ) = 0 := (Set.finite_singleton h).measure_zero volume
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
    rw [Set.uIoc_of_le hh.le] at hmem
    have hlt : t < h := lt_of_le_of_ne hmem.2 (fun heq ↦ ht (Set.mem_singleton_iff.mpr heq))
    rw [hB_one t ⟨hmem.1.le, hlt⟩, hqi t ⟨hmem.1.le, hlt.le⟩]
    simp only [singularSplitKernel_apply, distSplit_false, openDistSplit_apply, zero_sub, abs_neg]
    ring
  have hint_val : (∫ t in (0 : ℝ)..h,
      Real.log |t| * (t ^ 3 - (3 * h / 2) * t ^ 2 + (h ^ 2 / 2) * t)) = -h ^ 4 / 48 := by
    have hi3 := intervalIntegrable_log_abs_mul_pow 3 0 h
    have hi2 := (intervalIntegrable_log_abs_mul_pow 2 0 h).const_mul (3 * h / 2)
    have hi1 := (intervalIntegrable_log_abs_mul_pow 1 0 h).const_mul (h ^ 2 / 2)
    have heq_f : (fun t : ℝ ↦ Real.log |t| * (t ^ 3 - (3 * h / 2) * t ^ 2 + (h ^ 2 / 2) * t)) =
        fun t : ℝ ↦ (Real.log |t| * t ^ 3 - (3 * h / 2) * (Real.log |t| * t ^ 2)) +
          (h ^ 2 / 2) * (Real.log |t| * t ^ 1) := by ext t; ring
    rw [heq_f, intervalIntegral.integral_add (hi3.sub hi2) hi1,
      intervalIntegral.integral_sub hi3 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_log_abs_mul_pow 3 0 h, integral_log_abs_mul_pow 2 0 h,
      integral_log_abs_mul_pow 1 0 h]
    simp only [logPowPrimitive_apply, abs_of_pos hh]
    norm_num; ring
  have heq : singularQuadError false 0 h 2 2 0 h Ξ_prod B (fun t ↦ (t - h / 2) ^ 3) 0 =
      -h ^ 4 / 48 := by
    rw [herr_eq, hae, hint_val]
  have hne : (-h ^ 4 / 48 : ℝ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hh.ne')) (by norm_num)
  exact ⟨heq, heq ▸ hne⟩

end Papers.arxiv_1807_03563

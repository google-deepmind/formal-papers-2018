module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_00828.MultiLevelHpBlocks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Piecewise

/-!
# Multi-Level $hp$ Basis Continuity, Polynomial Span, and Global Linear Independence

Formalizes the Section 2.2 and Section 3.2 basis properties for multi-level $hp$ discretizations:
global $C^0$-continuity of 1D and tensor-product $d$D basis functions, exact $(p + 1)$-dimensional
polynomial span and cut-cell linear independence of every 1D truncated Additive-Schwarz block, and
global linear independence of all active multi-level $hp$ basis functions.

## Main declarations

- **Global $C^0$-continuity**: `continuous_hatBasis1D`, `continuous_bubbleBasis1D`,
  `continuous_basis1D`, `continuous_basis`.
- **Truncated-block polynomial span & cut-cell linear independence**:
  `linearIndependent_truncatedBlock1D_on_cut`, `linearIndependent_truncatedBlock1D_on_leaf`,
  `polynomial_span_truncatedBlock1D_on_leaf`.
- **Global linear independence**: `linearIndependent_activeBasis1D`,
  `linearIndependent_activeBasis1D_finset`.

## Source correspondence

- `problemformulation/problemformulation.tex` (`arXiv:1809.00828v2`):
  Section 2.2 (compatibility and linear independence).
- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.2 (lines 82–85, $(p + 1)$ polynomial degrees of
  freedom spanned on cut elements).
-/

public section

namespace Papers.arxiv_1809_00828

open Polynomial

/-! ### 1. Global $C^0$-Continuity of Hierarchical Linear Hats, Bubbles, and Tensor Modes -/

/-- Every 1D hierarchical linear hat function `hatBasis1D r v` is globally continuous on `ℝ`. -/
theorem continuous_hatBasis1D (r v : ℕ) : Continuous (hatBasis1D r v) := by
  rw [show hatBasis1D r v = fun x ↦ hat1D ((2 : ℝ) ^ r * x - v) from
    funext (hatBasis1D_def r v)]
  exact continuous_hat1D.comp
    ((continuous_const.mul continuous_id).sub continuous_const)

/-- Every 1D integrated-Legendre bubble mode `bubbleBasis1D T deg` is globally continuous on `ℝ`. -/
theorem continuous_bubbleBasis1D {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) :
    Continuous (bubbleBasis1D T deg) := by
  let a := leftCoord T.level T.idx; let b := rightCoord T.level T.idx
  let f : ℝ → ℝ := fun x ↦ (Quadrature.integratedLegendre (deg + 1)).eval (cellAffineMap T x)
  have haff : Continuous (cellAffineMap T) := by
    rw [show cellAffineMap T = fun x ↦ (2 * x - (a + b)) / (b - a) from
      funext (cellAffineMap_def T)]
    exact ((continuous_const.mul continuous_id).sub continuous_const).div_const _
  have hp : ∀ x ∈ frontier {x : ℝ | x ∈ Set.Icc a b}, f x = (0 : ℝ) := by
    intro x hx; change x ∈ frontier (Set.Icc a b) at hx
    rw [frontier_Icc (leftCoord_lt_rightCoord T.level T.idx).le] at hx
    rcases hx with rfl | rfl
    · simp only [f, cellAffineMap_leftCoord, Quadrature.eval_neg_one_integratedLegendre]
    · simp only [f, cellAffineMap_rightCoord, Quadrature.eval_one_integratedLegendre,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  convert Continuous.if hp ((Quadrature.integratedLegendre (deg + 1)).continuous.comp haff)
    continuous_const using 1
  ext x; exact bubbleBasis1D_def T deg x

/-- Every 1D multi-level `hp` basis function `basis1D φ` is globally continuous on `ℝ`. -/
theorem continuous_basis1D {N₀ p : ℕ} (φ : BasisId1D N₀ p) : Continuous (basis1D φ) := by
  cases φ with
  | linear r v => simpa using continuous_hatBasis1D r v
  | bubble T deg => simpa using continuous_bubbleBasis1D T deg.val

private theorem continuous_finset_prod' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    rw [show (fun x ↦ ∏ j ∈ insert i s, f j x) = fun x ↦ f i x * ∏ j ∈ s, f j x from
      funext fun x ↦ Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every `d`-dimensional tensor-product multi-level `hp` basis function `basis Φ` is globally
continuous on `Fin d → ℝ`. -/
theorem continuous_basis {d N₀ p : ℕ} (Φ : BasisId d N₀ p) : Continuous (basis Φ) := by
  rw [show basis Φ = fun x ↦ ∏ k : Fin d, basis1D (Φ k) (x k) from funext (basis_def Φ)]
  exact continuous_finset_prod' Finset.univ fun k _ ↦
    (continuous_basis1D (Φ k)).comp (continuous_apply k)

/-! ### 2. Polynomial Representations on Leaf Cells & Cut-Cell Linear Independence -/

private noncomputable def affinePoly (a b : ℝ) : ℝ[X] := C a + C b * X
private theorem affinePoly_eval (a b x : ℝ) : (affinePoly a b).eval x = a + b * x := by
  rw [affinePoly]; simp only [eval_add, eval_mul, eval_C, eval_X]
private theorem affinePoly_natDegree (a b : ℝ) : (affinePoly a b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le 1))
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))
private noncomputable def cellAffinePoly {N₀ : ℕ} (T : LeafCell1D N₀) : ℝ[X] :=
  let a := leftCoord T.level T.idx; let b := rightCoord T.level T.idx
  C (2 / (b - a)) * X - C ((a + b) / (b - a))
private theorem cellAffinePoly_eval {N₀ : ℕ} (T : LeafCell1D N₀) (x : ℝ) :
    (cellAffinePoly T).eval x = cellAffineMap T x := by
  rw [cellAffinePoly, cellAffineMap_def]; simp only [eval_sub, eval_mul, eval_C, eval_X]; ring
private theorem cellAffinePoly_natDegree {N₀ : ℕ} (T : LeafCell1D N₀) :
    (cellAffinePoly T).natDegree = 1 := by
  rw [cellAffinePoly, natDegree_sub_C, natDegree_C_mul_X _
    (div_ne_zero two_ne_zero (sub_ne_zero.mpr (leftCoord_lt_rightCoord T.level T.idx).ne'))]
private noncomputable def bubblePoly1D {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) : ℝ[X] :=
  (Quadrature.integratedLegendre (deg + 1)).comp (cellAffinePoly T)
private theorem bubblePoly1D_eval_of_mem_Icc {N₀ : ℕ} {T : LeafCell1D N₀} (deg : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx)) :
    (bubblePoly1D T deg).eval x = bubbleBasis1D T deg x := by
  rw [bubblePoly1D, eval_comp, cellAffinePoly_eval, bubbleBasis1D_of_mem_Icc deg hx]
private theorem bubblePoly1D_natDegree {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) :
    (bubblePoly1D T deg).natDegree = deg + 2 := by
  rw [bubblePoly1D, natDegree_comp, Quadrature.natDegree_integratedLegendre,
    cellAffinePoly_natDegree, mul_one]
private theorem bubblePoly1D_coeff_top_ne_zero {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) :
    (bubblePoly1D T deg).coeff (deg + 2) ≠ 0 := by
  have hdeg := bubblePoly1D_natDegree T deg
  rw [← hdeg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr fun h ↦ by
    rw [h, natDegree_zero] at hdeg; omega
private theorem eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
private theorem eq_zero_of_eval_eq_zero_on_Icc {R : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hR : ∀ x ∈ Set.Icc c d, R.eval x = 0) : R = 0 := by
  by_contra hne
  obtain ⟨Z, hZsub, hZcard⟩ := (Set.Icc_infinite hcd).exists_subset_card_eq (R.natDegree + 1)
  have hle := card_le_degree_of_subset_roots (p := R) (Z := Z)
    fun x hx ↦ (mem_roots hne).mpr (hR x (hZsub (Finset.mem_def.mpr hx)))
  omega
private theorem bubble_coeffs_eq_zero_of_poly_zero {N₀ : ℕ} (T : LeafCell1D N₀) :
    ∀ (m : ℕ) (L : ℝ[X]) (d : Fin m → ℝ), L.natDegree ≤ 1 →
      L + ∑ i : Fin m, C (d i) * bubblePoly1D T i.val = 0 → ∀ i : Fin m, d i = 0
  | 0, _, _, _, _, i => Fin.elim0 i
  | m + 1, L, d, hL, hsum, i => by
    rw [Fin.sum_univ_castSucc] at hsum
    set S : ℝ[X] := L + ∑ j : Fin m, C (d j.castSucc) * bubblePoly1D T j.val
    have hsum' : S + C (d (Fin.last m)) * bubblePoly1D T m = 0 := by simpa [S, add_assoc] using hsum
    have hSdeg : S.natDegree ≤ m + 1 := (natDegree_add_le _ _).trans (max_le (hL.trans (by omega))
      ((natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
        (natDegree_C_mul_le _ _).trans (by rw [bubblePoly1D_natDegree]; omega))))
    have htop := congr_arg (fun P : ℝ[X] ↦ P.coeff (m + 2)) hsum'
    simp only [coeff_add, coeff_C_mul, coeff_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < m + 2), zero_add] at htop
    have hlast : d (Fin.last m) = 0 :=
      (mul_eq_zero.mp htop).resolve_right (bubblePoly1D_coeff_top_ne_zero T m)
    have hprev := bubble_coeffs_eq_zero_of_poly_zero T m L (fun j ↦ d j.castSucc) hL
      (by simpa [hlast] using hsum')
    cases i using Fin.lastCases with | last => exact hlast | cast j => exact hprev j
private theorem decompose_truncatedBlock1D_sum {N₀ p : ℕ} (mesh : MlhpMesh1D N₀)
    (hp : 1 ≤ p) {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) (f : BasisId1D N₀ p → ℝ) :
    ∑ φ ∈ truncatedBlock1D mesh p hp T, f φ =
      f (.linear (leftVertex mesh T).1 (leftVertex mesh T).2) +
        f (.linear (rightVertex mesh T).1 (rightVertex mesh T).2) +
        ∑ i : Fin (p - 1), f (.bubble T i) := by
  rw [truncatedBlock1D_def]; set vL := leftVertex mesh T; set vR := rightVertex mesh T
  set bubbles : Finset (BasisId1D N₀ p) :=
    (Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T)
  have hne : BasisId1D.linear (N₀ := N₀) (p := p) vL.1 vL.2 ≠ BasisId1D.linear vR.1 vR.2 :=
    fun h ↦ by obtain ⟨h1, h2⟩ := BasisId1D.linear.inj h
               exact leftVertex_ne_rightVertex mesh hT (Prod.ext h1 h2)
  rw [Finset.sum_insert (by simp [bubbles, hne]), Finset.sum_insert (by simp [bubbles]),
    Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]; ring

/-- On any non-degenerate cut sub-interval `[c, d] ⊆ [a, b]` (`c < d`) of a leaf element `T`, the
`p + 1` basis functions in `truncatedBlock1D mesh p hp T` are linearly independent over `ℝ`. -/
theorem linearIndependent_truncatedBlock1D_on_cut {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) {c d : ℝ}
    (hc : leftCoord T.level T.idx ≤ c) (hcd : c < d) (hd : d ≤ rightCoord T.level T.idx) :
    LinearIndependent ℝ (fun φ : truncatedBlock1D mesh p hp T ↦
      Set.domRestrict (Set.Icc c d) (basis1D φ.1)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  set vL := leftVertex mesh T; set vR := rightVertex mesh T
  let gExt : BasisId1D N₀ p → ℝ :=
    fun ψ ↦ if h : ψ ∈ truncatedBlock1D mesh p hp T then g ⟨ψ, h⟩ else 0
  have heval : ∀ x ∈ Set.Icc c d, gExt (.linear vL.1 vL.2) * hatBasis1D vL.1 vL.2 x +
      gExt (.linear vR.1 vR.2) * hatBasis1D vR.1 vR.2 x +
      ∑ i : Fin (p - 1), gExt (.bubble T i) * bubbleBasis1D T i.val x = 0 := fun x hx ↦ by
    have hx0 : ∑ φ : truncatedBlock1D mesh p hp T, g φ * basis1D φ.1 x = 0 := by
      simpa [Set.domRestrict_apply, smul_eq_mul] using congr_fun hg ⟨x, hx⟩
    rw [Finset.univ_eq_attach] at hx0
    have hsum' : ∑ ψ ∈ truncatedBlock1D mesh p hp T, gExt ψ * basis1D ψ x = 0 := by
      rw [← Finset.sum_attach (truncatedBlock1D mesh p hp T) (fun ψ ↦ gExt ψ * basis1D ψ x)]
      exact (Finset.sum_congr rfl fun φ _ ↦ by simp [gExt, φ.2]).trans hx0
    simpa [basis1D_linear, basis1D_bubble] using
      (decompose_truncatedBlock1D_sum mesh hp hT fun ψ ↦ gExt ψ * basis1D ψ x).symm.trans hsum'
  set c₁ := gExt (.linear vL.1 vL.2); set c₂ := gExt (.linear vR.1 vR.2)
  set L : ℝ[X] :=
    C c₁ * affinePoly (1 + (2 : ℝ) ^ vL.1 * leftCoord T.level T.idx) (-(2 : ℝ) ^ vL.1) +
    C c₂ * affinePoly (1 - (2 : ℝ) ^ vR.1 * rightCoord T.level T.idx) ((2 : ℝ) ^ vR.1)
  let bCoeff : Fin (p - 1) → ℝ := fun i ↦ gExt (.bubble T i)
  set R : ℝ[X] := L + ∑ i : Fin (p - 1), C (bCoeff i) * bubblePoly1D T i.val
  have hReval : ∀ x ∈ Set.Icc c d, R.eval x = 0 := fun x hx ↦ by
    have hxab : x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx) :=
      ⟨hc.trans hx.1, hx.2.trans hd⟩
    simp only [R, L, eval_add, eval_finset_sum', eval_mul, eval_C, affinePoly_eval]
    rw [show 1 + (2 : ℝ) ^ vL.1 * leftCoord T.level T.idx + -(2 : ℝ) ^ vL.1 * x =
          hatBasis1D vL.1 vL.2 x by rw [hatBasis1D_leftVertex_eq mesh hT x hxab]; ring,
      show 1 - (2 : ℝ) ^ vR.1 * rightCoord T.level T.idx + (2 : ℝ) ^ vR.1 * x =
          hatBasis1D vR.1 vR.2 x by rw [hatBasis1D_rightVertex_eq mesh hT x hxab]; ring,
      Finset.sum_congr rfl fun i _ ↦ by rw [bubblePoly1D_eval_of_mem_Icc i.val hxab]]
    exact heval x hx
  have hLdeg : L.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (affinePoly_natDegree _ _))
    ((natDegree_C_mul_le _ _).trans (affinePoly_natDegree _ _)))
  have hbub0 := bubble_coeffs_eq_zero_of_poly_zero T (p - 1) L bCoeff hLdeg
    (eq_zero_of_eval_eq_zero_on_Icc hcd hReval)
  have hlin0 : ∀ x ∈ Set.Icc c d,
      c₁ * hatBasis1D vL.1 vL.2 x + c₂ * hatBasis1D vR.1 vR.2 x = 0 := fun x hx ↦ by
    have hbsum : ∑ i : Fin (p - 1), gExt (.bubble T i) * bubbleBasis1D T i.val x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by change bCoeff i * _ = 0; rw [hbub0 i, zero_mul]
    have hx0 := heval x hx; rw [hbsum, add_zero] at hx0; exact hx0
  have hliPair := (Fintype.linearIndependent_iff).mp
    (linearIndependent_truncatedLinearPair_on_cut mesh hT hc hcd hd)
  let g2 : Fin 2 → ℝ := fun i ↦ if i.val = 0 then c₁ else c₂
  have hg2 : ∑ i : Fin 2, g2 i • Set.domRestrict (Set.Icc c d)
      (if i = 0 then hatBasis1D vL.1 vL.2 else hatBasis1D vR.1 vR.2) = 0 := by
    ext ⟨x, hx⟩; rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simpa [g2, Set.domRestrict_apply, smul_eq_mul] using hlin0 x hx
  have hc1 : c₁ = 0 := by simpa [g2] using hliPair g2 hg2 0
  have hc2 : c₂ = 0 := by simpa [g2] using hliPair g2 hg2 1
  intro φ; have hge : g φ = gExt φ.1 := by simp [gExt, φ.2]
  have hmem : φ.1 ∈ insert (.linear vL.1 vL.2) (insert (.linear vR.1 vR.2)
      ((Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T))) := by
    rw [← truncatedBlock1D_def mesh p hp T]; exact φ.2
  rcases Finset.mem_insert.mp hmem with hL | hmem'
  · rw [hge, hL]; exact hc1
  · rcases Finset.mem_insert.mp hmem' with hR | hbub
    · rw [hge, hR]; exact hc2
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbub; rw [hge, ← hi]; exact hbub0 i

/-- On the full leaf cell `[a, b]`, the `p + 1` basis functions in `truncatedBlock1D mesh p hp T`
are linearly independent over `ℝ`. -/
theorem linearIndependent_truncatedBlock1D_on_leaf {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    LinearIndependent ℝ (fun φ : truncatedBlock1D mesh p hp T ↦
      Set.domRestrict (Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx))
        (basis1D φ.1)) :=
  linearIndependent_truncatedBlock1D_on_cut mesh hp hT le_rfl
    (leftCoord_lt_rightCoord T.level T.idx) le_rfl

private theorem span_bubble_le_aux {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n + 1 →
      ∃ (c₁ c₂ : ℝ) (d : Fin n → ℝ),
        ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
          c₁ * hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 x +
            c₂ * hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 x +
            ∑ i : Fin n, d i * bubbleBasis1D T i.val x = P.eval x
  | 0, P, hdeg => by
    obtain ⟨c, hc, _⟩ := affine_span_truncatedLinearPair_on_leaf mesh hT (P.coeff 0) (P.coeff 1)
    refine ⟨c.1, c.2, Fin.elim0, fun x hx ↦ ?_⟩
    rw [Fin.sum_univ_zero, add_zero, hc x hx]; conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hdeg]
    simp only [eval_add, eval_mul, eval_C, eval_X]; ring
  | n + 1, P, hdeg => by
    set q := P.coeff (n + 2) / (bubblePoly1D T n).coeff (n + 2)
    set P' := P - C q * bubblePoly1D T n
    have hP'deg : P'.natDegree ≤ n + 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      simp only [P', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (show n + 2 ≤ k by omega) with rfl | hgt
      · rw [div_mul_cancel₀ _ (bubblePoly1D_coeff_top_ne_zero T n), sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [bubblePoly1D_natDegree]; omega), mul_zero, sub_zero]
    obtain ⟨c₁, c₂, d', hd'⟩ := span_bubble_le_aux mesh hT n P' hP'deg
    refine ⟨c₁, c₂, Fin.snoc d' q, fun x hx ↦ ?_⟩
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last,
      Fin.snoc_last]; rw [← bubblePoly1D_eval_of_mem_Icc n hx]
    have h1 := hd' x hx; simp only [P', eval_sub, eval_mul, eval_C] at h1; linarith

/-- Every polynomial `P : ℝ[X]` of degree `≤ p` (`1 ≤ p`) agrees on a leaf element `T = [a, b]`
with a unique `ℝ`-linear combination of the `p + 1` basis functions in `truncatedBlock1D`. -/
theorem polynomial_span_truncatedBlock1D_on_leaf {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh)
    (P : ℝ[X]) (hdeg : P.natDegree ≤ p) :
    ∃! coeff : truncatedBlock1D mesh p hp T → ℝ,
      ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
        (∑ φ : truncatedBlock1D mesh p hp T, coeff φ * basis1D φ.1 x) = P.eval x := by
  obtain ⟨c₁, c₂, d, hd⟩ := span_bubble_le_aux mesh hT (p - 1) P (by omega)
  have hne : leftVertex mesh T ≠ rightVertex mesh T := leftVertex_ne_rightVertex mesh hT
  let coeffExt : BasisId1D N₀ p → ℝ
    | .linear r v =>
      if (r, v) = leftVertex mesh T then c₁ else if (r, v) = rightVertex mesh T then c₂ else 0
    | .bubble T' deg => if T' = T then d deg else 0
  let coeff : truncatedBlock1D mesh p hp T → ℝ := fun φ ↦ coeffExt φ.1
  have hex : ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      ∑ φ : truncatedBlock1D mesh p hp T, coeff φ * basis1D φ.1 x = P.eval x := fun x hx ↦ by
    rw [Finset.univ_eq_attach]
    change ∑ φ ∈ (truncatedBlock1D mesh p hp T).attach, coeffExt φ.1 * basis1D φ.1 x = P.eval x
    rw [Finset.sum_attach (truncatedBlock1D mesh p hp T) (fun ψ ↦ coeffExt ψ * basis1D ψ x),
      decompose_truncatedBlock1D_sum mesh hp hT fun ψ ↦ coeffExt ψ * basis1D ψ x]
    simpa [coeffExt, hne.symm, basis1D_linear, basis1D_bubble] using hd x hx
  refine ⟨coeff, hex, fun coeff' hcoeff' ↦ ?_⟩
  have hli := (Fintype.linearIndependent_iff).mp
    (linearIndependent_truncatedBlock1D_on_leaf mesh hp hT)
  have hdiff := hli (fun φ ↦ coeff' φ - coeff φ) (by
    ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, hcoeff' x hx, hex x hx, sub_self])
  ext φ; exact sub_eq_zero.mp (hdiff φ)

/-! ### 3. Global Linear Independence of Active Multi-Level $hp$ Basis Functions -/

private theorem nat_div_eq_of_mul_le_lt {a b k : ℕ} (hk : 0 < k)
    (hle : a * k ≤ b) (hlt : b < (a + 1) * k) : b / k = a := by
  have : b / k < a + 1 := Nat.div_lt_of_lt_mul (by linarith)
  have : a ≤ b / k := (Nat.le_div_iff_mul_le hk).mpr hle; omega
private theorem dyadicPath_add (ℓ k j : ℕ) :
    ∃ s : List Bool, s.length = k ∧ dyadicPath (ℓ + k) j = dyadicPath ℓ (j / 2 ^ k) ++ s := by
  induction k generalizing j with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨s, hlen, hpath⟩ := ih (j / 2)
    refine ⟨s ++ [decide (j % 2 = 1)], by simp [hlen], ?_⟩
    rw [← add_assoc, dyadicPath_succ, hpath, List.append_assoc, pow_succ', Nat.div_div_eq_div_mul]
private theorem leaf_Ioo_disjoint {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T₁ T₂ : LeafCell1D N₀} (h1 : T₁ ∈ leaves1D mesh) (h2 : T₂ ∈ leaves1D mesh)
    (hne : T₁ ≠ T₂) :
    Disjoint (Set.Ioo (leftCoord T₁.level T₁.idx) (rightCoord T₁.level T₁.idx))
      (Set.Ioo (leftCoord T₂.level T₂.idx) (rightCoord T₂.level T₂.idx)) := by
  rw [Set.disjoint_iff_forall_ne]; rintro x hx1 _ hx2 rfl
  suffices aux : ∀ {A B : LeafCell1D N₀}, A ∈ leaves1D mesh → B ∈ leaves1D mesh →
      A.level ≤ B.level → x ∈ Set.Ioo (leftCoord A.level A.idx) (rightCoord A.level A.idx) →
      x ∈ Set.Ioo (leftCoord B.level B.idx) (rightCoord B.level B.idx) → A = B by
    rcases le_total T₁.level T₂.level with hle | hle
    · exact hne (aux h1 h2 hle hx1 hx2)
    · exact hne (aux h2 h1 hle hx2 hx1).symm
  intro A B hA hB hle hAx hBx
  set k := B.level - A.level; have hk : A.level + k = B.level := Nat.add_sub_cancel' hle
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2A : (0 : ℝ) < (2 : ℝ) ^ A.level := by positivity
  have h2B : (2 : ℝ) ^ B.level = (2 : ℝ) ^ A.level * (2 : ℝ) ^ k := by rw [← pow_add, hk]
  have hL : (A.idx : ℝ) * (2 : ℝ) ^ k < (B.idx : ℝ) + 1 := by
    have := hAx.1.trans hBx.2; rw [leftCoord_def, rightCoord_def, h2B] at this
    push_cast at this; field_simp at this ⊢; exact this
  have hR : (B.idx : ℝ) < ((A.idx : ℝ) + 1) * (2 : ℝ) ^ k := by
    have := hBx.1.trans hAx.2; rw [leftCoord_def, rightCoord_def, h2B] at this
    push_cast at this; field_simp at this ⊢; exact this
  have hdiv : B.idx / 2 ^ k = A.idx := nat_div_eq_of_mul_le_lt (by positivity)
    (Nat.lt_succ_iff.mp (by exact_mod_cast hL : A.idx * 2 ^ k < B.idx + 1)) (by exact_mod_cast hR)
  obtain ⟨s, _, hpath⟩ := dyadicPath_add A.level k B.idx
  rw [hk, hdiv, B.dyadicPath_idx, A.dyadicPath_idx] at hpath
  have hbase : A.base = B.base := by
    ext; rw [← A.idx_div, ← B.idx_div, ← hk, pow_add, mul_comm ((2 : ℕ) ^ A.level),
      ← Nat.div_div_eq_div_mul, hdiv]
  rw [mem_leaves1D_iff] at hA hB; rw [← hbase, hpath] at hB
  exact LeafCell1D.ext hbase (by rw [hpath, CellTree1D.isLeafPath_prefix hA hB, List.append_nil])
private theorem active_hatBasis1D_eq_zero_of_lt_level {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) {r v : ℕ} (hr : T.level < r)
    (hact : isActiveVertex mesh r v = true) :
    ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx), hatBasis1D r v x = 0 := by
  intro x hx; rw [hatBasis1D_def]; apply hat1D_eq_zero_of_one_le_abs
  by_contra hlt; push Not at hlt; obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_lt hr
  have hact' := (isActiveVertex_succ_iff mesh (T.level + r') v).mp hact
  set k := r' + 1; have hk : T.level + k = T.level + r' + 1 := by omega
  have h2T : (0 : ℝ) < (2 : ℝ) ^ T.level := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hprod : (2 : ℝ) ^ (T.level + r' + 1) * x = ((2 : ℝ) ^ T.level * x) * (2 : ℝ) ^ k := by
    rw [← hk, pow_add]; ring
  have hxL : (T.idx : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (T.level + r' + 1) * x := by
    have h1 := (div_le_iff₀ h2T).mp (leftCoord_def T.level T.idx ▸ hx.1); rw [hprod]
    exact mul_le_mul_of_nonneg_right (by linarith) h2k.le
  have hxR : (2 : ℝ) ^ (T.level + r' + 1) * x ≤ ((T.idx : ℝ) + 1) * (2 : ℝ) ^ k := by
    have h1 := (le_div_iff₀ h2T).mp (rightCoord_def T.level T.idx ▸ hx.2); push_cast at h1
    rw [hprod]; exact mul_le_mul_of_nonneg_right (by linarith) h2k.le
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hlt
  have hL_lt : T.idx * 2 ^ k < v + 1 := by
    exact_mod_cast (by push_cast; linarith : ((T.idx * 2 ^ k : ℕ) : ℝ) < ((v + 1 : ℕ) : ℝ))
  have hR_lt : v - 1 < (T.idx + 1) * 2 ^ k := by
    exact_mod_cast (by rw [Nat.cast_sub hact'.1, Nat.cast_one]; push_cast; linarith :
      ((v - 1 : ℕ) : ℝ) < ((T.idx + 1) * 2 ^ k : ℕ))
  have hpow2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have hex : ∃ j, hasCell mesh (T.level + r' + 1) j = true ∧
      T.idx * 2 ^ k ≤ j ∧ j < (T.idx + 1) * 2 ^ k := by
    rcases le_or_gt (T.idx * 2 ^ k) (v - 1) with h1 | h1
    · exact ⟨v - 1, hact'.2.2.2.1, h1, hR_lt⟩
    · have hvle : v ≤ T.idx * 2 ^ k := by omega
      exact ⟨v, hact'.2.2.2.2, by omega, by nlinarith⟩
  obtain ⟨j, hjcell, hj1, hj2⟩ := hex
  have hjdiv : j / 2 ^ k = T.idx := nat_div_eq_of_mul_le_lt (by positivity) hj1 hj2
  have hfin_div : j / 2 ^ (T.level + r' + 1) = T.base.val := by
    rw [← hk, pow_add, mul_comm ((2 : ℕ) ^ T.level), ← Nat.div_div_eq_div_mul, hjdiv, T.idx_div]
  rw [hasCell_def] at hjcell
  have hdivN : j / 2 ^ (T.level + r' + 1) < N₀ := hfin_div ▸ T.base.isLt
  simp only [hdivN, ↓reduceDIte] at hjcell
  have hfin_eq : (⟨j / 2 ^ (T.level + r' + 1), hdivN⟩ : Fin N₀) = T.base := by ext; exact hfin_div
  obtain ⟨s, hslen, hspath⟩ := dyadicPath_add T.level k j
  rw [hk, hjdiv, T.dyadicPath_idx] at hspath
  cases s with | nil => simp [k] at hslen | cons c rest =>
    rw [hfin_eq, hspath] at hjcell; rw [mem_leaves1D_iff] at hT
    rw [CellTree1D.hasPath_append_cons_eq_false hT c rest] at hjcell; contradiction
private theorem active_hatBasis1D_affine_on_leaf {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) {r v : ℕ}
    (hact : isActiveVertex mesh r v = true) :
    ∃ α₀ α₁ : ℝ, ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      hatBasis1D r v x = α₀ + α₁ * x := by
  rcases le_or_gt r T.level with hr | hr
  · have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have h2d : (0 : ℝ) < (2 : ℝ) ^ (T.level - r) := by positivity
    have hpow : (2 : ℝ) ^ T.level = (2 : ℝ) ^ r * (2 : ℝ) ^ (T.level - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hr]
    by_cases hle : v * 2 ^ (T.level - r) ≤ T.idx
    · by_cases hv2 : T.idx < (v + 1) * 2 ^ (T.level - r)
      · exact ⟨1 + v, -(2 : ℝ) ^ r, fun x hx ↦ by
          rw [hatBasis1D_eq_left_slope T hr hle hv2 x hx]; ring⟩
      · refine ⟨0, 0, fun x hx ↦ ?_⟩; rw [zero_add, zero_mul, hatBasis1D_def]
        apply hat1D_eq_zero_of_one_le_abs
        have ha : (v : ℝ) + 1 ≤ (2 : ℝ) ^ r * leftCoord T.level T.idx := by
          rw [leftCoord_def, hpow]; field_simp
          exact_mod_cast (by omega : (v + 1) * 2 ^ (T.level - r) ≤ T.idx)
        exact (le_abs_self _).trans' (by nlinarith [hx.1])
    · by_cases hv1 : v * 2 ^ (T.level - r) < T.idx + 1 + 2 ^ (T.level - r)
      · exact ⟨1 - v, (2 : ℝ) ^ r, fun x hx ↦ hatBasis1D_eq_right_slope T hr (by omega) hv1 x hx⟩
      · refine ⟨0, 0, fun x hx ↦ ?_⟩; rw [zero_add, zero_mul, hatBasis1D_def]
        apply hat1D_eq_zero_of_one_le_abs
        have hv1' : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hv1
        have hb : (2 : ℝ) ^ r * rightCoord T.level T.idx ≤ (v : ℝ) - 1 := by
          rw [rightCoord_def, hpow]; field_simp
          have hcast : ((T.idx + 1 : ℕ) : ℝ) ≤ (((v - 1) * 2 ^ (T.level - r) : ℕ) : ℝ) := by
            exact_mod_cast (by rw [Nat.sub_mul, one_mul]; omega :
              T.idx + 1 ≤ (v - 1) * 2 ^ (T.level - r))
          push_cast [Nat.cast_sub hv1'] at hcast ⊢; rw [mul_comm] at hcast; linarith
        exact (neg_le_abs _).trans' (by nlinarith [hx.2])
  · exact ⟨0, 0, fun x hx ↦ by
      rw [zero_add, zero_mul, active_hatBasis1D_eq_zero_of_lt_level mesh hT hr hact x hx]⟩
private noncomputable def activeHatAff {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀)
    (hT : T ∈ leaves1D mesh) (r v : ℕ) (hact : isActiveVertex mesh r v = true) : ℝ × ℝ :=
  let h := active_hatBasis1D_affine_on_leaf mesh hT hact; (h.choose, h.choose_spec.choose)
private theorem activeHatAff_spec {N₀ : ℕ} (mesh : MlhpMesh1D N₀) {T : LeafCell1D N₀}
    (hT : T ∈ leaves1D mesh) {r v : ℕ} (hact : isActiveVertex mesh r v = true) {x : ℝ}
    (hx : x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx)) :
    hatBasis1D r v x = (activeHatAff mesh T hT r v hact).1 +
      (activeHatAff mesh T hT r v hact).2 * x :=
  (active_hatBasis1D_affine_on_leaf mesh hT hact).choose_spec.choose_spec x hx
private theorem active_bubble_coeff_eq_zero {N₀ p : ℕ} (mesh : MlhpMesh1D N₀)
    (s : Finset {φ : BasisId1D N₀ p // isActiveBasis1D mesh p φ})
    (g : {φ : BasisId1D N₀ p // isActiveBasis1D mesh p φ} → ℝ)
    (heval : ∀ x ∈ Set.Icc (0 : ℝ) (N₀ : ℝ), ∑ φ ∈ s, g φ * basis1D φ.1 x = 0)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) (deg₀ : Fin (p - 1))
    (hmem : ⟨.bubble T deg₀, (isActiveBasis1D_bubble mesh p T deg₀).mpr hT⟩ ∈ s) :
    g ⟨.bubble T deg₀, (isActiveBasis1D_bubble mesh p T deg₀).mpr hT⟩ = 0 := by
  classical
  let a := leftCoord T.level T.idx; let b := rightCoord T.level T.idx
  have hab : a < b := leftCoord_lt_rightCoord T.level T.idx
  let c := (3 * a + b) / 4; let d := (a + 3 * b) / 4
  have hcd : c < d := by dsimp only [c, d]; linarith
  have hc_mem : ∀ x ∈ Set.Icc c d, x ∈ Set.Ioo a b := fun x hx ↦ by
    dsimp only [c, d] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx0N : ∀ x ∈ Set.Icc c d, x ∈ Set.Icc (0 : ℝ) (N₀ : ℝ) := fun x hx ↦
    ⟨(by dsimp only [a]; rw [leftCoord_def]; positivity : (0 : ℝ) ≤ a).trans (hc_mem x hx).1.le,
     (hc_mem x hx).2.le.trans (by
       dsimp only [b]; rw [rightCoord_def, div_le_iff₀ (by positivity)]; exact_mod_cast T.idx_lt)⟩
  let mkBub : Fin (p - 1) → {φ : BasisId1D N₀ p // isActiveBasis1D mesh p φ} :=
    fun i ↦ ⟨.bubble T i, (isActiveBasis1D_bubble mesh p T i).mpr hT⟩
  let isBubT : BasisId1D N₀ p → Bool
    | .linear _ _ => false | .bubble T' _ => decide (T' = T)
  let affPoly : BasisId1D N₀ p → ℝ[X]
    | .linear r v => if h : isActiveVertex mesh r v = true then
        let p12 := activeHatAff mesh T hT r v h; affinePoly p12.1 p12.2 else 0
    | .bubble _ _ => 0
  set sRest := s.filter fun φ ↦ isBubT φ.1 = false
  set sBub : Finset (Fin (p - 1)) := Finset.univ.filter fun i ↦ mkBub i ∈ s
  set L : ℝ[X] := ∑ φ ∈ sRest, C (g φ) * affPoly φ.1
  let bCoeff : Fin (p - 1) → ℝ := fun i ↦ if mkBub i ∈ s then g (mkBub i) else 0
  set R : ℝ[X] := L + ∑ i : Fin (p - 1), C (bCoeff i) * bubblePoly1D T i.val
  have hReval : ∀ x ∈ Set.Icc c d, R.eval x = 0 := fun x hx ↦ by
    have hxab : x ∈ Set.Icc a b := ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
    have hLval : L.eval x = ∑ φ ∈ sRest, g φ * basis1D φ.1 x := by
      simp only [L, eval_finset_sum', eval_mul, eval_C]
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      rcases hφeq : φ.1 with ⟨r, v⟩ | ⟨T', deg'⟩
      · have hact : isActiveVertex mesh r v = true := by simpa [hφeq] using φ.2
        dsimp only [affPoly]; split_ifs
        rw [affinePoly_eval, basis1D_linear, ← activeHatAff_spec mesh hT hact hxab]
      · have hne : T' ≠ T := by simpa [sRest, isBubT, hφeq] using (Finset.mem_filter.mp hφ).2
        have hT' : T' ∈ leaves1D mesh := by simpa [hφeq] using φ.2
        have hnot := Set.disjoint_left.mp (leaf_Ioo_disjoint mesh hT hT' hne.symm) (hc_mem x hx)
        simp only [affPoly, eval_zero, mul_zero, basis1D_bubble,
          bubbleBasis1D_eq_zero_of_not_mem_Ioo deg'.val hnot]
    have hBval : (∑ i : Fin (p - 1), C (bCoeff i) * bubblePoly1D T i.val).eval x =
        ∑ i ∈ sBub, g (mkBub i) * basis1D (mkBub i).1 x := by
      simp only [eval_finset_sum', eval_mul, eval_C]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [bubblePoly1D_eval_of_mem_Icc i.val hxab]]
      rw [show (∑ i : Fin (p - 1), bCoeff i * bubbleBasis1D T i.val x) =
          ∑ i : Fin (p - 1), if mkBub i ∈ s then g (mkBub i) * bubbleBasis1D T i.val x else 0
          from Finset.sum_congr rfl fun i _ ↦ by dsimp only [bCoeff]; split_ifs <;> ring]
      rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mkBub, basis1D_bubble]
    have hsBub : s.filter (fun φ ↦ ¬ isBubT φ.1 = false) = sBub.image mkBub := by
      ext φ; simp only [Finset.mem_filter, Bool.not_eq_false, Finset.mem_image, sBub,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨hi, by simp [isBubT, mkBub]⟩⟩
      rcases hφ : φ.1 with ⟨r, v⟩ | ⟨T', deg'⟩
      · simp [isBubT, hφ] at h2
      · have hTeq : T' = T := by simpa [isBubT, hφ] using h2
        have hmeq : mkBub deg' = φ := Subtype.ext (by simp [mkBub, hφ, hTeq])
        exact ⟨deg', hmeq.symm ▸ h1, hmeq⟩
    have hsSplit : ∑ φ ∈ s, g φ * basis1D φ.1 x = (∑ φ ∈ sRest, g φ * basis1D φ.1 x) +
        ∑ i ∈ sBub, g (mkBub i) * basis1D (mkBub i).1 x := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun φ ↦ isBubT φ.1 = false), hsBub,
        Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    rw [eval_add, hLval, hBval, ← hsSplit]; exact heval x (hx0N x hx)
  have hLdeg : L.natDegree ≤ 1 := (natDegree_sum_le _ _).trans (Finset.sup_le fun φ _ ↦
    (natDegree_C_mul_le _ _).trans (by
      rcases hφ : φ.1 with ⟨r, v⟩ | ⟨T', deg'⟩
      · dsimp only [affPoly]; split_ifs; exacts [affinePoly_natDegree _ _, by simp]
      · simp [affPoly]))
  have hbub0 := bubble_coeffs_eq_zero_of_poly_zero T (p - 1) L bCoeff hLdeg
    (eq_zero_of_eval_eq_zero_on_Icc hcd hReval)
  simpa [bCoeff, mkBub, hmem] using hbub0 deg₀
private theorem hat1D_midpoint_of_mem_Ioo {m : ℤ} {a b c : ℝ}
    (ha : (m : ℝ) < a) (ha' : a < (m : ℝ) + 1) (hb : (m : ℝ) < b) (hb' : b < (m : ℝ) + 1)
    (hc : (m : ℝ) < c) (hc' : c < (m : ℝ) + 1) (hmid : a + b = 2 * c) :
    hat1D a + hat1D b - 2 * hat1D c = 0 := by
  rcases le_or_gt 1 m with hm1 | hm1
  · have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [hat1D_eq_zero_of_one_le_abs ((le_abs_self a).trans' (by linarith)),
      hat1D_eq_zero_of_one_le_abs ((le_abs_self b).trans' (by linarith)),
      hat1D_eq_zero_of_one_le_abs ((le_abs_self c).trans' (by linarith))]; ring
  · rcases (by omega : m = 0 ∨ m = -1 ∨ m ≤ -2) with rfl | rfl | hm2
    · simp only [Int.cast_zero, zero_add] at ha ha' hb hb' hc hc'
      rw [hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, ha'.le⟩),
        hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, hb'.le⟩),
        hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, hc'.le⟩),
        abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]; linarith
    · simp only [Int.cast_neg, Int.cast_one, neg_add_cancel] at ha ha' hb hb' hc hc'
      rw [hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨ha.le, by linarith⟩),
        hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨hb.le, by linarith⟩),
        hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨hc.le, by linarith⟩),
        abs_of_neg ha', abs_of_neg hb', abs_of_neg hc']; linarith
    · have hm1' : (m : ℝ) + 1 ≤ (-1 : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ -1)
      rw [hat1D_eq_zero_of_one_le_abs ((neg_le_abs a).trans' (by linarith)),
        hat1D_eq_zero_of_one_le_abs ((neg_le_abs b).trans' (by linarith)),
        hat1D_eq_zero_of_one_le_abs ((neg_le_abs c).trans' (by linarith))]; ring
private def basisLevel {N₀ p : ℕ} : BasisId1D N₀ p → ℕ
  | .linear r _ => r | .bubble T _ => T.level
private theorem second_diff_hatBasis1D_lt_level {r v R V : ℕ} (hrlt : r < R) (hVodd : V % 2 = 1) :
    let x₀ : ℝ := (V : ℝ) / (2 : ℝ) ^ R; let ε : ℝ := 1 / (2 : ℝ) ^ (R + 1)
    hatBasis1D r v (x₀ + ε) + hatBasis1D r v (x₀ - ε) - 2 * hatBasis1D r v x₀ = 0 := by
  intro x₀ ε; set k := R - r; have hk1 : 1 ≤ k := by omega
  have hpow_add : (2 : ℝ) ^ R = (2 : ℝ) ^ r * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hrlt.le]
  set q := V / 2 ^ k; set rem := V % 2 ^ k
  have hrem1 : 1 ≤ rem := by
    by_contra h0; have hrem0 : rem = 0 := by omega
    have hdiv2 : 2 ∣ V := dvd_trans (dvd_pow_self 2 (by omega : k ≠ 0))
      (Nat.dvd_of_mod_eq_zero hrem0); omega
  have hrem2 : rem < 2 ^ k := Nat.mod_lt V (by positivity)
  have hVdecomp : (V : ℝ) = (q : ℝ) * (2 : ℝ) ^ k + (rem : ℝ) := by
    have := (Nat.div_add_mod V (2 ^ k)).symm; rw [mul_comm] at this; exact_mod_cast this
  set m : ℤ := (q : ℤ) - (v : ℤ); have hm_cast : (m : ℝ) = (q : ℝ) - (v : ℝ) := by simp [m]
  have hta : (2 : ℝ) ^ r * (x₀ + ε) - (v : ℝ) =
      (m : ℝ) + ((2 * rem + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    dsimp only [x₀, ε]; rw [hm_cast, show R + 1 = r + (k + 1) by omega,
      pow_add (2 : ℝ) r (k + 1), hpow_add]; push_cast; rw [hVdecomp]; field_simp; ring
  have htb : (2 : ℝ) ^ r * (x₀ - ε) - (v : ℝ) =
      (m : ℝ) + ((2 * rem - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    dsimp only [x₀, ε]; rw [hm_cast, show R + 1 = r + (k + 1) by omega,
      pow_add (2 : ℝ) r (k + 1), hpow_add]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * rem)]; rw [hVdecomp]; field_simp; ring
  have htc : (2 : ℝ) ^ r * x₀ - (v : ℝ) = (m : ℝ) + (rem : ℝ) / (2 : ℝ) ^ k := by
    dsimp only [x₀]; rw [hm_cast, hpow_add, hVdecomp]; field_simp; ring
  have h2pow : 2 * rem + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have ha0 : (0 : ℝ) < ((2 * rem + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by positivity
  have ha1 : ((2 * rem + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast h2pow)
  have hb0 : (0 : ℝ) < ((2 * rem - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) :=
    div_pos (by exact_mod_cast (by omega : 0 < 2 * rem - 1)) (by positivity)
  have hb1 : ((2 * rem - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 2 * rem - 1 < 2 ^ (k + 1)))
  have hc0 : (0 : ℝ) < (rem : ℝ) / (2 : ℝ) ^ k := div_pos (by exact_mod_cast hrem1) (by positivity)
  have hc1 : (rem : ℝ) / (2 : ℝ) ^ k < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast hrem2)
  rw [hatBasis1D_def, hatBasis1D_def, hatBasis1D_def]
  exact hat1D_midpoint_of_mem_Ioo (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring)
private theorem second_diff_hatBasis1D_eq_level {R v V : ℕ} (hvne : v ≠ V)
    (hvodd : v % 2 = 1) (hVodd : V % 2 = 1) :
    let x₀ : ℝ := (V : ℝ) / (2 : ℝ) ^ R; let ε : ℝ := 1 / (2 : ℝ) ^ (R + 1)
    hatBasis1D R v (x₀ + ε) + hatBasis1D R v (x₀ - ε) - 2 * hatBasis1D R v x₀ = 0 := by
  intro x₀ ε
  have hzp : (2 : ℝ) ^ R * (x₀ + ε) - v = ((V : ℝ) - v) + 1 / 2 := by
    dsimp only [x₀, ε]; rw [pow_succ]; field_simp; ring
  have hzm : (2 : ℝ) ^ R * (x₀ - ε) - v = ((V : ℝ) - v) - 1 / 2 := by
    dsimp only [x₀, ε]; rw [pow_succ]; field_simp; ring
  have hzc : (2 : ℝ) ^ R * x₀ - v = (V : ℝ) - v := by dsimp only [x₀]; field_simp
  rw [hatBasis1D_def, hatBasis1D_def, hatBasis1D_def, hzp, hzm, hzc]
  rcases (by omega : V + 2 ≤ v ∨ v + 2 ≤ V) with h1 | h1
  · have h1' : (V : ℝ) + 2 ≤ (v : ℝ) := by exact_mod_cast h1
    rw [hat1D_eq_zero_of_one_le_abs ((neg_le_abs _).trans' (by linarith)),
      hat1D_eq_zero_of_one_le_abs ((neg_le_abs _).trans' (by linarith)),
      hat1D_eq_zero_of_one_le_abs ((neg_le_abs _).trans' (by linarith))]; ring
  · have h1' : (v : ℝ) + 2 ≤ (V : ℝ) := by exact_mod_cast h1
    rw [hat1D_eq_zero_of_one_le_abs ((le_abs_self _).trans' (by linarith)),
      hat1D_eq_zero_of_one_le_abs ((le_abs_self _).trans' (by linarith)),
      hat1D_eq_zero_of_one_le_abs ((le_abs_self _).trans' (by linarith))]; ring

/-- Global linear independence of all active 1D multi-level `hp` basis functions on `[0, N₀]`. -/
theorem linearIndependent_activeBasis1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) :
    LinearIndependent ℝ (fun φ : {φ : BasisId1D N₀ p // isActiveBasis1D mesh p φ} ↦
      Set.domRestrict (Set.Icc (0 : ℝ) (N₀ : ℝ)) (basis1D φ.1)) := by
  rw [linearIndependent_iff']; intro s g hg
  have heval : ∀ x ∈ Set.Icc (0 : ℝ) (N₀ : ℝ), ∑ φ ∈ s, g φ * basis1D φ.1 x = 0 := fun x hx ↦ by
    simpa [Set.domRestrict_apply, smul_eq_mul] using congr_fun hg ⟨x, hx⟩
  have hbub : ∀ φ ∈ s, ∀ T deg, φ.1 = .bubble T deg → g φ = 0 := fun φ hφ T deg hEq ↦ by
    have hT : T ∈ leaves1D mesh := by simpa [hEq] using φ.2
    rw [show φ = ⟨.bubble T deg, (isActiveBasis1D_bubble mesh p T deg).mpr hT⟩ from
      Subtype.ext hEq] at hφ ⊢
    exact active_bubble_coeff_eq_zero mesh s g heval hT deg hφ
  set snz := s.filter fun φ ↦ g φ ≠ 0; by_contra hne; push Not at hne
  obtain ⟨φ₀, hφ₀, hg0⟩ := hne
  obtain ⟨φM, hφM, hmax⟩ := Finset.exists_max_image snz (fun φ ↦ basisLevel φ.1)
    ⟨φ₀, Finset.mem_filter.mpr ⟨hφ₀, hg0⟩⟩
  have hM_s := (Finset.mem_filter.mp hφM).1; have hgM := (Finset.mem_filter.mp hφM).2
  have heval_nz : ∀ x ∈ Set.Icc (0 : ℝ) (N₀ : ℝ), ∑ φ ∈ snz, g φ * basis1D φ.1 x = 0 :=
    fun x hx ↦ by
      rw [← heval x hx, Finset.sum_filter]
      exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs with h <;> simp_all
  rcases hM : φM.1 with ⟨R, V⟩ | ⟨T, deg⟩
  · have hMact : isActiveVertex mesh R V = true := by simpa [hM] using φM.2
    have hlin_nz : ∀ φ ∈ snz, ∃ r v, φ.1 = .linear r v ∧
        isActiveVertex mesh r v = true ∧ r ≤ R := fun φ hφ ↦ by
      rcases hφeq : φ.1 with ⟨r, v⟩ | ⟨T', deg'⟩
      · have hle := hmax φ hφ; rw [hφeq, hM] at hle
        exact ⟨r, v, rfl, by simpa [hφeq] using φ.2, hle⟩
      · exact ((Finset.mem_filter.mp hφ).2 (hbub φ (Finset.mem_filter.mp hφ).1 T' deg' hφeq)).elim
    cases R with
    | zero =>
      have hVN : V ≤ N₀ := by simpa [isActiveVertex_zero] using hMact
      have hsum0 := heval_nz (V : ℝ) ⟨by positivity, by exact_mod_cast hVN⟩
      have hterm : ∀ φ ∈ snz, g φ * basis1D φ.1 (V : ℝ) = if φ = φM then g φM else 0 := by
        intro φ hφ; obtain ⟨r, v, hφeq, _, hr0⟩ := hlin_nz φ hφ
        obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr0
        split_ifs with hpeq
        · subst hpeq; rw [hM, basis1D_linear, hatBasis1D_def]; simp [hat1D_zero]
        · have hvne : v ≠ V := fun h ↦ hpeq (Subtype.ext (by rw [hφeq, hM, h]))
          rw [hφeq, basis1D_linear, hatBasis1D_def, pow_zero, one_mul]
          have hint : (V : ℝ) - (v : ℝ) = (((V : ℤ) - (v : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [hint, hat1D_intCast, ite_eq_right_iff.mpr (by omega), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h hφM).elim] at hsum0
      exact hgM hsum0
    | succ R' =>
      obtain ⟨hV0, hVN, hVodd, _, _⟩ := (isActiveVertex_succ_iff mesh R' V).mp hMact
      set R := R' + 1; let x₀ : ℝ := (V : ℝ) / (2 : ℝ) ^ R; let ε : ℝ := 1 / (2 : ℝ) ^ (R + 1)
      have h2R : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      have hx_mem : ∀ y, x₀ - ε ≤ y → y ≤ x₀ + ε → y ∈ Set.Icc (0 : ℝ) (N₀ : ℝ) := by
        intro y hy1 hy2
        have hlo : (0 : ℝ) ≤ x₀ - ε := by
          dsimp only [x₀, ε]; rw [pow_succ' (2 : ℝ) R, ← div_div, sub_nonneg]
          exact div_le_div_of_nonneg_right
            (by linarith [show (1 : ℝ) ≤ V by exact_mod_cast hV0]) h2R.le
        have hhi : x₀ + ε ≤ (N₀ : ℝ) := by
          dsimp only [x₀, ε]; rw [pow_succ' (2 : ℝ) R, ← div_div, ← add_div, div_le_iff₀ h2R]
          linarith [show (V : ℝ) + 1 ≤ (N₀ : ℝ) * (2 : ℝ) ^ R by exact_mod_cast hVN]
        exact ⟨hlo.trans hy1, hy2.trans hhi⟩
      have hε : 0 ≤ ε := by positivity
      have hsPlus := heval_nz (x₀ + ε) (hx_mem _ (by linarith) le_rfl)
      have hsMinus := heval_nz (x₀ - ε) (hx_mem _ le_rfl (by linarith))
      have hsMid := heval_nz x₀ (hx_mem _ (by linarith) (by linarith))
      have hcomb : ∑ φ ∈ snz, g φ * (basis1D φ.1 (x₀ + ε) + basis1D φ.1 (x₀ - ε) -
          2 * basis1D φ.1 x₀) = 0 := by
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h2 : ∑ φ ∈ snz, g φ * (2 * basis1D φ.1 x₀) =
            2 * ∑ φ ∈ snz, g φ * basis1D φ.1 x₀ := by rw [Finset.mul_sum]; congr 1; ext; ring
        rw [hsPlus, hsMinus, h2, hsMid]; ring
      have hterm : ∀ φ ∈ snz,
          g φ * (basis1D φ.1 (x₀ + ε) + basis1D φ.1 (x₀ - ε) - 2 * basis1D φ.1 x₀) =
            if φ = φM then -g φM else 0 := by
        intro φ hφ; obtain ⟨r, v, hφeq, hactφ, hrle⟩ := hlin_nz φ hφ
        split_ifs with hpeq
        · subst hpeq; rw [hM, basis1D_linear, hatBasis1D_def, hatBasis1D_def, hatBasis1D_def]
          have hp : (2 : ℝ) ^ R * (x₀ + ε) - (V : ℝ) = 1 / 2 := by
            dsimp only [x₀, ε]; rw [pow_succ]; field_simp; ring
          have hm : (2 : ℝ) ^ R * (x₀ - ε) - (V : ℝ) = -(1 / 2) := by
            dsimp only [x₀, ε]; rw [pow_succ]; field_simp; ring
          have hc : (2 : ℝ) ^ R * x₀ - (V : ℝ) = 0 := by dsimp only [x₀]; field_simp; ring
          rw [hp, hm, hc]; simp only [hat1D_neg, hat1D_zero,
            hat1D_eq_one_sub_abs_of_abs_le_one (by norm_num : |(1 / 2 : ℝ)| ≤ 1),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
        · rw [hφeq, basis1D_linear]
          rcases eq_or_lt_of_le hrle with rfl | hrlt
          · have hvne : v ≠ V := fun h ↦ hpeq (Subtype.ext (by rw [hφeq, hM, h]))
            have hvodd : v % 2 = 1 := ((isActiveVertex_succ_iff mesh R' v).mp hactφ).2.2.1
            rw [second_diff_hatBasis1D_eq_level hvne hvodd hVodd, mul_zero]
          · rw [second_diff_hatBasis1D_lt_level hrlt hVodd, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h hφM).elim] at hcomb
      exact hgM (neg_eq_zero.mp hcomb)
  · exact hgM (hbub φM hM_s T deg hM)

/-- Every finite subset of active 1D multi-level `hp` basis functions is linearly independent on
`[0, N₀]`. -/
theorem linearIndependent_activeBasis1D_finset {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ)
    (S : Finset (BasisId1D N₀ p)) (hS : ∀ φ ∈ S, isActiveBasis1D mesh p φ) :
    LinearIndependent ℝ (fun φ : S ↦ Set.domRestrict (Set.Icc (0 : ℝ) (N₀ : ℝ)) (basis1D φ.1)) :=
  (linearIndependent_activeBasis1D mesh p).comp
    (fun φ : S ↦ ⟨φ.1, hS φ.1 φ.2⟩) (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; cases h; rfl)

end Papers.arxiv_1809_00828
end

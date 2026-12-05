module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.Permeability
public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.RectMesh

/-!
# Four-Block Non-Matching Rectangular Mesh Construction on the Unit Square

Defines `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh` on `unitSquare = (0, 1)^2` (`m ≥ 1`):
fine `2m × 2m` grids (`h = 1 / (4m)`) on `Ω₁ = (0, 1/2)^2` and `Ω₄ = (1/2, 1)^2`, coupled to
coarse `m × m` grids (`H = 1 / (2m) = 2h`) on `Ω₂ = (1/2, 1) × (0, 1/2)` and
`Ω₃ = (0, 1/2) × (1/2, 1)` via 2-piece uniform sub-face partitions on `{x = 1/2}` and `{y = 1/2}`.

## Main declarations

- `FourBlockElem`, `FourBlockElem.equivSum`, `card_fourBlockElem`, `FourBlockElem.nonempty`:
  element index type for the `10 m^2` cells across `Ω₁, Ω₂, Ω₃, Ω₄`.
- `fourBlockCell`, `fourBlockCell_pairwise_disjoint`, `fourBlockCell_cover_ae`: cell geometry,
  side lengths, volumes, disjointness, and almost-everywhere covering.
- `isRefinedFace`, `FourBlockFaceIdx`, `fourBlockFacePart`, `fourBlockCell_exists_opposing_subface`,
  `fourBlockCell_interface_compat`, `fourBlockCell_interface_compat_symm`: sub-face partitions.
- `fourBlockNonMatchingMesh`, `fourBlockNonMatchingMesh_cell`, `fourBlockNonMatchingMesh_facePart`:
  the `EnhancedMesh 1 unitSquare` instance and `@[simp]` accessors.

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Section 4, Figure 2, lines 688–708):
  four-subdomain non-matching mesh on `(0, 1)^2`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators

namespace Papers.arxiv_1812_04809

open FiniteElement PaperLib.FiniteElement

/-! ### 1. Element Index Type Across the Four Subdomains -/

/-- Element index type for the four-subdomain non-matching rectangular grid of `(0, 1)^2` at
refinement level `m`: fine `2m × 2m` grids on `Ω₁, Ω₄` (`h = 1 / (4m)`) and coarse `m × m` grids
on `Ω₂, Ω₃` (`H = 1 / (2m) = 2h`). -/
inductive FourBlockElem (m : ℕ) : Type
  | omega1 (ix iy : Fin (2 * m)) -- Fine cell in `Ω₁ = (0, 1/2)^2`.
  | omega2 (ix iy : Fin m)       -- Coarse cell in `Ω₂ = (1/2, 1) × (0, 1/2)`.
  | omega3 (ix iy : Fin m)       -- Coarse cell in `Ω₃ = (0, 1/2) × (1/2, 1)`.
  | omega4 (ix iy : Fin (2 * m)) -- Fine cell in `Ω₄ = (1/2, 1)^2`.
  deriving DecidableEq

/-- Canonical equivalence between `FourBlockElem m` and the disjoint union of the four Cartesian
grid index sets. -/
def FourBlockElem.equivSum (m : ℕ) : FourBlockElem m ≃
    (Fin (2 * m) × Fin (2 * m)) ⊕ (Fin m × Fin m) ⊕
      (Fin m × Fin m) ⊕ (Fin (2 * m) × Fin (2 * m)) where
  toFun
    | .omega1 ix iy => Sum.inl (ix, iy)
    | .omega2 ix iy => Sum.inr (Sum.inl (ix, iy))
    | .omega3 ix iy => Sum.inr (Sum.inr (Sum.inl (ix, iy)))
    | .omega4 ix iy => Sum.inr (Sum.inr (Sum.inr (ix, iy)))
  invFun
    | Sum.inl p => .omega1 p.1 p.2
    | Sum.inr (Sum.inl p) => .omega2 p.1 p.2
    | Sum.inr (Sum.inr (Sum.inl p)) => .omega3 p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr p)) => .omega4 p.1 p.2
  left_inv T := by cases T <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ <;> rfl

@[simp, grind =] theorem FourBlockElem.equivSum_symm_inl {m : ℕ} (p : Fin (2 * m) × Fin (2 * m)) :
    (FourBlockElem.equivSum m).symm (Sum.inl p) = .omega1 p.1 p.2 := by rfl
@[simp, grind =] theorem FourBlockElem.equivSum_symm_inr_inl {m : ℕ} (p : Fin m × Fin m) :
    (FourBlockElem.equivSum m).symm (Sum.inr (Sum.inl p)) = .omega2 p.1 p.2 := by rfl
@[simp, grind =] theorem FourBlockElem.equivSum_symm_inr_inr_inl {m : ℕ} (p : Fin m × Fin m) :
    (FourBlockElem.equivSum m).symm (Sum.inr (Sum.inr (Sum.inl p))) = .omega3 p.1 p.2 := by rfl
@[simp, grind =] theorem FourBlockElem.equivSum_symm_inr_inr_inr {m : ℕ}
    (p : Fin (2 * m) × Fin (2 * m)) :
    (FourBlockElem.equivSum m).symm (Sum.inr (Sum.inr (Sum.inr p))) = .omega4 p.1 p.2 := by rfl

/-- Finite enumeration of `FourBlockElem m`. -/
instance instFintypeFourBlockElem (m : ℕ) : Fintype (FourBlockElem m) :=
  Fintype.ofEquiv _ (FourBlockElem.equivSum m).symm

/-- Total cell count `(2m)^2 + m^2 + m^2 + (2m)^2 = 10 m^2` of `FourBlockElem m`. -/
@[simp, grind =] theorem card_fourBlockElem (m : ℕ) :
    Fintype.card (FourBlockElem m) = 10 * m ^ 2 := by
  rw [Fintype.card_congr (FourBlockElem.equivSum m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- For every positive refinement level `0 < m`, `FourBlockElem m` is nonempty. -/
theorem FourBlockElem.nonempty {m : ℕ} (hm : 0 < m) : Nonempty (FourBlockElem m) :=
  ⟨.omega2 ⟨0, hm⟩ ⟨0, hm⟩⟩

/-! ### 2. Rectangular Cell Geometry, Disjointness, and Almost-Everywhere Covering -/

private lemma step_lt_of_pos {d : ℝ} (hd : 0 < d) (c : ℝ) (idx : ℕ) :
    c + (idx : ℝ) / d < c + ((idx : ℝ) + 1) / d :=
  add_lt_add_right (div_lt_div_of_pos_right (lt_add_one (idx : ℝ)) hd) c

/-- Axis-aligned rectangular cell in `(0, 1)^2` assigned to element index `T : FourBlockElem m`
for `0 < m`. -/
def fourBlockCell (m : ℕ) (hm : 0 < m) (T : FourBlockElem m) : RectCell 1 :=
  match T with
  | .omega1 ix iy =>
    { lo := ![(ix.1 : ℝ) / (4 * (m : ℝ)), (iy.1 : ℝ) / (4 * (m : ℝ))]
      hi := ![((ix.1 : ℝ) + 1) / (4 * (m : ℝ)), ((iy.1 : ℝ) + 1) / (4 * (m : ℝ))]
      lt := fun i ↦ by fin_cases i <;> simpa using step_lt_of_pos (by positivity) 0 _ }
  | .omega2 ix iy =>
    { lo := ![1 / 2 + (ix.1 : ℝ) / (2 * (m : ℝ)), (iy.1 : ℝ) / (2 * (m : ℝ))]
      hi := ![1 / 2 + ((ix.1 : ℝ) + 1) / (2 * (m : ℝ)), ((iy.1 : ℝ) + 1) / (2 * (m : ℝ))]
      lt := fun i ↦ by
        fin_cases i
        · simpa using step_lt_of_pos (by positivity) (1 / 2) ix.1
        · simpa using step_lt_of_pos (by positivity) 0 iy.1 }
  | .omega3 ix iy =>
    { lo := ![(ix.1 : ℝ) / (2 * (m : ℝ)), 1 / 2 + (iy.1 : ℝ) / (2 * (m : ℝ))]
      hi := ![((ix.1 : ℝ) + 1) / (2 * (m : ℝ)), 1 / 2 + ((iy.1 : ℝ) + 1) / (2 * (m : ℝ))]
      lt := fun i ↦ by
        fin_cases i
        · simpa using step_lt_of_pos (by positivity) 0 ix.1
        · simpa using step_lt_of_pos (by positivity) (1 / 2) iy.1 }
  | .omega4 ix iy =>
    { lo := ![1 / 2 + (ix.1 : ℝ) / (4 * (m : ℝ)), 1 / 2 + (iy.1 : ℝ) / (4 * (m : ℝ))]
      hi := ![1 / 2 + ((ix.1 : ℝ) + 1) / (4 * (m : ℝ)),
              1 / 2 + ((iy.1 : ℝ) + 1) / (4 * (m : ℝ))]
      lt := fun i ↦ by fin_cases i <;> simpa using step_lt_of_pos (by positivity) (1 / 2) _ }

@[simp, grind =] theorem fourBlockCell_omega1_lo {m : ℕ} (hm : 0 < m) (ix iy : Fin (2 * m))
    (i : Fin 2) : (fourBlockCell m hm (.omega1 ix iy)).lo i =
      ![(ix.1 : ℝ) / (4 * (m : ℝ)), (iy.1 : ℝ) / (4 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega1_hi {m : ℕ} (hm : 0 < m) (ix iy : Fin (2 * m))
    (i : Fin 2) : (fourBlockCell m hm (.omega1 ix iy)).hi i =
      ![((ix.1 : ℝ) + 1) / (4 * (m : ℝ)), ((iy.1 : ℝ) + 1) / (4 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega2_lo {m : ℕ} (hm : 0 < m) (ix iy : Fin m) (i : Fin 2) :
    (fourBlockCell m hm (.omega2 ix iy)).lo i =
      ![1 / 2 + (ix.1 : ℝ) / (2 * (m : ℝ)), (iy.1 : ℝ) / (2 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega2_hi {m : ℕ} (hm : 0 < m) (ix iy : Fin m) (i : Fin 2) :
    (fourBlockCell m hm (.omega2 ix iy)).hi i =
      ![1 / 2 + ((ix.1 : ℝ) + 1) / (2 * (m : ℝ)), ((iy.1 : ℝ) + 1) / (2 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega3_lo {m : ℕ} (hm : 0 < m) (ix iy : Fin m) (i : Fin 2) :
    (fourBlockCell m hm (.omega3 ix iy)).lo i =
      ![(ix.1 : ℝ) / (2 * (m : ℝ)), 1 / 2 + (iy.1 : ℝ) / (2 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega3_hi {m : ℕ} (hm : 0 < m) (ix iy : Fin m) (i : Fin 2) :
    (fourBlockCell m hm (.omega3 ix iy)).hi i =
      ![((ix.1 : ℝ) + 1) / (2 * (m : ℝ)), 1 / 2 + ((iy.1 : ℝ) + 1) / (2 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega4_lo {m : ℕ} (hm : 0 < m) (ix iy : Fin (2 * m))
    (i : Fin 2) : (fourBlockCell m hm (.omega4 ix iy)).lo i =
      ![1 / 2 + (ix.1 : ℝ) / (4 * (m : ℝ)), 1 / 2 + (iy.1 : ℝ) / (4 * (m : ℝ))] i := by rfl
@[simp, grind =] theorem fourBlockCell_omega4_hi {m : ℕ} (hm : 0 < m) (ix iy : Fin (2 * m))
    (i : Fin 2) : (fourBlockCell m hm (.omega4 ix iy)).hi i =
      ![1 / 2 + ((ix.1 : ℝ) + 1) / (4 * (m : ℝ)),
        1 / 2 + ((iy.1 : ℝ) + 1) / (4 * (m : ℝ))] i := by rfl

/-- Coordinate side lengths of `fourBlockCell m hm T`: `1 / (4m)` on `Ω₁, Ω₄` and `1 / (2m)` on
`Ω₂, Ω₃`. -/
@[simp, grind =] theorem fourBlockCell_side {m : ℕ} (hm : 0 < m) (T : FourBlockElem m) (i : Fin 2) :
    (fourBlockCell m hm T).side i =
      match T with
      | .omega1 _ _ | .omega4 _ _ => 1 / (4 * (m : ℝ))
      | .omega2 _ _ | .omega3 _ _ => 1 / (2 * (m : ℝ)) := by
  rw [RectCell.side_def]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> cases T <;>
    simp only [fourBlockCell_omega1_lo, fourBlockCell_omega1_hi, fourBlockCell_omega2_lo,
      fourBlockCell_omega2_hi, fourBlockCell_omega3_lo, fourBlockCell_omega3_hi,
      fourBlockCell_omega4_lo, fourBlockCell_omega4_hi, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- Element mesh size `h_T` of `fourBlockCell m hm T`: `1 / (4m)` on `Ω₁, Ω₄` and `1 / (2m)` on
`Ω₂, Ω₃`. -/
@[simp, grind =] theorem fourBlockCell_meshSize {m : ℕ} (hm : 0 < m) (T : FourBlockElem m) :
    (fourBlockCell m hm T).meshSize =
      match T with
      | .omega1 _ _ | .omega4 _ _ => 1 / (4 * (m : ℝ))
      | .omega2 _ _ | .omega3 _ _ => 1 / (2 * (m : ℝ)) := by
  have hside (i : Fin 2) : (fourBlockCell m hm T).hi i - (fourBlockCell m hm T).lo i =
      match T with
      | .omega1 _ _ | .omega4 _ _ => 1 / (4 * (m : ℝ))
      | .omega2 _ _ | .omega3 _ _ => 1 / (2 * (m : ℝ)) := by
    rw [← RectCell.side_def, fourBlockCell_side]
  rw [RectCell.meshSize_def, boxMeshSize_def]
  split_ifs with hne
  · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hside i).le)
      ((hside 0).symm.le.trans (Finset.le_sup'
        (fun i : Fin 2 ↦ (fourBlockCell m hm T).hi i - (fourBlockCell m hm T).lo i)
        (Finset.mem_univ 0)))
  · exact absurd ⟨0, Finset.mem_univ 0⟩ hne

/-- Lebesgue measure `|T|` of `fourBlockCell m hm T`: `(1 / (4m))^2` on `Ω₁, Ω₄` and
`(1 / (2m))^2` on `Ω₂, Ω₃`. -/
@[simp, grind =] theorem fourBlockCell_measure {m : ℕ} (hm : 0 < m) (T : FourBlockElem m) :
    (fourBlockCell m hm T).measure =
      match T with
      | .omega1 _ _ | .omega4 _ _ => (1 / (4 * (m : ℝ))) ^ 2
      | .omega2 _ _ | .omega3 _ _ => (1 / (2 * (m : ℝ))) ^ 2 := by
  rw [RectCell.measure_def, Fin.prod_univ_two, fourBlockCell_side, fourBlockCell_side]
  cases T <;> ring

private lemma interval_bounds {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 * ((k : ℝ) + 1) ≤ d) :
    0 ≤ (k : ℝ) / d ∧ ((k : ℝ) + 1) / d ≤ 1 / 2 :=
  ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_div_iff₀ hd two_pos).mpr (by linarith)⟩

/-- Every cell of `fourBlockCell m hm` has coordinate bounds inside `[0, 1]`. -/
theorem fourBlockCell_bounds {m : ℕ} (hm : 0 < m) (T : FourBlockElem m) (i : Fin 2) :
    0 ≤ (fourBlockCell m hm T).lo i ∧ (fourBlockCell m hm T).hi i ≤ 1 := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfine (idx : Fin (2 * m)) :
      0 ≤ (idx.1 : ℝ) / (4 * (m : ℝ)) ∧ ((idx.1 : ℝ) + 1) / (4 * (m : ℝ)) ≤ 1 / 2 :=
    interval_bounds (by positivity) (by exact_mod_cast (by omega : 2 * (idx.1 + 1) ≤ 4 * m))
  have hcoarse (idx : Fin m) :
      0 ≤ (idx.1 : ℝ) / (2 * (m : ℝ)) ∧ ((idx.1 : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 / 2 :=
    interval_bounds (by positivity) (by exact_mod_cast (by omega : 2 * (idx.1 + 1) ≤ 2 * m))
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases T with ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ <;>
    simp only [fourBlockCell_omega1_lo, fourBlockCell_omega1_hi, fourBlockCell_omega2_lo,
      fourBlockCell_omega2_hi, fourBlockCell_omega3_lo, fourBlockCell_omega3_hi,
      fourBlockCell_omega4_lo, fourBlockCell_omega4_hi, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · obtain ⟨h1, h2⟩ := hfine ix; exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := hcoarse ix; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hcoarse ix; exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := hfine ix; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hfine iy; exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := hcoarse iy; exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := hcoarse iy; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hfine iy; exact ⟨by linarith, by linarith⟩

/-- Every open cell of `fourBlockCell m hm` lies inside `unitSquare`. -/
theorem fourBlockCell_subset_unitSquare {m : ℕ} (hm : 0 < m) (T : FourBlockElem m) :
    (fourBlockCell m hm T).openSet ≤ unitSquare := by
  intro x hx; rw [mem_unitSquare_iff]; intro i
  have hxi := ((fourBlockCell m hm T).mem_openSet_iff.mp hx) i
  have hb := fourBlockCell_bounds hm T i
  exact ⟨hb.1.trans_lt hxi.1, hxi.2.trans_le hb.2⟩

private lemma nat_eq_of_grid_mem {c d : ℝ} (t : ℝ) (hd : 0 < d) {k₁ k₂ : ℕ}
    (h1lo : c + (k₁ : ℝ) / d < t) (h1hi : t < c + ((k₁ : ℝ) + 1) / d)
    (h2lo : c + (k₂ : ℝ) / d < t) (h2hi : t < c + ((k₂ : ℝ) + 1) / d) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    have hle : ((k₁ : ℝ) + 1) / d ≤ (k₂ : ℝ) / d := div_le_div_of_nonneg_right hk hd.le
    linarith
  · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    have hle : ((k₂ : ℝ) + 1) / d ≤ (k₁ : ℝ) / d := div_le_div_of_nonneg_right hk hd.le
    linarith

private lemma eq_of_same_grid_box {cx cy d : ℝ} (hd : 0 < d) {x : EuclideanSpace ℝ (Fin 2)}
    {ix₁ iy₁ ix₂ iy₂ : ℕ}
    (h10 : cx + (ix₁ : ℝ) / d < x 0 ∧ x 0 < cx + ((ix₁ : ℝ) + 1) / d)
    (h11 : cy + (iy₁ : ℝ) / d < x 1 ∧ x 1 < cy + ((iy₁ : ℝ) + 1) / d)
    (h20 : cx + (ix₂ : ℝ) / d < x 0 ∧ x 0 < cx + ((ix₂ : ℝ) + 1) / d)
    (h21 : cy + (iy₂ : ℝ) / d < x 1 ∧ x 1 < cy + ((iy₂ : ℝ) + 1) / d) :
    ix₁ = ix₂ ∧ iy₁ = iy₂ :=
  ⟨nat_eq_of_grid_mem (x 0) hd h10.1 h10.2 h20.1 h20.2,
   nat_eq_of_grid_mem (x 1) hd h11.1 h11.2 h21.1 h21.2⟩

private lemma mem_quadrant_of_mem_openSet {m : ℕ} (hm : 0 < m) {T : FourBlockElem m}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (fourBlockCell m hm T).openSet) :
    match T with
    | .omega1 _ _ => x 0 < 1 / 2 ∧ x 1 < 1 / 2
    | .omega2 _ _ => 1 / 2 < x 0 ∧ x 1 < 1 / 2
    | .omega3 _ _ => x 0 < 1 / 2 ∧ 1 / 2 < x 1
    | .omega4 _ _ => 1 / 2 < x 0 ∧ 1 / 2 < x 1 := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfine (idx : Fin (2 * m)) :
      0 ≤ (idx.1 : ℝ) / (4 * (m : ℝ)) ∧ ((idx.1 : ℝ) + 1) / (4 * (m : ℝ)) ≤ 1 / 2 :=
    interval_bounds (by positivity) (by exact_mod_cast (by omega : 2 * (idx.1 + 1) ≤ 4 * m))
  have hcoarse (idx : Fin m) :
      0 ≤ (idx.1 : ℝ) / (2 * (m : ℝ)) ∧ ((idx.1 : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 / 2 :=
    interval_bounds (by positivity) (by exact_mod_cast (by omega : 2 * (idx.1 + 1) ≤ 2 * m))
  have hx0 := ((fourBlockCell m hm T).mem_openSet_iff.mp hx) 0
  have hx1 := ((fourBlockCell m hm T).mem_openSet_iff.mp hx) 1
  rcases T with ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ <;>
    simp only [fourBlockCell_omega1_lo, fourBlockCell_omega1_hi, fourBlockCell_omega2_lo,
      fourBlockCell_omega2_hi, fourBlockCell_omega3_lo, fourBlockCell_omega3_hi,
      fourBlockCell_omega4_lo, fourBlockCell_omega4_hi, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx0 hx1
  · exact ⟨hx0.2.trans_le (hfine ix).2, hx1.2.trans_le (hfine iy).2⟩
  · exact ⟨by linarith [(hcoarse ix).1, hx0.1], hx1.2.trans_le (hcoarse iy).2⟩
  · exact ⟨hx0.2.trans_le (hcoarse ix).2, by linarith [(hcoarse iy).1, hx1.1]⟩
  · exact ⟨by linarith [(hfine ix).1, hx0.1], by linarith [(hfine iy).1, hx1.1]⟩

/-- Distinct elements of `FourBlockElem m` have disjoint open cells. -/
theorem fourBlockCell_pairwise_disjoint {m : ℕ} (hm : 0 < m) :
    Pairwise fun T₁ T₂ : FourBlockElem m ↦
      Disjoint ((fourBlockCell m hm T₁).openSet : Set (EuclideanSpace ℝ (Fin 2)))
        ((fourBlockCell m hm T₂).openSet : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  intro T₁ T₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hq₁ := mem_quadrant_of_mem_openSet hm hx₁; have hq₂ := mem_quadrant_of_mem_openSet hm hx₂
  have h10 := ((fourBlockCell m hm T₁).mem_openSet_iff.mp hx₁) 0
  have h11 := ((fourBlockCell m hm T₁).mem_openSet_iff.mp hx₁) 1
  have h20 := ((fourBlockCell m hm T₂).mem_openSet_iff.mp hx₂) 0
  have h21 := ((fourBlockCell m hm T₂).mem_openSet_iff.mp hx₂) 1
  rcases T₁ with ⟨ix₁, iy₁⟩ | ⟨ix₁, iy₁⟩ | ⟨ix₁, iy₁⟩ | ⟨ix₁, iy₁⟩ <;>
    rcases T₂ with ⟨ix₂, iy₂⟩ | ⟨ix₂, iy₂⟩ | ⟨ix₂, iy₂⟩ | ⟨ix₂, iy₂⟩ <;>
    try (exfalso; linarith [hq₁.1, hq₂.1, hq₁.2, hq₂.2])
  · obtain ⟨hix, hiy⟩ := eq_of_same_grid_box (cx := 0) (cy := 0) (d := 4 * (m : ℝ)) (by positivity)
      (by simpa using h10) (by simpa using h11) (by simpa using h20) (by simpa using h21)
    exact hne (by cases Fin.ext hix; cases Fin.ext hiy; rfl)
  · obtain ⟨hix, hiy⟩ := eq_of_same_grid_box (cx := 1 / 2) (cy := 0) (d := 2 * (m : ℝ))
      (by positivity) (by simpa using h10) (by simpa using h11) (by simpa using h20)
      (by simpa using h21)
    exact hne (by cases Fin.ext hix; cases Fin.ext hiy; rfl)
  · obtain ⟨hix, hiy⟩ := eq_of_same_grid_box (cx := 0) (cy := 1 / 2) (d := 2 * (m : ℝ))
      (by positivity) (by simpa using h10) (by simpa using h11) (by simpa using h20)
      (by simpa using h21)
    exact hne (by cases Fin.ext hix; cases Fin.ext hiy; rfl)
  · obtain ⟨hix, hiy⟩ := eq_of_same_grid_box (cx := 1 / 2) (cy := 1 / 2) (d := 4 * (m : ℝ))
      (by positivity) (by simpa using h10) (by simpa using h11) (by simpa using h20)
      (by simpa using h21)
    exact hne (by cases Fin.ext hix; cases Fin.ext hiy; rfl)

/-- The Lebesgue measures of all cells in `fourBlockCell m hm` sum to `1`. -/
theorem fourBlockCell_sum_measure {m : ℕ} (hm : 0 < m) :
    ∑ T : FourBlockElem m, (fourBlockCell m hm T).measure = 1 := by
  rw [← (FourBlockElem.equivSum m).symm.sum_comp]
  simp only [Fintype.sum_sum_type, FourBlockElem.equivSum_symm_inl,
    FourBlockElem.equivSum_symm_inr_inl, FourBlockElem.equivSum_symm_inr_inr_inl,
    FourBlockElem.equivSum_symm_inr_inr_inr, fourBlockCell_measure, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]; field_simp [Nat.cast_ne_zero.mpr hm.ne']; ring

/-- The open cells of `fourBlockCell m hm` cover `unitSquare` up to Lebesgue measure zero. -/
theorem fourBlockCell_cover_ae {m : ℕ} (hm : 0 < m) :
    volume ((unitSquare : Set (EuclideanSpace ℝ (Fin 2))) \
      ⋃ T : FourBlockElem m,
        ((fourBlockCell m hm T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  have hmeas : MeasurableSet (⋃ T : FourBlockElem m,
      ((fourBlockCell m hm T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MeasurableSet.iUnion fun T ↦ (fourBlockCell m hm T).openSet.isOpen.measurableSet
  have hvol : volume (⋃ T : FourBlockElem m,
      ((fourBlockCell m hm T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
    rw [measure_iUnion (fourBlockCell_pairwise_disjoint hm)
      (fun T ↦ (fourBlockCell m hm T).openSet.isOpen.measurableSet), tsum_fintype]
    simp_rw [RectCell.volume_openSet]
    rw [← ENNReal.ofReal_sum_of_nonneg fun T _ ↦ (fourBlockCell m hm T).measure_pos.le,
      fourBlockCell_sum_measure hm, ENNReal.ofReal_one]
  have hunit : (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp [mem_unitSquare_iff, Fin.forall_fin_two]
  rw [measure_sdiff (Set.iUnion_subset fun T ↦
      SetLike.coe_subset_coe.mpr (fourBlockCell_subset_unitSquare hm T)) hmeas.nullMeasurableSet
      (by rw [hvol]; exact ENNReal.one_ne_top),
    hunit, volume_openBox_of_le (show ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ (1 : Fin 2 → ℝ) i from
      fun _ ↦ zero_le_one), hvol]
  simp

/-! ### 3. Non-Matching Sub-Face Partitions and Opposing-Subface Pairing -/

/-- Boolean flag selecting the coarse-cell faces of `FourBlockElem m` touching `{x = 1/2}` or
`{y = 1/2}`: `(0, false)` on `omega2` when `ix = 0`, `(1, true)` on `omega2` when `iy + 1 = m`,
`(0, true)` on `omega3` when `ix + 1 = m`, and `(1, false)` on `omega3` when `iy = 0`. -/
@[expose] def isRefinedFace (m : ℕ) (T : FourBlockElem m) (i : Fin 2) (s : Bool) : Bool :=
  match T, i.1, s with
  | .omega2 ix _, 0, false => decide (ix.1 = 0)
  | .omega2 _ iy, 1, true => decide (iy.1 + 1 = m)
  | .omega3 ix _, 0, true => decide (ix.1 + 1 = m)
  | .omega3 _ iy, 1, false => decide (iy.1 = 0)
  | _, _, _ => false

@[simp, grind =] theorem isRefinedFace_omega1 {m : ℕ} (ix iy : Fin (2 * m)) (i : Fin 2)
    (s : Bool) : isRefinedFace m (.omega1 ix iy) i s = false := by rfl
@[simp, grind =] theorem isRefinedFace_omega4 {m : ℕ} (ix iy : Fin (2 * m)) (i : Fin 2)
    (s : Bool) : isRefinedFace m (.omega4 ix iy) i s = false := by rfl
@[simp, grind =] theorem isRefinedFace_omega2 {m : ℕ} (ix iy : Fin m) (i : Fin 2) (s : Bool) :
    isRefinedFace m (.omega2 ix iy) i s =
      ((i = 0 ∧ !s ∧ ix.1 = 0) || (i = 1 ∧ s ∧ iy.1 + 1 = m)) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> cases s <;> simp [isRefinedFace]
@[simp, grind =] theorem isRefinedFace_omega3 {m : ℕ} (ix iy : Fin m) (i : Fin 2) (s : Bool) :
    isRefinedFace m (.omega3 ix iy) i s =
      ((i = 0 ∧ s ∧ ix.1 + 1 = m) || (i = 1 ∧ !s ∧ iy.1 = 0)) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> cases s <;> simp [isRefinedFace]

/-- Sub-face index type associated with a refinement boolean (`Fin 2` when refined, `Unit` when
unrefined). -/
def BoolSubFaceIdx : Bool → Type | true => Fin 2 | false => Unit

/-- `Fintype` instance on `BoolSubFaceIdx b`. -/
instance instFintypeBoolSubFaceIdx : (b : Bool) → Fintype (BoolSubFaceIdx b)
  | true => inferInstanceAs (Fintype (Fin 2)) | false => inferInstanceAs (Fintype Unit)

/-- `DecidableEq` instance on `BoolSubFaceIdx b`. -/
instance instDecidableEqBoolSubFaceIdx : (b : Bool) → DecidableEq (BoolSubFaceIdx b)
  | true => inferInstanceAs (DecidableEq (Fin 2)) | false => inferInstanceAs (DecidableEq Unit)

@[simp] theorem one_lt_card_boolSubFaceIdx_iff (b : Bool) :
    1 < Fintype.card (BoolSubFaceIdx b) ↔ b = true := by cases b <;> decide

/-- Sub-face index type on face `(i, s)` of element `T : FourBlockElem m`. -/
abbrev FourBlockFaceIdx (m : ℕ) (T : FourBlockElem m) (i : Fin 2) (s : Bool) : Type :=
  BoolSubFaceIdx (isRefinedFace m T i s)

/-- Canonical sub-face index injection on a refined (`b = true`) face. -/
def BoolSubFaceIdx.ofTrue : {b : Bool} → b = true → Fin 2 → BoolSubFaceIdx b | true, _, r => r
/-- Canonical sub-face index on an unrefined (`b = false`) face. -/
def BoolSubFaceIdx.ofFalse : {b : Bool} → b = false → BoolSubFaceIdx b | false, _ => ()
/-- Extract the `Fin 2` index from a refined (`b = true`) sub-face index. -/
def BoolSubFaceIdx.toFin2 : {b : Bool} → b = true → BoolSubFaceIdx b → Fin 2 | true, _, k => k

private def faceUniform1D (C : RectCell 1) (i : Fin 2) (r : ℕ) (hr : 0 < r) :
    BoxPartition 1 (C.faceLo i) (C.faceHi i) (Fin r) where
  sub := (BoxPartition.uniform1D (C.face_lt i 0) r hr).sub
  lo_ge k j := by rw [Subsingleton.elim j 0]; exact (BoxPartition.uniform1D _ r hr).lo_ge k 0
  hi_le k j := by rw [Subsingleton.elim j 0]; exact (BoxPartition.uniform1D _ r hr).hi_le k 0
  pairwise_disjoint := (BoxPartition.uniform1D (C.face_lt i 0) r hr).pairwise_disjoint
  sum_measure := by simp [(BoxPartition.uniform1D (C.face_lt i 0) r hr).sum_measure]

private def boolFacePart (C : RectCell 1) (i : Fin 2) :
    (b : Bool) → BoxPartition 1 (C.faceLo i) (C.faceHi i) (BoolSubFaceIdx b)
  | true => faceUniform1D C i 2 (by decide)
  | false => BoxPartition.trivial (C.face_lt i)

/-- Sub-face partition on face `(i, s)` of element `T : FourBlockElem m`: `BoxPartition.uniform1D`
with 2 sub-faces on coarse interface faces, and `BoxPartition.trivial` on all other faces. -/
def fourBlockFacePart (m : ℕ) (hm : 0 < m) (T : FourBlockElem m) (i : Fin 2) (s : Bool) :
    BoxPartition 1 ((fourBlockCell m hm T).faceLo i) ((fourBlockCell m hm T).faceHi i)
      (FourBlockFaceIdx m T i s) :=
  boolFacePart (fourBlockCell m hm T) i (isRefinedFace m T i s)

private lemma boolFacePart_sub_of_false (C : RectCell 1) (i : Fin 2) {b : Bool} (hb : b = false)
    (k : BoolSubFaceIdx b) :
    (boolFacePart C i b).sub k = ⟨C.faceLo i, C.faceHi i, C.face_lt i⟩ := by
  subst hb; exact BoxPartition.trivial_sub (C.face_lt i) k

private lemma boolFacePart_sub_of_true (C : RectCell 1) (i : Fin 2) {b : Bool} (hb : b = true)
    (r : Fin 2) : (boolFacePart C i b).sub (BoolSubFaceIdx.ofTrue hb r) =
      (BoxPartition.uniform1D (C.face_lt i 0) 2 (by decide)).sub r := by
  subst hb; rfl

/-- Evaluation of `fourBlockFacePart` on unrefined faces (`isRefinedFace = false`). -/
theorem fourBlockFacePart_sub_of_false {m : ℕ} (hm : 0 < m) {T : FourBlockElem m}
    {i : Fin 2} {s : Bool} (hb : isRefinedFace m T i s = false)
    (k : FourBlockFaceIdx m T i s) : (fourBlockFacePart m hm T i s).sub k =
      ⟨(fourBlockCell m hm T).faceLo i, (fourBlockCell m hm T).faceHi i,
        (fourBlockCell m hm T).face_lt i⟩ :=
  boolFacePart_sub_of_false (fourBlockCell m hm T) i hb k

/-- Evaluation of `fourBlockFacePart` on refined coarse interface faces (`isRefinedFace = true`)
in terms of `BoxPartition.uniform1D`. -/
theorem fourBlockFacePart_sub_of_true {m : ℕ} (hm : 0 < m) {T : FourBlockElem m}
    {i : Fin 2} {s : Bool} (hb : isRefinedFace m T i s = true) (r : Fin 2) :
    (fourBlockFacePart m hm T i s).sub (BoolSubFaceIdx.ofTrue hb r) =
      (BoxPartition.uniform1D ((fourBlockCell m hm T).face_lt i 0) 2 (by decide)).sub r :=
  boolFacePart_sub_of_true (fourBlockCell m hm T) i hb r

private lemma openSubBox1_ext {B₁ B₂ : OpenSubBox 1}
    (hlo : B₁.lo 0 = B₂.lo 0) (hhi : B₁.hi 0 = B₂.hi 0) : B₁ = B₂ := by
  ext j <;> rw [Subsingleton.elim j 0]; exacts [hlo, hhi]

private lemma unrefined_sub_eq {m : ℕ} (hm : 0 < m) {T₁ T₂ : FourBlockElem m}
    {i : Fin 2} {s₁ s₂ : Bool} {k₁ : FourBlockFaceIdx m T₁ i s₁}
    {k₂ : FourBlockFaceIdx m T₂ i s₂}
    (hb₁ : isRefinedFace m T₁ i s₁ = false) (hb₂ : isRefinedFace m T₂ i s₂ = false)
    (hlo : (fourBlockCell m hm T₁).lo (i.succAbove 0) =
      (fourBlockCell m hm T₂).lo (i.succAbove 0))
    (hhi : (fourBlockCell m hm T₁).hi (i.succAbove 0) =
      (fourBlockCell m hm T₂).hi (i.succAbove 0)) :
    (fourBlockFacePart m hm T₁ i s₁).sub k₁ = (fourBlockFacePart m hm T₂ i s₂).sub k₂ := by
  rw [fourBlockFacePart_sub_of_false hm hb₁, fourBlockFacePart_sub_of_false hm hb₂]
  exact openSubBox1_ext (by simpa [RectCell.faceLo_apply] using hlo)
    (by simpa [RectCell.faceHi_apply] using hhi)

private lemma pos_of_div_ne_zero {idx : ℕ} {d : ℝ} (h : (idx : ℝ) / d ≠ 0) : 0 < idx :=
  Nat.pos_of_ne_zero fun h0 ↦ h (by simp [h0])

private lemma sub_one_add_one_cast {k : ℕ} (hk : 0 < k) : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
  exact_mod_cast (by omega : (k - 1) + 1 = k)

private lemma lt_of_half_add_div_ne_one {n : ℕ} (hn : 0 < n) {idx : Fin n}
    (h : 1 / 2 + ((idx.1 : ℝ) + 1) / (2 * (n : ℝ)) ≠ 1) : idx.1 + 1 < n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_contra hge
  have hcast : (idx.1 : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : idx.1 + 1 = n)
  apply h; rw [hcast]; field_simp [hn']; ring

private lemma ofTrue_toFin2 : ∀ {b : Bool} (hb : b = true) (k : BoolSubFaceIdx b),
    BoolSubFaceIdx.ofTrue hb (BoolSubFaceIdx.toFin2 hb k) = k | true, _, _ => rfl

private lemma coarse_sub_eq_fine_sub {m : ℕ} (hm : 0 < m) {T_c T_f : FourBlockElem m}
    {i : Fin 2} {s_c s_f : Bool} {k_f : FourBlockFaceIdx m T_f i s_f}
    (hb_c : isRefinedFace m T_c i s_c = true) (hb_f : isRefinedFace m T_f i s_f = false)
    (c : ℝ) (j idx : ℕ) (r : Fin 2) (hidx : idx = 2 * j + r.1)
    (hlo_c : (fourBlockCell m hm T_c).lo (i.succAbove 0) = c + (j : ℝ) / (2 * (m : ℝ)))
    (hhi_c : (fourBlockCell m hm T_c).hi (i.succAbove 0) = c + ((j : ℝ) + 1) / (2 * (m : ℝ)))
    (hlo_f : (fourBlockCell m hm T_f).lo (i.succAbove 0) = c + (idx : ℝ) / (4 * (m : ℝ)))
    (hhi_f : (fourBlockCell m hm T_f).hi (i.succAbove 0) = c + ((idx : ℝ) + 1) / (4 * (m : ℝ))) :
    (fourBlockFacePart m hm T_c i s_c).sub (BoolSubFaceIdx.ofTrue hb_c r) =
      (fourBlockFacePart m hm T_f i s_f).sub k_f := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcast : (idx : ℝ) = 2 * (j : ℝ) + (r.1 : ℝ) := by exact_mod_cast hidx
  rw [fourBlockFacePart_sub_of_true hm hb_c r, fourBlockFacePart_sub_of_false hm hb_f k_f]
  refine openSubBox1_ext ?_ ?_
  · dsimp only
    simp only [BoxPartition.uniform1D_sub_lo, RectCell.faceLo_apply, RectCell.faceHi_apply,
      hlo_c, hhi_c, hlo_f, hcast]
    field_simp [hm']; ring
  · dsimp only
    simp only [BoxPartition.uniform1D_sub_hi, RectCell.faceLo_apply, RectCell.faceHi_apply,
      hlo_c, hhi_c, hhi_f, hcast]
    push_cast; field_simp [hm']; ring

private lemma unrefined_opposing {m : ℕ} (hm : 0 < m)
    {T T' : FourBlockElem m} {i : Fin 2} {s : Bool} (k : FourBlockFaceIdx m T i s)
    (hb : isRefinedFace m T i s = false) (hb' : isRefinedFace m T' i (!s) = false)
    (hcoord : (if !s then (fourBlockCell m hm T').hi i else (fourBlockCell m hm T').lo i) =
      (if s then (fourBlockCell m hm T).hi i else (fourBlockCell m hm T).lo i))
    (hlo : (fourBlockCell m hm T).lo (i.succAbove 0) =
      (fourBlockCell m hm T').lo (i.succAbove 0) := by simp)
    (hhi : (fourBlockCell m hm T).hi (i.succAbove 0) =
      (fourBlockCell m hm T').hi (i.succAbove 0) := by simp) :
    ∃ (T'' : FourBlockElem m) (k' : FourBlockFaceIdx m T'' i (!s)),
      (if !s then (fourBlockCell m hm T'').hi i else (fourBlockCell m hm T'').lo i) =
        (if s then (fourBlockCell m hm T).hi i else (fourBlockCell m hm T).lo i) ∧
      (fourBlockFacePart m hm T'' i (!s)).sub k' = (fourBlockFacePart m hm T i s).sub k :=
  ⟨T', BoolSubFaceIdx.ofFalse hb', hcoord, unrefined_sub_eq hm hb' hb hlo.symm hhi.symm⟩

private lemma fine_to_coarse_opposing {m : ℕ} (hm : 0 < m)
    {T_f T_c : FourBlockElem m} {i : Fin 2} {s_f : Bool} {k : FourBlockFaceIdx m T_f i s_f}
    (hb_c : isRefinedFace m T_c i (!s_f) = true) (hb_f : isRefinedFace m T_f i s_f = false)
    (c : ℝ) (idx : Fin (2 * m))
    (hcoord : (if !s_f then (fourBlockCell m hm T_c).hi i else (fourBlockCell m hm T_c).lo i) =
      (if s_f then (fourBlockCell m hm T_f).hi i else (fourBlockCell m hm T_f).lo i))
    (hlo_c : (fourBlockCell m hm T_c).lo (i.succAbove 0) =
      c + ((idx.1 / 2 : ℕ) : ℝ) / (2 * (m : ℝ)))
    (hhi_c : (fourBlockCell m hm T_c).hi (i.succAbove 0) =
      c + (((idx.1 / 2 : ℕ) : ℝ) + 1) / (2 * (m : ℝ)))
    (hlo_f : (fourBlockCell m hm T_f).lo (i.succAbove 0) =
      c + (idx.1 : ℝ) / (4 * (m : ℝ)) := by simp)
    (hhi_f : (fourBlockCell m hm T_f).hi (i.succAbove 0) =
      c + ((idx.1 : ℝ) + 1) / (4 * (m : ℝ)) := by simp) :
    ∃ (T' : FourBlockElem m) (k' : FourBlockFaceIdx m T' i (!s_f)),
      (if !s_f then (fourBlockCell m hm T').hi i else (fourBlockCell m hm T').lo i) =
        (if s_f then (fourBlockCell m hm T_f).hi i else (fourBlockCell m hm T_f).lo i) ∧
      (fourBlockFacePart m hm T' i (!s_f)).sub k' = (fourBlockFacePart m hm T_f i s_f).sub k :=
  ⟨T_c, BoolSubFaceIdx.ofTrue hb_c ⟨idx.1 % 2, Nat.mod_lt _ (by decide)⟩, hcoord,
    coarse_sub_eq_fine_sub hm hb_c hb_f c (idx.1 / 2) idx.1
      ⟨idx.1 % 2, Nat.mod_lt _ (by decide)⟩ (Nat.div_add_mod idx.1 2).symm
      hlo_c hhi_c hlo_f hhi_f⟩

private lemma coarse_to_fine_opposing {m : ℕ} (hm : 0 < m)
    {T_c : FourBlockElem m} {i : Fin 2} {s_c : Bool} {k : FourBlockFaceIdx m T_c i s_c}
    (hb_c : isRefinedFace m T_c i s_c = true) (c : ℝ) (j : Fin m)
    (T_f : Fin 2 → FourBlockElem m)
    (hb_f : ∀ r, isRefinedFace m (T_f r) i (!s_c) = false := by simp)
    (hcoord : ∀ r,
      (if !s_c then (fourBlockCell m hm (T_f r)).hi i else (fourBlockCell m hm (T_f r)).lo i) =
        (if s_c then (fourBlockCell m hm T_c).hi i else (fourBlockCell m hm T_c).lo i))
    (hlo_c : (fourBlockCell m hm T_c).lo (i.succAbove 0) = c + (j.1 : ℝ) / (2 * (m : ℝ)) := by simp)
    (hhi_c : (fourBlockCell m hm T_c).hi (i.succAbove 0) =
      c + ((j.1 : ℝ) + 1) / (2 * (m : ℝ)) := by simp)
    (hlo_f : ∀ r, (fourBlockCell m hm (T_f r)).lo (i.succAbove 0) =
      c + ((2 * j.1 + r.1 : ℕ) : ℝ) / (4 * (m : ℝ)) := by simp)
    (hhi_f : ∀ r, (fourBlockCell m hm (T_f r)).hi (i.succAbove 0) =
      c + (((2 * j.1 + r.1 : ℕ) : ℝ) + 1) / (4 * (m : ℝ)) := by simp) :
    ∃ (T' : FourBlockElem m) (k' : FourBlockFaceIdx m T' i (!s_c)),
      (if !s_c then (fourBlockCell m hm T').hi i else (fourBlockCell m hm T').lo i) =
        (if s_c then (fourBlockCell m hm T_c).hi i else (fourBlockCell m hm T_c).lo i) ∧
      (fourBlockFacePart m hm T' i (!s_c)).sub k' = (fourBlockFacePart m hm T_c i s_c).sub k := by
  let r : Fin 2 := BoolSubFaceIdx.toFin2 hb_c k
  refine ⟨T_f r, BoolSubFaceIdx.ofFalse (hb_f r), hcoord r, ?_⟩
  rw [← ofTrue_toFin2 hb_c k]
  exact (coarse_sub_eq_fine_sub hm hb_c (hb_f r) c j.1 (2 * j.1 + r.1) r rfl
    hlo_c hhi_c (hlo_f r) (hhi_f r)).symm

private def halfFin {m : ℕ} (k : Fin (2 * m)) : Fin m := ⟨k.1 / 2, by have := k.2; omega⟩
private def doubleAddFin {m : ℕ} (j : Fin m) (r : Fin 2) : Fin (2 * m) :=
  ⟨2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩

/-- Interior opposing sub-face pairing for `fourBlockCell m hm`: every sub-face `(T, i, s, k)`
whose hyperplane coordinate lies strictly between `0` and `1` matches an opposing sub-face
`(T', i, !s, k')` on some cell `T'`. -/
theorem fourBlockCell_exists_opposing_subface {m : ℕ} (hm : 0 < m)
    (T : FourBlockElem m) (i : Fin 2) (s : Bool) (k : FourBlockFaceIdx m T i s)
    (h0 : (if s then (fourBlockCell m hm T).hi i else (fourBlockCell m hm T).lo i) ≠ 0)
    (h1 : (if s then (fourBlockCell m hm T).hi i else (fourBlockCell m hm T).lo i) ≠ 1) :
    ∃ (T' : FourBlockElem m) (k' : FourBlockFaceIdx m T' i (!s)),
      (if !s then (fourBlockCell m hm T').hi i else (fourBlockCell m hm T').lo i) =
        (if s then (fourBlockCell m hm T).hi i else (fourBlockCell m hm T).lo i) ∧
      (fourBlockFacePart m hm T' i (!s)).sub k' = (fourBlockFacePart m hm T i s).sub k := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm2 : 0 < 2 * m := by omega
  have hfine1 (idx : Fin (2 * m)) (h : 1 / 2 + ((idx.1 : ℝ) + 1) / (4 * (m : ℝ)) ≠ 1) :
      idx.1 + 1 < 2 * m :=
    lt_of_half_add_div_ne_one hm2 (by convert h using 2; push_cast; ring)
  revert k h0 h1
  rcases T with ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ <;>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> cases s <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    intro k h0 h1
  · simp only [fourBlockCell_omega1_lo, Matrix.cons_val_zero] at h0
    exact unrefined_opposing hm (T' := .omega1 ⟨ix.1 - 1, by omega⟩ iy) k rfl rfl
      (by simp [sub_one_add_one_cast (pos_of_div_ne_zero h0)])
  · by_cases hlt : ix.1 + 1 < 2 * m
    · exact unrefined_opposing hm (T' := .omega1 ⟨ix.1 + 1, hlt⟩ iy) k rfl rfl (by simp)
    · have hcast : (ix.1 : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast (by omega : ix.1 + 1 = 2 * m)
      exact fine_to_coarse_opposing hm (T_c := .omega2 ⟨0, hm⟩ (halfFin iy)) (by simp) rfl
        0 iy (by simp [hcast]; field_simp [hm']; ring) (by simp [halfFin]) (by simp [halfFin])
  · simp only [fourBlockCell_omega1_lo, Matrix.cons_val_one] at h0
    exact unrefined_opposing hm (T' := .omega1 ix ⟨iy.1 - 1, by omega⟩) k rfl rfl
      (by simp [sub_one_add_one_cast (pos_of_div_ne_zero h0)])
  · by_cases hlt : iy.1 + 1 < 2 * m
    · exact unrefined_opposing hm (T' := .omega1 ix ⟨iy.1 + 1, hlt⟩) k rfl rfl (by simp)
    · have hcast : (iy.1 : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast (by omega : iy.1 + 1 = 2 * m)
      exact fine_to_coarse_opposing hm (T_c := .omega3 (halfFin ix) ⟨0, hm⟩) (by simp) rfl
        0 ix (by simp [hcast]; field_simp [hm']; ring) (by simp [halfFin]) (by simp [halfFin])
  · by_cases hix0 : ix.1 = 0
    · exact coarse_to_fine_opposing hm (by simp [hix0]) 0 iy
        (fun r ↦ .omega1 ⟨2 * m - 1, by omega⟩ (doubleAddFin iy r))
        (hcoord := fun _ ↦ by simp [hix0, sub_one_add_one_cast hm2]; field_simp [hm']; ring)
        (hlo_f := fun _ ↦ by simp [doubleAddFin]) (hhi_f := fun _ ↦ by simp [doubleAddFin])
    · exact unrefined_opposing hm (T' := .omega2 ⟨ix.1 - 1, by omega⟩ iy) k (by simp [hix0])
        (by simp) (by simp [sub_one_add_one_cast (by omega : 0 < ix.1)])
  · simp only [fourBlockCell_omega2_hi, Matrix.cons_val_zero] at h1
    exact unrefined_opposing hm (T' := .omega2 ⟨ix.1 + 1, lt_of_half_add_div_ne_one hm h1⟩ iy)
      k (by simp) (by simp) (by simp)
  · simp only [fourBlockCell_omega2_lo, Matrix.cons_val_one] at h0
    have hpos := pos_of_div_ne_zero h0
    let iy' : Fin m := ⟨iy.1 - 1, by have hiy : iy.1 < m := iy.2; omega⟩
    exact unrefined_opposing hm (T' := .omega2 ix iy') k (by simp)
      (by dsimp [iy']; simp; have hiy : iy.1 < m := iy.2; omega)
      (by simp [iy', sub_one_add_one_cast hpos])
  · by_cases htop : iy.1 + 1 = m
    · have hcast : (iy.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast htop
      exact coarse_to_fine_opposing hm (by simp [htop]) (1 / 2) ix
        (fun r ↦ .omega4 (doubleAddFin ix r) ⟨0, hm2⟩)
        (hcoord := fun _ ↦ by simp [hcast]; field_simp [hm'])
        (hlo_f := fun _ ↦ by simp [doubleAddFin]) (hhi_f := fun _ ↦ by simp [doubleAddFin])
    · exact unrefined_opposing hm (T' := .omega2 ix ⟨iy.1 + 1, by omega⟩) k (by simp [htop])
        (by simp) (by simp)
  · simp only [fourBlockCell_omega3_lo, Matrix.cons_val_zero] at h0
    have hpos := pos_of_div_ne_zero h0
    let ix' : Fin m := ⟨ix.1 - 1, by have hix : ix.1 < m := ix.2; omega⟩
    exact unrefined_opposing hm (T' := .omega3 ix' iy) k (by simp)
      (by dsimp [ix']; simp; have hix : ix.1 < m := ix.2; omega)
      (by simp [ix', sub_one_add_one_cast hpos])
  · by_cases hright : ix.1 + 1 = m
    · have hcast : (ix.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hright
      exact coarse_to_fine_opposing hm (by simp [hright]) (1 / 2) iy
        (fun r ↦ .omega4 ⟨0, hm2⟩ (doubleAddFin iy r))
        (hcoord := fun _ ↦ by simp [hcast]; field_simp [hm'])
        (hlo_f := fun _ ↦ by simp [doubleAddFin]) (hhi_f := fun _ ↦ by simp [doubleAddFin])
    · exact unrefined_opposing hm (T' := .omega3 ⟨ix.1 + 1, by omega⟩ iy) k (by simp [hright])
        (by simp) (by simp)
  · by_cases hiy0 : iy.1 = 0
    · exact coarse_to_fine_opposing hm (by simp [hiy0]) 0 ix
        (fun r ↦ .omega1 (doubleAddFin ix r) ⟨2 * m - 1, by omega⟩)
        (hcoord := fun _ ↦ by simp [hiy0, sub_one_add_one_cast hm2]; field_simp [hm']; ring)
        (hlo_f := fun _ ↦ by simp [doubleAddFin]) (hhi_f := fun _ ↦ by simp [doubleAddFin])
    · exact unrefined_opposing hm (T' := .omega3 ix ⟨iy.1 - 1, by omega⟩) k (by simp [hiy0])
        (by simp) (by simp [sub_one_add_one_cast (by omega : 0 < iy.1)])
  · simp only [fourBlockCell_omega3_hi, Matrix.cons_val_one] at h1
    exact unrefined_opposing hm (T' := .omega3 ix ⟨iy.1 + 1, lt_of_half_add_div_ne_one hm h1⟩)
      k (by simp) (by simp) (by simp)
  · by_cases hix0 : ix.1 = 0
    · let ix' : Fin m := ⟨m - 1, by omega⟩
      exact fine_to_coarse_opposing hm (T_c := .omega3 ix' (halfFin iy))
        (by dsimp [ix']; simp; omega) rfl (1 / 2) iy
        (by simp [ix', hix0, sub_one_add_one_cast hm]; field_simp [hm'])
        (by simp [halfFin]) (by simp [halfFin])
    · exact unrefined_opposing hm (T' := .omega4 ⟨ix.1 - 1, by omega⟩ iy) k rfl rfl
        (by simp [sub_one_add_one_cast (by omega : 0 < ix.1)])
  · simp only [fourBlockCell_omega4_hi, Matrix.cons_val_zero] at h1
    exact unrefined_opposing hm (T' := .omega4 ⟨ix.1 + 1, hfine1 ix h1⟩ iy) k rfl rfl (by simp)
  · by_cases hiy0 : iy.1 = 0
    · let iy' : Fin m := ⟨m - 1, by omega⟩
      exact fine_to_coarse_opposing hm (T_c := .omega2 (halfFin ix) iy')
        (by dsimp [iy']; simp; omega) rfl (1 / 2) ix
        (by simp [iy', hiy0, sub_one_add_one_cast hm]; field_simp [hm'])
        (by simp [halfFin]) (by simp [halfFin])
    · exact unrefined_opposing hm (T' := .omega4 ix ⟨iy.1 - 1, by omega⟩) k rfl rfl
        (by simp [sub_one_add_one_cast (by omega : 0 < iy.1)])
  · simp only [fourBlockCell_omega4_hi, Matrix.cons_val_one] at h1
    exact unrefined_opposing hm (T' := .omega4 ix ⟨iy.1 + 1, hfine1 iy h1⟩) k rfl rfl (by simp)

private lemma eq_of_common_face_point {m : ℕ} (hm : 0 < m) {T₁ T₂ : FourBlockElem m} {i : Fin 2}
    (t : ℝ) {y : EuclideanSpace ℝ (Fin 1)}
    (ht₁ : (fourBlockCell m hm T₁).lo i < t ∧ t < (fourBlockCell m hm T₁).hi i)
    (ht₂ : (fourBlockCell m hm T₂).lo i < t ∧ t < (fourBlockCell m hm T₂).hi i)
    (hy₁ : y ∈ (fourBlockCell m hm T₁).faceSet i)
    (hy₂ : y ∈ (fourBlockCell m hm T₂).faceSet i) : T₁ = T₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (fourBlockCell_pairwise_disjoint hm hne)
    (((fourBlockCell m hm T₁).insertCoord_mem_openSet_iff i t y).mpr ⟨ht₁, hy₁⟩)
    (((fourBlockCell m hm T₂).insertCoord_mem_openSet_iff i t y).mpr ⟨ht₂, hy₂⟩)

private lemma eq_of_common_side_face {m : ℕ} (hm : 0 < m) {T₁ T₂ : FourBlockElem m} {i : Fin 2}
    (s : Bool) {y : EuclideanSpace ℝ (Fin 1)}
    (hcoord : (if s then (fourBlockCell m hm T₁).hi i else (fourBlockCell m hm T₁).lo i) =
      (if s then (fourBlockCell m hm T₂).hi i else (fourBlockCell m hm T₂).lo i))
    (hy₁ : y ∈ (fourBlockCell m hm T₁).faceSet i)
    (hy₂ : y ∈ (fourBlockCell m hm T₂).faceSet i) : T₁ = T₂ := by
  have hmin : 0 < min ((fourBlockCell m hm T₁).side i) ((fourBlockCell m hm T₂).side i) :=
    lt_min ((fourBlockCell m hm T₁).side_pos i) ((fourBlockCell m hm T₂).side_pos i)
  set δ := min ((fourBlockCell m hm T₁).side i) ((fourBlockCell m hm T₂).side i) / 2
  have hδ : 0 < δ := half_pos hmin
  have hδ₁ : δ < (fourBlockCell m hm T₁).hi i - (fourBlockCell m hm T₁).lo i := by
    rw [← RectCell.side_def]; exact (half_lt_self hmin).trans_le (min_le_left _ _)
  have hδ₂ : δ < (fourBlockCell m hm T₂).hi i - (fourBlockCell m hm T₂).lo i := by
    rw [← RectCell.side_def]; exact (half_lt_self hmin).trans_le (min_le_right _ _)
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcoord
  · exact eq_of_common_face_point hm ((fourBlockCell m hm T₁).lo i + δ)
      ⟨by linarith, by linarith⟩ ⟨by linarith [hcoord], by linarith⟩ hy₁ hy₂
  · exact eq_of_common_face_point hm ((fourBlockCell m hm T₁).hi i - δ)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [hcoord]⟩ hy₁ hy₂

private lemma interface_compat_aux {m : ℕ} (hm : 0 < m)
    (T_lo T_hi T₁ T₂ : FourBlockElem m) (i : Fin 2) (s : Bool)
    (hhi : (fourBlockCell m hm T_lo).hi i = (fourBlockCell m hm T_hi).lo i)
    (hcoord : (if s then (fourBlockCell m hm T₁).hi i else (fourBlockCell m hm T₁).lo i) =
      (fourBlockCell m hm T_lo).hi i)
    (hcoord' : (if !s then (fourBlockCell m hm T₂).hi i else (fourBlockCell m hm T₂).lo i) =
      (fourBlockCell m hm T_lo).hi i)
    (k₁ : FourBlockFaceIdx m T₁ i s)
    (hne : (((fourBlockFacePart m hm T₁ i s).sub k₁).set ∩
      (fourBlockCell m hm T₂).faceSet i).Nonempty) :
    ∃ k₂ : FourBlockFaceIdx m T₂ i (!s),
      (fourBlockFacePart m hm T₁ i s).sub k₁ = (fourBlockFacePart m hm T₂ i (!s)).sub k₂ := by
  obtain ⟨y, hy₁, hy₂⟩ := hne
  have hb₁ := (fourBlockCell_bounds hm T_lo i).1; have hlt₁ := (fourBlockCell m hm T_lo).lt i
  have hb₂ := (fourBlockCell_bounds hm T_hi i).2; have hlt₂ := (fourBlockCell m hm T_hi).lt i
  obtain ⟨T', k', hcoord'', hsub⟩ := fourBlockCell_exists_opposing_subface hm T₁ i s k₁
    (by rw [hcoord]; linarith) (by rw [hcoord, hhi]; linarith)
  have hy' : y ∈ (fourBlockCell m hm T').faceSet i := by
    rw [RectCell.faceSet_def]; exact (fourBlockFacePart m hm T' i (!s)).sub_subset k' (hsub ▸ hy₁)
  have hEq : T' = T₂ :=
    eq_of_common_side_face hm (!s) (hcoord''.trans (hcoord.trans hcoord'.symm)) hy' hy₂
  subst hEq; exact ⟨k', hsub.symm⟩

/-- Forward sub-face interface compatibility across shared cell faces of `fourBlockCell m hm`. -/
theorem fourBlockCell_interface_compat {m : ℕ} (hm : 0 < m)
    (T₁ T₂ : FourBlockElem m) (i : Fin 2)
    (hhi : (fourBlockCell m hm T₁).hi i = (fourBlockCell m hm T₂).lo i)
    (k₁ : FourBlockFaceIdx m T₁ i true)
    (hne : (((fourBlockFacePart m hm T₁ i true).sub k₁).set ∩
      (fourBlockCell m hm T₂).faceSet i).Nonempty) :
    ∃ k₂ : FourBlockFaceIdx m T₂ i false,
      (fourBlockFacePart m hm T₁ i true).sub k₁ = (fourBlockFacePart m hm T₂ i false).sub k₂ :=
  interface_compat_aux hm T₁ T₂ T₁ T₂ i true hhi rfl (by simpa using hhi.symm) k₁ hne

/-- Symmetric sub-face interface compatibility across shared cell faces of `fourBlockCell m hm`. -/
theorem fourBlockCell_interface_compat_symm {m : ℕ} (hm : 0 < m)
    (T₁ T₂ : FourBlockElem m) (i : Fin 2)
    (hhi : (fourBlockCell m hm T₁).hi i = (fourBlockCell m hm T₂).lo i)
    (k₂ : FourBlockFaceIdx m T₂ i false)
    (hne : (((fourBlockFacePart m hm T₂ i false).sub k₂).set ∩
      (fourBlockCell m hm T₁).faceSet i).Nonempty) :
    ∃ k₁ : FourBlockFaceIdx m T₁ i true,
      (fourBlockFacePart m hm T₁ i true).sub k₁ = (fourBlockFacePart m hm T₂ i false).sub k₂ :=
  let ⟨k₁, hsub⟩ :=
    interface_compat_aux hm T₁ T₂ T₂ T₁ i false hhi (by simpa using hhi.symm) rfl k₂ hne
  ⟨k₁, hsub.symm⟩

/-! ### 4. The Four-Block Non-Matching `EnhancedMesh` on `(0, 1)^2` -/

/-- Four-subdomain non-matching multiblock rectangular mesh on `(0, 1)^2` at refinement level
`m ≥ 1`: fine `2m × 2m` square grids (`h = 1 / (4m)`) on `Ω₁ = (0, 1/2)^2` and `Ω₄ = (1/2, 1)^2`,
coupled to coarse `m × m` square grids (`H = 1 / (2m) = 2h`) on `Ω₂ = (1/2, 1) × (0, 1/2)` and
`Ω₃ = (0, 1/2) × (1/2, 1)` via 2-piece uniform sub-face partitions along `{x = 1/2}` and
`{y = 1/2}`. -/
@[expose] def fourBlockNonMatchingMesh (m : ℕ) (hm : 0 < m) : EnhancedMesh 1 unitSquare where
  Elem := FourBlockElem m
  fintypeElem := inferInstance
  decEqElem := inferInstance
  nonemptyElem := FourBlockElem.nonempty hm
  cell := fourBlockCell m hm
  cell_subset := fourBlockCell_subset_unitSquare hm
  pairwise_disjoint := fourBlockCell_pairwise_disjoint hm
  cover_ae := fourBlockCell_cover_ae hm
  FaceIdx := FourBlockFaceIdx m
  fintypeFaceIdx := fun _ _ _ ↦ inferInstance
  decEqFaceIdx := fun _ _ _ ↦ inferInstance
  facePart := fourBlockFacePart m hm
  interface_compat := fourBlockCell_interface_compat hm
  interface_compat_symm := fourBlockCell_interface_compat_symm hm

@[simp, grind =] theorem fourBlockNonMatchingMesh_cell {m : ℕ} (hm : 0 < m)
    (T : (fourBlockNonMatchingMesh m hm).Elem) :
    (fourBlockNonMatchingMesh m hm).cell T = fourBlockCell m hm T := by rfl

@[simp, grind =] theorem fourBlockNonMatchingMesh_facePart {m : ℕ} (hm : 0 < m)
    (T : (fourBlockNonMatchingMesh m hm).Elem) (i : Fin 2) (s : Bool) :
    (fourBlockNonMatchingMesh m hm).facePart T i s = fourBlockFacePart m hm T i s := by rfl

end Papers.arxiv_1812_04809

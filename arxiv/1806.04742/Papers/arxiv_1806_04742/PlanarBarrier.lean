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
import Papers.arxiv_1806_04742.LocalPathAccessibility
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Grid.DiscreteBrouwer

/-!
# Planar Barrier-Crossing Existence for Disjoint Open Disk Clusters

This module formalizes the planar crossing existence theorem
`exists_vertical_crossing_of_open_partition` underlying Kumar et al.'s (2007) rectangular
barrier-coverage criterion cited in Section 3 (`main.tex:233–235, 284–304`) of
`arXiv:1806.04742v1`.
-/

public section

namespace Papers.arxiv_1806_04742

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

section VerticalCrossing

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

private lemma compact_pair_min_dist {X : Type*} [MetricSpace X] {K₁ K₂ : Set X}
    (h1 : IsCompact K₁) (h2 : IsCompact K₂)
    (hne1 : K₁.Nonempty) (hne2 : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  have hcont : Continuous (fun z : X × X => dist z.1 z.2) := continuous_fst.dist continuous_snd
  obtain ⟨⟨k₁₀, k₂₀⟩, ⟨hk₁₀, hk₂₀⟩, hmin⟩ :=
    (h1.prod h2).exists_isMinOn (hne1.prod hne2) hcont.continuousOn
  refine ⟨dist k₁₀ k₂₀, dist_pos.mpr fun h => Set.disjoint_left.mp hdisj hk₁₀ (h ▸ hk₂₀), ?_⟩
  intro x hx y hy
  exact hmin (Set.mk_mem_prod hx hy)

private noncomputable def barrierGridDir (M : ℕ) (cell : ℤ × ℤ → Set PlanePt)
    (K₁ K₂ UL : Set PlanePt) (z : Fin 2 → ℤ) : Fin 2 → ℤ := by
  classical
  exact
    if z 1 = -1 then -stdBasisVec 2 1
    else if z 1 = (M : ℤ) then stdBasisVec 2 1
    else if z 0 = -1 then -stdBasisVec 2 0
    else if z 0 = (M : ℤ) then stdBasisVec 2 0
    else
      let S := cell (z 0, z 1)
      if (S ∩ K₁).Nonempty then -stdBasisVec 2 1
      else if (S ∩ K₂).Nonempty then stdBasisVec 2 1
      else if (S ∩ UL).Nonempty then -stdBasisVec 2 0
      else stdBasisVec 2 0

private lemma barrierGridDir_mem (M : ℕ) (cell : ℤ × ℤ → Set PlanePt)
    (K₁ K₂ UL : Set PlanePt) (z : Fin 2 → ℤ) :
    let d := barrierGridDir M cell K₁ K₂ UL z
    d = stdBasisVec 2 0 ∨ d = -stdBasisVec 2 0 ∨
      d = stdBasisVec 2 1 ∨ d = -stdBasisVec 2 1 := by
  classical
  dsimp only [barrierGridDir]
  split_ifs <;> simp

private lemma barrierGridDir_row_neg1 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ} (h : z 1 = -1) :
    barrierGridDir M cell K₁ K₂ UL z = -stdBasisVec 2 1 := by
  classical
  simp [barrierGridDir, h]

private lemma barrierGridDir_row_M (M : ℕ) (hM : 0 < M) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ} (h : z 1 = (M : ℤ)) :
    barrierGridDir M cell K₁ K₂ UL z = stdBasisVec 2 1 := by
  classical
  simp [barrierGridDir, h, show (M : ℤ) ≠ -1 by omega]

private lemma barrierGridDir_col_neg1 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ)) (h0 : z 0 = -1) :
    barrierGridDir M cell K₁ K₂ UL z = -stdBasisVec 2 0 := by
  classical
  simp [barrierGridDir, h0, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega]

private lemma barrierGridDir_col_M (M : ℕ) (hM : 0 < M) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ)) (h0 : z 0 = (M : ℤ)) :
    barrierGridDir M cell K₁ K₂ UL z = stdBasisVec 2 0 := by
  classical
  simp [barrierGridDir, h0, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show (M : ℤ) ≠ -1 by omega]

private lemma barrierGridDir_interior_of_K1 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h0l : 0 ≤ z 0) (h0h : z 0 < (M : ℤ)) (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ))
    (h1 : (cell (z 0, z 1) ∩ K₁).Nonempty) :
    barrierGridDir M cell K₁ K₂ UL z = -stdBasisVec 2 1 := by
  classical
  simp [barrierGridDir, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show z 0 ≠ -1 by omega, show z 0 ≠ (M : ℤ) by omega, h1]

private lemma barrierGridDir_interior_of_K2 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h0l : 0 ≤ z 0) (h0h : z 0 < (M : ℤ)) (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ))
    (h1 : ¬ (cell (z 0, z 1) ∩ K₁).Nonempty) (h2 : (cell (z 0, z 1) ∩ K₂).Nonempty) :
    barrierGridDir M cell K₁ K₂ UL z = stdBasisVec 2 1 := by
  classical
  simp [barrierGridDir, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show z 0 ≠ -1 by omega, show z 0 ≠ (M : ℤ) by omega, h1, h2]

private lemma barrierGridDir_interior_of_eq_neg_e1 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h0l : 0 ≤ z 0) (h0h : z 0 < (M : ℤ)) (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ))
    (h : barrierGridDir M cell K₁ K₂ UL z = -stdBasisVec 2 1) :
    (cell (z 0, z 1) ∩ K₁).Nonempty := by
  classical
  simp only [barrierGridDir, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show z 0 ≠ -1 by omega, show z 0 ≠ (M : ℤ) by omega, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma barrierGridDir_interior_of_eq_e1 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h0l : 0 ≤ z 0) (h0h : z 0 < (M : ℤ)) (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ))
    (h : barrierGridDir M cell K₁ K₂ UL z = stdBasisVec 2 1) :
    (cell (z 0, z 1) ∩ K₂).Nonempty := by
  classical
  simp only [barrierGridDir, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show z 0 ≠ -1 by omega, show z 0 ≠ (M : ℤ) by omega, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (by decide)
  · exact h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma barrierGridDir_interior_of_eq_neg_e0 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h0l : 0 ≤ z 0) (h0h : z 0 < (M : ℤ)) (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ))
    (h : barrierGridDir M cell K₁ K₂ UL z = -stdBasisVec 2 0) :
    ¬ (cell (z 0, z 1) ∩ K₁).Nonempty ∧ ¬ (cell (z 0, z 1) ∩ K₂).Nonempty ∧
      (cell (z 0, z 1) ∩ UL).Nonempty := by
  classical
  simp only [barrierGridDir, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show z 0 ≠ -1 by omega, show z 0 ≠ (M : ℤ) by omega, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h1, h2, h3⟩
  · exact absurd h (by decide)

private lemma barrierGridDir_interior_of_eq_e0 (M : ℕ) {cell : ℤ × ℤ → Set PlanePt}
    {K₁ K₂ UL : Set PlanePt} {z : Fin 2 → ℤ}
    (h0l : 0 ≤ z 0) (h0h : z 0 < (M : ℤ)) (h1l : 0 ≤ z 1) (h1h : z 1 < (M : ℤ))
    (h : barrierGridDir M cell K₁ K₂ UL z = stdBasisVec 2 0) :
    ¬ (cell (z 0, z 1) ∩ K₁).Nonempty ∧ ¬ (cell (z 0, z 1) ∩ K₂).Nonempty ∧
      ¬ (cell (z 0, z 1) ∩ UL).Nonempty := by
  classical
  simp only [barrierGridDir, show z 1 ≠ -1 by omega, show z 1 ≠ (M : ℤ) by omega,
    show z 0 ≠ -1 by omega, show z 0 ≠ (M : ℤ) by omega, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h1, h2, h3⟩

private lemma barrier_F0_mem (M : ℕ) (hM_pos : 0 < M) :
    let C : GridCube 2 := ⟨fun _ => -1, fun _ => (M : ℤ)⟩
    let F₀ : UnitCube 2 := ⟨fun j => if j = 0 then (M : ℤ) else (M : ℤ) - 1, {1}⟩
    F₀ ∈ C.boundaryFacets := by
  intro C F₀
  have hside : ∀ j : Fin 2, C.low j < C.high j := fun j => by dsimp only [C]; omega
  rw [GridCube.mem_boundaryFacets_iff hside]
  refine ⟨0, by dsimp [F₀]; decide, Or.inr rfl, fun k hk => ?_⟩
  fin_cases k
  · exact (hk rfl).elim
  · change -1 ≤ (M : ℤ) - 1 ∧ (M : ℤ) - 1 ≤ (M : ℤ) - 1; omega

private lemma barrier_F0_isBadCube (M : ℕ) (hM_pos : 0 < M)
    (cell : ℤ × ℤ → Set PlanePt) (K₁ K₂ UL : Set PlanePt) :
    let g := barrierGridDir M cell K₁ K₂ UL
    let F₀ : UnitCube 2 := ⟨fun j => if j = 0 then (M : ℤ) else (M : ℤ) - 1, {1}⟩
    IsBadCube g 1 F₀ := by
  intro g F₀
  let e0 : Fin 2 → ℤ := stdBasisVec 2 0
  let e1 : Fin 2 → ℤ := stdBasisVec 2 1
  rw [isBadCube_succ_iff]
  let p₀ : Fin 2 → ℤ := fun j => if j = 0 then (M : ℤ) else (M : ℤ) - 1
  let p₁ : Fin 2 → ℤ := fun j => if j = 0 then (M : ℤ) else (M : ℤ)
  have hp₁_eq : Function.update F₀.base 1 (F₀.base 1 + 1) = p₁ := by
    ext j; fin_cases j <;> simp [F₀, p₁]
  have hgp₀ : g p₀ = e0 :=
    barrierGridDir_col_M M hM_pos (by simp [p₀]; omega) (by simp [p₀]) (by simp [p₀])
  have hgp₁ : g p₁ = e1 := barrierGridDir_row_M M hM_pos (by simp [p₁])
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
      · exact ⟨rfl, Or.inr (by dsimp [p₁]; omega)⟩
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
      have hj1 : j = 1 := Finset.mem_singleton.mp hj
      subst hj1
      rcases hG with rfl | rfl
      · rfl
      · exfalso
        rw [isBadCube_zero_iff] at hbad
        obtain ⟨_, _, hbase_g⟩ := hbad
        change g (F₀.facet 1 true).base = e0 at hbase_g
        rw [show (F₀.facet 1 true).base = p₁ from hp₁_eq, hgp₁] at hbase_g
        exact absurd hbase_g (by dsimp [e0, e1]; decide)
    · rintro rfl
      refine ⟨⟨1, Finset.mem_singleton_self 1, Or.inl rfl⟩, ?_⟩
      rw [isBadCube_zero_iff]
      refine ⟨by simp [F₀], by decide, ?_⟩
      change g (Function.update F₀.base 1 (F₀.base 1)) = e0
      rw [Function.update_eq_self]
      exact hgp₀
  refine ⟨by decide, by simp [F₀], himg, ?_⟩
  rw [hfac, Finset.card_singleton]
  exact odd_one

private lemma barrier_boundaryFacets_filter_eq (M : ℕ) (hM_pos : 0 < M)
    (cell : ℤ × ℤ → Set PlanePt) (K₁ K₂ UL : Set PlanePt) :
    let C : GridCube 2 := ⟨fun _ => -1, fun _ => (M : ℤ)⟩
    let g := barrierGridDir M cell K₁ K₂ UL
    let F₀ : UnitCube 2 := ⟨fun j => if j = 0 then (M : ℤ) else (M : ℤ) - 1, {1}⟩
    C.boundaryFacets.filter (IsBadCube g 1) = {F₀} := by
  intro C g F₀
  let e0 : Fin 2 → ℤ := stdBasisVec 2 0
  let e1 : Fin 2 → ℤ := stdBasisVec 2 1
  have hside : ∀ j : Fin 2, C.low j < C.high j := fun j => by dsimp only [C]; omega
  ext F
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hbad⟩
    rw [GridCube.mem_boundaryFacets_iff hside] at hmem
    obtain ⟨j, hj_dirs, hj_base, hj_other⟩ := hmem
    have himg := hbad.vertices_image_eq_of_succ
    have he0_mem : e0 ∈ F.vertices.image g := by rw [himg]; simp [e0]
    have he1_mem : e1 ∈ F.vertices.image g := by rw [himg]; simp [e1]
    obtain ⟨v0, hv0_mem, hv0_g⟩ := Finset.mem_image.mp he0_mem
    obtain ⟨v1, hv1_mem, hv1_g⟩ := Finset.mem_image.mp he1_mem
    fin_cases j
    · have hother := hj_other 1 (by decide)
      dsimp only [C] at hj_base hother
      have h0not : (0 : Fin 2) ∉ F.dirs := by rw [hj_dirs]; decide
      have h1in : (1 : Fin 2) ∈ F.dirs := by rw [hj_dirs]; decide
      have hv0_0 : v0 0 = F.base 0 := by
        have := (UnitCube.mem_vertices.mp hv0_mem) 0
        split_ifs at this
        exact this
      have hv0_1_range : -1 ≤ v0 1 ∧ v0 1 ≤ (M : ℤ) := by
        have := (UnitCube.mem_vertices.mp hv0_mem) 1
        split_ifs at this
        rcases this with h | h <;> omega
      have hv1_0 : v1 0 = F.base 0 := by
        have := (UnitCube.mem_vertices.mp hv1_mem) 0
        split_ifs at this
        exact this
      have hv1_1_range : -1 ≤ v1 1 ∧ v1 1 ≤ (M : ℤ) := by
        have := (UnitCube.mem_vertices.mp hv1_mem) 1
        split_ifs at this
        rcases this with h | h <;> omega
      rcases hj_base with hbot | htop
      · exfalso
        have h0 : v0 0 = -1 := hv0_0.trans hbot
        by_cases hv0_1m : v0 1 = -1
        · have hg' : g v0 = -e1 := barrierGridDir_row_neg1 M hv0_1m
          exact absurd (hv0_g.symm.trans hg') (by dsimp [e0, e1]; decide)
        · by_cases hv0_1p : v0 1 = (M : ℤ)
          · have hg' : g v0 = e1 := barrierGridDir_row_M M hM_pos hv0_1p
            exact absurd (hv0_g.symm.trans hg') (by dsimp [e0, e1]; decide)
          · have hg' : g v0 = -e0 := barrierGridDir_col_neg1 M (by omega) (by omega) h0
            exact absurd (hv0_g.symm.trans hg') (by dsimp [e0]; decide)
      · have hv1_1_gt : v1 1 = (M : ℤ) := by
          by_contra hne
          by_cases hm1 : v1 1 = -1
          · have hg' : g v1 = -e1 := barrierGridDir_row_neg1 M hm1
            exact absurd (hv1_g.symm.trans hg') (by dsimp [e1]; decide)
          · have hg' : g v1 = e0 :=
              barrierGridDir_col_M M hM_pos (by omega) (by omega) (hv1_0.trans htop)
            exact absurd (hv1_g.symm.trans hg') (by dsimp [e0, e1]; decide)
        have hv1_mem' := (UnitCube.mem_vertices.mp hv1_mem) 1
        split_ifs at hv1_mem'
        have hbase1 : F.base 1 = (M : ℤ) - 1 := by omega
        refine UnitCube.ext (funext fun k => ?_) ?_
        · fin_cases k
          · exact htop
          · exact hbase1
        · exact hj_dirs.trans (Finset.ext fun k => by
            dsimp only [F₀]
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
      · have hg' : g v0 = -e1 := barrierGridDir_row_neg1 M (hv0_1.trans hbot)
        exact absurd (hv0_g.symm.trans hg') (by dsimp [e0, e1]; decide)
      · have hg' : g v0 = e1 := barrierGridDir_row_M M hM_pos (hv0_1.trans htop)
        exact absurd (hv0_g.symm.trans hg') (by dsimp [e0, e1]; decide)
  · rintro rfl
    exact ⟨barrier_F0_mem M hM_pos, barrier_F0_isBadCube M hM_pos cell K₁ K₂ UL⟩



/-- **Planar Crossing Existence**: in a non-degenerate rectangle `x_l < x_r, y_b < y_t`, if every
active open disk `B(c i, ρ i)` (`0 < ρ i`) lies in the open horizontal strip `y_b < y < y_t`,
the sensors partition into `L_set` (disjoint from `x = x_r`) and `L_setᶜ` (disjoint from
`x = x_l`) whose open disks do not intersect across the partition, then there exists a continuous
curve inside `Rect x_l x_r y_b y_t` connecting the bottom edge `y = y_b` to the top edge `y = y_t`
and disjoint from every open disk `B(c i, ρ i)`. -/
theorem exists_vertical_crossing_of_open_partition {ι : Type*} [Finite ι]
    {x_l x_r y_b y_t : ℝ} (hx : x_l < x_r) (hy : y_b < y_t)
    (c : ι → PlanePt) (ρ : ι → ℝ) (L_set : Finset ι)
    (h_strip : ∀ i, ρ i ≤ 0 ∨ (y_b < (c i) 1 - ρ i ∧ (c i) 1 + ρ i < y_t))
    (h_disj : ∀ i ∈ L_set, ∀ j ∉ L_set,
      Disjoint (Metric.ball (c i) (ρ i)) (Metric.ball (c j) (ρ j)))
    (h_left_wall : ∀ i ∈ L_set, Disjoint (Metric.ball (c i) (ρ i)) {q : PlanePt | q 0 = x_r})
    (h_right_wall : ∀ i ∉ L_set, Disjoint (Metric.ball (c i) (ρ i)) {q : PlanePt | q 0 = x_l}) :
    ∃ (a b : PlanePt) (γ : Path a b),
      a ∈ Rect x_l x_r y_b y_t ∧ a 1 = y_b ∧
      b ∈ Rect x_l x_r y_b y_t ∧ b 1 = y_t ∧
      (∀ t : unitInterval, γ t ∈ Rect x_l x_r y_b y_t ∧ ∀ i, γ t ∉ Metric.ball (c i) (ρ i)) := by
  classical
  let UL : Set PlanePt := ⋃ i ∈ L_set, Metric.ball (c i) (ρ i)
  let UR : Set PlanePt := ⋃ i ∉ L_set, Metric.ball (c i) (ρ i)
  have hUL_open : IsOpen UL := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hUR_open : IsOpen UR := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU_disj : Disjoint UL UR := by
    rw [Set.disjoint_left]
    rintro q hqL hqR
    simp only [UL, Set.mem_iUnion, exists_prop] at hqL
    simp only [UR, Set.mem_iUnion, exists_prop] at hqR
    obtain ⟨i, hi, hqi⟩ := hqL
    obtain ⟨j, hj, hqj⟩ := hqR
    exact Set.disjoint_left.mp (h_disj i hi j hj) hqi hqj
  have hU_union : UL ∪ UR = ⋃ i : ι, Metric.ball (c i) (ρ i) := by
    ext q
    simp only [UL, UR, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, _, hqi⟩ | ⟨i, _, hqi⟩) <;> exact ⟨i, hqi⟩
    · rintro ⟨i, hqi⟩
      by_cases hi : i ∈ L_set
      · exact Or.inl ⟨i, hi, hqi⟩
      · exact Or.inr ⟨i, hi, hqi⟩
  have hUL_strip : ∀ q ∈ UL, y_b < q 1 ∧ q 1 < y_t := by
    intro q hq
    simp only [UL, Set.mem_iUnion, exists_prop] at hq
    obtain ⟨i, _, hqi⟩ := hq
    rw [Metric.mem_ball] at hqi
    have hρi : 0 < ρ i := lt_of_le_of_lt dist_nonneg hqi
    rcases h_strip i with hle | ⟨hb, ht⟩
    · linarith
    · have h1 : |(q - c i) 1| ≤ dist q (c i) := by
        rw [dist_eq_norm]
        exact PiLp.norm_apply_le (q - c i) 1
      have h2 : |q 1 - (c i) 1| < ρ i := lt_of_le_of_lt h1 hqi
      rcases abs_lt.mp h2 with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
  have hUR_strip : ∀ q ∈ UR, y_b < q 1 ∧ q 1 < y_t := by
    intro q hq
    simp only [UR, Set.mem_iUnion, exists_prop] at hq
    obtain ⟨i, _, hqi⟩ := hq
    rw [Metric.mem_ball] at hqi
    have hρi : 0 < ρ i := lt_of_le_of_lt dist_nonneg hqi
    rcases h_strip i with hle | ⟨hb, ht⟩
    · linarith
    · have h1 : |(q - c i) 1| ≤ dist q (c i) := by
        rw [dist_eq_norm]
        exact PiLp.norm_apply_le (q - c i) 1
      have h2 : |q 1 - (c i) 1| < ρ i := lt_of_le_of_lt h1 hqi
      rcases abs_lt.mp h2 with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
  have hUL_wall : Disjoint UL {q : PlanePt | q 0 = x_r} := by
    rw [Set.disjoint_left]
    intro q hqL hqr
    simp only [UL, Set.mem_iUnion, exists_prop] at hqL
    obtain ⟨i, hi, hqi⟩ := hqL
    exact Set.disjoint_left.mp (h_left_wall i hi) hqi hqr
  have hUR_wall : Disjoint UR {q : PlanePt | q 0 = x_l} := by
    rw [Set.disjoint_left]
    intro q hqR hql
    simp only [UR, Set.mem_iUnion, exists_prop] at hqR
    obtain ⟨i, hi, hqi⟩ := hqR
    exact Set.disjoint_left.mp (h_right_wall i hi) hqi hql
  let K : Set PlanePt := Rect x_l x_r y_b y_t \ ⋃ i : ι, Metric.ball (c i) (ρ i)
  have hK_eq : K = Rect x_l x_r y_b y_t \ (UL ∪ UR) := by simp only [K, hU_union]
  have hK_compact : IsCompact K := (isCompact_rect x_l x_r y_b y_t).diff
    (isOpen_iUnion fun _ => Metric.isOpen_ball)
  let basePt : PlanePt := mkPlanePt x_l y_b
  have hbot_mem_K : ∀ x ∈ Set.Icc x_l x_r, mkPlanePt x y_b ∈ K := fun x hx_I => by
    refine ⟨mem_rect_iff.mpr ⟨hx_I.1, hx_I.2, le_rfl, hy.le⟩, ?_⟩
    rw [← hU_union]
    rintro (hL | hR)
    · have := (hUL_strip _ hL).1; simp at this
    · have := (hUR_strip _ hR).1; simp at this
  have htop_mem_K : ∀ x ∈ Set.Icc x_l x_r, mkPlanePt x y_t ∈ K := fun x hx_I => by
    refine ⟨mem_rect_iff.mpr ⟨hx_I.1, hx_I.2, hy.le, le_rfl⟩, ?_⟩
    rw [← hU_union]
    rintro (hL | hR)
    · have := (hUL_strip _ hL).2; simp at this
    · have := (hUR_strip _ hR).2; simp at this
  have hbase_K : basePt ∈ K := hbot_mem_K x_l ⟨le_rfl, hx.le⟩
  let K₁ : Set PlanePt := {q ∈ K | JoinedIn K basePt q}
  let K₂ : Set PlanePt := K \ K₁
  have hbot_sub_K₁ : ∀ x ∈ Set.Icc x_l x_r, mkPlanePt x y_b ∈ K₁ := fun x hx_I => by
    refine ⟨hbot_mem_K x hx_I, ?_⟩
    let seg : ℝ → PlanePt := fun t => mkPlanePt ((1 - t) * x_l + t * x) y_b
    have hseg_cont : Continuous seg :=
      continuous_mkPlanePt.comp ((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).prodMk continuous_const)
    refine JoinedIn.ofLine hseg_cont.continuousOn (by simp [seg, basePt]) (by simp [seg]) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hbot_mem_K _ ⟨by nlinarith [ht.1, ht.2, hx_I.1], by nlinarith [ht.1, ht.2, hx_I.2]⟩
  have hloc : ∀ p : PlanePt, ∃ ε : ℝ, p ∈ K → 0 < ε ∧ ∀ q ∈ K ∩ Metric.ball p ε, JoinedIn K p q :=
    fun p => by
      by_cases hp : p ∈ K
      · obtain ⟨ε, hε_pos, hε_spec⟩ := exists_local_joinedIn_rect_sdiff_balls hx hy c ρ hp
        exact ⟨ε, fun _ => ⟨hε_pos, hε_spec⟩⟩
      · exact ⟨1, fun h => (hp h).elim⟩
  let epsFn : PlanePt → ℝ := fun p => Classical.choose (hloc p)
  have heps_spec : ∀ p ∈ K, 0 < epsFn p ∧ ∀ q ∈ K ∩ Metric.ball p (epsFn p), JoinedIn K p q :=
    fun p hp => Classical.choose_spec (hloc p) hp
  have hK₁_open_in_K : K₁ = K ∩ ⋃ p ∈ K₁, Metric.ball p (epsFn p) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_ball, exists_prop]
    constructor
    · intro hq
      exact ⟨hq.1, q, hq, (heps_spec q hq.1).1 |> fun h => by simpa [dist_self] using h⟩
    · rintro ⟨hqK, p, hpK₁, hqp⟩
      exact ⟨hqK, hpK₁.2.trans ((heps_spec p hpK₁.1).2 q ⟨hqK, hqp⟩)⟩
  have hK₂_open_in_K : K₂ = K ∩ ⋃ p ∈ K₂, Metric.ball p (epsFn p) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_ball, exists_prop]
    constructor
    · intro hq
      exact ⟨hq.1, q, hq, (heps_spec q hq.1).1 |> fun h => by simpa [dist_self] using h⟩
    · rintro ⟨hqK, p, hpK₂, hqp⟩
      refine ⟨hqK, fun hqK₁ => hpK₂.2 ⟨hpK₂.1, ?_⟩⟩
      exact hqK₁.2.trans ((heps_spec p hpK₂.1).2 q ⟨hqK, hqp⟩).symm
  have hK₁_comp : IsCompact K₁ := by
    rw [show K₁ = K \ ⋃ p ∈ K₂, Metric.ball p (epsFn p) from by
      ext q
      constructor
      · intro hq
        refine ⟨hq.1, fun hmem => ?_⟩
        have hqK₂ : q ∈ K₂ := by
          rw [hK₂_open_in_K]; exact ⟨hq.1, hmem⟩
        exact hqK₂.2 hq
      · rintro ⟨hqK, hnot⟩
        by_contra hqnot
        exact hnot ((hK₂_open_in_K.subset ⟨hqK, hqnot⟩).2)]
    exact hK_compact.diff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hK₂_comp : IsCompact K₂ := by
    rw [show K₂ = K \ ⋃ p ∈ K₁, Metric.ball p (epsFn p) from by
      ext q
      constructor
      · intro hq
        refine ⟨hq.1, fun hmem => hq.2 ?_⟩
        rw [hK₁_open_in_K]; exact ⟨hq.1, hmem⟩
      · rintro ⟨hqK, hnot⟩
        refine ⟨hqK, fun hqK₁ => hnot ((hK₁_open_in_K.subset hqK₁).2)⟩]
    exact hK_compact.diff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  by_cases hreach : ∃ x ∈ Set.Icc x_l x_r, mkPlanePt x y_t ∈ K₁
  · obtain ⟨x, hx_I, _, hjoin⟩ := hreach
    refine ⟨basePt, mkPlanePt x y_t, hjoin.somePath, hbase_K.1, mkPlanePt_one _ _,
      (htop_mem_K x hx_I).1, mkPlanePt_one _ _, fun t => ?_⟩
    have hm := hjoin.somePath_mem t
    refine ⟨hm.1, ?_⟩
    have h2 := hm.2
    simp only [Set.mem_iUnion, not_exists] at h2
    exact h2
  · exfalso
    have htop_sub_K₂ : ∀ x ∈ Set.Icc x_l x_r, mkPlanePt x y_t ∈ K₂ := fun x hx_I =>
      ⟨htop_mem_K x hx_I, fun h1 => hreach ⟨x, hx_I, h1⟩⟩
    have hK₁_ne : K₁.Nonempty := ⟨basePt, hbot_sub_K₁ x_l ⟨le_rfl, hx.le⟩⟩
    have hK₂_ne : K₂.Nonempty := ⟨mkPlanePt x_l y_t, htop_sub_K₂ x_l ⟨le_rfl, hx.le⟩⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ :=
      compact_pair_min_dist hK₁_comp hK₂_comp hK₁_ne hK₂_ne
        (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)
    let span : ℝ := (x_r - x_l) + (y_t - y_b)
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 * span / δ)
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      subst hM0
      have : 0 < 2 * span / δ := by positivity
      linarith
    have hcell_diam : span / (M : ℝ) < δ / 2 := by
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hmul := mul_lt_mul_of_pos_right hM_gt hδ_pos
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
      rw [div_lt_div_iff₀ hMR (by norm_num)]
      linarith
    let xPt : ℤ → ℝ := fun a => x_l + (a : ℝ) / (M : ℝ) * (x_r - x_l)
    let yPt : ℤ → ℝ := fun b => y_b + (b : ℝ) / (M : ℝ) * (y_t - y_b)
    let cell : ℤ × ℤ → Set PlanePt := fun ab =>
      Rect (xPt ab.1) (xPt (ab.1 + 1)) (yPt ab.2) (yPt (ab.2 + 1))
    have hcell_ne : ∀ {a b : ℤ}, (mkPlanePt (xPt a) (yPt b)) ∈ cell (a, b) := fun {a b} => by
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hxa : xPt a ≤ xPt (a + 1) := by
        dsimp only [xPt]; push_cast
        have h1 : (a : ℝ) / (M : ℝ) ≤ ((a : ℝ) + 1) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hMR.le
        linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hx.le)]
      have hyb : yPt b ≤ yPt (b + 1) := by
        dsimp only [yPt]; push_cast
        have h1 : (b : ℝ) / (M : ℝ) ≤ ((b : ℝ) + 1) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hMR.le
        linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hy.le)]
      exact mem_rect_iff.mpr ⟨le_rfl, hxa, le_rfl, hyb⟩
    have hcell_sub_rect : ∀ {a b : ℤ}, 0 ≤ a → a ≤ (M : ℤ) - 1 → 0 ≤ b → b ≤ (M : ℤ) - 1 →
        cell (a, b) ⊆ Rect x_l x_r y_b y_t := by
      intro a b ha0 haM hb0 hbM q hq
      rw [mem_rect_iff] at hq ⊢
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have haR0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
      have haRM : (a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ (M : ℤ))
      have hbR0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
      have hbRM : (b : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ (M : ℤ))
      have hx_lo : x_l ≤ xPt a := by
        dsimp only [xPt]
        linarith [mul_nonneg (div_nonneg haR0 hMR.le) (sub_nonneg.mpr hx.le)]
      have hx_hi : xPt (a + 1) ≤ x_r := by
        dsimp only [xPt]; push_cast
        have h1 : ((a : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hMR).mpr haRM
        linarith [mul_le_of_le_one_left (sub_nonneg.mpr hx.le) h1]
      have hy_lo : y_b ≤ yPt b := by
        dsimp only [yPt]
        linarith [mul_nonneg (div_nonneg hbR0 hMR.le) (sub_nonneg.mpr hy.le)]
      have hy_hi : yPt (b + 1) ≤ y_t := by
        dsimp only [yPt]; push_cast
        have h1 : ((b : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hMR).mpr hbRM
        linarith [mul_le_of_le_one_left (sub_nonneg.mpr hy.le) h1]
      exact ⟨hx_lo.trans hq.1, hq.2.1.trans hx_hi, hy_lo.trans hq.2.2.1, hq.2.2.2.trans hy_hi⟩
    have hcell_diam_lt : ∀ {a b : ℤ} {p q : PlanePt}, p ∈ cell (a, b) → q ∈ cell (a, b) →
        dist p q < δ / 2 := by
      intro a b p q hp hq
      rw [mem_rect_iff] at hp hq
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hwx : xPt (a + 1) - xPt a = (x_r - x_l) / (M : ℝ) := by
        dsimp only [xPt]; push_cast; ring
      have hwy : yPt (b + 1) - yPt b = (y_t - y_b) / (M : ℝ) := by
        dsimp only [yPt]; push_cast; ring
      have hdx : |p 0 - q 0| ≤ (x_r - x_l) / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hp.1, hp.2.1, hq.1, hq.2.1]
      have hdy : |p 1 - q 1| ≤ (y_t - y_b) / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2]
      have hdist_le : dist p q ≤ (x_r - x_l) / (M : ℝ) + (y_t - y_b) / (M : ℝ) := by
        rw [dist_planePt_eq, Real.sqrt_le_left (by positivity)]
        have h1 : (p 0 - q 0) ^ 2 ≤ ((x_r - x_l) / (M : ℝ)) ^ 2 := by
          rw [← sq_abs (p 0 - q 0)]
          exact sq_le_sq' (by linarith [abs_nonneg (p 0 - q 0), hdx]) hdx
        have h2 : (p 1 - q 1) ^ 2 ≤ ((y_t - y_b) / (M : ℝ)) ^ 2 := by
          rw [← sq_abs (p 1 - q 1)]
          exact sq_le_sq' (by linarith [abs_nonneg (p 1 - q 1), hdy]) hdy
        have hnn1 : 0 ≤ (x_r - x_l) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hx.le) hMR.le
        have hnn2 : 0 ≤ (y_t - y_b) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hy.le) hMR.le
        nlinarith
      have hsum_eq : (x_r - x_l) / (M : ℝ) + (y_t - y_b) / (M : ℝ) = span / (M : ℝ) := by
        dsimp only [span]; ring
      linarith [hdist_le, hsum_eq, hcell_diam]
    have hcell_convex : ∀ (a b : ℤ), Convex ℝ (cell (a, b)) := fun a b p hp q hq u v hu hv huv => by
      dsimp only [cell] at hp hq ⊢
      rw [mem_rect_iff] at hp hq ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hx_eq : u * xPt a + v * xPt a = xPt a := by
        calc u * xPt a + v * xPt a = (u + v) * xPt a := by ring
        _ = xPt a := by rw [huv, one_mul]
      have hx1_eq : u * xPt (a + 1) + v * xPt (a + 1) = xPt (a + 1) := by
        calc u * xPt (a + 1) + v * xPt (a + 1) = (u + v) * xPt (a + 1) := by ring
        _ = xPt (a + 1) := by rw [huv, one_mul]
      have hy_eq : u * yPt b + v * yPt b = yPt b := by
        calc u * yPt b + v * yPt b = (u + v) * yPt b := by ring
        _ = yPt b := by rw [huv, one_mul]
      have hy1_eq : u * yPt (b + 1) + v * yPt (b + 1) = yPt (b + 1) := by
        calc u * yPt (b + 1) + v * yPt (b + 1) = (u + v) * yPt (b + 1) := by ring
        _ = yPt (b + 1) := by rw [huv, one_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hp.1 hu, mul_le_mul_of_nonneg_left hq.1 hv],
        by linarith [mul_le_mul_of_nonneg_left hp.2.1 hu, mul_le_mul_of_nonneg_left hq.2.1 hv],
        by linarith [mul_le_mul_of_nonneg_left hp.2.2.1 hu, mul_le_mul_of_nonneg_left hq.2.2.1 hv],
        by linarith [mul_le_mul_of_nonneg_left hp.2.2.2 hu, mul_le_mul_of_nonneg_left hq.2.2.2 hv]⟩
    have hcell_inter : ∀ {a₁ b₁ a₂ b₂ : ℤ}, |a₁ - a₂| ≤ 1 → |b₁ - b₂| ≤ 1 →
        (cell (a₁, b₁) ∩ cell (a₂, b₂)).Nonempty := by
      intro a₁ b₁ a₂ b₂ hda hdb
      obtain ⟨hda1, hda2⟩ := abs_le.mp hda
      obtain ⟨hdb1, hdb2⟩ := abs_le.mp hdb
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hx_le : ∀ {i j : ℤ}, i ≤ j → xPt i ≤ xPt j := fun {i j} hij => by
        dsimp only [xPt]
        have : (i : ℝ) / (M : ℝ) ≤ (j : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hij) hMR.le
        linarith [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hx.le)]
      have hy_le : ∀ {i j : ℤ}, i ≤ j → yPt i ≤ yPt j := fun {i j} hij => by
        dsimp only [yPt]
        have : (i : ℝ) / (M : ℝ) ≤ (j : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hij) hMR.le
        linarith [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hy.le)]
      refine ⟨mkPlanePt (xPt (max a₁ a₂)) (yPt (max b₁ b₂)), ?_, ?_⟩
      · dsimp only [cell]
        rw [mem_rect_iff, mkPlanePt_zero, mkPlanePt_one]
        exact ⟨hx_le (le_max_left _ _), hx_le (max_le (by omega) (by omega)),
          hy_le (le_max_left _ _), hy_le (max_le (by omega) (by omega))⟩
      · dsimp only [cell]
        rw [mem_rect_iff, mkPlanePt_zero, mkPlanePt_one]
        exact ⟨hx_le (le_max_right _ _), hx_le (max_le (by omega) (by omega)),
          hy_le (le_max_right _ _), hy_le (max_le (by omega) (by omega))⟩
    let e0 : Fin 2 → ℤ := stdBasisVec 2 0
    let e1 : Fin 2 → ℤ := stdBasisVec 2 1
    let g : (Fin 2 → ℤ) → (Fin 2 → ℤ) := barrierGridDir M cell K₁ K₂ UL
    have hg_mem : ∀ z, g z = e0 ∨ g z = -e0 ∨ g z = e1 ∨ g z = -e1 :=
      barrierGridDir_mem M cell K₁ K₂ UL
    have hcell_bot : ∀ a : ℤ, 0 ≤ a → a ≤ (M : ℤ) - 1 → (cell (a, 0) ∩ K₁).Nonempty := by
      intro a ha0 haM
      have hy0 : yPt 0 = y_b := by simp [yPt]
      have hmem : mkPlanePt (xPt a) y_b ∈ cell (a, 0) := by
        simpa [hy0] using hcell_ne (a := a) (b := 0)
      have hsub := hcell_sub_rect ha0 haM (le_refl (0 : ℤ)) (by omega) hmem
      exact ⟨mkPlanePt (xPt a) y_b, hmem,
        hbot_sub_K₁ _ ⟨(mem_rect_iff.mp hsub).1, (mem_rect_iff.mp hsub).2.1⟩⟩
    have hcell_top : ∀ a : ℤ, 0 ≤ a → a ≤ (M : ℤ) - 1 → (cell (a, (M : ℤ) - 1) ∩ K₂).Nonempty := by
      intro a ha0 haM
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hyM : yPt ((M : ℤ) - 1 + 1) = y_t := by
        dsimp only [yPt]
        have hnum : ((((M : ℤ) - 1 + 1 : ℤ) : ℝ)) = (M : ℝ) := by push_cast; ring
        rw [hnum, div_self hMR, one_mul]
        ring
      let q := mkPlanePt (xPt a) y_t
      have hq_cell : q ∈ cell (a, (M : ℤ) - 1) := by
        have hmem := hcell_ne (a := a) (b := (M : ℤ) - 1)
        dsimp only [q, cell] at hmem ⊢
        rw [mem_rect_iff, mkPlanePt_zero, mkPlanePt_one] at hmem ⊢
        exact ⟨hmem.1, hmem.2.1, hyM ▸ (hmem.2.2.1.trans hmem.2.2.2), hyM ▸ le_rfl⟩
      have hq_rect := hcell_sub_rect ha0 haM (by omega) (le_refl ((M : ℤ) - 1)) hq_cell
      refine ⟨q, hq_cell, htop_sub_K₂ (xPt a) ⟨(mem_rect_iff.mp hq_rect).1,
        (mem_rect_iff.mp hq_rect).2.1⟩⟩
    have hcell_split_U : ∀ {a b : ℤ}, 0 ≤ a → a ≤ (M : ℤ) - 1 → 0 ≤ b → b ≤ (M : ℤ) - 1 →
        ¬ (cell (a, b) ∩ K₁).Nonempty → ¬ (cell (a, b) ∩ K₂).Nonempty →
        cell (a, b) ⊆ UL ∨ cell (a, b) ⊆ UR := by
      intro a b ha0 haM hb0 hbM hno1 hno2
      have hsubU : cell (a, b) ⊆ UL ∪ UR := by
        intro q hq
        have hqr := hcell_sub_rect ha0 haM hb0 hbM hq
        by_contra hnot
        have hqK : q ∈ K := by rw [hK_eq]; exact ⟨hqr, hnot⟩
        by_cases hq1 : q ∈ K₁
        · exact hno1 ⟨q, hq, hq1⟩
        · exact hno2 ⟨q, hq, ⟨hqK, hq1⟩⟩
      have hconn : IsConnected (cell (a, b)) := (hcell_convex a b).isConnected ⟨_, hcell_ne⟩
      exact isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected UL UR
        hUL_open hUR_open hsubU
        (by rw [Set.disjoint_iff_inter_eq_empty.mp hU_disj, Set.inter_empty])
    let C : GridCube 2 := ⟨fun _ => -1, fun _ => (M : ℤ)⟩
    have hside : ∀ j : Fin 2, C.low j < C.high j := fun j => by
      dsimp only [C]; omega
    have hdp : IsDirectionPreservingOn (C.points : Set (Fin 2 → ℤ)) g := by
      refine ⟨fun z _ => pm_stdBasis_isDirectionVector (g z) (hg_mem z), ?_⟩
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
      have hpair_e1 : ∀ u v : Fin 2 → ℤ,
          -1 ≤ u 0 → u 0 ≤ (M : ℤ) → -1 ≤ u 1 → u 1 ≤ (M : ℤ) →
          -1 ≤ v 0 → v 0 ≤ (M : ℤ) → -1 ≤ v 1 → v 1 ≤ (M : ℤ) →
          |u 0 - v 0| ≤ 1 → |u 1 - v 1| ≤ 1 → g u = -e1 → g v = e1 → False := by
        intro u v hu0l hu0h hu1l hu1h hv0l hv0h hv1l hv1h hdu0 hdu1 hgu hgv
        obtain ⟨hdu0l, hdu0r⟩ := abs_le.mp hdu0
        obtain ⟨hdu1l, hdu1r⟩ := abs_le.mp hdu1
        have hu1_ne_top : u 1 ≠ (M : ℤ) := by
          intro h
          have hg' : g u = e1 := barrierGridDir_row_M M hM_pos h
          exact absurd (hgu.symm.trans hg') (by dsimp [e1]; decide)
        have hv1_ne_bot : v 1 ≠ -1 := by
          intro h
          have hg' : g v = -e1 := barrierGridDir_row_neg1 M h
          exact absurd (hgv.symm.trans hg') (by dsimp [e1]; decide)
        by_cases hu1m : u 1 = -1
        · have hv1_0 : v 1 = 0 := by omega
          have hv0_in : 0 ≤ v 0 ∧ v 0 ≤ (M : ℤ) - 1 := by
            by_contra hnot
            have : v 0 = -1 ∨ v 0 = (M : ℤ) := by omega
            rcases this with h | h
            · have hg' : g v = -e0 := barrierGridDir_col_neg1 M (by omega) (by omega) h
              exact absurd (hgv.symm.trans hg') (by dsimp [e0, e1]; decide)
            · have hg' : g v = e0 := barrierGridDir_col_M M hM_pos (by omega) (by omega) h
              exact absurd (hgv.symm.trans hg') (by dsimp [e0, e1]; decide)
          have hv_bot := hcell_bot (v 0) hv0_in.1 hv0_in.2
          have hg' : g v = -e1 := barrierGridDir_interior_of_K1 M hv0_in.1 (by omega)
            (by omega) (by omega) (hv1_0 ▸ hv_bot)
          exact absurd (hgv.symm.trans hg') (by dsimp [e1]; decide)
        · by_cases hv1p : v 1 = (M : ℤ)
          · have hu1_top : u 1 = (M : ℤ) - 1 := by omega
            have hu0_in : 0 ≤ u 0 ∧ u 0 ≤ (M : ℤ) - 1 := by
              by_contra hnot
              have : u 0 = -1 ∨ u 0 = (M : ℤ) := by omega
              rcases this with h | h
              · have hg' : g u = -e0 := barrierGridDir_col_neg1 M (by omega) (by omega) h
                exact absurd (hgu.symm.trans hg') (by dsimp [e0, e1]; decide)
              · have hg' : g u = e0 := barrierGridDir_col_M M hM_pos (by omega) (by omega) h
                exact absurd (hgu.symm.trans hg') (by dsimp [e0, e1]; decide)
            have hu_top := hcell_top (u 0) hu0_in.1 hu0_in.2
            have hu_no1 : ¬ (cell (u 0, (M : ℤ) - 1) ∩ K₁).Nonempty := by
              rintro ⟨p₁, hp₁_c, hp₁_k⟩
              obtain ⟨p₂, hp₂_c, hp₂_k⟩ := hu_top
              have h1 := hcell_diam_lt hp₁_c hp₂_c
              have h2 := hδ_le p₁ hp₁_k p₂ hp₂_k
              linarith
            have hg' : g u = e1 := barrierGridDir_interior_of_K2 M hu0_in.1 (by omega)
              (by omega) (by omega) (hu1_top ▸ hu_no1) (hu1_top ▸ hu_top)
            exact absurd (hgu.symm.trans hg') (by dsimp [e1]; decide)
          · have hu0_in : 0 ≤ u 0 ∧ u 0 ≤ (M : ℤ) - 1 := by
              by_contra hnot
              have : u 0 = -1 ∨ u 0 = (M : ℤ) := by omega
              rcases this with h | h
              · have hg' : g u = -e0 := barrierGridDir_col_neg1 M (by omega) (by omega) h
                exact absurd (hgu.symm.trans hg') (by dsimp [e0, e1]; decide)
              · have hg' : g u = e0 := barrierGridDir_col_M M hM_pos (by omega) (by omega) h
                exact absurd (hgu.symm.trans hg') (by dsimp [e0, e1]; decide)
            have hv0_in : 0 ≤ v 0 ∧ v 0 ≤ (M : ℤ) - 1 := by
              by_contra hnot
              have : v 0 = -1 ∨ v 0 = (M : ℤ) := by omega
              rcases this with h | h
              · have hg' : g v = -e0 := barrierGridDir_col_neg1 M (by omega) (by omega) h
                exact absurd (hgv.symm.trans hg') (by dsimp [e0, e1]; decide)
              · have hg' : g v = e0 := barrierGridDir_col_M M hM_pos (by omega) (by omega) h
                exact absurd (hgv.symm.trans hg') (by dsimp [e0, e1]; decide)
            have hu_K1 : (cell (u 0, u 1) ∩ K₁).Nonempty :=
              barrierGridDir_interior_of_eq_neg_e1 M hu0_in.1 (by omega) (by omega) (by omega) hgu
            have hv_K2 : (cell (v 0, v 1) ∩ K₂).Nonempty :=
              barrierGridDir_interior_of_eq_e1 M hv0_in.1 (by omega) (by omega) (by omega) hgv
            obtain ⟨k₁, hk₁_c, hk₁_mem⟩ := hu_K1
            obtain ⟨k₂, hk₂_c, hk₂_mem⟩ := hv_K2
            obtain ⟨w, hw_u, hw_v⟩ := hcell_inter hdu0 hdu1
            have hd1 := hcell_diam_lt hk₁_c hw_u
            have hd2 := hcell_diam_lt hw_v hk₂_c
            have htri := dist_triangle k₁ w k₂
            have hδ_le' := hδ_le k₁ hk₁_mem k₂ hk₂_mem
            linarith
      have hpair_e0 : ∀ u v : Fin 2 → ℤ,
          -1 ≤ u 0 → u 0 ≤ (M : ℤ) → -1 ≤ u 1 → u 1 ≤ (M : ℤ) →
          -1 ≤ v 0 → v 0 ≤ (M : ℤ) → -1 ≤ v 1 → v 1 ≤ (M : ℤ) →
          |u 0 - v 0| ≤ 1 → |u 1 - v 1| ≤ 1 → g u = -e0 → g v = e0 → False := by
        intro u v hu0l hu0h hu1l hu1h hv0l hv0h hv1l hv1h hdu0 hdu1 hgu hgv
        obtain ⟨hdu0l, hdu0r⟩ := abs_le.mp hdu0
        obtain ⟨hdu1l, hdu1r⟩ := abs_le.mp hdu1
        have hu1_in : 0 ≤ u 1 ∧ u 1 ≤ (M : ℤ) - 1 := by
          by_contra hnot
          have : u 1 = -1 ∨ u 1 = (M : ℤ) := by omega
          rcases this with h | h
          · have hg' : g u = -e1 := barrierGridDir_row_neg1 M h
            exact absurd (hgu.symm.trans hg') (by dsimp [e0, e1]; decide)
          · have hg' : g u = e1 := barrierGridDir_row_M M hM_pos h
            exact absurd (hgu.symm.trans hg') (by dsimp [e0, e1]; decide)
        have hv1_in : 0 ≤ v 1 ∧ v 1 ≤ (M : ℤ) - 1 := by
          by_contra hnot
          have : v 1 = -1 ∨ v 1 = (M : ℤ) := by omega
          rcases this with h | h
          · have hg' : g v = -e1 := barrierGridDir_row_neg1 M h
            exact absurd (hgv.symm.trans hg') (by dsimp [e0, e1]; decide)
          · have hg' : g v = e1 := barrierGridDir_row_M M hM_pos h
            exact absurd (hgv.symm.trans hg') (by dsimp [e0, e1]; decide)
        have hu0_ne_top : u 0 ≠ (M : ℤ) := by
          intro h
          have hg' : g u = e0 := barrierGridDir_col_M M hM_pos hu1_in.1 (by omega) h
          exact absurd (hgu.symm.trans hg') (by dsimp [e0]; decide)
        have hv0_ne_bot : v 0 ≠ -1 := by
          intro h
          have hg' : g v = -e0 := barrierGridDir_col_neg1 M hv1_in.1 (by omega) h
          exact absurd (hgv.symm.trans hg') (by dsimp [e0]; decide)
        by_cases hu0m : u 0 = -1
        · have hv0_0 : v 0 = 0 := by omega
          have hv_sub_UR : cell (v 0, v 1) ⊆ UR := by
            obtain ⟨h1, h2, h3⟩ := barrierGridDir_interior_of_eq_e0 M (by omega) (by omega)
              hv1_in.1 (by omega) hgv
            rcases hcell_split_U (by omega) (by omega) hv1_in.1 hv1_in.2 h1 h2 with hs | hs
            · exfalso; exact h3 ⟨_, hcell_ne, hs hcell_ne⟩
            · exact hs
          have hq_mem : mkPlanePt x_l (yPt (v 1)) ∈ cell (v 0, v 1) := by
            have hx0 : xPt 0 = x_l := by simp [xPt]
            simpa [hv0_0, hx0] using hcell_ne (a := v 0) (b := v 1)
          exact Set.disjoint_left.mp hUR_wall (hv_sub_UR hq_mem) (mkPlanePt_zero _ _)
        · by_cases hv0p : v 0 = (M : ℤ)
          · have hu0_top : u 0 = (M : ℤ) - 1 := by omega
            have hu_sub_UL : cell (u 0, u 1) ⊆ UL := by
              obtain ⟨h1, h2, h3⟩ := barrierGridDir_interior_of_eq_neg_e0 M (by omega) (by omega)
                hu1_in.1 (by omega) hgu
              rcases hcell_split_U (by omega) (by omega) hu1_in.1 hu1_in.2 h1 h2 with hs | hs
              · exact hs
              · exfalso
                obtain ⟨q, hqc, hqUL⟩ := h3
                exact Set.disjoint_left.mp hU_disj hqUL (hs hqc)
            have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
            have hxM : xPt ((M : ℤ) - 1 + 1) = x_r := by
              dsimp only [xPt]
              have hnum : ((((M : ℤ) - 1 + 1 : ℤ) : ℝ)) = (M : ℝ) := by push_cast; ring
              rw [hnum, div_self hMR, one_mul]
              ring
            let q := mkPlanePt x_r (yPt (u 1))
            have hq_cell : q ∈ cell (u 0, u 1) := by
              have hmem := hcell_ne (a := u 0) (b := u 1)
              rw [hu0_top] at hmem ⊢
              dsimp only [q, cell] at hmem ⊢
              rw [mem_rect_iff, mkPlanePt_zero, mkPlanePt_one] at hmem ⊢
              exact ⟨hxM ▸ (hmem.1.trans hmem.2.1), hxM ▸ le_rfl, hmem.2.2.1, hmem.2.2.2⟩
            exact Set.disjoint_left.mp hUL_wall (hu_sub_UL hq_cell) (mkPlanePt_zero _ _)
          · have hu_sub_UL : cell (u 0, u 1) ⊆ UL := by
              obtain ⟨h1, h2, h3⟩ := barrierGridDir_interior_of_eq_neg_e0 M (by omega) (by omega)
                hu1_in.1 (by omega) hgu
              rcases hcell_split_U (by omega) (by omega) hu1_in.1 hu1_in.2 h1 h2 with hs | hs
              · exact hs
              · exfalso
                obtain ⟨q, hqc, hqUL⟩ := h3
                exact Set.disjoint_left.mp hU_disj hqUL (hs hqc)
            have hv_sub_UR : cell (v 0, v 1) ⊆ UR := by
              obtain ⟨h1, h2, h3⟩ := barrierGridDir_interior_of_eq_e0 M (by omega) (by omega)
                hv1_in.1 (by omega) hgv
              rcases hcell_split_U (by omega) (by omega) hv1_in.1 hv1_in.2 h1 h2 with hs | hs
              · exfalso; exact h3 ⟨_, hcell_ne, hs hcell_ne⟩
              · exact hs
            obtain ⟨w, hw_u, hw_v⟩ := hcell_inter hdu0 hdu1
            exact Set.disjoint_left.mp hU_disj (hu_sub_UL hw_u) (hv_sub_UR hw_v)
      intro heq
      rcases hg_mem x with hgx | hgx | hgx | hgx
      · have hgy : g y = -e0 := by rw [← neg_neg (g y), ← heq, hgx]
        exact hpair_e0 y x hy0l hy0h hy1l hy1h hx0l hx0h hx1l hx1h
          (by simpa [abs_sub_comm] using hdx) (by simpa [abs_sub_comm] using hdy) hgy hgx
      · have hgy : g y = e0 := by
          have := congrArg Neg.neg heq; simpa [hgx] using this.symm
        exact hpair_e0 x y hx0l hx0h hx1l hx1h hy0l hy0h hy1l hy1h hdx hdy hgx hgy
      · have hgy : g y = -e1 := by rw [← neg_neg (g y), ← heq, hgx]
        exact hpair_e1 y x hy0l hy0h hy1l hy1h hx0l hx0h hx1l hx1h
          (by simpa [abs_sub_comm] using hdx) (by simpa [abs_sub_comm] using hdy) hgy hgx
      · have hgy : g y = e1 := by
          have := congrArg Neg.neg heq; simpa [hgx] using this.symm
        exact hpair_e1 x y hx0l hx0h hx1l hx1h hy0l hy0h hy1l hy1h hdx hdy hgx hgy
    have hfilter_eq : C.boundaryFacets.filter (IsBadCube g 1) =
        {⟨fun j => if j = 0 then (M : ℤ) else (M : ℤ) - 1, {1}⟩} :=
      barrier_boundaryFacets_filter_eq M hM_pos cell K₁ K₂ UL
    have hodd : Odd (C.boundaryFacets.filter (IsBadCube g (2 - 1))).card := by
      change Odd (C.boundaryFacets.filter (IsBadCube g 1)).card
      rw [hfilter_eq, Finset.card_singleton]
      exact odd_one
    obtain ⟨x, _, hx0_eq⟩ := exists_zero_of_odd_boundary_badCubes hside hdp hodd
    exact pm_stdBasis_ne_zero (g x) (hg_mem x) hx0_eq

end VerticalCrossing

end Papers.arxiv_1806_04742

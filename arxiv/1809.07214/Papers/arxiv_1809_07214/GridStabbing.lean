module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.GridBridge

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Stabbing Properties of Rectilinear Subdivisions

Proves the key structural facts linking bounded faces of a rectilinear planar subdivision to its
discrete Hanan grid and subdivision vertices (Section 2.2 of arXiv:1809.07214):

## Main results

* `boundedOpenFaces_eq_empty_of_degenerate`: 1D/empty arrangements have no bounded faces.
* `boundedFaces_finite`: every valid subdivision has finitely many bounded faces.
* `boundedFaces_eq_image_comp`: exact closed-face bijection with non-exterior components of
  `gridGraph segs`.
* `exists_vertex_stabbing_of_point`: every point hitting at least one bounded face can be snapped
  to a subdivision vertex hitting every bounded face that the point hits.
* `exists_optimal_vertex_stabbing`: every stabbing set `S ⊆ ℝ × ℝ` can be replaced by a stabbing
  set of subdivision vertices of no larger cardinality.
* `card_faces_at_point_le_four`: every point in `ℝ × ℝ` belongs to at most four bounded faces.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Set

/-! ### 1. Degenerate Arrangements and Face Finiteness -/

private theorem joinedIn_of_seg {S : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hsub : _root_.segment ℝ a b ⊆ S) : JoinedIn S a b :=
  ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn
    a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) |>.mono hsub

private theorem mem_connectedComponentIn_of_joinedIn {S : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (h : JoinedIn S a b) : b ∈ connectedComponentIn S a := by
  obtain ⟨γ, hγ⟩ := h
  exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
    ⟨0, γ.source⟩ (Set.range_subset_iff.mpr hγ) ⟨1, γ.target⟩

/-- When `xCount segs = 0` or `yCount segs = 0`, every segment lies on a single line (or `segs` is
empty), so `(arrangement segs)ᶜ` has no bounded connected components. -/
theorem boundedOpenFaces_eq_empty_of_degenerate {segs : SubdivisionInput}
    (hdeg : xCount segs = 0 ∨ yCount segs = 0) :
    boundedOpenFaces segs = ∅ := by
  ext U
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, rfl, hbdd⟩
  let M : ℝ :=
    ((segs.flatMap fun s => [|s.1.1|, |s.1.2|, |s.2.1|, |s.2.2|]).foldr max 0 : ℤ) + 1
  have hM_bound : ∀ p ∈ arrangement segs, -M < p.1 ∧ p.1 < M ∧ -M < p.2 ∧ p.2 < M := by
    intro p hp
    rw [mem_arrangement_iff] at hp
    obtain ⟨s, hs, hps⟩ := hp
    have hfold : ∀ (l : List ℤ) (a : ℤ), a ∈ l → a ≤ l.foldr max 0 := by
      intro l; induction l with
      | nil => intro _ h; simp at h
      | cons b l ih =>
        intro a ha; rcases List.mem_cons.mp ha with rfl | ha
        · exact le_max_left _ _
        · exact (ih a ha).trans (le_max_right _ _)
    have hle_M : ∀ z : ℤ, z ∈ [|s.1.1|, |s.1.2|, |s.2.1|, |s.2.2|] → (z : ℝ) < M := by
      intro z hz
      have hmem : z ∈ segs.flatMap (fun s : SegmentInput => [|s.1.1|, |s.1.2|, |s.2.1|, |s.2.2|]) :=
        List.mem_flatMap.mpr ⟨s, hs, hz⟩
      have := hfold _ z hmem
      dsimp [M]; exact_mod_cast (by omega : z < _ + 1)
    have h1 : |(s.1.1 : ℝ)| < M := by exact_mod_cast hle_M |s.1.1| (by simp)
    have h2 : |(s.1.2 : ℝ)| < M := by exact_mod_cast hle_M |s.1.2| (by simp)
    have h3 : |(s.2.1 : ℝ)| < M := by exact_mod_cast hle_M |s.2.1| (by simp)
    have h4 : |(s.2.2 : ℝ)| < M := by exact_mod_cast hle_M |s.2.2| (by simp)
    obtain ⟨hpx, hpy⟩ := Cslib.Orthogonal.mem_segment_bounds hps
    rw [abs_lt] at h1 h2 h3 h4; rw [Set.mem_uIcc] at hpx hpy
    exact ⟨by rcases hpx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith,
      by rcases hpx with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith,
      by rcases hpy with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith,
      by rcases hpy with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith⟩
  have hseg_M_x : ∀ y₁ y₂ : ℝ, _root_.segment ℝ (M, y₁) (M, y₂) ⊆ (arrangement segs)ᶜ := by
    intro y₁ y₂ q hq harr; obtain ⟨a, b, _, _, hab, rfl⟩ := hq
    have h1 : (a • (M, y₁) + b • (M, y₂)).1 = M := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc a * M + b * M = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
    linarith [(hM_bound _ harr).2.1]
  have hseg_M_y : ∀ x₁ x₂ : ℝ, _root_.segment ℝ (x₁, M) (x₂, M) ⊆ (arrangement segs)ᶜ := by
    intro x₁ x₂ q hq harr; obtain ⟨a, b, _, _, hab, rfl⟩ := hq
    have h2 : (a • (x₁, M) + b • (x₂, M)).2 = M := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc a * M + b * M = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
    linarith [(hM_bound _ harr).2.2.2]
  have hpath1 : JoinedIn (arrangement segs)ᶜ x (M, M) := by
    rcases hdeg with hx0 | hy0
    · have hxlen : (xCoords segs).length ≤ 1 := by rw [xCount_eq] at hx0; omega
      have hline : ∀ p ∈ arrangement segs, p.1 = xAt segs 0 := by
        intro p hp
        rw [mem_arrangement_iff] at hp
        obtain ⟨s, hs, hps⟩ := hp
        obtain ⟨k1, hk1, h1eq⟩ := List.mem_iff_getElem.mp
          ((mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩)
        obtain ⟨k2, hk2, h2eq⟩ := List.mem_iff_getElem.mp
          ((mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩)
        have hs1 : s.1.1 = xInt segs 0 := by
          have hk0 : k1 = 0 := by omega
          subst hk0; rw [xInt_eq, List.getD_eq_getElem _ _ hk1]; exact h1eq.symm
        have hs2 : s.2.1 = xInt segs 0 := by
          have hk0 : k2 = 0 := by omega
          subst hk0; rw [xInt_eq, List.getD_eq_getElem _ _ hk2]; exact h2eq.symm
        obtain ⟨hpx, _⟩ := Cslib.Orthogonal.mem_segment_bounds hps
        rw [hs1, hs2, Set.uIcc_self, Set.mem_singleton_iff] at hpx; exact hpx
      by_cases hxline : x.1 = xAt segs 0
      · refine (joinedIn_of_seg (S := (arrangement segs)ᶜ) fun q hq harr => ?_).trans
          (joinedIn_of_seg (hseg_M_x x.2 M))
        by_cases hqx : q = x; · exact hx (hqx ▸ harr)
        obtain ⟨a, b, _, hb, hab, rfl⟩ := hq
        have hb0 : 0 < b := by
          by_contra hb'; push Not at hb'
          exact hqx (by simp [le_antisymm hb' hb, show a = 1 by linarith])
        have hq1 := hline _ harr
        have hMgt : xAt segs 0 < M := hq1 ▸ (hM_bound _ harr).2.1
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hxline] at hq1
        have hdiff : a * xAt segs 0 + b * M - xAt segs 0 = b * (M - xAt segs 0) := by
          calc a * xAt segs 0 + b * M - xAt segs 0
              = a * xAt segs 0 + b * M - (a + b) * xAt segs 0 := by rw [hab, one_mul]
            _ = b * (M - xAt segs 0) := by ring
        have hpos : 0 < b * (M - xAt segs 0) := mul_pos hb0 (by linarith)
        linarith
      · refine (joinedIn_of_seg (S := (arrangement segs)ᶜ) fun q hq harr => ?_).trans
          (joinedIn_of_seg (hseg_M_y x.1 M))
        obtain ⟨a, b, _, _, hab, rfl⟩ := hq
        have hq1 : (a • x + b • (x.1, M)).1 = x.1 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc a * x.1 + b * x.1 = (a + b) * x.1 := by ring
            _ = x.1 := by rw [hab, one_mul]
        exact hxline (hq1.symm.trans (hline _ harr))
    · have hylen : (yCoords segs).length ≤ 1 := by rw [yCount_eq] at hy0; omega
      have hline : ∀ p ∈ arrangement segs, p.2 = yAt segs 0 := by
        intro p hp
        rw [mem_arrangement_iff] at hp
        obtain ⟨s, hs, hps⟩ := hp
        obtain ⟨k1, hk1, h1eq⟩ := List.mem_iff_getElem.mp
          ((mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩)
        obtain ⟨k2, hk2, h2eq⟩ := List.mem_iff_getElem.mp
          ((mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩)
        have hs1 : s.1.2 = yInt segs 0 := by
          have hk0 : k1 = 0 := by omega
          subst hk0; rw [yInt_eq, List.getD_eq_getElem _ _ hk1]; exact h1eq.symm
        have hs2 : s.2.2 = yInt segs 0 := by
          have hk0 : k2 = 0 := by omega
          subst hk0; rw [yInt_eq, List.getD_eq_getElem _ _ hk2]; exact h2eq.symm
        obtain ⟨_, hpy⟩ := Cslib.Orthogonal.mem_segment_bounds hps
        rw [hs1, hs2, Set.uIcc_self, Set.mem_singleton_iff] at hpy; exact hpy
      by_cases hyline : x.2 = yAt segs 0
      · refine (joinedIn_of_seg (S := (arrangement segs)ᶜ) fun q hq harr => ?_).trans
          (joinedIn_of_seg (hseg_M_y x.1 M))
        by_cases hqx : q = x; · exact hx (hqx ▸ harr)
        obtain ⟨a, b, _, hb, hab, rfl⟩ := hq
        have hb0 : 0 < b := by
          by_contra hb'; push Not at hb'
          exact hqx (by simp [le_antisymm hb' hb, show a = 1 by linarith])
        have hq2 := hline _ harr
        have hMgt : yAt segs 0 < M := hq2 ▸ (hM_bound _ harr).2.2.2
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hyline] at hq2
        have hdiff : a * yAt segs 0 + b * M - yAt segs 0 = b * (M - yAt segs 0) := by
          calc a * yAt segs 0 + b * M - yAt segs 0
              = a * yAt segs 0 + b * M - (a + b) * yAt segs 0 := by rw [hab, one_mul]
            _ = b * (M - yAt segs 0) := by ring
        have hpos : 0 < b * (M - yAt segs 0) := mul_pos hb0 (by linarith)
        linarith
      · refine (joinedIn_of_seg (S := (arrangement segs)ᶜ) fun q hq harr => ?_).trans
          (joinedIn_of_seg (hseg_M_x x.2 M))
        obtain ⟨a, b, _, _, hab, rfl⟩ := hq
        have hq2 : (a • x + b • (M, x.2)).2 = x.2 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc a * x.2 + b * x.2 = (a + b) * x.2 := by ring
            _ = x.2 := by rw [hab, one_mul]
        exact hyline (hq2.symm.trans (hline _ harr))
  have hM0_in : (M, (0 : ℝ)) ∈ connectedComponentIn (arrangement segs)ᶜ x :=
    mem_connectedComponentIn_of_joinedIn (hpath1.trans (joinedIn_of_seg (hseg_M_x M 0)))
  have hjoin_ray : ∀ t : ℝ, 0 ≤ t →
      (M + t, (0 : ℝ)) ∈ connectedComponentIn (arrangement segs)ᶜ x := by
    intro t ht; rw [connectedComponentIn_eq hM0_in]
    exact mem_connectedComponentIn_of_joinedIn
      (joinedIn_of_seg (S := (arrangement segs)ᶜ) fun q hq harr => by
        obtain ⟨a, b, _, hb, hab, rfl⟩ := hq
        have h1 : (a • (M, (0 : ℝ)) + b • (M + t, (0 : ℝ))).1 = M + b * t := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc a * M + b * (M + t) = (a + b) * M + b * t := by ring
            _ = M + b * t := by rw [hab, one_mul]
        linarith [(hM_bound _ harr).2.1, mul_nonneg hb ht])
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  have hd := hC (hjoin_ray 0 le_rfl) (hjoin_ray (max C 0 + 1) (by linarith [le_max_right C 0]))
  have hge : max C 0 + 1 ≤ dist (M + 0, (0 : ℝ)) (M + (max C 0 + 1), (0 : ℝ)) := by
    calc max C 0 + 1 ≤ |(M + 0) - (M + (max C 0 + 1))| := by
          rw [show (M + 0) - (M + (max C 0 + 1)) = -(max C 0 + 1) by ring, abs_neg,
            abs_of_nonneg (by linarith [le_max_right C 0])]
      _ = dist (M + 0) (M + (max C 0 + 1)) := (Real.dist_eq _ _).symm
      _ ≤ _ := le_max_left _ _
  linarith [le_max_left C 0]

/-- Every valid rectilinear subdivision has only finitely many bounded faces. -/
theorem boundedFaces_finite {segs : SubdivisionInput} (hval : IsValidSubdivision segs) :
    (boundedFaces segs).Finite := by
  by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
  · rw [boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)]
    exact Set.finite_empty
  · push Not at hdeg
    have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
    have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
    rw [boundedFaces_eq_image, boundedOpenFaces_eq_image_compRegion hval hx hy]
    exact ((Set.toFinite _).image _).image _

/-- Exact characterization of `boundedFaces segs` in the nondegenerate case. -/
theorem boundedFaces_eq_image_comp {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs) :
    boundedFaces segs =
      (fun C => closure (compRegion segs hx hy C)) ''
        {C | C ≠ (gridGraph segs).connectedComponentMk none} := by
  rw [boundedFaces_eq_image, boundedOpenFaces_eq_image_compRegion hval hx hy, Set.image_image]

/-- Membership in a bounded closed face equals membership in some closed cell of its component. -/
theorem mem_closure_compRegion_iff {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hne : C ≠ (gridGraph segs).connectedComponentMk none) {p : ℝ × ℝ} :
    p ∈ closure (compRegion segs hx hy C) ↔
      ∃ c : GridCell segs, some c ∈ C.supp ∧ p ∈ closedCell segs c := by
  rw [closure_compRegion_eq_biUnion_closedCell hval hx hy hne]
  simp only [Set.mem_iUnion, exists_prop]

/-! ### 2. Subdivision Vertices from Orthogonal Walls -/

private theorem gridPoint_mem_subdivisionVertices {segs : SubdivisionInput} {i j : ℕ}
    (hv : ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
      min s.1.2 s.2.2 ≤ yInt segs j ∧ yInt segs j ≤ max s.1.2 s.2.2)
    (hh : ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
      min s.1.1 s.2.1 ≤ xInt segs i ∧ xInt segs i ≤ max s.1.1 s.2.1) :
    (xInt segs i, yInt segs j) ∈ subdivisionVertices segs := by
  obtain ⟨sv, hsv, hvx, hvxi, hvlo, hvhi⟩ := hv
  obtain ⟨sh, hsh, hhy, hhyj, hhlo, hhhi⟩ := hh
  apply hvIntersection_mem_subdivisionVertices hsh hsv
  rw [hvIntersection_eq]
  split_ifs with h
  · rw [hvxi, hhyj]
  · exact absurd ⟨hhy, hvx, hvxi ▸ hhlo, hvxi ▸ hhhi, hhyj ▸ hvlo, hhyj ▸ hvhi⟩ h

private theorem vWall_witness_bot {segs : SubdivisionInput} {i j : ℕ}
    (hj : j + 1 < (yCoords segs).length) (hw : vWall segs i j = true) :
    ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
      min s.1.2 s.2.2 ≤ yInt segs j ∧ yInt segs j ≤ max s.1.2 s.2.2 := by
  obtain ⟨s, hs, hvx, hxi, hlo, hhi⟩ := vWall_eq_true_iff.mp hw
  exact ⟨s, hs, hvx, hxi, hlo, le_trans (yInt_lt_yInt (Nat.lt_succ_self j) hj).le hhi⟩

private theorem vWall_witness_top {segs : SubdivisionInput} {i j : ℕ}
    (hj : j + 1 < (yCoords segs).length) (hw : vWall segs i j = true) :
    ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
      min s.1.2 s.2.2 ≤ yInt segs (j + 1) ∧ yInt segs (j + 1) ≤ max s.1.2 s.2.2 := by
  obtain ⟨s, hs, hvx, hxi, hlo, hhi⟩ := vWall_eq_true_iff.mp hw
  exact ⟨s, hs, hvx, hxi, le_trans hlo (yInt_lt_yInt (Nat.lt_succ_self j) hj).le, hhi⟩

private theorem hWall_witness_left {segs : SubdivisionInput} {i j : ℕ}
    (hi : i + 1 < (xCoords segs).length) (hw : hWall segs i j = true) :
    ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
      min s.1.1 s.2.1 ≤ xInt segs i ∧ xInt segs i ≤ max s.1.1 s.2.1 := by
  obtain ⟨s, hs, hhy, hyj, hlo, hhi⟩ := hWall_eq_true_iff.mp hw
  exact ⟨s, hs, hhy, hyj, hlo, le_trans (xInt_lt_xInt (Nat.lt_succ_self i) hi).le hhi⟩

private theorem hWall_witness_right {segs : SubdivisionInput} {i j : ℕ}
    (hi : i + 1 < (xCoords segs).length) (hw : hWall segs i j = true) :
    ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
      min s.1.1 s.2.1 ≤ xInt segs (i + 1) ∧ xInt segs (i + 1) ≤ max s.1.1 s.2.1 := by
  obtain ⟨s, hs, hhy, hyj, hlo, hhi⟩ := hWall_eq_true_iff.mp hw
  exact ⟨s, hs, hhy, hyj, le_trans hlo (xInt_lt_xInt (Nat.lt_succ_self i) hi).le, hhi⟩

/-! ### 3. Vertex-Snapping for One or Two Bounded Components -/

/-- Every bounded component of `gridGraph segs` contains a subdivision vertex in its closed face
(specifically the bottom-left corner of its lexicographically smallest cell). -/
theorem exists_vertex_in_bounded_comp {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hne : C ≠ (gridGraph segs).connectedComponentMk none) :
    ∃ v ∈ subdivisionVertices segs, realPoint v ∈ closure (compRegion segs hx hy C) := by
  classical
  obtain ⟨u, hu⟩ := C.nonempty_supp
  have hu_ne : u ≠ none := fun h => hne (by rw [← (C.mem_supp_iff u).mp hu, h])
  obtain ⟨c₀, rfl⟩ := Option.ne_none_iff_exists'.mp hu_ne
  let cols : Finset (Fin (xCount segs)) :=
    Finset.univ.filter fun i => ∃ j : Fin (yCount segs), some (i, j) ∈ C.supp
  have hcols_ne : cols.Nonempty := ⟨c₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₀.2, hu⟩⟩
  let i₀ := cols.min' hcols_ne
  have hi₀_mem : ∃ j : Fin (yCount segs), some (i₀, j) ∈ C.supp :=
    (Finset.mem_filter.mp (Finset.min'_mem cols hcols_ne)).2
  let rows : Finset (Fin (yCount segs)) :=
    Finset.univ.filter fun j => some (i₀, j) ∈ C.supp
  have hrows_ne : rows.Nonempty :=
    let ⟨j, hj⟩ := hi₀_mem; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ := rows.min' hrows_ne
  have hc_mem : some (i₀, j₀) ∈ C.supp := (Finset.mem_filter.mp (Finset.min'_mem rows hrows_ne)).2
  have hv_true : vWall segs i₀.1 j₀.1 = true := by
    by_contra hvf
    have hvf' := Bool.eq_false_iff.mpr hvf
    by_cases hi0 : i₀.1 = 0
    · have hadj : (gridGraph segs).Adj (some (i₀, j₀)) none :=
        ⟨by simp, Or.inl (Or.inl ⟨hi0, hi0 ▸ hvf'⟩)⟩
      exact hne (((C.mem_supp_iff _).mp hc_mem).symm.trans
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let i' : Fin (xCount segs) := ⟨i₀.1 - 1, by omega⟩
      have hadj : (gridGraph segs).Adj (some (i', j₀)) (some (i₀, j₀)) :=
        ⟨by intro h; have :=
          congrArg (fun x => x.1.1) (Option.some.inj h); dsimp [i'] at this; omega,
         Or.inl (Or.inl ⟨by dsimp [i']; omega, rfl, by
           have : i'.1 + 1 = i₀.1 := by dsimp [i']; omega
           rw [this]; exact hvf'⟩)⟩
      have hi'_mem : some (i', j₀) ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
          ((C.mem_supp_iff _).mp hc_mem)
      have hle : i₀ ≤ i' :=
        Finset.min'_le cols i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hi'_mem⟩)
      exact absurd hle (not_le.mpr (show i'.1 < i₀.1 by dsimp [i']; omega))
  have hh_true : hWall segs i₀.1 j₀.1 = true := by
    by_contra hhf
    have hhf' := Bool.eq_false_iff.mpr hhf
    by_cases hj0 : j₀.1 = 0
    · have hadj : (gridGraph segs).Adj (some (i₀, j₀)) none :=
        ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨hj0, hj0 ▸ hhf'⟩)))⟩
      exact hne (((C.mem_supp_iff _).mp hc_mem).symm.trans
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let j' : Fin (yCount segs) := ⟨j₀.1 - 1, by omega⟩
      have hadj : (gridGraph segs).Adj (some (i₀, j')) (some (i₀, j₀)) :=
        ⟨by intro h; have :=
          congrArg (fun x => x.2.1) (Option.some.inj h); dsimp [j'] at this; omega,
         Or.inl (Or.inr ⟨by dsimp [j']; omega, rfl, by
           have : j'.1 + 1 = j₀.1 := by dsimp [j']; omega
           rw [this]; exact hhf'⟩)⟩
      have hj'_mem : some (i₀, j') ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
          ((C.mem_supp_iff _).mp hc_mem)
      have hle : j₀ ≤ j' :=
        Finset.min'_le rows j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_mem⟩)
      exact absurd hle (not_le.mpr (show j'.1 < j₀.1 by dsimp [j']; omega))
  refine ⟨(xInt segs i₀.1, yInt segs j₀.1),
    gridPoint_mem_subdivisionVertices (vWall_witness_bot (fin_y_succ_lt j₀) hv_true)
      (hWall_witness_left (fin_x_succ_lt i₀) hh_true), ?_⟩
  rw [mem_closure_compRegion_iff hval hx hy hne]
  obtain ⟨hxb, hyb⟩ := cell_bounds_lt (segs := segs) (i₀, j₀)
  exact ⟨(i₀, j₀), hc_mem, ⟨⟨le_rfl, hxb.le⟩, ⟨le_rfl, hyb.le⟩⟩⟩

private theorem exists_vertex_shared_by_two_vCells {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {iL iR : Fin (xCount segs)} (hi : iR.1 = iL.1 + 1) (j : Fin (yCount segs))
    {C₁ C₂ : (gridGraph segs).ConnectedComponent}
    (h1ne : C₁ ≠ (gridGraph segs).connectedComponentMk none)
    (h2ne : C₂ ≠ (gridGraph segs).connectedComponentMk none)
    (h12 : C₁ ≠ C₂)
    (h1 : some (iL, j) ∈ C₁.supp) (h2 : some (iR, j) ∈ C₂.supp) :
    ∃ v ∈ subdivisionVertices segs,
      realPoint v ∈ closure (compRegion segs hx hy C₁) ∧
      realPoint v ∈ closure (compRegion segs hx hy C₂) := by
  classical
  let rows : Finset (Fin (yCount segs)) :=
    Finset.univ.filter fun k => some (iL, k) ∈ C₁.supp ∧ some (iR, k) ∈ C₂.supp
  have hne_rows : rows.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  let j₀ := rows.min' hne_rows
  obtain ⟨h1₀, h2₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem rows hne_rows)).2
  have hv_true : vWall segs iR.1 j₀.1 = true := by
    by_contra hvf
    have hvf' := Bool.eq_false_iff.mpr hvf
    have hadj : (gridGraph segs).Adj (some (iL, j₀)) (some (iR, j₀)) :=
      ⟨by intro h; have := congrArg (fun x => x.1.1) (Option.some.inj h); dsimp only at this; omega,
       Or.inl (Or.inl ⟨hi, rfl, hi ▸ hvf'⟩)⟩
    exact h12 (((C₁.mem_supp_iff _).mp h1₀).symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans ((C₂.mem_supp_iff _).mp h2₀)))
  have hh_or : hWall segs iL.1 j₀.1 = true ∨ hWall segs iR.1 j₀.1 = true := by
    by_contra hboth; push Not at hboth
    have hLf := Bool.eq_false_iff.mpr hboth.1
    have hRf := Bool.eq_false_iff.mpr hboth.2
    by_cases hj0 : j₀.1 = 0
    · have hadj : (gridGraph segs).Adj (some (iL, j₀)) none :=
        ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨hj0, hj0 ▸ hLf⟩)))⟩
      exact h1ne (((C₁.mem_supp_iff _).mp h1₀).symm.trans
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let j' : Fin (yCount segs) := ⟨j₀.1 - 1, by omega⟩
      have hj's : j'.1 + 1 = j₀.1 := by dsimp [j']; omega
      have hadjL : (gridGraph segs).Adj (some (iL, j')) (some (iL, j₀)) :=
        ⟨by intro h; have := congrArg (fun x => x.2.1) (Option.some.inj h)
            dsimp [j'] at this; omega,
         Or.inl (Or.inr ⟨hj's.symm, rfl, hj's ▸ hLf⟩)⟩
      have hadjR : (gridGraph segs).Adj (some (iR, j')) (some (iR, j₀)) :=
        ⟨by intro h; have := congrArg (fun x => x.2.1) (Option.some.inj h)
            dsimp [j'] at this; omega,
         Or.inl (Or.inr ⟨hj's.symm, rfl, hj's ▸ hRf⟩)⟩
      have hj'_mem : j' ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (C₁.mem_supp_iff _).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadjL.reachable).trans
            ((C₁.mem_supp_iff _).mp h1₀)),
        (C₂.mem_supp_iff _).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans
            ((C₂.mem_supp_iff _).mp h2₀))⟩
      exact absurd (Finset.min'_le rows j' hj'_mem)
        (not_le.mpr (show j'.1 < j₀.1 by dsimp [j']; omega))
  have hh_wit : ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j₀.1 ∧
      min s.1.1 s.2.1 ≤ xInt segs iR.1 ∧ xInt segs iR.1 ≤ max s.1.1 s.2.1 := by
    rcases hh_or with hL | hR
    · rw [hi]; exact hWall_witness_right (fin_x_succ_lt iL) hL
    · exact hWall_witness_left (fin_x_succ_lt iR) hR
  refine ⟨(xInt segs iR.1, yInt segs j₀.1),
    gridPoint_mem_subdivisionVertices (vWall_witness_bot (fin_y_succ_lt j₀) hv_true) hh_wit, ?_, ?_⟩
  · rw [mem_closure_compRegion_iff hval hx hy h1ne]
    obtain ⟨hxb, hyb⟩ := cell_bounds_lt (segs := segs) (iL, j₀)
    exact ⟨(iL, j₀), h1₀,
      ⟨⟨by dsimp [realPoint]; rw [hi]; exact hxb.le, by dsimp [realPoint]; rw [hi]⟩,
       ⟨le_rfl, hyb.le⟩⟩⟩
  · rw [mem_closure_compRegion_iff hval hx hy h2ne]
    obtain ⟨hxb, hyb⟩ := cell_bounds_lt (segs := segs) (iR, j₀)
    exact ⟨(iR, j₀), h2₀, ⟨⟨le_rfl, hxb.le⟩, ⟨le_rfl, hyb.le⟩⟩⟩

private theorem exists_vertex_shared_by_two_hCells {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    (i : Fin (xCount segs)) {jB jT : Fin (yCount segs)} (hj : jT.1 = jB.1 + 1)
    {C₁ C₂ : (gridGraph segs).ConnectedComponent}
    (h1ne : C₁ ≠ (gridGraph segs).connectedComponentMk none)
    (h2ne : C₂ ≠ (gridGraph segs).connectedComponentMk none)
    (h12 : C₁ ≠ C₂)
    (h1 : some (i, jB) ∈ C₁.supp) (h2 : some (i, jT) ∈ C₂.supp) :
    ∃ v ∈ subdivisionVertices segs,
      realPoint v ∈ closure (compRegion segs hx hy C₁) ∧
      realPoint v ∈ closure (compRegion segs hx hy C₂) := by
  classical
  let cols : Finset (Fin (xCount segs)) :=
    Finset.univ.filter fun k => some (k, jB) ∈ C₁.supp ∧ some (k, jT) ∈ C₂.supp
  have hne_cols : cols.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  let i₀ := cols.min' hne_cols
  obtain ⟨h1₀, h2₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem cols hne_cols)).2
  have hh_true : hWall segs i₀.1 jT.1 = true := by
    by_contra hhf
    have hhf' := Bool.eq_false_iff.mpr hhf
    have hadj : (gridGraph segs).Adj (some (i₀, jB)) (some (i₀, jT)) :=
      ⟨by intro h; have := congrArg (fun x => x.2.1) (Option.some.inj h); dsimp only at this; omega,
       Or.inl (Or.inr ⟨hj, rfl, hj ▸ hhf'⟩)⟩
    exact h12 (((C₁.mem_supp_iff _).mp h1₀).symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans ((C₂.mem_supp_iff _).mp h2₀)))
  have hv_or : vWall segs i₀.1 jB.1 = true ∨ vWall segs i₀.1 jT.1 = true := by
    by_contra hboth; push Not at hboth
    have hBf := Bool.eq_false_iff.mpr hboth.1
    have hTf := Bool.eq_false_iff.mpr hboth.2
    by_cases hi0 : i₀.1 = 0
    · have hadj : (gridGraph segs).Adj (some (i₀, jB)) none :=
        ⟨by simp, Or.inl (Or.inl ⟨hi0, hi0 ▸ hBf⟩)⟩
      exact h1ne (((C₁.mem_supp_iff _).mp h1₀).symm.trans
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let i' : Fin (xCount segs) := ⟨i₀.1 - 1, by omega⟩
      have hi's : i'.1 + 1 = i₀.1 := by dsimp [i']; omega
      have hadjB : (gridGraph segs).Adj (some (i', jB)) (some (i₀, jB)) :=
        ⟨by intro h; have := congrArg (fun x => x.1.1) (Option.some.inj h)
            dsimp [i'] at this; omega,
         Or.inl (Or.inl ⟨hi's.symm, rfl, hi's ▸ hBf⟩)⟩
      have hadjT : (gridGraph segs).Adj (some (i', jT)) (some (i₀, jT)) :=
        ⟨by intro h; have := congrArg (fun x => x.1.1) (Option.some.inj h)
            dsimp [i'] at this; omega,
         Or.inl (Or.inl ⟨hi's.symm, rfl, hi's ▸ hTf⟩)⟩
      have hi'_mem : i' ∈ cols := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (C₁.mem_supp_iff _).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadjB.reachable).trans
            ((C₁.mem_supp_iff _).mp h1₀)),
        (C₂.mem_supp_iff _).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadjT.reachable).trans
            ((C₂.mem_supp_iff _).mp h2₀))⟩
      exact absurd (Finset.min'_le cols i' hi'_mem)
        (not_le.mpr (show i'.1 < i₀.1 by dsimp [i']; omega))
  have hv_wit : ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i₀.1 ∧
      min s.1.2 s.2.2 ≤ yInt segs jT.1 ∧ yInt segs jT.1 ≤ max s.1.2 s.2.2 := by
    rcases hv_or with hB | hT
    · rw [hj]; exact vWall_witness_top (fin_y_succ_lt jB) hB
    · exact vWall_witness_bot (fin_y_succ_lt jT) hT
  refine ⟨(xInt segs i₀.1, yInt segs jT.1),
    gridPoint_mem_subdivisionVertices hv_wit (hWall_witness_left (fin_x_succ_lt i₀) hh_true), ?_,
      ?_⟩
  · rw [mem_closure_compRegion_iff hval hx hy h1ne]
    obtain ⟨hxb, hyb⟩ := cell_bounds_lt (segs := segs) (i₀, jB)
    exact ⟨(i₀, jB), h1₀,
      ⟨⟨le_rfl, hxb.le⟩,
       ⟨by dsimp [realPoint]; rw [hj]; exact hyb.le, by dsimp [realPoint]; rw [hj]⟩⟩⟩
  · rw [mem_closure_compRegion_iff hval hx hy h2ne]
    obtain ⟨hxb, hyb⟩ := cell_bounds_lt (segs := segs) (i₀, jT)
    exact ⟨(i₀, jT), h2₀, ⟨⟨le_rfl, hxb.le⟩, ⟨le_rfl, hyb.le⟩⟩⟩

/-! ### 4. General Point-to-Vertex Snapping and Optimal Vertex Stabbing -/

private theorem xIdx_unique_of_not_grid {segs : SubdivisionInput} {x : ℝ}
    (hnot : ∀ k < (xCoords segs).length, x ≠ xAt segs k)
    {i₁ i₂ : Fin (xCount segs)}
    (h1 : x ∈ Set.Icc (xAt segs i₁.1) (xAt segs (i₁.1 + 1)))
    (h2 : x ∈ Set.Icc (xAt segs i₂.1) (xAt segs (i₂.1 + 1))) : i₁ = i₂ := by
  ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : xAt segs (i₁.1 + 1) ≤ xAt segs i₂.1 := by
      exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega)
        (lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt i₂))
    exact hnot i₂.1 (lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt i₂))
      (le_antisymm (le_trans h1.2 hle) h2.1)
  · have hle : xAt segs (i₂.1 + 1) ≤ xAt segs i₁.1 := by
      exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega)
        (lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt i₁))
    exact hnot i₁.1 (lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt i₁))
      (le_antisymm (le_trans h2.2 hle) h1.1)

private theorem yIdx_unique_of_not_grid {segs : SubdivisionInput} {y : ℝ}
    (hnot : ∀ k < (yCoords segs).length, y ≠ yAt segs k)
    {j₁ j₂ : Fin (yCount segs)}
    (h1 : y ∈ Set.Icc (yAt segs j₁.1) (yAt segs (j₁.1 + 1)))
    (h2 : y ∈ Set.Icc (yAt segs j₂.1) (yAt segs (j₂.1 + 1))) : j₁ = j₂ := by
  ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : yAt segs (j₁.1 + 1) ≤ yAt segs j₂.1 := by
      exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega)
        (lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt j₂))
    exact hnot j₂.1 (lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt j₂))
      (le_antisymm (le_trans h1.2 hle) h2.1)
  · have hle : yAt segs (j₂.1 + 1) ≤ yAt segs j₁.1 := by
      exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega)
        (lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt j₁))
    exact hnot j₁.1 (lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt j₁))
      (le_antisymm (le_trans h2.2 hle) h1.1)

private theorem xIdx_at_grid {segs : SubdivisionInput} {k : ℕ} (hk : k < (xCoords segs).length)
    {i : Fin (xCount segs)}
    (hi : xAt segs k ∈ Set.Icc (xAt segs i.1) (xAt segs (i.1 + 1))) :
    i.1 = k ∨ i.1 + 1 = k := by
  have hle1 : i.1 ≤ k := by
    by_contra hlt; push Not at hlt
    linarith [xAt_lt_xAt (segs := segs) hlt (lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt i)), hi.1]
  have hle2 : k ≤ i.1 + 1 := by
    by_contra hlt; push Not at hlt
    linarith [xAt_lt_xAt (segs := segs) hlt hk, hi.2]
  omega

private theorem yIdx_at_grid {segs : SubdivisionInput} {k : ℕ} (hk : k < (yCoords segs).length)
    {j : Fin (yCount segs)}
    (hj : yAt segs k ∈ Set.Icc (yAt segs j.1) (yAt segs (j.1 + 1))) :
    j.1 = k ∨ j.1 + 1 = k := by
  have hle1 : j.1 ≤ k := by
    by_contra hlt; push Not at hlt
    linarith [yAt_lt_yAt (segs := segs) hlt (lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt j)), hj.1]
  have hle2 : k ≤ j.1 + 1 := by
    by_contra hlt; push Not at hlt
    linarith [yAt_lt_yAt (segs := segs) hlt hk, hj.2]
  omega

/-- Every point `p ∈ ℝ × ℝ` hitting at least one bounded face can be replaced by a subdivision
vertex `v ∈ subdivisionVertices segs` hitting every bounded face that `p` hits. -/
theorem exists_vertex_stabbing_of_point {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) {p : ℝ × ℝ}
    (hhit : ∃ f ∈ boundedFaces segs, p ∈ f) :
    ∃ v ∈ subdivisionVertices segs, ∀ f ∈ boundedFaces segs, p ∈ f → realPoint v ∈ f := by
  classical
  have hx : 0 < xCount segs := by
    by_contra h0; push Not at h0
    obtain ⟨f, hf, _⟩ := hhit
    have hemp : boundedFaces segs = ∅ :=
      boundedFaces_eq_empty_of_open_empty
        (boundedOpenFaces_eq_empty_of_degenerate (Or.inl (Nat.eq_zero_of_le_zero h0)))
    rw [hemp] at hf; exact hf
  have hy : 0 < yCount segs := by
    by_contra h0; push Not at h0
    obtain ⟨f, hf, _⟩ := hhit
    have hemp : boundedFaces segs = ∅ :=
      boundedFaces_eq_empty_of_open_empty
        (boundedOpenFaces_eq_empty_of_degenerate (Or.inr (Nat.eq_zero_of_le_zero h0)))
    rw [hemp] at hf; exact hf
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  have hsnap_one : ∀ C₀ : (gridGraph segs).ConnectedComponent,
      C₀ ≠ (gridGraph segs).connectedComponentMk none →
      (∀ C, C ≠ (gridGraph segs).connectedComponentMk none →
        p ∈ closure (compRegion segs hx hy C) → C = C₀) →
      ∃ v ∈ subdivisionVertices segs, ∀ f ∈ boundedFaces segs, p ∈ f → realPoint v ∈ f := by
    intro C₀ hC₀ne huniq
    obtain ⟨v, hv, hvC₀⟩ := exists_vertex_in_bounded_comp hval hx hy hC₀ne
    refine ⟨v, hv, fun f hf hpf => ?_⟩
    rw [boundedFaces_eq_image_comp hval hx hy] at hf
    obtain ⟨C, hCne, rfl⟩ := hf
    rwa [huniq C hCne hpf]
  have hsnap_vPair : ∀ (iL iR : Fin (xCount segs)) (j₀ : Fin (yCount segs)), iR.1 = iL.1 + 1 →
      (∀ C, C ≠ (gridGraph segs).connectedComponentMk none →
        p ∈ closure (compRegion segs hx hy C) →
        C = (gridGraph segs).connectedComponentMk (some (iL, j₀)) ∨
        C = (gridGraph segs).connectedComponentMk (some (iR, j₀))) →
      ∃ v ∈ subdivisionVertices segs, ∀ f ∈ boundedFaces segs, p ∈ f → realPoint v ∈ f := by
    intro iL iR j₀ hi hcov
    set CL := (gridGraph segs).connectedComponentMk (some (iL, j₀))
    set CR := (gridGraph segs).connectedComponentMk (some (iR, j₀))
    by_cases hCL_hit : CL ≠ (gridGraph segs).connectedComponentMk none ∧
        p ∈ closure (compRegion segs hx hy CL)
    · by_cases hCR_hit : CR ≠ (gridGraph segs).connectedComponentMk none ∧
          p ∈ closure (compRegion segs hx hy CR)
      · by_cases hEq : CL = CR
        · exact hsnap_one CL hCL_hit.1 fun C hne hpC =>
            (hcov C hne hpC).elim id fun h => h.trans hEq.symm
        · obtain ⟨v, hv, hvL, hvR⟩ := exists_vertex_shared_by_two_vCells hval hx hy hi j₀
            hCL_hit.1 hCR_hit.1 hEq ((CL.mem_supp_iff _).mpr rfl) ((CR.mem_supp_iff _).mpr rfl)
          refine ⟨v, hv, fun f hf hpf => ?_⟩
          rw [boundedFaces_eq_image_comp hval hx hy] at hf
          obtain ⟨C, hCne, rfl⟩ := hf
          rcases hcov C hCne hpf with rfl | rfl <;> assumption
      · exact hsnap_one CL hCL_hit.1 fun C hne hpC =>
          (hcov C hne hpC).elim id fun h => absurd ⟨h ▸ hne, h ▸ hpC⟩ hCR_hit
    · obtain ⟨f₀, hf₀, hpf₀⟩ := hhit
      rw [boundedFaces_eq_image_comp hval hx hy] at hf₀
      obtain ⟨C₀, hC₀ne, rfl⟩ := hf₀
      have hC₀R : C₀ = CR :=
        (hcov C₀ hC₀ne hpf₀).elim (fun h => absurd ⟨h ▸ hC₀ne, h ▸ hpf₀⟩ hCL_hit) id
      exact hsnap_one CR (hC₀R ▸ hC₀ne) fun C hne hpC =>
        (hcov C hne hpC).elim (fun h => absurd ⟨h ▸ hne, h ▸ hpC⟩ hCL_hit) id
  have hsnap_hPair : ∀ (i₀ : Fin (xCount segs)) (jB jT : Fin (yCount segs)), jT.1 = jB.1 + 1 →
      (∀ C, C ≠ (gridGraph segs).connectedComponentMk none →
        p ∈ closure (compRegion segs hx hy C) →
        C = (gridGraph segs).connectedComponentMk (some (i₀, jB)) ∨
        C = (gridGraph segs).connectedComponentMk (some (i₀, jT))) →
      ∃ v ∈ subdivisionVertices segs, ∀ f ∈ boundedFaces segs, p ∈ f → realPoint v ∈ f := by
    intro i₀ jB jT hj hcov
    set CB := (gridGraph segs).connectedComponentMk (some (i₀, jB))
    set CT := (gridGraph segs).connectedComponentMk (some (i₀, jT))
    by_cases hCB_hit : CB ≠ (gridGraph segs).connectedComponentMk none ∧
        p ∈ closure (compRegion segs hx hy CB)
    · by_cases hCT_hit : CT ≠ (gridGraph segs).connectedComponentMk none ∧
          p ∈ closure (compRegion segs hx hy CT)
      · by_cases hEq : CB = CT
        · exact hsnap_one CB hCB_hit.1 fun C hne hpC =>
            (hcov C hne hpC).elim id fun h => h.trans hEq.symm
        · obtain ⟨v, hv, hvB, hvT⟩ := exists_vertex_shared_by_two_hCells hval hx hy i₀ hj
            hCB_hit.1 hCT_hit.1 hEq ((CB.mem_supp_iff _).mpr rfl) ((CT.mem_supp_iff _).mpr rfl)
          refine ⟨v, hv, fun f hf hpf => ?_⟩
          rw [boundedFaces_eq_image_comp hval hx hy] at hf
          obtain ⟨C, hCne, rfl⟩ := hf
          rcases hcov C hCne hpf with rfl | rfl <;> assumption
      · exact hsnap_one CB hCB_hit.1 fun C hne hpC =>
          (hcov C hne hpC).elim id fun h => absurd ⟨h ▸ hne, h ▸ hpC⟩ hCT_hit
    · obtain ⟨f₀, hf₀, hpf₀⟩ := hhit
      rw [boundedFaces_eq_image_comp hval hx hy] at hf₀
      obtain ⟨C₀, hC₀ne, rfl⟩ := hf₀
      have hC₀T : C₀ = CT :=
        (hcov C₀ hC₀ne hpf₀).elim (fun h => absurd ⟨h ▸ hC₀ne, h ▸ hpf₀⟩ hCB_hit) id
      exact hsnap_one CT (hC₀T ▸ hC₀ne) fun C hne hpC =>
        (hcov C hne hpC).elim (fun h => absurd ⟨h ▸ hne, h ▸ hpC⟩ hCB_hit) id
  obtain ⟨f₀, hf₀, hpf₀⟩ := hhit
  rw [boundedFaces_eq_image_comp hval hx hy] at hf₀
  obtain ⟨C₀, hC₀ne, rfl⟩ := hf₀
  obtain ⟨c₀, hc₀C, hpc₀⟩ := (mem_closure_compRegion_iff hval hx hy hC₀ne).mp hpf₀
  by_cases hgx : ∃ kx < (xCoords segs).length, p.1 = xAt segs kx
  · obtain ⟨kx, hkx, hpx⟩ := hgx
    by_cases hgy : ∃ ky < (yCoords segs).length, p.2 = yAt segs ky
    · obtain ⟨ky, hky, hpy⟩ := hgy
      -- Both coordinates are on the Hanan grid: check whether a vertical and horizontal wall meet.
      by_cases hvw : (0 < ky ∧ vWall segs kx (ky - 1) = true) ∨
          (ky < yCount segs ∧ vWall segs kx ky = true)
      · by_cases hhw : (0 < kx ∧ hWall segs (kx - 1) ky = true) ∨
            (kx < xCount segs ∧ hWall segs kx ky = true)
        · have hv_wit : ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs kx ∧
              min s.1.2 s.2.2 ≤ yInt segs ky ∧ yInt segs ky ≤ max s.1.2 s.2.2 := by
            rcases hvw with ⟨hky0, hw⟩ | ⟨hkylt, hw⟩
            · have hsub : ky - 1 + 1 = ky := by omega
              rw [← hsub]; exact vWall_witness_top (by omega) hw
            · exact vWall_witness_bot (by omega) hw
          have hh_wit : ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs ky ∧
              min s.1.1 s.2.1 ≤ xInt segs kx ∧ xInt segs kx ≤ max s.1.1 s.2.1 := by
            rcases hhw with ⟨hkx0, hw⟩ | ⟨hkxlt, hw⟩
            · have hsub : kx - 1 + 1 = kx := by omega
              rw [← hsub]; exact hWall_witness_right (by omega) hw
            · exact hWall_witness_left (by omega) hw
          refine ⟨(xInt segs kx, yInt segs ky), gridPoint_mem_subdivisionVertices hv_wit hh_wit, ?_⟩
          intro f _ hpf
          have hp_eq : realPoint (xInt segs kx, yInt segs ky) = p := Prod.ext hpx.symm hpy.symm
          rwa [hp_eq]
        · -- No horizontal wall incident to `(kx, ky)`.
          push Not at hhw
          have hhwL : 0 < kx → hWall segs (kx - 1) ky = false :=
            fun h => Bool.eq_false_iff.mpr (hhw.1 h)
          have hhwR : kx < xCount segs → hWall segs kx ky = false :=
            fun h => Bool.eq_false_iff.mpr (hhw.2 h)
          have hky_pos : 0 < ky := by
            by_contra h0; push Not at h0
            have hky0 : ky = 0 := Nat.eq_zero_of_le_zero h0
            have hc0x : c₀.1.1 = kx ∨ c₀.1.1 + 1 = kx := xIdx_at_grid hkx (hpx ▸ hpc₀.1)
            have hc0y : c₀.2.1 = 0 := by
              have := yIdx_at_grid hky (hpy ▸ hpc₀.2); omega
            have hwall0 : hWall segs c₀.1.1 0 = false := by
              rcases hc0x with h | h
              · rw [h, ← hky0]; exact hhwR (h ▸ c₀.1.isLt)
              · rw [show c₀.1.1 = kx - 1 by omega, ← hky0]; exact hhwL (by omega)
            have hadj : (gridGraph segs).Adj (some c₀) none :=
              ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨hc0y, hwall0⟩)))⟩
            exact hC₀ne (((C₀.mem_supp_iff _).mp hc₀C).symm.trans
              (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
          have hky_lt : ky < yCount segs := by
            by_contra hge; push Not at hge
            have hkyq : ky = yCount segs := by omega
            have hc0x : c₀.1.1 = kx ∨ c₀.1.1 + 1 = kx := xIdx_at_grid hkx (hpx ▸ hpc₀.1)
            have hc0y : c₀.2.1 + 1 = yCount segs := by
              have := yIdx_at_grid hky (hpy ▸ hpc₀.2); omega
            have hwallq : hWall segs c₀.1.1 (yCount segs) = false := by
              rcases hc0x with h | h
              · rw [h, ← hkyq]; exact hhwR (h ▸ c₀.1.isLt)
              · rw [show c₀.1.1 = kx - 1 by omega, ← hkyq]; exact hhwL (by omega)
            have hadj : (gridGraph segs).Adj (some c₀) none :=
              ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inr ⟨hc0y, hwallq⟩)))⟩
            exact hC₀ne (((C₀.mem_supp_iff _).mp hc₀C).symm.trans
              (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
          let jT : Fin (yCount segs) := ⟨ky, hky_lt⟩
          let jB : Fin (yCount segs) := ⟨ky - 1, by omega⟩
          have hsame_col : ∀ (i : Fin (xCount segs)), (i.1 = kx ∨ i.1 + 1 = kx) →
              (gridGraph segs).connectedComponentMk (some (i, jB)) =
              (gridGraph segs).connectedComponentMk (some (i, jT)) := by
            intro i hi
            have hw : hWall segs i.1 ky = false := by
              rcases hi with h | h
              · rw [h]; exact hhwR (h ▸ i.isLt)
              · rw [show i.1 = kx - 1 by omega]; exact hhwL (by omega)
            have hj' : jB.1 + 1 = ky := by dsimp [jB]; omega
            exact SimpleGraph.ConnectedComponent.eq.mpr
              (show (gridGraph segs).Adj (some (i, jB)) (some (i, jT)) from
                ⟨by intro h; have := congrArg (fun x => x.2.1) (Option.some.inj h)
                    dsimp [jB, jT] at this; omega,
                 Or.inl (Or.inr ⟨hj'.symm, rfl, hj' ▸ hw⟩)⟩).reachable
          by_cases hkx0 : kx = 0
          · let iR : Fin (xCount segs) := ⟨0, hx⟩
            refine hsnap_one ((gridGraph segs).connectedComponentMk (some (iR, jT))) ?_ ?_
            · have hi0 : c₀.1 = iR := Fin.ext (by
                have := xIdx_at_grid hkx (hpx ▸ hpc₀.1); dsimp [iR]; omega)
              have hj0 : c₀.2 = jT ∨ c₀.2 = jB := by
                have := yIdx_at_grid hky (hpy ▸ hpc₀.2)
                rcases this with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
              intro heq; apply hC₀ne; rw [← (C₀.mem_supp_iff _).mp hc₀C, show c₀ =
                (c₀.1, c₀.2) from rfl, hi0]
              rcases hj0 with h | h
              · rw [h]; exact heq
              · rw [h, hsame_col iR (Or.inl hkx0.symm)]; exact heq
            · intro C hne hpC
              obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
              have hi0 : c.1 = iR := Fin.ext (by
                have := xIdx_at_grid hkx (hpx ▸ hpc.1); dsimp [iR]; omega)
              have hj0 : c.2 = jT ∨ c.2 = jB := by
                rcases yIdx_at_grid hky (hpy ▸ hpc.2) with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
              rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl, hi0]
              rcases hj0 with h | h
              · rw [h]
              · rw [h, hsame_col iR (Or.inl hkx0.symm)]
          · by_cases hkxq : kx = xCount segs
            · let iL : Fin (xCount segs) := ⟨xCount segs - 1, by omega⟩
              have hiLs : iL.1 + 1 = kx := by dsimp [iL]; omega
              refine hsnap_one ((gridGraph segs).connectedComponentMk (some (iL, jT))) ?_ ?_
              · have hi0 : c₀.1 = iL := Fin.ext (by
                  have := xIdx_at_grid hkx (hpx ▸ hpc₀.1); have := c₀.1.isLt; dsimp [iL]; omega)
                have hj0 : c₀.2 = jT ∨ c₀.2 = jB := by
                  rcases yIdx_at_grid hky (hpy ▸ hpc₀.2) with h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
                intro heq; apply hC₀ne
                rw [← (C₀.mem_supp_iff _).mp hc₀C, show c₀ = (c₀.1, c₀.2) from rfl, hi0]
                rcases hj0 with h | h
                · rw [h]; exact heq
                · rw [h, hsame_col iL (Or.inr hiLs)]; exact heq
              · intro C hne hpC
                obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
                have hi0 : c.1 = iL := Fin.ext (by
                  have := xIdx_at_grid hkx (hpx ▸ hpc.1); have := c.1.isLt; dsimp [iL]; omega)
                have hj0 : c.2 = jT ∨ c.2 = jB := by
                  rcases yIdx_at_grid hky (hpy ▸ hpc.2) with h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
                rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl, hi0]
                rcases hj0 with h | h
                · rw [h]
                · rw [h, hsame_col iL (Or.inr hiLs)]
            · let iL : Fin (xCount segs) := ⟨kx - 1, by omega⟩
              let iR : Fin (xCount segs) := ⟨kx, by omega⟩
              refine hsnap_vPair iL iR jT (by dsimp [iL, iR]; omega) fun C hne hpC => ?_
              obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
              have hic : c.1 = iR ∨ c.1 = iL := by
                rcases xIdx_at_grid hkx (hpx ▸ hpc.1) with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
              have hjc : c.2 = jT ∨ c.2 = jB := by
                rcases yIdx_at_grid hky (hpy ▸ hpc.2) with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
              rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl]
              rcases hic with h1 | h1 <;> rcases hjc with h2 | h2
              · rw [h1, h2]; exact Or.inr rfl
              · rw [h1, h2]; exact Or.inr (hsame_col iR (Or.inl rfl))
              · rw [h1, h2]; exact Or.inl rfl
              · rw [h1, h2]; exact Or.inl (hsame_col iL (Or.inr (by dsimp [iL]; omega)))
      · -- No vertical wall incident to `(kx, ky)`.
        push Not at hvw
        have hvwB : 0 < ky → vWall segs kx (ky - 1) = false :=
          fun h => Bool.eq_false_iff.mpr (hvw.1 h)
        have hvwT : ky < yCount segs → vWall segs kx ky = false :=
          fun h => Bool.eq_false_iff.mpr (hvw.2 h)
        have hkx_pos : 0 < kx := by
          by_contra h0; push Not at h0
          have hkx0 : kx = 0 := Nat.eq_zero_of_le_zero h0
          have hc0x : c₀.1.1 = 0 := by have := xIdx_at_grid hkx (hpx ▸ hpc₀.1); omega
          have hc0y : c₀.2.1 = ky ∨ c₀.2.1 + 1 = ky := yIdx_at_grid hky (hpy ▸ hpc₀.2)
          have hwall0 : vWall segs 0 c₀.2.1 = false := by
            rcases hc0y with h | h
            · rw [h, ← hkx0]; exact hvwT (h ▸ c₀.2.isLt)
            · rw [show c₀.2.1 = ky - 1 by omega, ← hkx0]; exact hvwB (by omega)
          have hadj : (gridGraph segs).Adj (some c₀) none :=
            ⟨by simp, Or.inl (Or.inl ⟨hc0x, hwall0⟩)⟩
          exact hC₀ne (((C₀.mem_supp_iff _).mp hc₀C).symm.trans
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
        have hkx_lt : kx < xCount segs := by
          by_contra hge; push Not at hge
          have hkxq : kx = xCount segs := by omega
          have hc0x : c₀.1.1 + 1 = xCount segs := by have := xIdx_at_grid hkx (hpx ▸ hpc₀.1); omega
          have hc0y : c₀.2.1 = ky ∨ c₀.2.1 + 1 = ky := yIdx_at_grid hky (hpy ▸ hpc₀.2)
          have hwallq : vWall segs (xCount segs) c₀.2.1 = false := by
            rcases hc0y with h | h
            · rw [h, ← hkxq]; exact hvwT (h ▸ c₀.2.isLt)
            · rw [show c₀.2.1 = ky - 1 by omega, ← hkxq]; exact hvwB (by omega)
          have hadj : (gridGraph segs).Adj (some c₀) none :=
            ⟨by simp, Or.inl (Or.inr (Or.inl ⟨hc0x, hwallq⟩))⟩
          exact hC₀ne (((C₀.mem_supp_iff _).mp hc₀C).symm.trans
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
        let iR : Fin (xCount segs) := ⟨kx, hkx_lt⟩
        let iL : Fin (xCount segs) := ⟨kx - 1, by omega⟩
        have hsame_row : ∀ (j : Fin (yCount segs)), (j.1 = ky ∨ j.1 + 1 = ky) →
            (gridGraph segs).connectedComponentMk (some (iL, j)) =
            (gridGraph segs).connectedComponentMk (some (iR, j)) := by
          intro j hj
          have hw : vWall segs kx j.1 = false := by
            rcases hj with h | h
            · rw [h]; exact hvwT (h ▸ j.isLt)
            · rw [show j.1 = ky - 1 by omega]; exact hvwB (by omega)
          have hi' : iL.1 + 1 = kx := by dsimp [iL]; omega
          exact SimpleGraph.ConnectedComponent.eq.mpr
            (show (gridGraph segs).Adj (some (iL, j)) (some (iR, j)) from
              ⟨by intro h; have := congrArg (fun x => x.1.1) (Option.some.inj h)
                  dsimp [iL, iR] at this; omega,
               Or.inl (Or.inl ⟨hi'.symm, rfl, hi' ▸ hw⟩)⟩).reachable
        by_cases hky0 : ky = 0
        · let jT : Fin (yCount segs) := ⟨0, hy⟩
          refine hsnap_one ((gridGraph segs).connectedComponentMk (some (iR, jT))) ?_ ?_
          · have hj0 : c₀.2 = jT := Fin.ext (by
              have := yIdx_at_grid hky (hpy ▸ hpc₀.2); dsimp [jT]; omega)
            have hi0 : c₀.1 = iR ∨ c₀.1 = iL := by
              rcases xIdx_at_grid hkx (hpx ▸ hpc₀.1) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
            intro heq; apply hC₀ne
            rw [← (C₀.mem_supp_iff _).mp hc₀C, show c₀ = (c₀.1, c₀.2) from rfl, hj0]
            rcases hi0 with h | h
            · rw [h]; exact heq
            · rw [h, hsame_row jT (Or.inl hky0.symm)]; exact heq
          · intro C hne hpC
            obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
            have hj0 : c.2 = jT := Fin.ext (by
              have := yIdx_at_grid hky (hpy ▸ hpc.2); dsimp [jT]; omega)
            have hi0 : c.1 = iR ∨ c.1 = iL := by
              rcases xIdx_at_grid hkx (hpx ▸ hpc.1) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
            rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl, hj0]
            rcases hi0 with h | h
            · rw [h]
            · rw [h, hsame_row jT (Or.inl hky0.symm)]
        · by_cases hkyq : ky = yCount segs
          · let jB : Fin (yCount segs) := ⟨yCount segs - 1, by omega⟩
            have hjBs : jB.1 + 1 = ky := by dsimp [jB]; omega
            refine hsnap_one ((gridGraph segs).connectedComponentMk (some (iR, jB))) ?_ ?_
            · have hj0 : c₀.2 = jB := Fin.ext (by
                have := yIdx_at_grid hky (hpy ▸ hpc₀.2); have := c₀.2.isLt; dsimp [jB]; omega)
              have hi0 : c₀.1 = iR ∨ c₀.1 = iL := by
                rcases xIdx_at_grid hkx (hpx ▸ hpc₀.1) with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
              intro heq; apply hC₀ne
              rw [← (C₀.mem_supp_iff _).mp hc₀C, show c₀ = (c₀.1, c₀.2) from rfl, hj0]
              rcases hi0 with h | h
              · rw [h]; exact heq
              · rw [h, hsame_row jB (Or.inr hjBs)]; exact heq
            · intro C hne hpC
              obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
              have hj0 : c.2 = jB := Fin.ext (by
                have := yIdx_at_grid hky (hpy ▸ hpc.2); have := c.2.isLt; dsimp [jB]; omega)
              have hi0 : c.1 = iR ∨ c.1 = iL := by
                rcases xIdx_at_grid hkx (hpx ▸ hpc.1) with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
              rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl, hj0]
              rcases hi0 with h | h
              · rw [h]
              · rw [h, hsame_row jB (Or.inr hjBs)]
          · let jB : Fin (yCount segs) := ⟨ky - 1, by omega⟩
            let jT : Fin (yCount segs) := ⟨ky, by omega⟩
            refine hsnap_hPair iR jB jT (by dsimp [jB, jT]; omega) fun C hne hpC => ?_
            obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
            have hic : c.1 = iR ∨ c.1 = iL := by
              rcases xIdx_at_grid hkx (hpx ▸ hpc.1) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
            have hjc : c.2 = jT ∨ c.2 = jB := by
              rcases yIdx_at_grid hky (hpy ▸ hpc.2) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
            rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl]
            rcases hic with h1 | h1 <;> rcases hjc with h2 | h2
            · rw [h1, h2]; exact Or.inr rfl
            · rw [h1, h2]; exact Or.inl rfl
            · rw [h1, h2]; exact Or.inr (hsame_row jT (Or.inl rfl))
            · rw [h1, h2]; exact Or.inl (hsame_row jB (Or.inr (by dsimp [jB]; omega)))
    · -- `p.1 = xAt kx`, `p.2` strictly inside a single row `c₀.2`.
      push Not at hgy
      by_cases hkx0 : kx = 0
      · refine hsnap_one C₀ hC₀ne fun C hne hpC => ?_
        obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
        have h1 : c.1 = c₀.1 := Fin.ext (by
          have := xIdx_at_grid hkx (hpx ▸ hpc.1); have := xIdx_at_grid hkx (hpx ▸ hpc₀.1); omega)
        have h2 : c.2 = c₀.2 := yIdx_unique_of_not_grid hgy hpc.2 hpc₀.2
        have hceq : c = c₀ := Prod.ext h1 h2
        rw [← (C.mem_supp_iff _).mp hcC, hceq, (C₀.mem_supp_iff _).mp hc₀C]
      · by_cases hkxq : kx = xCount segs
        · refine hsnap_one C₀ hC₀ne fun C hne hpC => ?_
          obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
          have h1 : c.1 = c₀.1 := Fin.ext (by
            have := xIdx_at_grid hkx (hpx ▸ hpc.1); have := xIdx_at_grid hkx (hpx ▸ hpc₀.1)
            have := c.1.isLt; have := c₀.1.isLt; omega)
          have h2 : c.2 = c₀.2 := yIdx_unique_of_not_grid hgy hpc.2 hpc₀.2
          have hceq : c = c₀ := Prod.ext h1 h2
          rw [← (C.mem_supp_iff _).mp hcC, hceq, (C₀.mem_supp_iff _).mp hc₀C]
        · let iL : Fin (xCount segs) := ⟨kx - 1, by omega⟩
          let iR : Fin (xCount segs) := ⟨kx, by omega⟩
          refine hsnap_vPair iL iR c₀.2 (by dsimp [iL, iR]; omega) fun C hne hpC => ?_
          obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
          have h2 : c.2 = c₀.2 := yIdx_unique_of_not_grid hgy hpc.2 hpc₀.2
          have h1 : c.1 = iR ∨ c.1 = iL := by
            rcases xIdx_at_grid hkx (hpx ▸ hpc.1) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (by dsimp [iL]; omega))
          rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl, h2]
          rcases h1 with h1 | h1
          · rw [h1]; exact Or.inr rfl
          · rw [h1]; exact Or.inl rfl
  · -- `p.1` strictly inside a single column `c₀.1`.
    push Not at hgx
    by_cases hgy : ∃ ky < (yCoords segs).length, p.2 = yAt segs ky
    · obtain ⟨ky, hky, hpy⟩ := hgy
      by_cases hky0 : ky = 0
      · refine hsnap_one C₀ hC₀ne fun C hne hpC => ?_
        obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
        have h1 : c.1 = c₀.1 := xIdx_unique_of_not_grid hgx hpc.1 hpc₀.1
        have h2 : c.2 = c₀.2 := Fin.ext (by
          have := yIdx_at_grid hky (hpy ▸ hpc.2); have := yIdx_at_grid hky (hpy ▸ hpc₀.2); omega)
        have hceq : c = c₀ := Prod.ext h1 h2
        rw [← (C.mem_supp_iff _).mp hcC, hceq, (C₀.mem_supp_iff _).mp hc₀C]
      · by_cases hkyq : ky = yCount segs
        · refine hsnap_one C₀ hC₀ne fun C hne hpC => ?_
          obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
          have h1 : c.1 = c₀.1 := xIdx_unique_of_not_grid hgx hpc.1 hpc₀.1
          have h2 : c.2 = c₀.2 := Fin.ext (by
            have := yIdx_at_grid hky (hpy ▸ hpc.2); have := yIdx_at_grid hky (hpy ▸ hpc₀.2)
            have := c.2.isLt; have := c₀.2.isLt; omega)
          have hceq : c = c₀ := Prod.ext h1 h2
          rw [← (C.mem_supp_iff _).mp hcC, hceq, (C₀.mem_supp_iff _).mp hc₀C]
        · let jB : Fin (yCount segs) := ⟨ky - 1, by omega⟩
          let jT : Fin (yCount segs) := ⟨ky, by omega⟩
          refine hsnap_hPair c₀.1 jB jT (by dsimp [jB, jT]; omega) fun C hne hpC => ?_
          obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
          have h1 : c.1 = c₀.1 := xIdx_unique_of_not_grid hgx hpc.1 hpc₀.1
          have h2 : c.2 = jT ∨ c.2 = jB := by
            rcases yIdx_at_grid hky (hpy ▸ hpc.2) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (by dsimp [jB]; omega))
          rw [← (C.mem_supp_iff _).mp hcC, show c = (c.1, c.2) from rfl, h1]
          rcases h2 with h2 | h2
          · rw [h2]; exact Or.inr rfl
          · rw [h2]; exact Or.inl rfl
    · -- `p` strictly inside the unique open cell `c₀`.
      push Not at hgy
      refine hsnap_one C₀ hC₀ne fun C hne hpC => ?_
      obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hpC
      have hceq : c = c₀ :=
        Prod.ext (xIdx_unique_of_not_grid hgx hpc.1 hpc₀.1)
          (yIdx_unique_of_not_grid hgy hpc.2 hpc₀.2)
      rw [← (C.mem_supp_iff _).mp hcC, hceq, (C₀.mem_supp_iff _).mp hc₀C]

/-- Section 2.2 Observation 1: every stabbing set `S ⊆ ℝ × ℝ` of `boundedFaces segs` can be
replaced by a subset `V ⊆ subdivisionVertices segs` of at most `S.card` vertices that still stabs
all bounded faces. -/
theorem exists_optimal_vertex_stabbing {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) {S : Finset (ℝ × ℝ)}
    (hstab : IsStabbingSet (boundedFaces segs) S) :
    ∃ V : Finset Point, V ⊆ subdivisionVertices segs ∧ V.card ≤ S.card ∧
      IsStabbingSet (boundedFaces segs) (V.image realPoint) := by
  classical
  let active : Finset (ℝ × ℝ) := S.filter fun p => ∃ f ∈ boundedFaces segs, p ∈ f
  let snap : ℝ × ℝ → Point := fun p =>
    if h : ∃ f ∈ boundedFaces segs, p ∈ f then
      (exists_vertex_stabbing_of_point hval h).choose
    else (0, 0)
  let V : Finset Point := active.image snap
  refine ⟨V, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hhit := (Finset.mem_filter.mp hp).2
    simp only [snap, hhit, ↓reduceDIte]
    exact (exists_vertex_stabbing_of_point hval hhit).choose_spec.1
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro f hf
    obtain ⟨p, hpS, hpf⟩ := hstab f hf
    have hhit : ∃ f' ∈ boundedFaces segs, p ∈ f' := ⟨f, hf, hpf⟩
    have hp_act : p ∈ active := Finset.mem_filter.mpr ⟨hpS, hhit⟩
    refine ⟨realPoint (snap p), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp_act), ?_⟩
    simp only [snap, hhit, ↓reduceDIte]
    exact (exists_vertex_stabbing_of_point hval hhit).choose_spec.2 f hf hpf

/-! ### 5. Degree-Four Face Incidence Bound -/

private theorem card_fin_Icc_le_two {l : List ℤ} (hl : l.Pairwise (· < ·)) (r : ℝ) :
    (Finset.univ.filter fun i : Fin (l.length - 1) =>
      (l.getD i.1 0 : ℝ) ≤ r ∧ r ≤ (l.getD (i.1 + 1) 0 : ℝ)).card ≤ 2 := by
  classical
  set A : Finset (Fin (l.length - 1)) := Finset.univ.filter fun i =>
    (l.getD i.1 0 : ℝ) ≤ r ∧ r ≤ (l.getD (i.1 + 1) 0 : ℝ)
  by_cases hne : A.Nonempty
  · let i₀ := A.min' hne
    have hi₀ := (Finset.mem_filter.mp (Finset.min'_mem A hne)).2
    have hsub : A ⊆ {i₀} ∪ (Finset.univ.filter fun i : Fin (l.length - 1) => i.1 = i₀.1 + 1) := by
      intro i hi
      have hge : i₀ ≤ i := Finset.min'_le A i hi
      have hi_spec := (Finset.mem_filter.mp hi).2
      have hle : i.1 ≤ i₀.1 + 1 := by
        by_contra hgt; push Not at hgt
        have hlt_len : i.1 < l.length := by have := i.isLt; omega
        have hlt_val : (l.getD (i₀.1 + 1) 0 : ℝ) < (l.getD i.1 0 : ℝ) := by
          exact_mod_cast getD_lt_getD_of_pairwise hl hgt hlt_len
        linarith [hi₀.2, hi_spec.1]
      rcases eq_or_lt_of_le (Fin.le_def.mp hge) with heq | hlt
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext heq.symm))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hcard_snd : (Finset.univ.filter fun i : Fin (l.length - 1) => i.1 = i₀.1 + 1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    calc A.card ≤ ({i₀} ∪ (Finset.univ.filter fun i : Fin (l.length - 1) =>
          i.1 = i₀.1 + 1)).card := Finset.card_le_card hsub
      _ ≤ ({i₀} : Finset _).card +
          (Finset.univ.filter fun i : Fin (l.length - 1) => i.1 = i₀.1 + 1).card :=
        Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add le_rfl hcard_snd
      _ = 2 := rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Section 2.2 Observation 2: every point `p ∈ ℝ × ℝ` belongs to at most four bounded faces of a
valid rectilinear planar subdivision. -/
theorem card_faces_at_point_le_four {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (p : ℝ × ℝ) :
    {f ∈ boundedFaces segs | p ∈ f}.ncard ≤ 4 := by
  classical
  by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
  · have hemp : {f ∈ boundedFaces segs | p ∈ f} = ∅ := by
      rw [boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)]
      simp
    rw [hemp]; simp
  · push Not at hdeg
    have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
    have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
    let Ax : Finset (Fin (xCount segs)) := Finset.univ.filter fun i =>
      xAt segs i.1 ≤ p.1 ∧ p.1 ≤ xAt segs (i.1 + 1)
    let Ay : Finset (Fin (yCount segs)) := Finset.univ.filter fun j =>
      yAt segs j.1 ≤ p.2 ∧ p.2 ≤ yAt segs (j.1 + 1)
    let cells : Finset (GridCell segs) := Ax ×ˢ Ay
    have hcells_card : cells.card ≤ 4 := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (card_fin_Icc_le_two (xCoords_pairwise_lt segs) p.1)
        (card_fin_Icc_le_two (yCoords_pairwise_lt segs) p.2)
    let φ : GridCell segs → Set (ℝ × ℝ) := fun c =>
      closure (compRegion segs hx hy ((gridGraph segs).connectedComponentMk (some c)))
    have hsub : {f ∈ boundedFaces segs | p ∈ f} ⊆ φ '' (cells : Set (GridCell segs)) := by
      intro f ⟨hf, hpf⟩
      rw [boundedFaces_eq_image_comp hval hx hy] at hf
      obtain ⟨C, hCne, rfl⟩ := hf
      obtain ⟨c, hcC, hpc⟩ := (mem_closure_compRegion_iff hval hx hy hCne).mp hpf
      refine ⟨c, Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc.2⟩⟩), ?_⟩
      dsimp [φ]; rw [(C.mem_supp_iff _).mp hcC]
    calc {f ∈ boundedFaces segs | p ∈ f}.ncard
        ≤ (φ '' (cells : Set (GridCell segs))).ncard :=
          Set.ncard_le_ncard hsub (cells.finite_toSet.image φ)
      _ ≤ (cells : Set (GridCell segs)).ncard := Set.ncard_image_le cells.finite_toSet
      _ = cells.card := Set.ncard_coe_finset cells
      _ ≤ 4 := hcells_card

end Papers.arxiv_1809_07214

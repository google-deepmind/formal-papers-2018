module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Timothy Johnson, "Low
   Ply Drawings of Trees and 2-Trees", arXiv:1808.03139, https://arxiv.org/abs/1808.03139.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_03139.Defs
public import Papers.arxiv_1808_03139.HeavyPathDecomp
public import Papers.arxiv_1808_03139.HeavyPathDrawing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_1808_03139.TwoDrawing

/-!
# Logarithmic-Ply Polynomial-Area Drawings of Bounded-Degree Trees

This module proves Theorem `thm:log-drawing` (`main.tex:192-194`) of Goodrich and Johnson,
*Low Ply Drawings of Trees and 2-Trees* (`arXiv:1808.03139`), combining the heavy-path
decomposition (`HeavyPathDecomp`) and recursively scaled drawing (`HeavyPathDrawing`):

- `heavyPathDrawing_plyNumber_le`: every finite tree `T` with `T.maxDegree ≤ Δ` satisfies
  `plyNumber T (heavyPathDrawing hT r Δ) (1 / 2) ≤ 3 * Nat.log 2 |V| + 2`.
- `heavyPathDrawing_dist_ge_one`: every pair of distinct vertices has Euclidean separation `≥ 1`.
- `heavyPathDrawing_dist_zero_le`: every vertex lies within radius
  `7 * |V| * (3 ^ (Δ + 2)) ^ (Nat.log 2 |V|)` of the origin.
- `exists_logPly_polyArea_drawing` (Theorem `thm:log-drawing`, `main.tex:192-194`): every finite
  tree on `n ≥ 2` vertices of maximum degree at most `Δ ≥ 1` admits an injective planar
  straight-line drawing with unit vertex separation, ply `≤ 3 * Nat.log 2 n + 2 ≤ 8 * Real.log n`
  for `α = 1 / 2`, and polynomial area `≤ n ^ (22 * Δ)`.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- On any heavy path headed at `u`, at most `2` ply disks cover any point `q` when `u = r`, and
at most `3` ply disks cover any point `q` when `u ≠ r`. -/
private lemma heavyPath_ply_count_le_three {T : SimpleGraph V} [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) {u : V} (hu : pathHead hT r u = u)
    (q : EuclideanSpace ℝ (Fin 2))
    [DecidablePred (fun v ↦ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) v)] :
    ((heavyPathFinset hT r u).filter
      (fun v ↦ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) v)).card ≤
      if u = r then 2 else 3 := by
  set k := heavyPathLen hT r u
  have hSu : 0 < levelScale hT r Δ u := levelScale_pos hT r Δ u
  let t : Fin k → ℝ := fun i ↦ levelScale hT r Δ u * heavyPathOffset hT r u i.val
  have ht : StrictMono t := by
    intro a b hab
    dsimp only [t]
    have hstep : heavyPathOffset hT r u a.val < heavyPathOffset hT r u b.val := by
      have h1 := heavyPathOffset_succ_sub hT r u (i := a.val) (by omega)
      have hpos := heavyPathEdgeLen_pos hT (r := r) (u := u) ⟨a.val + 1, by omega⟩
      have hmono := heavyPathOffset_mono hT r u (i := a.val + 1) (j := b.val) (by omega)
      linarith
    exact mul_lt_mul_of_pos_left hstep hSu
  let rad : Fin k → ℝ := fun i ↦
    plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) (heavyPathVert hT r u i.val)
  have hlight_bound : ∀ (i : Fin k) (w : V), IsLightEdge hT r (heavyPathVert hT r u i.val) w →
      dist (heavyPathDrawing hT r Δ (heavyPathVert hT r u i.val)) (heavyPathDrawing hT r Δ w) ≤
        levelScale hT r Δ u * (anchoredWeight hT r (heavyPathVert hT r u i.val) : ℝ) := by
    intro i w hw
    set v := heavyPathVert hT r u i.val
    have h1 := (anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r v) v le_rfl).1
      w hw w (hT.isAncestor_refl r w)
    have hphv : pathHead hT r v = u := pathHead_heavyPathVert_eq hT hu i.val
    have hSv : levelScale hT r Δ v = levelScale hT r Δ u := by
      rw [levelScale_eq_pathHead hT r Δ v, hphv]
    rw [_root_.dist_comm]
    rw [hSv] at h1
    have hwa : (0 : ℝ) ≤ anchoredWeight hT r v := by positivity
    nlinarith [h1.1]
  have hrad_right : ∀ (i : ℕ) (hi : i + 1 < k), (0 < i ∨ u = r) →
      rad ⟨i, by omega⟩ ≤ t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩ := by
    intro i hi hcond
    set v := heavyPathVert hT r u i
    have hphv : pathHead hT r v = u := pathHead_heavyPathVert_eq hT hu i
    have hv_idx : pathIndex hT r v = i := pathIndex_heavyPathVert hT hu (by omega)
    have hstep := heavyPathOffset_succ_sub hT r u hi
    have he_pos := heavyPathEdgeLen_pos hT (r := r) (u := u) ⟨i + 1, hi⟩
    have hmax : maxIncidentEdgeLength T (heavyPathDrawing hT r Δ) v ≤
        levelScale hT r Δ u * (2 * heavyPathEdgeLen hT r u ⟨i + 1, hi⟩) := by
      refine maxIncidentEdgeLength_le (by positivity) ?_
      intro w hw
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
      · by_cases hhw : IsHeavyEdge hT r v w
        · have hphw : pathHead hT r w = u := by rw [pathHead_child_heavy hT hhw, hphv]
          have hw_idx : pathIndex hT r w = i + 1 := by
            rw [pathIndex_child_heavy hT hhw, hv_idx]
          rw [dist_heavyPathDrawing_same_path hT r Δ (hphv.trans hphw.symm), hphv, hv_idx, hw_idx,
            abs_sub_comm, hstep, abs_of_pos he_pos]
          nlinarith [hSu]
        · have hlt := hlight_bound ⟨i, by omega⟩ w ((isLightEdge_iff hT).mpr ⟨hchild, hhw⟩)
          have hge := heavyPathEdgeLen_ge_weights hT (r := r) (u := u) hi
          have hnn : (0 : ℝ) ≤ anchoredWeight hT r (heavyPathVert hT r u (i + 1)) := by positivity
          nlinarith [hSu]
      · by_cases hi0 : i = 0
        · exfalso
          have hur : u = r := hcond.resolve_left (by omega)
          have hvr : v = r := by
            dsimp only [v]
            rw [hi0, heavyPathVert_zero, hur]
          exact hpar.ne_root hvr
        · have hhw : IsHeavyEdge hT r w v := by
            by_contra hn
            have hphv' := pathHead_child_light hT ((isLightEdge_iff hT).mpr ⟨hpar, hn⟩)
            rw [hphv'] at hphv
            rw [hphv] at hv_idx
            rw [pathIndex_of_pathHead hT hu] at hv_idx
            omega
          have hphw : pathHead hT r w = u := by rw [← pathHead_child_heavy hT hhw, hphv]
          have hw_idx : pathIndex hT r w = i - 1 := by
            have := pathIndex_child_heavy hT hhw
            omega
          have hprev := heavyPathOffset_succ_sub hT r u (i := i - 1) (by omega)
          have hieq : i - 1 + 1 = i := by omega
          simp only [hieq] at hprev
          rw [dist_heavyPathDrawing_same_path hT r Δ (hphv.trans hphw.symm), hphv, hv_idx, hw_idx,
            hprev, abs_of_pos (heavyPathEdgeLen_pos hT _)]
          have hrat := (heavyPathEdgeLen_ratio hT (r := r) (u := u) hi).1
          exact mul_le_mul_of_nonneg_left (by linarith) hSu.le
    have hrad_le := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax
    dsimp only [rad, t]
    nlinarith [hstep]
  have hrad_left : ∀ (i : ℕ) (hi : i + 1 < k),
      rad ⟨i + 1, hi⟩ ≤ t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩ := by
    intro i hi
    set v := heavyPathVert hT r u (i + 1)
    have hphv : pathHead hT r v = u := pathHead_heavyPathVert_eq hT hu (i + 1)
    have hv_idx : pathIndex hT r v = i + 1 := pathIndex_heavyPathVert hT hu hi
    have hstep := heavyPathOffset_succ_sub hT r u hi
    have he_pos := heavyPathEdgeLen_pos hT (r := r) (u := u) ⟨i + 1, hi⟩
    have hmax : maxIncidentEdgeLength T (heavyPathDrawing hT r Δ) v ≤
        levelScale hT r Δ u * (2 * heavyPathEdgeLen hT r u ⟨i + 1, hi⟩) := by
      refine maxIncidentEdgeLength_le (by positivity) ?_
      intro w hw
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
      · by_cases hhw : IsHeavyEdge hT r v w
        · have hphw : pathHead hT r w = u := by rw [pathHead_child_heavy hT hhw, hphv]
          have hw_idx : pathIndex hT r w = i + 2 := by
            rw [pathIndex_child_heavy hT hhw, hv_idx]
          have hi2 : i + 2 < k := by
            dsimp only [k]
            rw [← hw_idx, ← hphw]
            exact pathIndex_lt_heavyPathLen hT r w
          rw [dist_heavyPathDrawing_same_path hT r Δ (hphv.trans hphw.symm), hphv, hv_idx, hw_idx,
            abs_sub_comm, heavyPathOffset_succ_sub hT r u hi2,
            abs_of_pos (heavyPathEdgeLen_pos hT _)]
          exact mul_le_mul_of_nonneg_left (heavyPathEdgeLen_ratio hT hi2).2 hSu.le
        · have hlt := hlight_bound ⟨i + 1, hi⟩ w ((isLightEdge_iff hT).mpr ⟨hchild, hhw⟩)
          have hge := heavyPathEdgeLen_ge_weights hT (r := r) (u := u) hi
          have hnn : (0 : ℝ) ≤ anchoredWeight hT r (heavyPathVert hT r u i) := by positivity
          nlinarith [hSu]
      · have hhw : IsHeavyEdge hT r w v := by
          by_contra hn
          have hphv' := pathHead_child_light hT ((isLightEdge_iff hT).mpr ⟨hpar, hn⟩)
          rw [hphv'] at hphv
          rw [hphv] at hv_idx
          rw [pathIndex_of_pathHead hT hu] at hv_idx
          omega
        have hphw : pathHead hT r w = u := by rw [← pathHead_child_heavy hT hhw, hphv]
        have hw_idx : pathIndex hT r w = i := by
          have := pathIndex_child_heavy hT hhw
          omega
        rw [dist_heavyPathDrawing_same_path hT r Δ (hphv.trans hphw.symm), hphv, hv_idx, hw_idx,
          hstep, abs_of_pos he_pos]
        nlinarith [hSu]
    have hrad_le := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax
    dsimp only [rad, t]
    nlinarith [hstep]
  let p₀ : EuclideanSpace ℝ (Fin 2) :=
    if u = r then 0
    else heavyPathDrawing hT r Δ (hT.treeParent r u) +
      (levelScale hT r Δ u * layerDist hT r (hT.treeParent r u) u) • levelDir (lightDepth hT r u)
  have hpos_i : ∀ i : Fin k,
      heavyPathDrawing hT r Δ (heavyPathVert hT r u i.val) =
        p₀ + t i • levelDir (lightDepth hT r u) := by
    intro i
    have hphv : pathHead hT r (heavyPathVert hT r u i.val) = u :=
      pathHead_heavyPathVert_eq hT hu i.val
    have hv_idx : pathIndex hT r (heavyPathVert hT r u i.val) = i.val :=
      pathIndex_heavyPathVert hT hu i.isLt
    dsimp only [p₀, t]
    split_ifs with hur
    · rw [zero_add, heavyPathDrawing_eq_rootPath hT r Δ (hphv.trans hur), hv_idx, hur]
    · rw [heavyPathDrawing_eq_anchoredPath hT r Δ (hphv.symm ▸ hur)]
      rw [hphv, hv_idx, add_assoc, ← add_smul, ← mul_add]
  have hcard_eq : ((heavyPathFinset hT r u).filter
      (fun v ↦ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) v)).card =
      (Finset.univ.filter
        (fun i : Fin k ↦ dist q (p₀ + t i • levelDir (lightDepth hT r u)) < rad i)).card := by
    classical
    refine Finset.card_bij (fun v hv ↦ ⟨pathIndex hT r v, by
      have hv_ph : pathHead hT r v = u :=
        (mem_heavyPathFinset_iff hT).mp (Finset.mem_filter.mp hv).1
      dsimp only [k]
      rw [← hv_ph]
      exact pathIndex_lt_heavyPathLen hT r v⟩) ?_ ?_ ?_
    · intro v hv
      have hv_ph : pathHead hT r v = u :=
        (mem_heavyPathFinset_iff hT).mp (Finset.mem_filter.mp hv).1
      have hqv : q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) v := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hveq := heavyPathVert_eq_of_pathHead hT hv_ph
      rw [← hpos_i ⟨pathIndex hT r v, _⟩]
      dsimp only [rad]
      rw [hveq]
      exact mem_plyDisk_iff.mp hqv
    · intro v₁ hv₁ v₂ hv₂ heq
      have hph1 : pathHead hT r v₁ = u :=
        (mem_heavyPathFinset_iff hT).mp (Finset.mem_filter.mp hv₁).1
      have hph2 : pathHead hT r v₂ = u :=
        (mem_heavyPathFinset_iff hT).mp (Finset.mem_filter.mp hv₂).1
      have hidx : pathIndex hT r v₁ = pathIndex hT r v₂ := congrArg Fin.val heq
      rw [← heavyPathVert_eq_of_pathHead hT hph1, ← heavyPathVert_eq_of_pathHead hT hph2, hidx]
    · intro i hi
      refine ⟨heavyPathVert hT r u i.val, ?_, ?_⟩
      · have hphv := pathHead_heavyPathVert_eq hT hu i.val
        refine Finset.mem_filter.mpr ⟨(mem_heavyPathFinset_iff hT).mpr hphv, ?_⟩
        have hq := (Finset.mem_filter.mp hi).2
        rw [← hpos_i i] at hq
        exact mem_plyDisk_iff.mpr hq
      · exact Fin.ext (pathIndex_heavyPathVert hT hu i.isLt)
  rw [hcard_eq]
  split_ifs with hur
  · exact card_filter_ball_le_two_of_line_radii (p₀ := p₀) (norm_levelDir _) ht
      (fun i hi ↦ hrad_right i hi (Or.inr hur)) hrad_left q
  · exact card_filter_ball_le_three_of_line_radii_tail (p₀ := p₀) (norm_levelDir _) ht
      (fun i hi ↦ hrad_right (i + 1) hi (Or.inl (Nat.succ_pos i)))
      (fun i hi ↦ hrad_left (i + 1) hi) q

/-- Any two vertices `x₁, x₂` with the same `lightDepth` whose ply disks share a point `q` must
belong to the exact same heavy path (`pathHead x₁ = pathHead x₂`). -/
private lemma pathHead_eq_of_mem_plyDisk_same_lightDepth {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ)
    {x₁ x₂ : V} (hld : lightDepth hT r x₁ = lightDepth hT r x₂)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq1 : q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x₁)
    (hq2 : q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x₂) :
    pathHead hT r x₁ = pathHead hT r x₂ := by
  by_contra hne
  set u₁ := pathHead hT r x₁
  set u₂ := pathHead hT r x₂
  have hu₁ : pathHead hT r u₁ = u₁ := pathHead_idemp hT r x₁
  have hu₂ : pathHead hT r u₂ = u₂ := pathHead_idemp hT r x₂
  have hld_u : lightDepth hT r u₁ = lightDepth hT r u₂ := by
    rw [(pathHead_spec hT r x₁).2.1, (pathHead_spec hT r x₂).2.1, hld]
  classical
  let common : Finset V := hT.ancestorFinset r u₁ ∩ hT.ancestorFinset r u₂
  have hcom_ne : common.Nonempty := ⟨r, Finset.mem_inter.mpr
    ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u₁),
     (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u₂)⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := common.exists_max_image (T.vertexLength r) hcom_ne
  have hau₁ : hT.IsAncestor r a u₁ := (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).1
  have hau₂ : hT.IsAncestor r a u₂ := (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).2
  have hu₁_ne_a : u₁ ≠ a := by
    rintro rfl
    have hph := pathHead_eq_of_same_anc hT hau₂ hld_u
    rw [hu₁, hu₂] at hph
    exact hne hph.symm
  have hu₂_ne_a : u₂ ≠ a := by
    rintro rfl
    have hph := pathHead_eq_of_same_anc hT hau₁ hld_u.symm
    rw [hu₁, hu₂] at hph
    exact hne hph
  obtain ⟨c₁, ⟨hac₁, hu₁c₁⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := u₁)).mp ⟨hau₁, hu₁_ne_a⟩
  obtain ⟨c₂, ⟨hac₂, hu₂c₂⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := u₂)).mp ⟨hau₂, hu₂_ne_a⟩
  have hcne : c₁ ≠ c₂ := by
    rintro rfl
    have hmem_c : c₁ ∈ common := Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr hu₁c₁, (hT.mem_ancestorFinset_iff).mpr hu₂c₂⟩
    have hle := ha_max c₁ hmem_c
    have hlen := hac₁.vertexLength_eq
    omega
  have hx₁c₁ : hT.IsAncestor r c₁ x₁ := hT.isAncestor_trans hu₁c₁ (pathHead_spec hT r x₁).1
  have hx₂c₂ : hT.IsAncestor r c₂ x₂ := hT.isAncestor_trans hu₂c₂ (pathHead_spec hT r x₂).1
  have hspec := heavyPathDrawing_drawingDisk_spec hT r hΔ
  by_cases hh1 : IsHeavyEdge hT r a c₁
  · have hl2 : IsLightEdge hT r a c₂ :=
      (isLightEdge_iff hT).mpr ⟨hac₂, fun h ↦ hcne (isHeavyEdge_unique hT hh1 h)⟩
    have hne_c1 : pathHead hT r c₁ ≠ pathHead hT r x₁ := by
      intro heq
      have hld_c1 : lightDepth hT r c₁ = lightDepth hT r a := lightDepth_child_heavy hT hh1
      have hld_c2 : lightDepth hT r c₂ = lightDepth hT r a + 1 := lightDepth_child_light hT hl2
      have hld_x1 : lightDepth hT r c₁ = lightDepth hT r x₁ := by
        rw [← (pathHead_spec hT r c₁).2.1, heq, (pathHead_spec hT r x₁).2.1]
      have := lightDepth_mono_ancestor hT hx₂c₂
      omega
    obtain ⟨v, b₁, hv_ph, hc₁v, hlight_vb, hb₁x⟩ := exists_light_branch hT hx₁c₁ hne_c1
    rw [pathHead_child_heavy hT hh1] at hv_ph
    have hv_ne_a : v ≠ a := fun h ↦ hT.notMem_sector_of_isChild hac₁ (h ▸ hc₁v)
    have hq_Dv : q ∈ drawingDisk hT r Δ v := hspec.2.1 v b₁ hlight_vb x₁ hb₁x hq1
    have hq_Da : q ∈ drawingDisk hT r Δ a := hspec.2.1 a c₂ hl2 x₂ hx₂c₂ hq2
    exact Set.disjoint_left.mp (hspec.1 v a hv_ph hv_ne_a) hq_Dv hq_Da
  · by_cases hh2 : IsHeavyEdge hT r a c₂
    · have hl1 : IsLightEdge hT r a c₁ := (isLightEdge_iff hT).mpr ⟨hac₁, hh1⟩
      have hne_c2 : pathHead hT r c₂ ≠ pathHead hT r x₂ := by
        intro heq
        have hld_c2 : lightDepth hT r c₂ = lightDepth hT r a := lightDepth_child_heavy hT hh2
        have hld_c1 : lightDepth hT r c₁ = lightDepth hT r a + 1 := lightDepth_child_light hT hl1
        have hld_x2 : lightDepth hT r c₂ = lightDepth hT r x₂ := by
          rw [← (pathHead_spec hT r c₂).2.1, heq, (pathHead_spec hT r x₂).2.1]
        have := lightDepth_mono_ancestor hT hx₁c₁
        omega
      obtain ⟨v, b₂, hv_ph, hc₂v, hlight_vb, hb₂x⟩ := exists_light_branch hT hx₂c₂ hne_c2
      rw [pathHead_child_heavy hT hh2] at hv_ph
      have hv_ne_a : v ≠ a := fun h ↦ hT.notMem_sector_of_isChild hac₂ (h ▸ hc₂v)
      have hq_Dv : q ∈ drawingDisk hT r Δ v := hspec.2.1 v b₂ hlight_vb x₂ hb₂x hq2
      have hq_Da : q ∈ drawingDisk hT r Δ a := hspec.2.1 a c₁ hl1 x₁ hx₁c₁ hq1
      exact Set.disjoint_left.mp (hspec.1 v a hv_ph hv_ne_a) hq_Dv hq_Da
    · exact Set.disjoint_left.mp
        (hspec.2.2.1 a c₁ c₂ ((isLightEdge_iff hT).mpr ⟨hac₁, hh1⟩)
          ((isLightEdge_iff hT).mpr ⟨hac₂, hh2⟩) hcne x₁ x₂ hx₁c₁ hx₂c₂) hq1 hq2

/-- Explicit logarithmic ply bound of `heavyPathDrawing`:
`plyNumber T (heavyPathDrawing hT r Δ) (1 / 2) ≤ 3 * Nat.log 2 |V| + 2`. -/
theorem heavyPathDrawing_plyNumber_le {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) :
    plyNumber T (heavyPathDrawing hT r Δ) (1 / 2) ≤ 3 * Nat.log 2 (Fintype.card V) + 2 := by
  classical
  rw [plyNumber_le_iff]
  intro q
  rw [plyAt_eq_card]
  set H := Nat.log 2 (Fintype.card V)
  let levelSet : ℕ → Finset V := fun h ↦
    (plySetAt T (heavyPathDrawing hT r Δ) (1 / 2) q).filter (fun v ↦ lightDepth hT r v = h)
  have hcover : plySetAt T (heavyPathDrawing hT r Δ) (1 / 2) q ⊆
      (Finset.range (H + 1)).biUnion levelSet := by
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨lightDepth hT r v, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (lightDepth_le_log hT r v))
    · exact Finset.mem_filter.mpr ⟨hv, rfl⟩
  have hlevel0 : (levelSet 0).card ≤ 2 := by
    have hsub : levelSet 0 ⊆ (heavyPathFinset hT r r).filter
        (fun v ↦ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) v) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hphr : pathHead hT r v = r := by
        rw [pathHead_eq_of_same_anc hT (hT.isAncestor_root r v)
          (by rw [lightDepth_root, hv'.2]), pathHead_root]
      exact Finset.mem_filter.mpr ⟨(mem_heavyPathFinset_iff hT).mpr hphr,
        mem_plySetAt_iff.mp hv'.1⟩
    have h2 := heavyPath_ply_count_le_three hT r hΔ (pathHead_root hT r) q
    simp only [↓reduceIte] at h2
    exact (Finset.card_le_card hsub).trans h2
  have hlevel_pos : ∀ h, 0 < h → (levelSet h).card ≤ 3 := by
    intro h _
    by_cases hne : (levelSet h).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      set u := pathHead hT r v₀
      have hu : pathHead hT r u = u := pathHead_idemp hT r v₀
      have hsub : levelSet h ⊆ (heavyPathFinset hT r u).filter
          (fun v ↦ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) v) := by
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hv₀' := Finset.mem_filter.mp hv₀
        have hph : pathHead hT r v = u :=
          pathHead_eq_of_mem_plyDisk_same_lightDepth hT r hΔ
            (hv'.2.trans hv₀'.2.symm)
            (mem_plySetAt_iff.mp hv'.1) (mem_plySetAt_iff.mp hv₀'.1)
        exact Finset.mem_filter.mpr ⟨(mem_heavyPathFinset_iff hT).mpr hph,
          mem_plySetAt_iff.mp hv'.1⟩
      have h3 := heavyPath_ply_count_le_three hT r hΔ hu q
      have hle3 : (if u = r then 2 else 3) ≤ 3 := by split_ifs <;> omega
      exact ((Finset.card_le_card hsub).trans h3).trans hle3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le 3
  have hsum : (plySetAt T (heavyPathDrawing hT r Δ) (1 / 2) q).card ≤
      ∑ h ∈ Finset.range (H + 1), (levelSet h).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsplit : ∑ h ∈ Finset.range (H + 1), (levelSet h).card =
      (levelSet 0).card + ∑ h ∈ Finset.Ico 1 (H + 1), (levelSet h).card := by
    rw [Finset.sum_range_succ']
    have heq : ∑ k ∈ Finset.range H, (levelSet (k + 1)).card =
        ∑ h ∈ Finset.Ico 1 (H + 1), (levelSet h).card := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro a _ b _ h; omega
      · intro h hh
        have := Finset.mem_Ico.mp hh
        exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
    omega
  have htail : ∑ h ∈ Finset.Ico 1 (H + 1), (levelSet h).card ≤ 3 * H := by
    calc
      ∑ h ∈ Finset.Ico 1 (H + 1), (levelSet h).card
          ≤ ∑ _h ∈ Finset.Ico 1 (H + 1), 3 :=
        Finset.sum_le_sum fun h hh ↦ hlevel_pos h (Finset.mem_Ico.mp hh).1
      _ = 3 * H := by simp [Nat.mul_comm]
  omega

/-- Minimum pairwise vertex separation `≥ 1` (hence injectivity) of `heavyPathDrawing`. -/
theorem heavyPathDrawing_dist_ge_one {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) {x₁ x₂ : V} (hne : x₁ ≠ x₂) :
    1 ≤ dist (heavyPathDrawing hT r Δ x₁) (heavyPathDrawing hT r Δ x₂) := by
  by_cases hph : pathHead hT r x₁ = pathHead hT r x₂
  · have hge := dist_heavyPathDrawing_ge_weights hT r Δ hph hne
    have hS1 := one_le_levelScale hT r Δ (pathHead hT r x₁)
    have hw1 : (1 : ℝ) ≤ anchoredWeight hT r x₁ := by
      exact_mod_cast one_le_anchoredWeight hT r x₁
    have hw2 : (1 : ℝ) ≤ anchoredWeight hT r x₂ := by
      exact_mod_cast one_le_anchoredWeight hT r x₂
    nlinarith
  · classical
    let common : Finset V := hT.ancestorFinset r x₁ ∩ hT.ancestorFinset r x₂
    have hcom_ne : common.Nonempty := ⟨r, Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r x₁),
       (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r x₂)⟩⟩
    obtain ⟨a, ha_mem, ha_max⟩ := common.exists_max_image (T.vertexLength r) hcom_ne
    have hax₁ : hT.IsAncestor r a x₁ :=
      (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).1
    have hax₂ : hT.IsAncestor r a x₂ :=
      (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).2
    have hbranch_sep : ∀ (v c x : V), IsLightEdge hT r v c → hT.IsAncestor r c x →
        9 ≤ dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ v) ∧
        dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ v) <
          (1 / 3) * (levelScale hT r Δ v * (anchoredWeight hT r v : ℝ)) := by
      intro v c x hvc hcx
      have hih := anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r v) v le_rfl
      have hlo := (hih.2 c hvc x hcx).1
      have hhi := (hih.1 c hvc x hcx).1
      have hSc1 := one_le_levelScale hT r Δ c
      have hwv1 : (1 : ℝ) ≤ anchoredWeight hT r v := by
        exact_mod_cast one_le_anchoredWeight hT r v
      have hld18 : 18 ≤ layerDist hT r v c := by
        have := eighteen_mul_anchoredWeight_le_layerDist hT r v c
        linarith
      exact ⟨by nlinarith, hhi⟩
    have hdiff_disk_sep : ∀ (v w x : V), pathHead hT r v = pathHead hT r w → v ≠ w →
        dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ w) <
          (1 / 3) * (levelScale hT r Δ w * (anchoredWeight hT r w : ℝ)) →
        1 ≤ dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ x) := by
      intro v w x hvw_ph hvw_ne hxw
      have hdist_vw := dist_heavyPathDrawing_ge_weights hT r Δ hvw_ph hvw_ne
      have hSw : levelScale hT r Δ w = levelScale hT r Δ (pathHead hT r v) := by
        rw [levelScale_eq_pathHead hT r Δ w, ← hvw_ph]
      rw [hSw] at hxw
      have hS1 := one_le_levelScale hT r Δ (pathHead hT r v)
      have hwv1 : (1 : ℝ) ≤ anchoredWeight hT r v := by
        exact_mod_cast one_le_anchoredWeight hT r v
      have hww1 : (1 : ℝ) ≤ anchoredWeight hT r w := by
        exact_mod_cast one_le_anchoredWeight hT r w
      have htri := dist_triangle (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ x)
        (heavyPathDrawing hT r Δ w)
      nlinarith
    have htwo_disk_sep : ∀ (w₁ w₂ y₁ y₂ : V), pathHead hT r w₁ = pathHead hT r w₂ → w₁ ≠ w₂ →
        dist (heavyPathDrawing hT r Δ y₁) (heavyPathDrawing hT r Δ w₁) <
          (1 / 3) * (levelScale hT r Δ w₁ * (anchoredWeight hT r w₁ : ℝ)) →
        dist (heavyPathDrawing hT r Δ y₂) (heavyPathDrawing hT r Δ w₂) <
          (1 / 3) * (levelScale hT r Δ w₂ * (anchoredWeight hT r w₂ : ℝ)) →
        1 ≤ dist (heavyPathDrawing hT r Δ y₁) (heavyPathDrawing hT r Δ y₂) := by
      intro w₁ w₂ y₁ y₂ hvw_ph hvw_ne hy1 hy2
      have hdist_vw := dist_heavyPathDrawing_ge_weights hT r Δ hvw_ph hvw_ne
      set u := pathHead hT r w₁
      have hS1_eq : levelScale hT r Δ w₁ = levelScale hT r Δ u := levelScale_eq_pathHead hT r Δ w₁
      have hS2_eq : levelScale hT r Δ w₂ = levelScale hT r Δ u := by
        rw [levelScale_eq_pathHead hT r Δ w₂, ← hvw_ph]
      rw [hS1_eq] at hy1
      rw [hS2_eq] at hy2
      have hS1 := one_le_levelScale hT r Δ u
      have hw1 : (1 : ℝ) ≤ anchoredWeight hT r w₁ := by
        exact_mod_cast one_le_anchoredWeight hT r w₁
      have hw2 : (1 : ℝ) ≤ anchoredWeight hT r w₂ := by
        exact_mod_cast one_le_anchoredWeight hT r w₂
      have htri1 := dist_triangle (heavyPathDrawing hT r Δ w₁) (heavyPathDrawing hT r Δ y₁)
        (heavyPathDrawing hT r Δ w₂)
      have htri2 := dist_triangle (heavyPathDrawing hT r Δ y₁) (heavyPathDrawing hT r Δ y₂)
        (heavyPathDrawing hT r Δ w₂)
      rw [_root_.dist_comm (heavyPathDrawing hT r Δ w₁) (heavyPathDrawing hT r Δ y₁)] at htri1
      nlinarith
    by_cases ha1 : x₁ = a
    · subst ha1
      obtain ⟨w, c, hw_ph, _, hwc, hcx₂⟩ := exists_light_branch hT hax₂ hph
      have hb := hbranch_sep w c x₂ hwc hcx₂
      by_cases hwx : w = x₁
      · subst hwx; rw [_root_.dist_comm]; linarith [hb.1]
      · exact hdiff_disk_sep x₁ w x₂ hw_ph.symm (Ne.symm hwx) hb.2
    · by_cases ha2 : x₂ = a
      · subst ha2
        obtain ⟨w, c, hw_ph, _, hwc, hcx₁⟩ := exists_light_branch hT hax₁ (Ne.symm hph)
        have hb := hbranch_sep w c x₁ hwc hcx₁
        by_cases hwx : w = x₂
        · subst hwx; linarith [hb.1]
        · rw [_root_.dist_comm]
          exact hdiff_disk_sep x₂ w x₁ hw_ph.symm (Ne.symm hwx) hb.2
      · obtain ⟨c₁, ⟨hac₁, hx₁c₁⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := x₁)).mp ⟨hax₁, ha1⟩
        obtain ⟨c₂, ⟨hac₂, hx₂c₂⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := x₂)).mp ⟨hax₂, ha2⟩
        have hcne : c₁ ≠ c₂ := by
          rintro rfl
          have hle := ha_max c₁ (Finset.mem_inter.mpr
            ⟨(hT.mem_ancestorFinset_iff).mpr hx₁c₁, (hT.mem_ancestorFinset_iff).mpr hx₂c₂⟩)
          have := hac₁.vertexLength_eq
          omega
        by_cases hh1 : IsHeavyEdge hT r a c₁
        · have hl2 : IsLightEdge hT r a c₂ :=
            (isLightEdge_iff hT).mpr ⟨hac₂, fun h ↦ hcne (isHeavyEdge_unique hT hh1 h)⟩
          have hb2 := hbranch_sep a c₂ x₂ hl2 hx₂c₂
          by_cases hx1_same : pathHead hT r x₁ = pathHead hT r a
          · exact hdiff_disk_sep x₁ a x₂ hx1_same ha1 hb2.2
          · obtain ⟨w₁, d₁, hw1_ph, hc1w1, hwd1, hd1x1⟩ :=
              exists_light_branch hT hx₁c₁
                (by rw [pathHead_child_heavy hT hh1]; exact Ne.symm hx1_same)
            rw [pathHead_child_heavy hT hh1] at hw1_ph
            have hw1_ne_a : w₁ ≠ a := fun h ↦ hT.notMem_sector_of_isChild hac₁ (h ▸ hc1w1)
            have hb1 := hbranch_sep w₁ d₁ x₁ hwd1 hd1x1
            exact htwo_disk_sep w₁ a x₁ x₂ hw1_ph hw1_ne_a hb1.2 hb2.2
        · by_cases hh2 : IsHeavyEdge hT r a c₂
          · have hl1 : IsLightEdge hT r a c₁ := (isLightEdge_iff hT).mpr ⟨hac₁, hh1⟩
            have hb1 := hbranch_sep a c₁ x₁ hl1 hx₁c₁
            by_cases hx2_same : pathHead hT r x₂ = pathHead hT r a
            · rw [_root_.dist_comm]
              exact hdiff_disk_sep x₂ a x₁ hx2_same ha2 hb1.2
            · obtain ⟨w₂, d₂, hw2_ph, hc2w2, hwd2, hd2x2⟩ :=
                exists_light_branch hT hx₂c₂
                  (by rw [pathHead_child_heavy hT hh2]; exact Ne.symm hx2_same)
              rw [pathHead_child_heavy hT hh2] at hw2_ph
              have hw2_ne_a : w₂ ≠ a := fun h ↦ hT.notMem_sector_of_isChild hac₂ (h ▸ hc2w2)
              have hb2 := hbranch_sep w₂ d₂ x₂ hwd2 hd2x2
              rw [_root_.dist_comm]
              exact htwo_disk_sep w₂ a x₂ x₁ hw2_ph hw2_ne_a hb2.2 hb1.2
          · have hl1 : IsLightEdge hT r a c₁ := (isLightEdge_iff hT).mpr ⟨hac₁, hh1⟩
            have hl2 : IsLightEdge hT r a c₂ := (isLightEdge_iff hT).mpr ⟨hac₂, hh2⟩
            have hih := anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r a) a le_rfl
            have ha1_b := hih.2 c₁ hl1 x₁ hx₁c₁
            have ha2_b := hih.2 c₂ hl2 x₂ hx₂c₂
            have hSc : levelScale hT r Δ c₁ = levelScale hT r Δ c₂ :=
              levelScale_eq_of_lightDepth_eq hT r Δ
                ((lightDepth_child_light hT hl1).trans (lightDepth_child_light hT hl2).symm)
            have hS1 := one_le_levelScale hT r Δ c₁
            have hj_ne : layerIdx hT r a c₁ ≠ layerIdx hT r a c₂ :=
              fun h ↦ hcne (layerIdx_inj hT hl1 hl2 h)
            rw [← hSc] at ha2_b
            have hwa1 : (1 : ℝ) ≤ anchoredWeight hT r a := by
              exact_mod_cast one_le_anchoredWeight hT r a
            have htri1 := dist_triangle (heavyPathDrawing hT r Δ x₁) (heavyPathDrawing hT r Δ x₂)
              (heavyPathDrawing hT r Δ a)
            have htri2 := dist_triangle (heavyPathDrawing hT r Δ x₂) (heavyPathDrawing hT r Δ x₁)
              (heavyPathDrawing hT r Δ a)
            rw [_root_.dist_comm (heavyPathDrawing hT r Δ x₂) (heavyPathDrawing hT r Δ x₁)] at htri2
            rcases lt_or_gt_of_ne hj_ne with hlt | hgt
            · have h3d := three_mul_layerDist_le_of_lt hT hlt
              have hld18 : 18 ≤ layerDist hT r a c₁ := by
                have := eighteen_mul_anchoredWeight_le_layerDist hT r a c₁; linarith
              nlinarith
            · have h3d := three_mul_layerDist_le_of_lt hT hgt
              have hld18 : 18 ≤ layerDist hT r a c₂ := by
                have := eighteen_mul_anchoredWeight_le_layerDist hT r a c₂; linarith
              nlinarith

/-- Radius bound for `heavyPathDrawing`: every vertex lies within distance
`7 * |V| * (3 ^ (Δ + 2)) ^ (Nat.log 2 |V|)` of the origin `0`. -/
theorem heavyPathDrawing_dist_zero_le {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) (v : V) :
    dist (heavyPathDrawing hT r Δ v) 0 ≤
      7 * (Fintype.card V : ℝ) * levelStepScale Δ ^ (Nat.log 2 (Fintype.card V)) := by
  have hSr : levelScale hT r Δ r = levelStepScale Δ ^ (Nat.log 2 (Fintype.card V)) :=
    levelScale_root hT r Δ
  have hSpos : 0 < levelScale hT r Δ r := levelScale_pos hT r Δ r
  by_cases hvr : pathHead hT r v = r
  · rw [heavyPathDrawing_eq_rootPath hT r Δ hvr, dist_zero_right, norm_smul, norm_levelDir,
      mul_one, Real.norm_eq_abs, abs_of_nonneg]
    · have hoff := heavyPathOffset_le_six_mul_subtreeSize hT (pathHead_root hT r) (pathIndex hT r v)
      rw [subtreeSize_root] at hoff
      rw [hSr]
      have hn0 : (0 : ℝ) ≤ Fintype.card V := by positivity
      have hSp := levelScale_pos hT r Δ r
      rw [hSr] at hSp
      nlinarith
    · have hoff0 : 0 ≤ heavyPathOffset hT r r (pathIndex hT r v) := by
        rw [← heavyPathOffset_zero hT r r]
        exact heavyPathOffset_mono hT r r (Nat.zero_le _)
      exact mul_nonneg hSpos.le hoff0
  · obtain ⟨w, c, hw_ph, _, hwc, hcv⟩ :=
      exists_light_branch hT (hT.isAncestor_root r v) (by rw [pathHead_root]; exact Ne.symm hvr)
    rw [pathHead_root] at hw_ph
    have hvw_lt := (anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r w) w le_rfl).1
      c hwc v hcv
    have hSw : levelScale hT r Δ w = levelScale hT r Δ r := by
      rw [levelScale_eq_pathHead hT r Δ w, hw_ph]
    have hw_dist : dist (heavyPathDrawing hT r Δ w) 0 ≤
        6 * (Fintype.card V : ℝ) * levelScale hT r Δ r := by
      rw [heavyPathDrawing_eq_rootPath hT r Δ hw_ph, dist_zero_right, norm_smul, norm_levelDir,
        mul_one, Real.norm_eq_abs, abs_of_nonneg]
      · have hoff :=
          heavyPathOffset_le_six_mul_subtreeSize hT (pathHead_root hT r) (pathIndex hT r w)
        rw [subtreeSize_root] at hoff
        nlinarith [hSpos]
      · have hoff0 : 0 ≤ heavyPathOffset hT r r (pathIndex hT r w) := by
          rw [← heavyPathOffset_zero hT r r]
          exact heavyPathOffset_mono hT r r (Nat.zero_le _)
        exact mul_nonneg hSpos.le hoff0
    have hww_le : (anchoredWeight hT r w : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (anchoredWeight_le_subtreeSize hT r w).trans (subtreeSize_le_card hT r w)
    have htri := dist_triangle (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ w) 0
    rw [hSw] at hvw_lt
    rw [← hSr]
    nlinarith [hvw_lt.1, hSpos]

/-- **Theorem (`thm:log-drawing`, `main.tex:192-194`)**: For `α = 1 / 2`, every finite tree `T`
on `n = Fintype.card V ≥ 2` vertices with maximum degree at most `Δ` (`1 ≤ Δ`) admits an
injective planar straight-line drawing `Γ` with minimum vertex separation `≥ 1`, logarithmic ply
number `plyNumber T Γ (1 / 2) ≤ 3 * Nat.log 2 n + 2` (and `≤ 8 * Real.log n`), and polynomial
resolution-normalized bounding-box area `drawingArea Γ ≤ n ^ (22 * Δ)`. -/
theorem exists_logPly_polyArea_drawing {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hn : 2 ≤ Fintype.card V) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    ∃ Γ : V → EuclideanSpace ℝ (Fin 2),
      Function.Injective Γ ∧
      (∀ u v, u ≠ v → 1 ≤ dist (Γ u) (Γ v)) ∧
      plyNumber T Γ (1 / 2) ≤ 3 * Nat.log 2 (Fintype.card V) + 2 ∧
      (plyNumber T Γ (1 / 2) : ℝ) ≤ 8 * Real.log (Fintype.card V) ∧
      drawingArea Γ ≤ (Fintype.card V : ℝ) ^ (22 * Δ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hT.connected.nonempty
  let Γ := heavyPathDrawing hT r Δ
  have hsep : ∀ u v, u ≠ v → 1 ≤ dist (Γ u) (Γ v) :=
    fun _ _ hne ↦ heavyPathDrawing_dist_ge_one hT r hΔ hne
  have hinj : Function.Injective Γ := by
    intro u v heq
    by_contra hne
    have h1 := hsep u v hne
    rw [heq, _root_.dist_self] at h1
    linarith
  have hply_nat : plyNumber T Γ (1 / 2) ≤ 3 * Nat.log 2 (Fintype.card V) + 2 :=
    heavyPathDrawing_plyNumber_le hT r hΔ
  have hply_real : (plyNumber T Γ (1 / 2) : ℝ) ≤ 8 * Real.log (Fintype.card V) := by
    set n := Fintype.card V
    have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (2 / 3) ≤ 2 := by
        have hcube : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
        have hlt8 : Real.exp (2 / 3) ^ 3 < 8 := by
          rw [hcube]
          nlinarith [Real.exp_pos 1]
        by_contra hgt
        push Not at hgt
        have hgt3 : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 :=
          pow_lt_pow_left₀ hgt (by norm_num) (by decide)
        norm_num at hgt3
        linarith
      rw [← Real.log_exp (2 / 3)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hlog_n_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hnat_log_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
      have hlog := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at hlog
    have hnat_cast : (plyNumber T Γ (1 / 2) : ℝ) ≤ 3 * (Nat.log 2 n : ℝ) + 2 := by
      exact_mod_cast hply_nat
    have h3 : (Nat.log 2 n : ℝ) * (2 / 3) ≤ Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)).trans hnat_log_le
    linarith
  have harea : drawingArea Γ ≤ (Fintype.card V : ℝ) ^ (22 * Δ) := by
    set n := Fintype.card V
    set H := Nat.log 2 n
    set R := 7 * (n : ℝ) * levelStepScale Δ ^ H
    have hR0 : 0 ≤ R := by
      have := levelStepScale_pos Δ
      positivity
    have harea4 : drawingArea Γ ≤ 4 * R ^ 2 :=
      drawingArea_le_four_mul_sq_of_dist_le hR0 (heavyPathDrawing_dist_zero_le hT r hΔ)
    have h2H : (2 : ℝ) ^ H ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h3H : (3 : ℝ) ^ H ≤ (n : ℝ) ^ 2 := by
      calc
        (3 : ℝ) ^ H ≤ (4 : ℝ) ^ H := pow_le_pow_left₀ (by norm_num) (by norm_num) H
        _ = ((2 : ℝ) ^ H) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2H 2
    have hscale_sq : (levelStepScale Δ ^ H) ^ 2 ≤ (n : ℝ) ^ (4 * (Δ + 2)) := by
      rw [levelStepScale_eq]
      calc
        (((3 : ℝ) ^ (Δ + 2)) ^ H) ^ 2
            = ((3 : ℝ) ^ H) ^ (2 * (Δ + 2)) := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
        _ ≤ ((n : ℝ) ^ 2) ^ (2 * (Δ + 2)) := pow_le_pow_left₀ (by positivity) h3H _
        _ = (n : ℝ) ^ (4 * (Δ + 2)) := by rw [← pow_mul]; ring_nf
    have h196 : (196 : ℝ) ≤ (n : ℝ) ^ 8 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h28 : (196 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
      exact h28.trans (pow_le_pow_left₀ (by norm_num) hn2 8)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp_le : 8 + 2 + 4 * (Δ + 2) ≤ 22 * Δ := by omega
    calc
      drawingArea Γ ≤ 4 * R ^ 2 := harea4
      _ = 196 * (n : ℝ) ^ 2 * (levelStepScale Δ ^ H) ^ 2 := by dsimp only [R]; ring
      _ ≤ (n : ℝ) ^ 8 * (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * (Δ + 2)) := by
        have h1 : 196 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 8 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h196 (by positivity)
        exact mul_le_mul h1 hscale_sq (by positivity) (by positivity)
      _ = (n : ℝ) ^ (8 + 2 + 4 * (Δ + 2)) := by rw [← pow_add, ← pow_add]
      _ ≤ (n : ℝ) ^ (22 * Δ) := pow_le_pow_right₀ hn1 hexp_le
  exact ⟨Γ, hinj, hsep, hply_nat, hply_real, harea⟩

end Papers.arxiv_1808_03139

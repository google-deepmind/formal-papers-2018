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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Papers.arxiv_1808_03139.TwoDrawing

/-!
# Heavy-Path Layered Drawing Construction and Drawing-Disk Lemma

This module constructs the recursively scaled heavy-path layered drawing `heavyPathDrawing` and
its drawing disks `drawingDisk` from Section 3 and the Appendix of Goodrich and Johnson,
*Low Ply Drawings of Trees and 2-Trees* (`arXiv:1808.03139`):

- `levelStepScale`, `levelScale`, `heavyPathEdgeLen`, `heavyPathOffset`, `layerIdx`, `layerDist`,
  `heavyPathDrawing`, and `drawingDisk`.
- `drawingDisk_disjoint_same_path`: distinct vertices on the same heavy path have disjoint drawing
  disks.
- `anchored_subtree_annulus_and_ball`: key geometric invariant confining every anchored subtree
  and all its `(1 / 2)`-ply disks inside a separated radial annulus inside the anchor's drawing
  disk.
- `heavyPathDrawing_drawingDisk_spec` (Lemma `lem:drawinglemma`, `main.tex:296-303` &
  `main.tex:372-392`): proves all three properties of the drawing disks `D_v`.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph

/-- Relative scaling factor `3^(Δ + 2)` between consecutive levels of the heavy-path tree
(`O(3^Δ)`, satisfying Lemma `lem:drawinglemma` part 3 and guaranteeing unit vertex separation). -/
def levelStepScale (Δ : ℕ) : ℝ :=
  (3 : ℝ) ^ (Δ + 2)

/-- Maximum heavy-path light depth bound `H = Nat.log 2 |V|`. -/
def maxLightDepth (V : Type*) [Fintype V] : ℕ :=
  Nat.log 2 (Fintype.card V)

variable {V : Type*} [Fintype V]

/-- Scaling factor `levelStepScale Δ ^ (H - lightDepth v)` for vertex `v`. -/
noncomputable def levelScale {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) (v : V) : ℝ :=
  levelStepScale Δ ^ (maxLightDepth V - lightDepth hT r v)

/-- Explicit formula for `levelStepScale Δ`. -/
theorem levelStepScale_eq (Δ : ℕ) : levelStepScale Δ = (3 : ℝ) ^ (Δ + 2) := by
  rfl

/-- `levelStepScale Δ` is strictly positive. -/
theorem levelStepScale_pos (Δ : ℕ) : 0 < levelStepScale Δ := by
  unfold levelStepScale
  positivity

/-- `levelScale` is always at least `1`. -/
theorem one_le_levelScale {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) (v : V) :
    1 ≤ levelScale hT r Δ v := by
  unfold levelScale levelStepScale
  exact one_le_pow₀ (by
    have : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ (Δ + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith)

/-- `levelScale` is strictly positive. -/
theorem levelScale_pos {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) (v : V) :
    0 < levelScale hT r Δ v :=
  lt_of_lt_of_le one_pos (one_le_levelScale hT r Δ v)

/-- `levelScale` at the root equals `levelStepScale Δ ^ (Nat.log 2 |V|)`. -/
theorem levelScale_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) :
    levelScale hT r Δ r = levelStepScale Δ ^ (Nat.log 2 (Fintype.card V)) := by
  unfold levelScale maxLightDepth
  rw [lightDepth_root, Nat.sub_zero]

/-- Equal `lightDepth` implies equal `levelScale`. -/
theorem levelScale_eq_of_lightDepth_eq {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {v w : V} (h : lightDepth hT r v = lightDepth hT r w) :
    levelScale hT r Δ v = levelScale hT r Δ w := by
  unfold levelScale
  rw [h]

/-- Stepping across a light edge scales `levelScale` down by `levelStepScale Δ = 3^(Δ + 2)`. -/
theorem levelScale_of_lightEdge {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {a c : V} (h : IsLightEdge hT r a c) :
    levelScale hT r Δ a = levelStepScale Δ * levelScale hT r Δ c := by
  unfold levelScale
  have hld := lightDepth_child_light hT h
  have hle := lightDepth_le_log hT r c
  have hsub : maxLightDepth V - lightDepth hT r a = (maxLightDepth V - lightDepth hT r c) + 1 := by
    unfold maxLightDepth
    omega
  rw [hsub, pow_succ']

/-- `levelScale` is constant along each heavy path. -/
theorem levelScale_eq_pathHead {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) (v : V) :
    levelScale hT r Δ v = levelScale hT r Δ (pathHead hT r v) := by
  unfold levelScale
  rw [(pathHead_spec hT r v).2.1]

/-- Unscaled `DrawPath` edge lengths along the heavy path headed at `u`. -/
noncomputable def heavyPathEdgeLen {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    Fin (heavyPathLen hT r u) → ℝ :=
  drawPathLengths fun i : Fin (heavyPathLen hT r u) ↦
    (anchoredWeight hT r (heavyPathVert hT r u i.val) : ℝ)

/-- Unscaled 1D coordinate along the heavy path headed at `u`, starting at `0` for `u` (index `0`)
and stepping by `heavyPathEdgeLen hT r u j` for `1 ≤ j ≤ idx`. -/
noncomputable def heavyPathOffset {T : SimpleGraph V} (hT : T.IsTree) (r u : V) (idx : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (heavyPathLen hT r u) ↦ 0 < j.val ∧ j.val ≤ idx),
    heavyPathEdgeLen hT r u j

/-- Offset at index `0` is `0`. -/
theorem heavyPathOffset_zero {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    heavyPathOffset hT r u 0 = 0 := by
  unfold heavyPathOffset
  have hempty : Finset.univ.filter
      (fun j : Fin (heavyPathLen hT r u) ↦ 0 < j.val ∧ j.val ≤ 0) = ∅ := by
    ext j; simp; omega
  rw [hempty, Finset.sum_empty]

/-- Consecutive offset difference equals `heavyPathEdgeLen`. -/
theorem heavyPathOffset_succ_sub {T : SimpleGraph V} (hT : T.IsTree) (r u : V)
    {i : ℕ} (hi : i + 1 < heavyPathLen hT r u) :
    heavyPathOffset hT r u (i + 1) - heavyPathOffset hT r u i =
      heavyPathEdgeLen hT r u ⟨i + 1, hi⟩ := by
  unfold heavyPathOffset
  have hfilt : Finset.univ.filter
      (fun j : Fin (heavyPathLen hT r u) ↦ 0 < j.val ∧ j.val ≤ i + 1) =
      insert ⟨i + 1, hi⟩
        (Finset.univ.filter (fun j : Fin (heavyPathLen hT r u) ↦ 0 < j.val ∧ j.val ≤ i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨i + 1, hi⟩ : Fin (heavyPathLen hT r u)) ∉
      Finset.univ.filter (fun j : Fin (heavyPathLen hT r u) ↦ 0 < j.val ∧ j.val ≤ i) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem]
  ring

/-- Every `DrawPath` edge length along a heavy path is strictly positive. -/
theorem heavyPathEdgeLen_pos {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (j : Fin (heavyPathLen hT r u)) :
    0 < heavyPathEdgeLen hT r u j := by
  unfold heavyPathEdgeLen
  have hw0 : ∀ i : Fin (heavyPathLen hT r u),
      0 ≤ (anchoredWeight hT r (heavyPathVert hT r u i.val) : ℝ) := fun _ ↦ by positivity
  cases hj : j.val with
  | zero =>
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0]
    have hge := drawPathLengths_zero_ge (by omega) hw0
    have hw1 : (1 : ℝ) ≤ (anchoredWeight hT r (heavyPathVert hT r u 0) : ℝ) := by
      exact_mod_cast one_le_anchoredWeight hT r _
    linarith
  | succ m =>
    have hmlt : m + 1 < heavyPathLen hT r u := by omega
    have hjm : j = ⟨m + 1, hmlt⟩ := Fin.ext hj
    rw [hjm]
    have hge := drawPathLengths_succ_ge hw0 hmlt
    have hw1 : (1 : ℝ) ≤ (anchoredWeight hT r (heavyPathVert hT r u m) : ℝ) := by
      exact_mod_cast one_le_anchoredWeight hT r _
    have hw2 : (1 : ℝ) ≤ (anchoredWeight hT r (heavyPathVert hT r u (m + 1)) : ℝ) := by
      exact_mod_cast one_le_anchoredWeight hT r _
    linarith

/-- Adjacent heavy-path edge length is at least the sum of the two endpoint anchored weights. -/
theorem heavyPathEdgeLen_ge_weights {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    {i : ℕ} (hi : i + 1 < heavyPathLen hT r u) :
    (anchoredWeight hT r (heavyPathVert hT r u i) : ℝ) +
      (anchoredWeight hT r (heavyPathVert hT r u (i + 1)) : ℝ) ≤
      heavyPathEdgeLen hT r u ⟨i + 1, hi⟩ := by
  unfold heavyPathEdgeLen
  exact drawPathLengths_succ_ge
    (w := fun j : Fin (heavyPathLen hT r u) ↦
      (anchoredWeight hT r (heavyPathVert hT r u j.val) : ℝ))
    (fun _ ↦ by positivity) hi

/-- Consecutive `heavyPathEdgeLen` values satisfy the 2-drawing factor-of-2 ratio. -/
theorem heavyPathEdgeLen_ratio {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    {i : ℕ} (hi : i + 1 < heavyPathLen hT r u) :
    heavyPathEdgeLen hT r u ⟨i, by omega⟩ / 2 ≤ heavyPathEdgeLen hT r u ⟨i + 1, hi⟩ ∧
      heavyPathEdgeLen hT r u ⟨i + 1, hi⟩ ≤ 2 * heavyPathEdgeLen hT r u ⟨i, by omega⟩ := by
  unfold heavyPathEdgeLen
  exact drawPathLengths_ratio
    (w := fun j : Fin (heavyPathLen hT r u) ↦
      (anchoredWeight hT r (heavyPathVert hT r u j.val) : ℝ))
    (fun _ ↦ by positivity) hi

/-- Total offset along a heavy path headed at `u` is at most `6 * subtreeSize u`. -/
theorem heavyPathOffset_le_six_mul_subtreeSize {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) (idx : ℕ) :
    heavyPathOffset hT r u idx ≤ 6 * (subtreeSize hT r u : ℝ) := by
  unfold heavyPathOffset
  have hsub : ∑ j ∈ Finset.univ.filter
      (fun j : Fin (heavyPathLen hT r u) ↦ 0 < j.val ∧ j.val ≤ idx),
      heavyPathEdgeLen hT r u j ≤
      ∑ j : Fin (heavyPathLen hT r u), heavyPathEdgeLen hT r u j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ ↦ (heavyPathEdgeLen_pos hT j).le)
  have hsum := sum_drawPathLengths_le
    (w := fun i : Fin (heavyPathLen hT r u) ↦
      (anchoredWeight hT r (heavyPathVert hT r u i.val) : ℝ))
    (fun _ ↦ by positivity)
  have htot : (∑ i : Fin (heavyPathLen hT r u),
      (anchoredWeight hT r (heavyPathVert hT r u i.val) : ℝ)) = (subtreeSize hT r u : ℝ) := by
    exact_mod_cast sum_anchoredWeight_heavyPath hT hu
  rw [htot] at hsum
  exact hsub.trans hsum

/-- `heavyPathOffset` is monotone in `idx`. -/
theorem heavyPathOffset_mono {T : SimpleGraph V} (hT : T.IsTree) (r u : V)
    {i j : ℕ} (hij : i ≤ j) :
    heavyPathOffset hT r u i ≤ heavyPathOffset hT r u j := by
  unfold heavyPathOffset
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (heavyPathEdgeLen_pos hT _).le)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

/-- For `i < j`, `heavyPathOffset j - heavyPathOffset i` is at least the sum of endpoint weights. -/
theorem heavyPathOffset_strict_ge {T : SimpleGraph V} (hT : T.IsTree) (r u : V)
    {i j : ℕ} (hij : i < j) (hj : j < heavyPathLen hT r u) :
    (anchoredWeight hT r (heavyPathVert hT r u i) : ℝ) +
      (anchoredWeight hT r (heavyPathVert hT r u j) : ℝ) ≤
      heavyPathOffset hT r u j - heavyPathOffset hT r u i := by
  by_cases h1 : i + 1 = j
  · subst h1
    rw [heavyPathOffset_succ_sub hT r u hj]
    exact heavyPathEdgeLen_ge_weights hT hj
  · have hstep1 := heavyPathOffset_succ_sub hT r u (i := i) (by omega)
    have hstep2 := heavyPathOffset_succ_sub hT r u (i := j - 1) (by omega)
    have hjeq : j - 1 + 1 = j := by omega
    simp only [hjeq] at hstep2
    have hmid := heavyPathOffset_mono hT r u (i := i + 1) (j := j - 1) (by omega)
    have hw1 := heavyPathEdgeLen_ge_weights hT (r := r) (u := u) (i := i) (by omega)
    have hw2 := heavyPathEdgeLen_ge_weights hT (r := r) (u := u) (i := j - 1) (by omega)
    simp only [hjeq] at hw2
    have hnn1 : (0 : ℝ) ≤ anchoredWeight hT r (heavyPathVert hT r u (i + 1)) := by positivity
    have hnn2 : (0 : ℝ) ≤ anchoredWeight hT r (heavyPathVert hT r u (j - 1)) := by positivity
    linarith

/-- Layer index `0, 1, ..., (lightChildren a).card - 1` assigned to a light child `c` of `a`. -/
noncomputable def layerIdx {T : SimpleGraph V} (hT : T.IsTree) (r a c : V) : ℕ := by
  classical
  by_cases h : IsLightEdge hT r a c
  · exact ((lightChildren hT r a).equivFin ⟨c, (mem_lightChildren_iff hT).mpr h⟩).val
  · exact 0

/-- Every light child receives a layer index strictly less than `(lightChildren a).card`. -/
theorem layerIdx_lt {T : SimpleGraph V} (hT : T.IsTree) {r a c : V}
    (h : IsLightEdge hT r a c) :
    layerIdx hT r a c < (lightChildren hT r a).card := by
  classical
  unfold layerIdx
  split_ifs
  exact ((lightChildren hT r a).equivFin ⟨c, (mem_lightChildren_iff hT).mpr h⟩).isLt

/-- Distinct light children of `a` receive distinct layer indices. -/
theorem layerIdx_inj {T : SimpleGraph V} (hT : T.IsTree) {r a c₁ c₂ : V}
    (h₁ : IsLightEdge hT r a c₁) (h₂ : IsLightEdge hT r a c₂)
    (heq : layerIdx hT r a c₁ = layerIdx hT r a c₂) : c₁ = c₂ := by
  classical
  unfold layerIdx at heq
  split_ifs at heq
  have hfin : (lightChildren hT r a).equivFin ⟨c₁, (mem_lightChildren_iff hT).mpr h₁⟩ =
      (lightChildren hT r a).equivFin ⟨c₂, (mem_lightChildren_iff hT).mpr h₂⟩ :=
    Fin.ext heq
  exact congrArg Subtype.val ((lightChildren hT r a).equivFin.injective hfin)

/-- Unscaled radial distance `3^(layerIdx + 1) * 6 * anchoredWeight a` from anchor `a` to the
first vertex `c` of an anchored heavy path (`main.tex:380-388`). -/
noncomputable def layerDist {T : SimpleGraph V} (hT : T.IsTree) (r a c : V) : ℝ :=
  (3 : ℝ) ^ (layerIdx hT r a c + 1) * (6 * (anchoredWeight hT r a : ℝ))

/-- Lower bound `18 * anchoredWeight a ≤ layerDist a c`. -/
theorem eighteen_mul_anchoredWeight_le_layerDist {T : SimpleGraph V} (hT : T.IsTree) (r a c : V) :
    18 * (anchoredWeight hT r a : ℝ) ≤ layerDist hT r a c := by
  unfold layerDist
  have hwa : (0 : ℝ) ≤ anchoredWeight hT r a := by positivity
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (layerIdx hT r a c + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_pos (layerIdx hT r a c))
  nlinarith

/-- Distinct layers satisfy the factor-of-`3` geometric separation bound. -/
theorem three_mul_layerDist_le_of_lt {T : SimpleGraph V} (hT : T.IsTree) {r a c₁ c₂ : V}
    (hlt : layerIdx hT r a c₁ < layerIdx hT r a c₂) :
    3 * layerDist hT r a c₁ ≤ layerDist hT r a c₂ := by
  unfold layerDist
  have hpow : 3 * (3 : ℝ) ^ (layerIdx hT r a c₁ + 1) ≤ (3 : ℝ) ^ (layerIdx hT r a c₂ + 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hwv : (0 : ℝ) ≤ 6 * (anchoredWeight hT r a : ℝ) := by positivity
  nlinarith

/-- Unit direction vector at heavy-path level `h` (alternating horizontal and vertical axes). -/
noncomputable def levelDir (h : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if h % 2 = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1

/-- Every `levelDir h` has unit norm. -/
theorem norm_levelDir (h : ℕ) : ‖levelDir h‖ = 1 := by
  unfold levelDir
  split_ifs <;> simp

/-- The heavy-path layered planar drawing of `(T, r)` with maximum-degree bound `Δ`
(`main.tex:292-308`, `main.tex:372-392`), defined recursively on `lightDepth`. -/
noncomputable def heavyPathDrawing {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) :
    V → EuclideanSpace ℝ (Fin 2) :=
  WellFounded.fix (measure (lightDepth hT r)).wf fun v rec ↦ by
    classical
    by_cases hur : pathHead hT r v = r
    · exact (levelScale hT r Δ (pathHead hT r v) *
          heavyPathOffset hT r (pathHead hT r v) (pathIndex hT r v)) •
        levelDir (lightDepth hT r (pathHead hT r v))
    · have hlight : IsLightEdge hT r (hT.treeParent r (pathHead hT r v)) (pathHead hT r v) :=
        isLightEdge_of_pathHead_ne_root hT (pathHead_idemp hT r v) hur
      have hlt : lightDepth hT r (hT.treeParent r (pathHead hT r v)) < lightDepth hT r v := by
        have h1 := lightDepth_child_light hT hlight
        have h2 := (pathHead_spec hT r v).2.1
        omega
      let u := pathHead hT r v
      let a := hT.treeParent r u
      exact rec a hlt +
        (levelScale hT r Δ u * (layerDist hT r a u + heavyPathOffset hT r u (pathIndex hT r v))) •
          levelDir (lightDepth hT r u)

/-- The drawing disk `D_v` (`main.tex:297`, `main.tex:376`) centered at `heavyPathDrawing v` with
radius `levelScale v * anchoredWeight v`. -/
noncomputable def drawingDisk {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) (v : V) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (heavyPathDrawing hT r Δ v) (levelScale hT r Δ v * (anchoredWeight hT r v : ℝ))

/-- Equation for `heavyPathDrawing` on the root heavy path. -/
theorem heavyPathDrawing_eq_rootPath {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {v : V} (hv : pathHead hT r v = r) :
    heavyPathDrawing hT r Δ v =
      (levelScale hT r Δ r * heavyPathOffset hT r r (pathIndex hT r v)) •
        levelDir (lightDepth hT r r) := by
  classical
  conv_lhs => rw [heavyPathDrawing, WellFounded.fix_eq]
  split_ifs
  simp only [hv]

/-- Equation for `heavyPathDrawing` on any non-root anchored heavy path. -/
theorem heavyPathDrawing_eq_anchoredPath {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {v : V} (hv : pathHead hT r v ≠ r) :
    let u := pathHead hT r v
    let a := hT.treeParent r u
    heavyPathDrawing hT r Δ v =
      heavyPathDrawing hT r Δ a +
        (levelScale hT r Δ u * (layerDist hT r a u + heavyPathOffset hT r u (pathIndex hT r v))) •
          levelDir (lightDepth hT r u) := by
  classical
  dsimp only
  conv_lhs => rw [heavyPathDrawing, WellFounded.fix_eq]
  split_ifs with h1
  · exact (hv h1).elim
  · rfl

/-- Exact distance formula between two vertices on the same heavy path. -/
theorem dist_heavyPathDrawing_same_path {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {v w : V} (hph : pathHead hT r v = pathHead hT r w) :
    dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ w) =
      levelScale hT r Δ (pathHead hT r v) *
        |heavyPathOffset hT r (pathHead hT r v) (pathIndex hT r v) -
          heavyPathOffset hT r (pathHead hT r v) (pathIndex hT r w)| := by
  set u := pathHead hT r v
  have hSpos : 0 < levelScale hT r Δ u := levelScale_pos hT r Δ u
  by_cases hur : u = r
  · have hv : pathHead hT r v = r := hur
    have hw : pathHead hT r w = r := hph.symm.trans hur
    rw [heavyPathDrawing_eq_rootPath hT r Δ hv, heavyPathDrawing_eq_rootPath hT r Δ hw,
      dist_eq_norm, ← sub_smul, norm_smul, norm_levelDir, mul_one, ← mul_sub,
      Real.norm_eq_abs, abs_mul, abs_of_pos (hur ▸ hSpos)]
    simp only [hur]
  · have hv : pathHead hT r v ≠ r := hur
    have hw : pathHead hT r w ≠ r := fun h ↦ hur (hph.trans h)
    rw [heavyPathDrawing_eq_anchoredPath hT r Δ hv, heavyPathDrawing_eq_anchoredPath hT r Δ hw]
    simp only [← hph]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_levelDir, mul_one]
    have hdiff : levelScale hT r Δ u *
          (layerDist hT r (hT.treeParent r u) u + heavyPathOffset hT r u (pathIndex hT r v)) -
        levelScale hT r Δ u *
          (layerDist hT r (hT.treeParent r u) u + heavyPathOffset hT r u (pathIndex hT r w)) =
        levelScale hT r Δ u *
          (heavyPathOffset hT r u (pathIndex hT r v) -
            heavyPathOffset hT r u (pathIndex hT r w)) := by ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hSpos]

/-- Distinct vertices `v ≠ w` on the same heavy path are separated by at least the sum of their
drawing-disk radii `levelScale * (anchoredWeight v + anchoredWeight w)`. -/
theorem dist_heavyPathDrawing_ge_weights {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {v w : V} (hph : pathHead hT r v = pathHead hT r w) (hne : v ≠ w) :
    levelScale hT r Δ (pathHead hT r v) *
      ((anchoredWeight hT r v : ℝ) + (anchoredWeight hT r w : ℝ)) ≤
      dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ w) := by
  set u := pathHead hT r v
  have hidx_ne : pathIndex hT r v ≠ pathIndex hT r w := by
    intro heq
    have h1 := heavyPathVert_eq_of_pathHead hT (r := r) (u := u) (v := v) rfl
    have h2 := heavyPathVert_eq_of_pathHead hT (r := r) (u := u) (v := w) hph.symm
    rw [heq, h2] at h1
    exact hne h1.symm
  rw [dist_heavyPathDrawing_same_path hT r Δ hph]
  refine mul_le_mul_of_nonneg_left ?_ (levelScale_pos hT r Δ u).le
  have hv_eq := heavyPathVert_eq_of_pathHead hT (r := r) (u := u) (v := v) rfl
  have hw_eq := heavyPathVert_eq_of_pathHead hT (r := r) (u := u) (v := w) hph.symm
  have hv_lt : pathIndex hT r v < heavyPathLen hT r u := pathIndex_lt_heavyPathLen hT r v
  have hw_lt : pathIndex hT r w < heavyPathLen hT r u := by
    rw [hph]; exact pathIndex_lt_heavyPathLen hT r w
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have hge := heavyPathOffset_strict_ge hT r u hlt hw_lt
    rw [hv_eq, hw_eq] at hge
    have hpos : 0 ≤ heavyPathOffset hT r u (pathIndex hT r w) -
        heavyPathOffset hT r u (pathIndex hT r v) := by
      have := heavyPathOffset_mono hT r u hlt.le; linarith
    rw [abs_sub_comm, abs_of_nonneg hpos]
    exact hge
  · have hge := heavyPathOffset_strict_ge hT r u hgt hv_lt
    rw [hv_eq, hw_eq] at hge
    have hpos : 0 ≤ heavyPathOffset hT r u (pathIndex hT r v) -
        heavyPathOffset hT r u (pathIndex hT r w) := by
      have := heavyPathOffset_mono hT r u hgt.le; linarith
    rw [abs_of_nonneg hpos]
    linarith

/-- **Lemma (`lem:drawinglemma`, Part 1, `main.tex:299`)**: Distinct vertices on the same heavy
path have disjoint drawing disks `D_v` and `D_w`. -/
theorem drawingDisk_disjoint_same_path {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {v w : V} (hph : pathHead hT r v = pathHead hT r w) (hne : v ≠ w) :
    Disjoint (drawingDisk hT r Δ v) (drawingDisk hT r Δ w) := by
  have hdist_ge := dist_heavyPathDrawing_ge_weights hT r Δ hph hne
  rw [Set.disjoint_left]
  intro q hqv hqw
  unfold drawingDisk at hqv hqw
  rw [Metric.mem_ball] at hqv hqw
  rw [levelScale_eq_pathHead hT r Δ v] at hqv
  rw [levelScale_eq_pathHead hT r Δ w, ← hph] at hqw
  have htri : dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ w) ≤
      dist (heavyPathDrawing hT r Δ v) q + dist q (heavyPathDrawing hT r Δ w) :=
    dist_triangle _ _ _
  rw [_root_.dist_comm (heavyPathDrawing hT r Δ v) q] at htri
  linarith

private lemma layer_outer_le_third_radius {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) {a c : V} (hc : IsLightEdge hT r a c) :
    levelScale hT r Δ c * (3 * layerDist hT r a c / 2) ≤
      (1 / 3) * (levelScale hT r Δ a * (anchoredWeight hT r a : ℝ)) := by
  have hidx_lt := layerIdx_lt hT hc
  have hcard_le := card_lightChildren_le hT r a hΔ
  have hscale := levelScale_of_lightEdge hT r Δ hc
  have hSc := levelScale_pos hT r Δ c
  have hwa : (0 : ℝ) ≤ anchoredWeight hT r a := by positivity
  have hpow_tight : (3 : ℝ) ^ (layerIdx hT r a c + 1) ≤ (3 : ℝ) ^ (Δ - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hΔ1 : 1 ≤ Δ := by omega
  have h3eq : (3 : ℝ) ^ (Δ + 2) = 27 * (3 : ℝ) ^ (Δ - 1) := by
    have hsum : Δ + 2 = (Δ - 1) + 3 := by omega
    rw [hsum, pow_add]; norm_num; ring
  rw [hscale, levelStepScale, h3eq, layerDist]
  have hmul : (3 : ℝ) ^ (layerIdx hT r a c + 1) *
      (levelScale hT r Δ c * (anchoredWeight hT r a : ℝ)) ≤
      (3 : ℝ) ^ (Δ - 1) * (levelScale hT r Δ c * (anchoredWeight hT r a : ℝ)) :=
    mul_le_mul_of_nonneg_right hpow_tight (by positivity)
  linarith

/-- Core geometric invariant of `heavyPathDrawing`: every vertex `x` strictly below an anchor `a`
via a light child `c` lies inside `B(a, (1 / 3) * radius(D_a))` and inside the annulus
`(d_c / 2, 7 d_c / 5)`, and every `(1 / 2)`-ply disk of `x` lies inside the open annulus
`(d_c / 2, 3 d_c / 2)` around `a`. -/
theorem anchored_subtree_annulus_and_ball {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) :
    ∀ (s : ℕ) (a : V), subtreeSize hT r a ≤ s →
      (∀ c, IsLightEdge hT r a c → ∀ x, hT.IsAncestor r c x →
        dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) <
          (1 / 3) * (levelScale hT r Δ a * (anchoredWeight hT r a : ℝ)) ∧
        (∀ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x,
          levelScale hT r Δ c * (layerDist hT r a c / 2) < dist q (heavyPathDrawing hT r Δ a) ∧
          dist q (heavyPathDrawing hT r Δ a) <
            levelScale hT r Δ c * (3 * layerDist hT r a c / 2))) ∧
      (∀ c, IsLightEdge hT r a c → ∀ x, hT.IsAncestor r c x →
        levelScale hT r Δ c * (layerDist hT r a c / 2) <
          dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) ∧
        dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) <
          levelScale hT r Δ c * (7 * layerDist hT r a c / 5)) := by
  intro s
  induction s with
  | zero =>
    intro a ha
    have := one_le_subtreeSize hT r a
    omega
  | succ s ih =>
    intro a ha
    have hsub_lt : ∀ c, IsLightEdge hT r a c → ∀ v, hT.IsAncestor r c v →
        subtreeSize hT r v ≤ s := by
      intro c hc v hv
      have hstrict : subtreeSize hT r c < subtreeSize hT r a := by
        have h2 := two_mul_subtreeSize_le_of_isLightEdge hT hc
        have h1 := one_le_subtreeSize hT r c
        omega
      have hle := subtreeSize_le_of_isAncestor hT hv
      omega
    have hmain : ∀ c, IsLightEdge hT r a c → ∀ x, hT.IsAncestor r c x →
        (levelScale hT r Δ c * (layerDist hT r a c / 2) <
          dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) ∧
        dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) <
          levelScale hT r Δ c * (7 * layerDist hT r a c / 5)) ∧
        (∀ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x,
          levelScale hT r Δ c * (layerDist hT r a c / 2) < dist q (heavyPathDrawing hT r Δ a) ∧
          dist q (heavyPathDrawing hT r Δ a) <
            levelScale hT r Δ c * (3 * layerDist hT r a c / 2)) := by
      intro c hc x hx
      have hc_ph : pathHead hT r c = c := pathHead_child_light hT hc
      have hcr : c ≠ r := hc.isChild.ne_root
      have hc_par : hT.treeParent r c = a := hT.isAncestor_treeParent_of_isChild hc.isChild
      have hSc : 0 < levelScale hT r Δ c := levelScale_pos hT r Δ c
      have hwa1 : (1 : ℝ) ≤ (anchoredWeight hT r a : ℝ) := by
        exact_mod_cast one_le_anchoredWeight hT r a
      have hsz_lt_wa : (subtreeSize hT r c : ℝ) < (anchoredWeight hT r a : ℝ) := by
        exact_mod_cast subtreeSize_lt_anchoredWeight hT hc
      have hld_ge := eighteen_mul_anchoredWeight_le_layerDist hT r a c
      have hld_pos : 0 < layerDist hT r a c := by linarith
      have hoff_lt : ∀ idx, heavyPathOffset hT r c idx < layerDist hT r a c / 3 := fun idx ↦ by
        have h1 := heavyPathOffset_le_six_mul_subtreeSize hT hc_ph idx
        linarith
      by_cases hxon : pathHead hT r x = c
      · -- Case A: `x` lies directly on `c`'s heavy path
        have hx_ne_r : pathHead hT r x ≠ r := hxon.symm ▸ hcr
        have hpos_x := heavyPathDrawing_eq_anchoredPath hT r Δ hx_ne_r
        dsimp only at hpos_x
        rw [hxon, hc_par] at hpos_x
        have hoff0 : 0 ≤ heavyPathOffset hT r c (pathIndex hT r x) := by
          rw [← heavyPathOffset_zero hT r c]
          exact heavyPathOffset_mono hT r c (Nat.zero_le _)
        have hdist_xa : dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) =
            levelScale hT r Δ c *
              (layerDist hT r a c + heavyPathOffset hT r c (pathIndex hT r x)) := by
          rw [hpos_x, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_levelDir, mul_one,
            Real.norm_eq_abs, abs_of_pos (mul_pos hSc (by linarith))]
        have hv_bounds :
            levelScale hT r Δ c * (layerDist hT r a c / 2) <
              dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) ∧
            dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) <
              levelScale hT r Δ c * (7 * layerDist hT r a c / 5) := by
          rw [hdist_xa]
          have hlt := hoff_lt (pathIndex hT r x)
          constructor <;> nlinarith
        refine ⟨hv_bounds, fun q hq ↦ ?_⟩
        rw [mem_plyDisk_iff] at hq
        have hlight_dist : ∀ y, IsLightEdge hT r x y →
            dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ y) <
              levelScale hT r Δ c * (anchoredWeight hT r x : ℝ) := by
          intro y hy
          have hihx := (ih x (hsub_lt c hc x hx)).1 y hy y (hT.isAncestor_refl r y)
          rw [_root_.dist_comm]
          have hSx : levelScale hT r Δ x = levelScale hT r Δ c := by
            rw [levelScale_eq_pathHead hT r Δ x, hxon]
          rw [hSx] at hihx
          have hwx : (0 : ℝ) < anchoredWeight hT r x := by
            have h1 := one_le_anchoredWeight hT r x
            exact_mod_cast (by omega : 0 < anchoredWeight hT r x)
          nlinarith [hihx.1, hSc]
        by_cases hx_eq_c : x = c
        · subst hx_eq_c
          have hidx0 : pathIndex hT r x = 0 := pathIndex_of_pathHead hT hc_ph
          have hdist_ax : dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) =
              levelScale hT r Δ x * layerDist hT r a x := by
            rw [hdist_xa, hidx0, heavyPathOffset_zero, add_zero]
          have hmax_x : maxIncidentEdgeLength T (heavyPathDrawing hT r Δ) x ≤
              levelScale hT r Δ x * layerDist hT r a x := by
            refine maxIncidentEdgeLength_le (mul_pos hSc hld_pos).le ?_
            intro w hw
            rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
            · by_cases hhw : IsHeavyEdge hT r x w
              · have hphw : pathHead hT r w = x := by rw [pathHead_child_heavy hT hhw, hc_ph]
                rw [dist_heavyPathDrawing_same_path hT r Δ (hc_ph.trans hphw.symm), hc_ph, hidx0,
                  heavyPathOffset_zero, zero_sub, abs_neg]
                have hoff_nn : 0 ≤ heavyPathOffset hT r x (pathIndex hT r w) := by
                  rw [← heavyPathOffset_zero hT r x]
                  exact heavyPathOffset_mono hT r x (Nat.zero_le _)
                rw [abs_of_nonneg hoff_nn]
                have hlt := hoff_lt (pathIndex hT r w)
                nlinarith [hSc]
              · have hlt := hlight_dist w ((isLightEdge_iff hT).mpr ⟨hchild, hhw⟩)
                have hwx_le : (anchoredWeight hT r x : ℝ) ≤ (subtreeSize hT r x : ℝ) := by
                  exact_mod_cast anchoredWeight_le_subtreeSize hT r x
                nlinarith [hSc, hwx_le, hsz_lt_wa, hld_ge]
            · have hwa : w = a := hpar.unique_parent hc.isChild
              subst hwa
              exact hdist_ax.le
          have hrad : plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x ≤
              levelScale hT r Δ x * (layerDist hT r a x / 2) := by
            have := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax_x
            linarith
          have htri1 : dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) ≤
              dist q (heavyPathDrawing hT r Δ x) + dist q (heavyPathDrawing hT r Δ a) := by
            rw [_root_.dist_comm q (heavyPathDrawing hT r Δ x)]
            exact dist_triangle _ _ _
          have htri2 := dist_triangle q (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a)
          constructor <;> linarith
        · set k := pathIndex hT r x
          have hk_pos : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            have hxeq := heavyPathVert_eq_of_pathHead hT hxon
            rw [show pathIndex hT r x = 0 from hk0, heavyPathVert_zero] at hxeq
            exact hx_eq_c hxeq.symm
          have hk_lt : k < heavyPathLen hT r c := by
            rw [← hxon]; exact pathIndex_lt_heavyPathLen hT r x
          have hprev_eq : heavyPathOffset hT r c k - heavyPathOffset hT r c (k - 1) =
              heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ := by
            have h1 := heavyPathOffset_succ_sub hT r c (i := k - 1) (by omega)
            have hkeq : k - 1 + 1 = k := by omega
            simp only [hkeq] at h1
            exact h1
          have hpar_heavy : ∀ w, hT.IsChild r w x →
              pathHead hT r w = c ∧ pathIndex hT r w = k - 1 := by
            intro w hpar
            have hhw : IsHeavyEdge hT r w x := by
              by_contra hn
              have hphx := pathHead_child_light hT ((isLightEdge_iff hT).mpr ⟨hpar, hn⟩)
              rw [hphx] at hxon
              exact hx_eq_c hxon
            have hphw : pathHead hT r w = c := by rw [← pathHead_child_heavy hT hhw, hxon]
            have hidx_step := pathIndex_child_heavy hT hhw
            exact ⟨hphw, by omega⟩
          have hmax_x : maxIncidentEdgeLength T (heavyPathDrawing hT r Δ) x ≤
              levelScale hT r Δ c * (2 * heavyPathEdgeLen hT r c ⟨k, hk_lt⟩) := by
            have hnn_rhs : 0 ≤ levelScale hT r Δ c * (2 * heavyPathEdgeLen hT r c ⟨k, hk_lt⟩) :=
              mul_nonneg hSc.le (mul_nonneg (by norm_num) (heavyPathEdgeLen_pos hT _).le)
            refine maxIncidentEdgeLength_le hnn_rhs ?_
            intro w hw
            rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
            · by_cases hhw : IsHeavyEdge hT r x w
              · have hphw : pathHead hT r w = c := by rw [pathHead_child_heavy hT hhw, hxon]
                have hw_idx : pathIndex hT r w = k + 1 := pathIndex_child_heavy hT hhw
                have hkp1 : k + 1 < heavyPathLen hT r c := by
                  rw [← hw_idx, ← hphw]; exact pathIndex_lt_heavyPathLen hT r w
                rw [dist_heavyPathDrawing_same_path hT r Δ (hxon.trans hphw.symm), hxon, hw_idx,
                  abs_sub_comm, heavyPathOffset_succ_sub hT r c hkp1,
                  abs_of_pos (heavyPathEdgeLen_pos hT _)]
                exact mul_le_mul_of_nonneg_left (heavyPathEdgeLen_ratio hT hkp1).2 hSc.le
              · have hlt := hlight_dist w ((isLightEdge_iff hT).mpr ⟨hchild, hhw⟩)
                have hwx_le : (anchoredWeight hT r x : ℝ) ≤ heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ := by
                  have hge := heavyPathEdgeLen_ge_weights hT
                    (r := r) (u := c) (i := k - 1) (by omega)
                  have hkeq : k - 1 + 1 = k := by omega
                  simp only [hkeq] at hge
                  rw [heavyPathVert_eq_of_pathHead hT hxon] at hge
                  have hnn : (0 : ℝ) ≤ anchoredWeight hT r (heavyPathVert hT r c (k - 1)) := by
                    positivity
                  linarith
                have hpos_e := heavyPathEdgeLen_pos hT (r := r) (u := c) ⟨k, hk_lt⟩
                nlinarith [hSc]
            · obtain ⟨hphw, hw_idx⟩ := hpar_heavy w hpar
              rw [dist_heavyPathDrawing_same_path hT r Δ (hxon.trans hphw.symm), hxon, hw_idx,
                hprev_eq, abs_of_pos (heavyPathEdgeLen_pos hT _)]
              have hpos_e := heavyPathEdgeLen_pos hT (r := r) (u := c) ⟨k, hk_lt⟩
              nlinarith [hSc]
          have hrad : plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x ≤
              levelScale hT r Δ c * heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ := by
            have := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax_x
            linarith
          have hedge_le_off : heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ ≤ heavyPathOffset hT r c k := by
            have h0 : 0 ≤ heavyPathOffset hT r c (k - 1) := by
              rw [← heavyPathOffset_zero hT r c]
              exact heavyPathOffset_mono hT r c (Nat.zero_le _)
            linarith
          have hrad_upper : heavyPathOffset hT r c k +
              plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x / levelScale hT r Δ c ≤
              layerDist hT r a c / 2 := by
            by_cases hlast : k + 1 < heavyPathLen hT r c
            · have hmax_right : maxIncidentEdgeLength T (heavyPathDrawing hT r Δ) x ≤
                  levelScale hT r Δ c * (2 * heavyPathEdgeLen hT r c ⟨k + 1, hlast⟩) := by
                have hnn_r : 0 ≤ levelScale hT r Δ c *
                    (2 * heavyPathEdgeLen hT r c ⟨k + 1, hlast⟩) :=
                  mul_nonneg hSc.le (mul_nonneg (by norm_num) (heavyPathEdgeLen_pos hT _).le)
                refine maxIncidentEdgeLength_le hnn_r ?_
                intro w hw
                rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
                · by_cases hhw : IsHeavyEdge hT r x w
                  · have hphw : pathHead hT r w = c := by rw [pathHead_child_heavy hT hhw, hxon]
                    have hw_idx : pathIndex hT r w = k + 1 := pathIndex_child_heavy hT hhw
                    rw [dist_heavyPathDrawing_same_path hT r Δ (hxon.trans hphw.symm), hxon,
                      hw_idx, abs_sub_comm, heavyPathOffset_succ_sub hT r c hlast,
                      abs_of_pos (heavyPathEdgeLen_pos hT _)]
                    have hp := heavyPathEdgeLen_pos hT (r := r) (u := c) ⟨k + 1, hlast⟩
                    nlinarith [hSc]
                  · have hlt := hlight_dist w ((isLightEdge_iff hT).mpr ⟨hchild, hhw⟩)
                    have hwx_le : (anchoredWeight hT r x : ℝ) ≤
                        heavyPathEdgeLen hT r c ⟨k + 1, hlast⟩ := by
                      have hge := heavyPathEdgeLen_ge_weights hT (r := r) (u := c) hlast
                      rw [heavyPathVert_eq_of_pathHead hT hxon] at hge
                      have hnn : (0 : ℝ) ≤ anchoredWeight hT r (heavyPathVert hT r c (k + 1)) := by
                        positivity
                      linarith
                    have hp := heavyPathEdgeLen_pos hT (r := r) (u := c) ⟨k + 1, hlast⟩
                    nlinarith [hSc]
                · obtain ⟨hphw, hw_idx⟩ := hpar_heavy w hpar
                  rw [dist_heavyPathDrawing_same_path hT r Δ (hxon.trans hphw.symm), hxon,
                    hw_idx, hprev_eq, abs_of_pos (heavyPathEdgeLen_pos hT _)]
                  have hrat := (heavyPathEdgeLen_ratio hT (r := r) (u := c) hlast).1
                  refine mul_le_mul_of_nonneg_left (by linarith) hSc.le
              have hrad_r : plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x ≤
                  levelScale hT r Δ c * heavyPathEdgeLen hT r c ⟨k + 1, hlast⟩ := by
                have := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax_right
                linarith
              have hdiv_r : plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x / levelScale hT r Δ c ≤
                  heavyPathEdgeLen hT r c ⟨k + 1, hlast⟩ :=
                (div_le_iff₀ hSc).mpr (by linarith)
              have hstep := heavyPathOffset_succ_sub hT r c hlast
              have hlt := hoff_lt (k + 1)
              linarith
            · have hno_heavy : heavyChild hT r x = none := by
                have hxeq := heavyPathVert_eq_of_pathHead hT hxon
                have hkeq : k = heavyPathLen hT r c - 1 := by omega
                rw [show pathIndex hT r x = heavyPathLen hT r c - 1 from hkeq] at hxeq
                rw [← hxeq]
                exact (heavyPath_step_chain hT hc_ph).2.2
              have hmax_leaf : maxIncidentEdgeLength T (heavyPathDrawing hT r Δ) x ≤
                  levelScale hT r Δ c * heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ := by
                have hnn_l : 0 ≤ levelScale hT r Δ c * heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ :=
                  mul_nonneg hSc.le (heavyPathEdgeLen_pos hT _).le
                refine maxIncidentEdgeLength_le hnn_l ?_
                intro w hw
                rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
                · exfalso
                  have hempty := (heavyChild_eq_none_iff hT).mp hno_heavy
                  have hmem : w ∈ hpChildren hT r x := (mem_hpChildren_iff hT).mpr hchild
                  rw [hempty] at hmem
                  exact Finset.notMem_empty w hmem
                · obtain ⟨hphw, hw_idx⟩ := hpar_heavy w hpar
                  rw [dist_heavyPathDrawing_same_path hT r Δ (hxon.trans hphw.symm), hxon,
                    hw_idx, hprev_eq, abs_of_pos (heavyPathEdgeLen_pos hT _)]
              have hrad_l : plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x ≤
                  levelScale hT r Δ c * (heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ / 2) := by
                have := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax_leaf
                linarith
              have hdiv_l : plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x / levelScale hT r Δ c ≤
                  heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ / 2 :=
                (div_le_iff₀ hSc).mpr (by linarith)
              have hlt := hoff_lt k
              linarith
          have htri1 : dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) ≤
              dist q (heavyPathDrawing hT r Δ x) + dist q (heavyPathDrawing hT r Δ a) := by
            rw [_root_.dist_comm q (heavyPathDrawing hT r Δ x)]
            exact dist_triangle _ _ _
          have htri2 := dist_triangle q (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a)
          have hrad_lt_half :
              levelScale hT r Δ c * heavyPathOffset hT r c k +
                plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x ≤
              levelScale hT r Δ c * (layerDist hT r a c / 2) := by
            have := mul_le_mul_of_nonneg_left hrad_upper hSc.le
            have hmul_div : levelScale hT r Δ c *
                (plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x / levelScale hT r Δ c) =
                plyRadius T (heavyPathDrawing hT r Δ) (1 / 2) x := mul_div_cancel₀ _ hSc.ne'
            linarith
          constructor
          · have h1 : levelScale hT r Δ c * layerDist hT r a c ≤
                levelScale hT r Δ c * (layerDist hT r a c + heavyPathOffset hT r c k) -
                  levelScale hT r Δ c * heavyPathEdgeLen hT r c ⟨k, hk_lt⟩ := by
              nlinarith [hedge_le_off]
            linarith
          · linarith
      · -- Case B: `x` lies in a strict anchored subtree below some vertex `v` on `c`'s heavy path
        obtain ⟨v, c', hv_ph, hcv, hvc'_light, hc'_anc⟩ :=
          exists_light_branch hT hx (by rw [hc_ph]; exact Ne.symm hxon)
        rw [hc_ph] at hv_ph
        have hihv := ih v (hsub_lt c hc v hcv)
        have hv_ne_r : pathHead hT r v ≠ r := hv_ph.symm ▸ hcr
        have hpos_v := heavyPathDrawing_eq_anchoredPath hT r Δ hv_ne_r
        dsimp only at hpos_v
        rw [hv_ph, hc_par] at hpos_v
        have hoff_v0 : 0 ≤ heavyPathOffset hT r c (pathIndex hT r v) := by
          rw [← heavyPathOffset_zero hT r c]
          exact heavyPathOffset_mono hT r c (Nat.zero_le _)
        have hdist_va : dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ a) =
            levelScale hT r Δ c *
              (layerDist hT r a c + heavyPathOffset hT r c (pathIndex hT r v)) := by
          rw [hpos_v, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_levelDir, mul_one,
            Real.norm_eq_abs, abs_of_pos (mul_pos hSc (by linarith))]
        have hSv : levelScale hT r Δ v = levelScale hT r Δ c := by
          rw [levelScale_eq_pathHead hT r Δ v, hv_ph]
        have hwv_le : (anchoredWeight hT r v : ℝ) ≤ (subtreeSize hT r c : ℝ) := by
          exact_mod_cast (anchoredWeight_le_subtreeSize hT r v).trans
            (subtreeSize_le_of_isAncestor hT hcv)
        have hxv_lt : dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ v) <
            (1 / 3) * (levelScale hT r Δ c * (anchoredWeight hT r v : ℝ)) := by
          simpa only [hSv] using (hihv.1 c' hvc'_light x hc'_anc).1
        have hoff_v_ub := heavyPathOffset_le_six_mul_subtreeSize hT hc_ph (pathIndex hT r v)
        have hqv_bound : ∀ q ∈ plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x,
            dist q (heavyPathDrawing hT r Δ v) <
              (1 / 3) * (levelScale hT r Δ c * (anchoredWeight hT r v : ℝ)) := by
          intro q hq
          have hq_ann := (hihv.1 c' hvc'_light x hc'_anc).2 q hq
          have houter_v := layer_outer_le_third_radius hT r hΔ hvc'_light
          rw [hSv] at houter_v
          exact lt_of_lt_of_le hq_ann.2 houter_v
        have htri_x1 : dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ a) ≤
            dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ v) +
              dist (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ a) := by
          rw [_root_.dist_comm (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ v)]
          exact dist_triangle _ _ _
        have htri_x2 := dist_triangle (heavyPathDrawing hT r Δ x) (heavyPathDrawing hT r Δ v)
          (heavyPathDrawing hT r Δ a)
        refine ⟨⟨?_, ?_⟩, fun q hq ↦ ?_⟩
        · nlinarith [hSc, hld_ge, hwv_le, hsz_lt_wa, hoff_v0, hxv_lt, hdist_va, htri_x1]
        · nlinarith [hSc, hld_ge, hwv_le, hsz_lt_wa, hoff_v_ub, hxv_lt, hdist_va, htri_x2]
        · have hqv := hqv_bound q hq
          have htri_q1 : dist (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ a) ≤
              dist q (heavyPathDrawing hT r Δ v) + dist q (heavyPathDrawing hT r Δ a) := by
            rw [_root_.dist_comm q (heavyPathDrawing hT r Δ v)]
            exact dist_triangle _ _ _
          have htri_q2 := dist_triangle q (heavyPathDrawing hT r Δ v) (heavyPathDrawing hT r Δ a)
          constructor <;>
            nlinarith [hSc, hld_ge, hwv_le, hsz_lt_wa, hoff_v0, hoff_v_ub, hqv, hdist_va,
              htri_q1, htri_q2]
    refine ⟨fun c hc x hx ↦ ⟨?_, (hmain c hc x hx).2⟩, fun c hc x hx ↦ (hmain c hc x hx).1⟩
    have h1 := (hmain c hc x hx).1.2
    have h2 := layer_outer_le_third_radius hT r hΔ hc
    have hSc := levelScale_pos hT r Δ c
    have hld_pos : 0 < layerDist hT r a c := by
      have hwa1 : (1 : ℝ) ≤ anchoredWeight hT r a := by exact_mod_cast one_le_anchoredWeight hT r a
      linarith [eighteen_mul_anchoredWeight_le_layerDist hT r a c]
    nlinarith

/-- **Lemma (`lem:drawinglemma`, `main.tex:296-303` & `main.tex:372-392`)**:
The drawing disks `D_v = drawingDisk hT r Δ v` of `heavyPathDrawing` satisfy all three properties:
1. Distinct vertices `v ≠ w` on the same heavy path have disjoint drawing disks `D_v, D_w`.
2. Every ply disk of every vertex in a subtree anchored at `v` is contained in `D_v`, and ply
   disks of subtrees anchored via distinct light children `c₁ ≠ c₂` of `v` lie in disjoint radial
   annuli around `v`.
3. Every heavy path is scaled by the factor `3^(Δ + 2) = O(3^Δ)` relative to every heavy path
   anchored at one of its vertices. -/
theorem heavyPathDrawing_drawingDisk_spec {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) :
    (∀ v w, pathHead hT r v = pathHead hT r w → v ≠ w →
      Disjoint (drawingDisk hT r Δ v) (drawingDisk hT r Δ w)) ∧
    (∀ v c, IsLightEdge hT r v c → ∀ x, hT.IsAncestor r c x →
      plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x ⊆ drawingDisk hT r Δ v) ∧
    (∀ v c₁ c₂, IsLightEdge hT r v c₁ → IsLightEdge hT r v c₂ → c₁ ≠ c₂ →
      ∀ x₁ x₂, hT.IsAncestor r c₁ x₁ → hT.IsAncestor r c₂ x₂ →
        Disjoint (plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x₁)
          (plyDisk T (heavyPathDrawing hT r Δ) (1 / 2) x₂)) ∧
    (∀ v c, IsLightEdge hT r v c →
      levelScale hT r Δ v = (3 : ℝ) ^ (Δ + 2) * levelScale hT r Δ c) := by
  refine ⟨fun v w hph hne ↦ drawingDisk_disjoint_same_path hT r Δ hph hne, ?_, ?_,
    fun v c hvc ↦ levelScale_of_lightEdge hT r Δ hvc⟩
  · intro v c hvc x hx q hq
    have h := (anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r v) v le_rfl).1 c hvc x hx
    have houter := layer_outer_le_third_radius hT r hΔ hvc
    have hSv := levelScale_pos hT r Δ v
    have hwv : (0 : ℝ) ≤ anchoredWeight hT r v := by positivity
    unfold drawingDisk
    rw [Metric.mem_ball]
    nlinarith [(h.2 q hq).2]
  · intro v c₁ c₂ hc₁ hc₂ hne x₁ x₂ hx₁ hx₂
    have h1 := (anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r v) v le_rfl).1
      c₁ hc₁ x₁ hx₁
    have h2 := (anchored_subtree_annulus_and_ball hT r hΔ (subtreeSize hT r v) v le_rfl).1
      c₂ hc₂ x₂ hx₂
    have hSc : levelScale hT r Δ c₁ = levelScale hT r Δ c₂ := by
      unfold levelScale
      rw [lightDepth_child_light hT hc₁, lightDepth_child_light hT hc₂]
    have hj_ne : layerIdx hT r v c₁ ≠ layerIdx hT r v c₂ := fun h ↦ hne (layerIdx_inj hT hc₁ hc₂ h)
    have hSpos := levelScale_pos hT r Δ c₁
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have ha1 := h1.2 q hq1
    have ha2 := h2.2 q hq2
    rw [← hSc] at ha2
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have h3d : 3 * layerDist hT r v c₁ ≤ layerDist hT r v c₂ := by
        unfold layerDist
        have hpow : 3 * (3 : ℝ) ^ (layerIdx hT r v c₁ + 1) ≤
            (3 : ℝ) ^ (layerIdx hT r v c₂ + 1) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hwv : (0 : ℝ) ≤ 6 * (anchoredWeight hT r v : ℝ) := by positivity
        nlinarith
      nlinarith [hSpos]
    · have h3d : 3 * layerDist hT r v c₂ ≤ layerDist hT r v c₁ := by
        unfold layerDist
        have hpow : 3 * (3 : ℝ) ^ (layerIdx hT r v c₂ + 1) ≤
            (3 : ℝ) ^ (layerIdx hT r v c₁ + 1) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hwv : (0 : ℝ) ≤ 6 * (anchoredWeight hT r v : ℝ) := by positivity
        nlinarith
      nlinarith [hSpos]

end Papers.arxiv_1808_03139

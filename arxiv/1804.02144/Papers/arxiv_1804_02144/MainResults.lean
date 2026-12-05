module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazim Shakhatreh, Abdallah Khreishah,
   "Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices", arXiv:1804.02144
   (v1), https://arxiv.org/abs/1804.02144. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02144.Concavity
public import Papers.arxiv_1804_02144.FeasibleRegion
public import Papers.arxiv_1804_02144.GradientProjection
public import Papers.arxiv_1804_02144.SystemModel

/-!
# End-to-End Optimal UAV Placement Synthesis

Synthesizes Theorem 1 (`FeasibleRegion`), Theorem 2 (`Concavity`), and Algorithm 2
(`GradientProjection`) of Hazim Shakhatreh and Abdallah Khreishah,
*Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices* (`arXiv:1804.02144v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1804_02144.UAVPlacementNetwork.boxDiameter`: diagonal diameter
  `√((x_max - x_min)^2 + (y_max - y_min)^2)` of the 2D deployment rectangle.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.norm_sub_le_boxDiameter`: every 2D placement
  `xy ∈ net.feasibleRegion2D` has Euclidean distance at most `net.boxDiameter` to every ground user
  inside `[x_min, x_max] × [y_min, y_max]`.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.gradProjFixedPoint_global_optimal_3D`: end-to-end
  optimality combining Theorem 1, Theorem 2, and Algorithm 2—whenever `z_min > √3 d_max`, any
  fixed point `xy* ∈ net.feasibleRegion2D` of the gradient projection step lifts to a feasible 3D
  placement `(xy*, z_min)` and duration vector `τ*` maximizing total network lifetime `∑ τ_i` in
  Problem (4).
- `Papers.arxiv_1804_02144.tableIFeasibleNetwork_end_to_end`: concrete instantiation of the full
  Theorem 1 + Theorem 2 + Algorithm 2 pipeline on the 200-user Section IV network.

## Source correspondence

- `bare_conf.tex` (`arXiv:1804.02144v1`): Section III (`L133–339`, Problem (4),
  Theorem 1, Algorithm 1, Problem (10), Theorem 2, Algorithm 2) and Section IV (`L340–378`,
  Table I).
-/

public section

namespace Papers.arxiv_1804_02144

namespace UAVPlacementNetwork

variable {I : Type*} [Fintype I]

/-- Euclidean diameter `√((x_max - x_min)^2 + (y_max - y_min)^2)` of the 2D placement box
`[x_min, x_max] × [y_min, y_max]`. -/
@[expose] noncomputable def boxDiameter (net : UAVPlacementNetwork I) : ℝ :=
  Real.sqrt ((net.xMax - net.xMin) ^ 2 + (net.yMax - net.yMin) ^ 2)

/-- Definitional unfolding of `boxDiameter`. -/
theorem boxDiameter_def (net : UAVPlacementNetwork I) :
    net.boxDiameter = Real.sqrt ((net.xMax - net.xMin) ^ 2 + (net.yMax - net.yMin) ^ 2) := rfl

/-- `boxDiameter` is always nonnegative. -/
theorem boxDiameter_nonneg (net : UAVPlacementNetwork I) : 0 ≤ net.boxDiameter :=
  Real.sqrt_nonneg _

/-- Any two points in `[x_min, x_max] × [y_min, y_max]` lie within Euclidean distance
`net.boxDiameter`. -/
theorem norm_sub_le_boxDiameter (net : UAVPlacementNetwork I)
    {xy p : EuclideanSpace ℝ (Fin 2)}
    (hxy_x : net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) (hxy_y : net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)
    (hp_x : net.xMin ≤ p 0 ∧ p 0 ≤ net.xMax) (hp_y : net.yMin ≤ p 1 ∧ p 1 ≤ net.yMax) :
    ‖xy - p‖ ≤ net.boxDiameter := by
  have h0 : |xy 0 - p 0| ≤ net.xMax - net.xMin := by
    rw [abs_le]
    constructor <;> linarith
  have h1 : |xy 1 - p 1| ≤ net.yMax - net.yMin := by
    rw [abs_le]
    constructor <;> linarith
  have h0sq : (xy 0 - p 0) ^ 2 ≤ (net.xMax - net.xMin) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr h0
  have h1sq : (xy 1 - p 1) ^ 2 ≤ (net.yMax - net.yMin) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr h1
  have hnorm_sq : ‖xy - p‖ ^ 2 ≤ net.boxDiameter ^ 2 := by
    rw [norm_sq_fin2, boxDiameter_def, Real.sq_sqrt (by positivity)]
    simp only [PiLp.sub_apply]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) net.boxDiameter_nonneg).mp hnorm_sq

/-- **End-to-End Optimality Theorem (Theorems 1–2 and Algorithm 2)**:
For a well-posed UAV placement network whose feasible region `Q = net.feasibleRegion2D` has
horizontal user distances bounded by `dMax` with `√3 dMax < z_min`, `Q` is closed and convex
(Theorem 1), `net.reducedObjective` is concave on `Q` (Theorem 2), and any fixed point
`xy* ∈ Q` of the gradient projection step `net.gradProjStep Q γ` (`γ > 0`) lifts to a 3D
solution `(lift2DWithZ xy* net.zMin, τ*)` that is feasible for Problem (4) and globally
maximizes total network lifetime `∑_{i ∈ I} τ_i`. -/
theorem gradProjFixedPoint_global_optimal_3D {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    {dMax : ℝ} (hd : 0 ≤ dMax)
    (hbound : ∀ i : I, ∀ xy ∈ net.feasibleRegion2D, ‖xy - net.userPos i‖ ≤ dMax)
    (hz_lt : Real.sqrt 3 * dMax < net.zMin) {γ : ℝ} (hγ : 0 < γ)
    {xy_star : EuclideanSpace ℝ (Fin 2)} (hxy_mem : xy_star ∈ net.feasibleRegion2D)
    (hfixed : net.gradProjStep net.feasibleRegion2D γ xy_star = xy_star) :
    let u_star := lift2DWithZ xy_star net.zMin
    let τ_star := fun i : I ↦
      net.energy i / (net.pathLossFactor * uavDistanceAtZ net.zMin xy_star (net.userPos i) ^ 2)
    net.IsFeasible3D u_star τ_star ∧
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (τ : I → ℝ),
      net.IsFeasible3D u τ → totalLifetime τ ≤ totalLifetime τ_star := by
  have hconc : ConcaveOn ℝ net.feasibleRegion2D net.reducedObjective :=
    net.theorem2_concaveOn_reducedObjective h net.convex_feasibleRegion2D hd hbound hz_lt
  have hmax2D : ∀ y ∈ net.feasibleRegion2D,
      net.reducedObjective y ≤ net.reducedObjective xy_star :=
    net.isMaxOn_of_gradProjStep_eq_self net.isClosed_feasibleRegion2D
      net.convex_feasibleRegion2D hconc h.zMin_pos.ne' hγ hxy_mem hfixed
  exact (net.optimal_lifetime_equiv_reducedObjective h xy_star).mp ⟨hxy_mem, hmax2D⟩

end UAVPlacementNetwork

/-- End-to-end instantiation of Theorems 1–2 and Algorithm 2 on the 200-user Section IV
network `tableIFeasibleNetwork`: the 2D feasible region `Q` is nonempty, compact, and convex,
`tableIFeasibleNetwork.reducedObjective` is concave on `Q`, and every Algorithm 2 fixed point
in `Q` globally maximizes 3D uplink network lifetime. -/
theorem tableIFeasibleNetwork_end_to_end :
    tableIFeasibleNetwork.feasibleRegion2D.Nonempty ∧
    IsCompact tableIFeasibleNetwork.feasibleRegion2D ∧
    Convex ℝ tableIFeasibleNetwork.feasibleRegion2D ∧
    ConcaveOn ℝ tableIFeasibleNetwork.feasibleRegion2D tableIFeasibleNetwork.reducedObjective ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ) {xy_star : EuclideanSpace ℝ (Fin 2)},
      xy_star ∈ tableIFeasibleNetwork.feasibleRegion2D →
      tableIFeasibleNetwork.gradProjStep tableIFeasibleNetwork.feasibleRegion2D γ xy_star =
        xy_star →
      let u_star := lift2DWithZ xy_star tableIFeasibleNetwork.zMin
      let τ_star := fun i : Fin 200 ↦
        tableIFeasibleNetwork.energy i /
          (tableIFeasibleNetwork.pathLossFactor *
            uavDistanceAtZ tableIFeasibleNetwork.zMin xy_star
              (tableIFeasibleNetwork.userPos i) ^ 2)
      tableIFeasibleNetwork.IsFeasible3D u_star τ_star ∧
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (τ : Fin 200 → ℝ),
        tableIFeasibleNetwork.IsFeasible3D u τ →
          UAVPlacementNetwork.totalLifetime τ ≤ UAVPlacementNetwork.totalLifetime τ_star := by
  have hwp := tableIFeasibleNetwork_isWellPosed
  have hne : tableIFeasibleNetwork.feasibleRegion2D.Nonempty :=
    (tableIFeasibleNetwork.exists_feasible3D_iff_feasibleRegion2D_nonempty hwp).mp
      ⟨_, _, tableIFeasibleNetwork_center_feasible.choose_spec⟩
  have hdiam : tableIFeasibleNetwork.boxDiameter = 250 * Real.sqrt 2 := by
    rw [UAVPlacementNetwork.boxDiameter_def]
    have hx : tableIFeasibleNetwork.xMax - tableIFeasibleNetwork.xMin = 250 := by
      change (250 : ℝ) - 0 = 250
      norm_num
    have hy : tableIFeasibleNetwork.yMax - tableIFeasibleNetwork.yMin = 250 := by
      change (250 : ℝ) - 0 = 250
      norm_num
    rw [hx, hy, show (250 : ℝ) ^ 2 + 250 ^ 2 = 250 ^ 2 * 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hbound : ∀ i : Fin 200, ∀ xy ∈ tableIFeasibleNetwork.feasibleRegion2D,
      ‖xy - tableIFeasibleNetwork.userPos i‖ ≤ 250 * Real.sqrt 2 := by
    intro i xy hxy
    rcases UAVPlacementNetwork.mem_feasibleRegion2D_iff.mp hxy with ⟨_, hx, hy⟩
    rw [← hdiam]
    exact tableIFeasibleNetwork.norm_sub_le_boxDiameter hx hy
      (tableIUserPos_mem_box i).1 (tableIUserPos_mem_box i).2
  have hconc : ConcaveOn ℝ tableIFeasibleNetwork.feasibleRegion2D
      tableIFeasibleNetwork.reducedObjective :=
    tableIFeasibleNetwork.theorem2_concaveOn_reducedObjective hwp
      tableIFeasibleNetwork.convex_feasibleRegion2D (by positivity) hbound
      tableIFeasibleNetwork_altitude_condition
  refine ⟨hne, tableIFeasibleNetwork.isCompact_feasibleRegion2D,
    tableIFeasibleNetwork.convex_feasibleRegion2D, hconc, fun {_} hγ {_} hxy_mem hfixed ↦ ?_⟩
  exact tableIFeasibleNetwork.gradProjFixedPoint_global_optimal_3D hwp (by positivity) hbound
    tableIFeasibleNetwork_altitude_condition hγ hxy_mem hfixed

end Papers.arxiv_1804_02144

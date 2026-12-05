module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02346.Defs
public import Papers.arxiv_1808_02346.Reynolds
public import Papers.arxiv_1808_02346.GoemansWilliamson

import PaperLib.Geometry.Sphere.Covering
import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Spherical Discretization, Orbit Partitions, and the Weak Lower Bound

Formalizes Section 2 (Lemma 2.1 and Lemma 2.2) of de Oliveira Filho and Vallentin, *On the
integrality gap of the maximum-cut semidefinite programming relaxation in fixed dimension*
(`arXiv:1808.02346v3`, *Discrete Analysis* 2020:10):

1. Finite measurable partitions of $S^{n-1}$ with small inner-product oscillation
   (`IsSpherePartition`, `RespectsPartition`, `exists_spherePartition_inner_osc`).
2. Orbit cells $[u, X] = \{T \in O(n) : T u \in X\}$, weight matrix $A_z$ (Eq. (6)), Reynolds
   integral identity (`sum_mul_one_sub_reynoldsOp_outerSelf_eq`), and partition SDP bounds
   (`exists_respectsPartition_sum_eq_sdp_one`, `exists_respectsPartition_sum_ge_sdp_one`,
   `sdp_ge_of_inner_osc`, Eq. (7)).
3. Lemma 2.1 (`additive_error_partition`, Eq. (5)) and Lemma 2.2 (`IsWeakMainFeasible`,
   `weaker_main_ge_integralityRatio`, `integralityRatio_le_sSup_isWeakMainFeasible`, Eq. (8)–(9)).

## Source correspondence

* `oliveira2020.tex` (`arXiv:1808.02346v3`, *Discrete Analysis* 2020:10), Section 2
  (lines 415–608): orbit cells and $A_z$ (Eq. (6), lines 443–479), Eq. (7) (lines 480–488),
  Lemma 2.1 (Eq. (5), lines 420–518), Lemma 2.2 (Eq. (8)–(9), lines 523–608).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Real Filter Topology Function
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1808_02346

/-! ### 1. Finite measurable partitions of $S^{n-1}$ and oscillation bounds -/

/-- A finite measurable partition $P_0, \dots, P_{m-1}$ of the unit sphere $S^{n-1}$. -/
def IsSpherePartition {n m : ℕ} (P : Fin m → Set (UnitSphere n)) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ

/-- A function $f \colon S^{n-1} \to \mathbb{R}$ respects a partition $P$ if it is constant on
each cell $P_i$. -/
def RespectsPartition {n m : ℕ} (P : Fin m → Set (UnitSphere n)) (f : UnitSphere n → ℝ) : Prop :=
  ∀ i (x y : UnitSphere n), x ∈ P i → y ∈ P i → f x = f y

/-- For every $n \ge 1$ and $\varepsilon > 0$, there exists a finite measurable partition of
$S^{n-1}$ into nonempty cells such that the inner product $\langle x, y \rangle$ varies by at most
$\varepsilon$ on every product of two cells $P_i \times P_j$. -/
theorem exists_spherePartition_inner_osc {n : ℕ} (_hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Fin m → Set (UnitSphere n)),
      IsSpherePartition P ∧ (∀ i, (P i).Nonempty) ∧
        ∀ i j (x x' : UnitSphere n), x ∈ P i → x' ∈ P i →
          ∀ (y y' : UnitSphere n), y ∈ P j → y' ∈ P j →
            |⟪(x : EuclideanSpace ℝ (Fin n)), y⟫ - ⟪(x' : EuclideanSpace ℝ (Fin n)), y'⟫| ≤ ε := by
  classical
  let ρ : ℝ := min 1 (ε / 4)
  have hρ : 0 < ρ := lt_min zero_lt_one (by linarith)
  have hρ_le : 2 * ρ ≤ ε / 2 := by
    have h1 : ρ ≤ ε / 4 := min_le_right _ _
    linarith
  obtain ⟨C, _, hcov, _⟩ :=
    Metric.exists_finset_closedSphericalCap_cover (Set.univ : Set (UnitSphere n)) hρ
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let B : Fin (Fintype.card C) → Set (UnitSphere n) := fun a ↦
    Metric.closedSphericalCap ((e a : UnitSphere n) : EuclideanSpace ℝ (Fin n)) (1 - ρ ^ 2 / 2)
  have hB_meas : ∀ a, MeasurableSet (B a) := fun a ↦
    (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hB_univ : (⋃ a : Fin (Fintype.card C), B a) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx := hcov (Set.mem_univ x)
    rcases Set.mem_iUnion₂.mp hx with ⟨ω, hω, hxω⟩
    exact ⟨e.symm ⟨ω, hω⟩, by simpa [B] using hxω⟩
  have hB_diam : ∀ a (x x' : UnitSphere n), x ∈ B a → x' ∈ B a →
      ‖(x : EuclideanSpace ℝ (Fin n)) - (x' : EuclideanSpace ℝ (Fin n))‖ ≤ ε / 2 := by
    intro a x x' hx hx'
    have h1 := (Metric.mem_closedSphericalCap_iff_norm_sub_le hρ.le).mp hx
    have h2 := (Metric.mem_closedSphericalCap_iff_norm_sub_le hρ.le).mp hx'
    calc ‖(x : EuclideanSpace ℝ (Fin n)) - (x' : EuclideanSpace ℝ (Fin n))‖
        ≤ ‖(x : EuclideanSpace ℝ (Fin n)) - ((e a : UnitSphere n) : EuclideanSpace ℝ (Fin n))‖ +
            ‖((e a : UnitSphere n) : EuclideanSpace ℝ (Fin n)) - (x' : EuclideanSpace ℝ (Fin n))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ + ρ := add_le_add h1 (by rwa [norm_sub_rev])
      _ = 2 * ρ := by ring
      _ ≤ ε / 2 := hρ_le
  let D : Fin (Fintype.card C) → Set (UnitSphere n) := fun a ↦
    B a \ ⋃ (b : Fin (Fintype.card C)) (_ : b < a), B b
  have hD_meas : ∀ a, MeasurableSet (D a) := fun a ↦
    (hB_meas a).diff (MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ hB_meas b)
  have hD_disj : Pairwise (Disjoint on D) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hxb.2 (Set.mem_iUnion₂.mpr ⟨a, hlt, hxa.1⟩)
    · exact hxa.2 (Set.mem_iUnion₂.mpr ⟨b, hgt, hxb.1⟩)
  have hD_univ : (⋃ a : Fin (Fintype.card C), D a) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let Sx : Finset (Fin (Fintype.card C)) := Finset.univ.filter fun a ↦ x ∈ B a
    have hSx_ne : Sx.Nonempty := by
      have hx : x ∈ ⋃ a : Fin (Fintype.card C), B a := hB_univ.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    let a₀ := Sx.min' hSx_ne
    have ha₀_mem : x ∈ B a₀ := (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2
    refine ⟨a₀, ha₀_mem, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro b hlt hb
    have hb_mem : b ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    exact not_lt_of_ge (Finset.min'_le Sx b hb_mem) hlt
  let ι := { a : Fin (Fintype.card C) // (D a).Nonempty }
  let φ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let P : Fin (Fintype.card ι) → Set (UnitSphere n) := fun i ↦ D (φ i).1
  refine ⟨Fintype.card ι, P, ⟨fun i ↦ hD_meas (φ i).1, ?_, ?_⟩, fun i ↦ (φ i).2, ?_⟩
  · intro i j hij
    have hne : (φ i).1 ≠ (φ j).1 := fun h ↦ hij (φ.injective (Subtype.ext h))
    exact hD_disj hne
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ a : Fin (Fintype.card C), D a := hD_univ.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    exact ⟨φ.symm ⟨a, ⟨x, ha⟩⟩, by simpa [P] using ha⟩
  · intro i j x x' hx hx' y y' hy hy'
    let E := EuclideanSpace ℝ (Fin n)
    have hxx' : ‖(x : E) - (x' : E)‖ ≤ ε / 2 := hB_diam (φ i).1 x x' hx.1 hx'.1
    have hyy' : ‖(y : E) - (y' : E)‖ ≤ ε / 2 := hB_diam (φ j).1 y y' hy.1 hy'.1
    have hdecomp : ⟪(x : E), (y : E)⟫ - ⟪(x' : E), (y' : E)⟫ =
        ⟪(x : E), (y : E) - (y' : E)⟫ + ⟪(x : E) - (x' : E), (y' : E)⟫ := by
      rw [inner_sub_right, inner_sub_left]
      ring
    rw [hdecomp]
    calc |⟪(x : E), (y : E) - (y' : E)⟫ + ⟪(x : E) - (x' : E), (y' : E)⟫|
        ≤ |⟪(x : E), (y : E) - (y' : E)⟫| + |⟪(x : E) - (x' : E), (y' : E)⟫| := abs_add_le _ _
      _ ≤ ‖(x : E)‖ * ‖(y : E) - (y' : E)‖ + ‖(x : E) - (x' : E)‖ * ‖(y' : E)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = 1 * ‖(y : E) - (y' : E)‖ + ‖(x : E) - (x' : E)‖ * 1 := by
          rw [UnitSphere.norm_coe x, UnitSphere.norm_coe y']
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε

/-! ### 2. Orbit cells $[u, X] \subset O(n)$, discretized weight matrix $A_z$, and SDP bounds -/

/-- The orbit cell $[u, X] = \{T \in O(n) : T u \in X\}$ for $u \in S^{n-1}$ and
$X \subseteq S^{n-1}$. -/
def orbitCell (n : ℕ) (u : UnitSphere n) (X : Set (UnitSphere n)) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  {T | (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv u ∈ X}

/-- If $X \subseteq S^{n-1}$ is measurable, then $[u, X] \subseteq O(n)$ is measurable. -/
theorem measurableSet_orbitCell {n : ℕ} (u : UnitSphere n) {X : Set (UnitSphere n)}
    (hX : MeasurableSet X) : MeasurableSet (orbitCell n u X) := by
  have hAct : Measurable (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv u) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
      (continuous_id.prodMk continuous_const)).measurable
  exact hX.preimage hAct

/-- If $(P_i)$ covers $S^{n-1}$, then $([u, P_i])$ covers $O(n)$. -/
theorem iUnion_orbitCell {n m : ℕ} (u : UnitSphere n) {P : Fin m → Set (UnitSphere n)}
    (hP : (⋃ i, P i) = Set.univ) :
    (⋃ i, orbitCell n u (P i)) = Set.univ := by
  ext T
  simp only [orbitCell, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have h : (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv u ∈ ⋃ i, P i :=
    hP.symm ▸ Set.mem_univ _
  exact Set.mem_iUnion.mp h

/-- If $(P_i)$ are pairwise disjoint, then $([u, P_i])$ are pairwise disjoint. -/
theorem pairwise_disjoint_orbitCell {n m : ℕ} (u : UnitSphere n)
    {P : Fin m → Set (UnitSphere n)} (hP : Pairwise (Disjoint on P)) :
    Pairwise (Disjoint on fun i ↦ orbitCell n u (P i)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro T hTi hTj
  exact Set.disjoint_left.mp (hP hij) hTi hTj

/-- The discretized weight matrix $A_z(i, j) = \sum_{t \in I} z(t) \mu([e_0, P_i] \cap [v_t, P_j])$
associated to a finite measurable partition $P$ of $S^{n-1}$ and weights $z$ on
$I \subseteq [-1, 1]$. -/
def partitionWeightMatrix {n m : ℕ} (hn : 2 ≤ n) (P : Fin m → Set (UnitSphere n))
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ t ∈ I.attach, z t.1 *
      (orthoHaar n
        (orbitCell n (stdSphereVec₀ hn) (P i) ∩
          orbitCell n (stdSphereVec₁ hn (ht t.1 t.2)) (P j))).toReal

/-- Nonnegativity of `partitionWeightMatrix` when $z \ge 0$ on $I$. -/
theorem partitionWeightMatrix_nonneg {n m : ℕ} (hn : 2 ≤ n) (P : Fin m → Set (UnitSphere n))
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) {z : ℝ → ℝ} (hz : ∀ t ∈ I, 0 ≤ z t) :
    ∀ i j, 0 ≤ partitionWeightMatrix hn P I ht z i j := by
  intro i j
  simp only [partitionWeightMatrix, Matrix.of_apply]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hz t.1 t.2) ENNReal.toReal_nonneg

/-- Orbit-cell decomposition of the Reynolds average for a measurable function $f \colon S^{n-1} \to
\mathbb{R}$ taking constant values $c_i$ on the cells $P_i$ of a finite measurable partition. -/
theorem sum_mul_one_sub_reynoldsOp_outerSelf_eq {n m : ℕ} (hn : 2 ≤ n)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    {f : UnitSphere n → ℝ} (hf_meas : Measurable f) {c : Fin m → ℝ}
    (hc : ∀ i (x : UnitSphere n), x ∈ P i → f x = c i)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ) :
    ∑ t ∈ I.attach, z t.1 *
        (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2))) =
      ∑ i : Fin m, ∑ j : Fin m, (1 - c i * c j) * partitionWeightMatrix hn P I ht z i j := by
  let B : ℝ := ∑ i : Fin m, |c i|
  have hf_bd : ∀ x : UnitSphere n, |f x| ≤ B := by
    intro x
    have hx : x ∈ ⋃ i, P i := hP.2.2.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rw [hc i x hxi]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
  let orb (w : UnitSphere n) (T : Matrix.orthogonalGroup (Fin n) ℝ) : UnitSphere n :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv w
  have hAct : ∀ w, Measurable (orb w) := fun w ↦
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
      (continuous_id.prodMk continuous_const)).measurable
  have hTerm : ∀ t : I,
      1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2)) =
        ∑ i : Fin m, ∑ j : Fin m, (1 - c i * c j) *
          (orthoHaar n
            (orbitCell n (stdSphereVec₀ hn) (P i) ∩
              orbitCell n (stdSphereVec₁ hn (ht t.1 t.2)) (P j))).toReal := by
    intro t
    let u := stdSphereVec₀ hn
    let v := stdSphereVec₁ hn (ht t.1 t.2)
    let g : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun T ↦ 1 - f (orb u T) * f (orb v T)
    have hg_meas : Measurable g :=
      measurable_const.sub ((hf_meas.comp (hAct u)).mul (hf_meas.comp (hAct v)))
    have hg_int : Integrable g (orthoHaar n) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (1 + B * B) (.of_forall fun T ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |1 - f (orb u T) * f (orb v T)|
          ≤ |(1 : ℝ)| + |f (orb u T) * f (orb v T)| := abs_sub _ _
        _ = 1 + |f (orb u T)| * |f (orb v T)| := by rw [abs_one, abs_mul]
        _ ≤ 1 + B * B := add_le_add_right (mul_le_mul (hf_bd _) (hf_bd _) (abs_nonneg _) hB0) 1
    have h_int_eq : 1 - reynoldsOp n (outerSelf f) u v =
        ∫ T : Matrix.orthogonalGroup (Fin n) ℝ, g T ∂orthoHaar n := by
      have hff : Integrable (fun T ↦ f (orb u T) * f (orb v T)) (orthoHaar n) :=
        Integrable.of_bound
          ((hf_meas.comp (hAct u)).mul (hf_meas.comp (hAct v))).aestronglyMeasurable
          (B * B) (.of_forall fun T ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hf_bd _) (hf_bd _) (abs_nonneg _) hB0)
      rw [reynoldsOp_def, integral_sub (integrable_const (1 : ℝ)) hff]
      simp
      rfl
    let E : Fin m × Fin m → Set (Matrix.orthogonalGroup (Fin n) ℝ) := fun p ↦
      orbitCell n u (P p.1) ∩ orbitCell n v (P p.2)
    have hE_meas : ∀ p, MeasurableSet (E p) := fun p ↦
      (measurableSet_orbitCell u (hP.1 p.1)).inter (measurableSet_orbitCell v (hP.1 p.2))
    have hE_disj : Pairwise (Disjoint on E) := by
      intro p q hpq
      rw [Function.onFun, Set.disjoint_left]
      intro T hTp hTq
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        exact Set.disjoint_left.mp (pairwise_disjoint_orbitCell v hP.2.1 h2) hTp.2 hTq.2
      · exact Set.disjoint_left.mp (pairwise_disjoint_orbitCell u hP.2.1 h1) hTp.1 hTq.1
    have hE_univ : (⋃ p : Fin m × Fin m, E p) = Set.univ := by
      ext T
      simp only [E, orbitCell, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      rcases Set.mem_iUnion.mp (hP.2.2.symm ▸ Set.mem_univ (orb u T)) with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp (hP.2.2.symm ▸ Set.mem_univ (orb v T)) with ⟨j, hj⟩
      exact ⟨(i, j), hi, hj⟩
    rw [h_int_eq, ← setIntegral_univ, ← hE_univ,
      integral_iUnion_fintype hE_meas hE_disj (fun _ ↦ hg_int.integrableOn), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : Set.EqOn g (fun _ ↦ 1 - c i * c j) (E (i, j)) := fun T hT ↦ by
      dsimp only [g]
      rw [hc i _ hT.1, hc j _ hT.2]
    rw [setIntegral_congr_fun (hE_meas (i, j)) hcongr, setIntegral_const, smul_eq_mul,
      Measure.real, mul_comm]
  simp_rw [hTerm, partitionWeightMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun t _ ↦ by ring

private lemma exists_mem_partition {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (x : UnitSphere n) : ∃ i, x ∈ P i := by
  have hx : x ∈ ⋃ i, P i := by rw [hP.2.2]; exact Set.mem_univ x
  exact Set.mem_iUnion.mp hx

private noncomputable def cellIdx {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (x : UnitSphere n) : Fin m :=
  Classical.choose (exists_mem_partition hP x)

private lemma mem_cellIdx {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (x : UnitSphere n) : x ∈ P (cellIdx hP x) :=
  Classical.choose_spec (exists_mem_partition hP x)

private lemma cellIdx_eq_of_mem {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) {i : Fin m} {x : UnitSphere n} (hx : x ∈ P i) :
    cellIdx hP x = i := by
  by_contra hne
  exact Set.disjoint_left.mp (hP.2.1 hne) (mem_cellIdx hP x) hx

private noncomputable def partCutFn {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (b : Fin m → Bool) (x : UnitSphere n) : ℝ :=
  if b (cellIdx hP x) then 1 else -1

private lemma partCutFn_sign {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (b : Fin m → Bool) (x : UnitSphere n) :
    partCutFn hP b x = 1 ∨ partCutFn hP b x = -1 := by
  simp only [partCutFn]
  split_ifs <;> simp

private lemma respectsPartition_partCutFn {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (b : Fin m → Bool) :
    RespectsPartition P (partCutFn hP b) := by
  intro i x y hx hy
  simp only [partCutFn, cellIdx_eq_of_mem hP hx, cellIdx_eq_of_mem hP hy]

private lemma measurable_partCutFn {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (b : Fin m → Bool) :
    Measurable (partCutFn hP b) := by
  have heq : partCutFn hP b = fun x ↦
      ∑ i : Fin m, (P i).indicator (fun _ ↦ if b i then (1 : ℝ) else -1) x := by
    ext x
    rw [Finset.sum_eq_single (cellIdx hP x)]
    · simp [partCutFn, Set.indicator_of_mem (mem_cellIdx hP x)]
    · intro j _ hj
      simp [Set.indicator_of_notMem (fun hxj ↦ hj (cellIdx_eq_of_mem hP hxj).symm)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hP.1 i)

/-- Attainment of $\mathrm{SDP}_1(A_z)$ by a $\{-1, 1\}$-valued function respecting the partition
$P$. -/
theorem exists_respectsPartition_sum_eq_sdp_one {n m : ℕ} (hn : 2 ≤ n)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ) :
    ∃ f : UnitSphere n → ℝ,
      Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ RespectsPartition P f ∧
        ∑ t ∈ I.attach, z t.1 *
          (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2))) =
          sdp 1 (partitionWeightMatrix hn P I ht z) := by
  let A := partitionWeightMatrix hn P I ht z
  obtain ⟨g, hg⟩ := exists_eq_sdp le_rfl A
  let b : Fin m → Bool := fun i ↦ decide (0 ≤ WithLp.ofLp (g i : EuclideanSpace ℝ (Fin 1)) 0)
  have hcoord : ∀ i : Fin m,
      WithLp.ofLp (g i : EuclideanSpace ℝ (Fin 1)) 0 = if b i then (1 : ℝ) else -1 := by
    intro i
    have hsq : (WithLp.ofLp (g i : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := by
      have h := UnitSphere.inner_self_coe (g i)
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real, ← sq] at h
      exact h
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · simp [b, h1]
    · simp only [b, hm1, decide_eq_true_eq]
      norm_num
  refine ⟨partCutFn hP b, measurable_partCutFn hP b, partCutFn_sign hP b,
    respectsPartition_partCutFn hP b, ?_⟩
  rw [sum_mul_one_sub_reynoldsOp_outerSelf_eq hn hP (measurable_partCutFn hP b)
    (c := fun i ↦ if b i then (1 : ℝ) else -1)
    (fun i x hx ↦ by simp [partCutFn, cellIdx_eq_of_mem hP hx]) I ht z, ← hg]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪(g i : EuclideanSpace ℝ (Fin 1)), (g j : EuclideanSpace ℝ (Fin 1))⟫ =
      (if b i then (1 : ℝ) else -1) * (if b j then 1 else -1) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real,
      hcoord, mul_comm]
  rw [hinner, mul_comm]

/-- Lower bound achieving at least $\mathrm{SDP}_1(A_z)$ by a $\{-1, 1\}$-valued function
respecting $P$. -/
theorem exists_respectsPartition_sum_ge_sdp_one {n m : ℕ} (hn : 2 ≤ n)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ) :
    ∃ f : UnitSphere n → ℝ,
      Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ RespectsPartition P f ∧
        sdp 1 (partitionWeightMatrix hn P I ht z) ≤
          ∑ t ∈ I.attach, z t.1 *
            (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn)
              (stdSphereVec₁ hn (ht t.1 t.2))) := by
  obtain ⟨f, hf1, hf2, hf3, heq⟩ := exists_respectsPartition_sum_eq_sdp_one hn hP I ht z
  exact ⟨f, hf1, hf2, hf3, le_of_eq heq.symm⟩

/-- Lower bound on $\mathrm{SDP}_n(A_z)$ when the inner product varies by at most $\delta$ on
every pair of cells $P_i \times P_j$ and $z \ge 0$ on $I$. -/
theorem sdp_ge_of_inner_osc {n m : ℕ} (hn : 2 ≤ n)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P) (hP_ne : ∀ i, (P i).Nonempty)
    {δ : ℝ}
    (hosc : ∀ i j (x x' : UnitSphere n), x ∈ P i → x' ∈ P i →
      ∀ (y y' : UnitSphere n), y ∈ P j → y' ∈ P j →
        |⟪(x : EuclideanSpace ℝ (Fin n)), y⟫ - ⟪(x' : EuclideanSpace ℝ (Fin n)), y'⟫| ≤ δ)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ)
    (hz : ∀ t ∈ I, 0 ≤ z t) :
    ∑ t ∈ I, z t * ((1 - t) - δ) ≤ sdp n (partitionWeightMatrix hn P I ht z) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : Fin m → UnitSphere n := fun i ↦ (hP_ne i).some
  have hg : ∀ i, g i ∈ P i := fun i ↦ (hP_ne i).some_mem
  let cell (i j : Fin m) (t : ℝ) (htt : t ∈ Set.Icc (-1 : ℝ) 1) :
      Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
    orbitCell n (stdSphereVec₀ hn) (P i) ∩ orbitCell n (stdSphereVec₁ hn htt) (P j)
  have hcell_inner : ∀ i j (t : ℝ) (htt : t ∈ Set.Icc (-1 : ℝ) 1),
      (cell i j t htt).Nonempty →
      (1 - t) - δ ≤ 1 - ⟪(g i : E), (g j : E)⟫ := by
    intro i j t htt ⟨T, hTi, hTj⟩
    let U := Matrix.UnitaryGroup.toLinearIsometryEquiv T
    have hT_inner : ⟪((U.unitSphereEquiv (stdSphereVec₀ hn) : UnitSphere n) : E),
        ((U.unitSphereEquiv (stdSphereVec₁ hn htt) : UnitSphere n) : E)⟫ = t := by
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, U.inner_map_map,
        PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · change (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then t
          else if (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ then Real.sqrt (1 - t ^ 2) else 0) *
          (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) ⟨0, by omega⟩) = t
        simp
      · intro k _ hk
        have h0 : (WithLp.ofLp (stdSphereVec₀ hn : EuclideanSpace ℝ (Fin n))) k = 0 := by
          change EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) k = 0
          simp [hk]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiff := hosc i j (g i) (U.unitSphereEquiv (stdSphereVec₀ hn)) (hg i) hTi
      (g j) (U.unitSphereEquiv (stdSphereVec₁ hn htt)) (hg j) hTj
    rw [hT_inner, abs_le] at hdiff
    linarith [hdiff.2]
  have hsum_prob : ∀ (t : ℝ) (htt : t ∈ Set.Icc (-1 : ℝ) 1),
      ∑ i : Fin m, ∑ j : Fin m, (orthoHaar n (cell i j t htt)).toReal = 1 := by
    intro t htt
    let C : Fin m × Fin m → Set (Matrix.orthogonalGroup (Fin n) ℝ) := fun p ↦ cell p.1 p.2 t htt
    have hC_meas : ∀ p, MeasurableSet (C p) := fun p ↦
      (measurableSet_orbitCell _ (hP.1 p.1)).inter (measurableSet_orbitCell _ (hP.1 p.2))
    have hC_disj : Pairwise (Disjoint on C) := by
      intro p q hpq
      rw [Function.onFun, Set.disjoint_left]
      intro T hTp hTq
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        exact Set.disjoint_left.mp (pairwise_disjoint_orbitCell _ hP.2.1 h2) hTp.2 hTq.2
      · exact Set.disjoint_left.mp (pairwise_disjoint_orbitCell _ hP.2.1 h1) hTp.1 hTq.1
    have hC_univ : (⋃ p : Fin m × Fin m, C p) = Set.univ := by
      ext T
      simp only [C, cell, orbitCell, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      rcases Set.mem_iUnion.mp
        (hP.2.2.symm ▸ Set.mem_univ
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv (stdSphereVec₀ hn)))
        with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp
        (hP.2.2.symm ▸ Set.mem_univ
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv (stdSphereVec₁ hn htt)))
        with ⟨j, hj⟩
      exact ⟨(i, j), hi, hj⟩
    have hmeas_sum : (∑ p : Fin m × Fin m, orthoHaar n (C p)) = 1 := by
      rw [← measure_biUnion_finset (fun p _ q _ hpq ↦ hC_disj hpq) (fun p _ ↦ hC_meas p)]
      simp [hC_univ]
    calc (∑ i : Fin m, ∑ j : Fin m, (orthoHaar n (C (i, j))).toReal)
        = ∑ p : Fin m × Fin m, (orthoHaar n (C p)).toReal :=
          (Fintype.sum_prod_type (fun p ↦ (orthoHaar n (C p)).toReal)).symm
      _ = (∑ p : Fin m × Fin m, orthoHaar n (C p)).toReal :=
          (ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)).symm
      _ = 1 := by rw [hmeas_sum, ENNReal.toReal_one]
  calc ∑ t ∈ I, z t * ((1 - t) - δ)
      = ∑ t ∈ I.attach, z t.1 * ((1 - t.1) - δ) := (Finset.sum_attach I _).symm
    _ = ∑ t ∈ I.attach, z t.1 *
          ((∑ i : Fin m, ∑ j : Fin m, (orthoHaar n (cell i j t.1 (ht t.1 t.2))).toReal) *
            ((1 - t.1) - δ)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [hsum_prob t.1 (ht t.1 t.2), one_mul]
    _ ≤ ∑ t ∈ I.attach, z t.1 *
          (∑ i : Fin m, ∑ j : Fin m,
            (orthoHaar n (cell i j t.1 (ht t.1 t.2))).toReal * (1 - ⟪(g i : E), (g j : E)⟫)) := by
        refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hz t.1 t.2)
        simp_rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rcases (cell i j t.1 (ht t.1 t.2)).eq_empty_or_nonempty with hemp | hne
        · simp [hemp]
        · exact mul_le_mul_of_nonneg_left (hcell_inner i j t.1 (ht t.1 t.2) hne)
            ENNReal.toReal_nonneg
    _ = ∑ i : Fin m, ∑ j : Fin m,
          partitionWeightMatrix hn P I ht z i j * (1 - ⟪(g i : E), (g j : E)⟫) := by
        simp only [partitionWeightMatrix, Matrix.of_apply, cell, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ sdp n (partitionWeightMatrix hn P I ht z) :=
        le_sdp n (partitionWeightMatrix hn P I ht z) g

/-! ### 3. Lemma 2.1: Discretization with additive error $\eta$ -/

/-- **Lemma 2.1 (Eq. (5))**: For every $n \ge 2$ and $\eta > 0$, there is a finite
measurable partition $P$ of $S^{n-1}$ such that for every finite $I \subseteq [-1, 1]$ and
nonnegative $z \colon I \to \mathbb{R}$, there exists a measurable $f \colon S^{n-1} \to \{-1, 1\}$
respecting $P$ with
$$\sum_{t \in I} z(t) (1 - R(f \otimes f^*)(t))
  \ge \sum_{t \in I} z(t) (\alpha_n (1 - t) - \eta).$$ -/
theorem additive_error_partition {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (P : Fin m → Set (UnitSphere n)),
      IsSpherePartition P ∧
      ∀ (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ),
        (∀ t ∈ I, 0 ≤ z t) →
        ∃ f : UnitSphere n → ℝ,
          Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ RespectsPartition P f ∧
          ∑ t ∈ I, z t * (integralityRatio n * (1 - t) - η) ≤
            ∑ t ∈ I.attach, z t.1 *
              (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn)
                (stdSphereVec₁ hn (ht t.1 t.2))) := by
  have hα_pos : 0 < integralityRatio n :=
    lt_of_lt_of_le (lt_trans (by positivity) two_div_pi_lt_alphaGW)
      (alphaGW_le_integralityRatio hn)
  let δ : ℝ := (integralityRatio n)⁻¹ * η
  have hδ : 0 < δ := mul_pos (inv_pos.mpr hα_pos) hη
  have hαδ : integralityRatio n * δ = η := mul_inv_cancel_left₀ hα_pos.ne' η
  obtain ⟨m, P, hP, hP_ne, hosc⟩ := exists_spherePartition_inner_osc (by omega : 1 ≤ n) hδ
  refine ⟨m, P, hP, fun I ht z hz ↦ ?_⟩
  obtain ⟨f, hf1, hf2, hf3, hge1⟩ := exists_respectsPartition_sum_ge_sdp_one hn hP I ht z
  refine ⟨f, hf1, hf2, hf3, ?_⟩
  have hgen := sdp_ge_of_inner_osc hn hP hP_ne hosc I ht z hz
  have hmul := integralityRatio_mul_sdp_le_sdp_one (by omega : 1 ≤ n)
    (partitionWeightMatrix_nonneg hn P I ht hz)
  calc ∑ t ∈ I, z t * (integralityRatio n * (1 - t) - η)
      = integralityRatio n * ∑ t ∈ I, z t * ((1 - t) - δ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← hαδ]
        ring
    _ ≤ integralityRatio n * sdp n (partitionWeightMatrix hn P I ht z) :=
        mul_le_mul_of_nonneg_left hgen hα_pos.le
    _ ≤ sdp 1 (partitionWeightMatrix hn P I ht z) := hmul
    _ ≤ ∑ t ∈ I.attach, z t.1 *
          (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2))) :=
        hge1

/-! ### 4. Lemma 2.2: Weak lower bound on $[-1, 1 - \delta]$ -/

/-- Feasibility of $(K, \alpha)$ in the restricted factor-revealing problem where the inequality
$1 - K(t) \ge \alpha(1 - t)$ is required on $[-1, 1 - \delta]$. -/
def IsWeakMainFeasible (n : ℕ) (δ : ℝ) (K : UnitSphere n → UnitSphere n → ℝ) (α : ℝ) : Prop :=
  K ∈ sphereCutPolytope n ∧ IsOrthoInvariant n K ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) (1 - δ), α * (1 - t) ≤ 1 - kernelProfile n K t

private lemma exists_convex_combo_on_finset {n m : ℕ} (hn : 2 ≤ n)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P) {η : ℝ}
    (hpart : ∀ (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ),
      (∀ t ∈ I, 0 ≤ z t) →
      ∃ f : UnitSphere n → ℝ,
        Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ RespectsPartition P f ∧
        ∑ t ∈ I, z t * (integralityRatio n * (1 - t) - η) ≤
          ∑ t ∈ I.attach, z t.1 *
            (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2))))
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ w : (Fin m → Bool) → ℝ,
      (∀ b, 0 ≤ w b) ∧ (∑ b : Fin m → Bool, w b = 1) ∧
      ∀ (t : I), integralityRatio n * (1 - t.1) - η ≤
        ∑ b : Fin m → Bool, w b *
          (1 - reynoldsOp n (outerSelf (partCutFn hP b)) (stdSphereVec₀ hn)
            (stdSphereVec₁ hn (ht t.1 t.2))) := by
  classical
  let V := Fin m → Bool
  let val (b : V) (t : I) : ℝ :=
    1 - reynoldsOp n (outerSelf (partCutFn hP b)) (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2))
  let rhs (t : I) : ℝ := integralityRatio n * (1 - t.1) - η
  let A : Matrix (V ⊕ I) (I ⊕ Unit) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl b, Sum.inl t => val b t
      | Sum.inl _, Sum.inr () => 1
      | Sum.inr t₀, Sum.inl t => if t = t₀ then -1 else 0
      | Sum.inr _, Sum.inr () => 0
  let c_vec : I ⊕ Unit → ℝ := Sum.elim rhs (fun _ ↦ 1)
  have hne : ∃ x : I ⊕ Unit → ℝ, A *ᵥ x ≤ 0 := by
    refine ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ -1), fun r ↦ ?_⟩
    cases r with
    | inl b => simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr t₀ => simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hprimal : ∀ x : I ⊕ Unit → ℝ, A *ᵥ x ≤ 0 → c_vec ⬝ᵥ x ≤ 0 := by
    intro x hx
    let zI : I → ℝ := fun t ↦ x (Sum.inl t)
    let ρ : ℝ := x (Sum.inr ())
    have hz_nonneg : ∀ t : I, 0 ≤ zI t := by
      intro t₀
      have hrow := hx (Sum.inr t₀)
      simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.of_apply, Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, Left.neg_nonpos_iff] at hrow
      exact hrow
    let z : ℝ → ℝ := fun r ↦ if hr : r ∈ I then zI ⟨r, hr⟩ else 0
    have hz_ext : ∀ r ∈ I, 0 ≤ z r := fun r hr ↦ by simp [z, hr, hz_nonneg ⟨r, hr⟩]
    obtain ⟨f, _, hf_sign, hf_resp, hf_ge⟩ := hpart I ht z hz_ext
    let b : V := fun i ↦ if h : (P i).Nonempty then decide (f h.some = 1) else true
    have hf_eq : partCutFn hP b = f := by
      ext u
      let i := cellIdx hP u
      have hi : u ∈ P i := mem_cellIdx hP u
      have hne_i : (P i).Nonempty := ⟨u, hi⟩
      have hfu : f u = f hne_i.some := hf_resp i u hne_i.some hi hne_i.some_mem
      have hbi : b i = decide (f hne_i.some = 1) := dite_eq_left hne_i
      simp only [partCutFn, i, hbi]
      rcases hf_sign hne_i.some with h1 | hm1
      · simp [hfu, h1]
      · simp only [hfu, hm1]
        norm_num
    have hsum_val : (∑ t : I, zI t * val b t) + ρ ≤ 0 := by
      have hrow := hx (Sum.inl b)
      simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.of_apply, Pi.zero_apply] at hrow
      simpa [zI, ρ, mul_comm] using hrow
    have hsum_rhs : ∑ t : I, zI t * rhs t ≤ ∑ t : I, zI t * val b t := by
      have h1 : (∑ t : I, zI t * rhs t) = ∑ r ∈ I, z r * (integralityRatio n * (1 - r) - η) := by
        rw [← Finset.sum_attach I]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [z, t.2, rhs]
      have h2 : (∑ t : I, zI t * val b t) =
          ∑ t ∈ I.attach, z t.1 *
            (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn)
              (stdSphereVec₁ hn (ht t.1 t.2))) := by
        refine Finset.sum_congr rfl fun t _ ↦ by simp [z, t.2, val, hf_eq]
      rw [h1, h2]
      exact hf_ge
    simp only [c_vec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, one_mul]
    have hcomm : (∑ t : I, rhs t * zI t) = ∑ t : I, zI t * rhs t :=
      Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    rw [hcomm]
    linarith
  obtain ⟨u, hu_nonneg, hu_eq, _⟩ := (Matrix.farkas_affine hne c_vec 0).mp hprimal
  let w : V → ℝ := fun b ↦ u (Sum.inl b)
  refine ⟨w, fun b ↦ hu_nonneg (Sum.inl b), ?_, fun t ↦ ?_⟩
  · have hunit := congrFun hu_eq (Sum.inr ())
    simp only [A, c_vec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inr] at hunit
    simpa [w] using hunit
  · have ht_eq := congrFun hu_eq (Sum.inl t)
    simp only [A, c_vec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, ite_mul, neg_mul, one_mul, zero_mul] at ht_eq
    rw [Finset.sum_ite_eq Finset.univ t (fun x ↦ -u (Sum.inr x)),
      ite_eq_left (Finset.mem_univ t)] at ht_eq
    have hs_nonneg : 0 ≤ u (Sum.inr t) := hu_nonneg (Sum.inr t)
    have hcomm : (∑ b : V, val b t * u (Sum.inl b)) = ∑ b : V, w b * val b t :=
      Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    dsimp [rhs, val] at ht_eq hcomm
    linarith

private lemma continuous_stdSphereVec₁ {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun p : Set.Icc (-1 : ℝ) 1 ↦ stdSphereVec₁ hn p.2) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0
    simpa using continuous_subtype_val
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1
      simp only [hi0, ↓reduceIte]
      exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.pow 2))
    · simp [hi0, hi1, continuous_const]

private lemma kernelProfile_of_mem {n : ℕ} (hn : 2 ≤ n) (K : UnitSphere n → UnitSphere n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    kernelProfile n K t = K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) :=
  dite_eq_left ⟨hn, ht⟩

/-- **Lemma 2.2 (Eq. (8))**: For every $n \ge 2$, $\delta \in (0, 1]$, and
$\varepsilon > 0$, there exists a kernel $K$ feasible for the restricted factor-revealing problem on
$[-1, 1 - \delta]$ with value $\alpha_n (1 - \varepsilon)$. -/
theorem weaker_main_ge_integralityRatio {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : UnitSphere n → UnitSphere n → ℝ,
      IsWeakMainFeasible n δ K (integralityRatio n * (1 - ε)) := by
  have hα_pos : 0 < integralityRatio n :=
    lt_of_lt_of_le (lt_trans (by positivity) two_div_pi_lt_alphaGW)
      (alphaGW_le_integralityRatio hn)
  have h1mδ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  let η : ℝ := integralityRatio n * ε * δ
  have hη : 0 < η := mul_pos (mul_pos hα_pos hε) hδ0
  obtain ⟨m, P, hP, hpart⟩ := additive_error_partition hn hη
  let V := Fin m → Bool
  let Q_Icc : Set ℝ := Set.Icc (-1 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)
  have hQ_ne : Nonempty Q_Icc := ⟨⟨0, by norm_num, ⟨0, Rat.cast_zero⟩⟩⟩
  have hQ_cnt : Countable Q_Icc :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right).to_subtype
  obtain ⟨q_seq, hq_surj⟩ := exists_surjective_nat Q_Icc
  let I_seq : ℕ → Finset ℝ := fun k ↦ (Finset.range (k + 1)).image (fun i ↦ (q_seq i : ℝ))
  have hI_sub : ∀ k, ∀ t ∈ I_seq k, t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k t htI
    rcases Finset.mem_image.mp htI with ⟨i, _, rfl⟩
    exact (q_seq i).2.1
  have hI_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → I_seq k₁ ⊆ I_seq k₂ := by
    intro k₁ k₂ hk
    exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hk 1))
  have hw_seq_ex : ∀ k : ℕ, ∃ w : V → ℝ,
      (∀ b, 0 ≤ w b) ∧ (∑ b : V, w b = 1) ∧
      ∀ (t : I_seq k), integralityRatio n * (1 - t.1) - η ≤
        ∑ b : V, w b *
          (1 - reynoldsOp n (outerSelf (partCutFn hP b)) (stdSphereVec₀ hn)
            (stdSphereVec₁ hn (hI_sub k t.1 t.2))) :=
    fun k ↦ exists_convex_combo_on_finset hn hP hpart (I_seq k) (hI_sub k)
  choose w_seq hw_nonneg hw_sum hw_ineq using hw_seq_ex
  let box : Set (V → ℝ) := Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hw_mem_box : ∀ k, w_seq k ∈ box := by
    intro k b _
    refine ⟨hw_nonneg k b, ?_⟩
    calc w_seq k b ≤ ∑ b' : V, w_seq k b' :=
          Finset.single_le_sum (fun b' _ ↦ hw_nonneg k b') (Finset.mem_univ b)
      _ = 1 := hw_sum k
  obtain ⟨w, hw_box, φ, hφ_mono, hw_lim⟩ := hbox_compact.isSeqCompact hw_mem_box
  have hw_lim_nonneg : ∀ b : V, 0 ≤ w b := fun b ↦ (hw_box b (Set.mem_univ b)).1
  have hw_lim_sum : ∑ b : V, w b = 1 := by
    have hcont : Continuous (fun w' : V → ℝ ↦ ∑ b : V, w' b) :=
      continuous_finsetSum Finset.univ fun b _ ↦ continuous_apply b
    have htend : Filter.Tendsto (fun k ↦ ∑ b : V, w_seq (φ k) b) Filter.atTop
        (nhds (∑ b : V, w b)) :=
      (hcont.tendsto w).comp hw_lim
    simp_rw [hw_sum] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  let K_b (b : V) : UnitSphere n → UnitSphere n → ℝ :=
    reynoldsOp n (outerSelf (partCutFn hP b))
  have hKb_cont : ∀ b : V, Continuous (Function.uncurry (K_b b)) := fun b ↦
    continuous_reynoldsOp_outerSelf (by omega : 1 ≤ n) (measurable_partCutFn hP b)
      (fun x ↦ by rcases partCutFn_sign hP b x with h | h <;> simp [h])
  have hQ_ineq : ∀ (r : ℝ) (hrQ : r ∈ Q_Icc),
      integralityRatio n * (1 - r) - η ≤
        ∑ b : V, w b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn hrQ.1)) := by
    intro r hrQ
    obtain ⟨k₀, hk₀⟩ := hq_surj ⟨r, hrQ⟩
    have hr_mem : r ∈ I_seq k₀ :=
      Finset.mem_image.mpr ⟨k₀, Finset.self_mem_range_succ k₀, congrArg Subtype.val hk₀⟩
    have hcont : Continuous (fun w' : V → ℝ ↦
        ∑ b : V, w' b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn hrQ.1))) :=
      continuous_finsetSum Finset.univ fun b _ ↦ (continuous_apply b).mul continuous_const
    have htend : Filter.Tendsto
        (fun k ↦ ∑ b : V, w_seq (φ k) b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn hrQ.1)))
        Filter.atTop
        (nhds (∑ b : V, w b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn hrQ.1)))) :=
      (hcont.tendsto w).comp hw_lim
    refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
    have hk_le : k₀ ≤ φ k := hk.trans (hφ_mono.id_le k)
    exact hw_ineq (φ k) ⟨r, hI_mono hk_le hr_mem⟩
  have hIcc_ineq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1),
      integralityRatio n * (1 - t) - η ≤
        ∑ b : V, w b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn ht)) := by
    let lhsF : Set.Icc (-1 : ℝ) 1 → ℝ := fun p ↦ integralityRatio n * (1 - p.1) - η
    let rhsF : Set.Icc (-1 : ℝ) 1 → ℝ := fun p ↦
      ∑ b : V, w b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn p.2))
    have hlhs_cont : Continuous lhsF :=
      (continuous_const.mul (continuous_const.sub continuous_subtype_val)).sub continuous_const
    have hrhs_cont : Continuous rhsF :=
      continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul
        (continuous_const.sub
          ((hKb_cont b).comp (continuous_const.prodMk (continuous_stdSphereVec₁ hn))))
    let S_sub : Set (Set.Icc (-1 : ℝ) 1) := { p | p.1 ∈ Q_Icc }
    have hS_dense : Dense S_sub := by
      rw [Metric.dense_iff]
      intro p r hr
      by_cases hp : p.1 = -1
      · refine ⟨⟨-1, ⟨le_rfl, by norm_num⟩⟩, ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, hp, dist_self]
          exact hr
        · exact ⟨⟨le_rfl, by norm_num⟩, ⟨-1, by simp⟩⟩
      · have hgt : -1 < p.1 := lt_of_le_of_ne p.2.1 (Ne.symm hp)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hgt (sub_lt_self p.1 hr))
        have hq_Icc : (q : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1), le_trans hq2.le p.2.2⟩
        refine ⟨⟨(q : ℝ), hq_Icc⟩, ?_, ⟨hq_Icc, ⟨q, rfl⟩⟩⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (-1 : ℝ) (p.1 - r)], by linarith⟩
    have hclosed : IsClosed { p : Set.Icc (-1 : ℝ) 1 | lhsF p ≤ rhsF p } :=
      isClosed_le hlhs_cont hrhs_cont
    have hsub_cl : S_sub ⊆ { p : Set.Icc (-1 : ℝ) 1 | lhsF p ≤ rhsF p } :=
      fun q hq ↦ hQ_ineq q.1 hq
    have hall : Set.univ ⊆ { p : Set.Icc (-1 : ℝ) 1 | lhsF p ≤ rhsF p } := by
      rw [← hclosed.closure_eq, ← hS_dense.closure_eq]
      exact closure_mono hsub_cl
    intro t ht
    exact hall (Set.mem_univ ⟨t, ht⟩)
  let K : UnitSphere n → UnitSphere n → ℝ := ∑ b : V, w b • K_b b
  refine ⟨K, ?_, ?_, ?_⟩
  · refine (convex_sphereCutPolytope n).sum_mem (fun b _ ↦ hw_lim_nonneg b) hw_lim_sum fun b _ ↦ ?_
    exact mem_sphereCutPolytope_reynoldsOp_outerSelf (by omega : 1 ≤ n) (measurable_partCutFn hP b)
      (partCutFn_sign hP b)
  · intro U x y
    simp only [K, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hUx : U • x = U.unitSphereEquiv x := Subtype.ext rfl
    have hUy : U • y = U.unitSphereEquiv y := Subtype.ext rfl
    dsimp only [K_b]
    rw [hUx, hUy, reynoldsOp_ortho_invariant]
  · intro t htδ
    have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨htδ.1, by linarith [htδ.2, h1mδ_nonneg, hδ0]⟩
    have hprof : kernelProfile n K t =
        ∑ b : V, w b * K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) := by
      rw [kernelProfile_of_mem hn K ht]
      simp [K, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1_sub : 1 - kernelProfile n K t =
        ∑ b : V, w b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn ht)) := by
      calc 1 - kernelProfile n K t
          = (∑ b : V, w b) * 1 -
              ∑ b : V, w b * K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) := by
            rw [hw_lim_sum, one_mul, hprof]
        _ = ∑ b : V, w b * (1 - K_b b (stdSphereVec₀ hn) (stdSphereVec₁ hn ht)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hη_le : η ≤ integralityRatio n * ε * (1 - t) :=
      mul_le_mul_of_nonneg_left (by linarith [htδ.2]) (mul_nonneg hα_pos.le hε.le)
    calc (integralityRatio n * (1 - ε)) * (1 - t)
        = integralityRatio n * (1 - t) - integralityRatio n * ε * (1 - t) := by ring
      _ ≤ integralityRatio n * (1 - t) - η := by linarith
      _ ≤ 1 - kernelProfile n K t := h1_sub ▸ hIcc_ineq t ht

/-- For every $n \ge 2$ and $\delta \in (0, 1]$, the supremum of feasible values in the restricted
factor-revealing problem on $[-1, 1 - \delta]$ is at least $\alpha_n$. -/
theorem integralityRatio_le_sSup_isWeakMainFeasible {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    integralityRatio n ≤ sSup { α : ℝ | ∃ K, IsWeakMainFeasible n δ K α } := by
  have hα_pos : 0 < integralityRatio n :=
    lt_of_lt_of_le (lt_trans (by positivity) two_div_pi_lt_alphaGW)
      (alphaGW_le_integralityRatio hn)
  have hBdd : BddAbove { α : ℝ | ∃ K, IsWeakMainFeasible n δ K α } := by
    refine ⟨1, fun α ⟨K, hK_cut, _, hK_ineq⟩ ↦ ?_⟩
    have h1 := hK_ineq (-1) ⟨le_rfl, by linarith⟩
    have habs := abs_le_one_of_mem_sphereCutPolytope hK_cut
      (stdSphereVec₀ hn) (stdSphereVec₁ hn ⟨le_rfl, by norm_num⟩)
    rw [kernelProfile_of_mem hn K ⟨le_rfl, by norm_num⟩] at h1
    linarith [(abs_le.mp habs).1]
  refine le_of_forall_lt fun y hy ↦ ?_
  let ε : ℝ := (integralityRatio n - y) / (2 * integralityRatio n)
  obtain ⟨K, hK⟩ := weaker_main_ge_integralityRatio hn hδ0 hδ1
    (div_pos (sub_pos.mpr hy) (by positivity) : 0 < ε)
  have hmul : integralityRatio n * ε = (integralityRatio n - y) / 2 := by dsimp [ε]; field_simp
  exact lt_of_lt_of_le (by linarith) (le_csSup hBdd ⟨K, hK⟩)
end Papers.arxiv_1808_02346

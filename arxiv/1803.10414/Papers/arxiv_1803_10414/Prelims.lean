module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng,
   "Two kinds of generalized connectivity of dual cubes", arXiv:1803.10414,
   https://arxiv.org/abs/1803.10414v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DualCube.Basic
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity

import PaperLib.Combinatorics.SimpleGraph.DualCube.FaultTolerance
import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Basic
import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Orbits
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

/-!
# Preliminary Lemmas and Subgraph-Gluing Toolkit for Dual Cubes

Formalizes the preliminary bridges, subgraph-gluing toolkit, and class-swap symmetry for
*Two kinds of generalized connectivity of dual cubes* (`arXiv:1803.10414v1`) inside
`Papers.arxiv_1803_10414`:

1. **Preliminary bridges & Fan Lemma**: `lem1_outside_ne`, `lem1_unique_crossEdge`,
   `lem2_vertexConnectivity_hypercubeGraph`, `lem3_generalizedConnectivity_hypercubeGraph_four`,
   `lem4_generalizedConnectivity_sub_one_of_regular`,
   `lem5_generalizedConnectivity_le_degree_sub_one`, `lem6_fan`, `exists_fan_mem`,
   `exists_fan_mem_indexed`, `lem8_connected_induce_biUnion_dualCubeCluster`,
   `lem9_hypercube_commonNeighbors`, `lem10_angjeli_cheng_liptak`.
2. **Connected-subgraph Steiner gluing & class-swap symmetry**: `clusterBlock`,
   `clusterBlock_dualCubeCluster_sdiff_connected`, `subgraph_connected_sup`,
   `exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs`,
   `disjoint_edgeSet_of_inter_verts_subsingleton`, `disjoint_edgeSet_of_disjoint_verts`,
   `walk_toSubgraph_edgeSet_disjoint_of_internallyDisjoint`,
   `exists_steinerFamily_iff_dualCubeClassSwap`, `localGeneralizedConnectivity_dualCubeClassSwap`,
   `dualCubeClusterOf` / `dualCubeClusterOutsideMatch` APIs, and `add_two_le_two_pow_sub_one`.

## Source correspondence

Corresponds to Sections 2, 3, and 4 preliminary lemmas of
`dualcubes.tex` (`arXiv:1803.10414v1`):
– and –.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1803_10414

open SimpleGraph

/-! ### 1. Preliminary Bridges and the Fan Lemma -/

section Prelims

private lemma walk_eqRec_support {V : Type*} {G : SimpleGraph V} {x y y' : V} (h : y = y')
    (p : G.Walk x y) : (h ▸ p).support = p.support := by
  subst h; rfl

private lemma walk_eqRec_isPath {V : Type*} {G : SimpleGraph V} {x y y' : V} (h : y = y')
    {p : G.Walk x y} (hp : p.IsPath) : (h ▸ p).IsPath := by
  subst h; exact hp

/-- Outside neighbors of distinct vertices in the same dual-cube cluster are distinct and lie
in distinct clusters. -/
theorem lem1_outside_ne {n : ℕ} {cls : Bool} {tag : Fin (n - 1) → Bool} {u v : DualCubeVertex n}
    (hu : u ∈ dualCubeCluster n cls tag) (hv : v ∈ dualCubeCluster n cls tag) (huv : u ≠ v) :
    dualCubeOutside u ≠ dualCubeOutside v ∧
      dualCubeTag (dualCubeOutside u) ≠ dualCubeTag (dualCubeOutside v) :=
  ⟨(dualCubeOutside_injective n).ne huv, dualCubeOutside_tag_ne_of_ne hu hv huv⟩

/-- Between any class-0 cluster and any class-1 cluster there is a unique cross edge. -/
theorem lem1_unique_crossEdge (n : ℕ) (tag₀ tag₁ : Fin (n - 1) → Bool) :
    ∃! p : DualCubeVertex n × DualCubeVertex n,
      p.1 ∈ dualCubeCluster n false tag₀ ∧ p.2 ∈ dualCubeCluster n true tag₁ ∧
        (dualCubeGraph n).Adj p.1 p.2 :=
  existsUnique_crossEdge_dualCubeCluster n tag₀ tag₁

/-- The vertex connectivity of $Q_n$ is $n$. -/
theorem lem2_vertexConnectivity_hypercubeGraph (n : ℕ) :
    (hypercubeGraph n).vertexConnectivity = n :=
  vertexConnectivity_hypercubeGraph n

/-- The generalized 4-connectivity of $Q_n$ is $n - 1$ for $n \ge 2$. -/
theorem lem3_generalizedConnectivity_hypercubeGraph_four {n : ℕ} (hn : 2 ≤ n) :
    (hypercubeGraph n).generalizedConnectivity 4 = n - 1 :=
  generalizedConnectivity_hypercubeGraph_four hn

/-- Downward monotonicity of generalized connectivity for $r$-regular graphs (`k ≥ 4`). -/
theorem lem4_generalizedConnectivity_sub_one_of_regular {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r k : ℕ} (hreg : G.IsRegularOfDegree r)
    (hk4 : 4 ≤ k) (hkV : k ≤ Nat.card V) (hκ : G.generalizedConnectivity k = r - 1) :
    G.generalizedConnectivity (k - 1) = r - 1 :=
  generalizedConnectivity_sub_one_eq_of_isRegularOfDegree hreg hk4 hkV hκ

/-- Adjacent vertices of degree $d$ bound $\kappa_k(G) \le d - 1$ for $3 \le k \le |V(G)|$. -/
theorem lem5_generalizedConnectivity_le_degree_sub_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hadj : G.Adj u v) {d : ℕ} (hu : G.degree u = d) (hv : G.degree v = d) {k : ℕ}
    (hk3 : 3 ≤ k) (hkV : k ≤ Nat.card V) :
    G.generalizedConnectivity k ≤ d - 1 :=
  generalizedConnectivity_le_degree_sub_one hadj hu hv hk3 hkV

/-- **Fan Lemma**: in a finite $k$-vertex-connected graph, for any vertex $x$ and set
$Y \subseteq V \setminus \{x\}$ with $|Y| \ge k$, there exist $k$ internally disjoint paths
from $x$ to distinct vertices of $Y$ whose internal vertices avoid $Y$. -/
theorem lem6_fan {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (x : V) (Y : Finset V) (hx : x ∉ Y) (hkY : k ≤ Y.card) :
    ∃ (y : Fin k → V) (P : ∀ i, G.Walk x (y i)),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ y i → v ∉ Y) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x :=
  hG.exists_fan hx hkY

/-- Fan Lemma allowing `x ∈ Y`: when `x ∈ Y`, one path is the trivial walk at `x` and all
other `k - 1` paths run to distinct vertices of `Y \ {x}`. -/
theorem exists_fan_mem {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (x : V) (Y : Finset V) (hkY : k ≤ Y.card) :
    ∃ (y : Fin k → V) (P : ∀ i, G.Walk x (y i)),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ x → v ≠ y i → v ∉ Y) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
  classical
  by_cases hxY : x ∈ Y
  · cases k with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m =>
      have hm_conn : G.IsVertexConnected m := hG.anti (by exact_mod_cast Nat.le_succ m)
      have hm_card : m ≤ (Y.erase x).card := by
        rw [Finset.card_erase_of_mem hxY]; omega
      obtain ⟨y', P', hy'inj, hy'mem, hP'path, hP'avoid, hP'disj⟩ :=
        lem6_fan hm_conn x (Y.erase x) (Finset.notMem_erase x Y) hm_card
      let y : Fin (m + 1) → V
        | ⟨0, _⟩ => x
        | ⟨t + 1, ht⟩ => y' ⟨t, Nat.lt_of_succ_lt_succ ht⟩
      let P : ∀ i, G.Walk x (y i)
        | ⟨0, _⟩ => Walk.nil
        | ⟨t + 1, ht⟩ => P' ⟨t, Nat.lt_of_succ_lt_succ ht⟩
      refine ⟨y, P, ?_, ?_, ?_, ?_, ?_⟩
      · intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            have hne : x ≠ y' ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := fun heq' ↦
              Finset.notMem_erase x Y (heq' ▸ hy'mem ⟨j', Nat.lt_of_succ_lt_succ hj⟩)
            exact absurd heq hne
        | succ i' =>
          cases j with
          | zero =>
            have hne : x ≠ y' ⟨i', Nat.lt_of_succ_lt_succ hi⟩ := fun heq' ↦
              Finset.notMem_erase x Y (heq' ▸ hy'mem ⟨i', Nat.lt_of_succ_lt_succ hi⟩)
            exact absurd heq.symm hne
          | succ j' =>
            have h := hy'inj heq
            exact Fin.ext (congrArg (fun a : Fin m ↦ a.1 + 1) h)
      · rintro ⟨i, hi⟩
        cases i with
        | zero => exact hxY
        | succ i' => exact Finset.mem_of_mem_erase (hy'mem ⟨i', Nat.lt_of_succ_lt_succ hi⟩)
      · rintro ⟨i, hi⟩
        cases i with
        | zero => exact Walk.IsPath.nil
        | succ i' => exact hP'path ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero =>
          intro v hv hvx _ _
          simp only [P, Walk.support_nil, List.mem_singleton] at hv
          exact hvx hv
        | succ i' =>
          intro v hv hvx hvy hvY
          exact hP'avoid ⟨i', Nat.lt_of_succ_lt_succ hi⟩ v hv hvy
            (Finset.mem_erase.2 ⟨hvx, hvY⟩)
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
        cases i with
        | zero =>
          simp only [P, Walk.support_nil, List.mem_singleton] at hvi
          exact hvi
        | succ i' =>
          cases j with
          | zero =>
            simp only [P, Walk.support_nil, List.mem_singleton] at hvj
            exact hvj
          | succ j' =>
            have hne : (⟨i', Nat.lt_of_succ_lt_succ hi⟩ : Fin m) ≠
                ⟨j', Nat.lt_of_succ_lt_succ hj⟩ :=
              fun h ↦ hij (Fin.ext (congrArg (fun a : Fin m ↦ a.1 + 1) h))
            exact hP'disj hne v hvi hvj
  · obtain ⟨y, P, hyinj, hymem, hPpath, hPavoid, hPdisj⟩ := lem6_fan hG x Y hxY hkY
    exact ⟨y, P, hyinj, hymem, hPpath, fun i v hv _ hvy ↦ hPavoid i v hv hvy, hPdisj⟩

/-- Indexed Fan Lemma allowing `x ∈ range y`: given an injective family `y : Fin k → V` in a
`k`-vertex-connected finite graph, returns paths `Q i` from `x` to `y i` sharing only `x`. -/
theorem exists_fan_mem_indexed {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (x : V) {y : Fin k → V} (hy_inj : Function.Injective y) :
    ∃ Q : ∀ i : Fin k, G.Walk x (y i),
      (∀ i, (Q i).IsPath) ∧
      Pairwise fun i j ↦ ∀ v ∈ (Q i).support, v ∈ (Q j).support → v = x := by
  classical
  let Y : Finset V := Finset.univ.image y
  have hYcard : k ≤ Y.card := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
  obtain ⟨y', Q', hy'inj, hy'mem, hQ'path, -, hQ'disj⟩ := exists_fan_mem hG x Y hYcard
  have hsub : Finset.univ.image y' ⊆ Y := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact hy'mem j
  have heqY : Finset.univ.image y' = Y := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hy'inj, Finset.card_image_of_injective _ hy_inj]
  have hbij : ∀ i : Fin k, ∃! j : Fin k, y' j = y i := by
    intro i
    have hmem : y i ∈ Finset.univ.image y' :=
      heqY ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
    exact ⟨j, hj, fun j' hj' ↦ hy'inj (hj'.trans hj.symm)⟩
  let σ : Fin k → Fin k := fun i ↦ (hbij i).choose
  have hσ_eq (i : Fin k) : y' (σ i) = y i := (hbij i).choose_spec.1
  have hσ_inj : Function.Injective σ := fun i j heq ↦
    hy_inj ((hσ_eq i).symm.trans (congrArg y' heq |>.trans (hσ_eq j)))
  let Q : ∀ i : Fin k, G.Walk x (y i) := fun i ↦ (hσ_eq i) ▸ Q' (σ i)
  refine ⟨Q, fun i ↦ walk_eqRec_isPath (hσ_eq i) (hQ'path (σ i)), fun i j hij v hvi hvj ↦ ?_⟩
  rw [walk_eqRec_support] at hvi hvj
  exact hQ'disj (hσ_inj.ne hij) v hvi hvj

/-- Subgraph cluster connectivity: any nonempty union of class-0 clusters and class-1 clusters
induces a connected subgraph of `dualCubeGraph n`. -/
theorem lem8_connected_induce_biUnion_dualCubeCluster {n : ℕ}
    {I₀ I₁ : Set (Fin (n - 1) → Bool)} (hI₀ : I₀.Nonempty) (hI₁ : I₁.Nonempty) :
    ((dualCubeGraph n).induce
      ((⋃ i ∈ I₀, dualCubeCluster n false i) ∪
        (⋃ j ∈ I₁, dualCubeCluster n true j))).Connected :=
  connected_induce_biUnion_dualCubeCluster hI₀ hI₁

/-- Distinct vertices of $Q_n$ with a common neighbor share exactly two neighbors. -/
theorem lem9_hypercube_commonNeighbors {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y)
    (hne : ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).Nonempty) :
    ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).ncard = 2 :=
  hypercubeGraph_commonNeighbors_ncard_eq_two hxy hne

/-- Angjeli--Cheng--Liptak linear fault-tolerance theorem and sharpness witness for $D_n$. -/
theorem lem10_angjeli_cheng_liptak {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (∀ T : Set (DualCubeVertex n), T.ncard ≤ k * n - k * (k + 1) / 2 →
      ((dualCubeGraph n).induce Tᶜ).Connected ∨
        ∃ C : ((dualCubeGraph n).induce Tᶜ).ConnectedComponent,
          ({v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v ≠ C}).ncard ≤ k - 1 ∧
          k ≤ ({v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v = C}).ncard) ∧
    (∃ T : Set (DualCubeVertex n), T.ncard = k * n - k * (k + 1) / 2 + 1 ∧
      ∃ C : ((dualCubeGraph n).induce Tᶜ).ConnectedComponent,
        ({v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v = C}).ncard = k) := by
  refine ⟨fun _ hT ↦ dualCubeGraph_angjeli_cheng_liptak hn hk1 hkn hT, ?_⟩
  obtain ⟨I', -, hI'⟩ := (Finset.univ : Finset (Fin (n - 1))).exists_subset_card_eq
    (by rw [Finset.card_univ, Fintype.card_fin]; omega :
      k - 1 ≤ (Finset.univ : Finset (Fin (n - 1))).card)
  obtain ⟨-, hT, C, hC, -⟩ := exists_card_dualCubeGraph_component_eq (by omega : 2 ≤ n) hk1 hkn
    (fun _ ↦ false) (fun _ ↦ false) hI'
  exact ⟨_, hT, C, hC⟩

end Prelims

/-! ### 2. Connected-Subgraph Steiner Assembly and Symmetry Helpers -/

section SubgraphGluing

/-- Exponential growth bound `n + 2 ≤ 2 ^ (n - 1)` for `4 ≤ n`. -/
theorem add_two_le_two_pow_sub_one {n : ℕ} (hn : 4 ≤ n) : n + 2 ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 4 - 1) = 2 * 2 ^ (k + 4 - 1) := by
      have hexp : k + 1 + 4 - 1 = (k + 4 - 1) + 1 := by omega
      rw [hexp, pow_succ']
    omega

/-- Induced subgraph of `dualCubeGraph n` on a vertex subset `K`. -/
abbrev clusterBlock (n : ℕ) (K : Set (DualCubeVertex n)) :
    (dualCubeGraph n).Subgraph :=
  (⊤ : (dualCubeGraph n).Subgraph).induce K

theorem clusterBlock_verts (n : ℕ) (K : Set (DualCubeVertex n)) :
    (clusterBlock n K).verts = K := rfl

theorem clusterBlock_adj {n : ℕ} {K : Set (DualCubeVertex n)} {u v : DualCubeVertex n} :
    (clusterBlock n K).Adj u v ↔ u ∈ K ∧ v ∈ K ∧ (dualCubeGraph n).Adj u v := by
  simp [clusterBlock]

theorem clusterBlock_connected_iff {n : ℕ} {K : Set (DualCubeVertex n)} :
    (clusterBlock n K).Connected ↔ ((dualCubeGraph n).induce K).Connected := by
  let e : (clusterBlock n K).coe ≃g (dualCubeGraph n).induce K :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        change ((dualCubeGraph n).induce K).Adj ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ↔
          (clusterBlock n K).Adj a.1 b.1
        rw [comap_adj, Function.Embedding.coe_subtype, clusterBlock_adj]
        exact ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩ }
  exact ⟨fun h ↦ e.connected_iff.1 h.coe, fun h ↦ ⟨e.connected_iff.2 h⟩⟩

theorem mem_verts_of_mem_edgeSet_clusterBlock {n : ℕ} {K : Set (DualCubeVertex n)}
    {e : Sym2 (DualCubeVertex n)} (he : e ∈ (clusterBlock n K).edgeSet) {v : DualCubeVertex n}
    (hv : v ∈ e) : v ∈ K :=
  (clusterBlock n K).mem_verts_of_mem_edge he hv

theorem clusterBlock_dualCubeCluster_connected (n : ℕ) (cls : Bool)
    (tag : Fin (n - 1) → Bool) :
    (clusterBlock n (dualCubeCluster n cls tag)).Connected :=
  clusterBlock_connected_iff.2
    ((dualCubeClusterIso n cls tag).connected_iff.2 (connected_hypercubeGraph (n - 1)))

theorem clusterBlock_biUnion_dualCubeCluster_connected {n : ℕ}
    {I₀ I₁ : Set (Fin (n - 1) → Bool)} (hI₀ : I₀.Nonempty) (hI₁ : I₁.Nonempty) :
    (clusterBlock n ((⋃ i ∈ I₀, dualCubeCluster n false i) ∪
      (⋃ j ∈ I₁, dualCubeCluster n true j))).Connected :=
  clusterBlock_connected_iff.2 (lem8_connected_induce_biUnion_dualCubeCluster hI₀ hI₁)

theorem clusterBlock_compl_biUnion_dualCubeCluster_connected {n : ℕ}
    (F₀ F₁ : Finset (Fin (n - 1) → Bool))
    (hF₀ : F₀.card < 2 ^ (n - 1)) (hF₁ : F₁.card < 2 ^ (n - 1)) :
    (clusterBlock n ((⋃ i ∈ F₀, dualCubeCluster n false i) ∪
      (⋃ j ∈ F₁, dualCubeCluster n true j))ᶜ).Connected :=
  clusterBlock_connected_iff.2 (connected_induce_compl_biUnion_dualCubeCluster F₀ F₁ hF₀ hF₁)

/-- Deleting fewer than `n - 1` vertices from any cluster of `dualCubeGraph n` leaves a
connected induced block. -/
theorem clusterBlock_dualCubeCluster_sdiff_connected {n : ℕ} (cls : Bool)
    (tag : Fin (n - 1) → Bool) (W : Finset (DualCubeVertex n)) (hW : W.card < n - 1) :
    (clusterBlock n (dualCubeCluster n cls tag \ (W : Set (DualCubeVertex n)))).Connected := by
  classical
  let C := dualCubeCluster n cls tag
  have hvc : ((dualCubeGraph n).induce C).IsVertexConnected (n - 1) :=
    (dualCubeClusterIso n cls tag).isVertexConnected_iff.1
      (isVertexConnected_hypercubeGraph (n - 1))
  let Wc : Set ↥C := Subtype.val ⁻¹' (W : Set (DualCubeVertex n))
  have hWc_fin : Wc.Finite := Set.toFinite Wc
  have hWc_enc : Wc.encard < ((n - 1 : ℕ) : ℕ∞) := by
    have hcard_le : Wc.ncard ≤ W.card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h ↦ h) Subtype.val_injective.injOn
        (Set.toFinite _)
    rw [← hWc_fin.cast_ncard_eq]
    exact_mod_cast hcard_le.trans_lt hW
  have hpre : (((dualCubeGraph n).induce C).induce Wcᶜ).Preconnected :=
    (isVertexConnected_iff.1 hvc).2 hWc_enc
  have hne : (C \ (W : Set (DualCubeVertex n))).Nonempty := by
    have hlt : (W : Set (DualCubeVertex n)).ncard < C.ncard := by
      rw [Set.ncard_coe_finset, ncard_dualCubeCluster]
      exact hW.trans (Nat.lt_two_pow_self)
    obtain ⟨v, hvC, hvW⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    exact ⟨v, hvC, hvW⟩
  let e : (((dualCubeGraph n).induce C).induce Wcᶜ) ≃g
      ((dualCubeGraph n).induce (C \ (W : Set (DualCubeVertex n)))) :=
    { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hpre2 : ((dualCubeGraph n).induce (C \ (W : Set (DualCubeVertex n)))).Preconnected :=
    e.preconnected_iff.1 hpre
  obtain ⟨v₀, hv₀⟩ := hne
  exact clusterBlock_connected_iff.2 ((connected_iff _).2 ⟨hpre2, ⟨⟨v₀, hv₀⟩⟩⟩)

/-- Two connected subgraphs sharing at least one vertex have a connected supremum. -/
theorem subgraph_connected_sup {V : Type*} {G : SimpleGraph V} {A B : G.Subgraph}
    (hA : A.Connected) (hB : B.Connected) (hne : (A.verts ∩ B.verts).Nonempty) :
    (A ⊔ B).Connected :=
  Subgraph.connected_sup hA.preconnected hB.preconnected hne

/-- An internally disjoint Steiner family for `S` exists whenever connected subgraphs `H i`
contain `S`, intersect pairwise within `S`, and are pairwise edge-disjoint. -/
theorem exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs
    {V ι : Type*} {G : SimpleGraph V} {S : Set V} {H : ι → G.Subgraph}
    (hconn : ∀ i, (H i).Connected) (hS : ∀ i, S ⊆ (H i).verts)
    (hinter : Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ S)
    (hedge : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) :
    ∃ T : ι → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T := by
  choose T hTle hT using fun i ↦ exists_isSteinerTree_le_of_connected (hconn i) (hS i)
  refine ⟨T, hT, fun i j hij ↦ ⟨Set.Subset.antisymm ?_ ?_, ?_⟩⟩
  · exact (Set.inter_subset_inter (hTle i).1 (hTle j).1).trans (hinter hij)
  · exact Set.subset_inter (hT i).subset_verts (hT j).subset_verts
  · exact (hedge hij).mono (Subgraph.edgeSet_mono (hTle i)) (Subgraph.edgeSet_mono (hTle j))

/-- Subgraphs intersecting in at most one vertex are automatically edge-disjoint. -/
theorem disjoint_edgeSet_of_inter_verts_subsingleton {V : Type*} {G : SimpleGraph V}
    {A B : G.Subgraph} (hsub : (A.verts ∩ B.verts).Subsingleton) :
    Disjoint A.edgeSet B.edgeSet := by
  rw [Set.disjoint_left]
  intro e heA heB
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (A.edgeSet_subset heA).ne
  have hu : u ∈ A.verts ∩ B.verts :=
    ⟨A.mem_verts_of_mem_edge heA (Sym2.mem_mk_left _ _),
      B.mem_verts_of_mem_edge heB (Sym2.mem_mk_left _ _)⟩
  have hv : v ∈ A.verts ∩ B.verts :=
    ⟨A.mem_verts_of_mem_edge heA (Sym2.mem_mk_right _ _),
      B.mem_verts_of_mem_edge heB (Sym2.mem_mk_right _ _)⟩
  exact huv (hsub hu hv)

/-- Subgraphs with disjoint vertex sets are automatically edge-disjoint. -/
theorem disjoint_edgeSet_of_disjoint_verts {V : Type*} {G : SimpleGraph V}
    {A B : G.Subgraph} (hdisj : Disjoint A.verts B.verts) :
    Disjoint A.edgeSet B.edgeSet :=
  disjoint_edgeSet_of_inter_verts_subsingleton
    (by rw [hdisj.inter_eq]; exact Set.subsingleton_empty)

/-- Distinct internally disjoint paths between `u` and `v` have edge-disjoint path subgraphs. -/
theorem walk_toSubgraph_edgeSet_disjoint_of_internallyDisjoint {V : Type*} {G : SimpleGraph V}
    {u v : V} {p q : G.Walk u v} (hpq : p ≠ q) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.InternallyDisjoint q) :
    Disjoint p.toSubgraph.edgeSet q.toSubgraph.edgeSet := by
  rw [Set.disjoint_left]
  intro e hep heq
  induction e using Sym2.ind with | _ x y =>
  rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at hep heq
  have hdisj' := Walk.internallyDisjoint_def.1 hdisj
  have hx := hdisj' x (p.fst_mem_support_of_mem_edges hep) (q.fst_mem_support_of_mem_edges heq)
  have hy := hdisj' y (p.snd_mem_support_of_mem_edges hep) (q.snd_mem_support_of_mem_edges heq)
  have hxy : x ≠ y := (p.adj_of_mem_edges hep).ne
  have heuv : s(x, y) = s(u, v) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hxy rfl).elim
  exact hpq ((hp.eq_adj_toWalk_of_mem_edges (heuv ▸ hep)).trans
    (hq.eq_adj_toWalk_of_mem_edges (heuv ▸ heq)).symm)

/-- Class-swap invariance for internally disjoint Steiner tree families of size `m` in
`dualCubeGraph n`. -/
theorem exists_steinerFamily_iff_dualCubeClassSwap {n m : ℕ} (S : Set (DualCubeVertex n)) :
    (∃ T : Fin m → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily (dualCubeClassSwapIso n '' S) T) ↔
    (∃ T : Fin m → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T) := by
  constructor <;> rintro ⟨T, hT⟩
  · refine ⟨fun i ↦ (T i).map (dualCubeClassSwapIso n).symm.toHom, ?_⟩
    have himg : (dualCubeClassSwapIso n).symm '' (dualCubeClassSwapIso n '' S) = S := by
      simp [Set.image_image]
    have h := ((dualCubeClassSwapIso n).symm.isInternallyDisjointSteinerFamily_iff
      (dualCubeClassSwapIso n '' S) T).2 hT
    rwa [himg] at h
  · exact ⟨fun i ↦ (T i).map (dualCubeClassSwapIso n).toHom,
      ((dualCubeClassSwapIso n).isInternallyDisjointSteinerFamily_iff S T).2 hT⟩

/-- Class-swap invariance for `localGeneralizedConnectivity` in `dualCubeGraph n`. -/
theorem localGeneralizedConnectivity_dualCubeClassSwap {n : ℕ} (S : Set (DualCubeVertex n)) :
    (dualCubeGraph n).localGeneralizedConnectivity (dualCubeClassSwapIso n '' S) =
      (dualCubeGraph n).localGeneralizedConnectivity S :=
  (dualCubeClassSwapIso n).localGeneralizedConnectivity_eq S

/-- Canonical `(cls, tag)` cluster pair containing a vertex `v : DualCubeVertex n`. -/
def dualCubeClusterOf {n : ℕ} (v : DualCubeVertex n) : Bool × (Fin (n - 1) → Bool) :=
  (v.2.2, dualCubeTag v)

theorem dualCubeClusterOf_def {n : ℕ} (v : DualCubeVertex n) :
    dualCubeClusterOf v = (v.2.2, dualCubeTag v) :=
  dualCubeClusterOf.eq_1 v

@[simp, grind =]
theorem dualCubeClusterOf_fst {n : ℕ} (v : DualCubeVertex n) :
    (dualCubeClusterOf v).1 = v.2.2 := by
  rw [dualCubeClusterOf_def]

@[simp, grind =]
theorem dualCubeClusterOf_snd {n : ℕ} (v : DualCubeVertex n) :
    (dualCubeClusterOf v).2 = dualCubeTag v := by
  rw [dualCubeClusterOf_def]

theorem mem_dualCubeCluster_iff_clusterOf {n : ℕ} {cls : Bool} {tag : Fin (n - 1) → Bool}
    {v : DualCubeVertex n} :
    v ∈ dualCubeCluster n cls tag ↔ dualCubeClusterOf v = (cls, tag) := by
  rw [mem_dualCubeCluster, dualCubeClusterOf_def, Prod.mk.injEq]

theorem dualCubeClusterOf_dualCubeClassSwapIso {n : ℕ} (v : DualCubeVertex n) :
    dualCubeClusterOf (dualCubeClassSwapIso n v) =
      (!(dualCubeClusterOf v).1, (dualCubeClusterOf v).2) := by
  rcases v with ⟨x, y, b⟩
  cases b <;> simp [dualCubeClusterOf_def, dualCubeTag_def]

theorem ncard_image_dualCubeClusterOf_dualCubeClassSwapIso {n : ℕ}
    (S : Set (DualCubeVertex n)) :
    (dualCubeClusterOf '' (dualCubeClassSwapIso n '' S)).ncard =
      (dualCubeClusterOf '' S).ncard := by
  let sw : Bool × (Fin (n - 1) → Bool) → Bool × (Fin (n - 1) → Bool) :=
    fun p ↦ (!p.1, p.2)
  have hsw_inj : Function.Injective sw := by
    rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
    simp only [sw, Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  have himg : dualCubeClusterOf '' (dualCubeClassSwapIso n '' S) =
      sw '' (dualCubeClusterOf '' S) := by
    ext p
    simp only [Set.mem_image, exists_exists_and_eq_and, dualCubeClusterOf_dualCubeClassSwapIso]
    rfl
  rw [himg, Set.ncard_image_of_injective _ hsw_inj]

/-- The unique vertex in `dualCubeCluster n cls tag₁` whose outside neighbor belongs to
`dualCubeCluster n (!cls) tag₂`. -/
def dualCubeClusterOutsideMatch (n : ℕ) (cls : Bool)
    (tag₁ tag₂ : Fin (n - 1) → Bool) : DualCubeVertex n :=
  if cls then (tag₁, tag₂, true) else (tag₂, tag₁, false)

theorem dualCubeClusterOutsideMatch_def (n : ℕ) (cls : Bool) (tag₁ tag₂ : Fin (n - 1) → Bool) :
    dualCubeClusterOutsideMatch n cls tag₁ tag₂ =
      if cls then (tag₁, tag₂, true) else (tag₂, tag₁, false) :=
  dualCubeClusterOutsideMatch.eq_1 n cls tag₁ tag₂

@[simp]
theorem dualCubeClusterOutsideMatch_mem (n : ℕ) (cls : Bool)
    (tag₁ tag₂ : Fin (n - 1) → Bool) :
    dualCubeClusterOutsideMatch n cls tag₁ tag₂ ∈ dualCubeCluster n cls tag₁ := by
  cases cls <;> simp [dualCubeClusterOutsideMatch_def]

@[simp]
theorem dualCubeOutside_dualCubeClusterOutsideMatch_mem (n : ℕ) (cls : Bool)
    (tag₁ tag₂ : Fin (n - 1) → Bool) :
    dualCubeOutside (dualCubeClusterOutsideMatch n cls tag₁ tag₂) ∈
      dualCubeCluster n (!cls) tag₂ := by
  cases cls <;> simp [dualCubeClusterOutsideMatch_def]

theorem dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch (n : ℕ) (cls : Bool)
    (tag₁ tag₂ : Fin (n - 1) → Bool) :
    dualCubeTag (dualCubeOutside (dualCubeClusterOutsideMatch n cls tag₁ tag₂)) = tag₂ :=
  (mem_dualCubeCluster.1
    (dualCubeOutside_dualCubeClusterOutsideMatch_mem n cls tag₁ tag₂)).2

theorem eq_dualCubeClusterOutsideMatch_of_tag {n : ℕ} {cls : Bool}
    {tag₁ tag₂ : Fin (n - 1) → Bool} {v : DualCubeVertex n}
    (hv : v ∈ dualCubeCluster n cls tag₁)
    (ht : dualCubeTag (dualCubeOutside v) = tag₂) :
    v = dualCubeClusterOutsideMatch n cls tag₁ tag₂ := by
  have hv_out : dualCubeOutside v ∈ dualCubeCluster n (!cls) tag₂ := by
    rw [mem_dualCubeCluster] at hv ⊢
    exact ⟨by simp [hv.1], ht⟩
  obtain ⟨u, _, hu⟩ := existsUnique_mem_dualCubeCluster_tag_dualCubeOutside n cls tag₁ tag₂
  exact (hu v ⟨hv, hv_out⟩).trans
    (hu _ ⟨dualCubeClusterOutsideMatch_mem n cls tag₁ tag₂,
      dualCubeOutside_dualCubeClusterOutsideMatch_mem n cls tag₁ tag₂⟩).symm

end SubgraphGluing

end Papers.arxiv_1803_10414

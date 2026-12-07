module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, and Fabio
   Zanasi, "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v2),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_08338.SingleIntervention

/-!
# Semi-Markovian Models and Tian–Pearl Comparison (`arXiv:1811.08338v2`, §8)

Formalization of the second half of Section 8 (`causal-strings.tex:1277-1307`) of *Causal Inference
by String Diagram Surgery* (`arXiv:1811.08338v2`), comparing syntactic Eq. (15) reductions on
semi-Markovian causal DAGs with Tian–Pearl's confounding-path criterion under standard Lean axioms.

## Main declarations

- `IsSemiMarkovian`, `confoundedAdj`, `confoundedAdj_symm`, `HasConfoundingPath`,
  `hasConfoundingPath_symm`, `NoConfoundingPathToChild`: semi-Markovian causal graphs, bi-directed
  confounding paths, and Tian–Pearl's single-intervention condition.
- `SynXBox`, `SynXObsPartition`, `noConfoundingPathToChild_of_synXObsPartition`: combinatorial
  Eq. (15) box partition and forward proof that any semi-Markovian DAG admitting a
  `SynXObsPartition` around `X` has no confounding path from `X` to any child of `X`.
- `IsCClosedConvexMidSet`, `synXObsPartition_iff_exists_convex_cClosed`,
  `convexWitnessDAG`, `semiMarkovian_convex_witness`: exact necessary and sufficient condition
  for `SynXObsPartition` (existence of a c-closed middle set containing `X`'s children that is
  causally convex and disjoint from ancestors of `X`) and non-vacuity witness.
- `ceDAG`, `ceObs`, `ceBN`, `ceObsState`, `semiMarkovian_noConfoundingPath_counterexample`:
  4-vertex semi-Markovian counterexample (`U → Z, U → Y, Z → X, X → Y`) satisfying
  `NoConfoundingPathToChild` at `X` for which neither a `SynXObsPartition` nor a categorical
  `synXDiagram` decomposition on `(Z, X, Y)` exists.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v2`):
- Section 8 (`lines 1277-1307`): semi-Markovian comparison with Tian–Pearl.

## Formalization notes

In `causal-strings.tex:1298-1304`, the prose comparison remarks that whenever a semi-Markovian DAG
has no confounding path from `X` to any child of `X`, the observational diagram reduces to the form
Eq. (15). `semiMarkovian_noConfoundingPath_counterexample` refutes the unguarded converse on
`U → Z, U → Y, Z → X, X → Y`, and `synXObsPartition_iff_exists_convex_cClosed` gives the exact
characterization (see `README.md`, `## Formalization Notes`).
-/

public section

universe u

namespace Papers.arxiv_1811_08338

open CategoryTheory PaperLib.CategoryTheory
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

section SemiMarkovian

private lemma comp_tensor_val {W X Y Z : FinStoch.{0}}
    (f : W ⟶ X ⊗ Y) (g : X ⊗ Y ⟶ Z) (z : Z) (w : W) :
    (f ≫ g).toMat.val z w = ∑ x : X, ∑ y : Y, g.toMat.val z (x, y) * f.toMat.val (x, y) w :=
  (FinStoch.comp_val f g z w).trans (Fintype.sum_prod_type _)

/-- A causal DAG `G` with observed predicate `Obs : V → Prop` is **semi-Markovian**
(`causal-strings.tex:1277-1284`) if every unobserved node `u` (`¬ Obs u`) is root/parentless and
has exactly two children, both of which are observed. -/
@[expose] def IsSemiMarkovian {V : Type u} (G : OrderedDAG V) (Obs : V → Prop) : Prop :=
  ∀ u : V, ¬ Obs u →
    G.parents u = [] ∧
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ Obs v₁ ∧ Obs v₂ ∧
      ∀ v : V, G.digraph.Adj u v ↔ (v = v₁ ∨ v = v₂)

/-- Bi-directed confounding adjacency (`a ↔ b`, `causal-strings.tex:1284-1287`) between distinct
observed nodes `a` and `b` sharing an unobserved parent `u`. -/
@[expose] def confoundedAdj {V : Type u} (G : OrderedDAG V) (Obs : V → Prop) (a b : V) : Prop :=
  Obs a ∧ Obs b ∧ a ≠ b ∧ ∃ u : V, ¬ Obs u ∧ G.digraph.Adj u a ∧ G.digraph.Adj u b

theorem confoundedAdj_symm {V : Type u} {G : OrderedDAG V} {Obs : V → Prop} {a b : V}
    (h : confoundedAdj G Obs a b) : confoundedAdj G Obs b a := by
  rcases h with ⟨ha, hb, hab, u, hu, hua, hub⟩
  exact ⟨hb, ha, hab.symm, u, hu, hub, hua⟩

/-- Nonempty bi-directed confounding path between observed nodes `a` and `b`. -/
@[expose] def HasConfoundingPath {V : Type u} (G : OrderedDAG V) (Obs : V → Prop)
    (a b : V) : Prop :=
  Relation.TransGen (confoundedAdj G Obs) a b

theorem hasConfoundingPath_symm {V : Type u} {G : OrderedDAG V} {Obs : V → Prop} {a b : V}
    (h : HasConfoundingPath G Obs a b) : HasConfoundingPath G Obs b a := by
  induction h with
  | single hab => exact Relation.TransGen.single (confoundedAdj_symm hab)
  | tail _ hbc ih => exact Relation.TransGen.head (confoundedAdj_symm hbc) ih

/-- Tian–Pearl single-intervention criterion (`causal-strings.tex:1287-1290`): there is no
confounding path from `X` to any direct child of `X`. -/
@[expose] def NoConfoundingPathToChild {V : Type u} (G : OrderedDAG V) (Obs : V → Prop)
    (X : V) : Prop :=
  ∀ y : V, G.digraph.Adj X y → ¬ HasConfoundingPath G Obs X y

/-- Box assignment for vertices in the syntactic single-intervention template Eq. (15)
(`figures/syn-x.tikz`): `pre` (`f₁`), `target` (`X`), `mid` (`g`), or `post` (`f₂`). -/
inductive SynXBox : Type
  | pre : SynXBox
  | target : SynXBox
  | mid : SynXBox
  | post : SynXBox
  deriving DecidableEq

/-- Combinatorial vertex-partition specification for placing the coupons of `(G, Obs)` into the
three boxes `(f₁, g, f₂)` around `X` in Eq. (15) (`figures/syn-x.tikz`). -/
structure SynXObsPartition {V : Type u} (G : OrderedDAG V) (Obs : V → Prop) (X : V) where
  /-- The intervened vertex `X` is observed. -/
  obs_target : Obs X
  /-- Box assignment (`pre`, `target`, `mid`, or `post`) for each vertex of `G`. -/
  loc : V → SynXBox
  /-- Only `X` is assigned to `target`. -/
  loc_eq_target_iff : ∀ v : V, loc v = .target ↔ v = X
  /-- Direct parents of `X` belong to `pre` (`f₁`). -/
  parent_target : ∀ p : V, G.digraph.Adj p X → loc p = .pre
  /-- `pre` (`f₁`) is downward closed under incoming edges. -/
  parent_pre : ∀ u v : V, G.digraph.Adj u v → loc v = .pre → loc u = .pre
  /-- Every parent of a `mid` (`g`) vertex lies in `mid`, equals `X`, or is observed in `pre`. -/
  parent_mid : ∀ u v : V, G.digraph.Adj u v → loc v = .mid →
    loc u = .mid ∨ u = X ∨ (loc u = .pre ∧ Obs u)
  /-- Children of an unobserved vertex inside `mid` (`g`) also lie in `mid`. -/
  latent_mid_child : ∀ u v : V, ¬ Obs u → loc u = .mid → G.digraph.Adj u v → loc v = .mid
  /-- Every observed direct child of `X` belongs to `mid` (`g`). -/
  obs_child_target : ∀ y : V, Obs y → G.digraph.Adj X y → loc y = .mid

private lemma synXObsPartition_mid_closed_confounded {V : Type u} {G : OrderedDAG V}
    {Obs : V → Prop} {X : V} (P : SynXObsPartition G Obs X) {a b : V}
    (hab : confoundedAdj G Obs a b) (ha : P.loc a = .mid) : P.loc b = .mid := by
  rcases hab with ⟨_, _, _, u, hu_lat, hua, hub⟩
  have hu_mid : P.loc u = .mid := by
    rcases P.parent_mid u a hua ha with h | rfl | ⟨_, hobs⟩
    · exact h
    · exact absurd P.obs_target hu_lat
    · exact absurd hobs hu_lat
  exact P.latent_mid_child u b hu_lat hu_mid hub

/-- **Forward Direction** (`causal-strings.tex:1294-1298`): every DAG admitting a
`SynXObsPartition` around `X` satisfies Tian–Pearl's `NoConfoundingPathToChild G Obs X`. -/
theorem noConfoundingPathToChild_of_synXObsPartition {V : Type u} {G : OrderedDAG V}
    {Obs : V → Prop} {X : V} (hsm : IsSemiMarkovian G Obs) (P : SynXObsPartition G Obs X) :
    NoConfoundingPathToChild G Obs X := by
  intro y hXy hpath
  have hy_obs : Obs y := by
    by_contra hy_lat
    have hp := (hsm y hy_lat).1
    have hmem := (G.mem_parents_iff y X).mpr hXy
    rw [hp] at hmem
    cases hmem
  have hy_mid : P.loc y = .mid := P.obs_child_target y hy_obs hXy
  have hsymm := hasConfoundingPath_symm hpath
  have hreach : ∀ z : V, HasConfoundingPath G Obs y z → P.loc z = .mid := by
    intro z hz
    induction hz with
    | single hyz => exact synXObsPartition_mid_closed_confounded P hyz hy_mid
    | tail _ hzw ih => exact synXObsPartition_mid_closed_confounded P hzw ih
  have hX_mid := hreach X hsymm
  have hX_tgt := (P.loc_eq_target_iff X).mpr rfl
  rw [hX_tgt] at hX_mid
  cases hX_mid

/-- Exact c-closed causal-convexity condition for the middle box `M = {v | loc v = .mid}` on a
semi-Markovian DAG `(G, Obs)` at `X`:
1. `X ∉ M`, and every observed child of `X` belongs to `M`;
2. `M` contains all unobserved parents of its vertices and all children of its unobserved vertices;
3. no vertex of `M` is a directed ancestor of `X`;
4. `M` is causally convex (`u ∈ M`, `v ∈ M`, `u →* w →* v` implies `w ∈ M`). -/
structure IsCClosedConvexMidSet {V : Type u} (G : OrderedDAG V) (Obs : V → Prop) (X : V)
    (M : Set V) : Prop where
  not_mem_target : X ∉ M
  obs_child_mem : ∀ y : V, Obs y → G.digraph.Adj X y → y ∈ M
  latent_parent_mem : ∀ u v : V, ¬ Obs u → G.digraph.Adj u v → v ∈ M → u ∈ M
  latent_child_mem : ∀ u v : V, ¬ Obs u → u ∈ M → G.digraph.Adj u v → v ∈ M
  disjoint_ancestors : ∀ v : V, v ∈ M → ¬ Relation.TransGen G.digraph.Adj v X
  convex : ∀ u w v : V, u ∈ M → v ∈ M →
    Relation.ReflTransGen G.digraph.Adj u w → Relation.ReflTransGen G.digraph.Adj w v → w ∈ M

/-- **Exact Characterization / Repaired Converse** (`causal-strings.tex:1294-1304`): on any
semi-Markovian DAG `(G, Obs)` with `Obs X`, a `SynXObsPartition G Obs X` exists **if and only if**
there exists a c-closed causally convex middle vertex set `M` disjoint from ancestors of `X`. -/
theorem synXObsPartition_iff_exists_convex_cClosed {V : Type u} {G : OrderedDAG V}
    {Obs : V → Prop} {X : V} (hsm : IsSemiMarkovian G Obs) (hX : Obs X) :
    Nonempty (SynXObsPartition G Obs X) ↔
      ∃ M : Set V, IsCClosedConvexMidSet G Obs X M := by
  constructor
  · rintro ⟨P⟩
    refine ⟨{v : V | P.loc v = .mid}, ?_⟩
    have hpre_closed : ∀ u v : V, Relation.ReflTransGen G.digraph.Adj u v →
        P.loc v = .pre → P.loc u = .pre := by
      intro u v huv
      induction huv with
      | refl => exact id
      | tail _ hwu ih => exact fun hv ↦ ih (P.parent_pre _ _ hwu hv)
    have hanc_X : ∀ u : V, Relation.TransGen G.digraph.Adj u X → P.loc u = .pre := by
      intro u huX
      cases huX with
      | single hpX => exact P.parent_target u hpX
      | tail hup hpX => exact hpre_closed u _ hup.to_reflTransGen (P.parent_target _ hpX)
    have hno_post_to_mid_or_pre : ∀ u v : V, Relation.ReflTransGen G.digraph.Adj u v →
        P.loc u = .post → P.loc v = .post := by
      intro u v huv
      induction huv with
      | refl => exact id
      | @tail b c _ hbc ih =>
        intro hu
        have hb := ih hu
        rcases hloc : P.loc c with _ | _ | _ | _
        · have hb' := P.parent_pre b c hbc hloc; rw [hb] at hb'; cases hb'
        · have hcX := (P.loc_eq_target_iff c).mp hloc; subst hcX
          have hb' := P.parent_target b hbc; rw [hb] at hb'; cases hb'
        · rcases P.parent_mid b c hbc hloc with hb' | rfl | ⟨hb', _⟩
          · rw [hb] at hb'; cases hb'
          · rw [(P.loc_eq_target_iff b).mpr rfl] at hb; cases hb
          · rw [hb] at hb'; cases hb'
        · rfl
    refine
      { not_mem_target := fun h ↦ by
          change P.loc X = .mid at h
          rw [(P.loc_eq_target_iff X).mpr rfl] at h; cases h
        obs_child_mem := P.obs_child_target
        latent_parent_mem := fun u v hu huv hv ↦ by
          rcases P.parent_mid u v huv hv with h | rfl | ⟨_, hobs⟩
          · exact h
          · exact absurd hX hu
          · exact absurd hobs hu
        latent_child_mem := P.latent_mid_child
        disjoint_ancestors := fun v hv hvX ↦ by
          have hp := hanc_X v hvX
          change P.loc v = .mid at hv
          rw [hv] at hp; cases hp
        convex := fun u w v hu hv huw hwv ↦ by
          change P.loc u = .mid at hu
          change P.loc v = .mid at hv
          rcases hw : P.loc w with _ | _ | _ | _
          · have hu_pre := hpre_closed u w huw hw
            rw [hu] at hu_pre; cases hu_pre
          · have hwX := (P.loc_eq_target_iff w).mp hw; subst hwX
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp huw with rfl | huX
            · rw [(P.loc_eq_target_iff w).mpr rfl] at hu; cases hu
            · have hu_pre := hanc_X u huX; rw [hu] at hu_pre; cases hu_pre
          · exact hw
          · have hv_post := hno_post_to_mid_or_pre w v hwv hw
            rw [hv] at hv_post; cases hv_post }
  · rintro ⟨M, hM⟩
    classical
    let isPre : V → Prop := fun v ↦
      v ≠ X ∧ v ∉ M ∧
        (Relation.TransGen G.digraph.Adj v X ∨ ∃ m ∈ M, Relation.TransGen G.digraph.Adj v m)
    let loc : V → SynXBox := fun v ↦
      if v = X then .target
      else if v ∈ M then .mid
      else if isPre v then .pre
      else .post
    have hloc_target : ∀ v : V, loc v = .target ↔ v = X := fun v ↦ by
      dsimp only [loc]
      split_ifs with h1 <;> simp [h1]
    have hloc_mid : ∀ v : V, loc v = .mid ↔ v ∈ M := fun v ↦ by
      dsimp only [loc]
      constructor
      · intro h
        split_ifs at h with h1 h2
        exact h2
      · intro hvM
        have hvX : v ≠ X := fun h ↦ hM.not_mem_target (h ▸ hvM)
        simp [hvX, hvM]
    have hloc_pre : ∀ v : V, loc v = .pre ↔ isPre v := fun v ↦ by
      dsimp only [loc]
      constructor
      · intro h
        split_ifs at h with h1 h2 h3
        exact h3
      · intro hp
        simp [hp.1, hp.2.1, hp]
    refine ⟨{
      obs_target := hX
      loc := loc
      loc_eq_target_iff := hloc_target
      parent_target := fun p hpX ↦ (hloc_pre p).mpr
        ⟨fun h ↦ G.acyclic.isLoopless.not_adj_self X (h ▸ hpX),
         fun hpM ↦ hM.disjoint_ancestors p hpM (Relation.TransGen.single hpX),
         Or.inl (Relation.TransGen.single hpX)⟩
      parent_pre := fun u v huv hv ↦ by
        rcases (hloc_pre v).mp hv with ⟨_, hvM, hv_reach⟩
        have huX : u ≠ X := by
          rintro rfl
          rcases hv_reach with hvX | ⟨m, hmM, hvm⟩
          · exact G.acyclic.ne_of_transGen (Relation.TransGen.head huv hvX) rfl
          · have hv_obs : Obs v := by
              by_contra hv_lat
              have hp := (hsm v hv_lat).1
              have hmem := (G.mem_parents_iff v u).mpr huv
              rw [hp] at hmem; cases hmem
            exact hvM (hM.obs_child_mem v hv_obs huv)
        have huM : u ∉ M := fun huM' ↦ by
          rcases hv_reach with hvX | ⟨m, hmM, hvm⟩
          · exact hM.disjoint_ancestors u huM' (Relation.TransGen.head huv hvX)
          · exact hvM (hM.convex u v m huM' hmM
              (Relation.ReflTransGen.single huv) hvm.to_reflTransGen)
        refine (hloc_pre u).mpr ⟨huX, huM, ?_⟩
        rcases hv_reach with hvX | ⟨m, hmM, hvm⟩
        · exact Or.inl (Relation.TransGen.head huv hvX)
        · exact Or.inr ⟨m, hmM, Relation.TransGen.head huv hvm⟩
      parent_mid := fun u v huv hv ↦ by
        have hvM : v ∈ M := (hloc_mid v).mp hv
        by_cases huX : u = X
        · exact Or.inr (Or.inl huX)
        · by_cases huM : u ∈ M
          · exact Or.inl ((hloc_mid u).mpr huM)
          · have hu_obs : Obs u := by
              by_contra hu_lat
              exact huM (hM.latent_parent_mem u v hu_lat huv hvM)
            exact Or.inr (Or.inr
              ⟨(hloc_pre u).mpr ⟨huX, huM, Or.inr ⟨v, hvM, Relation.TransGen.single huv⟩⟩,
               hu_obs⟩)
      latent_mid_child := fun u v hu_lat hu huv ↦
        (hloc_mid v).mpr (hM.latent_child_mem u v hu_lat ((hloc_mid u).mp hu) huv)
      obs_child_target := fun y hy hXy ↦
        (hloc_mid y).mpr (hM.obs_child_mem y hy hXy)
    }⟩

/-! ### 2. Non-Vacuity Witness for Convex Semi-Markovian Single Intervention -/

/-- Vertices of the 4-node semi-Markovian witness DAG `U → X, U → C, X → B`. -/
inductive ConvexWitnessNode : Type
  | U : ConvexWitnessNode
  | X : ConvexWitnessNode
  | B : ConvexWitnessNode
  | C : ConvexWitnessNode
  deriving DecidableEq

/-- Topological rank on `ConvexWitnessNode`. -/
def cwRank : ConvexWitnessNode → ℕ
  | .U => 0
  | .X => 1
  | .B => 2
  | .C => 3

/-- Semi-Markovian DAG `U → X, U → C, X → B` where `U` is unobserved and `{X, B, C}` are observed:
`X` and `C` are confounded by `U`, while `X`'s child `B` forms a singleton c-component `{.B}`
satisfying `IsCClosedConvexMidSet`. -/
@[expose, reducible] def convexWitnessDAG : OrderedDAG ConvexWitnessNode where
  digraph :=
    ⟨fun u v ↦ (u = .U ∧ v = .X) ∨ (u = .U ∧ v = .C) ∨ (u = .X ∧ v = .B)⟩
  acyclic := isAcyclic_of_rank cwRank fun u v huv ↦ by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  parents
    | .U => []
    | .X => [.U]
    | .B => [.X]
    | .C => [.U]
  parents_nodup
    | .U => List.nodup_nil
    | .X | .B | .C => List.nodup_singleton _
  mem_parents_iff v w := by cases v <;> cases w <;> simp

/-- Observed-node predicate `{.X, .B, .C}` on `convexWitnessDAG`. -/
@[expose] def convexWitnessObs : ConvexWitnessNode → Prop
  | .U => False
  | .X | .B | .C => True

/-- Non-vacuity witness simultaneously instantiating `IsSemiMarkovian`, `IsCClosedConvexMidSet`,
`SynXObsPartition`, and `NoConfoundingPathToChild` on `convexWitnessDAG` at `.X`. -/
theorem semiMarkovian_convex_witness :
    IsSemiMarkovian convexWitnessDAG convexWitnessObs ∧
    IsCClosedConvexMidSet convexWitnessDAG convexWitnessObs .X {.B} ∧
    Nonempty (SynXObsPartition convexWitnessDAG convexWitnessObs .X) ∧
    NoConfoundingPathToChild convexWitnessDAG convexWitnessObs .X := by
  have hsm : IsSemiMarkovian convexWitnessDAG convexWitnessObs := by
    intro u hu
    cases u with
    | U =>
      refine ⟨by simp, .X, .C, by decide, trivial, trivial, fun v ↦ ?_⟩
      cases v <;> simp
    | X | B | C => exact absurd trivial hu
  have hno_out_B : ∀ w : ConvexWitnessNode,
      Relation.TransGen convexWitnessDAG.digraph.Adj .B w → False := by
    intro w hw
    induction hw with
    | single h => rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | tail _ _ ih => exact ih
  have hconv : IsCClosedConvexMidSet convexWitnessDAG convexWitnessObs .X {.B} :=
    { not_mem_target := by simp
      obs_child_mem := fun y _ hXy ↦ by
        rcases hXy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · cases h
        · rfl
      latent_parent_mem := fun u v hu huv hv ↦ by
        simp only [Set.mem_singleton_iff] at hv; subst hv
        rcases huv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · exact absurd trivial hu
      latent_child_mem := fun u _ hu huM _ ↦ by
        simp only [Set.mem_singleton_iff] at huM; subst huM
        exact absurd trivial hu
      disjoint_ancestors := fun v hv hvX ↦ by
        simp only [Set.mem_singleton_iff] at hv; subst hv
        exact hno_out_B .X hvX
      convex := fun u w v hu hv huw _ ↦ by
        simp only [Set.mem_singleton_iff] at hu hv; subst hu hv
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp huw with rfl | hBw
        · rfl
        · exact False.elim (hno_out_B w hBw) }
  have hX_obs : convexWitnessObs .X := trivial
  have hpart := (synXObsPartition_iff_exists_convex_cClosed hsm hX_obs).mpr ⟨{.B}, hconv⟩
  exact ⟨hsm, hconv, hpart, noConfoundingPathToChild_of_synXObsPartition hsm hpart.some⟩

/-! ### 3. Counterexample to the Unguarded Semi-Markovian Converse -/

/-- Vertices of the 4-node semi-Markovian counterexample DAG `U → Z, U → Y, Z → X, X → Y`. -/
inductive CeNode : Type
  | U : CeNode
  | Z : CeNode
  | X : CeNode
  | Y : CeNode
  deriving DecidableEq

/-- Topological rank on `CeNode`. -/
def ceRank : CeNode → ℕ
  | .U => 0
  | .Z => 1
  | .X => 2
  | .Y => 3

/-- The 4-vertex semi-Markovian DAG `U → Z, U → Y, Z → X, X → Y` (`U` latent, `{Z, X, Y}`
observed): `X` has sole child `Y` and no latent parent (hence no confounding path from `X` to any
child of `X`), yet `Y` is confounded with `X`'s parent `Z` via `U`. -/
@[expose, reducible] def ceDAG : OrderedDAG CeNode where
  digraph :=
    ⟨fun a b ↦
      (a = .U ∧ b = .Z) ∨ (a = .U ∧ b = .Y) ∨ (a = .Z ∧ b = .X) ∨ (a = .X ∧ b = .Y)⟩
  acyclic := isAcyclic_of_rank ceRank fun a b hab ↦ by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  parents
    | .U => []
    | .Z => [.U]
    | .X => [.Z]
    | .Y => [.U, .X]
  parents_nodup
    | .U => List.nodup_nil
    | .Z | .X => List.nodup_singleton _
    | .Y => by decide
  mem_parents_iff v w := by cases v <;> cases w <;> simp

/-- Observed-node predicate `{.Z, .X, .Y}` on `ceDAG`. -/
@[expose] def ceObs : CeNode → Prop
  | .U => False
  | .Z | .X | .Y => True

/-- Binary `FinStoch` state space `Fin 2` for `ceBN`. -/
abbrev CeBit : FinStoch.{0} := FinStoch.of (Fin 2)

/-- Binary single-parent stochastic channel with column entries `(q0, p0)` and `(q1, p1)`. -/
@[expose] noncomputable def mkCeChan1 (q0 p0 q1 p1 : ℝ≥0)
    (h0 : q0 + p0 = 1) (h1 : q1 + p1 = 1) : CeBit ⟶ CeBit where
  toMat := ⟨Matrix.of fun (y x : Fin 2) ↦
    if x = 0 then (if y = 0 then q0 else p0) else (if y = 0 then q1 else p1)⟩
  colSum_eq_one x := by
    change (∑ y : Fin 2, _) = 1
    fin_cases x <;> rw [Fin.sum_univ_two]
    · exact h0
    · exact h1

/-- Binary two-parent stochastic channel with explicit column entries. -/
@[expose] noncomputable def mkCeChan2 (q00 p00 q01 p01 q10 p10 q11 p11 : ℝ≥0)
    (h00 : q00 + p00 = 1) (h01 : q01 + p01 = 1)
    (h10 : q10 + p10 = 1) (h11 : q11 + p11 = 1) : CeBit ⊗ CeBit ⟶ CeBit where
  toMat := ⟨Matrix.of fun (y : Fin 2) (ux : ↥(CeBit ⊗ CeBit)) ↦
    if ux.1 = 0 then
      (if ux.2 = 0 then (if y = 0 then q00 else p00) else (if y = 0 then q01 else p01))
    else
      (if ux.2 = 0 then (if y = 0 then q10 else p10) else (if y = 0 then q11 else p11))⟩
  colSum_eq_one := fun ⟨(u : Fin 2), (x : Fin 2)⟩ ↦ by
    change (∑ y : Fin 2, _) = 1
    fin_cases u <;> fin_cases x <;> rw [Fin.sum_univ_two]
    · exact h00
    · exact h01
    · exact h10
    · exact h11

/-- Explicit full-support binary Bayesian network on `ceDAG` demonstrating non-expressibility of
the observed `(Z, X, Y)` distribution as a `synXDiagram` at `.X`. -/
@[expose, reducible] noncomputable def ceBN : FiniteBayesianNetwork.{0, 0} ceDAG where
  stateSpace _ := CeBit
  cpt
    | .U => CDUCategory.uniform CeBit
    | .Z => mkCeChan1 (4 / 5) (1 / 5) (1 / 5) (4 / 5) (by norm_num) (by norm_num)
    | .X => mkCeChan1 (4 / 5) (1 / 5) (1 / 5) (4 / 5) (by norm_num) (by norm_num)
    | .Y => mkCeChan2 (9 / 10) (1 / 10) (7 / 10) (3 / 10) (3 / 10) (7 / 10) (1 / 10) (9 / 10)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Joint probability weight `P(U=u, Z=z, X=x, Y=y)` of `ceBN`. -/
@[expose] noncomputable def ceWeight (u z x y : Fin 2) : ℝ≥0 :=
  (ceBN.cpt .U).toMat.val u PUnit.unit *
  (ceBN.cpt .Z).toMat.val z u *
  (ceBN.cpt .X).toMat.val x z *
  (ceBN.cpt .Y).toMat.val y (u, x)

private lemma ceU_val (u : Fin 2) :
    (ceBN.cpt .U).toMat.val u PUnit.unit = 1 / 2 := by
  change (CDUCategory.uniform CeBit).toMat.val u PUnit.unit = 1 / 2
  rw [FinStoch.uniform_toMat, MatNNReal.uniform_val]
  have hc : Fintype.card ↥(MatNNReal.of (Fin 2)) = 2 := Fintype.card_fin 2
  rw [hc]; norm_num

private lemma ceZ_val (z u : Fin 2) :
    (ceBN.cpt .Z).toMat.val z u =
      if u = 0 then (if z = 0 then 4 / 5 else 1 / 5) else (if z = 0 then 1 / 5 else 4 / 5) := rfl

private lemma ceX_val (x z : Fin 2) :
    (ceBN.cpt .X).toMat.val x z =
      if z = 0 then (if x = 0 then 4 / 5 else 1 / 5) else (if x = 0 then 1 / 5 else 4 / 5) := rfl

private lemma ceY_val (y u x : Fin 2) :
    (ceBN.cpt .Y).toMat.val y (u, x) =
      if u = 0 then
        (if x = 0 then (if y = 0 then 9 / 10 else 1 / 10) else (if y = 0 then 7 / 10 else 3 / 10))
      else
        (if x = 0 then (if y = 0 then 3 / 10 else 7 / 10)
          else (if y = 0 then 1 / 10 else 9 / 10)) := rfl

private lemma ceWeight_eval (u z x y : Fin 2) :
    ceWeight u z x y =
      (1 / 2 : ℝ≥0) *
      (if u = 0 then (if z = 0 then 4 / 5 else 1 / 5) else (if z = 0 then 1 / 5 else 4 / 5)) *
      (if z = 0 then (if x = 0 then 4 / 5 else 1 / 5) else (if x = 0 then 1 / 5 else 4 / 5)) *
      (if u = 0 then
        (if x = 0 then (if y = 0 then 9 / 10 else 1 / 10) else (if y = 0 then 7 / 10 else 3 / 10))
      else
        (if x = 0 then (if y = 0 then 3 / 10 else 7 / 10)
          else (if y = 0 then 1 / 10 else 9 / 10))) := by
  dsimp only [ceWeight]
  rw [ceU_val, ceZ_val, ceX_val, ceY_val]

private lemma sum_ceObs_codomain
    (f : ↥(CeBit ⊗ CeBit ⊗ CeBit ⊗ 𝟙_ FinStoch.{0}) → ℝ≥0) :
    (∑ w, f w) = ∑ z : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2, f (z, (x, (y, PUnit.unit))) := by
  refine (Fintype.sum_prod_type f).trans (Finset.sum_congr rfl fun (z : Fin 2) _ ↦ ?_)
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun (x : Fin 2) _ ↦ ?_)
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun (y : Fin 2) _ ↦ ?_)
  rw [Fintype.sum_unique, Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]

/-- Observed marginal state `𝟙_ FinStoch ⟶ Z ⊗ X ⊗ Y ⊗ 𝟙_ FinStoch` of `ceBN`. -/
noncomputable def ceObsState :
    𝟙_ FinStoch.{0} ⟶ CeBit ⊗ CeBit ⊗ CeBit ⊗ 𝟙_ FinStoch.{0} where
  toMat := ⟨Matrix.of fun (zxyu : ↥(CeBit ⊗ CeBit ⊗ CeBit ⊗ 𝟙_ FinStoch.{0})) _ ↦
    ∑ u : Fin 2, ceWeight u zxyu.1 zxyu.2.1 zxyu.2.2.1⟩
  colSum_eq_one _ := by
    refine (sum_ceObs_codomain _).trans ?_
    change (∑ z : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2, ∑ u : Fin 2, ceWeight u z x y) = 1
    simp only [Fin.sum_univ_two, ceWeight_eval]
    norm_num

/-- Entrywise formula expressing `ceObsState` as the `U`-marginal of `ceWeight`. -/
theorem ceObsState_val (z x y : Fin 2) (u₀ u₁ : ↥(𝟙_ FinStoch.{0})) :
    ceObsState.toMat.val (z, (x, (y, u₀))) u₁ = ∑ u : Fin 2, ceWeight u z x y := by rfl

private lemma ceObsState_fullSupport : FinStoch.FullSupport ceObsState := by
  intro ⟨(z : Fin 2), ⟨(x : Fin 2), ⟨(y : Fin 2), u₀⟩⟩⟩ u₁
  rw [ceObsState_val, Fin.sum_univ_two, ceWeight_eval, ceWeight_eval]
  fin_cases z <;> fin_cases x <;> fin_cases y <;> norm_num

private lemma hom_to_subsingleton_eq {X Y : FinStoch.{0}} (hsub : Subsingleton ↥Y)
    (f₁ f₂ : X ⟶ Y) : f₁ = f₂ := by
  have hall : ∀ (h : X ⟶ Y) (y : Y) (x : X), h.toMat.val y x = 1 := fun h y x ↦ by
    have hcol := h.colSum_eq_one x
    have huniv : (Finset.univ : Finset Y) = {y} := by
      ext y'; simp [hsub.elim y' y]
    rw [huniv, Finset.sum_singleton] at hcol
    exact hcol
  refine FinStoch.hom_ext (X := X) (Y := Y) fun y x ↦ (hall f₁ y x).trans (hall f₂ y x).symm

@[reducible] private def ceCollapseObj : CeNode → FinStoch.{0}
  | .Z => 𝟙_ FinStoch.{0}
  | .U | .X | .Y => CeBit

private noncomputable def ceCollapseFunctor : Syn ceDAG ⥤ FinStoch.{0} :=
  FreeCDU.lift (S := dagSig ceDAG) ceCollapseObj fun v ↦
    match v with
    | .U => ceBN.cpt .U
    | .Z => ε[CeBit]
    | .X => CDUCategory.uniform CeBit
    | .Y => ceBN.cpt .Y

private noncomputable instance instCDUFunctorCeCollapse : CDUFunctor ceCollapseFunctor :=
  FreeCDU.instCDUFunctorLift _ _

private noncomputable def ceCollapseAlpha :
    ∀ a : (dagSig ceDAG).Obj, ceBN.toCDUFunctor.obj (FreeCDU.of (S := dagSig ceDAG) a) ⟶
      ceCollapseFunctor.obj (FreeCDU.of (S := dagSig ceDAG) a) := fun a ↦
  match (a : CeNode) with
  | .Z => ε[CeBit]
  | .U | .X | .Y => 𝟙 CeBit

private lemma ceMap_indep_of_Z
    {g : synOf ceDAG .Z ⊗ synOf ceDAG .X ⟶ synOf ceDAG .Y}
    (hg : FreeCDU.AvoidsCoupon (S := dagSig ceDAG) (· ≠ .X) g) :
    (ceBN.toCDUFunctor.map g).toMat.val (1 : Fin 2) ((0 : Fin 2), (0 : Fin 2)) =
      (ceBN.toCDUFunctor.map g).toMat.val (1 : Fin 2) ((1 : Fin 2), (0 : Fin 2)) := by
  have hnat := FreeCDU.map_comp_wordHom_of_avoids
    (F := ceBN.toCDUFunctor) (G := ceCollapseFunctor)
    (α := ceCollapseAlpha) (P := (· ≠ .X))
    (fun (v : CeNode) (hv : v ≠ .X) ↦ by
      cases v with
      | U =>
        have hL : ceBN.toCDUFunctor.map (FreeCDU.coupon (S := dagSig ceDAG) CeNode.U) =
            ceBN.cpt .U :=
          (ceBN.toCDUFunctor_map_coupon .U).trans (Category.id_comp _)
        have hR : ceCollapseFunctor.map (FreeCDU.coupon (S := dagSig ceDAG) CeNode.U) =
            ceBN.cpt .U :=
          FreeCDU.lift_map_coupon (S := dagSig ceDAG) ceCollapseObj _ CeNode.U
        have hwT : FreeCDU.wordHom ceBN.toCDUFunctor ceCollapseFunctor ceCollapseAlpha
            ((dagSig ceDAG).tgt CeNode.U) = 𝟙 CeBit := rfl
        have hwS : FreeCDU.wordHom ceBN.toCDUFunctor ceCollapseFunctor ceCollapseAlpha
            ((dagSig ceDAG).src CeNode.U) = 𝟙 (𝟙_ FinStoch.{0}) :=
          Category.id_comp _
        exact (congrArg₂ (· ≫ ·) hL hwT).trans
          ((Category.comp_id _).trans
            ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) hwS.symm hR.symm)))
      | Z => exact hom_to_subsingleton_eq (inferInstanceAs (Subsingleton PUnit)) _ _
      | X => exact absurd rfl hv
      | Y =>
        have hL : ceBN.toCDUFunctor.map (FreeCDU.coupon (S := dagSig ceDAG) CeNode.Y) =
            ceBN.cpt .Y :=
          (ceBN.toCDUFunctor_map_coupon .Y).trans (Category.id_comp _)
        have hR : ceCollapseFunctor.map (FreeCDU.coupon (S := dagSig ceDAG) CeNode.Y) =
            ceBN.cpt .Y :=
          FreeCDU.lift_map_coupon (S := dagSig ceDAG) ceCollapseObj _ CeNode.Y
        have hwT : FreeCDU.wordHom ceBN.toCDUFunctor ceCollapseFunctor ceCollapseAlpha
            ((dagSig ceDAG).tgt CeNode.Y) = 𝟙 CeBit := rfl
        have hwS : FreeCDU.wordHom ceBN.toCDUFunctor ceCollapseFunctor ceCollapseAlpha
            ((dagSig ceDAG).src CeNode.Y) = 𝟙 (CeBit ⊗ CeBit) := by
          change 𝟙 (CeBit ⊗ CeBit) ≫ (𝟙 CeBit ⊗ₘ 𝟙 CeBit) ≫ 𝟙 (CeBit ⊗ CeBit) = _
          simp
        exact (congrArg₂ (· ≫ ·) hL hwT).trans
          ((Category.comp_id _).trans
            ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) hwS.symm hR.symm))))
    (fun (a : CeNode) ↦ by
      cases a with
      | Z => exact hom_to_subsingleton_eq (inferInstanceAs (Subsingleton (PUnit × PUnit))) _ _
      | U | X | Y =>
        change Δ[CeBit] ≫ (𝟙 CeBit ⊗ₘ 𝟙 CeBit) = 𝟙 CeBit ≫ Δ[CeBit]
        simp)
    (fun (a : CeNode) ↦ by
      cases a with
      | Z => exact hom_to_subsingleton_eq (inferInstanceAs (Subsingleton PUnit)) _ _
      | U | X | Y =>
        change ε[CeBit] = 𝟙 CeBit ≫ ε[CeBit]
        simp)
    (fun (a : CeNode) ↦ by
      cases a with
      | Z => exact hom_to_subsingleton_eq (inferInstanceAs (Subsingleton PUnit)) _ _
      | U | X | Y =>
        change CDUCategory.uniform CeBit ≫ 𝟙 CeBit = CDUCategory.uniform CeBit
        simp)
    hg
  have hdom : FreeCDU.wordHom ceBN.toCDUFunctor ceCollapseFunctor ceCollapseAlpha
      (synOf ceDAG .Z ⊗ synOf ceDAG .X).as.as = ε[CeBit] ⊗ₘ 𝟙 CeBit := by
    change 𝟙 (CeBit ⊗ CeBit) ≫ (ε[CeBit] ⊗ₘ 𝟙 CeBit) ≫ 𝟙 (𝟙_ FinStoch.{0} ⊗ CeBit) = _
    rw [Category.id_comp, Category.comp_id]
  have hcod : FreeCDU.wordHom ceBN.toCDUFunctor ceCollapseFunctor ceCollapseAlpha
      (synOf ceDAG .Y).as.as = 𝟙 CeBit := rfl
  have hnat' : ceBN.toCDUFunctor.map g = (ε[CeBit] ⊗ₘ 𝟙 CeBit) ≫ ceCollapseFunctor.map g := by
    refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hcod.symm)).trans ?_
    exact hnat.trans (congrArg (· ≫ _) hdom)
  have heval : ∀ (h : 𝟙_ FinStoch.{0} ⊗ CeBit ⟶ CeBit) (z : CeBit),
      ((ε[CeBit] ⊗ₘ 𝟙 CeBit) ≫ h).toMat.val (1 : Fin 2) (z, (0 : Fin 2)) =
        h.toMat.val (1 : Fin 2) (PUnit.unit, (0 : Fin 2)) := fun h z ↦ by
    rw [comp_tensor_val, Fintype.sum_unique,
      Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]
    have hx : ∀ x' : CeBit,
        h.toMat.val (1 : Fin 2) (PUnit.unit, x') *
            (ε[CeBit] ⊗ₘ 𝟙 CeBit).toMat.val (PUnit.unit, x') (z, (0 : Fin 2)) =
          if x' = 0 then h.toMat.val (1 : Fin 2) (PUnit.unit, 0)
          else 0 := fun x' ↦ by
      rw [FinStoch.tensorHom_toMat, MatNNReal.tensorHom_val, FinStoch.counit_toMat,
        MatNNReal.counit_val, one_mul, FinStoch.id_val]
      by_cases hx' : x' = 0
      · subst hx'; simp
      · simp [hx']
    change (∑ x' : Fin 2, _) = _
    rw [Fin.sum_univ_two, hx 0, hx 1]; simp
  have h0 := (congrArg
    (fun (m : CeBit ⊗ CeBit ⟶ CeBit) ↦ m.toMat.val (1 : Fin 2) ((0 : Fin 2), (0 : Fin 2)))
    hnat').trans (heval (ceCollapseFunctor.map g) 0)
  have h1 := (congrArg
    (fun (m : CeBit ⊗ CeBit ⟶ CeBit) ↦ m.toMat.val (1 : Fin 2) ((1 : Fin 2), (0 : Fin 2)))
    hnat').trans (heval (ceCollapseFunctor.map g) 1)
  exact h0.trans h1.symm

/-- **Counterexample to the Unguarded Semi-Markovian Converse** (`causal-strings.tex:1298-1304`):
1. `ceDAG` (`U → Z, U → Y, Z → X, X → Y`) is semi-Markovian and has **no** confounding path from
   `.X` to any child of `.X` (`NoConfoundingPathToChild ceDAG ceObs .X`).
2. Yet `ceDAG` admits **no** combinatorial `SynXObsPartition` around `.X`.
3. Moreover, on the full-support binary network `ceBN`, **no** syntactic decomposition
   `synXDiagram ceDAG .X f₁ g f₂` (for any latent wire `D : Syn ceDAG` and coupon-`.X`-avoiding
   morphisms `f₁, g, f₂`) can represent `ceObsState`. -/
theorem semiMarkovian_noConfoundingPath_counterexample :
    IsSemiMarkovian ceDAG ceObs ∧
    NoConfoundingPathToChild ceDAG ceObs .X ∧
    ¬ Nonempty (SynXObsPartition ceDAG ceObs .X) ∧
    ¬ ∃ (D : Syn ceDAG)
        (f₁ : 𝟙_ (Syn ceDAG) ⟶
          synOf ceDAG .Z ⊗ wordEval (synOf ceDAG) (ceDAG.parents .X) ⊗ D)
        (g : synOf ceDAG .Z ⊗ synOf ceDAG .X ⟶ synOf ceDAG .Y)
        (f₂ : synOf ceDAG .Y ⊗ D ⟶ 𝟙_ (Syn ceDAG)),
        FreeCDU.AvoidsCoupon (S := dagSig ceDAG) (· ≠ .X) f₁ ∧
        FreeCDU.AvoidsCoupon (S := dagSig ceDAG) (· ≠ .X) g ∧
        FreeCDU.AvoidsCoupon (S := dagSig ceDAG) (· ≠ .X) f₂ ∧
        ceBN.toCDUFunctor.map (synXDiagram ceDAG .X f₁ g f₂) = ceObsState := by
  have hsm : IsSemiMarkovian ceDAG ceObs := by
    intro u hu
    cases u with
    | U =>
      refine ⟨by simp, .Z, .Y, by decide, trivial, trivial, fun v ↦ ?_⟩
      cases v <;> simp
    | Z | X | Y => exact absurd trivial hu
  have hno_X_conf : ∀ z : CeNode, HasConfoundingPath ceDAG ceObs .X z → False := by
    intro z hz
    induction hz with
    | single h =>
      rcases h with ⟨_, _, _, u, hu, huX, _⟩
      cases u with
      | U => simp at huX
      | Z | X | Y => exact hu trivial
    | tail _ _ ih => exact ih
  have hno_path : NoConfoundingPathToChild ceDAG ceObs .X :=
    fun y _ hpath ↦ hno_X_conf y hpath
  have hno_part : ¬ Nonempty (SynXObsPartition ceDAG ceObs .X) := by
    rintro ⟨P⟩
    have hY : P.loc .Y = .mid :=
      P.obs_child_target .Y trivial (by simp)
    have hconf_YZ : confoundedAdj ceDAG ceObs .Y .Z :=
      ⟨trivial, trivial, by decide, .U, id, by simp, by simp⟩
    have hZ_mid : P.loc .Z = .mid := synXObsPartition_mid_closed_confounded P hconf_YZ hY
    have hZ_pre : P.loc .Z = .pre := P.parent_target .Z (by simp)
    rw [hZ_mid] at hZ_pre
    cases hZ_pre
  refine ⟨hsm, hno_path, hno_part, ?_⟩
  rintro ⟨D, f₁, g, f₂, hf₁, hg, hf₂, hmap⟩
  have hω : FinStoch.FullSupport (ceBN.toCDUFunctor.map (synXDiagram ceDAG .X f₁ g f₂)) :=
    hmap.symm ▸ ceObsState_fullSupport
  have hsnd := (thm_single_intervention_bn ceBN .X hf₁ hg hf₂ hω).2.1
  have hindep := ceMap_indep_of_Z hg
  let ωCore := ceObsState ≫ (α_ CeBit CeBit (CeBit ⊗ 𝟙_ FinStoch.{0})).inv
  have hCore : FinStoch.FullSupport ωCore := fullSupport_assoc_inv ceObsState_fullSupport
  have hg_eq : combDisintSndB
      (ceBN.toCDUFunctor.map (synXDiagram ceDAG .X f₁ g f₂) ≫
        (α_ CeBit CeBit (CeBit ⊗ 𝟙_ FinStoch.{0})).inv)
      (fullSupport_assoc_inv hω) =
      combDisintSndB ωCore hCore := by
    congr 1
    exact congrArg (· ≫ _) hmap
  have hg_comb : ceBN.toCDUFunctor.map g = combDisintSndB ωCore hCore :=
    hsnd.symm.trans hg_eq
  have h00 := congrArg
    (fun (m : CeBit ⊗ CeBit ⟶ CeBit) ↦ m.toMat.val (1 : Fin 2) ((0 : Fin 2), (0 : Fin 2))) hg_comb
  have h10 := congrArg
    (fun (m : CeBit ⊗ CeBit ⟶ CeBit) ↦ m.toMat.val (1 : Fin 2) ((1 : Fin 2), (0 : Fin 2))) hg_comb
  have hindep' :
      (combDisintSndB ωCore hCore).toMat.val (1 : Fin 2) ((0 : Fin 2), (0 : Fin 2)) =
        (combDisintSndB ωCore hCore).toMat.val (1 : Fin 2) ((1 : Fin 2), (0 : Fin 2)) :=
    h00.symm.trans (hindep.trans h10)
  have hval : ∀ z : CeBit,
      (combDisintSndB ωCore hCore).toMat.val (1 : Fin 2) (z, (0 : Fin 2)) =
        ωCore.toMat.val ((z, (0 : Fin 2)), ((1 : Fin 2), PUnit.unit)) PUnit.unit /
          (ωCore.toMat.val ((z, (0 : Fin 2)), ((0 : Fin 2), PUnit.unit)) PUnit.unit +
            ωCore.toMat.val ((z, (0 : Fin 2)), ((1 : Fin 2), PUnit.unit)) PUnit.unit) :=
    fun z ↦ by
      rw [combDisintSndB_val, FinStoch.combMarginalAB_val, FinStoch.marginalFst_val]
      refine congrArg₂ (· / ·) ?_ ?_
      · rw [Fintype.sum_unique, Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]
      · refine (Fintype.sum_prod_type _).trans ?_
        change (∑ y : Fin 2, ∑ u : ↥(𝟙_ FinStoch.{0}), _) = _
        rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique,
          Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]
  have hcore_entry : ∀ (z x y : CeBit),
      ωCore.toMat.val ((z, x), (y, PUnit.unit)) PUnit.unit =
        ceObsState.toMat.val (z, (x, (y, PUnit.unit))) PUnit.unit := fun z x y ↦ by
    dsimp only [ωCore]
    rw [finStoch_associator_inv_eq_ofEquiv, FinStoch.comp_toMat, FinStoch.ofEquiv_toMat,
      MatNNReal.comp_ofEquiv_val]
    rfl
  rw [hval 0, hval 1, hcore_entry, hcore_entry, hcore_entry, hcore_entry,
    ceObsState_val, ceObsState_val, ceObsState_val, ceObsState_val] at hindep'
  simp only [Fin.sum_univ_two, ceWeight_eval] at hindep'
  norm_num at hindep'

end SemiMarkovian

end Papers.arxiv_1811_08338

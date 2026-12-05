module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Akang Wang,
   Chrysanthos E. Gounaris, "A Scenario Decomposition Algorithm for Strategic Time Window
   Assignment Vehicle Routing Problems", arXiv:1806.03220v2, https://arxiv.org/abs/1806.03220,
   DOI: https://doi.org/10.1016/j.trb.2018.09.008. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1806_03220.Defs
public import Papers.arxiv_1806_03220.PathDisjunctions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Count
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Set Partitioning Formulation, Tournament Cuts, Non-Elementary Routes, and Route Enumeration

Formalizes Section 5.1 of Subramanyam, Wang, and Gounaris (`arXiv:1806.03220v2`,
*Transportation Research Part B: Methodological* 117:296–317, 2018) under standard Lean axioms:
arc reduction from forbidden paths, single-route decomposition of feasible route sets into the
elementary route family `Ω`, the set partitioning model Eq. (9) in standard path-elimination and
tournament forms, exact equivalence with `VRPTWFP`, strict LP dominance of tournament cuts,
non-elementary (`ng`-route) relaxations, and the reduced-cost route enumeration theorem
(`paper.tex`, Section 5.1, Eq. (9), Footnote 3).
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

/-! ### Path Arcs and Transitive Closure -/

/-- Ordered list of consecutive directed customer arcs along a customer path `π`, of length
`π.length - 1`. -/
def pathArcs {C : Type*} : List C → List (C × C)
  | [] | [_] => []
  | u :: v :: rest => (u, v) :: pathArcs (v :: rest)

@[simp] theorem pathArcs_nil {C : Type*} : pathArcs ([] : List C) = [] := rfl
@[simp] theorem pathArcs_singleton {C : Type*} (u : C) : pathArcs [u] = [] := rfl
@[simp] theorem pathArcs_cons_cons {C : Type*} (u v : C) (rest : List C) :
    pathArcs (u :: v :: rest) = (u, v) :: pathArcs (v :: rest) := rfl

theorem pathArcs_length {C : Type*} : ∀ π : List C, (pathArcs π).length = π.length - 1
  | [] | [_] => rfl
  | _ :: v :: rest => by simp [pathArcs_length (v :: rest)]

theorem mem_pathArcs_fst {C : Type*} : ∀ {π : List C} {u v : C}, (u, v) ∈ pathArcs π → u ∈ π
  | [], _, _, h | [_], _, _, h => by simp at h
  | a :: _ :: _, _, _, h => by
      rcases List.mem_cons.mp h with heq | h'
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (mem_pathArcs_fst h')

theorem mem_pathArcs_snd {C : Type*} : ∀ {π : List C} {u v : C}, (u, v) ∈ pathArcs π → v ∈ π
  | [], _, _, h | [_], _, _, h => by simp at h
  | a :: _ :: _, _, _, h => by
      rcases List.mem_cons.mp h with heq | h'
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem a (mem_pathArcs_snd h')

theorem isChain_iff_forall_mem_pathArcs {C : Type*} {R : C → C → Prop} :
    ∀ {π : List C}, π.IsChain R ↔ ∀ e ∈ pathArcs π, R e.1 e.2
  | [] | [_] => by simp
  | _ :: v :: rest => by
      simp only [List.isChain_cons_cons, pathArcs_cons_cons, List.mem_cons, forall_eq_or_imp,
        isChain_iff_forall_mem_pathArcs (π := v :: rest)]

theorem mem_pathArcs_iff_infix {C : Type*} {u v : C} :
    ∀ {r : List C}, (u, v) ∈ pathArcs r ↔ [u, v] <:+: r
  | [] => by simp
  | [_] => ⟨fun h ↦ by simp at h, fun h ↦ by have := h.length_le; simp at this⟩
  | a :: b :: rest =>
      ⟨fun h ↦ (List.mem_cons.mp h).elim
          (fun heq ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨[], rest, rfl⟩)
          (fun h' ↦ let ⟨s, t, hst⟩ := mem_pathArcs_iff_infix.mp h'
            ⟨a :: s, t, by simpa using congrArg (a :: ·) hst⟩),
       fun ⟨s, t, hst⟩ ↦ match s with
        | [] => by
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
            rcases hst with ⟨rfl, rfl, _⟩; exact List.mem_cons_self
        | _ :: xs => by
            simp only [List.cons_append, List.cons.injEq] at hst
            exact List.mem_cons_of_mem (a, b) (mem_pathArcs_iff_infix.mpr ⟨xs, t, hst.2⟩)⟩

private theorem pathArcs_subset_of_infix {C : Type*} {π r : List C} (hinf : π <:+: r)
    {e : C × C} (he : e ∈ pathArcs π) : e ∈ pathArcs r :=
  mem_pathArcs_iff_infix.mpr ((mem_pathArcs_iff_infix.mp he).trans hinf)

private theorem chainArcs_eq_map_pathArcs_append {C : Type*} :
    ∀ (c : C) (cs : List C),
      chainArcs c cs = (pathArcs (c :: cs)).map (fun e ↦ (some e.1, some e.2)) ++
        [(some ((c :: cs).getLast (List.cons_ne_nil c cs)), none)]
  | _, [] => rfl
  | c, d :: rest => by
      simp only [chainArcs, pathArcs_cons_cons, List.map_cons, List.cons_append,
        List.getLast_cons_cons]
      exact congrArg ((some c, some d) :: ·) (chainArcs_eq_map_pathArcs_append d rest)

theorem mem_routeArcs_some_iff {C : Type*} {r : List C} {u v : C} :
    (some u, some v) ∈ routeArcs r ↔ (u, v) ∈ pathArcs r := by
  cases r with
  | nil => simp
  | cons c cs =>
    change (some u, some v) ∈ (none, some c) :: chainArcs c cs ↔ _
    rw [chainArcs_eq_map_pathArcs_append]; simp

/-- Transitive closure of a customer path `π = (v_1, ..., v_p)`, consisting of all ordered pairs
`(v_k, v_l)` with `k < l`. -/
def pathTransitiveClosure {C : Type*} : List C → List (C × C)
  | [] => []
  | u :: rest => rest.map (fun v ↦ (u, v)) ++ pathTransitiveClosure rest

@[simp] theorem pathTransitiveClosure_nil {C : Type*} :
    pathTransitiveClosure ([] : List C) = [] := rfl

@[simp] theorem pathTransitiveClosure_cons {C : Type*} (u : C) (rest : List C) :
    pathTransitiveClosure (u :: rest) =
      rest.map (fun v ↦ (u, v)) ++ pathTransitiveClosure rest := rfl

/-- Characterization of membership in `pathTransitiveClosure π`: `(u, v)` belongs to the
transitive closure of `π` if and only if `u` appears strictly before `v` in `π`. -/
theorem mem_pathTransitiveClosure_iff {C : Type*} :
    ∀ {π : List C} {u v : C},
      (u, v) ∈ pathTransitiveClosure π ↔
        ∃ k l, k < l ∧ ∃ (hk : k < π.length) (hl : l < π.length), π[k] = u ∧ π[l] = v
  | [], _, _ => by simp
  | _ :: rest, _, _ => by
      rw [pathTransitiveClosure_cons, List.mem_append, List.mem_map,
        mem_pathTransitiveClosure_iff (π := rest)]
      constructor
      · rintro (⟨w, hw, heq⟩ | ⟨k, l, hkl, hk, hl, hku, hlv⟩)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases List.mem_iff_getElem.mp hw with ⟨l, hl, rfl⟩
          exact ⟨0, l + 1, Nat.zero_lt_succ l, Nat.zero_lt_succ _, Nat.succ_lt_succ hl, rfl, rfl⟩
        · exact ⟨k + 1, l + 1, Nat.succ_lt_succ hkl, Nat.succ_lt_succ hk, Nat.succ_lt_succ hl,
            hku, hlv⟩
      · rintro ⟨k, l, hkl, hk, hl, hku, hlv⟩
        match k, l with
        | _, 0 => omega
        | 0, l' + 1 =>
          have hl' : l' < rest.length := Nat.lt_of_succ_lt_succ hl
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hku hlv
          exact Or.inl ⟨rest[l']'hl', List.getElem_mem hl', Prod.ext hku hlv⟩
        | k' + 1, l' + 1 =>
          exact Or.inr ⟨k', l', Nat.lt_of_succ_lt_succ hkl, Nat.lt_of_succ_lt_succ hk,
            Nat.lt_of_succ_lt_succ hl, hku, hlv⟩

/-- Every consecutive arc of `π` belongs to `pathTransitiveClosure π`. -/
theorem pathArcs_subset_pathTransitiveClosure {C : Type*} :
    ∀ {π : List C} {e : C × C}, e ∈ pathArcs π → e ∈ pathTransitiveClosure π
  | [], _, h | [_], _, h => by simp at h
  | a :: v :: _, _, h => by
      rw [pathTransitiveClosure_cons, List.mem_append]
      exact (List.mem_cons.mp h).elim
        (fun heq ↦ Or.inl (List.mem_map.mpr ⟨v, List.mem_cons_self, heq.symm⟩))
        (fun h' ↦ Or.inr (pathArcs_subset_pathTransitiveClosure h'))

/-! ### Arc Reduction Using Forbidden Paths -/

/-- Routing network obtained from `θ` by deleting the directed arc `(u, v)` from `θ.graph` while
leaving all other operational parameters unchanged. -/
def removeArc {C : Type*} (θ : RoutingNetwork C) (u v : Option C) : RoutingNetwork C :=
  { θ with graph := ⟨fun x y ↦ θ.graph.Adj x y ∧ ¬ (x = u ∧ y = v)⟩ }

theorem removeArc_pathTravelTime {C : Type*} (θ : RoutingNetwork C) (u v : Option C) :
    ∀ π : List C, pathTravelTime (removeArc θ u v) π = pathTravelTime θ π
  | [] | [_] => rfl
  | _ :: y :: rest => by simp [removeArc_pathTravelTime θ u v (y :: rest)]; rfl

/-- Deleting arc `(i, j)` for a forbidden path `(i, j, d) ∈ F` whose threshold is at most the
direct arc traversal time `t_{ij} + u_i` preserves the feasible route sets of `VRPTWFP`. -/
theorem removeArc_preserves_feasibleRouteSetsFP {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)} {fp : ForbiddenPath C}
    (hfp : fp ∈ F)
    (hd : fp.threshold ≤ θ.travelTime (some fp.source) (some fp.target) +
      θ.serviceTime fp.source) :
    feasibleRouteSetsFP (removeArc θ (some fp.source) (some fp.target)) τ F =
      feasibleRouteSetsFP θ τ F := by
  let θ' := removeArc θ (some fp.source) (some fp.target)
  ext R
  rw [mem_feasibleRouteSetsFP_iff, mem_feasibleRouteSetsFP_iff,
    mem_feasibleRouteSets_iff, mem_feasibleRouteSets_iff]
  constructor
  · rintro ⟨⟨hR, harr⟩, hsat⟩
    refine ⟨⟨⟨fun r hr ↦ ?_, hR.2.1, hR.2.2⟩, harr⟩, fun g hg π hπ ⟨r, hr, hinf⟩ ↦ ?_⟩
    · rcases hR.1 r hr with ⟨hne, hnd, harcs, hdem⟩
      exact ⟨hne, hnd, fun e he ↦ (harcs e he).1, hdem⟩
    · have hchain' : π.IsChain (fun u v ↦ θ'.graph.Adj (some u) (some v)) :=
        isChain_iff_forall_mem_pathArcs.mpr fun e he ↦
          (hR.1 r hr).2.2.1 (some e.1, some e.2)
            (mem_routeArcs_some_iff.mpr (pathArcs_subset_of_infix hinf he))
      rw [← removeArc_pathTravelTime θ (some fp.source) (some fp.target) π]
      exact hsat g hg π ⟨⟨hπ.1.1, hπ.1.2.1, hchain'⟩, hπ.2.1, hπ.2.2⟩ ⟨r, hr, hinf⟩
  · rintro ⟨⟨hR, harr⟩, hsat⟩
    refine ⟨⟨⟨fun r hr ↦ ?_, hR.2.1, hR.2.2⟩, harr⟩, fun g hg π hπ' hcont ↦ ?_⟩
    · rcases hR.1 r hr with ⟨hne, hnd, harcs, hdem⟩
      refine ⟨hne, hnd, fun e he ↦ ⟨harcs e he, fun ⟨h1, h2⟩ ↦ ?_⟩, hdem⟩
      have heq : e = (some fp.source, some fp.target) := Prod.ext h1 h2; subst heq
      have hlt := hsat fp hfp [fp.source, fp.target]
        ⟨⟨by simp, by simp [fp.ne], by simpa using harcs _ he⟩, rfl, rfl⟩
        ⟨r, hr, mem_pathArcs_iff_infix.mp (mem_routeArcs_some_iff.mp he)⟩
      simp only [pathTravelTime_cons_cons, pathTravelTime_singleton, add_zero] at hlt; linarith
    · have hchain : π.IsChain (fun u v ↦ θ.graph.Adj (some u) (some v)) :=
        isChain_iff_forall_mem_pathArcs.mpr fun e he ↦
          ((isChain_iff_forall_mem_pathArcs.mp hπ'.1.2.2) e he).1
      rw [removeArc_pathTravelTime]
      exact hsat g hg π ⟨⟨hπ'.1.1, hπ'.1.2.1, hchain⟩, hπ'.2.1, hπ'.2.2⟩ hcont

/-- Arc reduction preserves the optimal objective value of `VRPTWFP`. -/
theorem removeArc_preserves_vrptwfpOptVal {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)} {fp : ForbiddenPath C}
    (hfp : fp ∈ F)
    (hd : fp.threshold ≤ θ.travelTime (some fp.source) (some fp.target) +
      θ.serviceTime fp.source) :
    vrptwfpOptVal (removeArc θ (some fp.source) (some fp.target)) τ F = vrptwfpOptVal θ τ F := by
  change sInf ((fun R ↦ (routeSetCost _ R : EReal)) '' feasibleRouteSetsFP _ τ F) =
    sInf ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSetsFP θ τ F)
  rw [removeArc_preserves_feasibleRouteSetsFP hfp hd]; rfl

/-- If every simple `i`–`j` path in `θ.graph` has travel time at least `d` for some
`(i, j, d) ∈ F`, then removing arc `(i, j)` preserves the feasible route sets of `VRPTWFP`. -/
theorem removeArc_preserves_feasibleRouteSetsFP_of_shortestPath {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)} {fp : ForbiddenPath C}
    (hfp : fp ∈ F)
    (hshort : ∀ π, IsPathBetween θ fp.source fp.target π → fp.threshold ≤ pathTravelTime θ π) :
    feasibleRouteSetsFP (removeArc θ (some fp.source) (some fp.target)) τ F =
      feasibleRouteSetsFP θ τ F := by
  by_cases hadj : θ.graph.Adj (some fp.source) (some fp.target)
  · have hd := hshort [fp.source, fp.target]
      ⟨⟨by simp, by simp [fp.ne], by simpa using hadj⟩, rfl, rfl⟩
    simp only [pathTravelTime_cons_cons, pathTravelTime_singleton, add_zero] at hd
    exact removeArc_preserves_feasibleRouteSetsFP hfp hd
  · have hEq : removeArc θ (some fp.source) (some fp.target) = θ := by
      ext x y
      · simp only [removeArc, and_iff_left_iff_imp]; rintro hxy ⟨rfl, rfl⟩; exact hadj hxy
      all_goals rfl
    rw [hEq]

/-- Shortest-path arc reduction preserves the optimal objective value of `VRPTWFP`. -/
theorem removeArc_preserves_vrptwfpOptVal_of_shortestPath {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)} {fp : ForbiddenPath C}
    (hfp : fp ∈ F)
    (hshort : ∀ π, IsPathBetween θ fp.source fp.target π → fp.threshold ≤ pathTravelTime θ π) :
    vrptwfpOptVal (removeArc θ (some fp.source) (some fp.target)) τ F = vrptwfpOptVal θ τ F := by
  change sInf ((fun R ↦ (routeSetCost _ R : EReal)) '' feasibleRouteSetsFP _ τ F) =
    sInf ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSetsFP θ τ F)
  rw [removeArc_preserves_feasibleRouteSetsFP_of_shortestPath hfp hshort]; rfl

/-! ### Elementary Feasible Route Family and Single-Route Decomposition -/

/-- Elementary vehicle route feasible with respect to graph arcs, vehicle capacity, and time
windows `τ`. -/
def IsFeasibleElementaryRoute {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (r : List C) : Prop :=
  IsElementaryRoute θ r ∧
    ∃ a : C → ℝ, (∀ i ∈ r, 0 ≤ a i ∧ a i ∈ τ i) ∧ RouteArrivalFeasible θ r a

private theorem routeArrivalFeasible_congr {C : Type*} {θ : RoutingNetwork C} {r : List C}
    {a₁ a₂ : C → ℝ} (h : ∀ i ∈ r, a₁ i = a₂ i) :
    RouteArrivalFeasible θ r a₁ ↔ RouteArrivalFeasible θ r a₂ := by
  cases r with
  | nil => simp
  | cons c cs =>
    have hchain : (c :: cs).IsChain
        (fun u v ↦ a₁ u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a₁ v) ↔
        (c :: cs).IsChain
        (fun u v ↦ a₂ u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a₂ v) := by
      rw [isChain_iff_forall_mem_pathArcs, isChain_iff_forall_mem_pathArcs]
      exact forall₂_congr fun ⟨u, v⟩ he ↦ by
        rw [h u (mem_pathArcs_fst he), h v (mem_pathArcs_snd he)]
    change (_ ≤ a₁ c ∧ _ ∧ a₁ _ ≤ _) ↔ (_ ≤ a₂ c ∧ _ ∧ a₂ _ ≤ _)
    rw [h c List.mem_cons_self, h _ (List.getLast_mem _), hchain]

private theorem eq_route_of_mem_flatten_nodup {C : Type*} :
    ∀ {R : List (List C)}, R.flatten.Nodup →
      ∀ {r₁ r₂ : List C}, r₁ ∈ R → r₂ ∈ R → ∀ {c : C}, c ∈ r₁ → c ∈ r₂ → r₁ = r₂
  | [], _, _, _, hr₁, _, _, _, _ => by cases hr₁
  | _ :: _, hflat, r₁, r₂, hr₁, hr₂, c, hc₁, hc₂ => by
      rw [List.flatten_cons, List.nodup_append] at hflat
      rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;>
      rcases List.mem_cons.mp hr₂ with rfl | hr₂'
      · rfl
      · exact (hflat.2.2 c hc₁ c (List.mem_flatten.mpr ⟨r₂, hr₂', hc₂⟩) rfl).elim
      · exact (hflat.2.2 c hc₂ c (List.mem_flatten.mpr ⟨r₁, hr₁', hc₁⟩) rfl).elim
      · exact eq_route_of_mem_flatten_nodup hflat.2.1 hr₁' hr₂' hc₁ hc₂

/-- Single-route decomposition of feasible route sets: whenever every customer time window has
nonnegative upper endpoint, a route set is VRPTW-feasible if and only if it is a valid route set
and each constituent route is independently feasible with respect to capacity and time windows. -/
theorem mem_feasibleRouteSets_iff_forall_routes {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} (hτ : ∀ i, 0 ≤ (τ i).snd) {R : List (List C)} :
    R ∈ feasibleRouteSets θ τ ↔
      IsRouteSetFor θ R ∧ ∀ r ∈ R, IsFeasibleElementaryRoute θ τ r := by
  classical
  rw [mem_feasibleRouteSets_iff]
  constructor
  · rintro ⟨hR, a, ha⟩
    exact ⟨hR, fun r hr ↦ ⟨hR.1 r hr, a, fun i _ ↦ ⟨ha.1 i, ha.2.1 i⟩, ha.2.2 r hr⟩⟩
  · rintro ⟨hR, hroutes⟩
    choose arr harr using fun r : { r // r ∈ R } ↦ (hroutes r.1 r.2).2
    let a : C → ℝ := fun i ↦
      if h : ∃ r : { r // r ∈ R }, i ∈ r.1 then arr h.choose i else max 0 (τ i).fst
    refine ⟨hR, a, fun i ↦ ?_, fun i ↦ ?_, fun r hr ↦ ?_⟩
    · dsimp only [a]; split_ifs with h
      · exact ((harr h.choose).1 i h.choose_spec).1
      · exact le_max_left 0 (τ i).fst
    · dsimp only [a]; split_ifs with h
      · exact ((harr h.choose).1 i h.choose_spec).2
      · exact ⟨le_max_right 0 (τ i).fst, max_le (hτ i) (τ i).fst_le_snd⟩
    · refine (routeArrivalFeasible_congr (a₁ := arr ⟨r, hr⟩) (a₂ := a) ?_).mp (harr ⟨r, hr⟩).2
      intro i hi
      have hex : ∃ s : { s // s ∈ R }, i ∈ s.1 := ⟨⟨r, hr⟩, hi⟩
      simp only [a, hex, ↓reduceDIte]
      have heq : hex.choose = ⟨r, hr⟩ :=
        Subtype.ext (eq_route_of_mem_flatten_nodup hR.2.1 hex.choose.2 hr hex.choose_spec hi)
      rw [heq]

/-- For a finite customer type `C`, the family of feasible elementary routes is finite. -/
theorem finite_isFeasibleElementaryRoute {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    { r : List C | IsFeasibleElementaryRoute θ τ r }.Finite := by
  classical
  have : Fintype C := Fintype.ofFinite C
  let U : Set (List C) :=
    ⋃ k : Fin (Fintype.card C + 1), (fun v : Fin k.1 → C ↦ List.ofFn v) '' Set.univ
  have hU : U.Finite := Set.finite_iUnion fun _ ↦ Set.toFinite _
  refine hU.subset fun r hr ↦ ?_
  have hlen : r.length ≤ Fintype.card C := by
    rw [← List.toFinset_card_of_nodup hr.1.2.1]; exact Finset.card_le_univ _
  refine Set.mem_iUnion.mpr ⟨⟨r.length, Nat.lt_succ_of_le hlen⟩, fun i ↦ r[i.1], trivial, ?_⟩
  ext j; by_cases hj : j < r.length <;> simp [hj]

/-- Finite set `Ω` of all feasible elementary vehicle routes for `θ` and `τ`. -/
noncomputable def elemRoutesFinset {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) : Finset (List C) :=
  (finite_isFeasibleElementaryRoute θ τ).toFinset

@[simp] theorem mem_elemRoutesFinset_iff {C : Type*} [Finite C] {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {r : List C} :
    r ∈ elemRoutesFinset θ τ ↔ IsFeasibleElementaryRoute θ τ r :=
  Set.Finite.mem_toFinset _

/-- Number of times `λ_{ir}` that customer `i` is visited in route `r`. -/
def routeVisitCount {C : Type*} [DecidableEq C] (r : List C) (i : C) : ℝ := (r.count i : ℝ)

theorem routeVisitCount_nonneg {C : Type*} [DecidableEq C] (r : List C) (i : C) :
    0 ≤ routeVisitCount r i := Nat.cast_nonneg _

/-- Number of times `η_{uvr}` that customer-to-customer arc `(u, v)` is traversed by route `r`. -/
def routeArcCount {C : Type*} [DecidableEq C] (r : List C) (u v : C) : ℝ :=
  ((routeArcs r).count (some u, some v) : ℝ)

theorem routeArcCount_nonneg {C : Type*} [DecidableEq C] (r : List C) (u v : C) :
    0 ≤ routeArcCount r u v := Nat.cast_nonneg _

theorem routeArcCount_eq_pathArcs_count {C : Type*} [DecidableEq C] (r : List C) (u v : C) :
    routeArcCount r u v = ((pathArcs r).count (u, v) : ℝ) := by
  unfold routeArcCount; congr 1
  cases r with
  | nil => rfl
  | cons c cs =>
    change ((none, some c) :: chainArcs c cs).count (some u, some v) = _
    rw [chainArcs_eq_map_pathArcs_append, List.count_cons, List.count_append,
      List.count_singleton]
    simp only [beq_iff_eq, Prod.mk.injEq, reduceCtorEq, false_and, and_false, ↓reduceIte,
      add_zero]
    exact List.count_map_of_injective (l := pathArcs (c :: cs))
      (f := fun e : C × C ↦ (some e.1, some e.2))
      (fun _ _ h ↦ Prod.ext (Option.some.inj (Prod.mk.inj h).1)
        (Option.some.inj (Prod.mk.inj h).2)) (u, v)

private theorem pathArcs_nodup_of_nodup {C : Type*} :
    ∀ {r : List C}, r.Nodup → (pathArcs r).Nodup
  | [], _ | [_], _ => List.nodup_nil
  | _ :: _ :: _, hnd => List.nodup_cons.mpr
      ⟨fun hmem ↦ (List.nodup_cons.mp hnd).1 (mem_pathArcs_fst hmem),
        pathArcs_nodup_of_nodup (List.nodup_cons.mp hnd).2⟩

theorem routeArcCount_of_nodup {C : Type*} [DecidableEq C] {r : List C} (hr : r.Nodup) (u v : C) :
    routeArcCount r u v = if (u, v) ∈ pathArcs r then 1 else 0 := by
  rw [routeArcCount_eq_pathArcs_count]
  by_cases hmem : (u, v) ∈ pathArcs r
  · have h1 : (pathArcs r).count (u, v) = 1 := le_antisymm
      (List.nodup_iff_count_le_one.mp (pathArcs_nodup_of_nodup hr) (u, v))
      (List.count_pos_iff.mpr hmem)
    simp [hmem, h1]
  · simp [hmem, List.count_eq_zero.mpr hmem]

/-! ### Set Partitioning Model and Tournament Path-Elimination Inequalities -/

/-- Left-hand side `∑_{r ∈ Ω} (∑_{e ∈ E} η_{e,r}) x_r` of a path-elimination or tournament
inequality on arc set `E`. -/
def pathElimLHS {C : Type*} [DecidableEq C] (Ω : Finset (List C)) (E : Finset (C × C))
    (x : List C → ℝ) : ℝ :=
  ∑ r ∈ Ω, (∑ e ∈ E, routeArcCount r e.1 e.2) * x r

/-- Shared customer-partitioning equations and forbidden-path / tournament inequalities of the
set partitioning model. -/
def SetPartitioningLinearConstraints {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool)
    (x : List C → ℝ) : Prop :=
  (∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0) ∧
  (∀ fp ∈ F, ∀ π, IsPathBetween θ fp.source fp.target π →
    fp.threshold ≤ pathTravelTime θ π →
    pathElimLHS Ω
      (if useTournament then (pathTransitiveClosure π).toFinset else (pathArcs π).toFinset) x ≤
      (π.length - 1 : ℝ) - 1)

/-- Binary feasibility in the set partitioning model over route family `Ω`, with standard path
elimination (`useTournament = false`) or tournament path elimination (`useTournament = true`). -/
def SetPartitioningFeasible {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool)
    (x : List C → ℝ) : Prop :=
  ((∀ r ∈ Ω, x r = 0 ∨ x r = 1) ∧ (∀ r ∉ Ω, x r = 0)) ∧
  SetPartitioningLinearConstraints θ F Ω useTournament x

/-- Linear programming relaxation feasibility in the set partitioning model over route family `Ω`,
replacing `x_r ∈ {0, 1}` by `0 ≤ x_r ≤ 1`. -/
def SetPartitioningLPFeasible {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool)
    (x : List C → ℝ) : Prop :=
  ((∀ r ∈ Ω, 0 ≤ x r ∧ x r ≤ 1) ∧ (∀ r ∉ Ω, x r = 0)) ∧
  SetPartitioningLinearConstraints θ F Ω useTournament x

/-- Objective value `∑_{r ∈ Ω} c_r x_r` of the set partitioning model. -/
def spObj {C : Type*} (θ : RoutingNetwork C) (Ω : Finset (List C)) (x : List C → ℝ) : ℝ :=
  ∑ r ∈ Ω, routeCost θ r * x r

/-- Optimal objective value of the integer set partitioning model in `EReal` (`⊤` if
infeasible). -/
noncomputable def spOptVal {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool) : EReal :=
  sInf ((fun x ↦ (spObj θ Ω x : EReal)) '' { x | SetPartitioningFeasible θ F Ω useTournament x })

/-- Optimal objective value of the LP relaxation of the set partitioning model in `EReal`. -/
noncomputable def spLPOptVal {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool) : EReal :=
  sInf ((fun x ↦ (spObj θ Ω x : EReal)) ''
    { x | SetPartitioningLPFeasible θ F Ω useTournament x })

theorem spLPFeasible_of_feasible {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω : Finset (List C)} {useTournament : Bool} {x : List C → ℝ}
    (hx : SetPartitioningFeasible θ F Ω useTournament x) :
    SetPartitioningLPFeasible θ F Ω useTournament x :=
  ⟨⟨fun r hr ↦ by rcases hx.1.1 r hr with h0 | h1 <;> constructor <;> linarith, hx.1.2⟩, hx.2⟩

theorem spLPOptVal_le_spOptVal {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool) :
    spLPOptVal θ F Ω useTournament ≤ spOptVal θ F Ω useTournament :=
  sInf_le_sInf (Set.image_mono fun _ hx ↦ spLPFeasible_of_feasible hx)

private theorem linearConstraints_iff_of_subset {C : Type*} [DecidableEq C]
    {θ : RoutingNetwork C} {F : List (ForbiddenPath C)} {Ω₁ Ω₂ : Finset (List C)}
    {useTournament : Bool} {x : List C → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hzero : ∀ r ∉ Ω₁, x r = 0) :
    SetPartitioningLinearConstraints θ F Ω₂ useTournament x ↔
      SetPartitioningLinearConstraints θ F Ω₁ useTournament x := by
  have hsum : ∀ (f : List C → ℝ), ∑ r ∈ Ω₂, f r * x r = ∑ r ∈ Ω₁, f r * x r := fun f ↦
    (Finset.sum_subset hsub fun r _ hr₁ ↦ by rw [hzero r hr₁, mul_zero]).symm
  simp only [SetPartitioningLinearConstraints, pathElimLHS, hsum]

theorem setPartitioningFeasible_of_subset {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω₁ Ω₂ : Finset (List C)} {useTournament : Bool}
    {x : List C → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hx : SetPartitioningFeasible θ F Ω₁ useTournament x) :
    SetPartitioningFeasible θ F Ω₂ useTournament x :=
  ⟨⟨fun r _ ↦ if h : r ∈ Ω₁ then hx.1.1 r h else Or.inl (hx.1.2 r h),
    fun r hr₂ ↦ hx.1.2 r fun hr₁ ↦ hr₂ (hsub hr₁)⟩,
   (linearConstraints_iff_of_subset hsub hx.1.2).mpr hx.2⟩

theorem setPartitioningFeasible_restrict {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω₁ Ω₂ : Finset (List C)} {useTournament : Bool}
    {x : List C → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hx : SetPartitioningFeasible θ F Ω₂ useTournament x)
    (hzero : ∀ r ∉ Ω₁, x r = 0) :
    SetPartitioningFeasible θ F Ω₁ useTournament x :=
  ⟨⟨fun r hr ↦ hx.1.1 r (hsub hr), hzero⟩, (linearConstraints_iff_of_subset hsub hzero).mp hx.2⟩

theorem setPartitioningLPFeasible_of_subset {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω₁ Ω₂ : Finset (List C)} {useTournament : Bool}
    {x : List C → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hx : SetPartitioningLPFeasible θ F Ω₁ useTournament x) :
    SetPartitioningLPFeasible θ F Ω₂ useTournament x :=
  ⟨⟨fun r _ ↦ if h : r ∈ Ω₁ then hx.1.1 r h else by rw [hx.1.2 r h]; exact ⟨le_rfl, zero_le_one⟩,
    fun r hr₂ ↦ hx.1.2 r fun hr₁ ↦ hr₂ (hsub hr₁)⟩,
   (linearConstraints_iff_of_subset hsub hx.1.2).mpr hx.2⟩

theorem spObj_eq_of_subset {C : Type*} {θ : RoutingNetwork C} {Ω₁ Ω₂ : Finset (List C)}
    {x : List C → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hzero : ∀ r ∉ Ω₁, x r = 0) :
    spObj θ Ω₂ x = spObj θ Ω₁ x :=
  (Finset.sum_subset hsub fun r _ hr₁ ↦ by rw [hzero r hr₁, mul_zero]).symm

theorem spOptVal_anti_routes {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω₁ Ω₂ : Finset (List C)} {useTournament : Bool}
    (hsub : Ω₁ ⊆ Ω₂) :
    spOptVal θ F Ω₂ useTournament ≤ spOptVal θ F Ω₁ useTournament :=
  sInf_le_sInf fun _ ⟨x, hx, hv⟩ ↦ ⟨x, setPartitioningFeasible_of_subset hsub hx,
    hv ▸ congrArg (fun t : ℝ ↦ (t : EReal)) (spObj_eq_of_subset hsub hx.1.2)⟩

theorem spLPOptVal_anti_routes {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω₁ Ω₂ : Finset (List C)} {useTournament : Bool}
    (hsub : Ω₁ ⊆ Ω₂) :
    spLPOptVal θ F Ω₂ useTournament ≤ spLPOptVal θ F Ω₁ useTournament :=
  sInf_le_sInf fun _ ⟨x, hx, hv⟩ ↦ ⟨x, setPartitioningLPFeasible_of_subset hsub hx,
    hv ▸ congrArg (fun t : ℝ ↦ (t : EReal)) (spObj_eq_of_subset hsub hx.1.2)⟩

/-! #### Tournament Equivalence on Binary Solutions -/

private theorem out_deg_le_one_of_nodup {C : Type*} :
    ∀ {r : List C}, r.Nodup → ∀ {u v₁ v₂ : C},
      (u, v₁) ∈ pathArcs r → (u, v₂) ∈ pathArcs r → v₁ = v₂
  | [], _, _, _, _, h1, _ | [_], _, _, _, _, h1, _ => by simp at h1
  | _ :: _ :: _, hnd, _, _, _, h1, h2 => by
      rcases List.mem_cons.mp h1 with heq1 | h1' <;> rcases List.mem_cons.mp h2 with heq2 | h2'
      · exact (Prod.mk.inj (heq1.trans heq2.symm)).2
      · rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
        exact ((List.nodup_cons.mp hnd).1 (mem_pathArcs_fst h2')).elim
      · rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact ((List.nodup_cons.mp hnd).1 (mem_pathArcs_fst h1')).elim
      · exact out_deg_le_one_of_nodup (List.nodup_cons.mp hnd).2 h1' h2'

private theorem mem_pathArcs_snd_tail {C : Type*} :
    ∀ {a : C} {rest : List C} {u v : C}, (u, v) ∈ pathArcs (a :: rest) → v ∈ rest
  | _, [], _, _, h => by simp at h
  | _, b :: _, _, _, h => (List.mem_cons.mp h).elim
      (fun heq ↦ (Prod.mk.inj heq).2 ▸ List.mem_cons_self)
      (fun h' ↦ List.mem_cons_of_mem b (mem_pathArcs_snd_tail h'))

private theorem in_deg_le_one_of_nodup {C : Type*} :
    ∀ {r : List C}, r.Nodup → ∀ {u₁ u₂ v : C},
      (u₁, v) ∈ pathArcs r → (u₂, v) ∈ pathArcs r → u₁ = u₂
  | [], _, _, _, _, h1, _ | [_], _, _, _, _, h1, _ => by simp at h1
  | _ :: _ :: _, hnd, _, _, _, h1, h2 => by
      have hnd' := (List.nodup_cons.mp hnd).2
      rcases List.mem_cons.mp h1 with heq1 | h1' <;> rcases List.mem_cons.mp h2 with heq2 | h2'
      · exact (Prod.mk.inj (heq1.trans heq2.symm)).1
      · rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
        exact ((List.nodup_cons.mp hnd').1 (mem_pathArcs_snd_tail h2')).elim
      · rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact ((List.nodup_cons.mp hnd').1 (mem_pathArcs_snd_tail h1')).elim
      · exact in_deg_le_one_of_nodup hnd' h1' h2'

private theorem nodup_append_cons_eq_parts {C : Type*} {v : C} :
    ∀ {a₁ a₂ b₁ b₂ : List C}, (a₁ ++ v :: b₁).Nodup →
      a₁ ++ v :: b₁ = a₂ ++ v :: b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, _, heq => by simpa using heq
  | [], _ :: a₂', _, _, hnd, heq => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hb⟩
      exact ((List.nodup_cons.mp hnd).1 (hb ▸ List.mem_append_right a₂' List.mem_cons_self)).elim
  | _ :: a₁', [], _, _, hnd, heq => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact ((List.nodup_cons.mp hnd).1 (List.mem_append_right a₁' List.mem_cons_self)).elim
  | x :: _, _ :: _, _, _, hnd, heq => by
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, hrest⟩
      rcases nodup_append_cons_eq_parts (List.nodup_cons.mp hnd).2 hrest with ⟨ha, hb⟩
      exact ⟨congrArg (x :: ·) ha, hb⟩

private theorem routeSetContainsPath_iff_forall_pathArcs {C : Type*} {R : List (List C)}
    (hflat : R.flatten.Nodup) :
    ∀ {π : List C}, 2 ≤ π.length →
      (RouteSetContainsPath R π ↔ ∀ e ∈ pathArcs π, ∃ r ∈ R, e ∈ pathArcs r)
  | [], hlen | [_], hlen => by simp at hlen
  | [u, v], _ =>
      ⟨fun ⟨r, hr, hinf⟩ _ he ↦ ⟨r, hr, pathArcs_subset_of_infix hinf he⟩,
       fun hall ↦ let ⟨r, hr, harc⟩ := hall (u, v) List.mem_cons_self
         ⟨r, hr, mem_pathArcs_iff_infix.mp harc⟩⟩
  | u :: v :: w :: rest, _ => by
      refine ⟨fun ⟨r, hr, hinf⟩ _ he ↦ ⟨r, hr, pathArcs_subset_of_infix hinf he⟩, fun hall ↦ ?_⟩
      rcases hall (u, v) List.mem_cons_self with ⟨r₁, hr₁, harc₁⟩
      rcases (routeSetContainsPath_iff_forall_pathArcs hflat (by simp)).mpr
        (fun e he ↦ hall e (List.mem_cons_of_mem (u, v) he)) with ⟨r₂, hr₂, hinf₂⟩
      have hr_eq := eq_route_of_mem_flatten_nodup hflat hr₁ hr₂
        (mem_pathArcs_snd harc₁) (hinf₂.subset List.mem_cons_self)
      subst hr_eq
      rcases mem_pathArcs_iff_infix.mp harc₁ with ⟨s₁, t₁, hr1⟩
      rcases hinf₂ with ⟨s₂, t₂, hr2⟩
      have hnd' : ((s₁ ++ [u]) ++ v :: t₁).Nodup := by
        simpa [List.append_assoc, ← hr1] using (List.nodup_flatten.mp hflat).1 r₁ hr₁
      rcases nodup_append_cons_eq_parts hnd'
          (by simpa [List.append_assoc] using hr1.trans hr2.symm) with ⟨_, ht⟩
      exact ⟨r₁, hr₁, s₁, t₂, by simpa [ht, List.append_assoc] using hr1⟩

private theorem exists_pred_in_pathArcs {C : Type*} :
    ∀ (w : C) (rest : List C) {v : C}, v ∈ rest →
      ∃ p ∈ w :: rest, (p, v) ∈ pathArcs (w :: rest)
  | _, [], _, hv => by cases hv
  | w, b :: bs, _, hv => (List.mem_cons.mp hv).elim
      (fun h ↦ h ▸ ⟨w, List.mem_cons_self, List.mem_cons_self⟩)
      (fun hv' ↦ let ⟨p, hp, ha⟩ := exists_pred_in_pathArcs b bs hv'
        ⟨p, List.mem_cons_of_mem w hp, List.mem_cons_of_mem (w, b) ha⟩)

private theorem tournament_filter_split {C : Type*} [DecidableEq C]
    {Adj : C → C → Prop} [DecidableRel Adj] (u : C) (tl : List C) :
    (pathTransitiveClosure (u :: tl)).toFinset.filter (fun e ↦ Adj e.1 e.2) =
      ((tl.map (fun v ↦ (u, v))).toFinset.filter (fun e ↦ Adj e.1 e.2)) ∪
        ((pathTransitiveClosure tl).toFinset.filter (fun e ↦ Adj e.1 e.2)) := by
  ext e; simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
    pathTransitiveClosure_cons, List.mem_append]; tauto

private theorem tournament_head_card_le_one {C : Type*} [DecidableEq C]
    {Adj : C → C → Prop} [DecidableRel Adj]
    (hout : ∀ u v₁ v₂, Adj u v₁ → Adj u v₂ → v₁ = v₂) (u : C) (tl : List C) :
    ((tl.map (fun v ↦ (u, v))).toFinset.filter (fun e ↦ Adj e.1 e.2)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map] at he₁ he₂
  rcases he₁ with ⟨⟨v₁, _, rfl⟩, h₁⟩; rcases he₂ with ⟨⟨v₂, _, rfl⟩, h₂⟩
  exact Prod.ext rfl (hout u v₁ v₂ h₁ h₂)

private theorem tournament_filter_card_le {C : Type*} [DecidableEq C]
    {Adj : C → C → Prop} [DecidableRel Adj]
    (hout : ∀ u v₁ v₂, Adj u v₁ → Adj u v₂ → v₁ = v₂) :
    ∀ {π : List C}, π.Nodup →
      ((pathTransitiveClosure π).toFinset.filter (fun e ↦ Adj e.1 e.2)).card ≤ π.length - 1
  | [], _ | [_], _ => by simp
  | u :: w :: rest, hnd => by
      rw [tournament_filter_split]
      have h1 := tournament_head_card_le_one hout u (w :: rest)
      have h2 := tournament_filter_card_le hout (List.nodup_cons.mp hnd).2
      have h3 := Finset.card_union_le
        (((w :: rest).map (fun v ↦ (u, v))).toFinset.filter (fun e ↦ Adj e.1 e.2))
        ((pathTransitiveClosure (w :: rest)).toFinset.filter (fun e ↦ Adj e.1 e.2))
      simp only [List.length_cons] at h2 ⊢; omega

private theorem tournament_filter_card_ge_implies_pathArcs {C : Type*} [DecidableEq C]
    {Adj : C → C → Prop} [DecidableRel Adj]
    (hout : ∀ u v₁ v₂, Adj u v₁ → Adj u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, Adj u₁ v → Adj u₂ v → u₁ = u₂) :
    ∀ {π : List C}, π.Nodup →
      π.length - 1 ≤ ((pathTransitiveClosure π).toFinset.filter (fun e ↦ Adj e.1 e.2)).card →
      ∀ e ∈ pathArcs π, Adj e.1 e.2
  | [], _, _, _, he | [_], _, _, _, he => by simp at he
  | u :: w :: rest, hnd, hcard, e, he => by
      let Th := ((w :: rest).map (fun v ↦ (u, v))).toFinset.filter (fun e ↦ Adj e.1 e.2)
      let Tt := (pathTransitiveClosure (w :: rest)).toFinset.filter (fun e ↦ Adj e.1 e.2)
      rw [tournament_filter_split] at hcard
      have hcard' : (u :: w :: rest).length - 1 ≤ (Th ∪ Tt).card := hcard
      have h1 : Th.card ≤ 1 := tournament_head_card_le_one hout u (w :: rest)
      have h2 : Tt.card ≤ (w :: rest).length - 1 :=
        tournament_filter_card_le hout (List.nodup_cons.mp hnd).2
      have h3 : (Th ∪ Tt).card ≤ Th.card + Tt.card := Finset.card_union_le Th Tt
      have hhead_pos : 0 < Th.card := by simp only [List.length_cons] at hcard' h2; omega
      have htail_ge : (w :: rest).length - 1 ≤ Tt.card := by
        simp only [List.length_cons] at hcard' h2 ⊢; omega
      have htail_all := tournament_filter_card_ge_implies_pathArcs hout hin
        (List.nodup_cons.mp hnd).2 htail_ge
      rcases List.mem_cons.mp he with rfl | he'
      · rcases Finset.card_pos.mp hhead_pos with ⟨_, hx⟩
        simp only [Th, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx
        rcases hx with ⟨⟨v, hv, rfl⟩, huv⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact huv
        · rcases exists_pred_in_pathArcs w rest hv' with ⟨p, hp, hpv⟩
          exact ((List.nodup_cons.mp hnd).1 (hin u p v huv (htail_all (p, v) hpv) ▸ hp)).elim
      · exact htail_all e he'

private theorem pathElimLHS_eq_card_filter {C : Type*} [DecidableEq C]
    {Ω : Finset (List C)} {R : List (List C)} {x : List C → ℝ}
    [DecidablePred (fun e : C × C ↦ ∃ r ∈ R, e ∈ pathArcs r)]
    (hbin : (∀ r ∈ Ω, x r = 0 ∨ x r = 1) ∧ (∀ r ∉ Ω, x r = 0))
    (hRmem : ∀ r, r ∈ R ↔ r ∈ Ω ∧ x r = 1) (hRflat : R.flatten.Nodup)
    (E : Finset (C × C)) :
    pathElimLHS Ω E x = ((E.filter (fun e ↦ ∃ r ∈ R, e ∈ pathArcs r)).card : ℝ) := by
  let S : Finset (List C) := Ω.filter (fun r ↦ x r = 1)
  have hS_eq : ∀ r, r ∈ S ↔ r ∈ R := fun r ↦ by simp [S, hRmem]
  have h1 : pathElimLHS Ω E x = ∑ r ∈ S, ∑ e ∈ E, routeArcCount r e.1 e.2 := by
    unfold pathElimLHS
    rw [← Finset.sum_subset (Finset.filter_subset (fun r ↦ x r = 1) Ω)]
    · exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2, mul_one]
    · intro r hrΩ hrS
      rw [(hbin.1 r hrΩ).resolve_right fun h1 ↦ hrS (Finset.mem_filter.mpr ⟨hrΩ, h1⟩), mul_zero]
  rw [h1, Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hex : ∃ r ∈ R, e ∈ pathArcs r
  · rcases hex with ⟨r₀, hr₀R, he₀⟩
    have hsingle : ∑ r ∈ S, routeArcCount r e.1 e.2 = routeArcCount r₀ e.1 e.2 := by
      refine Finset.sum_eq_single r₀ (fun r hrS hrne ↦ ?_)
        (fun h ↦ (h ((hS_eq r₀).mpr hr₀R)).elim)
      have hrR := (hS_eq r).mp hrS
      rw [routeArcCount_of_nodup ((List.nodup_flatten.mp hRflat).1 r hrR)]
      split_ifs with hmem
      · exact (hrne (eq_route_of_mem_flatten_nodup hRflat hrR hr₀R
          (mem_pathArcs_fst hmem) (mem_pathArcs_fst he₀))).elim
      · rfl
    rw [hsingle, routeArcCount_of_nodup ((List.nodup_flatten.mp hRflat).1 r₀ hr₀R)]
    simp [he₀, (⟨r₀, hr₀R, he₀⟩ : ∃ r ∈ R, e ∈ pathArcs r)]
  · simp only [hex, ↓reduceIte, Nat.cast_zero]
    refine Finset.sum_eq_zero fun r hrS ↦ ?_
    have hrR := (hS_eq r).mp hrS
    have hne : (e.1, e.2) ∉ pathArcs r := fun hmem ↦ hex ⟨r, hrR, hmem⟩
    rw [routeArcCount_of_nodup ((List.nodup_flatten.mp hRflat).1 r hrR)]; simp [hne]

private theorem nat_le_sub_one_real_iff {a n : ℕ} (hn : 2 ≤ n) :
    (a : ℝ) ≤ (n - 1 : ℝ) - 1 ↔ a < n - 1 := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨fun h ↦ Nat.cast_lt.mp (by rw [hcast]; linarith), fun h ↦ ?_⟩
  have h2 : ((a + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_one, hcast] at h2; linarith

/-- On any binary route-set indicator `x`, the standard path-elimination inequality for a simple
path `π` holds if and only if the corresponding route set `R` does not contain `π`. -/
theorem pathElim_iff_not_containsPath {C : Type*} [DecidableEq C]
    {Ω : Finset (List C)} {R : List (List C)} {x : List C → ℝ} {π : List C}
    (hbin : (∀ r ∈ Ω, x r = 0 ∨ x r = 1) ∧ (∀ r ∉ Ω, x r = 0))
    (hRmem : ∀ r, r ∈ R ↔ r ∈ Ω ∧ x r = 1) (hRflat : R.flatten.Nodup)
    (hlen : 2 ≤ π.length) (hπnd : π.Nodup) :
    pathElimLHS Ω (pathArcs π).toFinset x ≤ (π.length - 1 : ℝ) - 1 ↔
      ¬ RouteSetContainsPath R π := by
  classical
  rw [pathElimLHS_eq_card_filter hbin hRmem hRflat (pathArcs π).toFinset,
    routeSetContainsPath_iff_forall_pathArcs hRflat hlen, nat_le_sub_one_real_iff hlen]
  have hcard_eq : (pathArcs π).toFinset.card = π.length - 1 := by
    rw [List.toFinset_card_of_nodup (pathArcs_nodup_of_nodup hπnd), pathArcs_length]
  refine ⟨fun hlt hall ↦ ?_, fun hnot ↦ lt_of_le_of_ne (hcard_eq ▸ Finset.card_filter_le _ _)
    fun heq ↦ hnot fun e he ↦ ?_⟩
  · have hfilt : (pathArcs π).toFinset.filter (fun e ↦ ∃ r ∈ R, e ∈ pathArcs r) =
        (pathArcs π).toFinset :=
      Finset.filter_true_of_mem fun e he ↦ hall e (List.mem_toFinset.mp he)
    rw [hfilt, hcard_eq] at hlt; exact lt_irrefl _ hlt
  · have hfilt := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun e ↦ ∃ r ∈ R, e ∈ pathArcs r) (pathArcs π).toFinset)
      (by rw [hcard_eq, heq])
    have hm : e ∈ (pathArcs π).toFinset.filter (fun e ↦ ∃ r ∈ R, e ∈ pathArcs r) := by
      rw [hfilt]; exact List.mem_toFinset.mpr he
    exact (Finset.mem_filter.mp hm).2

/-- On any binary route-set indicator `x`, the tournament path-elimination inequality for a simple
path `π` holds if and only if the corresponding route set `R` does not contain `π`. -/
theorem tournament_iff_not_containsPath {C : Type*} [DecidableEq C]
    {Ω : Finset (List C)} {R : List (List C)} {x : List C → ℝ} {π : List C}
    (hbin : (∀ r ∈ Ω, x r = 0 ∨ x r = 1) ∧ (∀ r ∉ Ω, x r = 0))
    (hRmem : ∀ r, r ∈ R ↔ r ∈ Ω ∧ x r = 1) (hRflat : R.flatten.Nodup)
    (hlen : 2 ≤ π.length) (hπnd : π.Nodup) :
    pathElimLHS Ω (pathTransitiveClosure π).toFinset x ≤ (π.length - 1 : ℝ) - 1 ↔
      ¬ RouteSetContainsPath R π := by
  classical
  have hout : ∀ u v₁ v₂, (∃ r ∈ R, (u, v₁) ∈ pathArcs r) →
      (∃ r ∈ R, (u, v₂) ∈ pathArcs r) → v₁ = v₂ := by
    rintro u v₁ v₂ ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
    have heq := eq_route_of_mem_flatten_nodup hRflat hr₁ hr₂ (mem_pathArcs_fst h1)
      (mem_pathArcs_fst h2)
    subst heq; exact out_deg_le_one_of_nodup ((List.nodup_flatten.mp hRflat).1 r₁ hr₁) h1 h2
  have hin : ∀ u₁ u₂ v, (∃ r ∈ R, (u₁, v) ∈ pathArcs r) →
      (∃ r ∈ R, (u₂, v) ∈ pathArcs r) → u₁ = u₂ := by
    rintro u₁ u₂ v ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
    have heq := eq_route_of_mem_flatten_nodup hRflat hr₁ hr₂ (mem_pathArcs_snd h1)
      (mem_pathArcs_snd h2)
    subst heq; exact in_deg_le_one_of_nodup ((List.nodup_flatten.mp hRflat).1 r₁ hr₁) h1 h2
  rw [pathElimLHS_eq_card_filter hbin hRmem hRflat (pathTransitiveClosure π).toFinset,
    routeSetContainsPath_iff_forall_pathArcs hRflat hlen, nat_le_sub_one_real_iff hlen]
  refine ⟨fun hlt hall ↦ ?_, fun hnot ↦ by_contra fun hge ↦ hnot
    (tournament_filter_card_ge_implies_pathArcs (Adj := fun u v ↦ ∃ r ∈ R, (u, v) ∈ pathArcs r)
      hout hin hπnd (Nat.le_of_not_lt hge))⟩
  have hcard_le := Finset.card_le_card (show (pathArcs π).toFinset ⊆
      (pathTransitiveClosure π).toFinset.filter (fun e ↦ ∃ r ∈ R, e ∈ pathArcs r) from
    fun e he ↦ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (pathArcs_subset_pathTransitiveClosure (List.mem_toFinset.mp he)),
      hall e (List.mem_toFinset.mp he)⟩)
  rw [List.toFinset_card_of_nodup (pathArcs_nodup_of_nodup hπnd), pathArcs_length] at hcard_le
  omega

/-- Equivalence of tournament and standard path-elimination inequalities on binary route-set
indicators. -/
theorem tournament_iff_pathElim_on_binary {C : Type*} [DecidableEq C]
    {Ω : Finset (List C)} {R : List (List C)} {x : List C → ℝ} {π : List C}
    (hbin : (∀ r ∈ Ω, x r = 0 ∨ x r = 1) ∧ (∀ r ∉ Ω, x r = 0))
    (hRmem : ∀ r, r ∈ R ↔ r ∈ Ω ∧ x r = 1) (hRflat : R.flatten.Nodup)
    (hlen : 2 ≤ π.length) (hπnd : π.Nodup) :
    pathElimLHS Ω (pathTransitiveClosure π).toFinset x ≤ (π.length - 1 : ℝ) - 1 ↔
      pathElimLHS Ω (pathArcs π).toFinset x ≤ (π.length - 1 : ℝ) - 1 :=
  (tournament_iff_not_containsPath hbin hRmem hRflat hlen hπnd).trans
    (pathElim_iff_not_containsPath hbin hRmem hRflat hlen hπnd).symm

/-! #### Exact Equivalence of the Set Partitioning Model with `VRPTWFP` -/

private theorem flatten_count_eq_sum_count {C : Type*} [DecidableEq C] (i : C) :
    ∀ R : List (List C), R.flatten.count i = (R.map (fun r ↦ r.count i)).sum
  | [] => rfl
  | r :: tl => by simp [List.flatten_cons, List.count_append, flatten_count_eq_sum_count i tl]

private theorem sum_map_toList {α M : Type*} [AddCommMonoid M]
    (S : Finset α) (f : α → M) : (S.toList.map f).sum = ∑ r ∈ S, f r := by
  classical rw [← List.sum_toFinset f (Finset.nodup_toList S), Finset.toList_toFinset]

/-- Indicator function `x_r ∈ {0, 1}` of a route set `R`. -/
def routeSetIndicator {C : Type*} [DecidableEq C] (R : List (List C)) : List C → ℝ :=
  fun r ↦ if r ∈ R then 1 else 0

/-- Exact equivalence between the integer set partitioning model (in either standard or tournament
form) over `Ω = elemRoutesFinset θ τ` and `VRPTWFP(τ, F; θ)`. -/
theorem spOptVal_eq_vrptwfpOptVal {C : Type*} [Finite C] [DecidableEq C]
    {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ} (hτ : ∀ i, 0 ≤ (τ i).snd)
    (F : List (ForbiddenPath C)) (useTournament : Bool) :
    spOptVal θ F (elemRoutesFinset θ τ) useTournament = vrptwfpOptVal θ τ F := by
  let Ω := elemRoutesFinset θ τ
  change sInf ((fun x ↦ (spObj θ Ω x : EReal)) ''
      { x | SetPartitioningFeasible θ F Ω useTournament x }) =
    sInf ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSetsFP θ τ F)
  congr 1; ext v; constructor
  · rintro ⟨x, hx, rfl⟩
    let S : Finset (List C) := Ω.filter (fun r ↦ x r = 1)
    let R : List (List C) := S.toList
    have hRmem : ∀ r, r ∈ R ↔ r ∈ Ω ∧ x r = 1 := fun r ↦ by simp [R, S]
    have hsum_S : ∀ (f : List C → ℝ), ∑ r ∈ S, f r = ∑ r ∈ Ω, f r * x r := fun f ↦ by
      rw [← Finset.sum_subset (Finset.filter_subset (fun r ↦ x r = 1) Ω)]
      · exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2, mul_one]
      · intro r hrΩ hrS
        rw [(hx.1.1 r hrΩ).resolve_right fun h1 ↦ hrS (Finset.mem_filter.mpr ⟨hrΩ, h1⟩), mul_zero]
    have hcount : ∀ i : C, R.flatten.count i = if 0 < θ.demand i then 1 else 0 := fun i ↦ by
      have hcast : (R.flatten.count i : ℝ) = if 0 < θ.demand i then 1 else 0 := by
        rw [flatten_count_eq_sum_count i R, sum_map_toList S (fun r ↦ r.count i), Nat.cast_sum]
        simpa [routeVisitCount] using (hsum_S (fun r ↦ routeVisitCount r i)).trans (hx.2.1 i)
      split_ifs at hcast ⊢ <;> exact_mod_cast hcast
    have hRflat : R.flatten.Nodup :=
      List.nodup_iff_count_le_one.mpr fun i ↦ by rw [hcount i]; split_ifs <;> omega
    have hRfor : IsRouteSetFor θ R :=
      ⟨fun r hr ↦ (mem_elemRoutesFinset_iff.mp ((hRmem r).mp hr).1).1, hRflat,
       fun i ↦ by rw [← List.count_pos_iff, hcount i]; split_ifs with h <;> simp [h]⟩
    have hRfp : SatisfiesForbiddenPaths θ F R := fun fp hfp π hπ hcont ↦ by
      by_contra hge; have hle := hx.2.2 fp hfp π hπ (le_of_not_gt hge)
      cases useTournament with
      | false =>
        exact ((pathElim_iff_not_containsPath hx.1 hRmem hRflat hπ.1.1 hπ.1.2.1).mp hle) hcont
      | true =>
        exact ((tournament_iff_not_containsPath hx.1 hRmem hRflat hπ.1.1 hπ.1.2.1).mp hle) hcont
    refine ⟨R, ⟨(mem_feasibleRouteSets_iff_forall_routes hτ).mpr
      ⟨hRfor, fun r hr ↦ mem_elemRoutesFinset_iff.mp ((hRmem r).mp hr).1⟩, hRfp⟩,
      congrArg (fun t : ℝ ↦ (t : EReal)) ((sum_map_toList S (routeCost θ)).trans
        (hsum_S (routeCost θ)))⟩
  · rintro ⟨R, ⟨hRfeas, hRfp⟩, rfl⟩
    obtain ⟨hRfor, hroutes⟩ := (mem_feasibleRouteSets_iff_forall_routes hτ).mp hRfeas
    let x := routeSetIndicator R
    have hRsub : ∀ r ∈ R, r ∈ Ω := fun r hr ↦ mem_elemRoutesFinset_iff.mpr (hroutes r hr)
    have hbin : (∀ r ∈ Ω, x r = 0 ∨ x r = 1) ∧ (∀ r ∉ Ω, x r = 0) :=
      ⟨fun r _ ↦ by unfold x routeSetIndicator; split_ifs <;> simp,
       fun r hrΩ ↦ by
         have hnr : r ∉ R := fun hrR ↦ hrΩ (hRsub r hrR)
         simp [x, routeSetIndicator, hnr]⟩
    have hRmem : ∀ r, r ∈ R ↔ r ∈ Ω ∧ x r = 1 := fun r ↦
      ⟨fun hr ↦ ⟨hRsub r hr, by simp [x, routeSetIndicator, hr]⟩,
       fun ⟨_, hx1⟩ ↦ by by_contra hr; simp [x, routeSetIndicator, hr] at hx1⟩
    have hsum_R : ∀ (f : List C → ℝ), ∑ r ∈ Ω, f r * x r = (R.map f).sum := fun f ↦ by
      rw [← Finset.sum_subset (fun r hr ↦ hRsub r (List.mem_toFinset.mp hr))]
      · rw [Finset.sum_congr rfl (g := f) fun r hr ↦ by
            simp [x, routeSetIndicator, List.mem_toFinset.mp hr],
          List.sum_toFinset _ hRfor.nodup]
      · intro r _ hr
        have hnr : r ∉ R := fun h ↦ hr (List.mem_toFinset.mpr h)
        simp [x, routeSetIndicator, hnr]
    have hpart :
        ∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0 := by
      intro i; rw [hsum_R (fun r ↦ routeVisitCount r i)]
      have hmap : (R.map (fun r ↦ routeVisitCount r i)).sum = (R.flatten.count i : ℝ) := by
        rw [flatten_count_eq_sum_count i R, Nat.cast_list_sum, List.map_map]; rfl
      rw [hmap]
      by_cases hpos : 0 < θ.demand i
      · have h1 : R.flatten.count i = 1 := le_antisymm
          (List.nodup_iff_count_le_one.mp hRfor.2.1 i)
          (List.count_pos_iff.mpr ((hRfor.2.2 i).mpr hpos))
        simp [hpos, h1]
      · simp [hpos, List.count_eq_zero.mpr (fun h ↦ hpos ((hRfor.2.2 i).mp h))]
    have hcuts : ∀ fp ∈ F, ∀ π, IsPathBetween θ fp.source fp.target π →
        fp.threshold ≤ pathTravelTime θ π →
        pathElimLHS Ω
          (if useTournament then (pathTransitiveClosure π).toFinset else (pathArcs π).toFinset)
          x ≤ (π.length - 1 : ℝ) - 1 := fun fp hfp π hπ hd ↦ by
      have hnot : ¬ RouteSetContainsPath R π := fun hc ↦ not_lt_of_ge hd (hRfp fp hfp π hπ hc)
      cases useTournament with
      | false =>
        exact (pathElim_iff_not_containsPath hbin hRmem hRfor.2.1 hπ.1.1 hπ.1.2.1).mpr hnot
      | true =>
        exact (tournament_iff_not_containsPath hbin hRmem hRfor.2.1 hπ.1.1 hπ.1.2.1).mpr hnot
    exact ⟨x, ⟨hbin, hpart, hcuts⟩, congrArg (fun t : ℝ ↦ (t : EReal)) (hsum_R (routeCost θ))⟩

/-! #### LP Dominance of Tournament Inequalities -/

/-- Every LP-feasible solution satisfying the tournament inequalities also satisfies the standard
path-elimination inequalities. -/
theorem tournament_lp_subset_pathElim_lp {C : Type*} [DecidableEq C] {θ : RoutingNetwork C}
    {F : List (ForbiddenPath C)} {Ω : Finset (List C)} {x : List C → ℝ}
    (hx : SetPartitioningLPFeasible θ F Ω true x) :
    SetPartitioningLPFeasible θ F Ω false x := by
  refine ⟨hx.1, hx.2.1, fun fp hfp π hπ hd ↦ ?_⟩
  have htour := hx.2.2 fp hfp π hπ hd
  simp only [↓reduceIte] at htour ⊢
  refine le_trans ?_ htour
  refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_ (hx.1.1 r hr).1
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ List.mem_toFinset.mpr
    (pathArcs_subset_pathTransitiveClosure (List.mem_toFinset.mp he)))
    (fun e _ _ ↦ routeArcCount_nonneg r e.1 e.2)

/-- The tournament LP relaxation dominates the standard path-elimination LP relaxation and
lower-bounds the integer optimal value. -/
theorem spLPOptVal_mono_tournament {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) :
    spLPOptVal θ F Ω false ≤ spLPOptVal θ F Ω true ∧
      spLPOptVal θ F Ω true ≤ spOptVal θ F Ω true :=
  ⟨sInf_le_sInf (Set.image_mono fun _ hx ↦ tournament_lp_subset_pathElim_lp hx),
    spLPOptVal_le_spOptVal θ F Ω true⟩

/-- Three-customer routing network illustrating strict LP dominance of the tournament form over
the standard path-elimination form. -/
noncomputable def tournamentDomNetwork : RoutingNetwork (Fin 3) where
  graph := ⊤
  depotWindow := ⟨(0, 10), by norm_num⟩
  capacity := 3
  capacity_nonneg := by norm_num
  cost
    | none, some _ => 1
    | some _, none => 1
    | some u, some v => if u < v then 0 else 2
    | none, none => 0
  cost_nonneg := fun u v ↦ by
    cases u with
    | none => cases v <;> norm_num
    | some _ => cases v with
      | none => norm_num
      | some _ => dsimp only; split_ifs <;> norm_num
  travelTime := fun _ _ ↦ 1
  travelTime_nonneg := fun _ _ ↦ by norm_num
  demand := fun _ ↦ 1
  demand_nonneg := fun _ ↦ by norm_num
  serviceTime := fun _ ↦ 0
  serviceTime_nonneg := fun _ ↦ le_rfl

/-- Uniform customer time windows `[0, 10]` for `tournamentDomNetwork`. -/
noncomputable def tournamentDomWindows : Fin 3 → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(0, 10), by norm_num⟩

/-- Forbidden-path list forbidding every `0`–`2` path of travel time at least `2` (uniquely
`[0, 1, 2]`). -/
def tournamentDomForbidden : List (ForbiddenPath (Fin 3)) :=
  [⟨0, 2, by decide, 2⟩]

/-- Fractional LP solution assigning weight `1/2` to each of `[0, 1]`, `[1, 2]`, and `[0, 2]`. -/
noncomputable def tournamentDomSol : List (Fin 3) → ℝ :=
  fun r ↦ if r = [0, 1] ∨ r = [1, 2] ∨ r = [0, 2] then (1 : ℝ) / 2 else 0

private theorem tournamentDom_two_mem_elemRoutes {u v : Fin 3} (hne : u ≠ v) :
    [u, v] ∈ elemRoutesFinset tournamentDomNetwork tournamentDomWindows := by
  rw [mem_elemRoutesFinset_iff]
  have hne' : v ≠ u := hne.symm
  refine ⟨⟨List.cons_ne_nil _ _, by simp [hne], fun _ _ ↦ Digraph.top_adj _ _, by
    simp only [routeDemand_cons, routeDemand_nil, tournamentDomNetwork]; norm_num⟩,
    fun i ↦ if i = u then 1 else 2, fun i _ ↦ ?_, ?_⟩
  · dsimp only [tournamentDomWindows]; split_ifs <;> constructor <;> norm_num
  · refine ⟨by simp [tournamentDomNetwork], ?_, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
        tournamentDomNetwork, ↓reduceIte, hne']; norm_num
    · simp only [List.getLast_cons_cons, List.getLast_singleton,
        tournamentDomNetwork, hne', ↓reduceIte]; norm_num

private theorem tournamentDom_path_012 :
    IsPathBetween tournamentDomNetwork 0 2 [0, 1, 2] ∧
      (2 : ℝ) ≤ pathTravelTime tournamentDomNetwork [0, 1, 2] :=
  ⟨⟨⟨by decide, by decide, by simp [tournamentDomNetwork]⟩, rfl, rfl⟩, by
    simp only [pathTravelTime_cons_cons, pathTravelTime_singleton, tournamentDomNetwork]
    norm_num⟩

private theorem tournamentDom_unique_forbidden_path {π : List (Fin 3)}
    (hπ : IsPathBetween tournamentDomNetwork 0 2 π)
    (hd : (2 : ℝ) ≤ pathTravelTime tournamentDomNetwork π) : π = [0, 1, 2] := by
  rcases hπ with ⟨⟨hlen, hnd, _⟩, hhead, hlast⟩
  have hcard : π.length ≤ 3 :=
    (List.toFinset_card_of_nodup hnd) ▸ Finset.card_le_univ _
  match π with
  | [] | [_] => simp at hlen
  | [a, b] =>
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at hhead hlast; subst hhead; subst hlast
    simp only [pathTravelTime_cons_cons, pathTravelTime_singleton, tournamentDomNetwork] at hd
    linarith
  | [a, b, c] =>
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at hhead hlast; subst hhead; subst hlast
    have hb1 : b = 1 := by fin_cases b <;> first | rfl | (simp at hnd)
    subst hb1; rfl
  | _ :: _ :: _ :: _ :: _ => simp at hcard

private theorem tournamentDom_sum_eq {f : List (Fin 3) → ℝ} :
    ∑ r ∈ elemRoutesFinset tournamentDomNetwork tournamentDomWindows, f r * tournamentDomSol r =
      (f [0, 1] + f [1, 2] + f [0, 2]) * ((1 : ℝ) / 2) := by
  have hsub : ({[0, 1], [1, 2], [0, 2]} : Finset (List (Fin 3))) ⊆
      elemRoutesFinset tournamentDomNetwork tournamentDomWindows := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> exact tournamentDom_two_mem_elemRoutes (by decide)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [tournamentDomSol, true_or, or_true, ↓reduceIte]; ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [tournamentDomSol, hr.1, hr.2.1, hr.2.2]

private theorem tournamentDom_routeCost_eq :
    ∀ {r : List (Fin 3)}, r ≠ [] →
      routeCost tournamentDomNetwork r =
        2 * (r.length : ℝ) -
          2 * ∑ e ∈ (pathTransitiveClosure [0, 1, 2]).toFinset, routeArcCount r e.1 e.2
  | [], hne => (hne rfl).elim
  | [c], _ => by
      have hrc : routeCost tournamentDomNetwork [c] = 2 := by
        change ((routeArcs [c]).map (fun e ↦ tournamentDomNetwork.cost e.1 e.2)).sum = 2
        rw [routeArcs_singleton]; simp [tournamentDomNetwork]; norm_num
      simp [hrc, routeArcCount_eq_pathArcs_count]
  | c :: d :: rest, _ => by
      let T : Finset (Fin 3 × Fin 3) := (pathTransitiveClosure [0, 1, 2]).toFinset
      have htr : ∀ u v : Fin 3, (u, v) ∈ T ↔ u < v := by
        have hE : T = ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
        intro u v; rw [hE]; fin_cases u <;> fin_cases v <;> decide
      have ih := tournamentDom_routeCost_eq (r := d :: rest) (List.cons_ne_nil d rest)
      have hrc : routeCost tournamentDomNetwork (c :: d :: rest) =
          tournamentDomNetwork.cost (some c) (some d) +
            routeCost tournamentDomNetwork (d :: rest) := by
        change (1 : ℝ) + (tournamentDomNetwork.cost (some c) (some d) + _) =
          tournamentDomNetwork.cost (some c) (some d) + ((1 : ℝ) + _); ring
      have hcnt : ∑ e ∈ T, routeArcCount (c :: d :: rest) e.1 e.2 =
          (if (c, d) ∈ T then (1 : ℝ) else 0) + ∑ e ∈ T, routeArcCount (d :: rest) e.1 e.2 := by
        have hstep : ∀ e ∈ T, routeArcCount (c :: d :: rest) e.1 e.2 =
            (if e = (c, d) then (1 : ℝ) else 0) + routeArcCount (d :: rest) e.1 e.2 := by
          intro e _; rw [routeArcCount_eq_pathArcs_count, routeArcCount_eq_pathArcs_count,
            pathArcs_cons_cons, List.count_cons, Nat.cast_add]
          by_cases he : e = (c, d)
          · subst he; simp [add_comm]
          · simp [he, beq_false_of_ne (Ne.symm he)]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [hrc, ih, hcnt]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      change (if c < d then (0 : ℝ) else 2) + _ = _
      by_cases h : c < d
      · have hm : (c, d) ∈ T := (htr c d).mpr h; simp only [h, hm, ↓reduceIte]; ring
      · have hm : (c, d) ∉ T := mt (htr c d).mp h; simp only [h, hm, ↓reduceIte]; ring

/-- Strict LP dominance of tournament cuts over standard path-elimination cuts: `tournamentDomSol`
is LP-feasible under the standard path-elimination inequalities (`1/2 + 1/2 = 1 ≤ 1`) while
strictly violating the tournament inequality (`1/2 + 1/2 + 1/2 = 3/2 > 1`). -/
theorem tournament_strictly_dominates_pathElim_lp :
    SetPartitioningLPFeasible tournamentDomNetwork tournamentDomForbidden
      (elemRoutesFinset tournamentDomNetwork tournamentDomWindows) false tournamentDomSol ∧
    ¬ SetPartitioningLPFeasible tournamentDomNetwork tournamentDomForbidden
      (elemRoutesFinset tournamentDomNetwork tournamentDomWindows) true tournamentDomSol := by
  constructor
  · refine ⟨⟨fun r _ ↦ by unfold tournamentDomSol; split_ifs <;> constructor <;> norm_num,
      fun r hrΩ ↦ ?_⟩, fun i ↦ ?_, fun fp hfp π hπ hd ↦ ?_⟩
    · have hnot : ¬ (r = [0, 1] ∨ r = [1, 2] ∨ r = [0, 2]) := by
        rintro (rfl | rfl | rfl) <;> exact hrΩ (tournamentDom_two_mem_elemRoutes (by decide))
      simp [tournamentDomSol, hnot]
    · rw [tournamentDom_sum_eq]
      have hdpos : 0 < tournamentDomNetwork.demand i := by simp [tournamentDomNetwork]
      simp only [hdpos, ↓reduceIte]; fin_cases i <;> (simp only [routeVisitCount]; norm_num)
    · simp only [tournamentDomForbidden, List.mem_singleton] at hfp; subst hfp
      have hπeq := tournamentDom_unique_forbidden_path hπ hd; subst hπeq
      simp only [Bool.false_eq_true, ↓reduceIte, pathElimLHS, tournamentDom_sum_eq]
      have hE : (pathArcs [0, 1, 2]).toFinset = ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
        decide
      rw [hE, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [routeArcCount_eq_pathArcs_count]; norm_num
  · intro htour
    have hle := htour.2.2 ⟨0, 2, by decide, 2⟩ List.mem_cons_self [0, 1, 2]
      tournamentDom_path_012.1 tournamentDom_path_012.2
    simp only [↓reduceIte, pathElimLHS, tournamentDom_sum_eq] at hle
    have hE : (pathTransitiveClosure [0, 1, 2]).toFinset =
        ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
    rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      at hle
    simp only [routeArcCount_eq_pathArcs_count] at hle; norm_num at hle

/-- The tournament LP relaxation achieves a strictly tighter optimal bound than the standard
path-elimination LP relaxation on `tournamentDomNetwork` (`≤ 3 < 4 ≤`). -/
theorem tournament_lpOptVal_strictly_tighter :
    spLPOptVal tournamentDomNetwork tournamentDomForbidden
      (elemRoutesFinset tournamentDomNetwork tournamentDomWindows) false <
    spLPOptVal tournamentDomNetwork tournamentDomForbidden
      (elemRoutesFinset tournamentDomNetwork tournamentDomWindows) true := by
  let Ω := elemRoutesFinset tournamentDomNetwork tournamentDomWindows
  have hle3 :
      spLPOptVal tournamentDomNetwork tournamentDomForbidden Ω false ≤ ((3 : ℝ) : EReal) := by
    have hobj : spObj tournamentDomNetwork Ω tournamentDomSol = 3 := by
      unfold spObj; rw [tournamentDom_sum_eq]
      have h01 := tournamentDom_routeCost_eq (r := [0, 1]) (by decide)
      have h12 := tournamentDom_routeCost_eq (r := [1, 2]) (by decide)
      have h02 := tournamentDom_routeCost_eq (r := [0, 2]) (by decide)
      have hT : (pathTransitiveClosure [0, 1, 2]).toFinset =
          ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
      rw [hT] at h01 h12 h02
      simp only [List.length_cons, List.length_nil, Nat.cast_succ, Nat.cast_zero,
        Finset.sum_insert (by decide : (0, 1) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3))),
        Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3))),
        Finset.sum_singleton, routeArcCount_eq_pathArcs_count] at h01 h12 h02
      rw [h01, h12, h02]; norm_num
    exact hobj ▸ sInf_le ⟨tournamentDomSol, tournament_strictly_dominates_pathElim_lp.1, rfl⟩
  have hge4 :
      ((4 : ℝ) : EReal) ≤ spLPOptVal tournamentDomNetwork tournamentDomForbidden Ω true := by
    apply le_sInf; rintro _ ⟨x, hx, rfl⟩
    have hlen_eq : ∀ r : List (Fin 3), (r.length : ℝ) = ∑ i : Fin 3, routeVisitCount r i := by
      intro r
      have hsum : ∑ i : Fin 3, r.count i = r.length := by
        induction r with
        | nil => simp
        | cons a tl ih =>
          rw [List.length_cons, ← ih]; simp_rw [List.count_cons, Finset.sum_add_distrib]
          have : ∑ i : Fin 3, (if a == i then 1 else 0) = 1 := by fin_cases a <;> decide
          omega
      unfold routeVisitCount; exact_mod_cast hsum.symm
    have hsum_len : ∑ r ∈ Ω, (r.length : ℝ) * x r = 3 := by
      calc ∑ r ∈ Ω, (r.length : ℝ) * x r
          = ∑ i : Fin 3, ∑ r ∈ Ω, routeVisitCount r i * x r := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ ↦ by rw [hlen_eq r, Finset.sum_mul]
        _ = ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
              have hd : 0 < tournamentDomNetwork.demand i := by simp [tournamentDomNetwork]
              simpa [hd] using hx.2.1 i
        _ = 3 := by norm_num
    have hcost : spObj tournamentDomNetwork Ω x =
        6 - 2 * pathElimLHS Ω (pathTransitiveClosure [0, 1, 2]).toFinset x := by
      unfold spObj pathElimLHS
      rw [Finset.sum_congr rfl fun r hr ↦ by
            rw [tournamentDom_routeCost_eq (mem_elemRoutesFinset_iff.mp hr).1.1]]
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_len]; ring
    have htour := hx.2.2 ⟨0, 2, by decide, 2⟩ List.mem_cons_self [0, 1, 2]
      tournamentDom_path_012.1 tournamentDom_path_012.2
    simp only [↓reduceIte] at htour
    rw [show (([0, 1, 2] : List (Fin 3)).length - 1 : ℝ) - 1 = 1 by norm_num] at htour
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact lt_of_le_of_lt hle3 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hge4)

/-! ### Non-Elementary (`ng`-Route) Relaxation -/

/-- Visit-indexed arrival-time feasibility for a possibly non-elementary route `r`: arrival times
are indexed by visit position `Fin r.length` so repeated customer visits may occur at distinct
times. -/
def NonElemRouteArrivalFeasible {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (r : List C) : Prop :=
  ∃ a : Fin r.length → ℝ,
    (∀ k : Fin r.length, 0 ≤ a k ∧ a k ∈ τ r[k]) ∧
    (∀ h : 0 < r.length, θ.depotWindow.fst + θ.travelTime none (some r[0]) ≤ a ⟨0, h⟩) ∧
    (∀ (k : ℕ) (hk : k + 1 < r.length),
      a ⟨k, by omega⟩ + θ.travelTime (some r[k]) (some r[k + 1]) + θ.serviceTime r[k] ≤
        a ⟨k + 1, hk⟩) ∧
    (∀ h : 0 < r.length,
      a ⟨r.length - 1, by omega⟩ ≤
        θ.depotWindow.snd - θ.travelTime (some r[r.length - 1]) none -
          θ.serviceTime r[r.length - 1])

/-- For any elementary (`Nodup`) route `r`, visit-indexed arrival-time feasibility is equivalent
to customer-indexed arrival-time feasibility. -/
theorem nonElemRouteArrivalFeasible_iff_of_nodup {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {r : List C} (hnd : r.Nodup) :
    NonElemRouteArrivalFeasible θ τ r ↔
      ∃ a : C → ℝ, (∀ i ∈ r, 0 ≤ a i ∧ a i ∈ τ i) ∧ RouteArrivalFeasible θ r a := by
  classical
  constructor
  · rintro ⟨b, hwin, hfirst, hstep, hlast⟩
    let a : C → ℝ := fun i ↦ if h : ∃ k : Fin r.length, r[k] = i then b h.choose else 0
    have ha_get : ∀ (k : ℕ) (hk : k < r.length), a r[k] = b ⟨k, hk⟩ := fun k hk ↦ by
      have hex : ∃ k' : Fin r.length, r[k'] = r[k] := ⟨⟨k, hk⟩, rfl⟩
      simp only [a, hex, ↓reduceDIte]
      exact congrArg b (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hex.choose_spec))
    refine ⟨a, fun i hi ↦ let ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hi
        hki ▸ (ha_get k hk).symm ▸ hwin ⟨k, hk⟩, ?_⟩
    cases r with
    | nil => exact trivial
    | cons c cs =>
      have hpos : 0 < (c :: cs).length := Nat.zero_lt_succ _
      refine ⟨?_, List.isChain_iff_getElem.mpr fun k hk ↦ ?_, ?_⟩
      · have hc := ha_get 0 hpos; simp only [List.getElem_cons_zero] at hc
        rw [hc]; exact hfirst hpos
      · rw [ha_get k (by omega), ha_get (k + 1) hk]; exact hstep k hk
      · rw [List.getLast_eq_getElem _, ha_get ((c :: cs).length - 1) (by omega)]; exact hlast hpos
  · rintro ⟨a, hwin, hraf⟩
    refine ⟨fun k ↦ a r[k], fun k ↦ hwin r[k] (List.getElem_mem _), fun h ↦ ?_, fun k hk ↦ ?_,
      fun h ↦ ?_⟩
    · cases r with | nil => simp at h | cons _ _ => exact hraf.1
    · cases r with
      | nil => simp at hk
      | cons _ _ => exact List.isChain_iff_getElem.mp hraf.2.1 k hk
    · cases r with
      | nil => simp at h
      | cons c cs =>
        change a (c :: cs)[(c :: cs).length - 1] ≤ _
        rw [← List.getLast_eq_getElem (List.cons_ne_nil c cs)]; exact hraf.2.2

/-- Possibly non-elementary capacity- and time-window-feasible route (e.g., an `ng`-route). -/
def IsNonElementaryRoute {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (r : List C) : Prop :=
  r ≠ [] ∧ RouteUsesGraphArcs θ r ∧ routeDemand θ r ≤ θ.capacity ∧
    NonElemRouteArrivalFeasible θ τ r

/-- An elementary feasible route is precisely a duplicate-free non-elementary feasible route. -/
theorem isFeasibleElementaryRoute_iff_nodup {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {r : List C} :
    IsFeasibleElementaryRoute θ τ r ↔ IsNonElementaryRoute θ τ r ∧ r.Nodup :=
  ⟨fun ⟨⟨hne, hnd, harcs, hdem⟩, harr⟩ ↦
      ⟨⟨hne, harcs, hdem, (nonElemRouteArrivalFeasible_iff_of_nodup hnd).mpr harr⟩, hnd⟩,
   fun ⟨⟨hne, harcs, hdem, harr⟩, hnd⟩ ↦
      ⟨⟨hne, hnd, harcs, hdem⟩, (nonElemRouteArrivalFeasible_iff_of_nodup hnd).mp harr⟩⟩

/-- Every binary solution of the set partitioning model over any family `Ω_ng` of non-elementary
feasible routes selects only elementary routes. -/
theorem ngRoute_binary_only_elementary {C : Type*} [Finite C] [DecidableEq C]
    {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)}
    {Ω_ng : Finset (List C)} {useTournament : Bool} {x : List C → ℝ}
    (hnonElem : ∀ r ∈ Ω_ng, IsNonElementaryRoute θ τ r)
    (hx : SetPartitioningFeasible θ F Ω_ng useTournament x)
    {r₀ : List C} (hr₀ : r₀ ∈ Ω_ng) (hx1 : x r₀ = 1) : r₀ ∈ elemRoutesFinset θ τ := by
  rw [mem_elemRoutesFinset_iff, isFeasibleElementaryRoute_iff_nodup]
  refine ⟨hnonElem r₀ hr₀, List.nodup_iff_count_le_one.mpr fun i ↦ ?_⟩
  by_contra hgt
  have h2 : (2 : ℝ) ≤ routeVisitCount r₀ i := by
    unfold routeVisitCount; exact_mod_cast Nat.lt_of_not_ge hgt
  have hsum_ge := Finset.single_le_sum (f := fun r ↦ routeVisitCount r i * x r)
    (fun r hr ↦ mul_nonneg (routeVisitCount_nonneg r i)
      (by rcases hx.1.1 r hr with h0 | h1 <;> linarith)) hr₀
  have hpart := hx.2.1 i
  rw [hx1, mul_one] at hsum_ge; split_ifs at hpart <;> linarith

/-- Relaxing the route family `Ω` to any finite superset `Ω_ng` of non-elementary feasible routes
preserves the exact integer optimal value of the set partitioning model (and of `VRPTWFP`). -/
theorem ngRoute_relaxation_preserves_ip_optVal {C : Type*} [Finite C] [DecidableEq C]
    {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ} (hτ : ∀ i, 0 ≤ (τ i).snd)
    (F : List (ForbiddenPath C)) (Ω_ng : Finset (List C)) (useTournament : Bool)
    (hsub : elemRoutesFinset θ τ ⊆ Ω_ng)
    (hnonElem : ∀ r ∈ Ω_ng, IsNonElementaryRoute θ τ r) :
    spOptVal θ F Ω_ng useTournament = vrptwfpOptVal θ τ F := by
  rw [← spOptVal_eq_vrptwfpOptVal hτ F useTournament]
  refine le_antisymm (spOptVal_anti_routes hsub) (sInf_le_sInf fun _ ⟨x, hx, hv⟩ ↦ ?_)
  have hzero : ∀ r ∉ elemRoutesFinset θ τ, x r = 0 := fun r hr ↦
    if hrng : r ∈ Ω_ng then
      (hx.1.1 r hrng).resolve_right fun hx1 ↦
        hr (ngRoute_binary_only_elementary hnonElem hx hrng hx1)
    else hx.1.2 r hrng
  exact ⟨x, setPartitioningFeasible_restrict hsub hx hzero,
    hv ▸ congrArg (fun t : ℝ ↦ (t : EReal)) (spObj_eq_of_subset hsub hzero).symm⟩

/-- LP relaxation ordering under non-elementary route relaxation: the `ng`-route LP relaxation
lower-bounds the elementary LP relaxation, which in turn lower-bounds `VRPTWFP`. -/
theorem ngRoute_relaxation_lp_bounds {C : Type*} [Finite C] [DecidableEq C]
    {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ} (hτ : ∀ i, 0 ≤ (τ i).snd)
    (F : List (ForbiddenPath C)) (Ω_ng : Finset (List C)) (useTournament : Bool)
    (hsub : elemRoutesFinset θ τ ⊆ Ω_ng) :
    spLPOptVal θ F Ω_ng useTournament ≤
      spLPOptVal θ F (elemRoutesFinset θ τ) useTournament ∧
    spLPOptVal θ F (elemRoutesFinset θ τ) useTournament ≤ vrptwfpOptVal θ τ F :=
  ⟨spLPOptVal_anti_routes hsub,
    spOptVal_eq_vrptwfpOptVal hτ F useTournament ▸
      spLPOptVal_le_spOptVal θ F (elemRoutesFinset θ τ) useTournament⟩

/-! ### Route Enumeration Reduced-Cost Theorem -/

/-- Finset of positive-demand customers `{i ∈ C | 0 < q_i}`. -/
noncomputable def positiveDemandFinset {C : Type*} [Fintype C] (θ : RoutingNetwork C) :
    Finset C := by
  classical exact Finset.univ.filter (fun i ↦ 0 < θ.demand i)

/-- Dual lower bound `∑_{i : q_i > 0} π_i + ∑_k b_k μ_k` associated with customer partitioning
duals `dualCust` and nonpositive cut duals `dualCut`. -/
noncomputable def dualLowerBound {C : Type*} [Fintype C] {m : ℕ} (θ : RoutingNetwork C)
    (dualCust : C → ℝ) (dualCut : Fin m → ℝ) (cutRHS : Fin m → ℝ) : ℝ :=
  ∑ i ∈ positiveDemandFinset θ, dualCust i + ∑ k : Fin m, cutRHS k * dualCut k

/-- Reduced cost `c̄_r = c_r - ∑_{i : q_i > 0} π_i λ_{ir} - ∑_k μ_k a_{kr}` of route `r`. -/
noncomputable def routeReducedCost {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    (θ : RoutingNetwork C) (dualCust : C → ℝ) (dualCut : Fin m → ℝ)
    (cutCoeff : Fin m → List C → ℝ) (r : List C) : ℝ :=
  routeCost θ r -
    ∑ i ∈ positiveDemandFinset θ, dualCust i * routeVisitCount r i -
    ∑ k : Fin m, dualCut k * cutCoeff k r

private theorem sum_bilinear_swap {α β : Type*} (A : Finset α) (B : Finset β)
    (c : β → ℝ) (a : β → α → ℝ) (x : α → ℝ) :
    ∑ r ∈ A, (∑ k ∈ B, c k * a k r) * x r = ∑ k ∈ B, c k * (∑ r ∈ A, a k r * x r) := by
  calc ∑ r ∈ A, (∑ k ∈ B, c k * a k r) * x r
      = ∑ r ∈ A, ∑ k ∈ B, c k * (a k r * x r) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    _ = ∑ k ∈ B, c k * (∑ r ∈ A, a k r * x r) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

/-- Reduced-cost Lagrangian inequality: for any primal vector `x` satisfying the customer
partitioning equations and valid `≤` cut inequalities, `spObj θ Ω x - dualLowerBound` is at least
the reduced-cost-weighted sum `∑_{r ∈ Ω} c̄_r x_r`. -/
theorem spObj_sub_dualLowerBound_ge {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {θ : RoutingNetwork C} {Ω : Finset (List C)} (dualCust : C → ℝ)
    {dualCut cutRHS : Fin m → ℝ} {cutCoeff : Fin m → List C → ℝ} {x : List C → ℝ}
    (hdual : ∀ k, dualCut k ≤ 0)
    (hpart : ∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0)
    (hcut : ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k) :
    ∑ r ∈ Ω, routeReducedCost θ dualCust dualCut cutCoeff r * x r ≤
      spObj θ Ω x - dualLowerBound θ dualCust dualCut cutRHS := by
  have h1 : ∑ r ∈ Ω, (∑ i ∈ positiveDemandFinset θ, dualCust i * routeVisitCount r i) * x r =
      ∑ i ∈ positiveDemandFinset θ, dualCust i := by
    rw [sum_bilinear_swap Ω (positiveDemandFinset θ) dualCust (fun i r ↦ routeVisitCount r i) x]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hpos : 0 < θ.demand i := by simpa [positiveDemandFinset] using hi
      simp [hpart i, hpos]
  have h2 : ∑ k : Fin m, cutRHS k * dualCut k ≤
      ∑ r ∈ Ω, (∑ k : Fin m, dualCut k * cutCoeff k r) * x r := by
    rw [sum_bilinear_swap Ω Finset.univ dualCut cutCoeff x]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm (cutRHS k) (dualCut k)]; exact mul_le_mul_of_nonpos_left (hcut k) (hdual k)
  have hsplit : ∑ r ∈ Ω, routeReducedCost θ dualCust dualCut cutCoeff r * x r = spObj θ Ω x -
      ∑ r ∈ Ω, (∑ i ∈ positiveDemandFinset θ, dualCust i * routeVisitCount r i) * x r -
      ∑ r ∈ Ω, (∑ k : Fin m, dualCut k * cutCoeff k r) * x r := by
    unfold spObj routeReducedCost; simp only [sub_mul, Finset.sum_sub_distrib]
  unfold dualLowerBound; linarith

/-- Weak duality: whenever all routes in `Ω` have nonnegative reduced cost and `x ≥ 0`, the dual
lower bound does not exceed `spObj θ Ω x`. -/
theorem dualLowerBound_le_spObj {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {θ : RoutingNetwork C} {Ω : Finset (List C)} {dualCust : C → ℝ}
    {dualCut cutRHS : Fin m → ℝ} {cutCoeff : Fin m → List C → ℝ} {x : List C → ℝ}
    (hdual : ∀ k, dualCut k ≤ 0)
    (hrc : ∀ r ∈ Ω, 0 ≤ routeReducedCost θ dualCust dualCut cutCoeff r)
    (hx_nonneg : ∀ r ∈ Ω, 0 ≤ x r)
    (hpart : ∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0)
    (hcut : ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k) :
    dualLowerBound θ dualCust dualCut cutRHS ≤ spObj θ Ω x := by
  have hge := spObj_sub_dualLowerBound_ge dualCust hdual hpart hcut
  have hnn := Finset.sum_nonneg fun r hr ↦ mul_nonneg (hrc r hr) (hx_nonneg r hr)
  linarith

private theorem routeReducedCost_le_gap {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {θ : RoutingNetwork C} {Ω : Finset (List C)} {dualCust : C → ℝ}
    {dualCut cutRHS : Fin m → ℝ} {cutCoeff : Fin m → List C → ℝ} {x : List C → ℝ}
    (hdual : ∀ k, dualCut k ≤ 0)
    (hrc : ∀ r ∈ Ω, 0 ≤ routeReducedCost θ dualCust dualCut cutCoeff r)
    (hx_nonneg : ∀ r ∈ Ω, 0 ≤ x r)
    (hpart : ∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0)
    (hcut : ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k)
    {r₀ : List C} (hr₀ : r₀ ∈ Ω) (hx1 : x r₀ = 1) :
    routeReducedCost θ dualCust dualCut cutCoeff r₀ ≤
      spObj θ Ω x - dualLowerBound θ dualCust dualCut cutRHS := by
  have hge := spObj_sub_dualLowerBound_ge dualCust hdual hpart hcut
  have hsingle := Finset.single_le_sum
    (f := fun r ↦ routeReducedCost θ dualCust dualCut cutCoeff r * x r)
    (fun r hr ↦ mul_nonneg (hrc r hr) (hx_nonneg r hr)) hr₀
  rw [hx1, mul_one] at hsingle; linarith

/-- Route enumeration reduced-cost bound (strict version): every route used (`x r = 1`) in a
feasible solution strictly improving upon `UB` has reduced cost strictly less than the duality gap
`UB - dualLowerBound`. -/
theorem routeEnumeration_contains_all_optimal {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {θ : RoutingNetwork C} {Ω : Finset (List C)} {dualCust : C → ℝ}
    {dualCut cutRHS : Fin m → ℝ} {cutCoeff : Fin m → List C → ℝ} {x : List C → ℝ} {UB : ℝ}
    (hdual : ∀ k, dualCut k ≤ 0)
    (hrc : ∀ r ∈ Ω, 0 ≤ routeReducedCost θ dualCust dualCut cutCoeff r)
    (hx_nonneg : ∀ r ∈ Ω, 0 ≤ x r)
    (hpart : ∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0)
    (hcut : ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k)
    (hUB : spObj θ Ω x < UB) {r₀ : List C} (hr₀ : r₀ ∈ Ω) (hx1 : x r₀ = 1) :
    routeReducedCost θ dualCust dualCut cutCoeff r₀ <
      UB - dualLowerBound θ dualCust dualCut cutRHS := by
  linarith [routeReducedCost_le_gap hdual hrc hx_nonneg hpart hcut hr₀ hx1]

/-- Route enumeration reduced-cost bound (nonstrict version): every route used (`x r = 1`) in a
feasible solution with objective at most `UB` has reduced cost at most `UB - dualLowerBound`. -/
theorem routeEnumeration_contains_all_optimal_le {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {θ : RoutingNetwork C} {Ω : Finset (List C)} {dualCust : C → ℝ}
    {dualCut cutRHS : Fin m → ℝ} {cutCoeff : Fin m → List C → ℝ} {x : List C → ℝ} {UB : ℝ}
    (hdual : ∀ k, dualCut k ≤ 0)
    (hrc : ∀ r ∈ Ω, 0 ≤ routeReducedCost θ dualCust dualCut cutCoeff r)
    (hx_nonneg : ∀ r ∈ Ω, 0 ≤ x r)
    (hpart : ∀ i : C, ∑ r ∈ Ω, routeVisitCount r i * x r = if 0 < θ.demand i then 1 else 0)
    (hcut : ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k)
    (hUB : spObj θ Ω x ≤ UB) {r₀ : List C} (hr₀ : r₀ ∈ Ω) (hx1 : x r₀ = 1) :
    routeReducedCost θ dualCust dualCut cutCoeff r₀ ≤
      UB - dualLowerBound θ dualCust dualCut cutRHS := by
  linarith [routeReducedCost_le_gap hdual hrc hx_nonneg hpart hcut hr₀ hx1]

/-- Finiteness of the binary feasible set of the set partitioning model over any finite route
family `Ω`. -/
theorem finite_setPartitioningFeasible {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool) :
    { x | SetPartitioningFeasible θ F Ω useTournament x }.Finite := by
  let f : Finset (List C) → (List C → ℝ) := fun S r ↦ if r ∈ S then 1 else 0
  refine (Set.Finite.image f (Finset.finite_toSet Ω.powerset)).subset fun x hx ↦ ?_
  refine ⟨Ω.filter (fun r ↦ x r = 1), Finset.mem_coe.mpr (Finset.mem_powerset.mpr
    (Finset.filter_subset _ _)), funext fun r ↦ ?_⟩
  dsimp only [f]
  by_cases hrΩ : r ∈ Ω
  · rcases hx.1.1 r hrΩ with h | h <;> simp [hrΩ, h]
  · simp [hrΩ, hx.1.2 r hrΩ]

/-- Attainment of the integer set partitioning optimum whenever the feasible set is nonempty. -/
theorem exists_optimal_setPartitioning {C : Type*} [DecidableEq C] (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (Ω : Finset (List C)) (useTournament : Bool)
    (hne : { x | SetPartitioningFeasible θ F Ω useTournament x }.Nonempty) :
    ∃ x, SetPartitioningFeasible θ F Ω useTournament x ∧
      spOptVal θ F Ω useTournament = (spObj θ Ω x : EReal) := by
  have hfin := (finite_setPartitioningFeasible θ F Ω useTournament).image
    (fun x ↦ (spObj θ Ω x : EReal))
  let s := hfin.toFinset
  have hs : s.Nonempty := hfin.toFinset_nonempty.mpr (hne.image _)
  rcases hfin.mem_toFinset.mp (Finset.min'_mem s hs) with ⟨x, hx, hxeq⟩
  exact ⟨x, hx, le_antisymm (sInf_le ⟨x, hx, rfl⟩)
    (le_sInf fun v hv ↦ hxeq.le.trans (Finset.min'_le s v (hfin.mem_toFinset.mpr hv)))⟩

/-- Reduced route family retaining all routes of `Ω` with reduced cost at most
`UB - dualLowerBound`. -/
noncomputable def reducedRoutesFinset {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    (θ : RoutingNetwork C) (Ω : Finset (List C)) (dualCust : C → ℝ)
    (dualCut cutRHS : Fin m → ℝ) (cutCoeff : Fin m → List C → ℝ) (UB : ℝ) : Finset (List C) := by
  classical
  exact Ω.filter fun r ↦
    routeReducedCost θ dualCust dualCut cutCoeff r ≤ UB - dualLowerBound θ dualCust dualCut cutRHS

/-- Reduced route family retaining all routes of `Ω` with reduced cost strictly less than
`UB - dualLowerBound`. -/
noncomputable def reducedRoutesFinsetStrict {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    (θ : RoutingNetwork C) (Ω : Finset (List C)) (dualCust : C → ℝ)
    (dualCut cutRHS : Fin m → ℝ) (cutCoeff : Fin m → List C → ℝ) (UB : ℝ) : Finset (List C) := by
  classical
  exact Ω.filter fun r ↦
    routeReducedCost θ dualCust dualCut cutCoeff r < UB - dualLowerBound θ dualCust dualCut cutRHS

private theorem spOptVal_eq_of_opt_supported {C : Type*} [DecidableEq C]
    {θ : RoutingNetwork C} {F : List (ForbiddenPath C)} {Ω Ω_red : Finset (List C)}
    {useTournament : Bool} (hsub : Ω_red ⊆ Ω) (hntop : spOptVal θ F Ω useTournament ≠ ⊤)
    (hsupp : ∀ x, SetPartitioningFeasible θ F Ω useTournament x →
      spOptVal θ F Ω useTournament = (spObj θ Ω x : EReal) →
      ∀ r ∈ Ω, x r = 1 → r ∈ Ω_red) :
    spOptVal θ F Ω_red useTournament = spOptVal θ F Ω useTournament := by
  refine le_antisymm ?_ (spOptVal_anti_routes hsub)
  have hne : { x | SetPartitioningFeasible θ F Ω useTournament x }.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hntop (by simp [spOptVal, hempty])
  obtain ⟨x, hx, hopt⟩ := exists_optimal_setPartitioning θ F Ω useTournament hne
  have hzero : ∀ r ∉ Ω_red, x r = 0 := fun r hr ↦
    if hrΩ : r ∈ Ω then (hx.1.1 r hrΩ).resolve_right fun hx1 ↦ hr (hsupp x hx hopt r hrΩ hx1)
    else hx.1.2 r hrΩ
  calc spOptVal θ F Ω_red useTournament
      ≤ (spObj θ Ω_red x : EReal) :=
          sInf_le ⟨x, setPartitioningFeasible_restrict hsub hx hzero, rfl⟩
    _ = (spObj θ Ω x : EReal) := by rw [spObj_eq_of_subset hsub hzero]
    _ = spOptVal θ F Ω useTournament := hopt.symm

/-- Reduced set partitioning model: restricting `Ω` to routes whose reduced cost is at most
`UB - dualLowerBound` preserves the exact integer optimal value whenever `spOptVal ≤ UB`. -/
theorem reducedSetPartitioning_preserves_optVal {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {θ : RoutingNetwork C} {F : List (ForbiddenPath C)} {Ω : Finset (List C)}
    {useTournament : Bool} {dualCust : C → ℝ} {dualCut cutRHS : Fin m → ℝ}
    {cutCoeff : Fin m → List C → ℝ} {UB : ℝ} (hdual : ∀ k, dualCut k ≤ 0)
    (hrc : ∀ r ∈ Ω, 0 ≤ routeReducedCost θ dualCust dualCut cutCoeff r)
    (hvalid : ∀ x, SetPartitioningFeasible θ F Ω useTournament x →
      ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k)
    (hUB : spOptVal θ F Ω useTournament ≤ (UB : EReal)) :
    spOptVal θ F (reducedRoutesFinset θ Ω dualCust dualCut cutRHS cutCoeff UB) useTournament =
      spOptVal θ F Ω useTournament := by
  classical
  refine spOptVal_eq_of_opt_supported (Finset.filter_subset _ _)
    (fun h ↦ not_lt_of_ge (h ▸ hUB) (EReal.coe_lt_top UB)) fun x hx hopt r hrΩ hx1 ↦ ?_
  have hx_nn : ∀ s ∈ Ω, 0 ≤ x s := fun s hs ↦ by rcases hx.1.1 s hs with h0 | h1 <;> linarith
  exact Finset.mem_filter.mpr ⟨hrΩ, routeEnumeration_contains_all_optimal_le hdual hrc hx_nn
    hx.2.1 (hvalid x hx) (EReal.coe_le_coe_iff.mp (hopt ▸ hUB)) hrΩ hx1⟩

/-- Strict-gap reduced set partitioning model: whenever `spOptVal < UB`, restricting `Ω` to
routes whose reduced cost is strictly smaller than `UB - dualLowerBound` preserves the exact
integer optimal value. -/
theorem reducedSetPartitioning_strict_preserves_optVal {C : Type*} [Fintype C] [DecidableEq C]
    {m : ℕ} {θ : RoutingNetwork C} {F : List (ForbiddenPath C)} {Ω : Finset (List C)}
    {useTournament : Bool} {dualCust : C → ℝ} {dualCut cutRHS : Fin m → ℝ}
    {cutCoeff : Fin m → List C → ℝ} {UB : ℝ} (hdual : ∀ k, dualCut k ≤ 0)
    (hrc : ∀ r ∈ Ω, 0 ≤ routeReducedCost θ dualCust dualCut cutCoeff r)
    (hvalid : ∀ x, SetPartitioningFeasible θ F Ω useTournament x →
      ∀ k, ∑ r ∈ Ω, cutCoeff k r * x r ≤ cutRHS k)
    (hUB : spOptVal θ F Ω useTournament < (UB : EReal)) :
    spOptVal θ F (reducedRoutesFinsetStrict θ Ω dualCust dualCut cutRHS cutCoeff UB)
      useTournament = spOptVal θ F Ω useTournament := by
  classical
  refine spOptVal_eq_of_opt_supported (Finset.filter_subset _ _)
    (fun h ↦ not_lt_of_ge (le_top : (UB : EReal) ≤ ⊤) (h ▸ hUB)) fun x hx hopt r hrΩ hx1 ↦ ?_
  have hx_nn : ∀ s ∈ Ω, 0 ≤ x s := fun s hs ↦ by rcases hx.1.1 s hs with h0 | h1 <;> linarith
  exact Finset.mem_filter.mpr ⟨hrΩ, routeEnumeration_contains_all_optimal hdual hrc hx_nn
    hx.2.1 (hvalid x hx) (EReal.coe_lt_coe_iff.mp (hopt ▸ hUB)) hrΩ hx1⟩

end Papers.arxiv_1806_03220

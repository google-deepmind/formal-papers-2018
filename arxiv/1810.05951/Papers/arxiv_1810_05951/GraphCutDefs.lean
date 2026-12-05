module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Shouchuan Zhang, Zhengtang Tan,
   "The relationship between graphs and Nichols braided Lie algebras", arXiv:1810.05951,
   https://arxiv.org/abs/1810.05951v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

/-!
# Topological Order Cuts and Three-Block Cycles on Finite Connected Graphs

Core definitions and duality transport lemmas for linearly ordered finite connected simple graphs:
downward/upward closedness, induced connectedness, unique crossing edges, good `2`-cuts, and
`3`-cycle decompositions `(A, B, C)`.

## Main declarations

- `Papers.arxiv_1810_05951.IsDownClosed`, `Papers.arxiv_1810_05951.IsUpClosed`,
  `Papers.arxiv_1810_05951.IsInducedConnected`, `Papers.arxiv_1810_05951.UniqueEdgeBetween`,
  `Papers.arxiv_1810_05951.IsGoodCutPair`, `Papers.arxiv_1810_05951.IsGoodThreeCycle`,
  `Papers.arxiv_1810_05951.isInducedConnected_singleton`,
  `Papers.arxiv_1810_05951.isInducedConnected_union_or_disjoint`,
  `Papers.arxiv_1810_05951.isInducedConnected_subtype_map`

## Source correspondence

Combinatorial definitions supporting Theorem  in
`main.tex` (`arXiv:1810.05951`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1810_05951

section Definitions

variable {V : Type*}

/-- A subset `A : Finset V` is downward-closed along edges with respect to a linear order on `V`
if no edge enters `A` from a strictly smaller vertex outside `A`. -/
def IsDownClosed [LinearOrder V] (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ x, x < a → G.Adj x a → x ∈ A

/-- A subset `C : Finset V` is upward-closed along edges with respect to a linear order on `V`
if no edge leaves `C` to a strictly larger vertex outside `C`. -/
def IsUpClosed [LinearOrder V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ c ∈ C, ∀ y, c < y → G.Adj c y → y ∈ C

/-- Connectedness of the induced subgraph of `G` on `S : Finset V`. -/
def IsInducedConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

/-- There is a unique edge of `G` with one endpoint in `X` and the other in `Y`. -/
def UniqueEdgeBetween (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y ∧ ∀ x' ∈ X, ∀ y' ∈ Y, G.Adj x' y' → x' = x ∧ y' = y

/-- A downward-closed connected `2`-partition `(A, Aᶜ)` with a unique edge between `A` and `Aᶜ`. -/
def IsGoodCutPair [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (A : Finset V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ IsDownClosed G A ∧
    IsInducedConnected G A ∧ IsInducedConnected G Aᶜ ∧ UniqueEdgeBetween G A Aᶜ

/-- A `3`-cycle partition `(A, B, C)` with `A` downward-closed, `C` upward-closed, all six pieces
`A, B, C, A ∪ B, B ∪ C, C ∪ A` connected, and a unique crossing edge between at least one pair. -/
def IsGoodThreeCycle [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (A B C : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
    Disjoint A B ∧ Disjoint B C ∧ Disjoint C A ∧
    (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C) ∧
    IsDownClosed G A ∧ IsUpClosed G C ∧
    IsInducedConnected G A ∧ IsInducedConnected G B ∧ IsInducedConnected G C ∧
    IsInducedConnected G (A ∪ B) ∧ IsInducedConnected G (B ∪ C) ∧
    IsInducedConnected G (C ∪ A) ∧
    (UniqueEdgeBetween G A B ∨ UniqueEdgeBetween G B C ∨ UniqueEdgeBetween G C A)

end Definitions

section BasicLemmas

variable {V : Type*}

/-- Complementing flips `IsDownClosed` to `IsUpClosed`. -/
theorem isUpClosed_compl_iff [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {A : Finset V} :
    IsUpClosed G Aᶜ ↔ IsDownClosed G A := by
  constructor
  · intro h a ha x hxa hadj
    by_contra hx
    have hxc : x ∈ Aᶜ := Finset.mem_compl.mpr hx
    exact Finset.mem_compl.mp (h x hxc a hxa hadj) ha
  · intro h c hc y hcy hadj
    rw [Finset.mem_compl] at hc ⊢
    intro hy
    exact hc (h y hy c hcy hadj)

/-- Complementing flips `IsUpClosed` to `IsDownClosed`. -/
theorem isDownClosed_compl_iff [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {C : Finset V} :
    IsDownClosed G Cᶜ ↔ IsUpClosed G C := by
  simpa [compl_compl] using (isUpClosed_compl_iff (G := G) (A := Cᶜ)).symm

/-- Induced connectedness is invariant under reversing an order via `OrderDual`. -/
theorem isInducedConnected_dual_iff (G : SimpleGraph V) (S : Finset V) :
    IsInducedConnected (G.comap OrderDual.ofDual) (S.map OrderDual.toDual.toEmbedding) ↔
      IsInducedConnected G S := by
  constructor
  · intro hconn
    have : Nonempty (S : Set V) := by
      rcases hconn.nonempty with ⟨⟨x, hx⟩⟩
      exact ⟨⟨OrderDual.ofDual x, by simpa using hx⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨OrderDual.toDual a, by simpa using ha⟩
      ⟨OrderDual.toDual b, by simpa using hb⟩
    let φ : (G.comap OrderDual.ofDual).induce
          ((S.map OrderDual.toDual.toEmbedding : Finset Vᵒᵈ) : Set Vᵒᵈ) →g
        G.induce (S : Set V) :=
      { toFun := fun z ↦ ⟨OrderDual.ofDual z.1, by simpa using z.2⟩
        map_rel' := fun {_ _} h ↦ h }
    exact ⟨w.map φ⟩
  · intro hconn
    have : Nonempty ((S.map OrderDual.toDual.toEmbedding : Finset Vᵒᵈ) : Set Vᵒᵈ) := by
      rcases hconn.nonempty with ⟨⟨x, hx⟩⟩
      exact ⟨⟨OrderDual.toDual x, by simpa using hx⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨OrderDual.ofDual a, by simpa using ha⟩
      ⟨OrderDual.ofDual b, by simpa using hb⟩
    let φ : G.induce (S : Set V) →g
        (G.comap OrderDual.ofDual).induce
          ((S.map OrderDual.toDual.toEmbedding : Finset Vᵒᵈ) : Set Vᵒᵈ) :=
      { toFun := fun z ↦ ⟨OrderDual.toDual z.1, by simp⟩
        map_rel' := fun {_ _} h ↦ h }
    exact ⟨w.map φ⟩

/-- Induced connectedness transports across any order/set equivalence preserving adjacency. -/
theorem isInducedConnected_of_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (he : ∀ a b, H.Adj a b ↔ G.Adj (e.symm a) (e.symm b))
    {S : Finset V} {T : Finset W} (hST : ∀ x, x ∈ S ↔ e x ∈ T)
    (hS : IsInducedConnected G S) : IsInducedConnected H T := by
  have : Nonempty (T : Set W) := by
    rcases hS.nonempty with ⟨⟨x, hx⟩⟩
    exact ⟨⟨e x, Finset.mem_coe.mpr ((hST x).mp hx)⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have ha' : e.symm a ∈ S := (hST (e.symm a)).mpr (by simpa using Finset.mem_coe.mp ha)
  have hb' : e.symm b ∈ S := (hST (e.symm b)).mpr (by simpa using Finset.mem_coe.mp hb)
  obtain ⟨w⟩ := hS.preconnected ⟨e.symm a, ha'⟩ ⟨e.symm b, hb'⟩
  let φ : G.induce (S : Set V) →g H.induce (T : Set W) :=
    { toFun := fun z ↦ ⟨e z.1, Finset.mem_coe.mpr ((hST z.1).mp (Finset.mem_coe.mp z.2))⟩
      map_rel' := fun {u v} huv ↦ (he (e u.1) (e v.1)).mpr (by simpa using huv) }
  have ha_eq : φ ⟨e.symm a, ha'⟩ = ⟨a, ha⟩ := Subtype.ext (e.apply_symm_apply a)
  have hb_eq : φ ⟨e.symm b, hb'⟩ = ⟨b, hb⟩ := Subtype.ext (e.apply_symm_apply b)
  exact ⟨(w.map φ).copy ha_eq hb_eq⟩

/-- Duality transfers a good `2`-cut on `Vᵒᵈ` back to `V` via taking complements. -/
theorem isGoodCutPair_dual [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (C : Finset V) :
    IsGoodCutPair (G.comap OrderDual.ofDual) (C.map OrderDual.toDual.toEmbedding) →
      IsGoodCutPair G Cᶜ := by
  rintro ⟨hCne, hC'ne, hdown, hconnC, hconnC', huniq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hC'ne with ⟨x', hx'⟩
    exact ⟨OrderDual.ofDual x', Finset.mem_compl.mpr (by simpa using Finset.mem_compl.mp hx')⟩
  · rw [compl_compl]
    rcases hCne with ⟨x', hx'⟩
    exact ⟨OrderDual.ofDual x', by simpa using hx'⟩
  · rw [isDownClosed_compl_iff]
    intro c hc y hcy hadj
    have hmem := hdown (OrderDual.toDual c) (by simpa using hc) (OrderDual.toDual y) hcy hadj.symm
    simpa using hmem
  · refine isInducedConnected_of_equiv OrderDual.ofDual (fun _ _ ↦ Iff.rfl)
      (S := (C.map OrderDual.toDual.toEmbedding)ᶜ) (T := Cᶜ) (fun x ↦ ?_) hconnC'
    simp [Finset.mem_compl]
  · rw [compl_compl]
    exact (isInducedConnected_dual_iff G C).mp hconnC
  · rw [compl_compl]
    rcases huniq with ⟨x', hx', y', hy', hadj, hu⟩
    refine ⟨OrderDual.ofDual y', Finset.mem_compl.mpr (by simpa using Finset.mem_compl.mp hy'),
      OrderDual.ofDual x', by simpa using hx', hadj.symm, fun x hx y hy hxy ↦ ?_⟩
    have hy'' : OrderDual.toDual y ∈ C.map OrderDual.toDual.toEmbedding := by simpa using hy
    have hx'' : OrderDual.toDual x ∈ (C.map OrderDual.toDual.toEmbedding)ᶜ :=
      Finset.mem_compl.mpr (by simpa using Finset.mem_compl.mp hx)
    have heq := hu (OrderDual.toDual y) hy'' (OrderDual.toDual x) hx'' hxy.symm
    exact ⟨congrArg OrderDual.ofDual heq.2, congrArg OrderDual.ofDual heq.1⟩

/-- Duality reverses a good `3`-cycle `(A', B', C')` on `Vᵒᵈ` to `(C, B, A)` on `V`. -/
theorem isGoodThreeCycle_dual [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (A B C : Finset V) :
    IsGoodThreeCycle (G.comap OrderDual.ofDual)
        (A.map OrderDual.toDual.toEmbedding)
        (B.map OrderDual.toDual.toEmbedding)
        (C.map OrderDual.toDual.toEmbedding) →
      IsGoodThreeCycle G C B A := by
  rintro ⟨hAne, hBne, hCne, hAB, hBC, hCA, hcov, hAdown, hCup,
    hcA, hcB, hcC, hcAB, hcBC, hcCA, hedge⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hCne with ⟨x, hx⟩; exact ⟨OrderDual.ofDual x, by simpa using hx⟩
  · rcases hBne with ⟨x, hx⟩; exact ⟨OrderDual.ofDual x, by simpa using hx⟩
  · rcases hAne with ⟨x, hx⟩; exact ⟨OrderDual.ofDual x, by simpa using hx⟩
  · rw [Finset.disjoint_left]; intro x hxC hxB
    exact Finset.disjoint_left.mp hBC (by simpa using hxB : OrderDual.toDual x ∈ _)
      (by simpa using hxC : OrderDual.toDual x ∈ _)
  · rw [Finset.disjoint_left]; intro x hxB hxA
    exact Finset.disjoint_left.mp hAB (by simpa using hxA : OrderDual.toDual x ∈ _)
      (by simpa using hxB : OrderDual.toDual x ∈ _)
  · rw [Finset.disjoint_left]; intro x hxA hxC
    exact Finset.disjoint_left.mp hCA (by simpa using hxC : OrderDual.toDual x ∈ _)
      (by simpa using hxA : OrderDual.toDual x ∈ _)
  · intro v
    rcases hcov (OrderDual.toDual v) with h | h | h
    · right; right; simpa using h
    · right; left; simpa using h
    · left; simpa using h
  · intro c hc y hyc hadj
    have hmem := hCup (OrderDual.toDual c) (by simpa using hc) (OrderDual.toDual y) hyc hadj.symm
    simpa using hmem
  · intro a ha y hay hadj
    have hmem := hAdown (OrderDual.toDual a) (by simpa using ha) (OrderDual.toDual y) hay hadj.symm
    simpa using hmem
  · exact (isInducedConnected_dual_iff G C).mp hcC
  · exact (isInducedConnected_dual_iff G B).mp hcB
  · exact (isInducedConnected_dual_iff G A).mp hcA
  · have hmap : (B ∪ C).map OrderDual.toDual.toEmbedding =
        B.map OrderDual.toDual.toEmbedding ∪ C.map OrderDual.toDual.toEmbedding := by
      ext x; simp
    have : IsInducedConnected G (B ∪ C) :=
      (isInducedConnected_dual_iff G (B ∪ C)).mp (hmap ▸ hcBC)
    simpa [Finset.union_comm] using this
  · have hmap : (A ∪ B).map OrderDual.toDual.toEmbedding =
        A.map OrderDual.toDual.toEmbedding ∪ B.map OrderDual.toDual.toEmbedding := by
      ext x; simp
    have : IsInducedConnected G (A ∪ B) :=
      (isInducedConnected_dual_iff G (A ∪ B)).mp (hmap ▸ hcAB)
    simpa [Finset.union_comm] using this
  · have hmap : (C ∪ A).map OrderDual.toDual.toEmbedding =
        C.map OrderDual.toDual.toEmbedding ∪ A.map OrderDual.toDual.toEmbedding := by
      ext x; simp
    have : IsInducedConnected G (C ∪ A) :=
      (isInducedConnected_dual_iff G (C ∪ A)).mp (hmap ▸ hcCA)
    simpa [Finset.union_comm] using this
  · rcases hedge with h1 | h2 | h3
    · right; left
      rcases h1 with ⟨x, hx, y, hy, hadj, hu⟩
      refine ⟨OrderDual.ofDual y, by simpa using hy, OrderDual.ofDual x, by simpa using hx,
        hadj.symm, fun x' hx' y' hy' h' ↦ ?_⟩
      have heq := hu (OrderDual.toDual y') (by simpa using hy') (OrderDual.toDual x')
        (by simpa using hx') h'.symm
      exact ⟨congrArg OrderDual.ofDual heq.2, congrArg OrderDual.ofDual heq.1⟩
    · left
      rcases h2 with ⟨x, hx, y, hy, hadj, hu⟩
      refine ⟨OrderDual.ofDual y, by simpa using hy, OrderDual.ofDual x, by simpa using hx,
        hadj.symm, fun x' hx' y' hy' h' ↦ ?_⟩
      have heq := hu (OrderDual.toDual y') (by simpa using hy') (OrderDual.toDual x')
        (by simpa using hx') h'.symm
      exact ⟨congrArg OrderDual.ofDual heq.2, congrArg OrderDual.ofDual heq.1⟩
    · right; right
      rcases h3 with ⟨x, hx, y, hy, hadj, hu⟩
      refine ⟨OrderDual.ofDual y, by simpa using hy, OrderDual.ofDual x, by simpa using hx,
        hadj.symm, fun x' hx' y' hy' h' ↦ ?_⟩
      have heq := hu (OrderDual.toDual y') (by simpa using hy') (OrderDual.toDual x')
        (by simpa using hx') h'.symm
      exact ⟨congrArg OrderDual.ofDual heq.2, congrArg OrderDual.ofDual heq.1⟩

theorem isDownClosed_def [LinearOrder V] (G : SimpleGraph V) (A : Finset V) :
    IsDownClosed G A = ∀ a ∈ A, ∀ x, x < a → G.Adj x a → x ∈ A := rfl

theorem isUpClosed_def [LinearOrder V] (G : SimpleGraph V) (C : Finset V) :
    IsUpClosed G C = ∀ c ∈ C, ∀ y, c < y → G.Adj c y → y ∈ C := rfl

theorem isInducedConnected_def (G : SimpleGraph V) (S : Finset V) :
    IsInducedConnected G S = (G.induce (S : Set V)).Connected := rfl

theorem isInducedConnected_singleton (G : SimpleGraph V) (a : V) :
    IsInducedConnected G {a} := by
  have : Nonempty (({a} : Finset V) : Set V) := ⟨⟨a, Finset.mem_singleton_self a⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hx' : x = a := by simpa using hx
  have hy' : y = a := by simpa using hy
  subst hx' hy'
  exact SimpleGraph.Reachable.refl _

theorem isInducedConnected_union_or_disjoint [DecidableEq V] {G : SimpleGraph V}
    {S₁ S₂ : Finset V} (h₁ : IsInducedConnected G S₁) (h₂ : IsInducedConnected G S₂) :
    IsInducedConnected G (S₁ ∪ S₂) ∨
      ∀ a ∈ S₁, ∀ b ∈ S₂, a ≠ b ∧ ¬ G.Adj a b := by
  by_cases hbridge : ∃ a ∈ S₁, ∃ b ∈ S₂, a = b ∨ G.Adj a b
  · left
    rcases hbridge with ⟨a, ha, b, hb, rfl | hadj⟩
    · have : Nonempty ((S₁ ∪ S₂ : Finset V) : Set V) :=
        ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left S₂ ha)⟩⟩
      have hto : ∀ (z : V) (hz : z ∈ S₁ ∪ S₂),
          (G.induce ((S₁ ∪ S₂ : Finset V) : Set V)).Reachable
            ⟨z, Finset.mem_coe.mpr hz⟩
            ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left S₂ ha)⟩ := fun z hz ↦ by
        rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · obtain ⟨w⟩ := h₁.preconnected ⟨z, hz₁⟩ ⟨a, ha⟩
          let φ : G.induce (S₁ : Set V) →g G.induce ((S₁ ∪ S₂ : Finset V) : Set V) :=
            { toFun := fun u ↦ ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left S₂ u.2)⟩
              map_rel' := fun {_ _} h ↦ h }
          exact ⟨w.map φ⟩
        · obtain ⟨w⟩ := h₂.preconnected ⟨z, hz₂⟩ ⟨a, hb⟩
          let φ : G.induce (S₂ : Set V) →g G.induce ((S₁ ∪ S₂ : Finset V) : Set V) :=
            { toFun := fun u ↦ ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_right S₁ u.2)⟩
              map_rel' := fun {_ _} h ↦ h }
          exact ⟨w.map φ⟩
      exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hto x hx).trans (hto y hy).symm⟩
    · have : Nonempty ((S₁ ∪ S₂ : Finset V) : Set V) :=
        ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left S₂ ha)⟩⟩
      have hbridge_reach : (G.induce ((S₁ ∪ S₂ : Finset V) : Set V)).Reachable
          ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left S₂ ha)⟩
          ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right S₁ hb)⟩ :=
        SimpleGraph.Adj.reachable hadj
      have hto : ∀ (z : V) (hz : z ∈ S₁ ∪ S₂),
          (G.induce ((S₁ ∪ S₂ : Finset V) : Set V)).Reachable
            ⟨z, Finset.mem_coe.mpr hz⟩
            ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left S₂ ha)⟩ := fun z hz ↦ by
        rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · obtain ⟨w⟩ := h₁.preconnected ⟨z, hz₁⟩ ⟨a, ha⟩
          let φ : G.induce (S₁ : Set V) →g G.induce ((S₁ ∪ S₂ : Finset V) : Set V) :=
            { toFun := fun u ↦ ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left S₂ u.2)⟩
              map_rel' := fun {_ _} h ↦ h }
          exact ⟨w.map φ⟩
        · obtain ⟨w⟩ := h₂.preconnected ⟨z, hz₂⟩ ⟨b, hb⟩
          let φ : G.induce (S₂ : Set V) →g G.induce ((S₁ ∪ S₂ : Finset V) : Set V) :=
            { toFun := fun u ↦ ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_right S₁ u.2)⟩
              map_rel' := fun {_ _} h ↦ h }
          exact SimpleGraph.Reachable.trans ⟨w.map φ⟩ hbridge_reach.symm
      exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hto x hx).trans (hto y hy).symm⟩
  · right
    push Not at hbridge
    exact hbridge

theorem isInducedConnected_subtype_map {G : SimpleGraph V} {S : Finset V} {X : Finset S}
    (hX : IsInducedConnected (G.induce (S : Set V)) X) :
    IsInducedConnected G (X.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  have : Nonempty ((X.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
    rcases hX.nonempty with ⟨⟨u, hu⟩⟩
    exact ⟨⟨u.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩)⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha'X, ha'eq⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb'X, hb'eq⟩
  obtain ⟨w⟩ := hX.preconnected ⟨a', ha'X⟩ ⟨b', hb'X⟩
  let φ : (G.induce (S : Set V)).induce (X : Set S) →g
      G.induce ((X.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toFun := fun z ↦
        ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨z.1, Finset.mem_coe.mp z.2, rfl⟩)⟩
      map_rel' := fun h ↦ h }
  have ha_eq : φ ⟨a', ha'X⟩ = ⟨a, ha⟩ := Subtype.ext ha'eq
  have hb_eq : φ ⟨b', hb'X⟩ = ⟨b, hb⟩ := Subtype.ext hb'eq
  exact ⟨(w.map φ).copy ha_eq hb_eq⟩

end BasicLemmas

end Papers.arxiv_1810_05951

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Complex

/-!
# Section 4 (Theory): Poset Dimension and Schnyder's Theorem

This module formalizes the order-theoretic foundation of Section 4 of Markus Chimani, Ivo Hedtke,
and Tilo Wiedera, *"Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and
Experiments"* (`arXiv:1804.07143`, `main.tex`, lines 467–493):

* Strict partial orders, realizers (`IsRealizer`), Dushnik–Miller order dimension (`HasOrderDimLE`,
  `orderDim`), the vertex–edge incidence poset (`incidenceLt`), and graph dimension (`graphDim`).
* **Schnyder's Lemma 2.1** (`schnyder_lemma_2_1`, Lemma 1, `main.tex:487–493`):
  characterization of `graphDim G ≤ d` via `d` strict total orders on `V` (`IsSchnyderOrders`).
* **Schnyder's Theorem** (`schnyder_theorem` in `SchnyderNecessity.lean`, Theorem 2,
  `main.tex:478–480`): a finite simple graph is topologically planar if and only if its
  incidence-poset dimension is at most `3`.
  - Sufficiency (`isTopologicallyPlanar_of_graphDim_le_three`, Schnyder Theorem 6.2, proved here):
    direct piecewise-linear two-segment elbow drawing in `ℂ` projected from the `3`-dimensional
    rank map.
  - Necessity (`graphDim_le_three_of_isTopologicallyPlanar`, Schnyder Theorem 4.1, proved in
    `SchnyderSplice.lean` and `SchnyderNecessity.lean`): strong induction on `2`-connected
    near-triangulations via chord splitting and outer-vertex deletion.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. Poset Dimension, Incidence Poset, and Schnyder's Lemma 2.1 -/

section PosetDimension

variable {α V : Type*}

/-- A `d`-tuple of strict total orders `R 0, …, R (d - 1)` on `α` is a **realizer** of a binary
relation `lt` on `α` if `lt` equals the intersection of the `R i` (`main.tex:471–472`). -/
def IsRealizer {d : ℕ} (lt : α → α → Prop) (R : Fin d → α → α → Prop) : Prop :=
  (∀ i : Fin d, IsStrictTotalOrder α (R i)) ∧ ∀ x y : α, lt x y ↔ ∀ i : Fin d, R i x y

theorem isRealizer_iff {d : ℕ} {lt : α → α → Prop} {R : Fin d → α → α → Prop} :
    IsRealizer lt R ↔
      (∀ i : Fin d, IsStrictTotalOrder α (R i)) ∧ ∀ x y : α, lt x y ↔ ∀ i : Fin d, R i x y :=
  Iff.rfl

/-- A relation `lt` on `α` has Dushnik–Miller dimension at most `d` if it admits a `d`-element
realizer. -/
def HasOrderDimLE (lt : α → α → Prop) (d : ℕ) : Prop :=
  ∃ R : Fin d → α → α → Prop, IsRealizer lt R

theorem hasOrderDimLE_iff {lt : α → α → Prop} {d : ℕ} :
    HasOrderDimLE lt d ↔ ∃ R : Fin d → α → α → Prop, IsRealizer lt R :=
  Iff.rfl

/-- The **Dushnik–Miller dimension** `orderDim lt` of a poset `(α, lt)` is the minimum cardinality
over all finite realizers (`main.tex:473`). -/
noncomputable def orderDim (lt : α → α → Prop) : ℕ :=
  sInf {d : ℕ | HasOrderDimLE lt d}

theorem orderDim_eq (lt : α → α → Prop) :
    orderDim lt = sInf {d : ℕ | HasOrderDimLE lt d} := by
  rfl

/-- The vertex–edge **incidence poset** relation `≺_G` on `V ⊕ G.edgeSet` (`main.tex:474`):
`x ≺_G y` if and only if `x` is a vertex `v ∈ V`, `y` is an edge `e ∈ E(G)`, and `v ∈ e`. -/
def incidenceLt (G : SimpleGraph V) : (V ⊕ G.edgeSet) → (V ⊕ G.edgeSet) → Prop
  | Sum.inl v, Sum.inr e => v ∈ e.1
  | _, _ => False

theorem incidenceLt_iff (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    incidenceLt G x y ↔ ∃ v : V, ∃ e : G.edgeSet, x = Sum.inl v ∧ y = Sum.inr e ∧ v ∈ e.1 := by
  cases x <;> cases y <;> simp [incidenceLt]

/-- The **dimension** of a graph `G` is the Dushnik–Miller dimension of its incidence poset
`P_G = (V ∪ E, ≺_G)` (`main.tex:475`). -/
noncomputable def graphDim (G : SimpleGraph V) : ℕ :=
  orderDim (incidenceLt G)

theorem graphDim_eq (G : SimpleGraph V) :
    graphDim G = orderDim (incidenceLt G) := by
  rfl

/-- A `d`-tuple of strict total orders on `V` satisfying Schnyder's Lemma 2.1 conditions
(`main.tex:488–492`): (1) their intersection is empty, and (2) for every edge `{x, y}` and vertex
`z ∉ {x, y}`, some order `R i` satisfies `R i x z ∧ R i y z`. -/
def IsSchnyderOrders (G : SimpleGraph V) {d : ℕ} (R : Fin d → V → V → Prop) : Prop :=
  (∀ i : Fin d, IsStrictTotalOrder V (R i)) ∧
  (∀ x y : V, ¬ ∀ i : Fin d, R i x y) ∧
  (∀ ⦃x y : V⦄, G.Adj x y → ∀ z : V, z ≠ x → z ≠ y → ∃ i : Fin d, R i x z ∧ R i y z)

theorem isSchnyderOrders_iff {G : SimpleGraph V} {d : ℕ} {R : Fin d → V → V → Prop} :
    IsSchnyderOrders G R ↔
      (∀ i : Fin d, IsStrictTotalOrder V (R i)) ∧
      (∀ x y : V, ¬ ∀ i : Fin d, R i x y) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∀ z : V, z ≠ x → z ≠ y → ∃ i : Fin d, R i x z ∧ R i y z) :=
  Iff.rfl

theorem IsSchnyderOrders.isStrictTotalOrder {G : SimpleGraph V} {d : ℕ}
    {R : Fin d → V → V → Prop} (h : IsSchnyderOrders G R) (i : Fin d) :
    IsStrictTotalOrder V (R i) := h.1 i

theorem IsSchnyderOrders.inter_empty {G : SimpleGraph V} {d : ℕ}
    {R : Fin d → V → V → Prop} (h : IsSchnyderOrders G R) (x y : V) :
    ¬ ∀ i : Fin d, R i x y := h.2.1 x y

theorem IsSchnyderOrders.exists_lt {G : SimpleGraph V} {d : ℕ}
    {R : Fin d → V → V → Prop} (h : IsSchnyderOrders G R) {x y : V} (hxy : G.Adj x y)
    (z : V) (hzx : z ≠ x) (hzy : z ≠ y) : ∃ i : Fin d, R i x z ∧ R i y z :=
  h.2.2 hxy z hzx hzy

theorem IsSchnyderOrders.mono {G H : SimpleGraph V} (hle : G ≤ H) {d : ℕ}
    {R : Fin d → V → V → Prop} (hR : IsSchnyderOrders H R) : IsSchnyderOrders G R :=
  ⟨hR.1, hR.2.1, fun _ _ hxy z hzx hzy ↦ hR.2.2 (hle hxy) z hzx hzy⟩

theorem IsSchnyderOrders.comap {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (f x) (f y))
    {d : ℕ} {R : Fin d → W → W → Prop} (hR : IsSchnyderOrders H R) :
    IsSchnyderOrders G (fun i x y ↦ R i (f x) (f y)) := by
  refine ⟨fun i ↦ ?_, fun x y h ↦ hR.2.1 (f x) (f y) h, fun x y hxy z hzx hzy ↦
    hR.2.2 (hf_adj hxy) (f z) (hf_inj.ne hzx) (hf_inj.ne hzy)⟩
  have := hR.1 i
  exact
    { trichotomous := fun a b h1 h2 ↦ by
        rcases trichotomous (r := R i) (f a) (f b) with h | h | h
        · exact (h1 h).elim
        · exact hf_inj h
        · exact (h2 h).elim
      irrefl := fun a h ↦ irrefl_of (R i) (f a) h
      trans := fun _ _ _ h1 h2 ↦ trans_of (R i) h1 h2 }

/-- Auxiliary: pulling back a strict total order along an injective map yields a strict total
order. -/
private lemma isStrictTotalOrder_comap {β γ : Type*} {r : γ → γ → Prop}
    [IsStrictTotalOrder γ r] {f : β → γ} (hf : Function.Injective f) :
    IsStrictTotalOrder β (fun x y ↦ r (f x) (f y)) :=
  { trichotomous := fun a b h1 h2 ↦ by
      rcases trichotomous (r := r) (f a) (f b) with h | h | h
      · exact (h1 h).elim
      · exact hf h
      · exact (h2 h).elim
    irrefl := fun a h ↦ irrefl_of r (f a) h
    trans := fun _ _ _ h1 h2 ↦ trans_of r h1 h2 }

/-- Auxiliary: strict lexicographic product of two strict total orders. -/
private def lexLt {β γ : Type*} (r : β → β → Prop) (s : γ → γ → Prop) :
    (β × γ) → (β × γ) → Prop :=
  fun p q ↦ r p.1 q.1 ∨ (p.1 = q.1 ∧ s p.2 q.2)

private lemma isStrictTotalOrder_lexLt {β γ : Type*} {r : β → β → Prop} {s : γ → γ → Prop}
    [IsStrictTotalOrder β r] [IsStrictTotalOrder γ s] :
    IsStrictTotalOrder (β × γ) (lexLt r s) :=
  { trichotomous := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2 ↦ by
      rcases trichotomous (r := r) a₁ a₂ with h | rfl | h
      · exact (h1 (Or.inl h)).elim
      · rcases trichotomous (r := s) b₁ b₂ with hs | rfl | hs
        · exact (h1 (Or.inr ⟨rfl, hs⟩)).elim
        · rfl
        · exact (h2 (Or.inr ⟨rfl, hs⟩)).elim
      · exact (h2 (Or.inl h)).elim
    irrefl := fun ⟨a, b⟩ h ↦ by
      rcases h with h | ⟨_, h⟩
      · exact irrefl_of r a h
      · exact irrefl_of s b h
    trans := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ h12 h23 ↦ by
      rcases h12 with h1 | ⟨rfl, h1⟩ <;> rcases h23 with h2 | ⟨rfl, h2⟩
      · exact Or.inl (trans_of r h1 h2)
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, trans_of s h1 h2⟩ }

/-- Auxiliary: `HasOrderDimLE (incidenceLt G) d ↔ ∃ R, IsSchnyderOrders G R` for any graph `G`
and any `d : ℕ`. -/
private theorem hasOrderDimLE_incidenceLt_iff (G : SimpleGraph V) (d : ℕ) :
    HasOrderDimLE (incidenceLt G) d ↔ ∃ R : Fin d → V → V → Prop, IsSchnyderOrders G R := by
  classical
  constructor
  · rintro ⟨R', htot', hreal⟩
    refine ⟨fun i x y ↦ R' i (Sum.inl x) (Sum.inl y), ?_, ?_, ?_⟩
    · intro i
      have := htot' i
      exact isStrictTotalOrder_comap Sum.inl_injective
    · intro x y h
      have hinc : incidenceLt G (Sum.inl x) (Sum.inl y) := (hreal _ _).mpr h
      exact hinc
    · intro x y hxy z hzx hzy
      let e : G.edgeSet := ⟨s(x, y), hxy⟩
      have hnot : ¬ incidenceLt G (Sum.inl z) (Sum.inr e) := by
        change z ∉ s(x, y)
        simp [Sym2.mem_iff, hzx, hzy]
      have hnotAll : ¬ ∀ i : Fin d, R' i (Sum.inl z) (Sum.inr e) :=
        fun hall ↦ hnot ((hreal _ _).mpr hall)
      push Not at hnotAll
      obtain ⟨i, hi⟩ := hnotAll
      have := htot' i
      have hne : (Sum.inl z : V ⊕ G.edgeSet) ≠ Sum.inr e := Sum.inl_ne_inr
      have hez : R' i (Sum.inr e) (Sum.inl z) := by
        rcases trichotomous (r := R' i) (Sum.inl z) (Sum.inr e) with h | h | h
        · exact (hi h).elim
        · exact (hne h).elim
        · exact h
      have hxe : R' i (Sum.inl x) (Sum.inr e) :=
        (hreal (Sum.inl x) (Sum.inr e)).mp (by change x ∈ s(x, y); simp) i
      have hye : R' i (Sum.inl y) (Sum.inr e) :=
        (hreal (Sum.inl y) (Sum.inr e)).mp (by change y ∈ s(x, y); simp) i
      exact ⟨i, trans_of (R' i) hxe hez, trans_of (R' i) hye hez⟩
  · rintro ⟨R, htot, hinter, hedge⟩
    -- Fix any strict total order on `G.edgeSet` (from well-ordering) to break edge ties.
    let edgeLt : G.edgeSet → G.edgeSet → Prop := WellOrderingRel
    let optLt : Option G.edgeSet → Option G.edgeSet → Prop
      | none, some _ => True
      | some e₁, some e₂ => edgeLt e₁ e₂
      | _, _ => False
    have hopt : IsStrictTotalOrder (Option G.edgeSet) optLt :=
      { trichotomous := fun a b h1 h2 ↦ by
          cases a with
          | none =>
            cases b with
            | none => rfl
            | some _ => exact (h1 trivial).elim
          | some e₁ =>
            cases b with
            | none => exact (h2 trivial).elim
            | some e₂ =>
              rcases trichotomous (r := edgeLt) e₁ e₂ with h | rfl | h
              · exact (h1 h).elim
              · rfl
              · exact (h2 h).elim
        irrefl := fun a h ↦ by
          cases a with
          | none => exact h
          | some e => exact irrefl_of edgeLt e h
        trans := fun a b c h1 h2 ↦ by
          cases a <;> cases b <;> cases c <;> simp only [optLt] at h1 h2 ⊢
          exact trans_of edgeLt h1 h2 }
    -- For each `i`, pick the maximum endpoint of an edge `e` under `R i`.
    have hexMax : ∀ (i : Fin d) (e : G.edgeSet),
        ∃ m : V, m ∈ e.1 ∧ ∀ w ∈ e.1, w = m ∨ R i w m := by
      intro i ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have := htot i
        rcases trichotomous (r := R i) a b with hab | hab | hba
        · refine ⟨b, by simp, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Or.inr hab
          · exact Or.inl rfl
        · exact (G.ne_of_adj he hab).elim
        · refine ⟨a, by simp, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hba
    let edgeMax (i : Fin d) (e : G.edgeSet) : V := (hexMax i e).choose
    have hedgeMax_mem (i : Fin d) (e : G.edgeSet) : edgeMax i e ∈ e.1 :=
      (hexMax i e).choose_spec.1
    have hedgeMax_le (i : Fin d) (e : G.edgeSet) {w : V} (hw : w ∈ e.1) :
        w = edgeMax i e ∨ R i w (edgeMax i e) :=
      (hexMax i e).choose_spec.2 w hw
    let embed (i : Fin d) : (V ⊕ G.edgeSet) → V × Option G.edgeSet
      | Sum.inl v => (v, none)
      | Sum.inr e => (edgeMax i e, some e)
    have hembed_inj (i : Fin d) : Function.Injective (embed i) := by
      intro x y hxy
      cases x <;> cases y <;> simp only [embed, Prod.mk.injEq, reduceCtorEq,
        Option.some.injEq, and_false, and_true] at hxy
      · exact congrArg Sum.inl hxy
      · exact congrArg Sum.inr hxy.2
    let R' (i : Fin d) (x y : V ⊕ G.edgeSet) : Prop :=
      lexLt (R i) optLt (embed i x) (embed i y)
    refine ⟨R', fun i ↦ ?_, fun x y ↦ ?_⟩
    · have := htot i
      have := isStrictTotalOrder_lexLt (r := R i) (s := optLt)
      exact isStrictTotalOrder_comap (hembed_inj i)
    · cases x with
      | inl u =>
        cases y with
        | inl v =>
          simp only [incidenceLt, false_iff]
          intro hall
          exact hinter u v fun i ↦ by
            have hi := hall i
            rcases hi with h | ⟨_, h⟩
            · exact h
            · exact h.elim
        | inr e =>
          simp only [incidenceLt]
          constructor
          · intro hu i
            have := htot i
            rcases hedgeMax_le i e hu with heq | hlt
            · exact Or.inr ⟨heq, trivial⟩
            · exact Or.inl hlt
          · intro hall
            by_contra hu
            rcases e with ⟨e', he'⟩
            induction e' using Sym2.ind with
            | _ a b =>
              have hua : u ≠ a := fun h ↦ hu (by simp [h])
              have hub : u ≠ b := fun h ↦ hu (by simp [h])
              obtain ⟨i, hai, hbi⟩ := hedge he' u hua hub
              have := htot i
              have hm_lt : R i (edgeMax i ⟨s(a, b), he'⟩) u := by
                rcases Sym2.mem_iff.mp (hedgeMax_mem i ⟨s(a, b), he'⟩) with hma | hmb
                · rwa [hma]
                · rwa [hmb]
              rcases hall i with hlt | ⟨heq, _⟩
              · exact irrefl_of (R i) u (trans_of (R i) hlt hm_lt)
              · dsimp only [embed] at heq
                exact irrefl_of (R i) u (heq ▸ hm_lt)
      | inr e₁ =>
        cases y with
        | inl u =>
          simp only [incidenceLt, false_iff]
          intro hall
          rcases e₁ with ⟨e', he'⟩
          induction e' using Sym2.ind with
          | _ a b =>
            refine hinter a u fun i ↦ ?_
            have := htot i
            have hmu : R i (edgeMax i ⟨s(a, b), he'⟩) u := by
              rcases hall i with hlt | ⟨_, hopt⟩
              · exact hlt
              · exact hopt.elim
            rcases hedgeMax_le i ⟨s(a, b), he'⟩ (by simp : a ∈ s(a, b)) with hma | hma
            · rwa [hma]
            · exact trans_of (R i) hma hmu
        | inr e₂ =>
          simp only [incidenceLt, false_iff]
          intro hall
          by_cases heq : e₁ = e₂
          · subst heq
            by_cases hd0 : d = 0
            · subst hd0
              rcases e₁ with ⟨e', he'⟩
              induction e' using Sym2.ind with
              | _ a b => exact hinter a b fun i ↦ Fin.elim0 i
            · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
              have := htot i₀
              rcases hall i₀ with hlt | ⟨_, hopt⟩
              · exact irrefl_of (R i₀) _ hlt
              · exact irrefl_of edgeLt e₁ hopt
          · -- Distinct edges: pick a vertex `w ∈ e₁` not in `e₂`.
            have hexw : ∃ w : V, w ∈ e₁.1 ∧ w ∉ e₂.1 := by
              rcases e₁ with ⟨e₁', he₁'⟩
              rcases e₂ with ⟨e₂', he₂'⟩
              induction e₁' using Sym2.ind with
              | _ a b =>
                induction e₂' using Sym2.ind with
                | _ c d' =>
                  by_cases ha : a ∈ s(c, d')
                  · by_cases hb : b ∈ s(c, d')
                    · exfalso
                      apply heq
                      apply Subtype.ext
                      have hab : a ≠ b := G.ne_of_adj he₁'
                      have hcd : c ≠ d' := G.ne_of_adj he₂'
                      rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
                        rcases Sym2.mem_iff.mp hb with rfl | rfl
                      · exact (hab rfl).elim
                      · rfl
                      · exact Sym2.eq_swap
                      · exact (hab rfl).elim
                    · exact ⟨b, by simp, hb⟩
                  · exact ⟨a, by simp, ha⟩
            obtain ⟨w, hw1, hw2⟩ := hexw
            rcases e₂ with ⟨e₂', he₂'⟩
            induction e₂' using Sym2.ind with
            | _ c d' =>
              have hwc : w ≠ c := fun h ↦ hw2 (by simp [h])
              have hwd : w ≠ d' := fun h ↦ hw2 (by simp [h])
              obtain ⟨i, hci, hdi⟩ := hedge he₂' w hwc hwd
              have := htot i
              have hm2_lt_w : R i (edgeMax i ⟨s(c, d'), he₂'⟩) w := by
                rcases Sym2.mem_iff.mp (hedgeMax_mem i ⟨s(c, d'), he₂'⟩) with hmc | hmd
                · rwa [hmc]
                · rwa [hmd]
              have hm2_lt_m1 : R i (edgeMax i ⟨s(c, d'), he₂'⟩) (edgeMax i e₁) := by
                rcases hedgeMax_le i e₁ hw1 with hwm | hwm
                · rwa [← hwm]
                · exact trans_of (R i) hm2_lt_w hwm
              rcases hall i with hlt | ⟨heq_m, _⟩
              · exact irrefl_of (R i) _ (trans_of (R i) hlt hm2_lt_m1)
              · dsimp only [embed] at heq_m
                exact irrefl_of (R i) _ (heq_m ▸ hm2_lt_m1)

/-- Auxiliary: every finite simple graph has finite incidence-poset dimension
(at most `|V| + 2`). -/
private lemma exists_isSchnyderOrders_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ d : ℕ, ∃ R : Fin d → V → V → Prop, IsSchnyderOrders G R := by
  cases nonempty_fintype V
  classical
  let e := Fintype.equivFin V
  let n := Fintype.card V
  let R : Fin (n + 2) → V → V → Prop := fun i x y ↦
    if h0 : i.1 = 0 then e x < e y
    else if h1 : i.1 = 1 then e y < e x
    else
      let z : V := e.symm ⟨i.1 - 2, by omega⟩
      if x = z then False
      else if y = z then True
      else e x < e y
  refine ⟨n + 2, R, fun i ↦ ?_, fun x y hall ↦ ?_, fun x y hxy z hzx hzy ↦ ?_⟩
  · by_cases h0 : i.1 = 0
    · simp only [R, h0, ↓reduceDIte]
      exact isStrictTotalOrder_comap e.injective
    · by_cases h1 : i.1 = 1
      · simp only [R, h1, ↓reduceDIte]
        have : IsStrictTotalOrder (Fin n) (fun a b ↦ b < a) :=
          { trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            irrefl := fun a h ↦ lt_irrefl a h
            trans := fun _ _ _ h1 h2 ↦ lt_trans h2 h1 }
        exact isStrictTotalOrder_comap (r := fun a b : Fin n ↦ b < a) e.injective
      · let z : V := e.symm ⟨i.1 - 2, by omega⟩
        let key : V → Bool × Fin n := fun v ↦ (decide (v = z), e v)
        have hkey_inj : Function.Injective key := fun a b hab ↦
          e.injective (congrArg Prod.snd hab)
        have : IsStrictTotalOrder Bool (fun a b ↦ a = false ∧ b = true) :=
          { trichotomous := fun a b h1 h2 ↦ by cases a <;> cases b <;> simp at h1 h2 ⊢
            irrefl := fun a h ↦ by cases a <;> simp at h
            trans := fun a b c h1 h2 ↦ by cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢ }
        have := isStrictTotalOrder_lexLt (r := fun a b : Bool ↦ a = false ∧ b = true)
          (s := (· < · : Fin n → Fin n → Prop))
        have hEq : R i = fun a b ↦
            lexLt (fun p q : Bool ↦ p = false ∧ q = true) (· < ·) (key a) (key b) := by
          funext a b
          simp only [R, h0, h1, ↓reduceDIte, lexLt, key]
          by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb, z]
        rw [hEq]
        exact isStrictTotalOrder_comap hkey_inj
  · have h0 : e x < e y := by simpa [R] using hall ⟨0, by omega⟩
    have h1 : e y < e x := by simpa [R] using hall ⟨1, by omega⟩
    exact lt_asymm h0 h1
  · let i : Fin (n + 2) := ⟨(e z).1 + 2, by omega⟩
    have hi0 : i.1 ≠ 0 := by dsimp only [i]; omega
    have hi1 : i.1 ≠ 1 := by dsimp only [i]; omega
    have hz_eq : e.symm ⟨i.1 - 2, by omega⟩ = z := by
      have : (⟨i.1 - 2, by omega⟩ : Fin n) = e z := Fin.ext (by dsimp only [i]; omega)
      rw [this, e.symm_apply_apply]
    refine ⟨i, ?_, ?_⟩
    · simp only [R, hi0, hi1, ↓reduceDIte, hz_eq, hzx.symm, ↓reduceIte]
    · simp only [R, hi0, hi1, ↓reduceDIte, hz_eq, hzy.symm, ↓reduceIte]

/-- Auxiliary: `IsSchnyderOrders` is monotone in the number of total orders `d`. -/
private lemma exists_isSchnyderOrders_mono {G : SimpleGraph V} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (h : ∃ R : Fin d₁ → V → V → Prop, IsSchnyderOrders G R) :
    ∃ R : Fin d₂ → V → V → Prop, IsSchnyderOrders G R := by
  obtain ⟨R, htot, hinter, hedge⟩ := h
  by_cases hd0 : d₁ = 0
  · subst hd0
    have hemp : IsEmpty V := ⟨fun v ↦ hinter v v (fun i ↦ Fin.elim0 i)⟩
    refine ⟨fun _ _ _ ↦ False, fun _ ↦ ?_, fun x ↦ hemp.elim x, fun x ↦ hemp.elim x⟩
    exact
      { trichotomous := fun x ↦ hemp.elim x
        irrefl := fun x ↦ hemp.elim x
        trans := fun x ↦ hemp.elim x }
  · let clamp : Fin d₂ → Fin d₁ := fun i ↦
      if hi : i.1 < d₁ then ⟨i.1, hi⟩ else ⟨0, Nat.pos_of_ne_zero hd0⟩
    refine ⟨fun i ↦ R (clamp i), fun i ↦ htot (clamp i), fun x y hall ↦ hinter x y fun j ↦ ?_,
      fun x y hxy z hzx hzy ↦ ?_⟩
    · have hj : clamp ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = j := by
        dsimp only [clamp]; simp [j.2]
      simpa only [hj] using hall ⟨j.1, lt_of_lt_of_le j.2 hle⟩
    · obtain ⟨j, hjx, hjy⟩ := hedge hxy z hzx hzy
      have hj : clamp ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = j := by
        dsimp only [clamp]; simp [j.2]
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, by simpa only [hj] using hjx,
        by simpa only [hj] using hjy⟩

/-- **Schnyder's Lemma 2.1** (Lemma 1, `main.tex:487–493`): a finite simple graph `G` has
incidence-poset dimension at most `d` if and only if there exist `d` strict total orders
`<_0, …, <_{d-1}` on `V` whose intersection is empty and such that for every edge `{x, y}` and
vertex `z ∉ {x, y}`, some `<_i` satisfies `x <_i z ∧ y <_i z`. -/
theorem schnyder_lemma_2_1 [Finite V] (G : SimpleGraph V) (d : ℕ) :
    graphDim G ≤ d ↔ ∃ R : Fin d → V → V → Prop, IsSchnyderOrders G R := by
  have hne : {k : ℕ | HasOrderDimLE (incidenceLt G) k}.Nonempty := by
    obtain ⟨k, R, hR⟩ := exists_isSchnyderOrders_of_finite G
    exact ⟨k, (hasOrderDimLE_incidenceLt_iff G k).mpr ⟨R, hR⟩⟩
  constructor
  · intro hle
    have hmem : HasOrderDimLE (incidenceLt G) (graphDim G) := Nat.sInf_mem hne
    exact exists_isSchnyderOrders_mono hle ((hasOrderDimLE_incidenceLt_iff G _).mp hmem)
  · intro hR
    exact Nat.sInf_le ((hasOrderDimLE_incidenceLt_iff G d).mpr hR)

end PosetDimension

/-! ### 2. Schnyder's Theorem (Sufficiency): `graphDim G ≤ 3 → IsTopologicallyPlanar G` -/

section SchnyderSufficiency

variable {V : Type*}

/-- Projection `(x₀, x₁, x₂) ↦ (x₀ - x₂) + i (x₁ - x₂) ∈ ℂ` along the diagonal `(1, 1, 1)`. -/
private def diagProj (x : Fin 3 → ℝ) : ℂ :=
  ⟨x 0 - x 2, x 1 - x 2⟩

private lemma diagProj_eq_iff (x y : Fin 3 → ℝ) :
    diagProj x = diagProj y ↔ ∃ c : ℝ, ∀ i : Fin 3, y i = x i + c := by
  constructor
  · intro h
    have hre : x 0 - x 2 = y 0 - y 2 := congrArg Complex.re h
    have him : x 1 - x 2 = y 1 - y 2 := congrArg Complex.im h
    refine ⟨y 2 - x 2, fun i ↦ ?_⟩
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
    rcases hfin3 i with rfl | rfl | rfl <;> linarith
  · rintro ⟨c, hc⟩
    apply Complex.ext
    · change x 0 - x 2 = y 0 - y 2; have := hc 0; have := hc 2; linarith
    · change x 1 - x 2 = y 1 - y 2; have := hc 1; have := hc 2; linarith

/-- Two-segment piecewise-linear path in `ℝ³` from `x` to `max x y` (for `t ∈ [0, 1/2]`) and from
`max x y` to `y` (for `t ∈ [1/2, 1]`). -/
private def elbowPt (x y : Fin 3 → ℝ) (t : unitInterval) (i : Fin 3) : ℝ :=
  (1 - min (2 * (t : ℝ)) 1) * x i +
    (min (2 * (t : ℝ)) 1 - max (2 * (t : ℝ) - 1) 0) * max (x i) (y i) +
    max (2 * (t : ℝ) - 1) 0 * y i

private lemma elbowPt_zero (x y : Fin 3 → ℝ) : elbowPt x y 0 = x := by
  funext i
  simp [elbowPt]

private lemma elbowPt_one (x y : Fin 3 → ℝ) : elbowPt x y 1 = y := by
  funext i
  simp only [elbowPt, Set.Icc.coe_one]
  norm_num

private lemma elbowPt_symm (x y : Fin 3 → ℝ) (t : unitInterval) :
    elbowPt y x (unitInterval.symm t) = elbowPt x y t := by
  funext i
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hmin : min (2 * (1 - (t : ℝ))) 1 = 1 - max (2 * (t : ℝ) - 1) 0 := by
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hmax : max (2 * (1 - (t : ℝ)) - 1) 0 = 1 - min (2 * (t : ℝ)) 1 := by
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  simp only [elbowPt, unitInterval.coe_symm_eq, hmin, hmax, max_comm (y i) (x i)]
  ring

private lemma elbowPt_first_half (x y : Fin 3 → ℝ) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2)
    (i : Fin 3) :
    elbowPt x y t i = (1 - 2 * (t : ℝ)) * x i + (2 * (t : ℝ)) * max (x i) (y i) := by
  have hmin : min (2 * (t : ℝ)) 1 = 2 * (t : ℝ) := min_eq_left (by linarith)
  have hmax : max (2 * (t : ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
  simp only [elbowPt, hmin, hmax]
  ring

private lemma elbowPt_second_half (x y : Fin 3 → ℝ) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ))
    (i : Fin 3) :
    elbowPt x y t i = (1 - 2 * (1 - (t : ℝ))) * y i + (2 * (1 - (t : ℝ))) * max (x i) (y i) := by
  have hmin : min (2 * (t : ℝ)) 1 = 1 := min_eq_right (by linarith)
  have hmax : max (2 * (t : ℝ) - 1) 0 = 2 * (t : ℝ) - 1 := max_eq_left (by linarith)
  simp only [elbowPt, hmin, hmax]
  ring

private lemma continuous_diagProj_elbowPt (x y : Fin 3 → ℝ) :
    Continuous (fun t : unitInterval ↦ diagProj (elbowPt x y t)) := by
  have hcoord : ∀ i : Fin 3, Continuous (fun t : unitInterval ↦ elbowPt x y t i) := fun i ↦ by
    unfold elbowPt
    fun_prop
  have hre : Continuous (fun t : unitInterval ↦ elbowPt x y t 0 - elbowPt x y t 2) :=
    (hcoord 0).sub (hcoord 2)
  have him : Continuous (fun t : unitInterval ↦ elbowPt x y t 1 - elbowPt x y t 2) :=
    (hcoord 1).sub (hcoord 2)
  exact Complex.continuous_ofReal.comp hre |>.add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I))) |>.congr
      fun t ↦ by
        apply Complex.ext <;> simp [diagProj]

/-- **Schnyder's Theorem (Sufficiency, Theorem 6.2 of Schnyder 1989)**: if a finite simple graph `G`
has `graphDim G ≤ 3`, then `G` admits a topological planar drawing in `ℂ` (whose edges are
two-segment piecewise-linear elbows projected along `(1, 1, 1)`). -/
theorem isTopologicallyPlanar_of_graphDim_le_three [Finite V] {G : SimpleGraph V}
    (hdim : graphDim G ≤ 3) : G.IsTopologicallyPlanar := by
  cases nonempty_fintype V
  classical
  obtain ⟨R, htot, hinter, hedge⟩ := (schnyder_lemma_2_1 G 3).mp hdim
  -- Coordinate map `p v i := #{w | R i w v} ∈ ℝ`.
  let p : V → Fin 3 → ℝ := fun v i ↦
    ((Finset.univ.filter fun w : V ↦ R i w v).card : ℝ)
  have hp_lt_iff : ∀ (i : Fin 3) (u v : V), p u i < p v i ↔ R i u v := by
    intro i u v
    have := htot i
    have hlt_imp : ∀ a b : V, R i a b → p a i < p b i := fun a b hab ↦ by
      dsimp only [p]
      exact Nat.cast_lt.mpr (Finset.card_lt_card
        (Finset.ssubset_iff_of_subset
          (fun w hw ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, trans_of (R i) (Finset.mem_filter.mp hw).2 hab⟩)
          |>.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
            fun ha ↦ irrefl_of (R i) a (Finset.mem_filter.mp ha).2⟩))
    refine ⟨fun hlt ↦ ?_, hlt_imp u v⟩
    rcases trichotomous (r := R i) u v with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hlt_imp v u h)).elim
  have hp_inj : ∀ (i : Fin 3) (u v : V), p u i = p v i → u = v := by
    intro i u v heq
    have := htot i
    rcases trichotomous (r := R i) u v with h | h | h
    · exact ((hp_lt_iff i u v).mpr h).ne heq |>.elim
    · exact h
    · exact ((hp_lt_iff i v u).mpr h).ne heq.symm |>.elim
  have hp_not_all_lt : ∀ u v : V, ¬ ∀ i : Fin 3, p u i < p v i :=
    fun u v hall ↦ hinter u v fun i ↦ (hp_lt_iff i u v).mp (hall i)
  have hp_exists_gt_of_ne : ∀ u v : V, u ≠ v → ∃ i : Fin 3, p v i < p u i := by
    intro u v hne
    by_contra hall; push Not at hall
    refine hp_not_all_lt u v fun i ↦ lt_of_le_of_ne (hall i) (fun h ↦ hne (hp_inj i u v h))
  have hp_edge_dom : ∀ ⦃u v : V⦄, G.Adj u v → ∀ z : V, z ≠ u → z ≠ v →
      ∃ i : Fin 3, max (p u i) (p v i) < p z i := by
    intro u v huv z hzu hzv
    obtain ⟨i, hui, hvi⟩ := hedge huv z hzu hzv
    exact ⟨i, max_lt ((hp_lt_iff i u z).mpr hui) ((hp_lt_iff i v z).mpr hvi)⟩
  -- Core non-crossing lemma for any two half-segments `(1 - s) p u + s (p u ∨ p v)` with `s ∈ (0,
  -- 1]`.
  let seg (u v : V) (s : ℝ) (i : Fin 3) : ℝ := (1 - s) * p u i + s * max (p u i) (p v i)
  have hseg_ge : ∀ u v s i, 0 ≤ s → p u i ≤ seg u v s i := fun u v s i hs ↦ by
    dsimp only [seg]
    have hle : p u i ≤ max (p u i) (p v i) := le_max_left _ _
    nlinarith
  have hseg_le : ∀ u v s i, s ≤ 1 → seg u v s i ≤ max (p u i) (p v i) := fun u v s i hs ↦ by
    dsimp only [seg]
    have hle : p u i ≤ max (p u i) (p v i) := le_max_left _ _
    nlinarith
  have hnot_lt_max : ∀ ⦃u v : V⦄, G.Adj u v →
    ∀ w : V, ¬ ∀ i : Fin 3, p w i < max (p u i) (p v i) := by
    intro u v huv w hall
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨i, hi⟩ := hp_exists_gt_of_ne w v huv.ne
      have hmax : max (p w i) (p v i) = p w i := max_eq_left hi.le
      have := hall i; rw [hmax] at this; linarith
    · by_cases hwv : w = v
      · subst hwv
        obtain ⟨i, hi⟩ := hp_exists_gt_of_ne w u huv.ne.symm
        have hmax : max (p u i) (p w i) = p w i := max_eq_right hi.le
        have := hall i; rw [hmax] at this; linarith
      · obtain ⟨i, hi⟩ := hp_edge_dom huv w hwu hwv
        have := hall i; linarith
  have hseg_eq_imp : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
      {s₁ s₂ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ ≤ 1) (hs₂ : 0 < s₂ ∧ s₂ ≤ 1),
      diagProj (seg u₁ v₁ s₁) = diagProj (seg u₂ v₂ s₂) →
      (u₁ = u₂ ∧ v₁ = v₂ ∧ s₁ = s₂) ∨ (u₁ = v₂ ∧ v₁ = u₂ ∧ s₁ = 1 ∧ s₂ = 1) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ s₁ s₂ hs₁ hs₂ hproj
    obtain ⟨c, hc⟩ := (diagProj_eq_iff _ _).mp hproj
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with hneg | hzero | hpos
      · exfalso
        refine hnot_lt_max h₁ u₂ fun i ↦ ?_
        have hle1 := hseg_ge u₂ v₂ s₂ i hs₂.1.le
        have hle2 := hseg_le u₁ v₁ s₁ i hs₁.2
        have hci := hc i
        linarith
      · exact hzero
      · exfalso
        refine hnot_lt_max h₂ u₁ fun i ↦ ?_
        have hle1 := hseg_ge u₁ v₁ s₁ i hs₁.1.le
        have hle2 := hseg_le u₂ v₂ s₂ i hs₂.2
        have hci := hc i
        linarith
    have heq : ∀ i : Fin 3, seg u₁ v₁ s₁ i = seg u₂ v₂ s₂ i := fun i ↦ by
      have := hc i; linarith
    have hu1_mem : u₁ = u₂ ∨ u₁ = v₂ := by
      by_contra hnot; push Not at hnot
      obtain ⟨i, hi⟩ := hp_edge_dom h₂ u₁ hnot.1 hnot.2
      have := hseg_ge u₁ v₁ s₁ i hs₁.1.le
      have := hseg_le u₂ v₂ s₂ i hs₂.2
      have := heq i
      linarith
    have hu2_mem : u₂ = u₁ ∨ u₂ = v₁ := by
      by_contra hnot; push Not at hnot
      obtain ⟨i, hi⟩ := hp_edge_dom h₁ u₂ hnot.1 hnot.2
      have := hseg_ge u₂ v₂ s₂ i hs₂.1.le
      have := hseg_le u₁ v₁ s₁ i hs₁.2
      have := heq i
      linarith
    by_cases hu_eq : u₁ = u₂
    · subst hu_eq
      have hdiff : ∀ i : Fin 3, s₁ * (max (p u₁ i) (p v₁ i) - p u₁ i) =
          s₂ * (max (p u₁ i) (p v₂ i) - p u₁ i) := fun i ↦ by
        have := heq i; dsimp only [seg] at this; linarith
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        rcases le_total s₂ s₁ with hle | hle
        · obtain ⟨i, hi⟩ := hp_edge_dom h₂ v₁ h₁.ne.symm hne
          have hdi := hdiff i
          have hnn : 0 ≤ max (p u₁ i) (p v₁ i) - p u₁ i := sub_nonneg.mpr (le_max_left _ _)
          have h1 : s₂ * (max (p u₁ i) (p v₁ i) - p u₁ i) ≤
              s₁ * (max (p u₁ i) (p v₁ i) - p u₁ i) :=
            mul_le_mul_of_nonneg_right hle hnn
          have h2 : max (p u₁ i) (p v₁ i) - p u₁ i ≤ max (p u₁ i) (p v₂ i) - p u₁ i :=
            le_of_mul_le_mul_left (h1.trans_eq hdi) hs₂.1
          have hle_v : p v₁ i ≤ max (p u₁ i) (p v₁ i) := le_max_right _ _
          linarith
        · obtain ⟨i, hi⟩ := hp_edge_dom h₁ v₂ h₂.ne.symm (Ne.symm hne)
          have hdi := hdiff i
          have hnn : 0 ≤ max (p u₁ i) (p v₂ i) - p u₁ i := sub_nonneg.mpr (le_max_left _ _)
          have h1 : s₁ * (max (p u₁ i) (p v₂ i) - p u₁ i) ≤
              s₂ * (max (p u₁ i) (p v₂ i) - p u₁ i) :=
            mul_le_mul_of_nonneg_right hle hnn
          have h2 : max (p u₁ i) (p v₂ i) - p u₁ i ≤ max (p u₁ i) (p v₁ i) - p u₁ i :=
            le_of_mul_le_mul_left (h1.trans_eq hdi.symm) hs₁.1
          have hle_v : p v₂ i ≤ max (p u₁ i) (p v₂ i) := le_max_right _ _
          linarith
      subst hv_eq
      obtain ⟨i, hi⟩ := hp_exists_gt_of_ne v₁ u₁ h₁.ne.symm
      have hpos : 0 < max (p u₁ i) (p v₁ i) - p u₁ i := by
        rw [max_eq_right hi.le]; linarith
      have hs_eq : s₁ = s₂ := mul_right_cancel₀ hpos.ne' (hdiff i)
      exact Or.inl ⟨rfl, rfl, hs_eq⟩
    · have hv2 : u₁ = v₂ := hu1_mem.resolve_left hu_eq
      have hv1 : u₂ = v₁ := hu2_mem.resolve_left (Ne.symm hu_eq)
      subst hv2; subst hv1
      have hs2_eq : s₂ = 1 := by
        by_contra hne
        have hlt : s₂ < 1 := lt_of_le_of_ne hs₂.2 hne
        obtain ⟨i, hi⟩ := hp_exists_gt_of_ne u₁ u₂ hu_eq
        have hmax : max (p u₁ i) (p u₂ i) = p u₁ i := max_eq_left hi.le
        have hmax2 : max (p u₂ i) (p u₁ i) = p u₁ i := max_eq_right hi.le
        have h1 : seg u₁ u₂ s₁ i = p u₁ i := by dsimp only [seg]; rw [hmax]; ring
        have h2' : seg u₂ u₁ s₂ i < p u₁ i := by dsimp only [seg]; rw [hmax2]; nlinarith
        linarith [heq i]
      have hs1_eq : s₁ = 1 := by
        by_contra hne
        have hlt : s₁ < 1 := lt_of_le_of_ne hs₁.2 hne
        obtain ⟨i, hi⟩ := hp_exists_gt_of_ne u₂ u₁ (Ne.symm hu_eq)
        have hmax : max (p u₁ i) (p u₂ i) = p u₂ i := max_eq_right hi.le
        have hmax2 : max (p u₂ i) (p u₁ i) = p u₂ i := max_eq_left hi.le
        have h2' : seg u₂ u₁ s₂ i = p u₂ i := by dsimp only [seg]; rw [hmax2]; ring
        have h1 : seg u₁ u₂ s₁ i < p u₂ i := by dsimp only [seg]; rw [hmax]; nlinarith
        linarith [heq i]
      exact Or.inr ⟨rfl, rfl, hs1_eq, hs2_eq⟩
  -- Build the planar drawing `(ν, γ)` in `ℂ`.
  let ν : V → ℂ := fun v ↦ diagProj (p v)
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v _ ↦
    { toFun := fun t ↦ diagProj (elbowPt (p u) (p v) t)
      continuous_toFun := continuous_diagProj_elbowPt (p u) (p v)
      source' := by simp [ν, elbowPt_zero]
      target' := by simp [ν, elbowPt_one] }
  have hν_inj : Function.Injective ν := by
    intro u v heq
    obtain ⟨c, hc⟩ := (diagProj_eq_iff (p u) (p v)).mp heq
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with hneg | hzero | hpos
      · exact (hp_not_all_lt v u fun i ↦ by have := hc i; linarith).elim
      · exact hzero
      · exact (hp_not_all_lt u v fun i ↦ by have := hc i; linarith).elim
    exact hp_inj 0 u v (show p u 0 = p v 0 by have := hc 0; linarith)
  have hno_vert : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V),
      ν w ∉ γ h '' Set.Ioo (0 : unitInterval) 1 := by
    intro u v h w ⟨t, ht, hEq⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hseg_hit : ∀ {a b : V} (hab : G.Adj a b) {s : ℝ} (hs : 0 < s ∧ s ≤ 1),
        diagProj (seg a b s) ≠ diagProj (p w) := by
      intro a b hab s hs hproj
      obtain ⟨c, hc⟩ := (diagProj_eq_iff _ _).mp hproj
      rcases lt_or_ge c 0 with hneg | hnn
      · refine hnot_lt_max hab w fun i ↦ ?_
        have := hseg_le a b s i hs.2
        have := hc i
        linarith
      · have hle : ∀ i : Fin 3, p a i ≤ p w i := fun i ↦ by
          have := hseg_ge a b s i hs.1.le; have := hc i; linarith
        have haw : a = w := by
          by_contra hne
          obtain ⟨i, hi⟩ := hp_exists_gt_of_ne a w hne
          linarith [hle i]
        subst haw
        obtain ⟨i, hi⟩ := hp_exists_gt_of_ne b a hab.ne.symm
        have h1 : p a i < seg a b s i := by
          dsimp only [seg]; rw [max_eq_right hi.le]; nlinarith
        have := hc i
        linarith
    by_cases hhalf : (t : ℝ) ≤ 1 / 2
    · have hpt : elbowPt (p u) (p v) t = seg u v (2 * (t : ℝ)) :=
        funext fun i ↦ elbowPt_first_half (p u) (p v) t hhalf i
      dsimp only [γ, ν, Path.coe_mk_mk] at hEq
      rw [hpt] at hEq
      exact hseg_hit h ⟨by linarith, by linarith⟩ hEq
    · have hpt : elbowPt (p u) (p v) t = seg v u (2 * (1 - (t : ℝ))) :=
        funext fun i ↦ by
          rw [elbowPt_second_half (p u) (p v) t (le_of_not_ge hhalf) i, max_comm]
      dsimp only [γ, ν, Path.coe_mk_mk] at hEq
      rw [hpt] at hEq
      exact hseg_hit h.symm ⟨by linarith, by linarith⟩ hEq
  refine isTopologicallyPlanar_iff.mpr
    ⟨ν, γ, isPlanarDrawing_iff.mpr ⟨hν_inj, ?_, ?_, hno_vert, ?_⟩⟩
  · -- Injectivity of each edge arc `γ h`.
    intro u v h t₁ t₂ hEq
    by_cases ht1_0 : t₁ = 0
    · subst ht1_0
      by_cases ht2_0 : t₂ = 0
      · exact ht2_0.symm
      · by_cases ht2_1 : t₂ = 1
        · subst ht2_1; exact (h.ne (hν_inj (by simpa [γ, elbowPt_zero,
          elbowPt_one] using hEq))).elim
        · have ht2_ioo : t₂ ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t₂ from t₂.2.1) (Ne.symm ht2_0),
             lt_of_le_of_ne (show t₂ ≤ 1 from t₂.2.2) ht2_1⟩
          exact (hno_vert h u ⟨t₂, ht2_ioo, by simpa [γ, elbowPt_zero] using hEq.symm⟩).elim
    · by_cases ht1_1 : t₁ = 1
      · subst ht1_1
        by_cases ht2_0 : t₂ = 0
        · subst ht2_0; exact (h.ne (hν_inj (by simpa [γ, elbowPt_zero,
          elbowPt_one] using hEq.symm))).elim
        · by_cases ht2_1 : t₂ = 1
          · exact ht2_1.symm
          · have ht2_ioo : t₂ ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t₂ from t₂.2.1) (Ne.symm ht2_0),
               lt_of_le_of_ne (show t₂ ≤ 1 from t₂.2.2) ht2_1⟩
            exact (hno_vert h v ⟨t₂, ht2_ioo, by simpa [γ, elbowPt_one] using hEq.symm⟩).elim
      · have ht1_ioo : t₁ ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t₁ from t₁.2.1) (Ne.symm ht1_0),
           lt_of_le_of_ne (show t₁ ≤ 1 from t₁.2.2) ht1_1⟩
        by_cases ht2_0 : t₂ = 0
        · subst ht2_0
          exact (hno_vert h u ⟨t₁, ht1_ioo, by simpa [γ, elbowPt_zero] using hEq⟩).elim
        · by_cases ht2_1 : t₂ = 1
          · subst ht2_1
            exact (hno_vert h v ⟨t₁, ht1_ioo, by simpa [γ, elbowPt_one] using hEq⟩).elim
          · have ht2_ioo : t₂ ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t₂ from t₂.2.1) (Ne.symm ht2_0),
               lt_of_le_of_ne (show t₂ ≤ 1 from t₂.2.2) ht2_1⟩
            have h1_0 : (0 : ℝ) < (t₁ : ℝ) := ht1_ioo.1
            have h1_1 : (t₁ : ℝ) < 1 := ht1_ioo.2
            have h2_0 : (0 : ℝ) < (t₂ : ℝ) := ht2_ioo.1
            have h2_1 : (t₂ : ℝ) < 1 := ht2_ioo.2
            by_cases hh1 : (t₁ : ℝ) ≤ 1 / 2 <;> by_cases hh2 : (t₂ : ℝ) ≤ 1 / 2
            · have hp1 : elbowPt (p u) (p v) t₁ = seg u v (2 * (t₁ : ℝ)) :=
                funext fun i ↦ elbowPt_first_half (p u) (p v) t₁ hh1 i
              have hp2 : elbowPt (p u) (p v) t₂ = seg u v (2 * (t₂ : ℝ)) :=
                funext fun i ↦ elbowPt_first_half (p u) (p v) t₂ hh2 i
              rcases hseg_eq_imp h h (s₁ := 2 * (t₁ : ℝ)) (s₂ := 2 * (t₂ : ℝ))
                ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
                (by simpa [γ, hp1, hp2] using hEq) with ⟨_, _, hs⟩ | ⟨huv, _, _, _⟩
              · exact Subtype.ext (by linarith)
              · exact (h.ne huv).elim
            · have hp1 : elbowPt (p u) (p v) t₁ = seg u v (2 * (t₁ : ℝ)) :=
                funext fun i ↦ elbowPt_first_half (p u) (p v) t₁ hh1 i
              have hp2 : elbowPt (p u) (p v) t₂ = seg v u (2 * (1 - (t₂ : ℝ))) :=
                funext fun i ↦ by
                  rw [elbowPt_second_half (p u) (p v) t₂ (le_of_not_ge hh2) i, max_comm]
              rcases hseg_eq_imp h h.symm (s₁ := 2 * (t₁ : ℝ)) (s₂ := 2 * (1 - (t₂ : ℝ)))
                ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
                (by simpa [γ, hp1, hp2] using hEq) with ⟨huv, _, _⟩ | ⟨_, _, hs1, hs2⟩
              · exact (h.ne huv).elim
              · exact Subtype.ext (by linarith)
            · have hp1 : elbowPt (p u) (p v) t₁ = seg v u (2 * (1 - (t₁ : ℝ))) :=
                funext fun i ↦ by
                  rw [elbowPt_second_half (p u) (p v) t₁ (le_of_not_ge hh1) i, max_comm]
              have hp2 : elbowPt (p u) (p v) t₂ = seg u v (2 * (t₂ : ℝ)) :=
                funext fun i ↦ elbowPt_first_half (p u) (p v) t₂ hh2 i
              rcases hseg_eq_imp h.symm h (s₁ := 2 * (1 - (t₁ : ℝ))) (s₂ := 2 * (t₂ : ℝ))
                ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
                (by simpa [γ, hp1, hp2] using hEq) with ⟨hvu, _, _⟩ | ⟨_, _, hs1, hs2⟩
              · exact (h.ne hvu.symm).elim
              · exact Subtype.ext (by linarith)
            · have hp1 : elbowPt (p u) (p v) t₁ = seg v u (2 * (1 - (t₁ : ℝ))) :=
                funext fun i ↦ by
                  rw [elbowPt_second_half (p u) (p v) t₁ (le_of_not_ge hh1) i, max_comm]
              have hp2 : elbowPt (p u) (p v) t₂ = seg v u (2 * (1 - (t₂ : ℝ))) :=
                funext fun i ↦ by
                  rw [elbowPt_second_half (p u) (p v) t₂ (le_of_not_ge hh2) i, max_comm]
              rcases hseg_eq_imp h.symm h.symm
                (s₁ := 2 * (1 - (t₁ : ℝ))) (s₂ := 2 * (1 - (t₂ : ℝ)))
                ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
                (by simpa [γ, hp1, hp2] using hEq) with ⟨_, _, hs⟩ | ⟨hvu, _, _, _⟩
              · exact Subtype.ext (by linarith)
              · exact (h.ne hvu.symm).elim
  · -- Reversal symmetry `range (γ h.symm) = range (γ h)`.
    intro u v h
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, by simp [γ, elbowPt_symm]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, by simp [γ, elbowPt_symm]⟩
  · -- Disjoint open interiors for distinct unoriented edges.
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have h1_0 : (0 : ℝ) < (t₁ : ℝ) := ht₁.1
    have h1_1 : (t₁ : ℝ) < 1 := ht₁.2
    have h2_0 : (0 : ℝ) < (t₂ : ℝ) := ht₂.1
    have h2_1 : (t₂ : ℝ) < 1 := ht₂.2
    have hcontra : ∀ {a₁ b₁ a₂ b₂ : V} (ha₁ : G.Adj a₁ b₁) (ha₂ : G.Adj a₂ b₂)
        (hsym : s(a₁, b₁) ≠ s(a₂, b₂)) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ ≤ 1)
        (hs₂ : 0 < s₂ ∧ s₂ ≤ 1),
        diagProj (seg a₁ b₁ s₁) = diagProj (seg a₂ b₂ s₂) → False := by
      intro a₁ b₁ a₂ b₂ ha₁ ha₂ hsym s₁ s₂ hs₁ hs₂ hproj
      rcases hseg_eq_imp ha₁ ha₂ hs₁ hs₂ hproj with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _⟩
      · exact hsym rfl
      · exact hsym Sym2.eq_swap
    by_cases hh1 : (t₁ : ℝ) ≤ 1 / 2 <;> by_cases hh2 : (t₂ : ℝ) ≤ 1 / 2
    · have hp1 : elbowPt (p u₁) (p v₁) t₁ = seg u₁ v₁ (2 * (t₁ : ℝ)) :=
        funext fun i ↦ elbowPt_first_half (p u₁) (p v₁) t₁ hh1 i
      have hp2 : elbowPt (p u₂) (p v₂) t₂ = seg u₂ v₂ (2 * (t₂ : ℝ)) :=
        funext fun i ↦ elbowPt_first_half (p u₂) (p v₂) t₂ hh2 i
      exact hcontra h₁ h₂ hne (s₁ := 2 * (t₁ : ℝ)) (s₂ := 2 * (t₂ : ℝ))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by simpa [γ, hp1, hp2] using hEq.symm)
    · have hp1 : elbowPt (p u₁) (p v₁) t₁ = seg u₁ v₁ (2 * (t₁ : ℝ)) :=
        funext fun i ↦ elbowPt_first_half (p u₁) (p v₁) t₁ hh1 i
      have hp2 : elbowPt (p u₂) (p v₂) t₂ = seg v₂ u₂ (2 * (1 - (t₂ : ℝ))) :=
        funext fun i ↦ by
          rw [elbowPt_second_half (p u₂) (p v₂) t₂ (le_of_not_ge hh2) i, max_comm]
      exact hcontra h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)])
        (s₁ := 2 * (t₁ : ℝ)) (s₂ := 2 * (1 - (t₂ : ℝ)))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by simpa [γ, hp1, hp2] using hEq.symm)
    · have hp1 : elbowPt (p u₁) (p v₁) t₁ = seg v₁ u₁ (2 * (1 - (t₁ : ℝ))) :=
        funext fun i ↦ by
          rw [elbowPt_second_half (p u₁) (p v₁) t₁ (le_of_not_ge hh1) i, max_comm]
      have hp2 : elbowPt (p u₂) (p v₂) t₂ = seg u₂ v₂ (2 * (t₂ : ℝ)) :=
        funext fun i ↦ elbowPt_first_half (p u₂) (p v₂) t₂ hh2 i
      exact hcontra h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)])
        (s₁ := 2 * (1 - (t₁ : ℝ))) (s₂ := 2 * (t₂ : ℝ))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by simpa [γ, hp1, hp2] using hEq.symm)
    · have hp1 : elbowPt (p u₁) (p v₁) t₁ = seg v₁ u₁ (2 * (1 - (t₁ : ℝ))) :=
        funext fun i ↦ by
          rw [elbowPt_second_half (p u₁) (p v₁) t₁ (le_of_not_ge hh1) i, max_comm]
      have hp2 : elbowPt (p u₂) (p v₂) t₂ = seg v₂ u₂ (2 * (1 - (t₂ : ℝ))) :=
        funext fun i ↦ by
          rw [elbowPt_second_half (p u₂) (p v₂) t₂ (le_of_not_ge hh2) i, max_comm]
      exact hcontra h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)])
        (s₁ := 2 * (1 - (t₁ : ℝ))) (s₂ := 2 * (1 - (t₂ : ℝ)))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by simpa [γ, hp1, hp2] using hEq.symm)

end SchnyderSufficiency

end Papers.arxiv_1804_07143

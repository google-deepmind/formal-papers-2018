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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Papers.arxiv_1804_07143.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.RibbonGraph.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.GrotzschSurgery
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Section 3: Facial Walks Model for Maximum Planar Subgraph

This module formalizes Section 3 of Markus Chimani, Ivo Hedtke, and Tilo Wiedera,
*"Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments"*
(`arXiv:1804.07143`, `main.tex`, lines 382–466):

* Core Facial Walks ILP constraints `(1a), (1d)–(1l)` (`FacialWalksCore`) and optional tightening /
  symmetry-breaking constraints `(1b), (1c)` (`FacialWalksAtLeastThreeFaces`,
  `FacialWalksFacesDesc`).
* Existence of a genus-zero `SimpleGraph.PlanarRotation` with every face of length at least `3`
  for every finite connected planar simple graph on `n ≥ 3` vertices
  (`exists_planarRotation_of_connected_isTopologicallyPlanar`).
* Exact soundness and completeness on connected spanning subgraphs
  (`facialWalks_sound_of_connected`, `facialWalks_complete_of_connected`,
  `facialWalks_iff_connected_isTopologicallyPlanar`).
-/

public section

open Equiv Equiv.Perm MulAction SimpleGraph TauCeti

namespace Papers.arxiv_1804_07143

section FacialWalksDefs

variable {V : Type*}

/-- Core constraints `(1a)` and `(1d)–(1l)` of the Facial Walks ILP (`main.tex:415, 418–426`).
Here `fBar` is the face upper bound `f̄`, `s` selects edges, `x i` indicates whether face `i`
exists, `c i a` indicates whether dart `a` bounds face `i`, and `p v u w` indicates whether `w`
is the cyclic successor of `u` around `v`. -/
def FacialWalksCore (G : SimpleGraph V) (fBar : ℕ) (s : G.edgeSet → ℤ)
    (x : Fin fBar → ℤ) (c : Fin fBar → G.Dart → ℤ)
    (p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ) : Prop :=
  IsBinary s ∧ IsBinary x ∧ (∀ i, IsBinary (c i)) ∧ (∀ v u, IsBinary (p v u)) ∧
  -- (1a) eq:fw-euler: n + x([f̄]) = 2 + ∑_{e ∈ E} s_e
  ((Nat.card V : ℤ) + ∑ i : Fin fBar, x i = 2 + ∑ᶠ e : G.edgeSet, s e) ∧
  -- (1d) eq:fw-at-least-3-darts: 3 * x_i ≤ c^{{i}}(A)
  (∀ i : Fin fBar, 3 * x i ≤ ∑ᶠ a : G.Dart, c i a) ∧
  -- (1e) eq:fw-face-must-exist: c^i_a ≤ x_i
  (∀ (a : G.Dart) (i : Fin fBar), c i a ≤ x i) ∧
  -- (1f) eq:fw-dart-needs-face: c^{[f̄]}(a) = s_{e(a)}
  (∀ a : G.Dart, (∑ i : Fin fBar, c i a) = s ⟨a.edge, a.edge_mem⟩) ∧
  -- (1g) eq:fw-in-out: c^{{i}}(δ^-(v)) = c^{{i}}(δ^+(v))
  (∀ (i : Fin fBar) (v : V),
    (∑ᶠ a : {a : G.Dart | a.snd = v}, c i a.1) =
      ∑ᶠ a : {a : G.Dart | a.fst = v}, c i a.1) ∧
  -- (1h) eq:fw-succ-1: c^i_{vw} ≥ c^i_{uv} + p^v_{u,w} - 1
  (∀ (i : Fin fBar) (v : V) (u w : G.neighborSet v),
    c i ⟨(u.1, v), u.2.symm⟩ + p v u w - 1 ≤ c i ⟨(v, w.1), w.2⟩) ∧
  -- (1i) eq:fw-succ-2: c^i_{uv} ≥ c^i_{vw} + p^v_{u,w} - 1
  (∀ (i : Fin fBar) (v : V) (u w : G.neighborSet v),
    c i ⟨(v, w.1), w.2⟩ + p v u w - 1 ≤ c i ⟨(u.1, v), u.2.symm⟩) ∧
  -- (1j) eq:fw-succ-exists-1: p^v(u × N(v)) = s_{vu}
  (∀ (v : V) (u : G.neighborSet v),
    (∑ᶠ w : G.neighborSet v, p v u w) = s ⟨s(v, u.1), u.2⟩) ∧
  -- (1k) eq:fw-succ-exists-2: p^v(N(v) × w) = s_{vw}
  (∀ (v : V) (w : G.neighborSet v),
    (∑ᶠ u : G.neighborSet v, p v u w) = s ⟨s(v, w.1), w.2⟩) ∧
  -- (1l) eq:fw-cycles: cut constraints prohibiting multiple cycles at v
  (∀ (v : V) (U : Set (G.neighborSet v)),
    ∀ u ∈ U, ∀ u' ∉ U,
      s ⟨s(v, u.1), u.2⟩ + s ⟨s(v, u'.1), u'.2⟩ - 1 ≤
        ∑ᶠ a : U, ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1)

/-- Optional constraint `(1b)` (`eq:fw-at-least-3-faces`, `main.tex:416`): `x_i = 1` for
`i ∈ [3]`. -/
def FacialWalksAtLeastThreeFaces {fBar : ℕ} (x : Fin fBar → ℤ) : Prop :=
  ∀ i : Fin fBar, i.1 < 3 → x i = 1

/-- Optional symmetry-breaking constraint `(1c)` (`eq:fw-faces-desc`, `main.tex:417`):
`x_i ≥ x_{i+1}` for all `i ∈ [f̄ - 1]`. -/
def FacialWalksFacesDesc {fBar : ℕ} (x : Fin fBar → ℤ) : Prop :=
  ∀ i : Fin fBar, ∀ h : i.1 + 1 < fBar, x ⟨i.1 + 1, h⟩ ≤ x i

theorem FacialWalksCore.isBinary_s {G : SimpleGraph V} {fBar : ℕ} {s : G.edgeSet → ℤ}
    {x : Fin fBar → ℤ} {c : Fin fBar → G.Dart → ℤ}
    {p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ}
    (h : FacialWalksCore G fBar s x c p) : IsBinary s :=
  h.1

theorem facialWalksCore_iff (G : SimpleGraph V) (fBar : ℕ) (s : G.edgeSet → ℤ)
    (x : Fin fBar → ℤ) (c : Fin fBar → G.Dart → ℤ)
    (p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ) :
    FacialWalksCore G fBar s x c p ↔
      IsBinary s ∧ IsBinary x ∧ (∀ i, IsBinary (c i)) ∧ (∀ v u, IsBinary (p v u)) ∧
      ((Nat.card V : ℤ) + ∑ i : Fin fBar, x i = 2 + ∑ᶠ e : G.edgeSet, s e) ∧
      (∀ i : Fin fBar, 3 * x i ≤ ∑ᶠ a : G.Dart, c i a) ∧
      (∀ (a : G.Dart) (i : Fin fBar), c i a ≤ x i) ∧
      (∀ a : G.Dart, (∑ i : Fin fBar, c i a) = s ⟨a.edge, a.edge_mem⟩) ∧
      (∀ (i : Fin fBar) (v : V),
        (∑ᶠ a : {a : G.Dart | a.snd = v}, c i a.1) =
          ∑ᶠ a : {a : G.Dart | a.fst = v}, c i a.1) ∧
      (∀ (i : Fin fBar) (v : V) (u w : G.neighborSet v),
        c i ⟨(u.1, v), u.2.symm⟩ + p v u w - 1 ≤ c i ⟨(v, w.1), w.2⟩) ∧
      (∀ (i : Fin fBar) (v : V) (u w : G.neighborSet v),
        c i ⟨(v, w.1), w.2⟩ + p v u w - 1 ≤ c i ⟨(u.1, v), u.2.symm⟩) ∧
      (∀ (v : V) (u : G.neighborSet v),
        (∑ᶠ w : G.neighborSet v, p v u w) = s ⟨s(v, u.1), u.2⟩) ∧
      (∀ (v : V) (w : G.neighborSet v),
        (∑ᶠ u : G.neighborSet v, p v u w) = s ⟨s(v, w.1), w.2⟩) ∧
      (∀ (v : V) (U : Set (G.neighborSet v)),
        ∀ u ∈ U, ∀ u' ∉ U,
          s ⟨s(v, u.1), u.2⟩ + s ⟨s(v, u'.1), u'.2⟩ - 1 ≤
            ∑ᶠ a : U, ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1) :=
  Iff.rfl

theorem facialWalksAtLeastThreeFaces_iff {fBar : ℕ} (x : Fin fBar → ℤ) :
    FacialWalksAtLeastThreeFaces x ↔ ∀ i : Fin fBar, i.1 < 3 → x i = 1 :=
  Iff.rfl

theorem facialWalksFacesDesc_iff {fBar : ℕ} (x : Fin fBar → ℤ) :
    FacialWalksFacesDesc x ↔ ∀ i : Fin fBar, ∀ h : i.1 + 1 < fBar, x ⟨i.1 + 1, h⟩ ≤ x i :=
  Iff.rfl

end FacialWalksDefs

section PlanarRotationConnected

variable {V : Type*}

/-- Every face cycle of a `PlanarRotation` on a connected simple graph with at least `3` vertices
has length at least `3`. -/
theorem three_le_faceLen_of_connected [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (hV : 3 ≤ Nat.card V) (P : PlanarRotation H) (d : H.Dart) :
    3 ≤ Function.minimalPeriod P.facePerm d := by
  cases nonempty_fintype V
  classical
  set m := Function.minimalPeriod P.facePerm d
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.facePerm.injective.mem_periodicPts d)
  have hfix : (P.facePerm ^ m) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  by_contra hlt
  push Not at hlt
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with hm | hm
  · rw [hm, pow_one, PlanarRotation.facePerm_apply] at hfix
    have h1 : (P.rot d).snd = d.fst := by
      have := congrArg (fun x : H.Dart ↦ x.fst) hfix
      simpa using this
    have hadj := (P.rot d).adj
    rw [P.fst_rot d, h1] at hadj
    exact H.loopless.irrefl d.fst hadj
  · rw [hm, pow_two, Perm.mul_apply, PlanarRotation.facePerm_apply,
      PlanarRotation.facePerm_apply] at hfix
    have hrot2 : P.rot (P.rot d).symm = d.symm := by
      have := congrArg Dart.symm hfix
      simpa using this
    have hfst_eq : (P.rot d).snd = d.snd := by
      have h1 := congrArg (fun x : H.Dart ↦ x.fst) hrot2
      rw [P.fst_rot] at h1
      simpa using h1
    have hrotd : P.rot d = d :=
      Dart.ext _ _ (Prod.ext (P.fst_rot d) hfst_eq)
    have hrot_symm : P.rot d.symm = d.symm := by
      rwa [hrotd] at hrot2
    have hfix_all : ∀ x : H.Dart, P.rot x = x → ∀ y : H.Dart, y.fst = x.fst → y = x := by
      intro x hx y hy
      have hinv : P.rot⁻¹ x = x :=
        P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hx])
      have hpow : ∀ k : ℤ, (P.rot ^ k) x = x := fun k ↦ by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add_one, Perm.mul_apply, hx, ih]
        | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinv, ih]
      obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq x y hy.symm
      rw [hpow k] at hk
      exact hk.symm
    have hcard_pair : ({d.fst, d.snd} : Finset V).card ≤ 2 := Finset.card_le_two
    have hex_z : ∃ z : V, z ≠ d.fst ∧ z ≠ d.snd := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := by
        intro z _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : z = d.fst
        · exact Or.inl h1
        · exact Or.inr (hall z h1)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
      omega
    obtain ⟨z, hz1, hz2⟩ := hex_z
    obtain ⟨w⟩ := hconn.preconnected d.fst z
    have hstep : ∀ {a b : V}, H.Walk a b → (a = d.fst ∨ a = d.snd) →
        b ≠ d.fst → b ≠ d.snd → False := by
      intro a b p
      induction p with
      | nil =>
        rintro (rfl | rfl) h1 h2
        · exact h1 rfl
        · exact h2 rfl
      | @cons a b c hab q ih =>
        intro ha hc1 hc2
        by_cases hb : b = d.fst ∨ b = d.snd
        · exact ih hb hc1 hc2
        · push Not at hb
          rcases ha with rfl | rfl
          · have hEq := hfix_all d hrotd ⟨(d.fst, b), hab⟩ rfl
            exact hb.2 (congrArg (fun x : H.Dart ↦ x.snd) hEq)
          · have hEq := hfix_all d.symm hrot_symm ⟨(d.snd, b), hab⟩ rfl
            exact hb.1 (congrArg (fun x : H.Dart ↦ x.snd) hEq)
    exact hstep w (Or.inl rfl) hz1 hz2

/-- Deleting a non-bridge edge from a `PlanarRotation` on a connected graph with `≥ 3` vertices
yields a `PlanarRotation` of `G.deleteEdges {s(u, v)}`. -/
private lemma exists_planarRotation_deleteEdge [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) {u v : V} (huv : G.Adj u v)
    (hconn' : (G.deleteEdges {s(u, v)}).Connected) (hV : 3 ≤ Nat.card V) :
    Nonempty (PlanarRotation (G.deleteEdges {s(u, v)})) := by
  cases nonempty_fintype V
  classical
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  let d₀ : G.Dart := ⟨(u, v), huv⟩
  have hex_nbr : ∀ w : V, ∃ z : V, G'.Adj w z := by
    intro w
    have hex_ne : ∃ z : V, z ≠ w := by
      by_contra hall; push Not at hall
      have hcard := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ {w} from
        fun z _ ↦ by simp [hall z])
      rw [Finset.card_univ, Finset.card_singleton, ← Nat.card_eq_fintype_card] at hcard
      omega
    obtain ⟨z, hzw⟩ := hex_ne
    obtain ⟨p⟩ := hconn'.preconnected w z
    cases p with
    | nil => exact (hzw rfl).elim
    | cons h _ => exact ⟨_, h⟩
  have hdeg_of_nbr : ∀ d : G.Dart, (∃ w : V, G'.Adj d.fst w) →
      (d.fst = u ∧ d.snd = v ∨ d.fst = v ∧ d.snd = u) → P.rot d ≠ d := by
    intro d ⟨w, hw⟩ hpair hfix
    have hwG : G.Adj d.fst w := hle hw
    have hwne : w ≠ d.snd := by
      rintro rfl
      rw [SimpleGraph.deleteEdges_adj] at hw
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hw.2 (by rw [h1, h2]; rfl)
      · exact hw.2 (by rw [h1, h2, Sym2.eq_swap]; rfl)
    let dw : G.Dart := ⟨(d.fst, w), hwG⟩
    have hinv : P.rot⁻¹ d = d :=
      P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hfix])
    have hpow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Perm.mul_apply, hfix, ih]
      | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinv, ih]
    obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq d dw rfl
    rw [hpow k] at hk
    exact hwne (congrArg (fun x : G.Dart ↦ x.snd) hk.symm)
  have hdeg₁ : P.rot d₀ ≠ d₀ := hdeg_of_nbr d₀ (hex_nbr u) (Or.inl ⟨rfl, rfl⟩)
  have hdeg₂ : P.rot d₀.symm ≠ d₀.symm := hdeg_of_nbr d₀.symm (hex_nbr v) (Or.inr ⟨rfl, rfl⟩)
  have hd₀_ne : d₀.symm ≠ d₀ := fun h ↦ d₀.adj.ne (congrArg (fun d : G.Dart ↦ d.fst) h).symm
  have hdiff : ¬ P.facePerm.SameCycle d₀ d₀.symm := by
    intro hsc
    set α₁ : Perm G.Dart := Equiv.swap d₀ d₀.symm * dartRev G
    have hface_cnt : orbitCount (α₁ * P.rot) = orbitCount P.facePerm + 1 := by
      have hmul : α₁ * P.rot = Equiv.swap d₀ d₀.symm * P.facePerm := by
        refine Equiv.Perm.ext fun d ↦ ?_
        simp only [α₁, Perm.mul_apply, SimpleGraph.dartRev_apply, PlanarRotation.facePerm_apply]
      rw [hmul]
      exact TauCeti.orbitCount_swap_mul_of_sameCycle hd₀_ne.symm hsc
    have hα₁_cnt : orbitCount α₁ = orbitCount (dartRev G) + 1 := by
      have h1 : α₁ = TauCeti.deleteInvolution (dartRev G) d₀ :=
        (TauCeti.deleteInvolution_def (dartRev G) d₀).symm
      rw [h1]
      exact TauCeti.orbitCount_deleteInvolution hd₀_ne
    have heu4 : TauCeti.dartEulerChar P.rot α₁ = 4 := by
      rw [TauCeti.dartEulerChar_eq_sum_sub_card, ← Nat.card_eq_fintype_card, hα₁_cnt, hface_cnt]
      have h0 := P.euler_eq_two
      change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
        (Nat.card G.Dart : ℤ) + 2 at h0
      omega
    -- Show ⟨P.rot, α₁⟩ is still pretransitive because G' is connected
    set K : Subgroup (Perm G.Dart) := Subgroup.closure {P.rot, α₁}
    have hα₁_G' : ∀ (a b : V) (hab : G'.Adj a b),
        α₁ ⟨(a, b), hle hab⟩ = ⟨(b, a), (hle hab).symm⟩ := by
      intro a b hab
      have hne1 : (⟨(b, a), (hle hab).symm⟩ : G.Dart) ≠ d₀ := by
        intro h
        have h1 : b = u := congrArg (fun z : G.Dart ↦ z.fst) h
        have h2 : a = v := congrArg (fun z : G.Dart ↦ z.snd) h
        rw [SimpleGraph.deleteEdges_adj] at hab
        exact hab.2 (by rw [h1, h2, Sym2.eq_swap]; rfl)
      have hne2 : (⟨(b, a), (hle hab).symm⟩ : G.Dart) ≠ d₀.symm := by
        intro h
        have h1 : b = v := congrArg (fun z : G.Dart ↦ z.fst) h
        have h2 : a = u := congrArg (fun z : G.Dart ↦ z.snd) h
        rw [SimpleGraph.deleteEdges_adj] at hab
        exact hab.2 (by rw [h1, h2]; rfl)
      change Equiv.swap d₀ d₀.symm ⟨(b, a), (hle hab).symm⟩ = ⟨(b, a), (hle hab).symm⟩
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hfst_orb : ∀ x y : G.Dart, x.fst = y.fst → ∃ g : K, g • x = y := fun x y hf ↦ by
      obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq x y hf
      exact ⟨⟨P.rot ^ k, K.zpow_mem (Subgroup.subset_closure (by simp)) k⟩, hk⟩
    have hwalk : ∀ {a b : V}, G'.Walk a b →
        ∀ dx dy : G.Dart, dx.fst = a → dy.fst = b → ∃ g : K, g • dx = dy := by
      intro a b q
      induction q with
      | nil => intro dx dy h1 h2; exact hfst_orb dx dy (h1.trans h2.symm)
      | @cons a b c hab _ ih =>
        intro dx dz h1 h3
        let dab : G.Dart := ⟨(a, b), hle hab⟩
        obtain ⟨g₁, hg₁⟩ := hfst_orb dx dab h1
        obtain ⟨g₂, hg₂⟩ := ih dab.symm dz rfl h3
        let r : K := ⟨α₁, Subgroup.subset_closure (by simp)⟩
        refine ⟨g₂ * r * g₁, ?_⟩
        rw [mul_smul, mul_smul, hg₁]
        have hr : r • dab = dab.symm := hα₁_G' a b hab
        rw [hr]
        exact hg₂
    have htrans : IsPretransitive K G.Dart := ⟨fun x y ↦ by
      obtain ⟨q⟩ := hconn'.preconnected x.fst y.fst
      exact hwalk q x y rfl rfl⟩
    have hne_dart : Nonempty G.Dart := ⟨d₀⟩
    have hle2 := TauCeti.dartEulerChar_le_two_of_isPretransitive htrans
    omega
  exact ⟨SimpleGraph.PlanarRotation.deleteEdge P d₀ hdiff hdeg₁ hdeg₂⟩

/-- Concrete `PlanarRotation` of `⊤ : SimpleGraph (Fin 3)` (the triangle `K_3`). -/
private def planarRotationTopFin3 : PlanarRotation (⊤ : SimpleGraph (Fin 3)) := by
  let rotFun : (⊤ : SimpleGraph (Fin 3)).Dart → (⊤ : SimpleGraph (Fin 3)).Dart :=
    fun d ↦ ⟨(d.fst, -(d.fst + d.snd)), by
      rcases d with ⟨⟨a, b⟩, hab⟩
      have hne : a ≠ b := hab
      change a ≠ -(a + b)
      fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide⟩
  have hinv_rot : Function.Involutive rotFun := by
    intro ⟨⟨a, b⟩, hab⟩
    apply Dart.ext; apply Prod.ext
    · rfl
    · change -(a + -(a + b)) = b
      fin_cases a <;> fin_cases b <;> decide
  let rot : Perm (⊤ : SimpleGraph (Fin 3)).Dart := hinv_rot.toPerm rotFun
  have hfst : ∀ d, (rot d).fst = d.fst := fun _ ↦ rfl
  have hsc : ∀ d₁ d₂ : (⊤ : SimpleGraph (Fin 3)).Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hf
    dsimp only at hf; subst hf
    by_cases hb : b₁ = b₂
    · subst hb; exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      apply Dart.ext; apply Prod.ext
      · rfl
      · change -(a₁ + b₁) = b₂
        have h1' : a₁ ≠ b₁ := h₁
        have h2' : a₁ ≠ b₂ := h₂
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases b₂ <;>
          first | exact (h1' rfl).elim | exact (h2' rfl).elim | exact (hb rfl).elim | decide
  refine ⟨rot, hfst, hsc, ?_⟩
  have hcardD : Nat.card (⊤ : SimpleGraph (Fin 3)).Dart = 6 := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_twice_card_edges]
    decide
  have horb_rot : orbitCount rot = 3 := by
    have hsc_iff : ∀ d₁ d₂ : (⊤ : SimpleGraph (Fin 3)).Dart,
        rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst :=
      fun d₁ d₂ ↦ ⟨fun ⟨k, hk⟩ ↦ by
        have hp : ∀ (m : ℤ) (x : (⊤ : SimpleGraph (Fin 3)).Dart), ((rot ^ m) x).fst = x.fst :=
          fun m x ↦ by
            induction m using Int.induction_on generalizing x with
            | zero => simp
            | succ m ih => rw [zpow_add_one, Perm.mul_apply, ih]; rfl
            | pred m ih => rw [zpow_sub_one, Perm.mul_apply, ih]; rfl
        rw [← hk, hp], hsc d₁ d₂⟩
    let e : Quotient (SameCycle.setoid rot) ≃ Fin 3 :=
      { toFun := Quotient.lift (fun d ↦ d.fst) fun _ _ h ↦ (hsc_iff _ _).mp h
        invFun := fun i ↦ ⟦⟨(i, i + 1), by fin_cases i <;> decide⟩⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc_iff _ _).mpr rfl)
        right_inv := fun _ ↦ rfl }
    rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have horb_rev : orbitCount (dartRev (⊤ : SimpleGraph (Fin 3))) = 3 := by
    have hpm := (dartRev_isPerfectMatching (⊤ : SimpleGraph (Fin 3))).two_mul_orbitCount
    omega
  have horb_face : orbitCount (dartRev (⊤ : SimpleGraph (Fin 3)) * rot) = 2 := by
    set fp := dartRev (⊤ : SimpleGraph (Fin 3)) * rot
    let d₀ : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
    let d₁ : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(1, 0), by decide⟩
    have hfp_apply : ∀ (a b : Fin 3) (h : a ≠ b),
        (fp ⟨(a, b), h⟩).toProd = (-(a + b), a) := fun _ _ _ ↦ rfl
    have hfp2 : ∀ (d : (⊤ : SimpleGraph (Fin 3)).Dart),
        ((fp ^ 2) d).toProd = (d.snd, -(d.fst + d.snd)) := fun ⟨⟨a, b⟩, hab⟩ ↦ by
      rw [pow_two, Perm.mul_apply]
      change (-(-(a + b) + a), -(a + b)) = (b, -(a + b))
      fin_cases a <;> fin_cases b <;> decide
    have hfp_inv : ∀ d : (⊤ : SimpleGraph (Fin 3)).Dart,
        (fp d).snd - (fp d).fst = d.snd - d.fst := by
      intro ⟨⟨a, b⟩, hab⟩
      change a - -(a + b) = b - a
      fin_cases a <;> fin_cases b <;> decide
    have hfp_zpow_inv : ∀ (k : ℤ) (d : (⊤ : SimpleGraph (Fin 3)).Dart),
        ((fp ^ k) d).snd - ((fp ^ k) d).fst = d.snd - d.fst := by
      intro k d
      induction k using Int.induction_on generalizing d with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Perm.mul_apply, ih, hfp_inv]
      | pred k ih =>
        rw [zpow_sub_one, Perm.mul_apply, ih]
        have h := hfp_inv (fp⁻¹ d)
        rw [Perm.inv_def, fp.apply_symm_apply] at h
        exact h.symm
    have hsc_nat : ∀ (k : ℕ) (a b : (⊤ : SimpleGraph (Fin 3)).Dart),
        (fp ^ k) a = b → fp.SameCycle a b := fun k a b h ↦ ⟨(k : ℤ), by rwa [zpow_natCast]⟩
    have hcls : ∀ d : (⊤ : SimpleGraph (Fin 3)).Dart,
        fp.SameCycle d d₀ ∨ fp.SameCycle d d₁ := by
      intro ⟨⟨a, b⟩, hab⟩
      have hne : a ≠ b := hab
      fin_cases a <;> fin_cases b
      · exact (hne rfl).elim
      · exact Or.inl (hsc_nat 0 _ _ rfl)
      · exact Or.inr (hsc_nat 1 _ _ (Dart.ext _ _ (by rw [pow_one, hfp_apply]; decide)))
      · exact Or.inr (hsc_nat 0 _ _ rfl)
      · exact (hne rfl).elim
      · exact Or.inl (hsc_nat 1 _ _ (Dart.ext _ _ (by rw [pow_one, hfp_apply]; decide)))
      · exact Or.inl (hsc_nat 2 _ _ (Dart.ext _ _ (by
          rw [hfp2]; change ((0 : Fin 3), -((2 : Fin 3) + 0)) = (0, 1); decide)))
      · exact Or.inr (hsc_nat 2 _ _ (Dart.ext _ _ (by
          rw [hfp2]; change ((1 : Fin 3), -((2 : Fin 3) + 1)) = (1, 0); decide)))
      · exact (hne rfl).elim
    let e : Quotient (SameCycle.setoid fp) ≃ Bool :=
      { toFun := Quotient.lift (fun d ↦ decide (d.snd - d.fst = 1)) (fun a b ⟨k, hk⟩ ↦ by
          simp only [← hk, hfp_zpow_inv])
        invFun := fun b ↦ if b then ⟦d₀⟧ else ⟦d₁⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ by
          change (if decide (d.snd - d.fst = 1) then ⟦d₀⟧ else ⟦d₁⟧) = ⟦d⟧
          rcases hcls d with h0 | h1
          · obtain ⟨k, hk⟩ := h0
            have hd : d.snd - d.fst = 1 := by
              have h := hfp_zpow_inv k d; rw [hk] at h; exact h.symm
            simp only [hd, decide_true, ↓reduceIte]
            exact Quotient.sound (Perm.SameCycle.symm ⟨k, hk⟩)
          · obtain ⟨k, hk⟩ := h1
            have hd : d.snd - d.fst ≠ 1 := by
              have h := hfp_zpow_inv k d; rw [hk] at h
              change d.snd - d.fst ≠ 1; rw [← h]; decide
            simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Quotient.sound (Perm.SameCycle.symm ⟨k, hk⟩)
        right_inv := fun b ↦ by
          cases b
          · change decide ((0 : Fin 3) - 1 = 1) = false; decide
          · change decide ((1 : Fin 3) - 0 = 1) = true; decide }
    rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [horb_rot, horb_rev, horb_face, hcardD]
  norm_num

/-- Every finite connected topologically planar simple graph on at least `3` vertices admits a
genus-zero `PlanarRotation`. -/
theorem exists_planarRotation_of_connected_isTopologicallyPlanar [Finite V]
    {H : SimpleGraph V} (hconn : H.Connected) (hpl : H.IsTopologicallyPlanar)
    (hV : 3 ≤ Nat.card V) : Nonempty (PlanarRotation H) := by
  cases nonempty_fintype V
  classical
  have hsuper : ∃ M : SimpleGraph V, H ≤ M ∧ Nonempty (PlanarRotation M) := by
    by_cases hcard3 : Nat.card V = 3
    · have hf : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
      let eV : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph V) :=
        { toEquiv := (Fintype.equivFinOfCardEq hf).symm
          map_rel_iff' := fun {a b} ↦
            (Fintype.equivFinOfCardEq hf).symm.injective.ne_iff }
      exact ⟨⊤, le_top, ⟨SimpleGraph.PlanarRotation.ofIso planarRotationTopFin3 eV⟩⟩
    · have h4 : 4 ≤ Nat.card V := by omega
      have hkp : H.IsKuratowskiPlanar := (kuratowski_theorem H).mp hpl
      obtain ⟨M, hHM, hMK, hmax⟩ := SimpleGraph.exists_maximal_isKuratowskiPlanar hkp
      have h2 : M.IsVertexConnected 2 :=
        SimpleGraph.isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK h4 hmax
      have hW : M.IsWagnerPlanar := hMK.isWagnerPlanar
      exact ⟨M, hHM, hW.hasPlanarRotation_of_isVertexConnected_two h2⟩
  obtain ⟨M, hHM, ⟨PM⟩⟩ := hsuper
  suffices hdel : ∀ (k : ℕ) (K : SimpleGraph V),
      H ≤ K → K.edgeSet.ncard - H.edgeSet.ncard = k →
      Nonempty (PlanarRotation K) → Nonempty (PlanarRotation H) from
    hdel (M.edgeSet.ncard - H.edgeSet.ncard) M hHM rfl ⟨PM⟩
  intro k
  induction k with
  | zero =>
    intro K hHK hdiff ⟨PK⟩
    have hsub : H.edgeSet ⊆ K.edgeSet := SimpleGraph.edgeSet_mono hHK
    have hle : H.edgeSet.ncard ≤ K.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have heq : H.edgeSet = K.edgeSet :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hKH : H = K := SimpleGraph.edgeSet_injective heq
    exact ⟨hKH ▸ PK⟩
  | succ k ih =>
    intro K hHK hdiff ⟨PK⟩
    have hsub : H.edgeSet ⊆ K.edgeSet := SimpleGraph.edgeSet_mono hHK
    have hlt : H.edgeSet.ncard < K.edgeSet.ncard := by
      have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
    have hex : ∃ e ∈ K.edgeSet, e ∉ H.edgeSet := by
      by_contra hall; push Not at hall
      have hle := Set.ncard_le_ncard (show K.edgeSet ⊆ H.edgeSet from hall) (Set.toFinite _)
      omega
    obtain ⟨e, heK, heH⟩ := hex
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at heK heH
      let K' : SimpleGraph V := K.deleteEdges {s(u, v)}
      have hHK' : H ≤ K' := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hHK hab, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff] at hmem
        have hab_mem : s(a, b) ∈ H.edgeSet := hab
        rw [hmem] at hab_mem
        exact heH hab_mem
      have hconn' : K'.Connected := hconn.mono hHK'
      obtain ⟨PK'⟩ := exists_planarRotation_deleteEdge PK heK hconn' hV
      have hcardK' : K'.edgeSet.ncard + 1 = K.edgeSet.ncard := by
        have hdiff_eq : K'.edgeSet = K.edgeSet \ {s(u, v)} := by
          ext x
          induction x using Sym2.ind with
          | _ a b => simp [K']
        have heK_mem : s(u, v) ∈ K.edgeSet := heK
        rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem heK_mem]
        have hpos : 0 < K.edgeSet.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), heK_mem⟩
        omega
      have hsub' : H.edgeSet ⊆ K'.edgeSet := SimpleGraph.edgeSet_mono hHK'
      have hle' : H.edgeSet.ncard ≤ K'.edgeSet.ncard := Set.ncard_le_ncard hsub' (Set.toFinite _)
      exact ih K' hHK' (by omega) ⟨PK'⟩

end PlanarRotationConnected

section FacialWalksSoundComplete

variable {V : Type*}

private lemma existsUnique_eq_one_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℤ}
    (hf : IsBinary f) (hsum : (∑ a : α, f a) = 1) : ∃! a : α, f a = 1 := by
  classical
  have hcard : (Finset.univ.filter fun a : α ↦ f a = 1).card = 1 := by
    have hEq : (∑ a : α, f a) = ((Finset.univ.filter fun a : α ↦ f a = 1).card : ℤ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases hf.eq_zero_or_one a with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  refine ⟨a, ?_, fun b hb ↦ ?_⟩
  · have hmem : a ∈ Finset.univ.filter (fun x : α ↦ f x = 1) := by rw [ha]; simp
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : b ∈ Finset.univ.filter (fun x : α ↦ f x = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    rw [ha, Finset.mem_singleton] at hmem
    exact hmem

/-- **Soundness of the Facial Walks ILP on Connected Subgraphs** (`main.tex:383–437`):
if `(s, x, c, p)` satisfies the core constraints `(1a), (1d)–(1l)` and the induced spanning
subgraph `subgraphOf G s` is connected on `n ≥ 3` vertices, then `subgraphOf G s` is
topologically planar. -/
theorem facialWalks_sound_of_connected [Finite V] {G : SimpleGraph V} {fBar : ℕ}
    {s : G.edgeSet → ℤ} {x : Fin fBar → ℤ} {c : Fin fBar → G.Dart → ℤ}
    {p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ}
    (hfw : FacialWalksCore G fBar s x c p) (hconn : (subgraphOf G s).Connected)
    (hV : 3 ≤ Nat.card V) :
    (subgraphOf G s).IsTopologicallyPlanar := by
  cases nonempty_fintype V
  classical
  rcases hfw with ⟨hs, hx, hc, hp, heuler, h3dart, hface_ex, hdart_face, _hinout,
    hsucc1, hsucc2, hsucc_ex1, hsucc_ex2, hcycles⟩
  let H : SimpleGraph V := subgraphOf G s
  have hHG : H ≤ G := subgraphOf_le G s
  have hH_s : ∀ {a b : V} (hab : H.Adj a b), s ⟨s(a, b), hHG hab⟩ = 1 := fun hab ↦
    ((subgraphOf_adj_iff G s _ _).mp hab).2
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := by
    intro v
    have hex_ne : ∃ z : V, z ≠ v := by
      by_contra hall; push Not at hall
      have hcard := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ {v} from
        fun z _ ↦ by simp [hall z])
      rw [Finset.card_univ, Finset.card_singleton, ← Nat.card_eq_fintype_card] at hcard
      omega
    obtain ⟨z, hzv⟩ := hex_ne
    obtain ⟨w⟩ := hconn.preconnected v z
    cases w with
    | nil => exact (hzv rfl).elim
    | cons h _ => exact ⟨_, h⟩
  have hp_zero_left : ∀ (v : V) (u w : G.neighborSet v),
      s ⟨s(v, u.1), u.2⟩ = 0 → p v u w = 0 := by
    intro v u w hs0
    have hsum := hsucc_ex1 v u
    rw [hs0, finsum_eq_sum_of_fintype] at hsum
    have hle : p v u w ≤ ∑ w' : G.neighborSet v, p v u w' :=
      Finset.single_le_sum (fun w' _ ↦ (hp v u).nonneg w') (Finset.mem_univ w)
    have hnn := (hp v u).nonneg w
    omega
  have hp_zero_right : ∀ (v : V) (u w : G.neighborSet v),
      s ⟨s(v, w.1), w.2⟩ = 0 → p v u w = 0 := by
    intro v u w hs0
    have hsum := hsucc_ex2 v w
    rw [hs0, finsum_eq_sum_of_fintype] at hsum
    have hle : p v u w ≤ ∑ u' : G.neighborSet v, p v u' w :=
      Finset.single_le_sum (fun u' _ ↦ (hp v u').nonneg w) (Finset.mem_univ u)
    have hnn := (hp v u).nonneg w
    omega
  have hsucc_uniq : ∀ (v : V) (u : G.neighborSet v), H.Adj v u.1 →
      ∃! w : G.neighborSet v, p v u w = 1 := by
    intro v u huv
    have hsum := hsucc_ex1 v u
    rw [hH_s huv, finsum_eq_sum_of_fintype] at hsum
    exact existsUnique_eq_one_of_sum_eq_one (hp v u) hsum
  have hpred_uniq : ∀ (v : V) (w : G.neighborSet v), H.Adj v w.1 →
      ∃! u : G.neighborSet v, p v u w = 1 := by
    intro v w hvw
    have hsum := hsucc_ex2 v w
    rw [hH_s hvw, finsum_eq_sum_of_fintype] at hsum
    exact existsUnique_eq_one_of_sum_eq_one
      (isBinary_iff.mpr fun u ↦ (hp v u).eq_zero_or_one w) hsum
  let toFunDart : H.Dart → H.Dart := fun d ↦
    let uG : G.neighborSet d.fst := ⟨d.snd, hHG d.adj⟩
    let wG : G.neighborSet d.fst := (hsucc_uniq d.fst uG d.adj).choose
    have hpw : p d.fst uG wG = 1 := (hsucc_uniq d.fst uG d.adj).choose_spec.1
    have hsw : s ⟨s(d.fst, wG.1), wG.2⟩ = 1 := by
      rcases hs.eq_zero_or_one ⟨s(d.fst, wG.1), wG.2⟩ with h0 | h1
      · have := hp_zero_right d.fst uG wG h0; omega
      · exact h1
    ⟨(d.fst, wG.1), (subgraphOf_adj_iff G s d.fst wG.1).mpr ⟨wG.2, hsw⟩⟩
  let invFunDart : H.Dart → H.Dart := fun d ↦
    let wG : G.neighborSet d.fst := ⟨d.snd, hHG d.adj⟩
    let uG : G.neighborSet d.fst := (hpred_uniq d.fst wG d.adj).choose
    have hpu : p d.fst uG wG = 1 := (hpred_uniq d.fst wG d.adj).choose_spec.1
    have hsu : s ⟨s(d.fst, uG.1), uG.2⟩ = 1 := by
      rcases hs.eq_zero_or_one ⟨s(d.fst, uG.1), uG.2⟩ with h0 | h1
      · have := hp_zero_left d.fst uG wG h0; omega
      · exact h1
    ⟨(d.fst, uG.1), (subgraphOf_adj_iff G s d.fst uG.1).mpr ⟨uG.2, hsu⟩⟩
  have hrot_p : ∀ d : H.Dart,
      p d.fst ⟨d.snd, hHG d.adj⟩ ⟨(toFunDart d).snd, hHG (toFunDart d).adj⟩ = 1 := fun d ↦
    (hsucc_uniq d.fst ⟨d.snd, hHG d.adj⟩ d.adj).choose_spec.1
  have hinv_p : ∀ d : H.Dart,
      p d.fst ⟨(invFunDart d).snd, hHG (invFunDart d).adj⟩ ⟨d.snd, hHG d.adj⟩ = 1 := fun d ↦
    (hpred_uniq d.fst ⟨d.snd, hHG d.adj⟩ d.adj).choose_spec.1
  let rot : Perm H.Dart :=
    { toFun := toFunDart
      invFun := invFunDart
      left_inv := fun d ↦ by
        apply Dart.ext; apply Prod.ext
        · rfl
        · have h1 := hinv_p (toFunDart d)
          have h2 := hrot_p d
          have hEq := (hpred_uniq d.fst ⟨(toFunDart d).snd, hHG (toFunDart d).adj⟩
            (toFunDart d).adj).unique h1 h2
          exact congrArg Subtype.val hEq
      right_inv := fun d ↦ by
        apply Dart.ext; apply Prod.ext
        · rfl
        · have h1 := hrot_p (invFunDart d)
          have h2 := hinv_p d
          have hEq := (hsucc_uniq d.fst ⟨(invFunDart d).snd, hHG (invFunDart d).adj⟩
            (invFunDart d).adj).unique h1 h2
          exact congrArg Subtype.val hEq }
  have hfst_rot : ∀ d : H.Dart, (rot d).fst = d.fst := fun _ ↦ rfl
  have hsame_rot : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    by_contra hnot
    let v : V := d₁.fst
    let U : Set (G.neighborSet v) :=
      {u | ∃ d : H.Dart, d.fst = v ∧ d.snd = u.1 ∧ rot.SameCycle d₁ d}
    have hu1 : (⟨d₁.snd, hHG d₁.adj⟩ : G.neighborSet v) ∈ U := ⟨d₁, rfl, rfl, Perm.SameCycle.rfl⟩
    have hd2_adj : H.Adj v d₂.snd := by dsimp only [v]; rw [hfst]; exact d₂.adj
    have hu2 : (⟨d₂.snd, hHG hd2_adj⟩ : G.neighborSet v) ∉ U := by
      rintro ⟨d, hfd, hsd, hsc⟩
      have hd : d = d₂ := Dart.ext _ _ (Prod.ext (hfd.trans hfst) hsd)
      exact hnot (hd ▸ hsc)
    have hcut := hcycles v U ⟨d₁.snd, hHG d₁.adj⟩ hu1 ⟨d₂.snd, hHG hd2_adj⟩ hu2
    have hs1 : s ⟨s(v, d₁.snd), hHG d₁.adj⟩ = 1 := hH_s d₁.adj
    have hs2 : s ⟨s(v, d₂.snd), hHG hd2_adj⟩ = 1 := hH_s hd2_adj
    have hzero : (∑ᶠ a : U, ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1) = 0 := by
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rcases (hp v a.1).eq_zero_or_one b.1 with h0 | h1
      · exact h0
      · exfalso
        rcases a.2 with ⟨da, hfa, hsa, hsca⟩
        have hwa : (rot da).fst = v := (hfst_rot da).trans hfa
        have hadj_a : H.Adj v a.1.1 := by have h := da.adj; rw [hfa, hsa] at h; exact h
        have hadj_rot : H.Adj v (rot da).snd := by have h := (rot da).adj; rw [hwa] at h; exact h
        have hpw : p v a.1 ⟨(rot da).snd, hHG hadj_rot⟩ = 1 := by
          have h0 := hrot_p da
          have heq_f : ∀ (w : V) (hw : da.fst = w) (ha' : G.neighborSet w) (hb' : G.neighborSet w),
              da.snd = ha'.1 → (rot da).snd = hb'.1 → p w ha' hb' = 1 := by
            intro w hw ha' hb' h1' h2'
            subst hw
            have h1'' : (⟨da.snd, hHG da.adj⟩ : G.neighborSet da.fst) = ha' := Subtype.ext h1'
            have h2'' : (⟨(rot da).snd, hHG (rot da).adj⟩ : G.neighborSet da.fst) = hb' :=
              Subtype.ext h2'
            rwa [← h1'', ← h2'']
          exact heq_f v hfa a.1 ⟨(rot da).snd, hHG hadj_rot⟩ hsa rfl
        have hEq_b : (⟨(rot da).snd, hHG hadj_rot⟩ : G.neighborSet v) = b.1 :=
          (hsucc_uniq v a.1 hadj_a).unique hpw h1
        have hmem_b : b.1 ∈ U :=
          ⟨rot da, hwa, congrArg Subtype.val hEq_b, hsca.trans ⟨1, rfl⟩⟩
        exact b.2 hmem_b
    rw [hs1, hs2, hzero] at hcut
    omega
  have hface_uniq : ∀ d : H.Dart,
      ∃! i : Fin fBar, c i ⟨d.toProd, hHG d.adj⟩ = 1 := by
    intro d
    have hsum := hdart_face ⟨d.toProd, hHG d.adj⟩
    have hsd :
        s ⟨(⟨d.toProd, hHG d.adj⟩ : G.Dart).edge, (⟨d.toProd, hHG d.adj⟩ : G.Dart).edge_mem⟩ = 1 :=
      hH_s d.adj
    rw [hsd] at hsum
    exact existsUnique_eq_one_of_sum_eq_one
      (isBinary_iff.mpr fun i ↦ (hc i).eq_zero_or_one _) hsum
  let fIdx : H.Dart → Fin fBar := fun d ↦ (hface_uniq d).choose
  have hfIdx_eq : ∀ d : H.Dart, c (fIdx d) ⟨d.toProd, hHG d.adj⟩ = 1 := fun d ↦
    (hface_uniq d).choose_spec.1
  set φ : Perm H.Dart := rot * dartRev H
  have hfIdx_inv : ∀ d : H.Dart, fIdx (φ d) = fIdx d := by
    intro d
    let i := fIdx d
    let d' := φ d
    have hci : c i ⟨d.toProd, hHG d.adj⟩ = 1 := hfIdx_eq d
    have hp_val : p d.snd ⟨d.fst, (hHG d.adj).symm⟩ ⟨d'.snd, hHG d'.adj⟩ = 1 := hrot_p d.symm
    have h1 := hsucc1 i d.snd ⟨d.fst, (hHG d.adj).symm⟩ ⟨d'.snd, hHG d'.adj⟩
    have hd_eq : (⟨(d.fst, d.snd), ((hHG d.adj).symm).symm⟩ : G.Dart) = ⟨d.toProd, hHG d.adj⟩ :=
      rfl
    have hd'_eq : (⟨(d.snd, d'.snd), hHG d'.adj⟩ : G.Dart) = ⟨d'.toProd, hHG d'.adj⟩ :=
      Dart.ext _ _ (Prod.ext (hfst_rot d.symm).symm rfl)
    rw [hd_eq, hci, hp_val, hd'_eq] at h1
    have hci' : c i ⟨d'.toProd, hHG d'.adj⟩ = 1 := by
      rcases (hc i).eq_zero_or_one ⟨d'.toProd, hHG d'.adj⟩ with h0 | h1' <;> omega
    exact (hface_uniq d').unique (hfIdx_eq d') hci'
  have hfIdx_zpow : ∀ (k : ℤ) (d : H.Dart), fIdx ((φ ^ k) d) = fIdx d := by
    intro k d
    induction k using Int.induction_on generalizing d with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Perm.mul_apply, ih, hfIdx_inv]
    | pred k ih =>
      rw [zpow_sub_one, Perm.mul_apply, ih]
      have h := hfIdx_inv (φ⁻¹ d)
      rw [Perm.inv_def, φ.apply_symm_apply] at h
      exact h.symm
  have hactive_surj : ∀ i : Fin fBar, x i = 1 →
      ∃ q : Quotient (SameCycle.setoid φ),
        Quotient.liftOn q fIdx (fun a b ⟨k, hk⟩ ↦ by rw [← hk, hfIdx_zpow]) = i := by
    intro i hxi
    have h3 := h3dart i
    rw [hxi, finsum_eq_sum_of_fintype] at h3
    have hex_a : ∃ a : G.Dart, c i a = 1 := by
      by_contra hall; push Not at hall
      have hz : (∑ a : G.Dart, c i a) = 0 := Finset.sum_eq_zero fun a _ ↦
        ((hc i).eq_zero_iff_ne_one a).mpr (hall a)
      omega
    obtain ⟨a, hca⟩ := hex_a
    have hsa : s ⟨a.edge, a.edge_mem⟩ = 1 := by
      have hsum := hdart_face a
      have hle : c i a ≤ ∑ j : Fin fBar, c j a :=
        Finset.single_le_sum (fun j _ ↦ (hc j).nonneg a) (Finset.mem_univ i)
      rcases hs.eq_zero_or_one ⟨a.edge, a.edge_mem⟩ with h0 | h1 <;> omega
    let dH : H.Dart := ⟨a.toProd, (subgraphOf_adj_iff G s a.fst a.snd).mpr ⟨a.adj, hsa⟩⟩
    refine ⟨⟦dH⟧, ?_⟩
    exact (hface_uniq dH).unique (hfIdx_eq dH) hca
  have hsum_x_le : (∑ i : Fin fBar, x i) ≤ (orbitCount (dartRev H * rot) : ℤ) := by
    have hcard_x : (∑ i : Fin fBar, x i) =
        ((Finset.univ.filter fun i : Fin fBar ↦ x i = 1).card : ℤ) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hx.eq_zero_or_one i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcard_x]
    have horb_eq : orbitCount (dartRev H * rot) = orbitCount φ :=
      TauCeti.orbitCount_mul_comm (dartRev H) rot
    rw [horb_eq, orbitCount_def, Nat.card_eq_fintype_card]
    norm_cast
    let liftF : Quotient (SameCycle.setoid φ) → Fin fBar :=
      Quotient.lift fIdx fun a b ⟨k, hk⟩ ↦ by rw [← hk, hfIdx_zpow]
    have hsub : (Finset.univ.filter fun i : Fin fBar ↦ x i = 1) ⊆ Finset.univ.image liftF := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨q, hq⟩ := hactive_surj i hi
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have htrans : IsPretransitive (Subgroup.closure ({rot, dartRev H} :
      Set (Perm H.Dart))) H.Dart := by
    set K : Subgroup (Perm H.Dart) := Subgroup.closure {rot, dartRev H}
    have hfst_orb : ∀ a b : H.Dart, a.fst = b.fst → ∃ g : K, g • a = b := fun a b hf ↦ by
      obtain ⟨k, hk⟩ := hsame_rot a b hf
      exact ⟨⟨rot ^ k, K.zpow_mem (Subgroup.subset_closure (by simp)) k⟩, hk⟩
    have hwalk : ∀ {a b : V}, H.Walk a b →
        ∀ da db : H.Dart, da.fst = a → db.fst = b → ∃ g : K, g • da = db := by
      intro a b q
      induction q with
      | nil => intro da db h1 h2; exact hfst_orb da db (h1.trans h2.symm)
      | @cons a b c hab _ ih =>
        intro da dc h1 h3
        let dab : H.Dart := ⟨(a, b), hab⟩
        obtain ⟨g₁, hg₁⟩ := hfst_orb da dab h1
        obtain ⟨g₂, hg₂⟩ := ih dab.symm dc rfl h3
        let r : K := ⟨dartRev H, Subgroup.subset_closure (by simp)⟩
        exact ⟨g₂ * r * g₁, by rw [mul_smul, mul_smul, hg₁]; exact hg₂⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨q⟩ := hconn.preconnected a.fst b.fst
    exact hwalk q a b rfl rfl
  have hne_dart : Nonempty H.Dart := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨w, hw⟩ := hnoiso v₀
    exact ⟨⟨(v₀, w), hw⟩⟩
  have heuler_le := TauCeti.dartEulerChar_le_two_of_isPretransitive htrans
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, ← Nat.card_eq_fintype_card] at heuler_le
  have horb_rot : orbitCount rot = Nat.card V := by
    have hsc : ∀ d₁ d₂ : H.Dart, rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := fun d₁ d₂ ↦
      ⟨fun ⟨k, hk⟩ ↦ by
        have hp' : ∀ (m : ℤ) (a : H.Dart), ((rot ^ m) a).fst = a.fst := fun m a ↦ by
          induction m using Int.induction_on generalizing a with
          | zero => simp
          | succ m ih => rw [zpow_add_one, Perm.mul_apply, ih]; rfl
          | pred m ih =>
            rw [zpow_sub_one, Perm.mul_apply, ih]
            have h := hfst_rot (rot⁻¹ a)
            rw [Perm.inv_def, rot.apply_symm_apply] at h
            exact h.symm
        rw [← hk, hp'], hsame_rot d₁ d₂⟩
    let e : Quotient (SameCycle.setoid rot) ≃ V :=
      { toFun := Quotient.lift (fun d : H.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
        invFun := fun v ↦ ⟦⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
        right_inv := fun _ ↦ rfl }
    rw [orbitCount_def, Nat.card_congr e]
  have hdart_card : Nat.card H.Dart = 2 * H.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, H.dart_card_eq_twice_card_edges, ← H.coe_edgeFinset,
      Set.ncard_coe_finset]
  have horb_rev : orbitCount (dartRev H) = H.edgeSet.ncard := by
    have hpm := (dartRev_isPerfectMatching H).two_mul_orbitCount
    omega
  rw [finsum_edgeSelector_eq_ncard hs] at heuler
  have heu_eq : (orbitCount rot : ℤ) + orbitCount (dartRev H) +
      orbitCount (dartRev H * rot) = (Nat.card H.Dart : ℤ) + 2 := by
    change (Nat.card V : ℤ) + ∑ i : Fin fBar, x i = 2 + (H.edgeSet.ncard : ℤ) at heuler
    omega
  let P : PlanarRotation H := ⟨rot, hfst_rot, hsame_rot, heu_eq⟩
  exact (SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar H).mpr
    (P.isWagnerPlanar hconn hne_dart)

private lemma fw_complete_inout [Finite V] {G : SimpleGraph V}
    {fBar : ℕ} {s : G.edgeSet → ℤ} [DecidableRel (subgraphOf G s).Adj]
    (P : PlanarRotation (subgraphOf G s))
    (eF : Quotient (SameCycle.setoid (P.rot * dartRev (subgraphOf G s))) ≃
      Fin (orbitCount (P.rot * dartRev (subgraphOf G s))))
    (i : Fin fBar) (v : V) :
    let H := subgraphOf G s
    let c : Fin fBar → G.Dart → ℤ := fun j a ↦
      if h : H.Adj a.fst a.snd then if (eF ⟦⟨a.toProd, h⟩⟧).1 = j.1 then 1 else 0 else 0
    (∑ᶠ a : {a : G.Dart | a.snd = v}, c i a.1) = ∑ᶠ a : {a : G.Dart | a.fst = v}, c i a.1 := by
  cases nonempty_fintype V
  classical
  intro H c
  let φ := P.rot * dartRev H
  have hHG : H ≤ G := subgraphOf_le G s
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let eIn : {a : G.Dart | a.snd = v} ≃ {a : G.Dart | a.fst = v} :=
    { toFun := fun a ↦
        if hH : H.Adj a.1.fst a.1.snd then
          let d' := φ ⟨a.1.toProd, hH⟩
          ⟨⟨d'.toProd, hHG d'.adj⟩, by
            have h1 : (P.rot (⟨a.1.toProd, hH⟩ : H.Dart).symm).fst = a.1.snd := P.fst_rot _
            have h2 : a.1.snd = v := a.2
            exact h1.trans h2⟩
        else ⟨a.1.symm, a.2⟩
      invFun := fun b ↦
        if hH : H.Adj b.1.fst b.1.snd then
          let d' := φ⁻¹ ⟨b.1.toProd, hH⟩
          ⟨⟨d'.toProd, hHG d'.adj⟩, by
            have h1 : (P.rot⁻¹ ⟨b.1.toProd, hH⟩).fst = b.1.fst := P.fst_rot_inv _
            have h2 : b.1.fst = v := b.2
            exact h1.trans h2⟩
        else ⟨b.1.symm, b.2⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        by_cases hH : H.Adj a.1.fst a.1.snd
        · simp only [hH, ↓reduceDIte]
          have hH' : H.Adj (φ ⟨a.1.toProd, hH⟩).fst (φ ⟨a.1.toProd, hH⟩).snd :=
            (φ ⟨a.1.toProd, hH⟩).adj
          simp only [hH', ↓reduceDIte]
          apply Dart.ext
          exact congrArg (fun d : H.Dart ↦ d.toProd) (φ.symm_apply_apply ⟨a.1.toProd, hH⟩)
        · simp only [hH, ↓reduceDIte]
          have hH' : ¬ H.Adj a.1.symm.fst a.1.symm.snd := fun h ↦ hH h.symm
          simp only [hH', ↓reduceDIte]
          exact a.1.symm_symm
      right_inv := fun b ↦ by
        apply Subtype.ext
        by_cases hH : H.Adj b.1.fst b.1.snd
        · simp only [hH, ↓reduceDIte]
          have hH' : H.Adj (φ⁻¹ ⟨b.1.toProd, hH⟩).fst (φ⁻¹ ⟨b.1.toProd, hH⟩).snd :=
            (φ⁻¹ ⟨b.1.toProd, hH⟩).adj
          simp only [hH', ↓reduceDIte]
          apply Dart.ext
          exact congrArg (fun d : H.Dart ↦ d.toProd) (φ.apply_symm_apply ⟨b.1.toProd, hH⟩)
        · simp only [hH, ↓reduceDIte]
          have hH' : ¬ H.Adj b.1.symm.fst b.1.symm.snd := fun h ↦ hH h.symm
          simp only [hH', ↓reduceDIte]
          exact b.1.symm_symm }
  refine Fintype.sum_equiv eIn _ _ fun a ↦ ?_
  by_cases hH : H.Adj a.1.fst a.1.snd
  · have heIn_val : (eIn a).1 = ⟨(φ ⟨a.1.toProd, hH⟩).toProd, hHG (φ ⟨a.1.toProd, hH⟩).adj⟩ := by
      simp only [eIn, Equiv.coe_fn_mk, hH, ↓reduceDIte]
    have hH' : H.Adj (eIn a).1.fst (eIn a).1.snd := by
      rw [heIn_val]; exact (φ ⟨a.1.toProd, hH⟩).adj
    have hq : (⟦⟨(eIn a).1.toProd, hH'⟩⟧ : Quotient (SameCycle.setoid φ)) =
        ⟦⟨a.1.toProd, hH⟩⟧ := by
      apply Quotient.sound
      have hEq : (⟨(eIn a).1.toProd, hH'⟩ : H.Dart) = φ ⟨a.1.toProd, hH⟩ := by
        apply Dart.ext; exact congrArg (fun d : G.Dart ↦ d.toProd) heIn_val
      rw [hEq]
      exact Perm.SameCycle.symm ⟨1, rfl⟩
    dsimp only [c]
    simp only [hH, hH', ↓reduceDIte]
    rw [hq]
  · have heIn_val : (eIn a).1 = a.1.symm := by
      simp only [eIn, Equiv.coe_fn_mk, hH, ↓reduceDIte]
    have hH' : ¬ H.Adj (eIn a).1.fst (eIn a).1.snd := by
      rw [heIn_val]; exact fun h ↦ hH h.symm
    dsimp only [c]
    simp only [hH, hH', ↓reduceDIte]

private lemma fw_complete_cycles [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {s : G.edgeSet → ℤ} [DecidableRel (subgraphOf G s).Adj]
    (hs : IsBinary s) (P : PlanarRotation (subgraphOf G s))
    (v : V) (U : Set (G.neighborSet v)) (u : G.neighborSet v) (huU : u ∈ U)
    (u' : G.neighborSet v) (hu'U : u' ∉ U) :
    let H := subgraphOf G s
    let p : ∀ w : V, G.neighborSet w → G.neighborSet w → ℤ := fun w a b ↦
      if ha : H.Adj w a.1 then if (P.rot ⟨(w, a.1), ha⟩).snd = b.1 then 1 else 0 else 0
    s ⟨s(v, u.1), u.2⟩ + s ⟨s(v, u'.1), u'.2⟩ - 1 ≤
      ∑ᶠ a : U, ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1 := by
  cases nonempty_fintype V
  classical
  intro H p
  have hHG : H ≤ G := subgraphOf_le G s
  rw [finsum_eq_sum_of_fintype]
  by_cases h1 : s ⟨s(v, u.1), u.2⟩ = 1 ∧ s ⟨s(v, u'.1), u'.2⟩ = 1
  · have hadj1 : H.Adj v u.1 := (subgraphOf_adj_iff G s v u.1).mpr ⟨u.2, h1.1⟩
    have hadj2 : H.Adj v u'.1 := (subgraphOf_adj_iff G s v u'.1).mpr ⟨u'.2, h1.2⟩
    let d1 : H.Dart := ⟨(v, u.1), hadj1⟩
    let d2 : H.Dart := ⟨(v, u'.1), hadj2⟩
    obtain ⟨n, hn⟩ := (P.sameCycle_of_fst_eq d1 d2 rfl).exists_nat_pow_eq
    have hfst_pow : ∀ k : ℕ, ((P.rot ^ k) d1).fst = v := fun k ↦ by
      simpa only [zpow_natCast] using P.fst_rot_zpow k d1
    let nbrOf : ℕ → G.neighborSet v := fun k ↦
      ⟨((P.rot ^ k) d1).snd, hHG (by rw [← hfst_pow k]; exact ((P.rot ^ k) d1).adj)⟩
    have hP_start : nbrOf 0 ∈ U := huU
    have hP_end : nbrOf n ∉ U := by
      have hEq : nbrOf n = u' := Subtype.ext (by change ((P.rot ^ n) d1).snd = u'.1; rw [hn])
      rwa [hEq]
    have hex_step : ∃ k : ℕ, k < n ∧ nbrOf k ∈ U ∧ nbrOf (k + 1) ∉ U := by
      clear hn
      induction n with
      | zero => exact (hP_end hP_start).elim
      | succ m ih =>
        by_cases hm : nbrOf m ∈ U
        · exact ⟨m, Nat.lt_succ_self m, hm, hP_end⟩
        · obtain ⟨k, hkm, hk1, hk2⟩ := ih hm
          exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
    obtain ⟨k, _, hk1, hk2⟩ := hex_step
    let dk := (P.rot ^ k) d1
    have hfk : dk.fst = v := hfst_pow k
    have hadj_k : H.Adj v dk.snd := by rw [← hfk]; exact dk.adj
    let a₀ : U := ⟨nbrOf k, hk1⟩
    let b₀ : (Uᶜ : Set (G.neighborSet v)) := ⟨nbrOf (k + 1), hk2⟩
    have hpa : p v a₀.1 b₀.1 = 1 := by
      dsimp only [p]
      have ha_adj : H.Adj v a₀.1.1 := hadj_k
      simp only [ha_adj, ↓reduceDIte]
      have hd_eq : (⟨(v, a₀.1.1), ha_adj⟩ : H.Dart) = dk :=
        Dart.ext _ _ (Prod.ext hfk.symm rfl)
      rw [hd_eq]
      have hsnd_eq : (P.rot dk).snd = b₀.1.1 := by
        change (P.rot ((P.rot ^ k) d1)).snd = ((P.rot ^ (k + 1)) d1).snd
        rw [pow_succ', Perm.mul_apply]
      simp only [hsnd_eq, ↓reduceIte]
    have hle1 : (1 : ℤ) ≤ ∑ b : (Uᶜ : Set (G.neighborSet v)), p v a₀.1 b.1 := by
      rw [← hpa]
      exact Finset.single_le_sum (f := fun b : (Uᶜ : Set (G.neighborSet v)) ↦ p v a₀.1 b.1)
        (fun b _ ↦ by dsimp only [p]; split_ifs <;> omega) (Finset.mem_univ b₀)
    have hle2 : (∑ b : (Uᶜ : Set (G.neighborSet v)), p v a₀.1 b.1) ≤
        ∑ a : U, ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact Finset.single_le_sum
        (f := fun a : U ↦ ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1)
        (fun a _ ↦ by
          rw [finsum_eq_sum_of_fintype]
          exact Finset.sum_nonneg fun b _ ↦ by dsimp only [p]; split_ifs <;> omega)
        (Finset.mem_univ a₀)
    omega
  · have hnn : 0 ≤ ∑ a : U, ∑ᶠ b : (Uᶜ : Set (G.neighborSet v)), p v a.1 b.1 :=
      Finset.sum_nonneg fun a _ ↦ by
        rw [finsum_eq_sum_of_fintype]
        exact Finset.sum_nonneg fun b _ ↦ by dsimp only [p]; split_ifs <;> omega
    rcases hs.eq_zero_or_one ⟨s(v, u.1), u.2⟩ with h0 | h1' <;>
      rcases hs.eq_zero_or_one ⟨s(v, u'.1), u'.2⟩ with h0' | h1''
    · omega
    · omega
    · omega
    · exact (h1 ⟨h1', h1''⟩).elim

/-- **Completeness of the Facial Walks ILP on Connected Planar Subgraphs** (`main.tex:383–437`):
every connected planar spanning subgraph `H = subgraphOf G s` on `n ≥ 3` vertices admits a
feasible Facial Walks assignment `(x, c, p)` satisfying `(1a), (1c), (1d)–(1l)` whenever
`2 * n - 4 ≤ fBar`, and additionally `(1b)` whenever `n + 1 ≤ |E(H)|`. -/
theorem facialWalks_complete_of_connected [Finite V] {G : SimpleGraph V} {fBar : ℕ}
    {s : G.edgeSet → ℤ} (hs : IsBinary s) (hconn : (subgraphOf G s).Connected)
    (hpl : (subgraphOf G s).IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V)
    (hfBar : 2 * Nat.card V - 4 ≤ fBar) :
    ∃ (x : Fin fBar → ℤ) (c : Fin fBar → G.Dart → ℤ)
      (p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ),
      FacialWalksCore G fBar s x c p ∧ FacialWalksFacesDesc x ∧
      (Nat.card V + 1 ≤ (subgraphOf G s).edgeSet.ncard → FacialWalksAtLeastThreeFaces x) := by
  cases nonempty_fintype V
  classical
  let H : SimpleGraph V := subgraphOf G s
  have hHG : H ≤ G := subgraphOf_le G s
  have hH_s : ∀ {a b : V} (hab : H.Adj a b), s ⟨s(a, b), hHG hab⟩ = 1 := fun hab ↦
    ((subgraphOf_adj_iff G s _ _).mp hab).2
  obtain ⟨P⟩ := exists_planarRotation_of_connected_isTopologicallyPlanar hconn hpl hV
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := by
    intro v
    have hex_ne : ∃ z : V, z ≠ v := by
      by_contra hall; push Not at hall
      have hcard := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ {v} from
        fun z _ ↦ by simp [hall z])
      rw [Finset.card_univ, Finset.card_singleton, ← Nat.card_eq_fintype_card] at hcard
      omega
    obtain ⟨z, hzv⟩ := hex_ne
    obtain ⟨w⟩ := hconn.preconnected v z
    cases w with
    | nil => exact (hzv rfl).elim
    | cons h _ => exact ⟨_, h⟩
  set φ : Perm H.Dart := P.rot * dartRev H
  have hF_eq : orbitCount φ = orbitCount P.facePerm :=
    TauCeti.orbitCount_mul_comm P.rot (dartRev H)
  have heu : (Nat.card V : ℤ) - (H.edgeSet.ncard : ℤ) + (orbitCount φ : ℤ) = 2 := by
    rw [hF_eq, Nat.card_eq_fintype_card]
    exact P.euler_formula hnoiso
  have hE_le : H.edgeSet.ncard + 6 ≤ 3 * Nat.card V := hpl.ncard_edgeSet_add_six_le hV
  set F : ℕ := orbitCount φ
  have hF_le : F ≤ fBar := by omega
  let eF : Quotient (SameCycle.setoid φ) ≃ Fin F :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, ← orbitCount_def])
  let x : Fin fBar → ℤ := fun i ↦ if i.1 < F then 1 else 0
  let c : Fin fBar → G.Dart → ℤ := fun i a ↦
    if h : H.Adj a.fst a.snd then
      if (eF ⟦⟨a.toProd, h⟩⟧).1 = i.1 then 1 else 0
    else 0
  let p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ := fun v u w ↦
    if hu : H.Adj v u.1 then
      if (P.rot ⟨(v, u.1), hu⟩).snd = w.1 then 1 else 0
    else 0
  refine ⟨x, c, p, ?_, ?_, ?_⟩
  · refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isBinary_iff.mpr fun i ↦ by dsimp only [x]; split_ifs <;> simp
    · intro i; exact isBinary_iff.mpr fun a ↦ by dsimp only [c]; split_ifs <;> simp
    · intro v u; exact isBinary_iff.mpr fun w ↦ by dsimp only [p]; split_ifs <;> simp
    · have hsum_x : (∑ i : Fin fBar, x i) = (F : ℤ) := by
        have hcard : (Finset.univ.filter fun i : Fin fBar ↦ i.1 < F).card = F := by
          let emb : Fin F ↪ Fin fBar :=
            ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hF_le⟩, fun a b hab ↦ Fin.ext (by simpa using hab)⟩
          have hEq : (Finset.univ.filter fun i : Fin fBar ↦ i.1 < F) = Finset.univ.map emb := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.2⟩
          rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        calc (∑ i : Fin fBar, x i)
            = ((Finset.univ.filter fun i : Fin fBar ↦ i.1 < F).card : ℤ) := by
              rw [Finset.card_filter]; push_cast
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases h : i.1 < F <;> simp [x, h]
          _ = (F : ℤ) := by rw [hcard]
      rw [hsum_x, finsum_edgeSelector_eq_ncard hs]
      change (Nat.card V : ℤ) - ((subgraphOf G s).edgeSet.ncard : ℤ) + (F : ℤ) = 2 at heu
      omega
    · intro i
      rw [finsum_eq_sum_of_fintype]
      dsimp only [x]
      split_ifs with hi
      · let q := eF.symm ⟨i.1, hi⟩
        obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep q
        have hlen : 3 ≤ Function.minimalPeriod φ d₀ := by
          have hmp : Function.minimalPeriod φ d₀ =
              Function.minimalPeriod P.facePerm (P.rot⁻¹ d₀) := by
            have hiter : ∀ k : ℕ, (φ ^ k) d₀ = P.rot ((P.facePerm ^ k) (P.rot⁻¹ d₀)) := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih]
                rfl
            have hiff : ∀ k : ℕ, (φ ^ k) d₀ = d₀ ↔
                (P.facePerm ^ k) (P.rot⁻¹ d₀) = P.rot⁻¹ d₀ := fun k ↦ by
              rw [hiter k]
              exact ⟨fun h ↦ P.rot.injective (by simpa [Perm.inv_def] using h),
                fun h ↦ by rw [h, Perm.inv_def, P.rot.apply_symm_apply]⟩
            have h1 : ∀ k : ℕ, φ^[k] d₀ = d₀ ↔ P.facePerm^[k] (P.rot⁻¹ d₀) = P.rot⁻¹ d₀ :=
              fun k ↦ by simpa only [← Perm.coe_pow] using hiff k
            exact Function.minimalPeriod_eq_minimalPeriod_iff.mpr h1
          rw [hmp]
          exact three_le_faceLen_of_connected hconn hV P (P.rot⁻¹ d₀)
        set m := Function.minimalPeriod φ d₀
        let f : Fin m → G.Dart := fun k ↦
          ⟨((φ ^ k.1) d₀).toProd, hHG ((φ ^ k.1) d₀).adj⟩
        have hfinj : Function.Injective f := by
          intro a b hab
          apply Fin.ext
          have hd_eq : (φ ^ a.1) d₀ = (φ ^ b.1) d₀ := by
            apply Dart.ext; exact congrArg (fun d : G.Dart ↦ d.toProd) hab
          exact Function.iterate_injOn_Iio_minimalPeriod a.2 b.2
            (by simpa only [Perm.coe_pow] using hd_eq)
        let img : Finset G.Dart := Finset.univ.image f
        have hsum_img : (∑ a ∈ img, c i a) = (m : ℤ) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
          have hall : ∀ k : Fin m, c i (f k) = 1 := fun k ↦ by
            have hadj : H.Adj (f k).fst (f k).snd := ((φ ^ k.1) d₀).adj
            have hq : (⟦⟨(f k).toProd, hadj⟩⟧ : Quotient (SameCycle.setoid φ)) = q := by
              rw [← hd₀]
              apply Quotient.sound
              exact Perm.SameCycle.symm ⟨k.1, by rw [zpow_natCast]⟩
            have heval : (eF ⟦⟨(f k).toProd, hadj⟩⟧).1 = i.1 := by
              rw [hq, eF.apply_symm_apply]
            dsimp only [c]
            simp only [hadj, ↓reduceDIte, heval, ↓reduceIte]
          simp [hall]
        have hle_sum : (∑ a ∈ img, c i a) ≤ ∑ a : G.Dart, c i a :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ by dsimp only [c]; split_ifs <;> omega
        omega
      · have hnn : 0 ≤ ∑ a : G.Dart, c i a :=
          Finset.sum_nonneg fun a _ ↦ by dsimp only [c]; split_ifs <;> omega
        omega
    · intro a i
      dsimp only [c, x]
      split_ifs with h1 h2 h3
      · omega
      · exact (h3 (h2 ▸ (eF _).2)).elim
      · omega
      · omega
      · omega
      · omega
    · intro a
      by_cases hH : H.Adj a.fst a.snd
      · have hsd : s ⟨a.edge, a.edge_mem⟩ = 1 := hH_s hH
        rw [hsd]
        let i₀ : Fin fBar := ⟨(eF ⟦⟨a.toProd, hH⟩⟧).1, lt_of_lt_of_le (eF _).2 hF_le⟩
        rw [Finset.sum_eq_single i₀]
        · dsimp only [c, i₀]; simp only [hH, ↓reduceDIte, ↓reduceIte]
        · intro i _ hne
          dsimp only [c]
          have hne' : (eF ⟦⟨a.toProd, hH⟩⟧).1 ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
          simp only [hH, ↓reduceDIte, hne', ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hsa : s ⟨a.edge, a.edge_mem⟩ = 0 := by
          rcases hs.eq_zero_or_one ⟨a.edge, a.edge_mem⟩ with h0 | h1
          · exact h0
          · exact (hH ((subgraphOf_adj_iff G s a.fst a.snd).mpr ⟨a.adj, h1⟩)).elim
        rw [hsa]
        exact Finset.sum_eq_zero fun i _ ↦ by dsimp only [c]; simp only [hH, ↓reduceDIte]
    · intro i v; exact fw_complete_inout P eF i v
    · intro i v u w
      dsimp only [p]
      split_ifs with hu hw
      · have hH_in : H.Adj u.1 v := hu.symm
        have hH_out : H.Adj v w.1 := by
          have h := (P.rot ⟨(v, u.1), hu⟩).adj
          rwa [P.fst_rot, hw] at h
        have hrot_eq : P.rot ⟨(v, u.1), hu⟩ = ⟨(v, w.1), hH_out⟩ :=
          Dart.ext _ _ (Prod.ext (P.fst_rot _) hw)
        have hq : (⟦⟨(v, w.1), hH_out⟩⟧ : Quotient (SameCycle.setoid φ)) =
            ⟦⟨(u.1, v), hH_in⟩⟧ := by
          apply Quotient.sound
          rw [← hrot_eq]
          exact Perm.SameCycle.symm ⟨1, rfl⟩
        dsimp only [c]
        simp only [hH_in, hH_out, ↓reduceDIte, hq]
        split_ifs <;> omega
      · dsimp only [c]; split_ifs <;> omega
      · dsimp only [c]; split_ifs <;> omega
    · intro i v u w
      dsimp only [p]
      split_ifs with hu hw
      · have hH_in : H.Adj u.1 v := hu.symm
        have hH_out : H.Adj v w.1 := by
          have h := (P.rot ⟨(v, u.1), hu⟩).adj
          rwa [P.fst_rot, hw] at h
        have hrot_eq : P.rot ⟨(v, u.1), hu⟩ = ⟨(v, w.1), hH_out⟩ :=
          Dart.ext _ _ (Prod.ext (P.fst_rot _) hw)
        have hq : (⟦⟨(v, w.1), hH_out⟩⟧ : Quotient (SameCycle.setoid φ)) =
            ⟦⟨(u.1, v), hH_in⟩⟧ := by
          apply Quotient.sound
          rw [← hrot_eq]
          exact Perm.SameCycle.symm ⟨1, rfl⟩
        dsimp only [c]
        simp only [hH_in, hH_out, ↓reduceDIte, hq]
        split_ifs <;> omega
      · dsimp only [c]; split_ifs <;> omega
      · dsimp only [c]; split_ifs <;> omega
    · intro v u
      rw [finsum_eq_sum_of_fintype]
      by_cases hu : H.Adj v u.1
      · rw [hH_s hu]
        let w₀ : G.neighborSet v :=
          ⟨(P.rot ⟨(v, u.1), hu⟩).snd, hHG (by
            have h := (P.rot ⟨(v, u.1), hu⟩).adj
            rwa [P.fst_rot] at h)⟩
        rw [Finset.sum_eq_single w₀]
        · dsimp only [p, w₀]; simp only [hu, ↓reduceDIte, ↓reduceIte]
        · intro w _ hne
          dsimp only [p]
          have hne' : (P.rot ⟨(v, u.1), hu⟩).snd ≠ w.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp only [hu, ↓reduceDIte, hne', ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hsu : s ⟨s(v, u.1), u.2⟩ = 0 := by
          rcases hs.eq_zero_or_one ⟨s(v, u.1), u.2⟩ with h0 | h1
          · exact h0
          · exact (hu ((subgraphOf_adj_iff G s v u.1).mpr ⟨u.2, h1⟩)).elim
        rw [hsu]
        exact Finset.sum_eq_zero fun w _ ↦ by dsimp only [p]; simp only [hu, ↓reduceDIte]
    · intro v w
      rw [finsum_eq_sum_of_fintype]
      by_cases hw : H.Adj v w.1
      · rw [hH_s hw]
        let d_inv : H.Dart := P.rot⁻¹ ⟨(v, w.1), hw⟩
        have hfst_inv : d_inv.fst = v := P.fst_rot_inv ⟨(v, w.1), hw⟩
        have hu0_adj : H.Adj v d_inv.snd := by rw [← hfst_inv]; exact d_inv.adj
        let u₀ : G.neighborSet v := ⟨d_inv.snd, hHG hu0_adj⟩
        rw [Finset.sum_eq_single u₀]
        · dsimp only [p, u₀]
          simp only [hu0_adj, ↓reduceDIte]
          have hd_eq : (⟨(v, d_inv.snd), hu0_adj⟩ : H.Dart) = d_inv :=
            Dart.ext _ _ (Prod.ext hfst_inv.symm rfl)
          have hrot_back : (P.rot d_inv).snd = w.1 := by
            have h := P.rot.apply_symm_apply ⟨(v, w.1), hw⟩
            exact congrArg (fun d : H.Dart ↦ d.snd) h
          rw [hd_eq]; simp only [hrot_back, ↓reduceIte]
        · intro u _ hne
          dsimp only [p]
          split_ifs with hu hEq
          · exfalso
            have hrot_u : P.rot ⟨(v, u.1), hu⟩ = ⟨(v, w.1), hw⟩ :=
              Dart.ext _ _ (Prod.ext (P.fst_rot _) hEq)
            have hinv_u : (⟨(v, u.1), hu⟩ : H.Dart) = d_inv :=
              P.rot.injective (by
                dsimp only [d_inv]; rw [hrot_u, Perm.inv_def, P.rot.apply_symm_apply])
            exact hne (Subtype.ext (congrArg (fun z : H.Dart ↦ z.snd) hinv_u))
          · rfl
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hsw : s ⟨s(v, w.1), w.2⟩ = 0 := by
          rcases hs.eq_zero_or_one ⟨s(v, w.1), w.2⟩ with h0 | h1
          · exact h0
          · exact (hw ((subgraphOf_adj_iff G s v w.1).mpr ⟨w.2, h1⟩)).elim
        rw [hsw]
        exact Finset.sum_eq_zero fun u _ ↦ by
          dsimp only [p]
          split_ifs with hu hEq
          · exfalso
            have h := (P.rot ⟨(v, u.1), hu⟩).adj
            rw [P.fst_rot, hEq] at h
            exact hw h
          · rfl
          · rfl
    · intro v U u huU u' hu'U; exact fw_complete_cycles hs P v U u huU u' hu'U
  · intro i hi
    dsimp only [x]
    split_ifs <;> omega
  · intro hE i hi
    dsimp only [x]
    have hF3 : 3 ≤ F := by
      change (Nat.card V : ℤ) - ((subgraphOf G s).edgeSet.ncard : ℤ) + (F : ℤ) = 2 at heu
      omega
    have hilt : i.1 < F := by omega
    simp only [hilt, ↓reduceIte]

/-- **Exact Characterization of Connected Planar Subgraphs via Facial Walks** (`main.tex:383–437`):
on a finite graph `G` with `n ≥ 3` vertices and `fBar ≥ 2n - 4`, a connected spanning subgraph
`subgraphOf G s` is topologically planar if and only if `s` extends to a feasible solution of
the core Facial Walks ILP `(1a), (1d)–(1l)`. -/
theorem facialWalks_iff_connected_isTopologicallyPlanar [Finite V] {G : SimpleGraph V} {fBar : ℕ}
    {s : G.edgeSet → ℤ} (hs : IsBinary s) (hconn : (subgraphOf G s).Connected)
    (hV : 3 ≤ Nat.card V) (hfBar : 2 * Nat.card V - 4 ≤ fBar) :
    (∃ (x : Fin fBar → ℤ) (c : Fin fBar → G.Dart → ℤ)
      (p : ∀ v : V, G.neighborSet v → G.neighborSet v → ℤ),
      FacialWalksCore G fBar s x c p) ↔ (subgraphOf G s).IsTopologicallyPlanar := by
  constructor
  · rintro ⟨x, c, p, hfw⟩
    exact facialWalks_sound_of_connected hfw hconn hV
  · intro hpl
    obtain ⟨x, c, p, hfw, _, _⟩ := facialWalks_complete_of_connected hs hconn hpl hV hfBar
    exact ⟨x, c, p, hfw⟩

end FacialWalksSoundComplete

end Papers.arxiv_1804_07143

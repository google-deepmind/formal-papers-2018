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
public import Papers.arxiv_1804_07143.Defs
public import Papers.arxiv_1804_07143.LeftRightTheory

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Section 5 (Trémaux Tree ILP & LRC Definitions)

This module defines the Left-Right Coloring ILP constraints of Chimani, Hedtke, and Wiedera
(`arXiv:1804.07143`, Section 5, `main.tex:578–684, 810–821`) and proves the Trémaux-tree
subproblem characterization:

* `LRCTreeCore`: Trémaux tree constraints `(3a)–(3i)` (`main.tex:604–612`).
* `LRCRootInDeg`: root/non-root in-degree constraints `(3l)–(3m)` (`main.tex:626–627`), which are
  required for soundness (see `README.md` `## Formalization Notes` and `Counterexamples.lean`).
* `LRCBlueSymBreak`: optional blue-default symmetry breaking `(3j)–(3k)` (`main.tex:617–618`).
* `LRCDFS`: optional DFS-tree uniqueness constraints `(3n)` (`main.tex:628`).
* `lrcC1`, `lrcCF`, `lrcR`, `lrcP1`, `lrcP2`, `lrcP3`, `LRCColoringConstraints`: cotree bicoloring
  functionals and constraints `(3o)–(3q)` (`main.tex:631–684, 810–821`).
* `lrcCF_nonpos`, `lrcCF_eq_zero_iff`, `lrcP1_le_zero`, `lrcP2_le_zero`, `lrcP3_le_zero`.
* `isTremauxTree_of_lrcTreeCore`, `lrcTreeCore_of_isTremauxTree`,
  `lrc_tree_ilp_iff_isTremauxTree`, and `exists_dfs_isTremauxTree`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. Section 5 Left-Right Coloring ILP Definitions (`main.tex:578–684`) -/

section LRCILPDefs

variable {V : Type*}

/-- Core Trémaux tree ILP constraints `(3a)–(3i)` (`main.tex:604–612`). -/
def LRCTreeCore (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (ℓ : V → V → ℤ) : Prop :=
  IsBinary s ∧ IsBinary t ∧ (∀ u v : V, ℓ u v = 0 ∨ ℓ u v = 1) ∧
  -- `(3a)` `∑_{d ∈ A} t_d = |V| - 1`
  (∑ᶠ d : G.Dart, t d) = (Nat.card V : ℤ) - 1 ∧
  -- `(3b)` `t_d ≤ s_{edge(d)}`
  (∀ d : G.Dart, t d ≤ s ⟨d.edge, d.edge_mem⟩) ∧
  -- `(3c)` `t_d ≤ ℓ_{d}`
  (∀ d : G.Dart, t d ≤ ℓ d.fst d.snd) ∧
  -- `(3d)` `ℓ_{vw} + ℓ_{wv} + t_{uv} + t_{uw} ≤ 2`
  (∀ (u : V) (d₁ d₂ : G.Dart), d₁.fst = u → d₂.fst = u → d₁ ≠ d₂ →
    ℓ d₁.snd d₂.snd + ℓ d₂.snd d₁.snd + t d₁ + t d₂ ≤ 2) ∧
  -- `(3e)` `ℓ_{uw} + ℓ_{vw} ≤ 1 + ℓ_{uv} + ℓ_{vu}`
  (∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ℓ u w + ℓ v w ≤ 1 + ℓ u v + ℓ v u) ∧
  -- `(3f)` `ℓ_{uv} + ℓ_{vw} ≤ ℓ_{uw} + 1`
  (∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ℓ u v + ℓ v w ≤ ℓ u w + 1) ∧
  -- `(3g)` `ℓ_{uv} + ℓ_{vu} ≤ 1`
  (∀ u v : V, u ≠ v → ℓ u v + ℓ v u ≤ 1) ∧
  -- `(3h)` `ℓ_{vv} = 1`
  (∀ v : V, ℓ v v = 1) ∧
  -- `(3i)` `s_e ≤ ℓ_{uv} + ℓ_{vu}`
  (∀ d : G.Dart, s ⟨d.edge, d.edge_mem⟩ ≤ ℓ d.fst d.snd + ℓ d.snd d.fst)

theorem lrcTreeCore_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (ℓ : V → V → ℤ) :
    LRCTreeCore G s t ℓ ↔
      IsBinary s ∧ IsBinary t ∧ (∀ u v : V, ℓ u v = 0 ∨ ℓ u v = 1) ∧
      (∑ᶠ d : G.Dart, t d) = (Nat.card V : ℤ) - 1 ∧
      (∀ d : G.Dart, t d ≤ s ⟨d.edge, d.edge_mem⟩) ∧
      (∀ d : G.Dart, t d ≤ ℓ d.fst d.snd) ∧
      (∀ (u : V) (d₁ d₂ : G.Dart), d₁.fst = u → d₂.fst = u → d₁ ≠ d₂ →
        ℓ d₁.snd d₂.snd + ℓ d₂.snd d₁.snd + t d₁ + t d₂ ≤ 2) ∧
      (∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ℓ u w + ℓ v w ≤ 1 + ℓ u v + ℓ v u) ∧
      (∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ℓ u v + ℓ v w ≤ ℓ u w + 1) ∧
      (∀ u v : V, u ≠ v → ℓ u v + ℓ v u ≤ 1) ∧
      (∀ v : V, ℓ v v = 1) ∧
      (∀ d : G.Dart, s ⟨d.edge, d.edge_mem⟩ ≤ ℓ d.fst d.snd + ℓ d.snd d.fst) :=
  Iff.rfl

/-- Root/non-root in-degree constraints `(3l)–(3m)` (`main.tex:626–627`): in-degree `0` at `root`
and in-degree `1` at every `v ≠ root`. Required for soundness (see `Counterexamples.lean`). -/
def LRCRootInDeg (G : SimpleGraph V) (root : V) (t : G.Dart → ℤ) : Prop :=
  (∑ᶠ d : { d : G.Dart // d.snd = root }, t d.1) = 0 ∧
  ∀ v : V, v ≠ root → (∑ᶠ d : { d : G.Dart // d.snd = v }, t d.1) = 1

theorem lrcRootInDeg_iff (G : SimpleGraph V) (root : V) (t : G.Dart → ℤ) :
    LRCRootInDeg G root t ↔
      (∑ᶠ d : { d : G.Dart // d.snd = root }, t d.1) = 0 ∧
      ∀ v : V, v ≠ root → (∑ᶠ d : { d : G.Dart // d.snd = v }, t d.1) = 1 :=
  Iff.rfl

/-- Optional blue-default symmetry-breaking constraints `(3j)–(3k)` (`main.tex:617–618`):
every tree edge and every deleted edge is colored blue (`r_e = 0`). -/
def LRCBlueSymBreak (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (rCol : G.edgeSet → ℤ) : Prop :=
  (∀ d : G.Dart, t d + t d.symm + rCol ⟨d.edge, d.edge_mem⟩ ≤ 1) ∧
  (∀ e : G.edgeSet, rCol e ≤ s e)

theorem lrcBlueSymBreak_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (rCol : G.edgeSet → ℤ) :
    LRCBlueSymBreak G s t rCol ↔
      (∀ d : G.Dart, t d + t d.symm + rCol ⟨d.edge, d.edge_mem⟩ ≤ 1) ∧
      (∀ e : G.edgeSet, rCol e ≤ s e) :=
  Iff.rfl

/-- Optional canonical DFS-tree constraints `(3n)` (`main.tex:628`) with respect to a strict
adjacency order `ltAdj u v w` (`uv <_\pi uw`): `t_{uw} + ℓ_{wv} + s_{uv} ≤ 2`. -/
def LRCDFS (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (ℓ : V → V → ℤ) (ltAdj : V → V → V → Prop) : Prop :=
  ∀ (u : V) (d₁ d₂ : G.Dart), d₁.fst = u → d₂.fst = u → ltAdj u d₁.snd d₂.snd →
    t d₂ + ℓ d₂.snd d₁.snd + s ⟨d₁.edge, d₁.edge_mem⟩ ≤ 2

theorem lrcDFS_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (ℓ : V → V → ℤ) (ltAdj : V → V → V → Prop) :
    LRCDFS G s t ℓ ltAdj ↔
      ∀ (u : V) (d₁ d₂ : G.Dart), d₁.fst = u → d₂.fst = u → ltAdj u d₁.snd d₂.snd →
        t d₂ + ℓ d₂.snd d₁.snd + s ⟨d₁.edge, d₁.edge_mem⟩ ≤ 2 :=
  Iff.rfl

/-- Single-dart forward-cotree indicator `C_{d} = ℓ_d + s_{edge(d)} - t_d - t_{rev(d)} - 2`
(`main.tex:632`). -/
@[expose] def lrcC1 {G : SimpleGraph V} (s : G.edgeSet → ℤ) (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (d : G.Dart) : ℤ :=
  ℓ d.fst d.snd + s ⟨d.edge, d.edge_mem⟩ - t d - t d.symm - 2

/-- Finite-set sum `C_F = ∑_{d ∈ F} C_{d}` (`main.tex:632`). -/
@[expose] def lrcCF {G : SimpleGraph V} (s : G.edgeSet → ℤ) (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (F : Finset G.Dart) : ℤ :=
  ∑ d ∈ F, lrcC1 s t ℓ d

/-- Shared prefix term `R^{u,v}_{α,β,γ}` (`main.tex:631`). -/
@[expose] def lrcR {G : SimpleGraph V} (s : G.edgeSet → ℤ) (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (α β γ : G.Dart) (u v : V) : ℤ :=
  lrcC1 s t ℓ α + lrcC1 s t ℓ β + lrcC1 s t ℓ γ + ℓ γ.fst α.fst + ℓ u v - 2

/-- Type-P1 indicator `P¹_{α,β}(γ, u, v)` (`main.tex:634–637`). -/
@[expose] def lrcP1 {G : SimpleGraph V} (s : G.edgeSet → ℤ) (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (α β γ : G.Dart) (u v : V) : ℤ :=
  lrcR s t ℓ α β γ u v + ℓ α.fst β.fst + ℓ β.fst u +
    ℓ u γ.snd - ℓ v γ.snd + ℓ v α.snd + ℓ v β.snd - 5

/-- Type-P2 indicator `P²_{α,β}(γ, u, v)` (`main.tex:638–641`). -/
@[expose] def lrcP2 {G : SimpleGraph V} (s : G.edgeSet → ℤ) (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (α β γ : G.Dart) (u v : V) : ℤ :=
  lrcR s t ℓ α β γ u v + ℓ α.fst β.fst + ℓ β.fst u +
    ℓ u α.snd - ℓ v α.snd + ℓ v β.snd + ℓ v γ.snd - 5

/-- Type-P3 indicator `P³_{α,β}(γ, δ, u, v, w)` (`main.tex:643–649`). -/
@[expose] def lrcP3 {G : SimpleGraph V} (s : G.edgeSet → ℤ) (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (α β γ δ : G.Dart) (u v w : V) : ℤ :=
  lrcR s t ℓ α β γ u v + lrcC1 s t ℓ δ + ℓ α.fst u + ℓ u v + ℓ u w +
    ℓ u α.snd + ℓ u β.snd + ℓ v α.snd - ℓ v β.snd + ℓ v γ.snd - ℓ v δ.snd -
    ℓ w α.snd + ℓ w β.snd - ℓ w γ.snd + ℓ w δ.snd - 9

/-- Left-Right cotree bicoloring constraints `(3o)–(3q)` (`main.tex:654–683`). -/
def LRCColoringConstraints (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (ℓ : V → V → ℤ) (rCol : G.edgeSet → ℤ) : Prop :=
  IsBinary rCol ∧
  -- `(3o)` P1 (`T`-alike)
  (∀ (α β γ : G.Dart) (u v : V),
    α.edge ≠ β.edge → α.edge ≠ γ.edge → β.edge ≠ γ.edge →
    u ≠ v → γ.fst ≠ α.fst → β.fst ≠ u →
    lrcP1 s t ℓ α β γ u v ≤ rCol ⟨α.edge, α.edge_mem⟩ - rCol ⟨β.edge, β.edge_mem⟩ ∧
    lrcP1 s t ℓ α β γ u v ≤ rCol ⟨β.edge, β.edge_mem⟩ - rCol ⟨α.edge, α.edge_mem⟩) ∧
  -- `(3p)` P2 (`T`-opposite with one auxiliary edge)
  (∀ (α β γ : G.Dart) (u v : V),
    α.edge ≠ β.edge → α.edge ≠ γ.edge → β.edge ≠ γ.edge →
    u ≠ v → γ.fst ≠ α.fst → α.fst ≠ β.fst → β.fst ≠ u →
    1 + lrcP2 s t ℓ α β γ u v ≤ rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ∧
    rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ≤ 1 - lrcP2 s t ℓ α β γ u v) ∧
  -- `(3q)` P3 (`T`-opposite with two auxiliary edges)
  (∀ (α β γ δ : G.Dart) (u v w : V),
    α.edge ≠ β.edge → α.edge ≠ γ.edge → α.edge ≠ δ.edge →
    β.edge ≠ γ.edge → β.edge ≠ δ.edge → γ.edge ≠ δ.edge →
    v ≠ w → α.fst = β.fst → γ.fst = δ.fst → γ.fst ≠ α.fst → α.fst ≠ u →
    1 + lrcP3 s t ℓ α β γ δ u v w ≤ rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ∧
    rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ≤ 1 - lrcP3 s t ℓ α β γ δ u v w)

theorem lrcColoringConstraints_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) (t : G.Dart → ℤ)
    (ℓ : V → V → ℤ) (rCol : G.edgeSet → ℤ) :
    LRCColoringConstraints G s t ℓ rCol ↔
      IsBinary rCol ∧
      (∀ (α β γ : G.Dart) (u v : V),
        α.edge ≠ β.edge → α.edge ≠ γ.edge → β.edge ≠ γ.edge →
        u ≠ v → γ.fst ≠ α.fst → β.fst ≠ u →
        lrcP1 s t ℓ α β γ u v ≤ rCol ⟨α.edge, α.edge_mem⟩ - rCol ⟨β.edge, β.edge_mem⟩ ∧
        lrcP1 s t ℓ α β γ u v ≤ rCol ⟨β.edge, β.edge_mem⟩ - rCol ⟨α.edge, α.edge_mem⟩) ∧
      (∀ (α β γ : G.Dart) (u v : V),
        α.edge ≠ β.edge → α.edge ≠ γ.edge → β.edge ≠ γ.edge →
        u ≠ v → γ.fst ≠ α.fst → α.fst ≠ β.fst → β.fst ≠ u →
        1 + lrcP2 s t ℓ α β γ u v ≤ rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ∧
        rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ≤ 1 - lrcP2 s t ℓ α β γ u v) ∧
      (∀ (α β γ δ : G.Dart) (u v w : V),
        α.edge ≠ β.edge → α.edge ≠ γ.edge → α.edge ≠ δ.edge →
        β.edge ≠ γ.edge → β.edge ≠ δ.edge → γ.edge ≠ δ.edge →
        v ≠ w → α.fst = β.fst → γ.fst = δ.fst → γ.fst ≠ α.fst → α.fst ≠ u →
        1 + lrcP3 s t ℓ α β γ δ u v w ≤ rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ∧
        rCol ⟨α.edge, α.edge_mem⟩ + rCol ⟨β.edge, β.edge_mem⟩ ≤
          1 - lrcP3 s t ℓ α β γ δ u v w) :=
  Iff.rfl

end LRCILPDefs

/-! ### 2. Properties of `C_F`, `P¹`, `P²`, `P³`, and Trémaux Tree ILP Equivalence -/

section LRCILPProofs

variable {V : Type*}

theorem lrcC1_nonpos {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (d : G.Dart) :
    lrcC1 s t ℓ d ≤ 0 := by
  rcases (lrcTreeCore_iff G s t ℓ).mp hcore with ⟨hs, ht, hℓ, -⟩
  have h1 := hs.le_one ⟨d.edge, d.edge_mem⟩
  have h2 := ht.nonneg d
  have h3 := ht.nonneg d.symm
  have h4 : ℓ d.fst d.snd ≤ 1 := by rcases hℓ d.fst d.snd with h | h <;> omega
  unfold lrcC1; omega

theorem lrcC1_eq_zero_iff {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (d : G.Dart) :
    lrcC1 s t ℓ d = 0 ↔
      ℓ d.fst d.snd = 1 ∧ s ⟨d.edge, d.edge_mem⟩ = 1 ∧ t d = 0 ∧ t d.symm = 0 := by
  rcases (lrcTreeCore_iff G s t ℓ).mp hcore with ⟨hs, ht, hℓ, -⟩
  have h1 := hs.eq_zero_or_one ⟨d.edge, d.edge_mem⟩
  have h2 := ht.eq_zero_or_one d
  have h3 := ht.eq_zero_or_one d.symm
  have h4 := hℓ d.fst d.snd
  unfold lrcC1; omega

/-- (`main.tex:810–814`) For any finite dart set `F`, `C_F ≤ 0` (`-C_F ∈ ℕ`) and `C_F = 0` iff
every dart in `F` is a forward cotree dart of `subgraphOf G s`. -/
theorem lrcCF_nonpos {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (F : Finset G.Dart) :
    lrcCF s t ℓ F ≤ 0 := by
  unfold lrcCF
  exact Finset.sum_nonpos fun d _ ↦ lrcC1_nonpos hcore d

theorem lrcCF_eq_zero_iff {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (F : Finset G.Dart) :
    lrcCF s t ℓ F = 0 ↔
      ∀ d ∈ F, ℓ d.fst d.snd = 1 ∧ s ⟨d.edge, d.edge_mem⟩ = 1 ∧ t d = 0 ∧ t d.symm = 0 := by
  unfold lrcCF
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun d _ ↦ lrcC1_nonpos hcore d)]
  exact forall₂_congr fun d _ ↦ lrcC1_eq_zero_iff hcore d

private lemma lrcTreeCore_l_bound {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (x y : V) :
    0 ≤ ℓ x y ∧ ℓ x y ≤ 1 := by
  rcases ((lrcTreeCore_iff G s t ℓ).mp hcore).2.2.1 x y with h | h <;> omega

/-- (`main.tex:815–819`) All three configuration indicators `P¹`, `P²`, `P³` are always `≤ 0`
on any feasible `LRCTreeCore` assignment. -/
theorem lrcP1_le_zero {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (α β γ : G.Dart) (u v : V) :
    lrcP1 s t ℓ α β γ u v ≤ 0 := by
  have hcα := lrcC1_nonpos hcore α; have hcβ := lrcC1_nonpos hcore β
  have hcγ := lrcC1_nonpos hcore γ
  have := lrcTreeCore_l_bound hcore γ.fst α.fst; have := lrcTreeCore_l_bound hcore u v
  have := lrcTreeCore_l_bound hcore α.fst β.fst; have := lrcTreeCore_l_bound hcore β.fst u
  have := lrcTreeCore_l_bound hcore u γ.snd; have := lrcTreeCore_l_bound hcore v γ.snd
  have := lrcTreeCore_l_bound hcore v α.snd; have := lrcTreeCore_l_bound hcore v β.snd
  unfold lrcP1 lrcR; omega

theorem lrcP2_le_zero {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (α β γ : G.Dart) (u v : V) :
    lrcP2 s t ℓ α β γ u v ≤ 0 := by
  have hcα := lrcC1_nonpos hcore α; have hcβ := lrcC1_nonpos hcore β
  have hcγ := lrcC1_nonpos hcore γ
  have := lrcTreeCore_l_bound hcore γ.fst α.fst; have := lrcTreeCore_l_bound hcore u v
  have := lrcTreeCore_l_bound hcore α.fst β.fst; have := lrcTreeCore_l_bound hcore β.fst u
  have := lrcTreeCore_l_bound hcore u α.snd; have := lrcTreeCore_l_bound hcore v α.snd
  have := lrcTreeCore_l_bound hcore v β.snd; have := lrcTreeCore_l_bound hcore v γ.snd
  unfold lrcP2 lrcR; omega

theorem lrcP3_le_zero {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (α β γ δ : G.Dart) (u v w : V) :
    lrcP3 s t ℓ α β γ δ u v w ≤ 0 := by
  have hcα := lrcC1_nonpos hcore α; have hcβ := lrcC1_nonpos hcore β
  have hcγ := lrcC1_nonpos hcore γ; have hcδ := lrcC1_nonpos hcore δ
  have := lrcTreeCore_l_bound hcore γ.fst α.fst; have := lrcTreeCore_l_bound hcore u v
  have := lrcTreeCore_l_bound hcore α.fst u; have := lrcTreeCore_l_bound hcore u w
  have := lrcTreeCore_l_bound hcore u α.snd; have := lrcTreeCore_l_bound hcore u β.snd
  have := lrcTreeCore_l_bound hcore v α.snd; have := lrcTreeCore_l_bound hcore v β.snd
  have := lrcTreeCore_l_bound hcore v γ.snd; have := lrcTreeCore_l_bound hcore v δ.snd
  have := lrcTreeCore_l_bound hcore w α.snd; have := lrcTreeCore_l_bound hcore w β.snd
  have := lrcTreeCore_l_bound hcore w γ.snd; have := lrcTreeCore_l_bound hcore w δ.snd
  unfold lrcP3 lrcR; omega

/-- (`main.tex:815–819`) `P¹_{α,β}(γ, u, v) = 0` iff all constituent indicators are tight. -/
theorem lrcP1_eq_zero_iff {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (α β γ : G.Dart) (u v : V) :
    lrcP1 s t ℓ α β γ u v = 0 ↔
      lrcC1 s t ℓ α = 0 ∧ lrcC1 s t ℓ β = 0 ∧ lrcC1 s t ℓ γ = 0 ∧
      ℓ γ.fst α.fst = 1 ∧ ℓ u v = 1 ∧ ℓ α.fst β.fst = 1 ∧ ℓ β.fst u = 1 ∧
      ℓ u γ.snd = 1 ∧ ℓ v γ.snd = 0 ∧ ℓ v α.snd = 1 ∧ ℓ v β.snd = 1 := by
  have hcα := lrcC1_nonpos hcore α; have hcβ := lrcC1_nonpos hcore β
  have hcγ := lrcC1_nonpos hcore γ
  have := lrcTreeCore_l_bound hcore γ.fst α.fst; have := lrcTreeCore_l_bound hcore u v
  have := lrcTreeCore_l_bound hcore α.fst β.fst; have := lrcTreeCore_l_bound hcore β.fst u
  have := lrcTreeCore_l_bound hcore u γ.snd; have := lrcTreeCore_l_bound hcore v γ.snd
  have := lrcTreeCore_l_bound hcore v α.snd; have := lrcTreeCore_l_bound hcore v β.snd
  unfold lrcP1 lrcR; omega

/-- (`main.tex:815–819`) `P²_{α,β}(γ, u, v) = 0` iff all constituent indicators are tight. -/
theorem lrcP2_eq_zero_iff {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (α β γ : G.Dart) (u v : V) :
    lrcP2 s t ℓ α β γ u v = 0 ↔
      lrcC1 s t ℓ α = 0 ∧ lrcC1 s t ℓ β = 0 ∧ lrcC1 s t ℓ γ = 0 ∧
      ℓ γ.fst α.fst = 1 ∧ ℓ u v = 1 ∧ ℓ α.fst β.fst = 1 ∧ ℓ β.fst u = 1 ∧
      ℓ u α.snd = 1 ∧ ℓ v α.snd = 0 ∧ ℓ v β.snd = 1 ∧ ℓ v γ.snd = 1 := by
  have hcα := lrcC1_nonpos hcore α; have hcβ := lrcC1_nonpos hcore β
  have hcγ := lrcC1_nonpos hcore γ
  have := lrcTreeCore_l_bound hcore γ.fst α.fst; have := lrcTreeCore_l_bound hcore u v
  have := lrcTreeCore_l_bound hcore α.fst β.fst; have := lrcTreeCore_l_bound hcore β.fst u
  have := lrcTreeCore_l_bound hcore u α.snd; have := lrcTreeCore_l_bound hcore v α.snd
  have := lrcTreeCore_l_bound hcore v β.snd; have := lrcTreeCore_l_bound hcore v γ.snd
  unfold lrcP2 lrcR; omega

/-- (`main.tex:815–819`) `P³_{α,β}(γ, δ, u, v, w) = 0` iff all constituent indicators are tight. -/
theorem lrcP3_eq_zero_iff {G : SimpleGraph V} {s : G.edgeSet → ℤ} {t : G.Dart → ℤ}
    {ℓ : V → V → ℤ} (hcore : LRCTreeCore G s t ℓ) (α β γ δ : G.Dart) (u v w : V) :
    lrcP3 s t ℓ α β γ δ u v w = 0 ↔
      lrcC1 s t ℓ α = 0 ∧ lrcC1 s t ℓ β = 0 ∧ lrcC1 s t ℓ γ = 0 ∧ lrcC1 s t ℓ δ = 0 ∧
      ℓ γ.fst α.fst = 1 ∧ ℓ u v = 1 ∧ ℓ α.fst u = 1 ∧ ℓ u w = 1 ∧
      ℓ u α.snd = 1 ∧ ℓ u β.snd = 1 ∧ ℓ v α.snd = 1 ∧ ℓ v β.snd = 0 ∧
      ℓ v γ.snd = 1 ∧ ℓ v δ.snd = 0 ∧ ℓ w α.snd = 0 ∧ ℓ w β.snd = 1 ∧
      ℓ w γ.snd = 0 ∧ ℓ w δ.snd = 1 := by
  have hcα := lrcC1_nonpos hcore α; have hcβ := lrcC1_nonpos hcore β
  have hcγ := lrcC1_nonpos hcore γ; have hcδ := lrcC1_nonpos hcore δ
  have := lrcTreeCore_l_bound hcore γ.fst α.fst; have := lrcTreeCore_l_bound hcore u v
  have := lrcTreeCore_l_bound hcore α.fst u; have := lrcTreeCore_l_bound hcore u w
  have := lrcTreeCore_l_bound hcore u α.snd; have := lrcTreeCore_l_bound hcore u β.snd
  have := lrcTreeCore_l_bound hcore v α.snd; have := lrcTreeCore_l_bound hcore v β.snd
  have := lrcTreeCore_l_bound hcore v γ.snd; have := lrcTreeCore_l_bound hcore v δ.snd
  have := lrcTreeCore_l_bound hcore w α.snd; have := lrcTreeCore_l_bound hcore w β.snd
  have := lrcTreeCore_l_bound hcore w γ.snd; have := lrcTreeCore_l_bound hcore w δ.snd
  unfold lrcP3 lrcR; omega

/-- Helper: extract the unique Trémaux tree `T` and exact correspondence of `t` and `ℓ` from a
feasible `LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t`. -/
theorem isTremauxTree_of_lrcTreeCore [Finite V] {G : SimpleGraph V} {root : V}
    {s : G.edgeSet → ℤ} {t : G.Dart → ℤ} {ℓ : V → V → ℤ}
    (hcore : LRCTreeCore G s t ℓ) (hindeg : LRCRootInDeg G root t) :
    ∃ (T : SimpleGraph V) (hTr : IsTremauxTree (subgraphOf G s) root T),
      (∀ u v : V, ℓ u v = 1 ↔ hTr.isTree.IsAncestor root u v) ∧
      (∀ d : G.Dart, t d = 1 ↔ hTr.isTree.IsChild root d.fst d.snd) := by
  classical
  cases nonempty_fintype V
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  rcases (lrcTreeCore_iff G s t ℓ).mp hcore with
    ⟨hs, ht, hℓ, _, h3b, h3c, h3d, h3e, h3f, h3g, h3h, h3i⟩
  rcases (lrcRootInDeg_iff G root t).mp hindeg with ⟨h3l, h3m⟩
  -- Basic order properties of `ℓ`.
  have hℓ_trans : ∀ u v w : V, ℓ u v = 1 → ℓ v w = 1 → ℓ u w = 1 := by
    intro u v w huv hvw
    by_cases h1 : u = v
    · rwa [h1]
    by_cases h2 : v = w
    · rwa [← h2]
    by_cases h3 : u = w
    · rw [h3]; exact h3h w
    have := h3f u v w h1 h3 h2
    rcases hℓ u w with h | h <;> omega
  have hℓ_anti : ∀ u v : V, ℓ u v = 1 → ℓ v u = 1 → u = v := by
    intro u v huv hvu
    by_contra hne
    have := h3g u v hne; omega
  -- In-degree characterization from `(3l)–(3m)`.
  have ht_root : ∀ d : G.Dart, d.snd = root → t d = 0 := by
    intro d hd
    let S := { x : G.Dart // x.snd = root }
    let _ : Fintype S := Fintype.ofFinite S
    have hsum : (∑ x : S, t x.1) = 0 := by rw [← finsum_eq_sum_of_fintype]; exact h3l
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ ht.nonneg x.1)).mp hsum
      ⟨d, hd⟩ (Finset.mem_univ _)
    exact h0
  have ht_uniq_par : ∀ v : V, v ≠ root → ∃! d : G.Dart, d.snd = v ∧ t d = 1 := by
    intro v hv
    let S := { x : G.Dart // x.snd = v }
    let _ : Fintype S := Fintype.ofFinite S
    have hsum : (∑ x : S, t x.1) = 1 := by rw [← finsum_eq_sum_of_fintype]; exact h3m v hv
    have hex : ∃ x : S, t x.1 = 1 := by
      by_contra hall; push Not at hall
      have h0 : (∑ x : S, t x.1) = 0 := Finset.sum_eq_zero fun x _ ↦
        (ht.eq_zero_or_one x.1).resolve_right (hall x)
      omega
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨x₀.1, ⟨x₀.2, hx₀⟩, fun d ⟨hdv, hdt⟩ ↦ ?_⟩
    by_contra hne
    have hneS : (⟨d, hdv⟩ : S) ≠ x₀ := fun h ↦ hne (congrArg Subtype.val h)
    have h2 : t x₀.1 + t d ≤ ∑ x : S, t x.1 := by
      have hsub : ({x₀, ⟨d, hdv⟩} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ ht.nonneg x.1)
      rw [Finset.sum_pair hneS.symm] at hle
      exact hle
    omega
  -- Define the underlying undirected graph `T` of the arcs with `t d = 1`.
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ d : G.Dart, (d.fst = u ∧ d.snd = v ∨ d.fst = v ∧ d.snd = u) ∧ t d = 1
      symm := ⟨fun _ _ ⟨d, h, ht1⟩ ↦ ⟨d, h.symm, ht1⟩⟩
      loopless := ⟨fun _ ⟨d, h, _⟩ ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact d.adj.ne (h1.trans h2.symm)⟩ }
  have hT_le : T ≤ subgraphOf G s := by
    intro u v ⟨d, h, ht1⟩
    have hs1 : s ⟨d.edge, d.edge_mem⟩ = 1 := by
      have := h3b d; rcases hs.eq_zero_or_one ⟨d.edge, d.edge_mem⟩ with h0 | h1 <;> omega
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine (subgraphOf_adj_iff G s u v).mpr ⟨h1 ▸ h2 ▸ d.adj, ?_⟩
      have hEq : (⟨s(u, v), h1 ▸ h2 ▸ d.adj⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
        Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨h1.symm, h2.symm⟩))
      rwa [hEq]
    · refine (subgraphOf_adj_iff G s u v).mpr ⟨(h1 ▸ h2 ▸ d.adj).symm, ?_⟩
      have hEq : (⟨s(u, v), (h1 ▸ h2 ▸ d.adj).symm⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
        Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨h2.symm, h1.symm⟩))
      rwa [hEq]
  -- Every vertex `v` is `T`-reachable from `root`, by strong induction on `|{u | ℓ u v = 1}|`.
  have hreach_root : ∀ v : V, T.Reachable root v := by
    have haux : ∀ k : ℕ, ∀ v : V, (Finset.univ.filter fun u ↦ ℓ u v = 1).card = k →
        T.Reachable root v := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v hv_card
        by_cases hvr : v = root
        · rw [hvr]
        · obtain ⟨d, ⟨hd_snd, hd_t⟩, _⟩ := ht_uniq_par v hvr
          have hℓ_pv : ℓ d.fst v = 1 := by
            have := h3c d; rw [hd_snd] at this
            rcases hℓ d.fst v with h | h <;> omega
          have hsub : Finset.univ.filter (fun u ↦ ℓ u d.fst = 1) ⊂
              Finset.univ.filter (fun u ↦ ℓ u v = 1) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun hEq ↦ ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact hℓ_trans u d.fst v hu hℓ_pv
            · have hv_mem : v ∈ Finset.univ.filter (fun u ↦ ℓ u v = 1) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h3h v
              rw [← hEq] at hv_mem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
              exact d.adj.ne ((hℓ_anti d.fst v hℓ_pv hv_mem).trans hd_snd.symm)
          have hlt := Finset.card_lt_card hsub
          have hreach_p := ih _ (hv_card ▸ hlt) d.fst rfl
          have hadj : T.Adj d.fst v := ⟨d, Or.inl ⟨rfl, hd_snd⟩, hd_t⟩
          exact hreach_p.trans hadj.reachable
    intro v; exact haux _ v rfl
  have hT_conn : T.Connected :=
    @Connected.mk _ T (fun u v ↦ (hreach_root u).symm.trans (hreach_root v)) ⟨root⟩
  -- `T` is acyclic: along any cycle, a vertex maximal in `ℓ` would have two distinct `t`-parents!
  have hT_acyc : T.IsAcyclic := by
    intro v₀ c hc
    have hsup_ne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_mem, hu_max⟩ :=
      Finset.exists_max_image c.support.toFinset
        (fun w ↦ (Finset.univ.filter fun x ↦ ℓ x w = 1).card) hsup_ne
    have hu_sup : u ∈ c.support := List.mem_toFinset.mp hu_mem
    let c' := c.rotate u hu_sup
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hu_sup).mpr hc
    cases hc'_eq : c' with
    | nil => exact hc'.ne_nil hc'_eq
    | @cons _ w₁ _ hadj1 p =>
      cases hp_eq : p with
      | nil => exact hadj1.ne rfl
      | @cons _ w₂ _ hadj2 q =>
        let c_rev := c'.reverse
        have hc_rev : c_rev.IsCycle := hc'.reverse
        cases hrev_eq : c_rev with
        | nil => exact hc_rev.ne_nil hrev_eq
        | @cons _ w_last _ hadj_last r_walk =>
          have hw_ne : w₁ ≠ w_last := by
            intro hEq; subst hEq
            have hrev_edges : c_rev.edges = c'.edges.reverse := Walk.edges_reverse c'
            have hnd : c'.edges.Nodup := hc'.edges_nodup
            have hlen : 3 ≤ c'.length := hc'.three_le_length
            have hlen_e : c'.edges.length = c'.length := Walk.length_edges c'
            have hhd : c'.edges[0]'(by omega) = s(u, w₁) := Option.some.inj (by
              rw [← List.getElem?_eq_getElem, hc'_eq]; rfl)
            have hlst : c'.edges[c'.edges.length - 1]'(by omega) = s(u, w₁) := by
              have h0 : c_rev.edges[0]? = some s(u, w₁) := by rw [hrev_eq]; rfl
              have hrev0 : c'.edges.reverse[0]'(by rw [List.length_reverse]; omega) =
                  c'.edges[c'.edges.length - 1]'(by omega) := by
                rw [List.getElem_reverse]; rfl
              rw [← hrev0]
              exact Option.some.inj (by
                rw [← List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
                  ← hrev_edges, h0])
            have hinj := (List.Nodup.getElem_inj_iff hnd).mp (hhd.trans hlst.symm)
            omega
          have hpar_of_adj : ∀ w : V, w ∈ c.support → T.Adj u w →
              ∃ d : G.Dart, d.fst = w ∧ d.snd = u ∧ t d = 1 := by
            intro w hw hadj
            have huw_ne : u ≠ w := T.ne_of_adj hadj
            rcases hadj with ⟨d, ⟨h1, h2⟩ | ⟨h1, h2⟩, htd⟩
            · exfalso
              have hℓ_uw : ℓ u w = 1 := by
                have := h3c d; rw [h1, h2] at this
                rcases hℓ u w with h | h <;> omega
              have hsub : Finset.univ.filter (fun x ↦ ℓ x u = 1) ⊂
                  Finset.univ.filter (fun x ↦ ℓ x w = 1) := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  exact hℓ_trans x u w hx hℓ_uw
                · have hwm : w ∈ Finset.univ.filter (fun x ↦ ℓ x w = 1) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h3h w
                  rw [← hEq] at hwm
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwm
                  exact huw_ne (hℓ_anti u w hℓ_uw hwm)
              have hlt := Finset.card_lt_card hsub
              have hle := hu_max w (List.mem_toFinset.mpr hw)
              omega
            · exact ⟨d, h1, h2, htd⟩
          have hw1_mem : w₁ ∈ c.support := by
            have : w₁ ∈ c'.support := by rw [hc'_eq]; simp
            exact (Walk.mem_support_rotate_iff c u hu_sup).mp this
          have hwL_mem : w_last ∈ c.support := by
            have : w_last ∈ c_rev.support := by rw [hrev_eq]; simp
            rw [Walk.support_reverse, List.mem_reverse] at this
            exact (Walk.mem_support_rotate_iff c u hu_sup).mp this
          obtain ⟨d₁, hd1_f, hd1_s, hd1_t⟩ := hpar_of_adj w₁ hw1_mem hadj1
          obtain ⟨d₂, hd2_f, hd2_s, hd2_t⟩ := hpar_of_adj w_last hwL_mem hadj_last
          have hur : u ≠ root := fun hr ↦ by have := ht_root d₁ (hd1_s.trans hr); omega
          obtain ⟨_, _, huniq⟩ := ht_uniq_par u hur
          have hd_eq : d₁ = d₂ :=
            (huniq d₁ ⟨hd1_s, hd1_t⟩).trans (huniq d₂ ⟨hd2_s, hd2_t⟩).symm
          exact hw_ne (hd1_f.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hd_eq |>.trans hd2_f))
  have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
  -- Characterize `t d = 1 ↔ hT.IsChild root d.fst d.snd`.
  have ht_child : ∀ d : G.Dart, t d = 1 ↔ hT.IsChild root d.fst d.snd := by
    have hchild_of_t : ∀ d : G.Dart, t d = 1 → hT.IsChild root d.fst d.snd := by
      have hex_walk : ∀ k : ℕ, ∀ v : V, (Finset.univ.filter fun u ↦ ℓ u v = 1).card = k →
          ∃ p : T.Walk root v, p.IsPath ∧ ∀ x ∈ p.support, ℓ x v = 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro v hcard
          by_cases hvr : v = root
          · subst hvr
            exact ⟨Walk.nil, Walk.IsPath.nil, fun x hx ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hx; rw [hx]; exact h3h _⟩
          · obtain ⟨d, ⟨hd_s, hd_t⟩, _⟩ := ht_uniq_par v hvr
            have hℓ_pv : ℓ d.fst v = 1 := by
              have := h3c d; rw [hd_s] at this
              rcases hℓ d.fst v with h | h <;> omega
            have hsub : Finset.univ.filter (fun u ↦ ℓ u d.fst = 1) ⊂
                Finset.univ.filter (fun u ↦ ℓ u v = 1) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun hEq ↦ ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                exact hℓ_trans u d.fst v hu hℓ_pv
              · have hv_mem : v ∈ Finset.univ.filter (fun u ↦ ℓ u v = 1) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h3h v
                rw [← hEq] at hv_mem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
                exact d.adj.ne ((hℓ_anti d.fst v hℓ_pv hv_mem).trans hd_s.symm)
            obtain ⟨p, hp, hp_ℓ⟩ := ih _ (hcard ▸ Finset.card_lt_card hsub) d.fst rfl
            have hadj : T.Adj d.fst v := ⟨d, Or.inl ⟨rfl, hd_s⟩, hd_t⟩
            have hv_not_p : v ∉ p.support := fun hmem ↦
              d.adj.ne ((hℓ_anti d.fst v hℓ_pv (hp_ℓ v hmem)).trans hd_s.symm)
            have hpath' : (p.concat hadj).IsPath := by
              rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
              exact ⟨hp.support_nodup, List.nodup_singleton v, fun a ha b hb hEq ↦
                hv_not_p (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩
            refine ⟨p.concat hadj, hpath', fun x hx ↦ ?_⟩
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
            rcases hx with hxp | hxv
            · exact hℓ_trans x d.fst v (hp_ℓ x hxp) hℓ_pv
            · rw [hxv]; exact h3h v
      intro d htd
      have hℓ_d : ℓ d.fst d.snd = 1 := by
        have := h3c d; rcases hℓ d.fst d.snd with h | h <;> omega
      obtain ⟨p, hp, hp_ℓ⟩ := hex_walk _ d.fst rfl
      have hadj : T.Adj d.fst d.snd := ⟨d, Or.inl ⟨rfl, rfl⟩, htd⟩
      have hsnd_not_p : d.snd ∉ p.support := fun hmem ↦
        d.adj.ne (hℓ_anti d.fst d.snd hℓ_d (hp_ℓ d.snd hmem))
      have hpath' : (p.concat hadj).IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
        exact ⟨hp.support_nodup, List.nodup_singleton d.snd, fun a ha b hb hEq ↦
          hsnd_not_p (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩
      have huniq_p : p.concat hadj = hT.uniquePath root d.snd :=
        hT.uniquePath_eq_of_isPath hpath'
      have hanc : hT.IsAncestor root d.fst d.snd := by
        rw [hT.isAncestor_def, ← huniq_p, Walk.support_concat, List.mem_append]
        exact Or.inl p.end_mem_support
      exact ⟨hadj, hanc⟩
    intro d
    constructor
    · exact hchild_of_t d
    · intro hch
      rcases hch.adj with ⟨d', hdir, hd'_t⟩
      have hch' := hchild_of_t d' hd'_t
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hEq : d = d' := Dart.ext _ _ (Prod.ext h1.symm h2.symm)
        rwa [hEq]
      · exfalso
        have h1' : hT.IsAncestor root d.snd d.fst := h1 ▸ h2 ▸ hch'.isAncestor
        exact hch.ne (hT.isAncestor_antisymm hch.isAncestor h1')
  -- Characterize `ℓ u v = 1 ↔ hT.IsAncestor root u v`.
  have hℓ_anc_of_isAnc : ∀ u v : V, hT.IsAncestor root u v → ℓ u v = 1 := by
    intro u v
    have haux : ∀ k : ℕ, ∀ w : V, T.dist root w = k → hT.IsAncestor root u w → ℓ u w = 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro w hk huw
        by_cases hEq : u = w
        · rw [hEq]; exact h3h w
        · have hwr : w ≠ root := fun hr ↦
            hEq (hT.isAncestor_root_iff.mp (hr ▸ huw) |>.trans hr.symm)
          have hch := hT.isChild_treeParent hwr
          have hdist : T.dist root (hT.treeParent root w) < k := by
            have := (hT.isChild_iff_adj_and_dist_eq.mp hch).2; omega
          have hup : hT.IsAncestor root u (hT.treeParent root w) :=
            ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hwr).mp huw).resolve_left hEq
          have h1 := ih _ hdist (hT.treeParent root w) rfl hup
          have hadjG : G.Adj (hT.treeParent root w) w := subgraphOf_le G s (hT_le hch.adj)
          let dp : G.Dart := ⟨(hT.treeParent root w, w), hadjG⟩
          have htdp : t dp = 1 := (ht_child dp).mpr hch
          have h2 : ℓ (hT.treeParent root w) w = 1 := by
            have := h3c dp
            change t dp ≤ ℓ (hT.treeParent root w) w at this
            rcases hℓ (hT.treeParent root w) w with h | h <;> omega
          exact hℓ_trans u (hT.treeParent root w) w h1 h2
    exact haux _ v rfl
  have hℓ_iff_anc : ∀ u v : V, ℓ u v = 1 ↔ hT.IsAncestor root u v := by
    intro u v
    refine ⟨fun huv ↦ ?_, hℓ_anc_of_isAnc u v⟩
    by_contra hnot
    by_cases hvu : hT.IsAncestor root v u
    · exact hnot ((hℓ_anti u v huv (hℓ_anc_of_isAnc v u hvu)) ▸ hT.isAncestor_refl root v)
    · set a := treeMeet hT root u v
      have ha_lt_u : TreeLt hT root a u :=
        (treeLt_iff hT).mpr ⟨treeMeet_isAncestor_left hT root u v,
          fun h ↦ hnot (h ▸ treeMeet_isAncestor_right hT root u v)⟩
      have ha_lt_v : TreeLt hT root a v :=
        (treeLt_iff hT).mpr ⟨treeMeet_isAncestor_right hT root u v,
          fun h ↦ hvu (h ▸ treeMeet_isAncestor_left hT root u v)⟩
      obtain ⟨c₁, c₂, hcne, hc₁, hc₂, hc1_u, hc2_v⟩ :=
        exists_distinct_children_of_treeMeet hT ha_lt_u ha_lt_v
      let d₁ : G.Dart := ⟨(a, c₁), subgraphOf_le G s (hT_le hc₁.adj)⟩
      let d₂ : G.Dart := ⟨(a, c₂), subgraphOf_le G s (hT_le hc₂.adj)⟩
      have hdne : d₁ ≠ d₂ := fun h ↦ hcne (congrArg (fun d : G.Dart ↦ d.snd) h)
      have ht1 : t d₁ = 1 := (ht_child d₁).mpr hc₁
      have ht2 : t d₂ = 1 := (ht_child d₂).mpr hc₂
      have h3d_in := h3d a d₁ d₂ rfl rfl hdne
      change ℓ c₁ c₂ + ℓ c₂ c₁ + t d₁ + t d₂ ≤ 2 at h3d_in
      have hℓ12 : ℓ c₁ c₂ = 0 := by
        rcases hℓ c₁ c₂ with h | h <;> rcases hℓ c₂ c₁ with h' | h' <;> omega
      have hℓ21 : ℓ c₂ c₁ = 0 := by
        rcases hℓ c₁ c₂ with h | h <;> rcases hℓ c₂ c₁ with h' | h' <;> omega
      have hℓ_c1_v : ℓ c₁ v = 1 := hℓ_trans c₁ u v (hℓ_anc_of_isAnc c₁ u hc1_u) huv
      have hℓ_c2_v : ℓ c₂ v = 1 := hℓ_anc_of_isAnc c₂ v hc2_v
      by_cases hc2_eq_v : c₂ = v
      · rw [hc2_eq_v] at hℓ12; omega
      · have hc1_ne_v : c₁ ≠ v := fun h ↦
          Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hcne)
            (h ▸ hT.isAncestor_refl root v) hc2_v
        have h3e_in := h3e c₁ c₂ v hcne hc1_ne_v hc2_eq_v
        omega
  -- Conclude `IsTremauxTree (subgraphOf G s) root T`.
  have hTr : IsTremauxTree (subgraphOf G s) root T :=
    (isTremauxTree_iff (G := subgraphOf G s)).mpr ⟨hT_le, hT, fun x y hxy ↦ by
      obtain ⟨hGxy, hs1⟩ := (subgraphOf_adj_iff G s x y).mp hxy
      let d : G.Dart := ⟨(x, y), hGxy⟩
      have hsum := h3i d
      change s ⟨d.edge, d.edge_mem⟩ ≤ ℓ x y + ℓ y x at hsum
      have hs1' : s ⟨d.edge, d.edge_mem⟩ = 1 := hs1
      rcases hℓ x y with h1 | h1 <;> rcases hℓ y x with h2 | h2
      · omega
      · exact Or.inr ((hℓ_iff_anc y x).mp h2)
      · exact Or.inl ((hℓ_iff_anc x y).mp h1)
      · exact Or.inl ((hℓ_iff_anc x y).mp h1)⟩
  exact ⟨T, hTr, hℓ_iff_anc, ht_child⟩

/-- Construct `LRCTreeCore` and `LRCRootInDeg` assignments directly from any Trémaux tree
`hTr : IsTremauxTree (subgraphOf G s) root T`. -/
theorem lrcTreeCore_of_isTremauxTree [Finite V] {G T : SimpleGraph V} {root : V}
    {s : G.edgeSet → ℤ} (hs : IsBinary s) (hTr : IsTremauxTree (subgraphOf G s) root T)
    (t : G.Dart → ℤ) (ℓ : V → V → ℤ)
    (ht_bin : IsBinary t) (ht_iff : ∀ d : G.Dart, t d = 1 ↔ hTr.isTree.IsChild root d.fst d.snd)
    (hℓ_bin : ∀ u v : V, ℓ u v = 0 ∨ ℓ u v = 1)
    (hℓ_iff : ∀ u v : V, ℓ u v = 1 ↔ hTr.isTree.IsAncestor root u v) :
    LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t := by
  classical
  cases nonempty_fintype V
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hT := hTr.isTree
  have ht_def : ∀ d : G.Dart, t d = if hT.IsChild root d.fst d.snd then 1 else 0 := by
    intro d; split_ifs with hc
    · exact (ht_iff d).mpr hc
    · exact (ht_bin.eq_zero_or_one d).resolve_right (fun h ↦ hc ((ht_iff d).mp h))
  have hℓ_def : ∀ u v : V, ℓ u v = if hT.IsAncestor root u v then 1 else 0 := by
    intro u v; split_ifs with ha
    · exact (hℓ_iff u v).mpr ha
    · exact (hℓ_bin u v).resolve_right (fun h ↦ ha ((hℓ_iff u v).mp h))
  constructor
  · refine (lrcTreeCore_iff G s t ℓ).mpr ⟨hs, ht_bin, hℓ_bin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [finsum_eq_sum_of_fintype]
      have hcard_eq : (∑ d : G.Dart, t d) =
          ((Finset.univ.filter fun d : G.Dart ↦ hT.IsChild root d.fst d.snd).card : ℤ) := by
        simp only [ht_def, Finset.sum_boole]
      rw [hcard_eq, Nat.card_eq_fintype_card]
      let F := Finset.univ.filter fun d : G.Dart ↦ hT.IsChild root d.fst d.snd
      have hbij : F.card = (Finset.univ.erase root).card := by
        refine Finset.card_bij (fun d _ ↦ d.snd) ?_ ?_ ?_
        · intro d hd
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hd).2.ne_root, Finset.mem_univ _⟩
        · intro d₁ hd₁ d₂ hd₂ hEq
          have h1 := (Finset.mem_filter.mp hd₁).2
          have h2 := (Finset.mem_filter.mp hd₂).2
          have hpar : d₁.fst = d₂.fst :=
            (hT.isAncestor_treeParent_of_isChild h1).symm.trans
              (hEq ▸ hT.isAncestor_treeParent_of_isChild h2)
          exact Dart.ext _ _ (Prod.ext hpar hEq)
        · intro v hv
          have hvr : v ≠ root := (Finset.mem_erase.mp hv).1
          have hch := hT.isChild_treeParent hvr
          let d : G.Dart := ⟨(hT.treeParent root v, v), subgraphOf_le G s (hTr.le hch.adj)⟩
          exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
      omega
    · intro d; rw [ht_def d]; split_ifs with hc
      · have hadj := hTr.le hc.adj
        have hs1 := ((subgraphOf_adj_iff G s d.fst d.snd).mp hadj).2
        have : (⟨s(d.fst, d.snd), subgraphOf_le G s hadj⟩ : G.edgeSet) =
            ⟨d.edge, d.edge_mem⟩ := rfl
        rw [this] at hs1; omega
      · exact hs.nonneg _
    · intro d; rw [ht_def d, hℓ_def]; split_ifs with h1 h2
      · omega
      · exact (h2 h1.isAncestor).elim
      · omega
      · omega
    · intro u d₁ d₂ h1 h2 hne
      have hsnd : d₁.snd ≠ d₂.snd := fun h ↦ hne (Dart.ext _ _ (Prod.ext (h1.trans h2.symm) h))
      rw [hℓ_def, hℓ_def, ht_def d₁, ht_def d₂]
      by_cases hc1 : hT.IsChild root d₁.fst d₁.snd
      · by_cases hc2 : hT.IsChild root d₂.fst d₂.snd
        · have hdisj := hT.disjoint_sector_of_isChild_ne (h1 ▸ hc1) (h2 ▸ hc2) hsnd
          have hnot12 : ¬ hT.IsAncestor root d₁.snd d₂.snd := fun h12 ↦
            Set.disjoint_left.mp hdisj h12 (hT.isAncestor_refl root d₂.snd)
          have hnot21 : ¬ hT.IsAncestor root d₂.snd d₁.snd := fun h21 ↦
            Set.disjoint_left.mp hdisj (hT.isAncestor_refl root d₁.snd) h21
          simp only [hc1, hc2, hnot12, hnot21, ↓reduceIte]; omega
        · by_cases h12 : hT.IsAncestor root d₁.snd d₂.snd
          · have hnot21 : ¬ hT.IsAncestor root d₂.snd d₁.snd := fun h21 ↦
              hsnd (hT.isAncestor_antisymm h12 h21)
            simp only [hc1, hc2, h12, hnot21, ↓reduceIte]; omega
          · simp only [hc1, hc2, h12, ↓reduceIte]; split_ifs <;> omega
      · by_cases h12 : hT.IsAncestor root d₁.snd d₂.snd
        · have hnot21 : ¬ hT.IsAncestor root d₂.snd d₁.snd := fun h21 ↦
            hsnd (hT.isAncestor_antisymm h12 h21)
          simp only [hc1, h12, hnot21, ↓reduceIte]; split_ifs <;> omega
        · simp only [hc1, h12, ↓reduceIte]; split_ifs <;> omega
    · intro u v w _ _ _
      rw [hℓ_def, hℓ_def, hℓ_def, hℓ_def]
      by_cases h1 : hT.IsAncestor root u w
      · by_cases h2 : hT.IsAncestor root v w
        · rcases isAncestor_total_of_isAncestor hT h1 h2 with h | h <;>
            simp only [h1, h2, h, ↓reduceIte] <;> split_ifs <;> omega
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · intro u v w _ _ _
      rw [hℓ_def, hℓ_def, hℓ_def]
      by_cases h1 : hT.IsAncestor root u v
      · by_cases h2 : hT.IsAncestor root v w
        · have h3 := hT.isAncestor_trans h1 h2
          simp only [h1, h2, h3, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · intro u v huv
      rw [hℓ_def, hℓ_def]
      by_cases h1 : hT.IsAncestor root u v
      · have h2 : ¬ hT.IsAncestor root v u := fun h2 ↦ huv (hT.isAncestor_antisymm h1 h2)
        simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · intro v; exact (hℓ_iff v v).mpr (hT.isAncestor_refl root v)
    · intro d; rw [hℓ_def, hℓ_def]
      rcases hs.eq_zero_or_one ⟨d.edge, d.edge_mem⟩ with h0 | h1
      · rw [h0]; split_ifs <;> omega
      · have hadj : (subgraphOf G s).Adj d.fst d.snd :=
          (subgraphOf_adj_iff G s d.fst d.snd).mpr ⟨d.adj, h1⟩
        rcases hTr.ancestor_or_ancestor hadj with h | h <;> rw [h1] <;> split_ifs <;> omega
  · refine (lrcRootInDeg_iff G root t).mpr ⟨?_, ?_⟩
    · let S := { d : G.Dart // d.snd = root }
      let _ : Fintype S := Fintype.ofFinite S
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [ht_def d.1]; split_ifs with hc
      · exact (hc.ne_root d.2).elim
      · rfl
    · intro v hvr
      let S := { d : G.Dart // d.snd = v }
      let _ : Fintype S := Fintype.ofFinite S
      rw [finsum_eq_sum_of_fintype]
      have hch := hT.isChild_treeParent hvr
      let d₀ : S := ⟨⟨(hT.treeParent root v, v), subgraphOf_le G s (hTr.le hch.adj)⟩, rfl⟩
      rw [Finset.sum_eq_single d₀]
      · exact (ht_iff d₀.1).mpr hch
      · intro d _ hne
        rw [ht_def d.1]; split_ifs with hc
        · exfalso
          have hpar : d.1.fst = hT.treeParent root v :=
            (hT.isAncestor_treeParent_of_isChild hc).symm.trans (congrArg (hT.treeParent root) d.2)
          exact hne (Subtype.ext (Dart.ext _ _ (Prod.ext hpar d.2)))
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Trémaux-Tree ILP Characterization** (`main.tex:593–612, 620–628`): an edge selector `s`
extends to `(t, ℓ)` satisfying `LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t` if and only if `s`
is binary and `subgraphOf G s` is connected (equivalently admits a Trémaux tree rooted at
`root`). -/
theorem lrc_tree_ilp_iff_isTremauxTree [Finite V] (G : SimpleGraph V) (root : V)
    (s : G.edgeSet → ℤ) :
    (∃ (t : G.Dart → ℤ) (ℓ : V → V → ℤ), LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t) ↔
      IsBinary s ∧ (subgraphOf G s).Connected := by
  classical
  constructor
  · rintro ⟨t, ℓ, hcore, hr⟩
    obtain ⟨T, hTr, _, _⟩ := isTremauxTree_of_lrcTreeCore hcore hr
    exact ⟨((lrcTreeCore_iff G s t ℓ).mp hcore).1, hTr.isTree.connected.mono hTr.le⟩
  · rintro ⟨hs, hconn⟩
    obtain ⟨T, hTr⟩ := exists_isTremauxTree hconn root
    let t : G.Dart → ℤ := fun d ↦ if hTr.isTree.IsChild root d.fst d.snd then 1 else 0
    let ℓ : V → V → ℤ := fun u v ↦ if hTr.isTree.IsAncestor root u v then 1 else 0
    refine ⟨t, ℓ, lrcTreeCore_of_isTremauxTree hs hTr t ℓ
      (isBinary_iff.mpr fun d ↦ by dsimp only [t]; split_ifs <;> simp)
      (fun d ↦ by dsimp only [t]; split_ifs with h <;> simp [h])
      (fun u v ↦ by dsimp only [ℓ]; split_ifs <;> simp)
      (fun u v ↦ by dsimp only [ℓ]; split_ifs with h <;> simp [h])⟩

/-- Construct a canonical DFS Trémaux tree satisfying `(3n)` for any per-vertex strict linear
order `ltAdj u` on `V`, on any finite connected graph `H` with root `r`. -/
theorem exists_dfs_isTremauxTree [Finite V] {H : SimpleGraph V} (hH : H.Connected) (r : V)
    (ltAdj : V → V → V → Prop) [∀ u, IsStrictTotalOrder V (ltAdj u)] :
    ∃ (T : SimpleGraph V) (hTr : IsTremauxTree H r T),
      ∀ u v w : V, hTr.isTree.IsChild r u w → H.Adj u v → ltAdj u v w →
        ¬ hTr.isTree.IsAncestor r w v := by
  classical
  cases nonempty_fintype V
  have hstep : ∀ n : ℕ, ∀ (U : Set V) (hU_conn : (H.induce U).Connected) (u : U),
      U.ncard = n →
      ∃ (T : SimpleGraph U) (hTr : IsTremauxTree (H.induce U) u T),
        ∀ x y z : U, hTr.isTree.IsChild u x z → (H.induce U).Adj x y → ltAdj x.1 y.1 z.1 →
          ¬ hTr.isTree.IsAncestor u z y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U hU_conn u hn
      let U' : Set V := U \ {u.1}
      let H' : SimpleGraph U' := H.induce U'
      have hcomp_adj : ∀ c : H'.ConnectedComponent, ∃ w : U', w ∈ c.supp ∧ H.Adj u.1 w.1 := by
        intro c
        obtain ⟨w₀, hw₀⟩ := c.nonempty_supp
        obtain ⟨p⟩ := hU_conn u ⟨w₀.1, w₀.2.1⟩
        let p' := p.reverse.takeUntil u (by simp)
        have hne_end : u ≠ (⟨w₀.1, w₀.2.1⟩ : U) := fun h ↦ w₀.2.2 (congrArg Subtype.val h).symm
        let q := p'.reverse
        have hstep_q : ∃ (w₁ : U) (hadj : (H.induce U).Adj u w₁)
            (q_tl : (H.induce U).Walk w₁ ⟨w₀.1, w₀.2.1⟩), q = Walk.cons hadj q_tl := by
          have hgen : ∀ (v : U) (w : (H.induce U).Walk u v), u ≠ v →
              ∃ (w₁ : U) (hadj : (H.induce U).Adj u w₁) (tl : (H.induce U).Walk w₁ v),
                w = Walk.cons hadj tl := by
            intro v w hne
            cases w with
            | nil => exact (hne rfl).elim
            | cons hadj tl => exact ⟨_, hadj, tl, rfl⟩
          exact hgen ⟨w₀.1, w₀.2.1⟩ q hne_end
        obtain ⟨w₁, hadj, q_tl, hq⟩ := hstep_q
        have hw1_ne : w₁ ≠ u := hadj.ne.symm
        have hw1_U' : w₁.1 ∈ U' := ⟨w₁.2, fun h ↦ hw1_ne (Subtype.ext h)⟩
        have hq_no_u : ∀ x ∈ q_tl.support, x ≠ u := by
          intro x hx hxu
          subst x
          have hmem_p' : u ∈ p'.support.dropLast := by
            have hrev_sup : q.support = p'.support.reverse := Walk.support_reverse p'
            rw [hq] at hrev_sup
            have htail : p'.support.reverse.tail = q_tl.support := by
              rw [← hrev_sup]; rfl
            have hdl : p'.support.dropLast.reverse = q_tl.support := by
              rw [← List.tail_reverse, htail]
            exact List.mem_reverse.mp (hdl.symm ▸ hx)
          have hnot_init : u ∉ p'.support.dropLast := by
            have hcount := Walk.count_support_takeUntil_eq_one p.reverse
              (by simp : u ∈ p.reverse.support)
            have hlast : p'.support = p'.support.dropLast ++ [u] :=
              calc p'.support = p'.support.dropLast ++ [p'.support.getLast (Walk.support_ne_nil p')]
                  := (List.dropLast_append_getLast (Walk.support_ne_nil p')).symm
                _ = p'.support.dropLast ++ [u] :=
                  congrArg (p'.support.dropLast ++ [·]) (Walk.getLast_support p')
            change @List.count U instBEqOfDecidableEq u p'.support = 1 at hcount
            rw [hlast, @List.count_append _ instBEqOfDecidableEq,
              @List.count_singleton_self _ instBEqOfDecidableEq _] at hcount
            intro hm
            have hpos : 0 < @List.count U instBEqOfDecidableEq u p'.support.dropLast :=
              (@List.count_pos_iff U instBEqOfDecidableEq _ _ _).mpr hm
            omega
          exact hnot_init hmem_p'
        have hreach_H' : H'.Reachable ⟨w₁.1, hw1_U'⟩ w₀ := by
          have hlift : ∀ {a b : U} (w : (H.induce U).Walk a b)
              (hw : ∀ x ∈ w.support, x ≠ u),
              H'.Reachable ⟨a.1, a.2, fun h ↦ hw a w.start_mem_support (Subtype.ext h)⟩
                ⟨b.1, b.2, fun h ↦ hw b w.end_mem_support (Subtype.ext h)⟩ := by
            intro a b w
            induction w with
            | nil => intro _; exact Reachable.refl _
            | @cons a b c hab w' ihw =>
              intro hw
              have hadj' : H'.Adj
                  ⟨a.1, a.2, fun h ↦ hw a (by simp) (Subtype.ext h)⟩
                  ⟨b.1, b.2, fun h ↦ hw b (by simp) (Subtype.ext h)⟩ := hab
              exact hadj'.reachable.trans (ihw fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
          exact hlift q_tl hq_no_u
        have hw1_supp : ⟨w₁.1, hw1_U'⟩ ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff]
          have h1 : H'.connectedComponentMk ⟨w₁.1, hw1_U'⟩ = H'.connectedComponentMk w₀ :=
            ConnectedComponent.eq.mpr hreach_H'
          rw [h1, ← ConnectedComponent.mem_supp_iff]; exact hw₀
        exact ⟨⟨w₁.1, hw1_U'⟩, hw1_supp, hadj⟩
      -- Equip `U'` with the linear order induced by `ltAdj u.1` and pick each component's min.
      have : IsStrictTotalOrder V (ltAdj u.1) := inferInstance
      let instLO : LinearOrder U' :=
        { le := fun a b ↦ ltAdj u.1 a.1 b.1 ∨ a = b
          lt := fun a b ↦ ltAdj u.1 a.1 b.1
          le_refl := fun _ ↦ Or.inr rfl
          le_trans := fun a b c h1 h2 ↦ by
            rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
            · exact Or.inl (_root_.trans h1 h2)
            · exact Or.inl h1
            · exact Or.inl h2
            · exact Or.inr rfl
          lt_iff_le_not_ge := fun a b ↦ by
            constructor
            · intro h
              refine ⟨Or.inl h, fun h2 ↦ ?_⟩
              rcases h2 with h2 | h2
              · exact irrefl a.1 (_root_.trans h h2)
              · rw [h2] at h; exact irrefl a.1 h
            · rintro ⟨h1 | rfl, h2⟩
              · exact h1
              · exact (h2 (Or.inr rfl)).elim
          le_antisymm := fun a b h1 h2 ↦ by
            rcases h1 with h1 | h1
            · rcases h2 with h2 | h2
              · exact (irrefl a.1 (_root_.trans h1 h2)).elim
              · exact h2.symm
            · exact h1
          le_total := fun a b ↦ by
            rcases trichotomous (r := ltAdj u.1) a.1 b.1 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Subtype.ext h))
            · exact Or.inr (Or.inl h)
          toDecidableLE := Classical.decRel _ }
      let pickRoot (c : H'.ConnectedComponent) : U' :=
        let S : Finset U' := Finset.univ.filter fun w ↦ w ∈ c.supp ∧ H.Adj u.1 w.1
        have hSne : S.Nonempty := by
          obtain ⟨w, hw1, hw2⟩ := hcomp_adj c
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩⟩
        @Finset.min' U' instLO S hSne
      have hpick_spec : ∀ c : H'.ConnectedComponent,
          pickRoot c ∈ c.supp ∧ H.Adj u.1 (pickRoot c).1 ∧
          ∀ w : U', w ∈ c.supp → H.Adj u.1 w.1 → ¬ ltAdj u.1 w.1 (pickRoot c).1 := by
        intro c
        let S : Finset U' := Finset.univ.filter fun w ↦ w ∈ c.supp ∧ H.Adj u.1 w.1
        have hSne : S.Nonempty := by
          obtain ⟨w, hw1, hw2⟩ := hcomp_adj c
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩⟩
        have hmem : pickRoot c ∈ S := @Finset.min'_mem U' instLO S hSne
        have hmem' := (Finset.mem_filter.mp hmem).2
        refine ⟨hmem'.1, hmem'.2, fun w hw1 hw2 hlt ↦ ?_⟩
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩
        have hle : ltAdj u.1 (pickRoot c).1 w.1 ∨ pickRoot c = w :=
          @Finset.min'_le U' instLO S w hwS
        rcases hle with h1 | h1
        · exact irrefl w.1 (_root_.trans hlt h1)
        · rw [h1] at hlt; exact irrefl w.1 hlt
      let Uc (c : H'.ConnectedComponent) : Set V :=
        { x : V | ∃ hx : x ∈ U', ⟨x, hx⟩ ∈ c.supp }
      have hUc_sub : ∀ c, Uc c ⊆ U := fun _ _ ⟨hx, _⟩ ↦ hx.1
      have hUc_lt : ∀ c, (Uc c).ncard < n := by
        intro c
        rw [← hn]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite U)
        exact Set.ssubset_iff_subset_ne.mpr ⟨hUc_sub c, fun hEq ↦ by
          have hu_in : u.1 ∈ Uc c := by rw [hEq]; exact u.2
          exact hu_in.1.2 rfl⟩
      have hUc_conn : ∀ c, (H.induce (Uc c)).Connected := by
        intro c
        refine @Connected.mk _ (H.induce (Uc c)) (fun a b ↦ ?_)
          ⟨⟨(pickRoot c).1, (pickRoot c).2, (hpick_spec c).1⟩⟩
        have hreach : H'.Reachable ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ :=
          ConnectedComponent.exact (a.2.2.trans b.2.2.symm)
        rcases hreach with ⟨w⟩
        have hlift : ∀ {x y : U'} (p : H'.Walk x y) (hx : x ∈ c.supp) (hy : y ∈ c.supp),
            (H.induce (Uc c)).Reachable ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ := by
          intro x y p
          induction p with
          | nil => intro _ _; exact Reachable.refl _
          | @cons x y z hxy p' ihp =>
            intro hx hz
            have hy : y ∈ c.supp := by
              rw [ConnectedComponent.mem_supp_iff]
              have : H'.connectedComponentMk y = H'.connectedComponentMk x :=
                ConnectedComponent.eq.mpr ⟨Walk.cons hxy.symm Walk.nil⟩
              rw [this, ← ConnectedComponent.mem_supp_iff]; exact hx
            have hadj' : (H.induce (Uc c)).Adj ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ := hxy
            exact hadj'.reachable.trans (ihp hy hz)
        exact hlift w a.2.2 b.2.2
      have hrec : ∀ c : H'.ConnectedComponent,
          ∃ (Tc : SimpleGraph (Uc c))
            (hTrc : IsTremauxTree (H.induce (Uc c))
              ⟨(pickRoot c).1, (pickRoot c).2, (hpick_spec c).1⟩ Tc),
            ∀ x y z : Uc c, hTrc.isTree.IsChild _ x z → (H.induce (Uc c)).Adj x y →
              ltAdj x.1 y.1 z.1 → ¬ hTrc.isTree.IsAncestor _ z y := fun c ↦
        ih _ (hUc_lt c) (Uc c) (hUc_conn c)
          ⟨(pickRoot c).1, (pickRoot c).2, (hpick_spec c).1⟩ rfl
      choose Tc hTrc hdfs_c using hrec
      let T : SimpleGraph U :=
        { Adj := fun a b ↦
            (∃ c, (a = u ∧ b.1 = (pickRoot c).1) ∨ (b = u ∧ a.1 = (pickRoot c).1)) ∨
            (∃ (c : H'.ConnectedComponent) (ha : a.1 ∈ Uc c) (hb : b.1 ∈ Uc c),
              (Tc c).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)
          symm := ⟨fun a b h ↦ by
            rcases h with ⟨c, h1 | h2⟩ | ⟨c, ha, hb, hadj⟩
            · exact Or.inl ⟨c, Or.inr h1⟩
            · exact Or.inl ⟨c, Or.inl h2⟩
            · exact Or.inr ⟨c, hb, ha, hadj.symm⟩⟩
          loopless := ⟨fun a h ↦ by
            rcases h with ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨c, ha, _, hadj⟩
            · exact (pickRoot c).2.2 (h2.symm.trans (congrArg Subtype.val h1))
            · exact (pickRoot c).2.2 (h2.symm.trans (congrArg Subtype.val h1))
            · exact (Tc c).loopless.irrefl _ hadj⟩ }
      have hT_le : T ≤ H.induce U := by
        intro a b h
        rcases h with ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨c, ha, hb, hadj⟩
        · change H.Adj a.1 b.1; rw [h1, h2]; exact (hpick_spec c).2.1
        · change H.Adj a.1 b.1; rw [h1, h2]; exact (hpick_spec c).2.1.symm
        · exact (hTrc c).le hadj
      have hT_conn : T.Connected := by
        refine @Connected.mk _ T (fun a b ↦ ?_) ⟨u⟩
        have hru : ∀ x : U, T.Reachable u x := by
          intro x
          by_cases hxu : x = u
          · rw [hxu]
          · have hxU' : x.1 ∈ U' := ⟨x.2, fun h ↦ hxu (Subtype.ext h)⟩
            let c := H'.connectedComponentMk ⟨x.1, hxU'⟩
            have hxUc : x.1 ∈ Uc c := ⟨hxU', (ConnectedComponent.mem_supp_iff c _).mpr rfl⟩
            let rc : U := ⟨(pickRoot c).1, (pickRoot c).2.1⟩
            have hstep : T.Adj u rc := Or.inl ⟨c, Or.inl ⟨rfl, rfl⟩⟩
            obtain ⟨p⟩ := (hTrc c).isTree.connected
              ⟨(pickRoot c).1, (pickRoot c).2, (hpick_spec c).1⟩ ⟨x.1, hxUc⟩
            have hlift : ∀ {y z : Uc c}, (Tc c).Walk y z →
                T.Reachable ⟨y.1, hUc_sub c y.2⟩ ⟨z.1, hUc_sub c z.2⟩ := by
              intro y z q
              induction q with
              | nil => exact Reachable.refl _
              | @cons y z w hyz q' ihq =>
                exact (show T.Adj _ _ from Or.inr ⟨c, y.2, z.2, hyz⟩).reachable.trans ihq
            exact hstep.reachable.trans (hlift p)
        exact (hru a).symm.trans (hru b)
      have hT_acyc : T.IsAcyclic := by
        intro v₀ p hp
        by_cases hu_in : u ∈ p.support
        · let q := p.rotate u hu_in
          have hq : q.IsCycle := (Walk.isCycle_rotate hu_in).mpr hp
          cases hq_eq : q with
          | nil => exact hq.ne_nil hq_eq
          | @cons _ w₁ _ hadj1 tl =>
            have hw1_pick : ∃ c, w₁.1 = (pickRoot c).1 := by
              have huw1 : u ≠ w₁ := T.ne_of_adj hadj1
              rcases hadj1 with ⟨c, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨c, ha, _, _⟩
              · exact ⟨c, h2⟩
              · exact (huw1 h1.symm).elim
              · exact (ha.1.2 rfl).elim
            obtain ⟨c, hc1⟩ := hw1_pick
            let q_rev := q.reverse
            have hq_rev : q_rev.IsCycle := hq.reverse
            cases hrev_eq : q_rev with
            | nil => exact hq_rev.ne_nil hrev_eq
            | @cons _ wL _ hadjL _ =>
              have hw_ne : w₁ ≠ wL := by
                intro hEq; subst hEq
                have hnd : q.edges.Nodup := hq.edges_nodup
                have hlen : 3 ≤ q.length := hq.three_le_length
                have hlen_e : q.edges.length = q.length := Walk.length_edges q
                have hhd : q.edges[0]'(by omega) = s(u, w₁) := Option.some.inj (by
                  rw [← List.getElem?_eq_getElem, hq_eq]; rfl)
                have hlst : q.edges[q.edges.length - 1]'(by omega) = s(u, w₁) := by
                  have h0 : q_rev.edges[0]? = some s(u, w₁) := by rw [hrev_eq]; rfl
                  have hrev0 : q.edges.reverse[0]'(by rw [List.length_reverse]; omega) =
                      q.edges[q.edges.length - 1]'(by omega) := by
                    rw [List.getElem_reverse]; rfl
                  rw [← hrev0]
                  exact Option.some.inj (by
                    rw [← List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
                      ← Walk.edges_reverse, h0])
                have := (List.Nodup.getElem_inj_iff hnd).mp (hhd.trans hlst.symm)
                omega
              have hwL_pick : ∃ c', wL.1 = (pickRoot c').1 := by
                have huwL : u ≠ wL := T.ne_of_adj hadjL
                rcases hadjL with ⟨c', ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨c', ha, _, _⟩
                · exact ⟨c', h2⟩
                · exact (huwL h1.symm).elim
                · exact (ha.1.2 rfl).elim
              obtain ⟨c', hcL⟩ := hwL_pick
              have hc_eq : c = c' := by
                have htl_path : tl.IsPath := by
                  have htail := hq.support_nodup
                  rw [hq_eq] at htail
                  rw [Walk.isPath_def]
                  exact htail
                have htl_rev : tl.reverse.IsPath := htl_path.reverse
                have hrev_tl : q_rev = tl.reverse.append (Walk.cons hadj1.symm Walk.nil) := by
                  change q.reverse = _; rw [hq_eq, Walk.reverse_cons]
                cases htlr : tl.reverse with
                | nil =>
                  rw [htlr] at hrev_tl
                  have hlen := hq_rev.three_le_length
                  rw [hrev_tl] at hlen; simp at hlen
                | @cons _ wL' _ hadjL' body =>
                  rw [htlr, Walk.cons_append] at hrev_tl
                  have hwL_eq : wL' = wL := by
                    have h1 := congrArg (fun w : T.Walk u u ↦ w.getVert 1)
                      (hrev_eq.symm.trans hrev_tl)
                    simpa using h1.symm
                  subst hwL_eq
                  have hbody_no_u : ∀ x ∈ body.support, x ≠ u := by
                    intro x hx hxu; subst hxu
                    have hnd := htl_rev.support_nodup
                    rw [htlr, Walk.support_cons, List.nodup_cons] at hnd
                    exact hnd.1 hx
                  have hreach_H' : ∀ {a b : U} (w : T.Walk a b) (hw : ∀ x ∈ w.support, x ≠ u),
                      H'.Reachable ⟨a.1, a.2, fun h ↦ hw a w.start_mem_support (Subtype.ext h)⟩
                        ⟨b.1, b.2, fun h ↦ hw b w.end_mem_support (Subtype.ext h)⟩ := by
                    intro a b w
                    induction w with
                    | nil => intro _; exact Reachable.refl _
                    | @cons a b c hab w' ihw =>
                      intro hw
                      have hadjH' : H'.Adj
                          ⟨a.1, a.2, fun h ↦ hw a (by simp) (Subtype.ext h)⟩
                          ⟨b.1, b.2, fun h ↦ hw b (by simp) (Subtype.ext h)⟩ := hT_le hab
                      exact hadjH'.reachable.trans
                        (ihw fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
                  have hr := hreach_H' body hbody_no_u
                  have hcomp_eq : H'.connectedComponentMk ⟨wL'.1, wL'.2, fun h ↦
                      hbody_no_u wL' body.start_mem_support (Subtype.ext h)⟩ =
                    H'.connectedComponentMk ⟨w₁.1, w₁.2, fun h ↦
                      hbody_no_u w₁ body.end_mem_support (Subtype.ext h)⟩ :=
                    ConnectedComponent.eq.mpr hr
                  have h1 : H'.connectedComponentMk ⟨wL'.1, wL'.2, fun h ↦
                      hbody_no_u wL' body.start_mem_support (Subtype.ext h)⟩ = c' := by
                    have : (⟨wL'.1, wL'.2, fun h ↦
                        hbody_no_u wL' body.start_mem_support (Subtype.ext h)⟩ : U') =
                        pickRoot c' := Subtype.ext hcL
                    rw [this, ← ConnectedComponent.mem_supp_iff]; exact (hpick_spec c').1
                  have h2 : H'.connectedComponentMk ⟨w₁.1, w₁.2, fun h ↦
                      hbody_no_u w₁ body.end_mem_support (Subtype.ext h)⟩ = c := by
                    have : (⟨w₁.1, w₁.2, fun h ↦
                        hbody_no_u w₁ body.end_mem_support (Subtype.ext h)⟩ : U') =
                        pickRoot c := Subtype.ext hc1
                    rw [this, ← ConnectedComponent.mem_supp_iff]; exact (hpick_spec c).1
                  exact h2.symm.trans (hcomp_eq.symm.trans h1)
              exact hw_ne (Subtype.ext (hc1.trans (hc_eq ▸ hcL.symm)))
        · have hv0_U' : v₀.1 ∈ U' := ⟨v₀.2, fun h ↦ hu_in (Subtype.ext h ▸ p.start_mem_support)⟩
          let c := H'.connectedComponentMk ⟨v₀.1, hv0_U'⟩
          have hreach_Uc : ∀ {x y : U} (q : T.Walk x y), (∀ z ∈ q.support, z ≠ u) →
              x.1 ∈ Uc c → y.1 ∈ Uc c := by
            intro x y q
            induction q with
            | nil => intro _ hx; exact hx
            | @cons x y z hxy q' ihq =>
              intro hq hx
              have hyU' : y.1 ∈ U' := ⟨y.2, fun h ↦ hq y (by simp) (Subtype.ext h)⟩
              have hadjH' : H'.Adj ⟨x.1, hx.1⟩ ⟨y.1, hyU'⟩ := hT_le hxy
              have hyc : y.1 ∈ Uc c := ⟨hyU', by
                rw [ConnectedComponent.mem_supp_iff]
                have : H'.connectedComponentMk ⟨y.1, hyU'⟩ =
                    H'.connectedComponentMk ⟨x.1, hx.1⟩ :=
                  ConnectedComponent.eq.mpr hadjH'.symm.reachable
                rw [this, ← ConnectedComponent.mem_supp_iff]; exact hx.2⟩
              exact ihq (fun z hz ↦ hq z (List.mem_cons_of_mem x hz)) hyc
          have hlift : ∀ {a b : U} (w : T.Walk a b) (hw : ∀ x ∈ w.support, x ≠ u)
              (ha : a.1 ∈ Uc c),
              ∃ w' : (Tc c).Walk ⟨a.1, ha⟩ ⟨b.1, hreach_Uc w hw ha⟩,
                w'.support.map (fun z : Uc c ↦ z.1) = w.support.map (fun z : U ↦ z.1) ∧
                w'.edges.map (Sym2.map fun z : Uc c ↦ z.1) =
                  w.edges.map (Sym2.map fun z : U ↦ z.1) := by
            intro a b w
            induction w with
            | nil => intro _ ha; exact ⟨Walk.nil, rfl, rfl⟩
            | @cons a b d hab w' ihw =>
              intro hw ha
              have hb : b.1 ∈ Uc c := hreach_Uc (Walk.cons hab Walk.nil)
                (fun x hx ↦ by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hx
                  rcases hx with hxa | hxb
                  · rw [hxa]; exact hw a (by simp)
                  · rw [hxb]; exact hw b (by simp)) ha
              have hab_Tc : (Tc c).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
                rcases hab with ⟨c', ⟨h1, _⟩ | ⟨h2, _⟩⟩ | ⟨c', ha', hb', hadj'⟩
                · exact (hw a (by simp) h1).elim
                · exact (hw b (by simp) h2).elim
                · have hceq : c' = c := by
                    have h1 := (ConnectedComponent.mem_supp_iff c' _).mp ha'.2
                    have h2 := (ConnectedComponent.mem_supp_iff c _).mp ha.2
                    exact h1.symm.trans h2
                  subst hceq; exact hadj'
              obtain ⟨w'', hw''_s, hw''_e⟩ :=
                ihw (fun x hx ↦ hw x (List.mem_cons_of_mem a hx)) hb
              exact ⟨Walk.cons hab_Tc w'', by simp [hw''_s], by simp [hw''_e]⟩
          have hv0_Uc : v₀.1 ∈ Uc c := ⟨hv0_U', (ConnectedComponent.mem_supp_iff c _).mpr rfl⟩
          obtain ⟨p', hp'_sup, hp'_edges⟩ := hlift p (fun x hx hxu ↦ hu_in (hxu ▸ hx)) hv0_Uc
          have hp'_cyc : p'.IsCycle := by
            have hne : p' ≠ Walk.nil := by
              intro hnil; rw [hnil] at hp'_sup
              have hlen := congrArg List.length hp'_sup
              simp only [Walk.support_nil, List.map_cons, List.map_nil, List.length_singleton,
                List.length_map, Walk.length_support] at hlen
              have := hp.three_le_length; omega
            have htrail : p'.IsTrail := by
              refine ⟨List.Nodup.of_map (Sym2.map fun z : Uc c ↦ z.1) ?_⟩
              rw [hp'_edges]
              exact hp.edges_nodup.map (Sym2.map.injective (fun _ _ h ↦ Subtype.ext h))
            have hnd_tl : p'.support.tail.Nodup := by
              have hnd_p : p.support.tail.Nodup := hp.support_nodup
              have hmap_tl : p'.support.tail.map (fun z : Uc c ↦ z.1) =
                  p.support.tail.map (fun z : U ↦ z.1) := by
                have := congrArg List.tail hp'_sup
                simpa only [List.map_tail] using this
              have hnd_map : (p'.support.tail.map (fun z : Uc c ↦ z.1)).Nodup := by
                rw [hmap_tl]
                exact hnd_p.map (fun _ _ h ↦ Subtype.ext h)
              exact List.Nodup.of_map _ hnd_map
            exact p'.isCycle_def.mpr ⟨htrail, hne, hnd_tl⟩
          exact (hTrc c).isTree.isAcyclic p' hp'_cyc
      have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
      have hT_anc_Uc : ∀ (c : H'.ConnectedComponent) (a b : Uc c),
          hT.IsAncestor u ⟨a.1, hUc_sub c a.2⟩ ⟨b.1, hUc_sub c b.2⟩ ↔
            (hTrc c).isTree.IsAncestor ⟨(pickRoot c).1, (pickRoot c).2, (hpick_spec c).1⟩ a b := by
        intro c a b
        let rc_Uc : Uc c := ⟨(pickRoot c).1, (pickRoot c).2, (hpick_spec c).1⟩
        let rc_U : U := ⟨(pickRoot c).1, (pickRoot c).2.1⟩
        have hlift_path : ∀ (q : (Tc c).Walk rc_Uc b), q.IsPath →
            ∃ q' : T.Walk u ⟨b.1, hUc_sub c b.2⟩,
              q'.IsPath ∧
                q'.support = u :: q.support.map (fun z : Uc c ↦ ⟨z.1, hUc_sub c z.2⟩) := by
          intro q hq
          have hlift_inner : ∀ {x y : Uc c} (w : (Tc c).Walk x y),
              ∃ w' : T.Walk ⟨x.1, hUc_sub c x.2⟩ ⟨y.1, hUc_sub c y.2⟩,
                w'.support = w.support.map (fun z : Uc c ↦ ⟨z.1, hUc_sub c z.2⟩) := by
            intro x y w
            induction w with
            | nil => exact ⟨Walk.nil, rfl⟩
            | @cons x y z hxy w' ihw =>
              obtain ⟨w'', hw''⟩ := ihw
              exact ⟨Walk.cons (Or.inr ⟨c, x.2, y.2, hxy⟩) w'', by simp [hw'']⟩
          obtain ⟨q₀, hq₀⟩ := hlift_inner q
          have hstep : T.Adj u rc_U := Or.inl ⟨c, Or.inl ⟨rfl, rfl⟩⟩
          have hq' : (Walk.cons hstep q₀).IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, hq₀, List.nodup_cons]
            refine ⟨?_, hq.support_nodup.map
              (fun _ _ h ↦ Subtype.ext (congrArg (fun x : U ↦ x.1) h))⟩
            intro hu_m
            obtain ⟨z, _, hz⟩ := List.mem_map.mp hu_m
            exact z.2.1.2 (congrArg (fun x : U ↦ x.1) hz)
          exact ⟨Walk.cons hstep q₀, hq', by rw [Walk.support_cons, hq₀]⟩
        obtain ⟨q', hq'_path, hq'_sup⟩ :=
          hlift_path ((hTrc c).isTree.uniquePath rc_Uc b)
            ((hTrc c).isTree.uniquePath_isPath rc_Uc b)
        have huniq := hT.uniquePath_eq_of_isPath hq'_path
        rw [hT.isAncestor_def, (hTrc c).isTree.isAncestor_def, ← huniq, hq'_sup, List.mem_cons]
        constructor
        · rintro (hEq | hmem)
          · exact (a.2.1.2 (congrArg (fun x : U ↦ x.1) hEq)).elim
          · obtain ⟨z, hz, hza⟩ := List.mem_map.mp hmem
            have : z = a := Subtype.ext (congrArg (fun x : U ↦ x.1) hza)
            rwa [← this]
        · intro ha
          exact Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have hTr : IsTremauxTree (H.induce U) u T := by
        refine (isTremauxTree_iff (G := H.induce U)).mpr ⟨hT_le, hT, fun a b hab ↦ ?_⟩
        by_cases hau : a = u
        · rw [hau]; exact Or.inl (hT.isAncestor_root u b)
        by_cases hbu : b = u
        · rw [hbu]; exact Or.inr (hT.isAncestor_root u a)
        have haU' : a.1 ∈ U' := ⟨a.2, fun h ↦ hau (Subtype.ext h)⟩
        have hbU' : b.1 ∈ U' := ⟨b.2, fun h ↦ hbu (Subtype.ext h)⟩
        let c := H'.connectedComponentMk ⟨a.1, haU'⟩
        have haUc : a.1 ∈ Uc c := ⟨haU', (ConnectedComponent.mem_supp_iff c _).mpr rfl⟩
        have hadjH' : H'.Adj ⟨a.1, haU'⟩ ⟨b.1, hbU'⟩ := hab
        have hbUc : b.1 ∈ Uc c := ⟨hbU', by
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.eq.mpr hadjH'.symm.reachable⟩
        rcases (hTrc c).ancestor_or_ancestor
          (show (H.induce (Uc c)).Adj ⟨a.1, haUc⟩ ⟨b.1, hbUc⟩ from hab) with h1 | h2
        · exact Or.inl ((hT_anc_Uc c ⟨a.1, haUc⟩ ⟨b.1, hbUc⟩).mpr h1)
        · exact Or.inr ((hT_anc_Uc c ⟨b.1, hbUc⟩ ⟨a.1, haUc⟩).mpr h2)
      refine ⟨T, hTr, fun x y z hch hxy hlt hanc ↦ ?_⟩
      by_cases hxu : x = u
      · subst x
        have hz_pick : ∃ c, z.1 = (pickRoot c).1 := by
          rcases hch.adj with ⟨c, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨c, ha, _, _⟩
          · exact ⟨c, h2⟩
          · exact (hch.ne h1.symm).elim
          · exact (ha.1.2 rfl).elim
        obtain ⟨c, hzc⟩ := hz_pick
        have hy_ne_u : y ≠ u := hxy.ne.symm
        have hyU' : y.1 ∈ U' := ⟨y.2, fun h ↦ hy_ne_u (Subtype.ext h)⟩
        let cy := H'.connectedComponentMk ⟨y.1, hyU'⟩
        have hy_in_c : ⟨y.1, hyU'⟩ ∈ c.supp := by
          have hyUc : y.1 ∈ Uc cy := ⟨hyU', (ConnectedComponent.mem_supp_iff cy _).mpr rfl⟩
          have hz_in_cy : z.1 ∈ Uc cy := by
            let rc_Uc : Uc cy := ⟨(pickRoot cy).1, (pickRoot cy).2, (hpick_spec cy).1⟩
            let rc_U : U := ⟨(pickRoot cy).1, (pickRoot cy).2.1⟩
            have hlift_inner : ∀ {a b : Uc cy} (w : (Tc cy).Walk a b),
                ∃ w' : T.Walk ⟨a.1, hUc_sub cy a.2⟩ ⟨b.1, hUc_sub cy b.2⟩,
                  w'.support = w.support.map (fun q : Uc cy ↦ ⟨q.1, hUc_sub cy q.2⟩) := by
              intro a b w
              induction w with
              | nil => exact ⟨Walk.nil, rfl⟩
              | @cons a b d hab w' ihw =>
                obtain ⟨w'', hw''⟩ := ihw
                exact ⟨Walk.cons (Or.inr ⟨cy, a.2, b.2, hab⟩) w'', by simp [hw'']⟩
            obtain ⟨q₀, hq₀⟩ := hlift_inner ((hTrc cy).isTree.uniquePath rc_Uc ⟨y.1, hyUc⟩)
            have hstep : T.Adj u rc_U := Or.inl ⟨cy, Or.inl ⟨rfl, rfl⟩⟩
            have hpath : (Walk.cons hstep q₀).IsPath := by
              rw [Walk.isPath_def, Walk.support_cons, hq₀, List.nodup_cons]
              refine ⟨?_, ((hTrc cy).isTree.uniquePath_isPath _ _).support_nodup.map
                (fun _ _ h ↦ Subtype.ext (congrArg (fun x : U ↦ x.1) h))⟩
              intro hu_m
              obtain ⟨q, _, hq⟩ := List.mem_map.mp hu_m
              exact q.2.1.2 (congrArg (fun x : U ↦ x.1) hq)
            have huniq := hT.uniquePath_eq_of_isPath hpath
            rw [hT.isAncestor_def, ← huniq, Walk.support_cons, hq₀, List.mem_cons] at hanc
            rcases hanc with hEq | hmem
            · exact (hch.ne_root hEq).elim
            · obtain ⟨q, _, hqz⟩ := List.mem_map.mp hmem
              exact congrArg (fun x : U ↦ x.1) hqz ▸ q.2
          have hceq : c = cy := by
            have h1 : (pickRoot c).1 ∈ Uc c := ⟨(pickRoot c).2, (hpick_spec c).1⟩
            have h2 : (pickRoot c).1 ∈ Uc cy := hzc ▸ hz_in_cy
            exact ((ConnectedComponent.mem_supp_iff c _).mp h1.2).symm.trans
              ((ConnectedComponent.mem_supp_iff cy _).mp h2.2)
          rw [hceq]; exact (ConnectedComponent.mem_supp_iff cy _).mpr rfl
        exact (hpick_spec c).2.2 ⟨y.1, hyU'⟩ hy_in_c hxy (hzc ▸ hlt)
      · have hxU' : x.1 ∈ U' := ⟨x.2, fun h ↦ hxu (Subtype.ext h)⟩
        let c := H'.connectedComponentMk ⟨x.1, hxU'⟩
        have hxUc : x.1 ∈ Uc c := ⟨hxU', (ConnectedComponent.mem_supp_iff c _).mpr rfl⟩
        have hz_ne_u : z ≠ u := hch.ne_root
        have hzU' : z.1 ∈ U' := ⟨z.2, fun h ↦ hz_ne_u (Subtype.ext h)⟩
        have hzUc : z.1 ∈ Uc c := ⟨hzU', by
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.eq.mpr (show H'.Adj ⟨z.1, hzU'⟩ ⟨x.1, hxU'⟩ from
            (hT_le hch.adj).symm).reachable⟩
        have hy_ne_u : y ≠ u := fun h ↦ hch.ne_root (hT.isAncestor_root_iff.mp (h ▸ hanc))
        have hyU' : y.1 ∈ U' := ⟨y.2, fun h ↦ hy_ne_u (Subtype.ext h)⟩
        have hyUc : y.1 ∈ Uc c := ⟨hyU', by
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.eq.mpr (show H'.Adj ⟨y.1, hyU'⟩ ⟨x.1, hxU'⟩ from
            hxy.symm).reachable⟩
        have hxz_Tc : (Tc c).Adj ⟨x.1, hxUc⟩ ⟨z.1, hzUc⟩ := by
          rcases hch.adj with ⟨c', ⟨h1, _⟩ | ⟨h2, _⟩⟩ | ⟨c', hx', hz', hadj'⟩
          · exact (hxu h1).elim
          · exact (hz_ne_u h2).elim
          · have hceq : c' = c := ((ConnectedComponent.mem_supp_iff c' _).mp hx'.2).symm.trans
              ((ConnectedComponent.mem_supp_iff c _).mp hxUc.2)
            subst hceq; exact hadj'
        have hch_c : (hTrc c).isTree.IsChild _ ⟨x.1, hxUc⟩ ⟨z.1, hzUc⟩ :=
          ⟨hxz_Tc, (hT_anc_Uc c ⟨x.1, hxUc⟩ ⟨z.1, hzUc⟩).mp hch.isAncestor⟩
        exact hdfs_c c ⟨x.1, hxUc⟩ ⟨y.1, hyUc⟩ ⟨z.1, hzUc⟩ hch_c hxy hlt
          ((hT_anc_Uc c ⟨z.1, hzUc⟩ ⟨y.1, hyUc⟩).mp hanc)
  -- Instantiate on `U = Set.univ` via the equivalence `V ≃ (Set.univ : Set V)`.
  have hconn_univ : (H.induce (Set.univ : Set V)).Connected :=
    @Connected.mk _ (H.induce (Set.univ : Set V)) (fun a b ↦ by
      obtain ⟨p⟩ := hH a.1 b.1
      have hlift : ∀ {x y : V}, H.Walk x y →
          (H.induce (Set.univ : Set V)).Reachable ⟨x, trivial⟩ ⟨y, trivial⟩ := by
        intro x y w
        induction w with
        | nil => exact Reachable.refl _
        | @cons x y z hxy _ ihw =>
          exact (show (H.induce Set.univ).Adj ⟨x, trivial⟩ ⟨y, trivial⟩
            from hxy).reachable.trans ihw
      exact hlift p) ⟨⟨r, trivial⟩⟩
  obtain ⟨TU, hTrU, hdfsU⟩ := hstep _ Set.univ hconn_univ ⟨r, trivial⟩ rfl
  let e : (Set.univ : Set V) ≃ V := Equiv.Set.univ V
  let T : SimpleGraph V := TU.map e.toEmbedding
  let iso : TU ≃g T := Iso.map e TU
  have hT : T.IsTree := by
    refine ⟨?_, ?_⟩
    · exact @Connected.mk _ T (fun a b ↦ by
        obtain ⟨p⟩ := hTrU.isTree.connected ⟨a, trivial⟩ ⟨b, trivial⟩
        exact ⟨p.map iso.toHom⟩) ⟨r⟩
    · intro v c hc
      have hc' : (c.map iso.symm.toHom).IsCycle := hc.map iso.symm.injective
      exact hTrU.isTree.isAcyclic (c.map iso.symm.toHom) hc'
  have hT_le : T ≤ H := by
    intro a b hab
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := hab
    exact hTrU.le hxy
  have hanc_iff : ∀ a b : V, hT.IsAncestor r a b ↔
      hTrU.isTree.IsAncestor ⟨r, trivial⟩ ⟨a, trivial⟩ ⟨b, trivial⟩ := by
    intro a b
    have hp : ((hTrU.isTree.uniquePath ⟨r, trivial⟩ ⟨b, trivial⟩).map iso.toHom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact (hTrU.isTree.uniquePath_isPath _ _).support_nodup.map iso.injective
    have huniq : (hTrU.isTree.uniquePath ⟨r, Set.mem_univ r⟩ ⟨b, Set.mem_univ b⟩).map iso.toHom =
        hT.uniquePath r b := hT.uniquePath_eq_of_isPath hp
    have hsup : (hT.uniquePath r b).support =
        (hTrU.isTree.uniquePath ⟨r, Set.mem_univ r⟩ ⟨b, Set.mem_univ b⟩).support.map iso.toHom :=
      huniq ▸ Walk.support_map iso.toHom _
    rw [hT.isAncestor_def, hTrU.isTree.isAncestor_def, hsup, List.mem_map]
    constructor
    · rintro ⟨x, hx, hxa⟩
      have : x = ⟨a, trivial⟩ := Subtype.ext hxa
      rwa [← this]
    · intro ha; exact ⟨⟨a, trivial⟩, ha, rfl⟩
  have hTr : IsTremauxTree H r T :=
    (isTremauxTree_iff (G := H)).mpr ⟨hT_le, hT, fun a b hab ↦ by
      rcases hTrU.ancestor_or_ancestor (show (H.induce Set.univ).Adj ⟨a, trivial⟩ ⟨b, trivial⟩
        from hab) with h1 | h2
      · exact Or.inl ((hanc_iff a b).mpr h1)
      · exact Or.inr ((hanc_iff b a).mpr h2)⟩
  refine ⟨T, hTr, fun u v w hch huv hlt hanc ↦ ?_⟩
  have hadjU : TU.Adj ⟨u, trivial⟩ ⟨w, trivial⟩ := by
    obtain ⟨_, x, y, hxy, hx, hy⟩ := hch.adj
    have hx' : x = ⟨u, trivial⟩ := Subtype.ext hx
    have hy' : y = ⟨w, trivial⟩ := Subtype.ext hy
    rwa [← hx', ← hy']
  exact hdfsU ⟨u, trivial⟩ ⟨v, trivial⟩ ⟨w, trivial⟩
    ⟨hadjU, (hanc_iff u w).mp hch.isAncestor⟩ huv hlt ((hanc_iff w v).mp hanc)

end LRCILPProofs

end Papers.arxiv_1804_07143

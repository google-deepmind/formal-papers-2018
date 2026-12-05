module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Bortolussi, Zeger Hoogeboom,
   Frank W. Takes, "Computing Minimum Weight Cycles to Leverage Mispricings in Cryptocurrency
   Market Networks", arXiv:1807.05715, https://arxiv.org/abs/1807.05715. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.Walk
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Max

/-!
# Cryptocurrency Market Networks and Weight Transformations

Core definitions for the Lean 4 formalization of Bortolussi, Hoogeboom, and Takes,
*Computing Minimum Weight Cycles to Leverage Mispricings in Cryptocurrency Market Networks*
(`arXiv:1807.05715`).

## Main definitions

- `Papers.arxiv_1807_05715.MarketNetwork`: a weighted simple (loopless) directed graph
  modeling currency–market pairs and strictly positive exchange rates (`main.tex:121-132`).
- `Papers.arxiv_1807_05715.IsValidWalk` and `Papers.arxiv_1807_05715.IsCycle`: directed
  walks and nonempty cycles `(v₁, …, v_ℓ)` (`main.tex:126`), aligned with
  `Cslib.Algorithms.ShortestPaths.walkWeight`.
- `Papers.arxiv_1807_05715.cycleProduct`, `Papers.arxiv_1807_05715.cycleWeight`, and
  `Papers.arxiv_1807_05715.IsProfitableCycle`: multiplicative cycle return `p(C)`, additive
  cycle weight `w(C)`, and arbitrage profitability `p(C) > 1` (`main.tex:127, 139`).
- `Papers.arxiv_1807_05715.literalReverseRate` and
  `Papers.arxiv_1807_05715.repairedReverseRate`: literal (`1 / (w * ε)`) and repaired
  (`ε / w`) bidirected spread exchange rates (`main.tex:131-132`).
- `Papers.arxiv_1807_05715.weightStep1`, `weightStep2`, `weightStep3`, `weightStep4`, and
  `minInvWeight`: the four-step weight transformation from exchange rates to nonnegative
  integer weights (`main.tex:250-260`).
- `Papers.arxiv_1807_05715.toTropicalMatrix`: conversion of a weighted `MarketNetwork` into a
  `MinTropical (WithTop R)` matrix bridging directly to `Cslib.Algorithms.ShortestPaths`.
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical

namespace Papers.arxiv_1807_05715

universe u

/-- A weighted simple (loopless) directed graph modeling a cryptocurrency market network
(`main.tex:121-132`). Nodes represent `(currency, market)` pairs, directed edges represent
available conversions, and `rate u v > 0` is the amount of currency `v` obtained per unit of
currency `u`. -/
@[ext]
structure MarketNetwork (V : Type u) where
  /-- The underlying directed graph of available currency conversions. -/
  graph : Digraph V
  /-- The network is simple and contains no self-loops (`main.tex:123-124`). -/
  loopless : ∀ v : V, ¬ graph.Adj v v
  /-- The exchange rate `rate u v` along an edge `(u, v)`. -/
  rate : V → V → ℝ
  /-- Every directed edge carries a strictly positive exchange rate. -/
  rate_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < rate u v

/-- A network has at least one directed edge. -/
def MarketNetwork.HasEdge {V : Type u} (G : MarketNetwork V) : Prop :=
  ∃ u v : V, G.graph.Adj u v

theorem MarketNetwork.hasEdge_iff {V : Type u} (G : MarketNetwork V) :
    G.HasEdge ↔ ∃ u v : V, G.graph.Adj u v := by
  rfl

section WalksAndCycles

variable {V : Type u}

/-- `IsValidWalk G s l` states that starting at `s` and following the vertex list `l` traverses
only directed edges of `G`. -/
def IsValidWalk (G : MarketNetwork V) : V → List V → Prop
  | _, [] => True
  | s, v :: l => G.graph.Adj s v ∧ IsValidWalk G v l

@[simp]
theorem isValidWalk_nil (G : MarketNetwork V) (s : V) : IsValidWalk G s [] ↔ True := by
  rfl

@[simp]
theorem isValidWalk_cons (G : MarketNetwork V) (s v : V) (l : List V) :
    IsValidWalk G s (v :: l) ↔ G.graph.Adj s v ∧ IsValidWalk G v l := by
  rfl

/-- Concatenation of valid walks is valid. -/
theorem isValidWalk_append {G : MarketNetwork V} {s : V} {l₁ l₂ : List V} :
    IsValidWalk G s (l₁ ++ l₂) ↔
      IsValidWalk G s l₁ ∧ IsValidWalk G (l₁.getLastD s) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons v l ih =>
    simp only [List.cons_append, isValidWalk_cons, List.getLastD_cons, ih, and_assoc]

/-- A cycle in `G` (`main.tex:126`): a nonempty directed closed walk starting and ending at `v`.
Representing `(v₁, …, v_ℓ)` by start vertex `v₁` and list `[v₂, …, v_ℓ, v₁]` aligns directly
with `Cslib.Algorithms.ShortestPaths.walkWeight`. -/
def IsCycle (G : MarketNetwork V) (v : V) (l : List V) : Prop :=
  l ≠ [] ∧ l.getLastD v = v ∧ IsValidWalk G v l

/-- Characterization of `IsCycle`. -/
theorem isCycle_iff (G : MarketNetwork V) (v : V) (l : List V) :
    IsCycle G v l ↔ l ≠ [] ∧ l.getLastD v = v ∧ IsValidWalk G v l := by
  rfl

/-- Every cycle in a loopless market network has length at least `2`. -/
theorem IsCycle.two_le_length {G : MarketNetwork V} {v : V} {l : List V} (h : IsCycle G v l) :
    2 ≤ l.length := by
  rcases h with ⟨hne, hlast, hwalk⟩
  rcases l with _ | ⟨u, rest⟩
  · exact absurd rfl hne
  · rcases rest with _ | ⟨w, tail⟩
    · simp only [List.getLastD_cons, List.getLastD_nil] at hlast
      subst hlast
      exact absurd hwalk.1 (G.loopless u)
    · simp

/-- The multiplicative product `p(C)` of exchange rates along a walk (`main.tex:127`). -/
def cycleProduct (G : MarketNetwork V) : V → List V → ℝ
  | _, [] => 1
  | s, v :: l => G.rate s v * cycleProduct G v l

@[simp]
theorem cycleProduct_nil (G : MarketNetwork V) (s : V) : cycleProduct G s [] = 1 := by
  rfl

@[simp]
theorem cycleProduct_cons (G : MarketNetwork V) (s v : V) (l : List V) :
    cycleProduct G s (v :: l) = G.rate s v * cycleProduct G v l := by
  rfl

/-- Multiplicativity of `cycleProduct` under walk concatenation. -/
theorem cycleProduct_append (G : MarketNetwork V) (s : V) (l₁ l₂ : List V) :
    cycleProduct G s (l₁ ++ l₂) =
      cycleProduct G s l₁ * cycleProduct G (l₁.getLastD s) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons v l ih =>
    simp only [List.cons_append, cycleProduct_cons, List.getLastD_cons, ih, mul_assoc]

/-- The exchange-rate product of any valid walk is strictly positive. -/
theorem cycleProduct_pos {G : MarketNetwork V} {s : V} {l : List V}
    (h : IsValidWalk G s l) : 0 < cycleProduct G s l := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    rw [cycleProduct_cons]
    exact mul_pos (G.rate_pos h.1) (ih h.2)

/-- The additive weight `w(C)` of a walk under an arbitrary edge-weight function `w`
(`main.tex:127`). -/
def cycleWeight {R : Type*} [Add R] [Zero R] (w : V → V → R) : V → List V → R
  | _, [] => 0
  | s, v :: l => w s v + cycleWeight w v l

@[simp]
theorem cycleWeight_nil {R : Type*} [Add R] [Zero R] (w : V → V → R) (s : V) :
    cycleWeight w s [] = 0 := by
  rfl

@[simp]
theorem cycleWeight_cons {R : Type*} [Add R] [Zero R] (w : V → V → R) (s v : V) (l : List V) :
    cycleWeight w s (v :: l) = w s v + cycleWeight w v l := by
  rfl

/-- Additivity of `cycleWeight` under walk concatenation. -/
theorem cycleWeight_append {R : Type*} [AddMonoid R] (w : V → V → R) (s : V) (l₁ l₂ : List V) :
    cycleWeight w s (l₁ ++ l₂) =
      cycleWeight w s l₁ + cycleWeight w (l₁.getLastD s) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons v l ih =>
    simp only [List.cons_append, cycleWeight_cons, List.getLastD_cons, ih, add_assoc]

/-- A cycle is profitable (represents an arbitrage opportunity) when `p(C) > 1`
(`main.tex:89, 139, 366`). -/
def IsProfitableCycle (G : MarketNetwork V) (v : V) (l : List V) : Prop :=
  IsCycle G v l ∧ 1 < cycleProduct G v l

/-- Characterization of `IsProfitableCycle`. -/
theorem isProfitableCycle_iff (G : MarketNetwork V) (v : V) (l : List V) :
    IsProfitableCycle G v l ↔ IsCycle G v l ∧ 1 < cycleProduct G v l := by
  rfl

end WalksAndCycles

section SpreadAndWeightTransform

variable {V : Type u}

/-- The literal reverse-edge formula `1 / (w * ε)` stated in `main.tex:131`. -/
noncomputable def literalReverseRate (w ε : ℝ) : ℝ :=
  1 / (w * ε)

/-- The repaired reverse-edge formula `ε / w` ensuring `w * (ε / w) = ε < 1` for `0 < ε < 1`
(`main.tex:131-132`). -/
noncomputable def repairedReverseRate (w ε : ℝ) : ℝ :=
  ε / w

/-- Step 1 of the weight transformation (`main.tex:251`): `w_e^I = 1 / w_e`. -/
noncomputable def weightStep1 (G : MarketNetwork V) (u v : V) : ℝ :=
  1 / G.rate u v

/-- Step 2 of the weight transformation (`main.tex:252`): `w_e^II = k * w_e^I`, where
`k = 1 / min_w` shifts all edge weights to `[1, ∞)`. -/
noncomputable def weightStep2 (G : MarketNetwork V) (k : ℝ) (u v : V) : ℝ :=
  k * weightStep1 G u v

/-- Step 3 of the weight transformation (`main.tex:254`): `w_e^III = log (w_e^II)`. -/
noncomputable def weightStep3 (G : MarketNetwork V) (k : ℝ) (u v : V) : ℝ :=
  Real.log (weightStep2 G k u v)

/-- Step 4 of the weight transformation (`main.tex:255-256`):
`w_e^IV = ⌈c * w_e^III⌉ ∈ ℕ` for a positive weight multiplier `c`. -/
noncomputable def weightStep4 (G : MarketNetwork V) (k c : ℝ) (u v : V) : ℕ :=
  Nat.ceil (c * weightStep3 G k u v)

theorem literalReverseRate_eq (w ε : ℝ) : literalReverseRate w ε = 1 / (w * ε) := by
  rfl

theorem repairedReverseRate_eq (w ε : ℝ) : repairedReverseRate w ε = ε / w := by
  rfl

theorem weightStep1_eq (G : MarketNetwork V) (u v : V) : weightStep1 G u v = 1 / G.rate u v := by
  rfl

theorem weightStep2_eq (G : MarketNetwork V) (k : ℝ) (u v : V) :
    weightStep2 G k u v = k * weightStep1 G u v := by
  rfl

theorem weightStep3_eq (G : MarketNetwork V) (k : ℝ) (u v : V) :
    weightStep3 G k u v = Real.log (weightStep2 G k u v) := by
  rfl

theorem weightStep4_eq (G : MarketNetwork V) (k c : ℝ) (u v : V) :
    weightStep4 G k c u v = Nat.ceil (c * weightStep3 G k u v) := by
  rfl

/-- The finite set of directed edges of a finite decidable `MarketNetwork`. -/
def edgeFinset [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj] :
    Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.graph.Adj e.1 e.2

theorem mem_edgeFinset [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    {e : V × V} : e ∈ edgeFinset G ↔ G.graph.Adj e.1 e.2 := by
  simp [edgeFinset]

theorem edgeFinset_nonempty_iff [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj] :
    (edgeFinset G).Nonempty ↔ G.HasEdge := by
  simp [edgeFinset, MarketNetwork.HasEdge, Finset.Nonempty]

/-- The canonical minimum Step-1 edge weight `min_w = min_{e ∈ E} w_e^I` on a finite network
with at least one edge (`main.tex:252`). -/
noncomputable def minInvWeight [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) : ℝ :=
  ((edgeFinset G).image fun e ↦ weightStep1 G e.1 e.2).min'
    (((edgeFinset_nonempty_iff G).2 hE).image _)

/-- The canonical Step-2 scaling factor `k = 1 / min_w` (`main.tex:252`). -/
noncomputable def canonicalScale [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) : ℝ :=
  1 / minInvWeight G hE

theorem canonicalScale_eq [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) : canonicalScale G hE = 1 / minInvWeight G hE := by
  rfl

theorem minInvWeight_le [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) {u v : V} (huv : G.graph.Adj u v) :
    minInvWeight G hE ≤ weightStep1 G u v := by
  apply Finset.min'_le
  exact Finset.mem_image.2 ⟨(u, v), (mem_edgeFinset G).2 huv, rfl⟩

theorem minInvWeight_pos [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) : 0 < minInvWeight G hE := by
  have hmem := Finset.min'_mem ((edgeFinset G).image fun e ↦ weightStep1 G e.1 e.2)
    (((edgeFinset_nonempty_iff G).2 hE).image _)
  rcases Finset.mem_image.1 hmem with ⟨⟨u, v⟩, huv, heq⟩
  rw [minInvWeight, ← heq, weightStep1]
  exact one_div_pos.2 (G.rate_pos ((mem_edgeFinset G).1 huv))

theorem canonicalScale_pos [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) : 0 < canonicalScale G hE :=
  one_div_pos.2 (minInvWeight_pos G hE)

theorem exists_edge_weightStep1_eq_minInvWeight [Fintype V] (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (hE : G.HasEdge) :
    ∃ u v : V, G.graph.Adj u v ∧ weightStep1 G u v = minInvWeight G hE := by
  have hmem := Finset.min'_mem ((edgeFinset G).image fun e ↦ weightStep1 G e.1 e.2)
    (((edgeFinset_nonempty_iff G).2 hE).image _)
  rcases Finset.mem_image.1 hmem with ⟨⟨u, v⟩, huv, heq⟩
  exact ⟨u, v, (mem_edgeFinset G).1 huv, heq⟩

end SpreadAndWeightTransform

section TropicalBridge

variable {V : Type u}

/-- Convert a `MarketNetwork` with edge weights `w : V → V → R` into its canonical
`MinTropical (WithTop R)` adjacency matrix (`0 = ⊤` for non-edges), bridging directly to
`Cslib.Algorithms.ShortestPaths`. -/
def toTropicalMatrix {R : Type*} (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (w : V → V → R) : Matrix V V (MinTropical (WithTop R)) :=
  fun u v ↦ if G.graph.Adj u v then trop (w u v : WithTop R) else 0

theorem toTropicalMatrix_apply_of_adj {R : Type*} (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (w : V → V → R) {u v : V} (h : G.graph.Adj u v) :
    toTropicalMatrix G w u v = trop (w u v : WithTop R) := by
  simp [toTropicalMatrix, h]

theorem toTropicalMatrix_apply_of_not_adj {R : Type*} (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (w : V → V → R) {u v : V} (h : ¬ G.graph.Adj u v) :
    toTropicalMatrix G w u v = 0 := by
  simp [toTropicalMatrix, h]

/-- Since `MarketNetwork` is loopless, the diagonal of `toTropicalMatrix G w` is `∞`
(tropical `0`), matching the baseline initialization in `main.tex:150`. -/
theorem toTropicalMatrix_diag {R : Type*} (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (w : V → V → R) (v : V) :
    toTropicalMatrix G w v v = 0 :=
  toTropicalMatrix_apply_of_not_adj G w (G.loopless v)

/-- On any valid walk, `Cslib.Algorithms.ShortestPaths.walkWeight` on `toTropicalMatrix G w`
equals `trop (cycleWeight w s l)`. -/
theorem walkWeight_toTropicalMatrix_of_isValidWalk {R : Type*}
    [Add R] [Zero R] (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (w : V → V → R) {s : V} {l : List V} (h : IsValidWalk G s l) :
    walkWeight (toTropicalMatrix G w) s l = trop ((cycleWeight w s l : R) : WithTop R) := by
  induction l generalizing s with
  | nil =>
    change (1 : MinTropical (WithTop R)) = trop ((0 : R) : WithTop R)
    rfl
  | cons v l ih =>
    rw [walkWeight_cons, toTropicalMatrix_apply_of_adj G w h.1, ih h.2, cycleWeight_cons]
    rfl

/-- A walk has finite `walkWeight` in `toTropicalMatrix G w` if and only if it is a valid
directed walk in `G`. -/
theorem walkWeight_toTropicalMatrix_ne_zero_iff {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (w : V → V → R) (s : V) (l : List V) :
    walkWeight (toTropicalMatrix G w) s l ≠ 0 ↔ IsValidWalk G s l := by
  induction l generalizing s with
  | nil =>
    simp only [walkWeight_nil, isValidWalk_nil, iff_true]
    intro h
    have := congrArg untrop h
    exact WithTop.coe_ne_top this
  | cons v l ih =>
    rw [walkWeight_cons, isValidWalk_cons]
    by_cases hadj : G.graph.Adj s v
    · rw [toTropicalMatrix_apply_of_adj G w hadj]
      simp only [hadj, true_and, ← ih v]
      constructor
      · intro hne h0
        exact hne (by rw [h0, mul_zero])
      · intro hne h0
        have h' : (w s v : WithTop R) + untrop (walkWeight (toTropicalMatrix G w) v l) = ⊤ := by
          have := congrArg untrop h0
          simpa only [untrop_mul, untrop_trop, untrop_zero] using this
        rcases WithTop.add_eq_top.1 h' with h1 | h2
        · exact WithTop.coe_ne_top h1
        · exact hne (untrop_injective (by simpa only [untrop_zero] using h2))
    · rw [toTropicalMatrix_apply_of_not_adj G w hadj, zero_mul]
      simp [hadj]

/-- Nonnegative edge weights induce a `NoNegCycle` tropical weight matrix. -/
theorem noNegCycle_toTropicalMatrix {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] (G : MarketNetwork V) [DecidableRel G.graph.Adj] (w : V → V → R)
    (hw : ∀ ⦃u v : V⦄, G.graph.Adj u v → (0 : R) ≤ w u v) :
    NoNegCycle (toTropicalMatrix G w) := by
  intro i l _
  by_cases hval : IsValidWalk G i l
  · rw [walkWeight_toTropicalMatrix_of_isValidWalk G w hval]
    have hnonneg : (0 : R) ≤ cycleWeight w i l := by
      clear ‹l.getLastD i = i›
      induction l generalizing i with
      | nil => exact le_rfl
      | cons v l ih =>
        rw [cycleWeight_cons]
        exact add_nonneg (hw hval.1) (ih v hval.2)
    rw [← untrop_le_iff]
    exact WithTop.coe_le_coe.2 hnonneg
  · have h0 : walkWeight (toTropicalMatrix G w) i l = 0 :=
      not_not.1 (mt (walkWeight_toTropicalMatrix_ne_zero_iff G w i l).1 hval)
    rw [h0]
    exact le_zero _

end TropicalBridge

end Papers.arxiv_1807_05715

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

public import Papers.arxiv_1807_05715.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread Factors and the Four-Step Edge Weight Transformation

Formalizes the bidirected spread-factor model (Section 2, `main.tex:129-145`) and the
four-step edge weight transformation from exchange-rate maximization to nonnegative integer
weight minimization (Section 5.1, `main.tex:240-260`), together with formal analyses of three
statement discrepancies in `arXiv:1807.05715`:

1. **Spread-factor sign (`main.tex:131-132`)**: the literal formula `w(v, u) = 1 / (w(u, v) * ε)`
   with `0 < ε < 1` gives `w(u, v) * w(v, u) = 1 / ε > 1` (making every 2-cycle profitable),
   whereas the repaired formula `w(v, u) = ε / w(u, v)` gives `w(u, v) * w(v, u) = ε < 1`.
2. **Cross-length shift bias (`main.tex:252-254, 477`)**: Step 3 satisfies the exact identity
   `w^III(C) = |C| * log k - log p(C)`. Thus minimizing `w^III` is strictly equivalent to
   maximizing `p(C)` on cycles of equal length (or when `k = 1`), but for `k > 1` a shorter
   losing cycle can have strictly smaller `w^III` and `w^IV` weight than a longer profitable
   cycle, refuting the claim at `main.tex:477`.
3. **Ceiling rounding (`main.tex:255-260, 457`)**: Step 4 satisfies the sharp additive error
   bound `c * w^III(C) ≤ w^IV(C) < c * w^III(C) + |C|`, so sufficiently large `c` preserves
   same-length cycle ordering; however, mere injectivity of `e ↦ w_e^IV` (100% unique weights)
   does not suffice to preserve sum ordering even on equal-length cycles.

## Main results

- `Papers.arxiv_1807_05715.literal_spread_two_cycle_profitable` and
  `Papers.arxiv_1807_05715.repaired_spread_two_cycle_unprofitable`
- `Papers.arxiv_1807_05715.cycleWeight_step3_eq`
- `Papers.arxiv_1807_05715.cycleWeight_step3_le_iff_of_same_length`
- `Papers.arxiv_1807_05715.cycleWeight_step3_cross_length_counterexample`
- `Papers.arxiv_1807_05715.cycleWeight_step4_lower_bound` and
  `Papers.arxiv_1807_05715.cycleWeight_step4_upper_bound`
- `Papers.arxiv_1807_05715.cycleWeight_step4_preserves_strict_order_of_large_multiplier`
- `Papers.arxiv_1807_05715.weightStep4_injectivity_not_sufficient_counterexample`
-/

public section

open Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_1807_05715

universe u

/-! ### Bidirected Spread Factor (`main.tex:129-132`) -/

section SpreadFactor

/-- The literal formula `w(v, u) = 1 / (w(u, v) * ε)` (`main.tex:131`) yields a 2-cycle product
of `1 / ε`. -/
theorem literal_spread_two_cycle_product {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    w * literalReverseRate w ε = 1 / ε := by
  rw [literalReverseRate_eq]
  field_simp [hw.ne', hε.ne']

/-- Counterexample to the literal spread-factor claim (`main.tex:131-132`): whenever `w > 0` and
`0 < ε < 1`, setting `w(v, u) = 1 / (w(u, v) * ε)` makes the 2-cycle product `1 / ε > 1`, so
going back and forth always yields a profit. -/
theorem literal_spread_two_cycle_profitable {w ε : ℝ} (hw : 0 < w) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < w * literalReverseRate w ε := by
  rw [literal_spread_two_cycle_product hw hε0]
  exact (one_lt_div hε0).2 hε1

/-- Concrete 2-node market network witnessing `literal_spread_two_cycle_profitable` for
`ε = 99999 / 100000 ∈ [0.99999, 0.999999]` (`main.tex:131-132, 387`). -/
theorem literal_spread_network_counterexample :
    ∃ (G : MarketNetwork (Fin 2)),
      (∀ u v : Fin 2, G.graph.Adj u v ↔ u ≠ v) ∧
      G.rate 0 1 = 11000 ∧
      G.rate 1 0 = literalReverseRate (G.rate 0 1) (99999 / 100000) ∧
      IsProfitableCycle G 0 [1, 0] := by
  let ε : ℝ := 99999 / 100000
  let G : MarketNetwork (Fin 2) :=
    { graph := ⟨fun u v ↦ u ≠ v⟩
      loopless := fun v hv ↦ hv rfl
      rate := fun u v ↦ if u = 0 ∧ v = 1 then 11000 else literalReverseRate 11000 ε
      rate_pos := by
        intro u v _
        split_ifs
        · positivity
        · rw [literalReverseRate_eq]
          positivity }
  refine ⟨G, fun u v ↦ Iff.rfl, by simp [G], by simp [G, ε], ?_⟩
  rw [isProfitableCycle_iff, isCycle_iff]
  refine ⟨⟨by simp, rfl, ?_⟩, ?_⟩
  · simp [G]
  · simp only [cycleProduct_cons, cycleProduct_nil, mul_one]
    have h01 : G.rate 0 1 = 11000 := by simp [G]
    have h10 : G.rate 1 0 = literalReverseRate 11000 ε := by simp [G]
    rw [h01, h10]
    exact literal_spread_two_cycle_profitable (by norm_num) (by norm_num [ε]) (by norm_num [ε])

/-- Under the repaired reverse-edge formula `w(v, u) = ε / w(u, v)`, the 2-cycle product equals
`ε`. -/
theorem repaired_spread_two_cycle_product {w ε : ℝ} (hw : 0 < w) :
    w * repairedReverseRate w ε = ε := by
  rw [repairedReverseRate_eq]
  field_simp [hw.ne']

/-- Sharp repair for `main.tex:131-132`: with `w(v, u) = ε / w(u, v)` and `0 < ε < 1`, going
back and forth between any two nodes yields product `ε < 1`, hence never a profit. -/
theorem repaired_spread_two_cycle_unprofitable {V : Type u} (G : MarketNetwork V) {ε : ℝ}
    (hε : ε < 1) {u v : V} (huv : G.graph.Adj u v)
    (hrev : G.rate v u = repairedReverseRate (G.rate u v) ε) :
    ¬ IsProfitableCycle G u [v, u] := by
  rw [isProfitableCycle_iff]
  rintro ⟨_, hprof⟩
  simp only [cycleProduct_cons, cycleProduct_nil, mul_one] at hprof
  rw [hrev, repaired_spread_two_cycle_product (G.rate_pos huv)] at hprof
  linarith

end SpreadFactor

/-! ### Step 1: Reciprocal Weights (`main.tex:251`) -/

section Step1

variable {V : Type u}

/-- The product of Step-1 reciprocal weights `w_e^I = 1 / w_e` along a walk (`main.tex:251`). -/
noncomputable def invWalkProduct (G : MarketNetwork V) : V → List V → ℝ
  | _, [] => 1
  | s, v :: l => weightStep1 G s v * invWalkProduct G v l

@[simp]
theorem invWalkProduct_nil (G : MarketNetwork V) (s : V) : invWalkProduct G s [] = 1 := by
  rfl

@[simp]
theorem invWalkProduct_cons (G : MarketNetwork V) (s v : V) (l : List V) :
    invWalkProduct G s (v :: l) = weightStep1 G s v * invWalkProduct G v l := by
  rfl

/-- Multiplying Step-1 reciprocal weights along any valid walk yields `1 / p(C)`. -/
theorem invWalkProduct_eq_inv_cycleProduct (G : MarketNetwork V) {s : V} {l : List V}
    (h : IsValidWalk G s l) : invWalkProduct G s l = 1 / cycleProduct G s l := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    rcases (isValidWalk_cons G s v l).1 h with ⟨hadj, hrest⟩
    rw [invWalkProduct_cons, weightStep1_eq, ih hrest, cycleProduct_cons]
    have hpos1 : 0 < G.rate s v := G.rate_pos hadj
    have hpos2 : 0 < cycleProduct G v l := cycleProduct_pos hrest
    field_simp [hpos1.ne', hpos2.ne']

/-- Step 1 turns profitability `p(C) > 1` into `p^I(C) < 1`. -/
theorem invWalkProduct_lt_one_iff (G : MarketNetwork V) {s : V} {l : List V}
    (h : IsValidWalk G s l) : invWalkProduct G s l < 1 ↔ 1 < cycleProduct G s l := by
  rw [invWalkProduct_eq_inv_cycleProduct G h, div_lt_one (cycleProduct_pos h)]

/-- Step 1 reverses the order of cycle products, turning maximization into minimization
(`main.tex:251`). -/
theorem invWalkProduct_le_iff (G : MarketNetwork V) {s₁ s₂ : V} {l₁ l₂ : List V}
    (h₁ : IsValidWalk G s₁ l₁) (h₂ : IsValidWalk G s₂ l₂) :
    invWalkProduct G s₁ l₁ ≤ invWalkProduct G s₂ l₂ ↔
      cycleProduct G s₂ l₂ ≤ cycleProduct G s₁ l₁ := by
  rw [invWalkProduct_eq_inv_cycleProduct G h₁, invWalkProduct_eq_inv_cycleProduct G h₂,
    one_div_le_one_div (cycleProduct_pos h₁) (cycleProduct_pos h₂)]

end Step1

/-! ### Step 2 & Step 3: Shifting to `[1, ∞)` and Taking Logarithms (`main.tex:252-254`) -/

section Step2And3

variable {V : Type u}

/-- Step 2 ensures `w_e^II ≥ 1` whenever `k = 1 / minW` for a positive lower bound `minW` on
Step-1 weights (`main.tex:252-253`). -/
theorem one_le_weightStep2 (G : MarketNetwork V) {minW : ℝ} (hmin : 0 < minW) {u v : V}
    (hle : minW ≤ weightStep1 G u v) : 1 ≤ weightStep2 G (1 / minW) u v := by
  rw [weightStep2_eq, one_div_mul_eq_div]
  exact (one_le_div hmin).2 hle

/-- On any finite market network with at least one edge, the canonical Step-2 scale makes
`w_e^II ≥ 1` on every edge (`main.tex:252-253`). -/
theorem one_le_weightStep2_canonical [Fintype V] (G : MarketNetwork V) [DecidableRel G.graph.Adj]
    (hE : G.HasEdge) {u v : V} (huv : G.graph.Adj u v) :
    1 ≤ weightStep2 G (canonicalScale G hE) u v := by
  rw [canonicalScale_eq]
  exact one_le_weightStep2 G (minInvWeight_pos G hE) (minInvWeight_le G hE huv)

/-- The canonical Step-2 scale achieves `w_e^II = 1` (hence `w_e^III = 0` and `w_e^IV = 0`) on
every edge maximizing the original exchange rate. -/
theorem exists_edge_weightStep2_canonical_eq_one [Fintype V] (G : MarketNetwork V)
    [DecidableRel G.graph.Adj] (hE : G.HasEdge) :
    ∃ u v : V, G.graph.Adj u v ∧
      weightStep2 G (canonicalScale G hE) u v = 1 ∧
      weightStep3 G (canonicalScale G hE) u v = 0 ∧
      ∀ c : ℝ, weightStep4 G (canonicalScale G hE) c u v = 0 := by
  obtain ⟨u, v, huv, heq⟩ := exists_edge_weightStep1_eq_minInvWeight G hE
  have hpos := minInvWeight_pos G hE
  have h2 : weightStep2 G (canonicalScale G hE) u v = 1 := by
    rw [weightStep2_eq, canonicalScale_eq, heq]
    field_simp [hpos.ne']
  have h3 : weightStep3 G (canonicalScale G hE) u v = 0 := by
    rw [weightStep3_eq, h2, Real.log_one]
  refine ⟨u, v, huv, h2, h3, fun c ↦ ?_⟩
  rw [weightStep4_eq, h3, mul_zero, Nat.ceil_zero]

/-- Step 3 weights are nonnegative whenever Step 2 weights are at least `1` (`main.tex:253-254`). -/
theorem weightStep3_nonneg (G : MarketNetwork V) {k : ℝ} {u v : V}
    (h : 1 ≤ weightStep2 G k u v) : 0 ≤ weightStep3 G k u v := by
  rw [weightStep3_eq]
  exact Real.log_nonneg h

/-- Nonnegativity of Step-3 weights guarantees `NoNegCycle` for the corresponding tropical weight
matrix, enabling all `Cslib.Algorithms.ShortestPaths` theorems. -/
theorem noNegCycle_weightStep3 (G : MarketNetwork V) [DecidableRel G.graph.Adj] {k : ℝ}
    (hk : ∀ ⦃u v : V⦄, G.graph.Adj u v → 1 ≤ weightStep2 G k u v) :
    NoNegCycle (toTropicalMatrix G (weightStep3 G k)) :=
  noNegCycle_toTropicalMatrix G (weightStep3 G k) fun _ _ huv ↦ weightStep3_nonneg G (hk huv)

/-- **Exact cycle-weight identity for Step 3 (`main.tex:251-254`).** For every positive scaling
factor `k > 0` and every valid walk `C = (s, l)`,
`w^III(C) = |C| * log k - log p(C)`. -/
theorem cycleWeight_step3_eq (G : MarketNetwork V) {k : ℝ} (hk : 0 < k) {s : V} {l : List V}
    (h : IsValidWalk G s l) :
    cycleWeight (weightStep3 G k) s l =
      (l.length : ℝ) * Real.log k - Real.log (cycleProduct G s l) := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    rcases (isValidWalk_cons G s v l).1 h with ⟨hadj, hrest⟩
    rw [cycleWeight_cons, ih hrest, cycleProduct_cons, List.length_cons]
    have hrate : 0 < G.rate s v := G.rate_pos hadj
    have hprod : 0 < cycleProduct G v l := cycleProduct_pos hrest
    have hstep : weightStep3 G k s v = Real.log k - Real.log (G.rate s v) := by
      rw [weightStep3_eq, weightStep2_eq, weightStep1_eq, mul_one_div,
        Real.log_div hk.ne' hrate.ne']
    rw [hstep, Real.log_mul hrate.ne' hprod.ne']
    push_cast
    ring

/-- Among walks (in particular cycles) of equal length, minimizing `w^III` is strictly equivalent
to maximizing `p(C)` (`main.tex:251-254`). -/
theorem cycleWeight_step3_le_iff_of_same_length (G : MarketNetwork V) {k : ℝ} (hk : 0 < k)
    {s₁ s₂ : V} {l₁ l₂ : List V} (h₁ : IsValidWalk G s₁ l₁) (h₂ : IsValidWalk G s₂ l₂)
    (hlen : l₁.length = l₂.length) :
    cycleWeight (weightStep3 G k) s₁ l₁ ≤ cycleWeight (weightStep3 G k) s₂ l₂ ↔
      cycleProduct G s₂ l₂ ≤ cycleProduct G s₁ l₁ := by
  rw [cycleWeight_step3_eq G hk h₁, cycleWeight_step3_eq G hk h₂, hlen]
  have hiff : (l₂.length : ℝ) * Real.log k - Real.log (cycleProduct G s₁ l₁) ≤
      (l₂.length : ℝ) * Real.log k - Real.log (cycleProduct G s₂ l₂) ↔
      Real.log (cycleProduct G s₂ l₂) ≤ Real.log (cycleProduct G s₁ l₁) := by
    constructor <;> intro h <;> linarith
  rw [hiff, Real.log_le_log_iff (cycleProduct_pos h₂) (cycleProduct_pos h₁)]

/-- Strict order equivalence of Step 3 on equal-length walks. -/
theorem cycleWeight_step3_lt_iff_of_same_length (G : MarketNetwork V) {k : ℝ} (hk : 0 < k)
    {s₁ s₂ : V} {l₁ l₂ : List V} (h₁ : IsValidWalk G s₁ l₁) (h₂ : IsValidWalk G s₂ l₂)
    (hlen : l₁.length = l₂.length) :
    cycleWeight (weightStep3 G k) s₁ l₁ < cycleWeight (weightStep3 G k) s₂ l₂ ↔
      cycleProduct G s₂ l₂ < cycleProduct G s₁ l₁ := by
  rw [cycleWeight_step3_eq G hk h₁, cycleWeight_step3_eq G hk h₂, hlen]
  have hiff : (l₂.length : ℝ) * Real.log k - Real.log (cycleProduct G s₁ l₁) <
      (l₂.length : ℝ) * Real.log k - Real.log (cycleProduct G s₂ l₂) ↔
      Real.log (cycleProduct G s₂ l₂) < Real.log (cycleProduct G s₁ l₁) := by
    constructor <;> intro h <;> linarith
  rw [hiff, Real.log_lt_log_iff (cycleProduct_pos h₂) (cycleProduct_pos h₁)]

/-- When `k = 1`, Step 3 satisfies `w^III(C) = - log p(C)` independently of cycle length. -/
theorem cycleWeight_step3_eq_neg_log_of_scale_one (G : MarketNetwork V) {s : V} {l : List V}
    (h : IsValidWalk G s l) :
    cycleWeight (weightStep3 G 1) s l = - Real.log (cycleProduct G s l) := by
  rw [cycleWeight_step3_eq G one_pos h, Real.log_one, mul_zero, zero_sub]

end Step2And3

/-! ### Step 4: Multiplier Scaling and Ceiling Rounding (`main.tex:255-260`) -/

section Step4

variable {V : Type u}

/-- Step 4 is order-reversing in the original exchange rates (`main.tex:256`): a larger exchange
rate maps to a smaller or equal integer weight. -/
theorem weightStep4_antitone (G : MarketNetwork V) {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.graph.Adj u₁ v₁) (h₂ : G.graph.Adj u₂ v₂)
    (hle : G.rate u₁ v₁ ≤ G.rate u₂ v₂) :
    weightStep4 G k c u₂ v₂ ≤ weightStep4 G k c u₁ v₁ := by
  rw [weightStep4_eq, weightStep4_eq]
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ hc
  rw [weightStep3_eq, weightStep3_eq]
  apply Real.log_le_log
  · rw [weightStep2_eq, weightStep1_eq]
    exact mul_pos hk (one_div_pos.2 (G.rate_pos h₂))
  · rw [weightStep2_eq, weightStep2_eq, weightStep1_eq, weightStep1_eq]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (G.rate_pos h₁) hle) hk.le

/-- Lower bound for Step-4 cycle weight (`main.tex:255-256`):
`c * w^III(C) ≤ w^IV(C)`. -/
theorem cycleWeight_step4_lower_bound (G : MarketNetwork V) {k c : ℝ} {s : V} {l : List V} :
    c * cycleWeight (weightStep3 G k) s l ≤
      ((cycleWeight (weightStep4 G k c) s l : ℕ) : ℝ) := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    rw [cycleWeight_cons, cycleWeight_cons, Nat.cast_add, mul_add]
    exact add_le_add (by rw [weightStep4_eq]; exact Nat.le_ceil _) (ih (s := v))

/-- Sharp upper bound for Step-4 cycle weight (`main.tex:255-256`):
`w^IV(C) < c * w^III(C) + |C|` for every nonempty valid walk when `c ≥ 0` and all Step-2
weights are at least `1`. -/
theorem cycleWeight_step4_upper_bound (G : MarketNetwork V) {k c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ ⦃u v : V⦄, G.graph.Adj u v → 1 ≤ weightStep2 G k u v)
    {s : V} {l : List V} (hne : l ≠ []) (h : IsValidWalk G s l) :
    ((cycleWeight (weightStep4 G k c) s l : ℕ) : ℝ) <
      c * cycleWeight (weightStep3 G k) s l + (l.length : ℝ) := by
  induction l generalizing s with
  | nil => exact absurd rfl hne
  | cons v rest ih =>
    rcases (isValidWalk_cons G s v rest).1 h with ⟨hadj, hrest⟩
    have hnonneg : 0 ≤ c * weightStep3 G k s v :=
      mul_nonneg hc (weightStep3_nonneg G (hk hadj))
    have hlt : (weightStep4 G k c s v : ℝ) < c * weightStep3 G k s v + 1 := by
      rw [weightStep4_eq]
      exact Nat.ceil_lt_add_one hnonneg
    rcases rest with _ | ⟨w, tail⟩
    · simp only [cycleWeight_cons, cycleWeight_nil, add_zero, List.length_singleton, Nat.cast_one]
      exact hlt
    · have ih' := ih (s := v) (List.cons_ne_nil w tail) hrest
      have hlhs : ((cycleWeight (weightStep4 G k c) s (v :: w :: tail) : ℕ) : ℝ) =
          (weightStep4 G k c s v : ℝ) +
          ((cycleWeight (weightStep4 G k c) v (w :: tail) : ℕ) : ℝ) := by
        rw [cycleWeight_cons, Nat.cast_add]
      have hrhs : c * cycleWeight (weightStep3 G k) s (v :: w :: tail) =
          c * weightStep3 G k s v + c * cycleWeight (weightStep3 G k) v (w :: tail) := by
        rw [cycleWeight_cons, mul_add]
      rw [hlhs, hrhs, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Sufficiently large multiplier `c` guarantees that Step 4 preserves the strict ordering of
two same-length cycles (`main.tex:255-259`). -/
theorem cycleWeight_step4_preserves_strict_order_of_large_multiplier (G : MarketNetwork V)
    {k c : ℝ} (hkpos : 0 < k)
    (hk : ∀ ⦃u v : V⦄, G.graph.Adj u v → 1 ≤ weightStep2 G k u v)
    {s₁ s₂ : V} {l₁ l₂ : List V} (hne₁ : l₁ ≠ []) (h₁ : IsValidWalk G s₁ l₁)
    (h₂ : IsValidWalk G s₂ l₂) (hlen : l₁.length = l₂.length)
    (hprod : cycleProduct G s₂ l₂ < cycleProduct G s₁ l₁)
    (hc : (l₁.length : ℝ) /
      (cycleWeight (weightStep3 G k) s₂ l₂ - cycleWeight (weightStep3 G k) s₁ l₁) ≤ c) :
    cycleWeight (weightStep4 G k c) s₁ l₁ < cycleWeight (weightStep4 G k c) s₂ l₂ := by
  have hstep3 : cycleWeight (weightStep3 G k) s₁ l₁ < cycleWeight (weightStep3 G k) s₂ l₂ :=
    (cycleWeight_step3_lt_iff_of_same_length G hkpos h₁ h₂ hlen).2 hprod
  have hdiff : 0 < cycleWeight (weightStep3 G k) s₂ l₂ - cycleWeight (weightStep3 G k) s₁ l₁ :=
    sub_pos.2 hstep3
  have hc0 : 0 ≤ c := le_trans (div_nonneg (Nat.cast_nonneg _) hdiff.le) hc
  have hup := cycleWeight_step4_upper_bound G hc0 hk hne₁ h₁
  have hlo := cycleWeight_step4_lower_bound G (k := k) (c := c) (s := s₂) (l := l₂)
  have hmul : (l₁.length : ℝ) ≤
      c * (cycleWeight (weightStep3 G k) s₂ l₂ - cycleWeight (weightStep3 G k) s₁ l₁) :=
    (div_le_iff₀ hdiff).1 hc
  have hcast : ((cycleWeight (weightStep4 G k c) s₁ l₁ : ℕ) : ℝ) <
      ((cycleWeight (weightStep4 G k c) s₂ l₂ : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hcast

/-- Arithmetic verification of the paper's multiplier example (`main.tex:258`): `10.24` and
`10.34` collide under integer ceiling rounding (`⌈10.24⌉ = ⌈10.34⌉ = 11`), but separate after
multiplying by `c = 10` (`⌈102.4⌉ = 103 < 104 = ⌈103.4⌉`). -/
theorem rounding_example_10_24_10_34 :
    Nat.ceil (10.24 : ℝ) = Nat.ceil (10.34 : ℝ) ∧
    Nat.ceil (10 * (10.24 : ℝ)) < Nat.ceil (10 * (10.34 : ℝ)) := by
  have h1 : Nat.ceil (10.24 : ℝ) = 11 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have h2 : Nat.ceil (10.34 : ℝ) = 11 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have h3 : Nat.ceil (10 * (10.24 : ℝ)) = 103 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have h4 : Nat.ceil (10 * (10.34 : ℝ)) = 104 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  omega

end Step4

/-! ### Formalization-Note Counterexamples (`main.tex:252-259, 457, 477`) -/

section Counterexamples

/-- Auxiliary 3-currency market network for `cycleWeight_step3_cross_length_counterexample`:
edges `0 → 1` (rate `10`), `1 → 0` (rate `9/100`), `1 → 2` (rate `1/2`), `2 → 0` (rate `2/5`). -/
private noncomputable def biasCounterexampleNet : MarketNetwork (Fin 3) where
  graph := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩
  loopless := by
    intro v hv
    fin_cases v <;> simp at hv
  rate := fun u v ↦
    if u = 0 ∧ v = 1 then 10
    else if u = 1 ∧ v = 0 then 9 / 100
    else if u = 1 ∧ v = 2 then 1 / 2
    else 2 / 5
  rate_pos := by
    intro u v _
    split_ifs <;> positivity

private theorem biasCounterexampleNet_hasEdge : biasCounterexampleNet.HasEdge :=
  (MarketNetwork.hasEdge_iff _).2 ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩

private theorem biasCounterexampleNet_minInvWeight [DecidableRel biasCounterexampleNet.graph.Adj] :
    minInvWeight biasCounterexampleNet biasCounterexampleNet_hasEdge = 1 / 10 := by
  apply le_antisymm
  · have hle := minInvWeight_le biasCounterexampleNet biasCounterexampleNet_hasEdge
      (u := 0) (v := 1) (Or.inl ⟨rfl, rfl⟩)
    simpa [weightStep1_eq, biasCounterexampleNet] using hle
  · obtain ⟨u, v, huv, heq⟩ :=
      exists_edge_weightStep1_eq_minInvWeight biasCounterexampleNet biasCounterexampleNet_hasEdge
    rw [← heq, weightStep1_eq]
    fin_cases u <;> fin_cases v <;> simp [biasCounterexampleNet] at huv ⊢ <;> norm_num

private theorem biasCounterexampleNet_canonicalScale
    [DecidableRel biasCounterexampleNet.graph.Adj] :
    canonicalScale biasCounterexampleNet biasCounterexampleNet_hasEdge = 10 := by
  rw [canonicalScale_eq, biasCounterexampleNet_minInvWeight]
  norm_num

/-- **Cross-length bias counterexample (`main.tex:252-254, 477`).** There exists a 3-currency
loopless market network with canonical Step-2 scaling factor `k = 10`, a losing 2-cycle
`C₂ = (0, 1)` (`p(C₂) = 9/10 < 1`), and a profitable 3-cycle `C₃ = (0, 1, 2)` (`p(C₃) = 2 > 1`)
such that `w^III(C₂) < w^III(C₃)` and, for every weight multiplier `c ≥ 1`,
`w^IV(C₂) < w^IV(C₃)`. This refutes the claim at `main.tex:477` that a negative profit on the
minimum-weight cycle implies no profitable cycle exists in the network. -/
theorem cycleWeight_step3_cross_length_counterexample :
    ∃ (G : MarketNetwork (Fin 3)) (hE : G.HasEdge),
      ∀ [DecidableRel G.graph.Adj],
        IsCycle G 0 [1, 0] ∧
        cycleProduct G 0 [1, 0] < 1 ∧
        IsProfitableCycle G 0 [1, 2, 0] ∧
        cycleWeight (weightStep3 G (canonicalScale G hE)) 0 [1, 0] <
          cycleWeight (weightStep3 G (canonicalScale G hE)) 0 [1, 2, 0] ∧
        ∀ c : ℝ, 1 ≤ c →
          cycleWeight (weightStep4 G (canonicalScale G hE) c) 0 [1, 0] <
            cycleWeight (weightStep4 G (canonicalScale G hE) c) 0 [1, 2, 0] := by
  refine ⟨biasCounterexampleNet, biasCounterexampleNet_hasEdge, ?_⟩
  intro instDec
  have hscale : canonicalScale biasCounterexampleNet biasCounterexampleNet_hasEdge = 10 :=
    biasCounterexampleNet_canonicalScale
  have hc2 : IsCycle biasCounterexampleNet 0 [1, 0] := by
    rw [isCycle_iff]
    refine ⟨by simp, rfl, ?_⟩
    simp [biasCounterexampleNet]
  have hc3 : IsCycle biasCounterexampleNet 0 [1, 2, 0] := by
    rw [isCycle_iff]
    refine ⟨by simp, rfl, ?_⟩
    simp [biasCounterexampleNet]
  have hp2 : cycleProduct biasCounterexampleNet 0 [1, 0] = 9 / 10 := by
    simp only [cycleProduct_cons, cycleProduct_nil, mul_one, biasCounterexampleNet]
    norm_num
  have hp3 : cycleProduct biasCounterexampleNet 0 [1, 2, 0] = 2 := by
    simp only [cycleProduct_cons, cycleProduct_nil, mul_one, biasCounterexampleNet]
    norm_num
  have hw01 : weightStep3 biasCounterexampleNet 10 0 1 = 0 := by
    rw [weightStep3_eq, weightStep2_eq, weightStep1_eq]
    have hr : biasCounterexampleNet.rate 0 1 = 10 := by simp [biasCounterexampleNet]
    rw [hr]
    norm_num
  have hw10 : weightStep3 biasCounterexampleNet 10 1 0 = Real.log (1000 / 9) := by
    rw [weightStep3_eq, weightStep2_eq, weightStep1_eq]
    have hr : biasCounterexampleNet.rate 1 0 = 9 / 100 := by simp [biasCounterexampleNet]
    rw [hr]
    norm_num
  have hw12 : weightStep3 biasCounterexampleNet 10 1 2 = Real.log 20 := by
    rw [weightStep3_eq, weightStep2_eq, weightStep1_eq]
    have hr : biasCounterexampleNet.rate 1 2 = 1 / 2 := by simp [biasCounterexampleNet]
    rw [hr]
    norm_num
  have hw20 : weightStep3 biasCounterexampleNet 10 2 0 = Real.log 25 := by
    rw [weightStep3_eq, weightStep2_eq, weightStep1_eq]
    have hr : biasCounterexampleNet.rate 2 0 = 2 / 5 := by simp [biasCounterexampleNet]
    rw [hr]
    norm_num
  have hsum2 : cycleWeight (weightStep3 biasCounterexampleNet 10) 0 [1, 0] =
      Real.log (1000 / 9) := by
    simp [cycleWeight_cons, cycleWeight_nil, hw01, hw10]
  have hsum3 : cycleWeight (weightStep3 biasCounterexampleNet 10) 0 [1, 2, 0] = Real.log 500 := by
    simp only [cycleWeight_cons, cycleWeight_nil, add_zero, hw01, hw12, hw20, zero_add]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlt3 : Real.log (1000 / 9) < Real.log 500 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlog_gap : (1 : ℝ) < Real.log 500 - Real.log (1000 / 9) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have h92 : (500 : ℝ) / (1000 / 9) = 9 / 2 := by norm_num
    rw [h92, Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨hc2, by linarith, (isProfitableCycle_iff _ _ _).2 ⟨hc3, by linarith⟩, ?_, ?_⟩
  · rw [hscale, hsum2, hsum3]
    exact hlt3
  · intro c hc
    rw [hscale]
    have h4_01 : weightStep4 biasCounterexampleNet 10 c 0 1 = 0 := by
      rw [weightStep4_eq, hw01, mul_zero, Nat.ceil_zero]
    have h4_10_lt : (weightStep4 biasCounterexampleNet 10 c 1 0 : ℝ) <
        c * Real.log (1000 / 9) + 1 := by
      rw [weightStep4_eq, hw10]
      exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
    have h4_12_le : c * Real.log 20 ≤ (weightStep4 biasCounterexampleNet 10 c 1 2 : ℝ) := by
      rw [weightStep4_eq, hw12]
      exact Nat.le_ceil _
    have h4_20_le : c * Real.log 25 ≤ (weightStep4 biasCounterexampleNet 10 c 2 0 : ℝ) := by
      rw [weightStep4_eq, hw20]
      exact Nat.le_ceil _
    have hlog500 : Real.log 20 + Real.log 25 = Real.log 500 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hcast : ((cycleWeight (weightStep4 biasCounterexampleNet 10 c) 0 [1, 0] : ℕ) : ℝ) <
        ((cycleWeight (weightStep4 biasCounterexampleNet 10 c) 0 [1, 2, 0] : ℕ) : ℝ) := by
      simp only [cycleWeight_cons, cycleWeight_nil, add_zero, h4_01, zero_add, Nat.cast_add]
      nlinarith
    exact_mod_cast hcast

/-- **Injectivity of rounded edge weights does not preserve cycle ordering (`main.tex:257, 457`).**
Even on four nonnegative real weights whose integer ceilings are pairwise distinct (100% unique),
the ceiling sum can strictly reverse the order of the real sums:
`0.1 + 4.1 = 4.2 < 4.8 = 1.9 + 2.9`, yet `⌈0.1⌉ + ⌈4.1⌉ = 6 > 5 = ⌈1.9⌉ + ⌈2.9⌉`. -/
theorem weightStep4_injectivity_not_sufficient_counterexample :
    ∃ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
      ([Nat.ceil a₁, Nat.ceil a₂, Nat.ceil b₁, Nat.ceil b₂]).Nodup ∧
      a₁ + a₂ < b₁ + b₂ ∧
      Nat.ceil b₁ + Nat.ceil b₂ < Nat.ceil a₁ + Nat.ceil a₂ := by
  refine ⟨1 / 10, 41 / 10, 19 / 10, 29 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num, ?_⟩
  · have h1 : Nat.ceil (1 / 10 : ℝ) = 1 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have h2 : Nat.ceil (41 / 10 : ℝ) = 5 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have h3 : Nat.ceil (19 / 10 : ℝ) = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have h4 : Nat.ceil (29 / 10 : ℝ) = 3 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [h1, h2, h3, h4]
    decide
  · have h1 : Nat.ceil (1 / 10 : ℝ) = 1 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have h2 : Nat.ceil (41 / 10 : ℝ) = 5 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have h3 : Nat.ceil (19 / 10 : ℝ) = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have h4 : Nat.ceil (29 / 10 : ℝ) = 3 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    omega

end Counterexamples

end Papers.arxiv_1807_05715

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

public import Papers.arxiv_1807_05715.WeightTransform
public import Papers.arxiv_1807_05715.WitnessMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Intended-Domain Cryptocurrency Market Witnesses

Provides unconditional, non-degenerate intended-domain witnesses jointly inhabiting the main
carriers, hypotheses, and algorithmic reductions of `arXiv:1807.05715`:

- `Papers.arxiv_1807_05715.cryptoArbitrageNetwork`: a 3-currency bidirected market network
  (BTC, ETH, USD) using the repaired spread factor `ε = 99999 / 100000 ∈ [0.99999, 0.999999]`
  (`main.tex:387`) in which no 2-cycle is profitable while the 3-cycle `BTC → ETH → USD → BTC`
  achieves a `+10%` net arbitrage return (`p(C) = 11 / 10 > 1`).
- `Papers.arxiv_1807_05715.endToEndPipelineWitness`: a concrete 4-node multi-market network
  verifying simultaneously `NoNegCycle`, `IsShortestDistances`, `IsMinCycleWeight`,
  `floydWarshallCycle`, `minTriangleWeight`, `IsTripartiteTriangle`, deterministic
  `uniqueWitnessVal`, Alon–Galil–Margalit `polyEncodeMatrix`, `reconstructPath_correct_of_pos`,
  and `reconstructCycleFromTriangle_spec`.
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical

namespace Papers.arxiv_1807_05715

/-- Spread parameter `ε = 99999 / 100000 ∈ [0.99999, 0.999999]` matching the experimental
setup of `main.tex:387`. -/
noncomputable def exampleSpread : ℝ :=
  99999 / 100000

/-- Concrete 3-currency bidirected cryptocurrency market network on `Fin 3` (`0 = BTC`,
`1 = ETH`, `2 = USD`) with forward rates `BTC → ETH = 10`, `ETH → USD = 1100`,
`USD → BTC = 1 / 10000` and repaired reverse rates `ε / w(u, v)`. -/
noncomputable def cryptoArbitrageNetwork : MarketNetwork (Fin 3) where
  graph := ⟨fun u v ↦ u ≠ v⟩
  loopless := fun v hv ↦ hv rfl
  rate := fun u v ↦
    if u = 0 ∧ v = 1 then 10
    else if u = 1 ∧ v = 2 then 1100
    else if u = 2 ∧ v = 0 then 1 / 10000
    else if u = 1 ∧ v = 0 then repairedReverseRate 10 exampleSpread
    else if u = 2 ∧ v = 1 then repairedReverseRate 1100 exampleSpread
    else repairedReverseRate (1 / 10000) exampleSpread
  rate_pos := by
    intro u v _
    split_ifs <;> try positivity
    all_goals rw [repairedReverseRate_eq, exampleSpread]; positivity

/-- **Joint non-vacuity witness for `MarketNetwork` and repaired spread factors.**
In `cryptoArbitrageNetwork`, every 2-cycle is unprofitable (`p(u, v) = ε < 1`), while the
3-cycle `0 → 1 → 2 → 0` is strictly profitable (`p(C) = 11 / 10 > 1`). -/
theorem cryptoArbitrageNetwork_spec :
    (∀ u v : Fin 3, u ≠ v → ¬ IsProfitableCycle cryptoArbitrageNetwork u [v, u]) ∧
    IsProfitableCycle cryptoArbitrageNetwork 0 [1, 2, 0] ∧
    cycleProduct cryptoArbitrageNetwork 0 [1, 2, 0] = 11 / 10 := by
  have hεlt : exampleSpread < 1 := by
    rw [exampleSpread]
    norm_num
  have hno2 : ∀ u v : Fin 3, u ≠ v → ¬ IsProfitableCycle cryptoArbitrageNetwork u [v, u] := by
    intro u v huv
    have hprod_eq : cycleProduct cryptoArbitrageNetwork u [v, u] = exampleSpread := by
      simp only [cycleProduct_cons, cycleProduct_nil, mul_one]
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · change 10 * repairedReverseRate 10 exampleSpread = exampleSpread
        exact repaired_spread_two_cycle_product (by norm_num)
      · change repairedReverseRate (1 / 10000) exampleSpread * (1 / 10000) = exampleSpread
        rw [mul_comm]
        exact repaired_spread_two_cycle_product (by norm_num)
      · change repairedReverseRate 10 exampleSpread * 10 = exampleSpread
        rw [mul_comm]
        exact repaired_spread_two_cycle_product (by norm_num)
      · exact absurd rfl huv
      · change 1100 * repairedReverseRate 1100 exampleSpread = exampleSpread
        exact repaired_spread_two_cycle_product (by norm_num)
      · change (1 / 10000) * repairedReverseRate (1 / 10000) exampleSpread = exampleSpread
        exact repaired_spread_two_cycle_product (by norm_num)
      · change repairedReverseRate 1100 exampleSpread * 1100 = exampleSpread
        rw [mul_comm]
        exact repaired_spread_two_cycle_product (by norm_num)
      · exact absurd rfl huv
    rw [isProfitableCycle_iff]
    rintro ⟨_, hgt⟩
    linarith
  have hprod3 : cycleProduct cryptoArbitrageNetwork 0 [1, 2, 0] = 11 / 10 := by
    simp only [cycleProduct_cons, cycleProduct_nil, mul_one, cryptoArbitrageNetwork]
    norm_num
  have hcyc3 : IsCycle cryptoArbitrageNetwork 0 [1, 2, 0] := by
    rw [isCycle_iff]
    refine ⟨by simp, rfl, ?_⟩
    simp [cryptoArbitrageNetwork]
  exact ⟨hno2, (isProfitableCycle_iff _ _ _).2 ⟨hcyc3, by linarith⟩, hprod3⟩

/-- Concrete 4-node multi-market network witnessing the full algorithmic pipeline:
`0 → 1` (weight `1`), `1 → 2` (weight `1`), `2 → 0` (weight `2`), plus a higher-weight
detour `0 → 3` (weight `3`), `3 → 2` (weight `3`), `2 → 3` (weight `5`), `3 → 0` (weight `5`),
so the unique minimum weight cycle is `0 → 1 → 2 → 0` of weight `4`. -/
private def fourNodeWeight (u v : Fin 4) : ℕ :=
  if u = 0 ∧ v = 1 then 1
  else if u = 1 ∧ v = 2 then 1
  else if u = 2 ∧ v = 0 then 2
  else if u = 0 ∧ v = 3 then 3
  else if u = 3 ∧ v = 2 then 3
  else if u = 2 ∧ v = 3 then 5
  else 5

private def fourNodeAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

private instance instDecidableRelFourNodeAdj : DecidableRel fourNodeAdj := by
  intro u v
  unfold fourNodeAdj
  infer_instance

private noncomputable def fourNodeMarket : MarketNetwork (Fin 4) where
  graph := ⟨fourNodeAdj⟩
  loopless := by
    intro v hv
    fin_cases v <;> simp [fourNodeAdj] at hv
  rate := fun u v ↦
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 2
    else if u = 2 ∧ v = 0 then 1 / 2
    else 1 / 4
  rate_pos := by
    intro u v _
    split_ifs <;> positivity

private instance instDecidableRelFourNodeMarket : DecidableRel fourNodeMarket.graph.Adj :=
  instDecidableRelFourNodeAdj

/-- **End-to-end non-vacuity witness for the complete algorithmic pipeline (`Sections 2 & 5`).**
On a non-degenerate 4-node directed market network (`fourNodeMarket`) with bounded nonnegative
integer edge weights `W ∈ {1, 2, 3, 5} ∪ {∞}`, all main algorithmic structures and theorems
hold jointly:
1. `NoNegCycle W`, exact shortest distances `D = (1 + W)^3`, and `IsMinCycleWeight W (trop 4)`.
2. Modified Floyd–Warshall (`floydWarshallCycle`), APSP reduction (`∑ u, ∑ v, D v u * W u v`),
   and tripartite minimum-triangle reduction (`minTriangleWeight D W`) all agree on `trop 4`.
3. Triangle `(0^1, 1^2, 2^3)` is a genuine tripartite triangle of weight `4`.
4. Deterministic `uniqueWitnessVal` recovers the unique midpoint `1` for `(0, 2)` in `W * W`.
5. Alon–Galil–Margalit polynomial multiplication `polyEncodeMatrix 5 W * polyEncodeMatrix 5 W`
   has degree `2 * 5 - 2 = 8` and leading coefficient `1` (exact witness count) at `(0, 2)`.
6. Cycle reconstruction from `(0^1, 1^2, 2^3)` recovers the profitable 3-cycle `[1, 2, 0]` with
   `cycleProduct = 2 > 1`. -/
theorem endToEndPipelineWitness :
    ∃ (G : MarketNetwork (Fin 4)) (d : DecidableRel G.graph.Adj)
      (w : Fin 4 → Fin 4 → ℕ)
      (D : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ))),
      let W := @toTropicalMatrix _ _ G d w
      NoNegCycle W ∧
      IsShortestDistances W D ∧
      IsMinCycleWeight W (trop (4 : WithTop ℕ)) ∧
      (∑ v : Fin 4, floydWarshallCycle W (List.finRange 4) v v) = trop (4 : WithTop ℕ) ∧
      minTriangleWeight D W = trop (4 : WithTop ℕ) ∧
      IsTripartiteTriangle D W 0 1 2 ∧
      triangleWeight D W 0 1 2 = trop (4 : WithTop ℕ) ∧
      uniqueWitnessVal W W 0 2 = 1 ∧
      ((polyEncodeMatrix 5 W * polyEncodeMatrix 5 W) 0 2).natDegree = 8 ∧
      ((polyEncodeMatrix 5 W * polyEncodeMatrix 5 W) 0 2).coeff 8 = 1 ∧
      IsProfitableCycle G 0 (reconstructCycleFromTriangle [1] 2 [0]) := by
  let W : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)) :=
    toTropicalMatrix fourNodeMarket fourNodeWeight
  have hW : NoNegCycle W :=
    noNegCycle_toTropicalMatrix fourNodeMarket fourNodeWeight (fun _ _ _ ↦ Nat.zero_le _)
  let D : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)) := (1 + W) ^ 3
  have hD : IsShortestDistances W D := isShortestDistances_one_add_pow hW (by simp)
  have hfw_spec : IsMinCycleWeight W (∑ v : Fin 4, floydWarshallCycle W (List.finRange 4) v v) :=
    isMinCycleWeight_floydWarshallCycle hW List.mem_finRange
  have htri_spec : IsMinCycleWeight W (minTriangleWeight D W) :=
    isMinCycleWeight_minTriangleWeight hW hD
  have hW_val : ∀ u v : Fin 4, W u v =
      if fourNodeAdj u v then trop ((fourNodeWeight u v : ℕ) : WithTop ℕ) else 0 := by
    intro u v
    by_cases h : fourNodeAdj u v
    · simp only [W, h, ↓reduceIte]
      exact toTropicalMatrix_apply_of_adj fourNodeMarket fourNodeWeight h
    · simp only [W, h, ↓reduceIte]
      exact toTropicalMatrix_apply_of_not_adj fourNodeMarket fourNodeWeight h
  let W0 : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)) :=
    Matrix.of fun u v ↦
      if fourNodeAdj u v then trop ((fourNodeWeight u v : ℕ) : WithTop ℕ) else 0
  have hWW0 : W = W0 := by
    ext u v
    exact hW_val u v
  let D0 : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)) := (1 + W0) ^ 3
  have hDD0 : D = D0 := by
    dsimp only [D, D0]
    rw [hWW0]
  have hmin_eq : minTriangleWeight D W = trop (4 : WithTop ℕ) := by
    rw [minTriangleWeight_eq, hDD0, hWW0]
    simp_rw [triangleWeight_eq]
    decide
  have hmin4 : IsMinCycleWeight W (trop (4 : WithTop ℕ)) := hmin_eq ▸ htri_spec
  have hfw4 : (∑ v : Fin 4, floydWarshallCycle W (List.finRange 4) v v) = trop (4 : WithTop ℕ) :=
    hfw_spec.unique hmin4
  have htri012 : IsTripartiteTriangle D W 0 1 2 := by
    rw [isTripartiteTriangle_iff, hDD0, hWW0]
    decide
  have htriwt : triangleWeight D W 0 1 2 = trop (4 : WithTop ℕ) := by
    rw [triangleWeight_eq, hDD0, hWW0]
    decide
  have hmul02 : (W * W) 0 2 = trop (2 : WithTop ℕ) := by
    rw [hWW0]
    decide
  have huniq : uniqueWitnessVal W W 0 2 = 1 := by
    have hfin : (W * W) 0 2 ≠ 0 := by
      rw [hmul02]
      decide
    have hw1 : IsWitness W W 0 2 1 := by
      rw [isWitness_iff, hWW0]
      decide
    have honly : ∀ k : Fin 4, IsWitness W W 0 2 k → k = 1 := by
      intro k hk
      rw [isWitness_iff, hWW0] at hk
      fin_cases k
      · exfalso; revert hk; decide
      · rfl
      · exfalso; revert hk; decide
      · exfalso; revert hk; decide
    exact uniqueWitnessVal_eq_of_unique W W hfin hw1 honly
  have hbound : ∀ i j (a : ℕ), untrop (W i j) = ↑a → a ≤ 5 := by
    intro i j a ha
    have hle5 : fourNodeWeight i j ≤ 5 := by
      fin_cases i <;> fin_cases j <;> decide
    by_cases hadj : fourNodeAdj i j
    · rw [hW_val i j] at ha
      simp only [hadj, ↓reduceIte, untrop_trop] at ha
      have hEq : fourNodeWeight i j = a := by exact_mod_cast ha
      omega
    · rw [hW_val i j] at ha
      simp only [hadj, ↓reduceIte, untrop_zero] at ha
      exact absurd ha WithTop.top_ne_coe
  obtain ⟨_, hpoly⟩ := polyEncodeMatrix_mul_spec hbound hbound 0 2
  obtain ⟨_, hdeg, hcoeff⟩ := hpoly 2 hmul02
  have hcard1 : (Finset.univ.filter fun k : Fin 4 ↦ IsWitness W W 0 2 k).card = 1 := by
    have hset : (Finset.univ.filter fun k : Fin 4 ↦ IsWitness W W 0 2 k) = {1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        isWitness_iff, hWW0]
      fin_cases k <;> decide
    rw [hset, Finset.card_singleton]
  have hdeg8 : ((polyEncodeMatrix 5 W * polyEncodeMatrix 5 W) 0 2).natDegree = 8 := by
    simpa using hdeg
  have hcoeff1 : ((polyEncodeMatrix 5 W * polyEncodeMatrix 5 W) 0 2).coeff 8 = 1 := by
    simpa [hcard1] using hcoeff
  have hprof : IsProfitableCycle fourNodeMarket 0 (reconstructCycleFromTriangle [1] 2 [0]) := by
    have hp1_wt : walkWeight W 0 [1] = D 0 1 := by
      rw [hDD0, hWW0]
      decide
    have hp2_wt : walkWeight W 2 [0] = D 2 0 := by
      rw [hDD0, hWW0]
      decide
    have hspec := reconstructCycleFromTriangle_spec fourNodeMarket fourNodeWeight D
      htri012 rfl hp1_wt rfl hp2_wt
    rw [hspec.2.2, reconstructCycleFromTriangle_eq]
    simp only [List.singleton_append, cycleProduct_cons, cycleProduct_nil, mul_one, fourNodeMarket]
    norm_num
  exact ⟨fourNodeMarket, instDecidableRelFourNodeMarket, fourNodeWeight, D,
    hW, hD, hmin4, hfw4, hmin_eq, htri012, htriwt, huniq, hdeg8, hcoeff1, hprof⟩

end Papers.arxiv_1807_05715

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_12808.Defs
public import Papers.arxiv_1810_12808.SparseCode
public import Papers.arxiv_1810_12808.SwapTest
public import Papers.arxiv_1810_12808.HammingProtocol
public import Papers.arxiv_1810_12808.L1Graphs
public import Papers.arxiv_1810_12808.AppendixGraphs
public import Papers.arxiv_1810_12808.AppendixRefutations
public import Papers.arxiv_1810_12808.LowerBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Non-Vacuity and Concrete Domain Witnesses

Concrete, non-degenerate joint-hypothesis inhabitation witnesses for every headline theorem,
auxiliary lemma, and Case-2 refutation in `Papers.arxiv_1810_12808`, verifying that all
bundled predicates (`IsL1Graph`, `ScaleEmbedding`, `IsGraphConvex`, `QuantumSMPProtocol.Solves`,
`OneWayQuantumProtocol.Solves`, etc.) are jointly satisfiable on genuine intended-domain objects.

## Main results

- `hypercubeGraph_diam`, `hypercubeGraph_isL1Graph`: `Q_n` has diameter `n` and is an `ℓ₁`-graph.
- `triangle_scaleTwo_isL1Graph`: the triangle `K_3` (`main.tex:304`) is a non-bipartite scale-2
  `ℓ₁`-graph.
- `witness_thm_main`, `witness_thm_l1graph`, `witness_thm_lb`, `witness_thm_lb_smp`,
  `witness_thm_l1vectors`, `witness_cor_tv_distance`, `witness_cor_l1vectors_rescaled`,
  `witness_l1Vec_dim_one_lower_bound`: concrete non-degenerate witnesses for all main theorems.
- `witness_lemma1`, `witness_lemma2`, `witness_lemma5`, `witness_appendix_lemmas`,
  `witness_counterexampleGraph_nonvacuous`: concrete witnesses for all key lemmas and the Case-2
  refutation graph `K_{2,3} + (2, 3)`.
-/

public section

namespace Papers.arxiv_1810_12808

open SimpleGraph

/-- Exact diameter of the `n`-dimensional hypercube graph `Q_n`: `(hypercubeGraph n).diam = n`. -/
theorem hypercubeGraph_diam (n : ℕ) : (hypercubeGraph n).diam = n := by
  have hediam : (hypercubeGraph n).ediam = (n : ℕ∞) := by
    apply le_antisymm
    · rw [SimpleGraph.ediam_le_iff]
      intro x y
      rw [SimpleGraph.edist_hypercubeGraph]
      exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin n)
    · have hdist : (hypercubeGraph n).edist (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ true) =
          (n : ℕ∞) := by
        rw [SimpleGraph.edist_hypercubeGraph]
        have h : hammingDist (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ true) = n := by
          simp [hammingDist]
        exact_mod_cast h
      rw [← hdist]
      exact SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

/-- Every hypercube graph `Q_n` is an `ℓ₁`-graph (scale-1 embedding via `id`). -/
theorem hypercubeGraph_isL1Graph (n : ℕ) : IsL1Graph (hypercubeGraph n) := by
  rw [isL1Graph_iff_exists_scaleEmbedding_hypercube]
  refine ⟨1, n, scaleEmbedding_iff.mpr ⟨by norm_num, id, fun x y ↦ ?_⟩⟩
  simp

/-- The paper's explicit non-bipartite `ℓ₁`-graph example (`main.tex:304`): the triangle `K_3` on
`Fin 3` admits a scale-2 embedding into `Q_3` (`0 ↦ 100`, `1 ↦ 010`, `2 ↦ 001`), hence is an
`ℓ₁`-graph. -/
theorem triangle_scaleTwo_isL1Graph :
    ScaleEmbedding (completeGraph (Fin 3)) (hypercubeGraph 3) 2 ∧
      IsL1Graph (completeGraph (Fin 3)) := by
  have hEmb : ScaleEmbedding (completeGraph (Fin 3)) (hypercubeGraph 3) 2 := by
    rw [scaleEmbedding_iff]
    refine ⟨by norm_num, fun v i ↦ decide (v = i), fun a b ↦ ?_⟩
    rw [SimpleGraph.dist_hypercubeGraph]
    by_cases hab : a = b
    · subst hab; simp
    · have hadj : (completeGraph (Fin 3)).Adj a b := hab
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, mul_one]
      have hdec : ∀ u v : Fin 3, u ≠ v →
          hammingDist (fun i : Fin 3 ↦ decide (u = i)) (fun i : Fin 3 ↦ decide (v = i)) = 2 := by
        decide
      exact hdec a b hab
  exact ⟨hEmb, (isL1Graph_iff_exists_scaleEmbedding_hypercube _).mpr ⟨2, 3, hEmb⟩⟩

/-- Helper: `1 / 2 ≤ 1` and `(1 / 2) / log n ≤ 1 / 2` for `n ≥ 3`. -/
private theorem half_div_log_le_half {n : ℕ} (hn : 3 ≤ n) :
    (1 / 2 : ℝ) / Real.log (n : ℝ) ≤ 1 / 2 := by
  have hlog : 1 < Real.log (n : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  exact div_le_self (by norm_num) hlog.le

/-- Joint-hypothesis witness for **Theorem 1 (`thm_main`)** at `n = 8`, `ε = 1 / 2`, `γ = 1 / 3`. -/
theorem witness_thm_main :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : QuantumSMPProtocol (Fin 8 → Bool) (Fin 8 → Bool) ℝ,
        P.Solves (HamApprox 8 (1 / 2)) (1 / 3) ∧
        (P.totalQubits : ℝ) ≤
          C * (Real.log (8 : ℝ)) ^ 2 * Real.log (Real.log (8 : ℝ)) / (1 / 2 : ℝ) ^ 5 := by
  obtain ⟨C, hC, hmain⟩ := thm_main (c₀ := 1 / 2) (γ := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨P, hsol, hcost⟩ := hmain 8 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    (half_div_log_le_half (by norm_num))
  exact ⟨C, hC, P, hsol, hcost⟩

/-- Joint-hypothesis witness for **Theorem 2 (`thm_l1graph`)** on `Q_4` (16 vertices, diameter 4),
`ε = 1 / 2`, `γ = 1 / 3`. -/
theorem witness_thm_l1graph :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : QuantumSMPProtocol (Fin 4 → Bool) (Fin 4 → Bool) ℝ,
        P.Solves (GraphDistApprox (hypercubeGraph 4) (1 / 2)) (1 / 3) ∧
        (P.totalQubits : ℝ) ≤
          C * Real.log ((hypercubeGraph 4).diam : ℝ) *
            Real.log (Real.log ((hypercubeGraph 4).diam : ℝ)) *
            Real.log (Real.log (Fintype.card (Fin 4 → Bool) : ℝ)) / (1 / 2 : ℝ) ^ 5 := by
  obtain ⟨C, hC, hthm⟩ := thm_l1graph (c₀ := 1 / 2) (γ := 1 / 3) (by norm_num) (by norm_num)
  have hdiam : 3 ≤ (hypercubeGraph 4).diam := by rw [hypercubeGraph_diam]; norm_num
  obtain ⟨P, hsol, hcost⟩ := hthm (hypercubeGraph 4) (SimpleGraph.connected_hypercubeGraph 4)
    (hypercubeGraph_isL1Graph 4) hdiam (1 / 2) (by norm_num) (by norm_num)
    (half_div_log_le_half hdiam)
  exact ⟨C, hC, P, hsol, hcost⟩

/-- Joint-hypothesis witness for **Theorems 3 & 6 (`thm_lb` and `thm_lb_smp`)** on `Q_8`
(256 vertices, diameter 8 ≥ 7), `ε = 1 / 8`. -/
theorem witness_thm_lb_and_smp :
    ∃ c : ℝ, 0 < c ∧
      (∀ P : OneWayQuantumProtocol (Fin 8 → Bool) (Fin 8 → Bool) ℝ,
        P.Solves (GraphDistApprox (hypercubeGraph 8) (1 / 8)) (1 / 3) →
        c * Real.log (8 : ℝ) ≤ (P.qubits : ℝ)) ∧
      (∀ P : QuantumSMPProtocol (Fin 8 → Bool) (Fin 8 → Bool) ℝ,
        P.Solves (GraphDistApprox (hypercubeGraph 8) (1 / 8)) (1 / 3) →
        c * Real.log (8 : ℝ) ≤ (P.totalQubits : ℝ)) := by
  obtain ⟨c, hc, hlb⟩ := thm_lb
  have hdiam : (hypercubeGraph 8).diam = 8 := hypercubeGraph_diam 8
  refine ⟨c, hc, fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · have h := hlb (hypercubeGraph 8) (SimpleGraph.connected_hypercubeGraph 8)
      (by omega) (by norm_num) (by norm_num) P hP
    rwa [hdiam] at h
  · have h := hlb (hypercubeGraph 8) (SimpleGraph.connected_hypercubeGraph 8)
      (by omega) (by norm_num) (by norm_num) P.toOneWay hP.toOneWay
    rw [hdiam] at h
    have hle : (P.toOneWay.qubits : ℝ) ≤ (P.totalQubits : ℝ) := by
      simp only [QuantumSMPProtocol.qubits_toOneWay, QuantumSMPProtocol.totalQubits_eq]
      exact_mod_cast Nat.le_add_right P.qubitsA P.qubitsB
    exact h.trans hle

/-- Joint-hypothesis witness for **Theorem 4 (`thm_l1vectors`)**, **total variation distance**
(`cor_tv_distance`), and **rescaled `[-M, M]^n` vectors** (`cor_l1vectors_rescaled`) at
`n = 8`, `k = 2`, `ε = 1 / 2`, `M = 4`. -/
theorem witness_thm_l1vectors_and_corollaries :
    (∃ C : ℝ, 0 < C ∧
      ∃ P : QuantumSMPProtocol (Fin 8 → Fin 2 → Bool) (Fin 8 → Fin 2 → Bool) ℝ,
        P.Solves (L1VecApprox 8 2 (1 / 2)) (1 / 3) ∧
        (P.totalQubits : ℝ) ≤
          C * (Real.log (8 : ℝ)) ^ 2 * Real.log (Real.log (8 : ℝ)) / (1 / 2 : ℝ) ^ 5) ∧
    (∃ C : ℝ, 0 < C ∧
      ∃ P : QuantumSMPProtocol (Fin 8 → Fin 2 → Bool) (Fin 8 → Fin 2 → Bool) ℝ,
        P.Solves (RelApprox (fun x y ↦ l1VecDist 8 2 x y / 2) (1 / 2)) (1 / 3) ∧
        (P.totalQubits : ℝ) ≤
          C * (Real.log (8 : ℝ)) ^ 2 * Real.log (Real.log (8 : ℝ)) / (1 / 2 : ℝ) ^ 5) ∧
    (∃ C : ℝ, 0 < C ∧
      ∃ P : QuantumSMPProtocol (Fin 8 → Fin 2 → Bool) (Fin 8 → Fin 2 → Bool) ℝ,
        P.Solves (RelApprox (fun x y ↦ 4 * l1VecDist 8 2 x y) (1 / 2)) (1 / 3) ∧
        (P.totalQubits : ℝ) ≤
          C * (Real.log (8 : ℝ)) ^ 2 * Real.log (Real.log (8 : ℝ)) / (1 / 2 : ℝ) ^ 5) := by
  have hk_ub : (2 : ℝ) ≤ 2 * Real.log (8 : ℝ) := by
    have hlog : 1 < Real.log (8 : ℝ) :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by norm_num))
    linarith
  have hε_lb : (1 / 2 : ℝ) / Real.log (8 : ℝ) ≤ 1 / 2 := half_div_log_le_half (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC, hthm⟩ := thm_l1vectors (c₀ := 1 / 2) (Ck := 2) (γ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨P, hsol, hcost⟩ := hthm 8 2 (by norm_num) (by norm_num) hk_ub
      (1 / 2) (by norm_num) (by norm_num) hε_lb
    exact ⟨C, hC, P, hsol, hcost⟩
  · obtain ⟨C, hC, hthm⟩ := cor_tv_distance (c₀ := 1 / 2) (Ck := 2) (γ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨P, hsol, hcost⟩ := hthm 8 2 (by norm_num) (by norm_num) hk_ub
      (1 / 2) (by norm_num) (by norm_num) hε_lb
    exact ⟨C, hC, P, hsol, hcost⟩
  · obtain ⟨C, hC, hthm⟩ := cor_l1vectors_rescaled (c₀ := 1 / 2) (Ck := 2) (γ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (M := 4) (by norm_num)
    obtain ⟨P, hsol, hcost⟩ := hthm 8 2 (by norm_num) (by norm_num) hk_ub
      (1 / 2) (by norm_num) (by norm_num) hε_lb
    exact ⟨C, hC, P, hsol, hcost⟩

/-- Joint-hypothesis witness for **Section 4 `Ω(k)` lower bound** at `k = 6`, `ε = 1 / 8`. -/
theorem witness_l1Vec_dim_one_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : OneWayQuantumProtocol (Fin 1 → Fin 6 → Bool) (Fin 1 → Fin 6 → Bool) ℝ,
        P.Solves (L1VecApprox 1 6 (1 / 8)) (1 / 3) →
        c * (6 : ℝ) ≤ (P.qubits : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := l1Vec_dim_one_lower_bound
  exact ⟨c, hc, fun P hP ↦ hlb 6 (by norm_num) (by norm_num) (by norm_num) P hP⟩

/-- Joint-hypothesis witnesses for **Lemma 1**, **Lemma 2**, and **Lemma 5** at concrete
non-degenerate parameters (`N = 4`, `n = 4`, `d = 2`, `m = 4`). -/
theorem witness_core_lemmas :
    (∃ P : QuantumSMPProtocol (Fin 4 → Bool) (Fin 4 → Bool) ℝ,
      P.qubitsA = max 1 (Nat.ceil (32 * Real.log (2 / (1 / 3 : ℝ)) / (1 / 4 : ℝ) ^ 4)) *
          Nat.clog 2 (2 * 4) ∧
      P.Solves (fun x y dHat ↦ |dHat - (hammingDist x y : ℝ)| < (4 : ℝ) * (1 / 4)) (1 / 3)) ∧
    (∃ (N : ℕ) (A : Fin N → Fin 4 → Bool), 0 < N ∧
      ∀ z : Fin 4 → Bool,
        ((hammingWeight z : ℝ) ≤ 2 →
          (hammingWeight (f2MulVec A z) : ℝ) ≤
            (N : ℝ) * (sparseDelta1 2 + (1 / 2 : ℝ) / 64)) ∧
        ((1 + (1 / 2 : ℝ)) * 2 ≤ (hammingWeight z : ℝ) →
          (N : ℝ) * (sparseDelta2 2 (1 / 2) - (1 / 2 : ℝ) / 64) ≤
            (hammingWeight (f2MulVec A z) : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧
      (oneWayQuantumCC (GreaterThanRel 4) (1 / 3) : ℝ) ≤
        C * (oneWayQuantumCC (ModApprox 4 (1 / 8)) (1 / 3) : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P, hqA, _, hsol⟩ := lemma1_yao_hamming_estimation (N := 4) (by norm_num)
      (ε := 1 / 4) (δ := 1 / 3) (by norm_num) (by norm_num)
    exact ⟨P, hqA, hsol⟩
  · obtain ⟨hN, A, hA⟩ := exists_sparseF2Matrix 4 (d := 2) (ε := 1 / 2)
      (by norm_num) (by norm_num)
    exact ⟨_, A, hN, hA⟩
  · obtain ⟨C, hC, hlem⟩ := lemma5_gt_le_mod_same_size
    exact ⟨C, hC, hlem 4 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint-hypothesis witness for **Appendix Lemmas 6–9** on the 3-dimensional hypercube `Q_3`. -/
theorem witness_appendix_lemmas :
    (∀ a b : Fin 3 → Bool, (hypercubeGraph 3).Adj a b →
      IsGraphConvex (hypercubeGraph 3) (closerSet (hypercubeGraph 3) a b)) ∧
    (rescaledGraph (hypercubeGraph 3) 2).IsBipartite ∧
    IsGraphConvex (addPendant (hypercubeGraph 3) (fun _ ↦ false))
      (insert none (Option.some '' closerSet (hypercubeGraph 3) (fun _ ↦ false)
        (Function.update (fun _ ↦ false) 0 true))) ∧
    IsGraphConvex (rescaledGraph (hypercubeGraph 3) 2)
      (rescaledSet (hypercubeGraph 3) 2
        (closerSet (hypercubeGraph 3) (fun _ ↦ false)
          (Function.update (fun _ ↦ false) 0 true))) := by
  have hconn := SimpleGraph.connected_hypercubeGraph 3
  have hL1 := hypercubeGraph_isL1Graph 3
  have hadj : (hypercubeGraph 3).Adj (fun _ ↦ false)
      (Function.update (fun _ ↦ false) 0 true) :=
    SimpleGraph.adj_hypercubeGraph_update (fun _ ↦ false) 0 (by decide)
  have hconv : IsGraphConvex (hypercubeGraph 3)
      (closerSet (hypercubeGraph 3) (fun _ ↦ false)
        (Function.update (fun _ ↦ false) 0 true)) :=
    lemma6_closerSet_convex_of_isL1Graph hconn hL1 hadj
  have hmem : (fun _ : Fin 3 ↦ false) ∈
      closerSet (hypercubeGraph 3) (fun _ ↦ false)
        (Function.update (fun _ ↦ false) 0 true) := by
    rw [mem_closerSet, SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    norm_num
  refine ⟨fun a b hab ↦ lemma6_closerSet_convex_of_isL1Graph hconn hL1 hab,
    lemma7_rescaledGraph_isBipartite (hypercubeGraph 3) (by norm_num) ⟨1, rfl⟩,
    lemma8_isGraphConvex_addPendant hconn hconv hmem,
    (lemma9_isGraphConvex_iff_rescaled hconn (by norm_num) _).mp hconv⟩

/-- Standing-hypothesis non-vacuity witness for the **Case-2 refutations**: `counterexampleGraph`
(`K_{2,3} + (2, 3)` on `Fin 5`) is a nontrivial finite connected graph (5 vertices, at least one
edge and one non-edge) with every edge half-space convex, yet is not an `ℓ₁`-graph. -/
theorem witness_counterexampleGraph_nonvacuous :
    Fintype.card (Fin 5) = 5 ∧
    counterexampleGraph.Connected ∧
    counterexampleGraph.Adj 0 2 ∧
    (0 : Fin 5) ≠ 1 ∧ ¬ counterexampleGraph.Adj 0 1 ∧
    (∀ a b : Fin 5, counterexampleGraph.Adj a b →
      IsGraphConvex counterexampleGraph (closerSet counterexampleGraph a b)) ∧
    ¬ IsL1Graph counterexampleGraph := by
  refine ⟨Fintype.card_fin 5, counterexampleGraph_connected, ?_, by decide, ?_,
    counterexampleGraph_all_closerSet_convex, counterexampleGraph_not_isL1Graph⟩
  · rw [counterexampleGraph_adj_iff]; decide
  · rw [counterexampleGraph_adj_iff]; decide

end Papers.arxiv_1810_12808

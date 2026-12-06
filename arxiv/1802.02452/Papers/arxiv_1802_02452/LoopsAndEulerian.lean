module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunice Gogo Mphako-Banda, Johan Kok, Sudev
   Naduvath, "Some Properties of Fibonacci-Sum Set-Graphs", arXiv:1802.02452 (v1),
   https://arxiv.org/abs/1802.02452. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_02452.Defs
public import PaperLib.Combinatorics.Graph.Eulerian
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import Mathlib.Data.List.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loop Counts, Loop Sequence, Even Degrees, and Eulerianity

This module formalizes the loop-count, degree-parity, and Eulerianity theorems for the
Fibonacci-sum set-graph $G^F_{A^{(n)}}$ from Mphako-Banda, Kok, and Naduvath
(*Some Properties of Fibonacci-Sum Set-Graphs*, `arXiv:1802.02452v1`) under standard Lean axioms:

* `fibLoopCount_lt_of_ne_topFibVertex` and `existsUnique_max_loop_vertex`: Lemma 2.4
  (`Lem-2.4`), showing that $v_{2^n-1, 1} \mapsto A^{(n)}$ is the unique vertex of
  $G^F_{A^{(n)}}$ attaining the maximum loop count $\varepsilon(G^F_n)$.
* `even_fib_succ_sub_four_mul_div_three`, `theorem2_5_closed_form`, and
  `theorem2_5_boundary_counterexample`: Theorem 2.5 (`main.tex:281-290`, via Corollary 16 of
  Arman--Gunderson--Li), establishing the closed-form formula for $l(v_{2^n-1, 1})$ on each
  half-open Fibonacci interval $[f_k, f_{k+1})$ ($k \ge 2$), together with a boundary
  counterexample at $n = f_{k+1}$ ($n = 2, k = 2$).
* `expectedLoopValues` and `loopSequence_contains_expectedLoopValues`: Theorem 2.6
  (`Thm-2.6`), proving that every entry of
  $\mathcal{L}_n = (\varepsilon(G^F_1), \dots, \varepsilon(G^F_n))$ appears in the loop sequence
  of $G^F_{A^{(n)}}$.
* `fibonacciSumSetGraph_degree_eq`, `fibonacciSumSetGraph_even_degree`, and
  `fibonacciSumSetGraph_isEven`: Theorem 2.7 (`Thm-2.7`), computing the exact degree of
  every vertex in $G^F_{A^{(n)}}$ and proving that all vertex degrees are even.
* `fibonacciSumSetGraph_hasEulerianCircuit`: Corollary 2.8 (`Cor-2.8`), proving that
  $G^F_{A^{(n)}}$ admits an Eulerian circuit for every $n \ge 1$.

## Source correspondence

* Lemma 2.4 (`Lem-2.4`, `main.tex:265-270`): `fibLoopCount_lt_of_ne_topFibVertex`,
  `existsUnique_max_loop_vertex`.
* Theorem 2.5 (`main.tex:281-290` & `[AGL]` Corollary 16): `theorem2_5_closed_form`,
  `theorem2_5_boundary_counterexample`.
* Theorem 2.6 (`Thm-2.6`, `main.tex:300-311`): `expectedLoopValues`,
  `expectedLoopValues_def`, `loopSequence_contains_expectedLoopValues`.
* Theorem 2.7 (`Thm-2.7`, `main.tex:313-322`): `fibonacciSumSetGraph_degree_eq`,
  `fibonacciSumSetGraph_even_degree`, `fibonacciSumSetGraph_isEven`.
* Corollary 2.8 (`Cor-2.8`, `main.tex:324-329`):
  `fibonacciSumSetGraph_hasEulerianCircuit`.

## Formalization Notes

Theorem 2.5 (`main.tex:282`) states the range $f_k \le n \le f_{k+1}$ with an inclusive upper
endpoint; at the right boundary $n = f_{k+1}$ (specifically $n = 2, k = 2$), the formula gives
$2$ whereas $l(v_{3,1}) = 1$. `theorem2_5_closed_form` formalizes the corrected half-open
range $f_k \le n < f_{k+1}$, and `theorem2_5_boundary_counterexample` witnesses the discrepancy
at $n = 2, k = 2$; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1802_02452

open Finset Graph

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  have h1 : (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card =
      ∑ x ∈ s, ((if p x then 1 else 0) + (if ¬ p x then 1 else 0)) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [h1]
  trans (∑ _ ∈ s, 1)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : p x <;> simp [hx]
  · simp

/-! ### Lemma 2.4: Unique Vertex with Maximum Loop Count -/

/-- Every vertex $U \neq v_{2^n-1, 1}$ of $G^F_{A^{(n)}}$ has strictly fewer than
$\varepsilon(G^F_n)$ loops (`Lem-2.4`). -/
theorem fibLoopCount_lt_of_ne_topFibVertex {n : ℕ} (hn : 1 ≤ n) {U : FibVertex n}
    (hne : U ≠ topFibVertex n hn) : fibLoopCount n U < fibSumGraphEdgeCount n := by
  have hneU : U.1 ≠ Finset.Icc 1 n := by
    intro heq
    exact hne (Subtype.ext (heq.trans (topFibVertex_val n hn).symm))
  have hssub : U.1 ⊂ Finset.Icc 1 n := Finset.ssubset_iff_subset_ne.mpr ⟨U.2.1, hneU⟩
  obtain ⟨x, hxIcc, hxU⟩ := Finset.exists_of_ssubset hssub
  obtain ⟨u, huU⟩ := U.2.2
  have huIcc : u ∈ Finset.Icc 1 n := U.2.1 huU
  have hx_bounds := Finset.mem_Icc.mp hxIcc
  have hu_bounds := Finset.mem_Icc.mp huIcc
  have hux : u ≠ x := fun h ↦ hxU (h ▸ huU)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨y, hy1, hyn, hxy, hfib⟩ := fibPartner_exists hn2 hx_bounds.1 hx_bounds.2
  let a := min x y
  let b := max x y
  have hab_lt : a < b := by omega
  have hab_fib : IsFib (a + b) := by
    have hsum : a + b = x + y := by omega
    rwa [hsum]
  have hab_Icc : (a, b) ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2)) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hab_lt, hab_fib⟩
  have hab_not_U : (a, b) ∉ (U.1 ×ˢ U.1).filter
      (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2)) := by
    simp only [Finset.mem_filter, Finset.mem_product, not_and]
    intro ⟨haU, hbU⟩ _ _
    rcases le_total x y with hle | hle
    · have ha : a = x := min_eq_left hle
      exact hxU (ha ▸ haU)
    · have hb : b = x := max_eq_left hle
      exact hxU (hb ▸ hbU)
  rw [fibLoopCount_eq_card, fibSumGraphEdgeCount_def]
  refine Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset ?_).mpr ⟨(a, b), hab_Icc, hab_not_U⟩)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨U.2.1 hp.1.1, U.2.1 hp.1.2⟩, hp.2⟩

/-- For $n \ge 1$, $G^F_{A^{(n)}}$ has a unique vertex $U$ with $l(U) = \varepsilon(G^F_n)$,
namely $v_{2^n-1, 1} \mapsto A^{(n)}$ (`Lem-2.4`). -/
theorem existsUnique_max_loop_vertex {n : ℕ} (hn : 1 ≤ n) :
    ∃! U : FibVertex n, fibLoopCount n U = fibSumGraphEdgeCount n := by
  refine ⟨topFibVertex n hn, fibLoopCount_topFibVertex n hn, fun U hU ↦ ?_⟩
  by_contra hne
  have hlt := fibLoopCount_lt_of_ne_topFibVertex hn hne
  omega

/-! ### Theorem 2.5: Closed-Form Formula for $l(v_{2^n-1, 1})$ -/

private theorem fibSumGraphEdgeCount_zero : fibSumGraphEdgeCount 0 = 0 := by
  rw [fibSumGraphEdgeCount_def]
  simp

private theorem fibSumGraphEdgeCount_one : fibSumGraphEdgeCount 1 = 0 := by
  rw [fibSumGraphEdgeCount_def]
  decide

private theorem fibSumGraphEdgeCount_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    fibSumGraphEdgeCount (n + 1) =
      fibSumGraphEdgeCount n + ((Finset.Ioo (n + 1) (2 * (n + 1))).filter IsFib).card := by
  rw [fibSumGraphEdgeCount_def, fibSumGraphEdgeCount_def]
  let S₁ := (Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter
    (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))
  let S₀ := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))
  have hpart : S₁.card = (S₁.filter (fun p ↦ p.2 ≤ n)).card +
      (S₁.filter (fun p ↦ ¬ p.2 ≤ n)).card :=
    (card_filter_add_not S₁ (fun p ↦ p.2 ≤ n)).symm
  have hleft : S₁.filter (fun p ↦ p.2 ≤ n) = S₀ := by
    ext ⟨i, j⟩
    simp only [S₁, S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩⟩, hij, hfib⟩, hjn⟩
      exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, hjn⟩⟩, hij, hfib⟩
    · rintro ⟨⟨⟨hi1, hin⟩, ⟨hj1, hjn⟩⟩, hij, hfib⟩
      exact ⟨⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, hij, hfib⟩, hjn⟩
  have hright : (S₁.filter (fun p ↦ ¬ p.2 ≤ n)).card =
      ((Finset.Ioo (n + 1) (2 * (n + 1))).filter IsFib).card := by
    refine Finset.card_bij (fun p _ ↦ p.1 + (n + 1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Ioo] at hp ⊢
      have hj : j = n + 1 := by omega
      subst hj
      exact ⟨⟨by omega, by omega⟩, hp.1.2.2⟩
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      exact Prod.ext (by omega) (by omega)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
      have hsum : m - (n + 1) + (n + 1) = m := by omega
      have hfib' : IsFib (m - (n + 1) + (n + 1)) := hsum.symm ▸ hm.2
      refine ⟨(m - (n + 1), n + 1), ?_, hsum⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩⟩, by omega, hfib'⟩, by omega⟩
  rw [hpart, hleft, hright]

private theorem fib_step_card_of_ge_three {k n : ℕ} (hk : 3 ≤ k)
    (hlow : Nat.fib k ≤ n) (hhigh : n < Nat.fib (k + 1)) :
    ((Finset.Ioo n (2 * n)).filter IsFib).card =
      if 2 * n ≤ Nat.fib (k + 2) then 1 else 2 := by
  have hk2 : 2 ≤ k - 1 := by omega
  have hrec1 : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
    have h := @Nat.fib_add_two (k - 1)
    have h1 : (k - 1) + 2 = k + 1 := by omega
    have h2 : (k - 1) + 1 = k := by omega
    rw [h1, h2] at h
    omega
  have hlt_prev : Nat.fib (k - 1) < Nat.fib k := by
    have h := Nat.fib_lt_fib_succ hk2
    have h1 : (k - 1) + 1 = k := by omega
    rwa [h1] at h
  have hfk1_lt_2n : Nat.fib (k + 1) < 2 * n := by omega
  have hfk2_gt_n : n < Nat.fib (k + 2) :=
    lt_trans hhigh (Nat.fib_lt_fib_succ (by omega))
  have hfk3_gt_2n : 2 * n < Nat.fib (k + 3) := by
    have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    omega
  split_ifs with hle
  · have hset : (Finset.Ioo n (2 * n)).filter IsFib = {Nat.fib (k + 1)} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioo, isFib_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hnm, hm2n⟩, r, rfl⟩
        have hr_gt : k < r := by
          by_contra hr_le
          have := Nat.fib_mono (show r ≤ k by omega)
          omega
        have hr_lt : r < k + 2 := by
          by_contra hr_ge
          have := Nat.fib_mono (show k + 2 ≤ r by omega)
          omega
        exact congrArg Nat.fib (by omega)
      · rintro rfl
        exact ⟨⟨hhigh, hfk1_lt_2n⟩, k + 1, rfl⟩
    rw [hset, Finset.card_singleton]
  · have hne12 : Nat.fib (k + 1) ≠ Nat.fib (k + 2) :=
      Nat.ne_of_lt (Nat.fib_lt_fib_succ (by omega))
    have hset : (Finset.Ioo n (2 * n)).filter IsFib = {Nat.fib (k + 1), Nat.fib (k + 2)} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioo, isFib_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hnm, hm2n⟩, r, rfl⟩
        have hr_gt : k < r := by
          by_contra hr_le
          have := Nat.fib_mono (show r ≤ k by omega)
          omega
        have hr_lt : r < k + 3 := by
          by_contra hr_ge
          have := Nat.fib_mono (show k + 3 ≤ r by omega)
          omega
        rcases (show r = k + 1 ∨ r = k + 2 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨hhigh, hfk1_lt_2n⟩, k + 1, rfl⟩
        · exact ⟨⟨hfk2_gt_n, by omega⟩, k + 2, rfl⟩
    rw [hset, Finset.card_pair hne12]

private theorem four_mul_div_three_le_fib_succ :
    ∀ k : ℕ, 6 ≤ k → 4 * (k + 1) / 3 ≤ Nat.fib k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | rfl | hk9
    · decide
    · decide
    · decide
    · have hih := ih (k - 3) (by omega) (by omega)
      have hfib3 : Nat.fib k = 2 * Nat.fib (k - 2) + Nat.fib (k - 3) := by
        have h1 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
          have h := @Nat.fib_add_two (k - 2)
          have ha : (k - 2) + 2 = k := by omega
          have hb : (k - 2) + 1 = k - 1 := by omega
          rw [ha, hb] at h
          exact h
        have h2 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) := by
          have h := @Nat.fib_add_two (k - 3)
          have ha : (k - 3) + 2 = k - 1 := by omega
          have hb : (k - 3) + 1 = k - 2 := by omega
          rw [ha, hb] at h
          exact h
        omega
      have h13 : Nat.fib 7 ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
      have hf7 : Nat.fib 7 = 13 := by decide
      have hk3_eq : k - 3 + 1 = k - 2 := by omega
      rw [hk3_eq] at hih
      omega

/-- Parity invariance along the Fibonacci interval index: $(f_k + 1) - \lfloor 4(k+1)/3 \rfloor$ is
even for every $k \in \mathbb{N}$. -/
theorem even_fib_succ_sub_four_mul_div_three (k : ℕ) :
    Even ((Nat.fib k + 1) - 4 * (k + 1) / 3) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · have hk9_eq : k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 9 := by omega
      have hlt : k + 6 < k + 9 := by omega
      rw [hk9_eq]
      have hih := ih (k + 6) hlt
      have hfib3 : Nat.fib (k + 9) = 2 * Nat.fib (k + 7) + Nat.fib (k + 6) := by
        have h1 : Nat.fib (k + 9) = Nat.fib (k + 7) + Nat.fib (k + 8) := Nat.fib_add_two
        have h2 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
        omega
      have hge := four_mul_div_three_le_fib_succ (k + 6) (by omega)
      obtain ⟨m, hm⟩ := hih
      refine ⟨m + Nat.fib (k + 7) - 2, ?_⟩
      omega

private theorem fib_succ_parity_mod_three (m : ℕ) :
    Nat.fib (3 * m + 2) % 2 = 1 ∧
      Nat.fib (3 * m + 3) % 2 = 0 ∧
      Nat.fib (3 * m + 4) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    have ha : Nat.fib (3 * (m + 1) + 2) = Nat.fib (3 * m + 3) + Nat.fib (3 * m + 4) := by
      have h := @Nat.fib_add_two (3 * m + 3)
      have h1 : (3 * m + 3) + 2 = 3 * (m + 1) + 2 := by omega
      have h2' : (3 * m + 3) + 1 = 3 * m + 4 := by omega
      rw [h1, h2'] at h
      exact h
    have hb : Nat.fib (3 * (m + 1) + 3) =
        Nat.fib (3 * m + 4) + Nat.fib (3 * (m + 1) + 2) := by
      have h := @Nat.fib_add_two (3 * m + 4)
      have h1 : (3 * m + 4) + 2 = 3 * (m + 1) + 3 := by omega
      have h2' : (3 * m + 4) + 1 = 3 * (m + 1) + 2 := by omega
      rw [h1, h2'] at h
      exact h
    have hc : Nat.fib (3 * (m + 1) + 4) =
        Nat.fib (3 * (m + 1) + 2) + Nat.fib (3 * (m + 1) + 3) := by
      have h := @Nat.fib_add_two (3 * (m + 1) + 2)
      have h1 : (3 * (m + 1) + 2) + 2 = 3 * (m + 1) + 4 := by omega
      have h2' : (3 * (m + 1) + 2) + 1 = 3 * (m + 1) + 3 := by omega
      rw [h1, h2'] at h
      exact h
    omega

private theorem fib_small_step_bound {k m : ℕ} (hk : 3 ≤ k) (hlow : Nat.fib k ≤ m) :
    (4 * (k + 1) / 3) / 2 ≤ m + (Nat.fib k + 1) / 2 := by
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | hk6
  · have h1 : (4 * (3 + 1) / 3) / 2 = 2 := by decide
    have h2 : (Nat.fib 3 + 1) / 2 = 1 := by decide
    have h3 : Nat.fib 3 = 2 := by decide
    omega
  · have h1 : (4 * (4 + 1) / 3) / 2 = 3 := by decide
    have h2 : (Nat.fib 4 + 1) / 2 = 2 := by decide
    have h3 : Nat.fib 4 = 3 := by decide
    omega
  · have h1 : (4 * (5 + 1) / 3) / 2 = 4 := by decide
    have h2 : (Nat.fib 5 + 1) / 2 = 3 := by decide
    have h3 : Nat.fib 5 = 5 := by decide
    omega
  · have hlin := four_mul_div_three_le_fib_succ k hk6
    omega

private theorem fib_large_step_bound {k m : ℕ} (hk : 3 ≤ k) (hlow : Nat.fib k ≤ m) :
    (4 * (k + 1) / 3) / 2 + Nat.fib (k + 2) / 2 ≤ 2 * m + (Nat.fib k + 1) / 2 := by
  have hfib2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hfk1_le : Nat.fib (k + 1) ≤ 2 * m := by
    have hrec : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
      have h := @Nat.fib_add_two (k - 1)
      have ha : (k - 1) + 2 = k + 1 := by omega
      have hb : (k - 1) + 1 = k := by omega
      rw [ha, hb] at h
      omega
    have hmono : Nat.fib (k - 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
    omega
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | hk6
  · have h1 : (4 * (3 + 1) / 3) / 2 + Nat.fib (3 + 2) / 2 = 4 := by decide
    have h2 : (Nat.fib 3 + 1) / 2 = 1 := by decide
    have h3 : Nat.fib 3 = 2 := by decide
    omega
  · have h1 : (4 * (4 + 1) / 3) / 2 + Nat.fib (4 + 2) / 2 = 7 := by decide
    have h2 : (Nat.fib 4 + 1) / 2 = 2 := by decide
    have h3 : Nat.fib 4 = 3 := by decide
    omega
  · have h1 : (4 * (5 + 1) / 3) / 2 + Nat.fib (5 + 2) / 2 = 10 := by decide
    have h2 : (Nat.fib 5 + 1) / 2 = 3 := by decide
    have h3 : Nat.fib 5 = 5 := by decide
    omega
  · have hlin := four_mul_div_three_le_fib_succ k hk6
    omega

private theorem fib_boundary_step_arith {k : ℕ} (hk : 3 ≤ k) :
    Nat.fib (k + 1) + (Nat.fib (k + 1) + 1) / 2 - (4 * (k + 2) / 3) / 2 =
      (2 * (Nat.fib (k + 1) - 1) + (Nat.fib k + 1) / 2 - (4 * (k + 1) / 3) / 2 -
        Nat.fib (k + 2) / 2) + 1 := by
  have hfib2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hfib_pos : 2 ≤ Nat.fib (k + 1) := by
    have : Nat.fib 4 ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
    have hf4 : Nat.fib 4 = 3 := by decide
    omega
  have hge_k : (4 * (k + 1) / 3) / 2 ≤ Nat.fib k + (Nat.fib k + 1) / 2 :=
    fib_small_step_bound hk le_rfl
  have hge_k1 : (4 * (k + 2) / 3) / 2 ≤ Nat.fib (k + 1) + (Nat.fib (k + 1) + 1) / 2 :=
    fib_small_step_bound (by omega) le_rfl
  have hfib_lt : Nat.fib k < Nat.fib (k + 1) := by
    have h := @Nat.fib_add_two (k - 1)
    have ha : (k - 1) + 2 = k + 1 := by omega
    have hb : (k - 1) + 1 = k := by omega
    rw [ha, hb] at h
    have hpos : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
    omega
  obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 :=
    ⟨k / 3, by omega⟩
  · have hm1 : 1 ≤ m := by omega
    have hfib0 : Nat.fib (3 * m) % 2 = 0 := by
      have h := fib_succ_parity_mod_three (m - 1)
      have hb : 3 * (m - 1) + 3 = 3 * m := by omega
      rw [hb] at h
      exact h.2.1
    have hfib1 : Nat.fib (3 * m + 1) % 2 = 1 := by
      have h := fib_succ_parity_mod_three (m - 1)
      have hc : 3 * (m - 1) + 4 = 3 * m + 1 := by omega
      rw [hc] at h
      exact h.2.2
    have hfib2' : Nat.fib (3 * m + 2) % 2 = 1 := (fib_succ_parity_mod_three m).1
    have hd1 : 4 * (3 * m + 1) / 3 = 4 * m + 1 := by omega
    have hd2 : 4 * (3 * m + 2) / 3 = 4 * m + 2 := by omega
    rw [hd1] at hge_k ⊢
    rw [hd2] at hge_k1 ⊢
    generalize ha : Nat.fib (3 * m) = a, hb : Nat.fib (3 * m + 1) = b,
      hc : Nat.fib (3 * m + 2) = c at *
    have hmonus : (4 * m + 1) / 2 ≤ 2 * (b - 1) := by omega
    omega
  · have hcur := fib_succ_parity_mod_three m
    have e1 : 3 * m + 1 + 1 = 3 * m + 2 := by omega
    have e2 : 3 * m + 1 + 2 = 3 * m + 3 := by omega
    rw [e1] at hfib_pos hfib_lt
    rw [e1, e2] at hfib2 hge_k1 ⊢
    have hd1 : 4 * (3 * m + 2) / 3 = 4 * m + 2 := by omega
    have hd2 : 4 * (3 * m + 3) / 3 = 4 * m + 4 := by omega
    rw [hd1] at hge_k ⊢
    rw [hd2] at hge_k1 ⊢
    generalize ha : Nat.fib (3 * m + 1) = a, hb : Nat.fib (3 * m + 2) = b,
      hc : Nat.fib (3 * m + 3) = c at *
    have hmonus : (4 * m + 2) / 2 ≤ 2 * (b - 1) := by omega
    omega
  · have hcur := fib_succ_parity_mod_three m
    have e1 : 3 * m + 2 + 1 = 3 * m + 3 := by omega
    have e2 : 3 * m + 2 + 2 = 3 * m + 4 := by omega
    rw [e1] at hfib_pos hfib_lt
    rw [e1, e2] at hfib2 hge_k1 ⊢
    have hd1 : 4 * (3 * m + 3) / 3 = 4 * m + 4 := by omega
    have hd2 : 4 * (3 * m + 4) / 3 = 4 * m + 5 := by omega
    rw [hd1] at hge_k ⊢
    rw [hd2] at hge_k1 ⊢
    generalize ha : Nat.fib (3 * m + 2) = a, hb : Nat.fib (3 * m + 3) = b,
      hc : Nat.fib (3 * m + 4) = c at *
    have hmonus : (4 * m + 4) / 2 ≤ 2 * (b - 1) := by omega
    omega

private theorem fibSumGraphEdgeCount_closed_form {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hlow : Nat.fib k ≤ n) (hhigh : n < Nat.fib (k + 1)) :
    fibSumGraphEdgeCount n =
      if 2 * n ≤ Nat.fib (k + 2) then
        n + (Nat.fib k + 1) / 2 - (4 * (k + 1) / 3) / 2
      else
        2 * n + (Nat.fib k + 1) / 2 - (4 * (k + 1) / 3) / 2 - Nat.fib (k + 2) / 2 := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have hk2 : k = 2 := by
      by_contra hne
      have : Nat.fib 3 ≤ Nat.fib k := Nat.fib_mono (by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      omega
    subst hk2
    rw [fibSumGraphEdgeCount_one]
    decide
  | succ m hm ih =>
    have hsucc := fibSumGraphEdgeCount_succ_eq hm
    by_cases hlow_m : Nat.fib k ≤ m
    · have hk3 : 3 ≤ k := by
        by_contra hlt
        have hk2 : k = 2 := by omega
        subst hk2
        have hf2 : Nat.fib 2 = 1 := by decide
        have hf3 : Nat.fib (2 + 1) = 2 := by decide
        omega
      have hm_lt : m < Nat.fib (k + 1) := lt_trans (Nat.lt_add_one m) hhigh
      have hstep := fib_step_card_of_ge_three hk3 hlow hhigh
      have hih := ih hk hlow_m hm_lt
      rw [hsucc, hstep, hih]
      split_ifs at hih ⊢ with h1 h2
      · have hle_bound := fib_small_step_bound hk3 hlow_m
        omega
      · have hle_bound := fib_small_step_bound hk3 hlow_m
        omega
      · omega
      · have hle_bound := fib_large_step_bound hk3 hlow_m
        omega
    · have hm_eq : m + 1 = Nat.fib k := by omega
      have hk3 : 3 ≤ k := by
        by_contra hlt
        have hk2 : k = 2 := by omega
        have hm_one : m + 1 = 1 := by
          rw [hk2] at hm_eq
          exact hm_eq.trans (by decide)
        omega
      have h2n_le : 2 * (m + 1) ≤ Nat.fib (k + 2) := by
        have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
        have h2 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
        omega
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h2n_le hnot)]
      have hf3 : Nat.fib 3 = 2 := by decide
      rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [hsucc, fibSumGraphEdgeCount_one]
        decide
      · have hm2 : m = 2 := by
          have hf4 : Nat.fib 4 = 3 := by decide
          omega
        subst hm2
        have h2 : fibSumGraphEdgeCount 2 = 1 := by
          rw [fibSumGraphEdgeCount_def]
          decide
        rw [hsucc, h2]
        decide
      · obtain ⟨k', hk'2, hlow', hhigh'⟩ := exists_fib_interval hm
        have hk'_eq : k' = k - 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : Nat.fib (k' + 1) ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
            have hrec : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
              have h := @Nat.fib_add_two (k - 2)
              have ha : (k - 2) + 2 = k := by omega
              have hb : (k - 2) + 1 = k - 1 := by omega
              rw [ha, hb] at h
              omega
            have hpos : 1 ≤ Nat.fib (k - 2) := Nat.fib_pos.mpr (by omega)
            omega
          · have : Nat.fib k ≤ Nat.fib k' := Nat.fib_mono (by omega)
            omega
        subst hk'_eq
        have hk_succ : (k - 1) + 1 = k := by omega
        have hk_succ2 : (k - 1) + 2 = k + 1 := by omega
        have hstep := fib_step_card_of_ge_three hk3 hlow hhigh
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h2n_le hnot)] at hstep
        have hih := ih hk'2 hlow' hhigh'
        rw [hk_succ, hk_succ2] at hih
        rw [hk_succ] at hhigh'
        have hle_prev : Nat.fib (k + 1) ≤ 2 * m := by
          have h1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
            have h := @Nat.fib_add_two (k - 1)
            rw [hk_succ2, hk_succ] at h
            exact h
          have h2 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) := by
            have h := @Nat.fib_add_two (k - 3)
            have ha : (k - 3) + 2 = k - 1 := by omega
            have hb : (k - 3) + 1 = k - 2 := by omega
            rw [ha, hb] at h
            exact h
          have h3 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
            have h := @Nat.fib_add_two (k - 2)
            have ha : (k - 2) + 2 = k := by omega
            have hb : (k - 2) + 1 = k - 1 := by omega
            rw [ha, hb] at h
            exact h
          have hpos : 2 ≤ Nat.fib (k - 2) := by
            have : Nat.fib 3 ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
            have hf3' : Nat.fib 3 = 2 := by decide
            omega
          rw [h1, h3, h2]
          rw [h3, h2] at hm_eq
          omega
        have hbarith := fib_boundary_step_arith (by omega : 3 ≤ k - 1)
        rw [hk_succ, hk_succ2] at hbarith
        have hm_val : m = Nat.fib k - 1 := by omega
        rw [hsucc, hstep, hih]
        split_ifs at hih ⊢
        · omega
        · rw [hm_eq, hm_val]
          exact hbarith.symm

/-- **Theorem 2.5** (`main.tex:281-290`, corrected to $f_k \le n < f_{k+1}$): closed-form
formula for the maximum loop count $l(v_{2^n-1, 1}) = \varepsilon(G^F_n)$. -/
theorem theorem2_5_closed_form {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hlow : Nat.fib k ≤ n) (hhigh : n < Nat.fib (k + 1)) :
    fibLoopCount n (topFibVertex n hn) =
      if 2 * n ≤ Nat.fib (k + 2) then
        n + (Nat.fib k + 1) / 2 - (4 * (k + 1) / 3) / 2
      else
        2 * n + (Nat.fib k + 1) / 2 - (4 * (k + 1) / 3) / 2 - Nat.fib (k + 2) / 2 := by
  rw [fibLoopCount_topFibVertex n hn]
  exact fibSumGraphEdgeCount_closed_form hn hk hlow hhigh

/-- Boundary counterexample to the inclusive upper inequality $f_k \le n \le f_{k+1}$ stated in
Theorem 2.5 (`main.tex:282`): at $n = 2, k = 2$, $f_2 \le 2 \le f_3$ holds and $2 > f_4 / 2$, yet
$l(v_{3, 1}) = 1 \neq 2$. -/
theorem theorem2_5_boundary_counterexample :
    Nat.fib 2 ≤ 2 ∧ 2 ≤ Nat.fib 3 ∧
      Nat.fib 4 / 2 < 2 ∧
      fibLoopCount 2 (topFibVertex 2 (by omega)) = 1 ∧
      2 * 2 + (Nat.fib 2 + 1) / 2 - (4 * (2 + 1) / 3) / 2 - Nat.fib 4 / 2 = 2 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  rw [fibLoopCount_topFibVertex 2 (by omega), fibSumGraphEdgeCount_def]
  decide

/-! ### Theorem 2.6: Loop Sequence Contains $\mathcal{L}_n$ -/

/-- The list $\mathcal{L}_n = (\varepsilon(G^F_1), \dots, \varepsilon(G^F_n))$ of expected loop
counts realized by the initial-segment vertices $v_{m, 1} \mapsto \{1, \dots, m\}$. -/
def expectedLoopValues (n : ℕ) : List ℕ :=
  (List.Ico 1 (n + 1)).map fibSumGraphEdgeCount

/-- Defining equation for `expectedLoopValues`. -/
theorem expectedLoopValues_def (n : ℕ) :
    expectedLoopValues n = (List.Ico 1 (n + 1)).map fibSumGraphEdgeCount := by
  rfl

/-- **Theorem 2.6** (`Thm-2.6`): for $n \ge 1$ and any vertex listing `vs` of
$G^F_{A^{(n)}}$, every entry of $\mathcal{L}_n$ appears at least once in
`loopSequence (fibonacciSumSetGraph n) vs`. -/
theorem loopSequence_contains_expectedLoopValues {n : ℕ} (_hn : 1 ≤ n)
    (vs : List (FibVertex n)) (hvs : ∀ U : FibVertex n, U ∈ vs) :
    ∀ c ∈ expectedLoopValues n, c ∈ loopSequence (fibonacciSumSetGraph n) vs := by
  intro c hc
  rw [expectedLoopValues_def, List.mem_map] at hc
  obtain ⟨m, hmIco, rfl⟩ := hc
  rw [List.Ico.mem] at hmIco
  have hm1 : 1 ≤ m := hmIco.1
  have hmn : m ≤ n := by omega
  let U := initFibVertex n m hm1 hmn
  rw [loopSequence_def, List.mem_map]
  refine ⟨U, hvs U, ?_⟩
  rw [← fibLoopCount_def, fibLoopCount_initFibVertex n m hm1 hmn]

/-! ### Theorem 2.7: All Vertex Degrees Are Even -/

private def containElementEquiv {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    {W : FibVertex n // j ∈ W.1} ≃ Finset ((Finset.Icc 1 n).erase j) where
  toFun W := (W.1.1.erase j).subtype (· ∈ (Finset.Icc 1 n).erase j)
  invFun S :=
    ⟨⟨insert j (S.map ⟨Subtype.val, Subtype.val_injective⟩),
      by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hj
        · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxS
          exact (Finset.mem_erase.mp y.2).2,
      ⟨j, Finset.mem_insert_self j _⟩⟩,
      Finset.mem_insert_self j _⟩
  left_inv W := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | ⟨y, ⟨_, hyW⟩, rfl⟩)
      · exact W.2
      · exact hyW
    · intro hxW
      by_cases hxj : x = j
      · exact Or.inl hxj
      · exact Or.inr ⟨⟨x, Finset.mem_erase.mpr ⟨hxj, W.1.2.1 hxW⟩⟩, ⟨hxj, hxW⟩, rfl⟩
  right_inv S := by
    ext ⟨x, hx⟩
    have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
    constructor
    · intro h
      rw [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert, Finset.mem_map] at h
      rcases h with ⟨_, hxj' | ⟨y, hyS, hyx⟩⟩
      · exact absurd hxj' hxj
      · have hy : y = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← hy]
    · intro h
      rw [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert, Finset.mem_map]
      exact ⟨hxj, Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩

private theorem card_fibVertex_containing {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 n) :
    ((Finset.univ : Finset (FibVertex n)).filter (fun W ↦ j ∈ W.1)).card = 2 ^ (n - 1) := by
  have h1 : ((Finset.univ : Finset (FibVertex n)).filter (fun W ↦ j ∈ W.1)).card =
      Fintype.card {W : FibVertex n // j ∈ W.1} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr (containElementEquiv hj), Fintype.card_finset,
    Fintype.card_coe, Finset.card_erase_of_mem hj, Nat.card_Icc]
  have hsub : n + 1 - 1 - 1 = n - 1 := by omega
  rw [hsub]

private theorem nonloopIncidenceCount_fibonacciSumSetGraph {n : ℕ} (hn : 1 ≤ n)
    (U : FibVertex n) :
    (fibonacciSumSetGraph n).nonloopIncidenceCount U =
      (((U.1 ×ˢ Finset.Icc 1 n).filter
          (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∉ U.1)).card) * 2 ^ (n - 1) +
        (((U.1 ×ˢ Finset.Icc 1 n).filter
          (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∈ U.1)).card) * (2 ^ (n - 1) - 1) := by
  let P_out := (U.1 ×ˢ Finset.Icc 1 n).filter
    (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∉ U.1)
  let P_in := (U.1 ×ˢ Finset.Icc 1 n).filter
    (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∈ U.1)
  let T_out := P_out.biUnion fun p ↦
    ((Finset.univ : Finset (FibVertex n)).filter (fun W ↦ p.2 ∈ W.1)).image
      (fun W ↦ s((U, p.1), (W, p.2)))
  let T_in := P_in.biUnion fun p ↦
    (((Finset.univ : Finset (FibVertex n)).filter (fun W ↦ p.2 ∈ W.1)).erase U).image
      (fun W ↦ s((U, p.1), (W, p.2)))
  have hinc : ∀ e : FibSetEdge n,
      e ∈ (fibonacciSumSetGraph n).incidenceSet U ↔
        ∃ W : FibVertex n, ∃ i j : ℕ,
          i ∈ U.1 ∧ j ∈ W.1 ∧ i ≠ j ∧ IsFib (i + j) ∧ e = s((U, i), (W, j)) := fun e ↦
    ⟨fun ⟨W, h⟩ ↦ ⟨W, fibonacciSumSetGraph_isLink.mp h⟩,
      fun ⟨W, h⟩ ↦ ⟨W, fibonacciSumSetGraph_isLink.mpr h⟩⟩
  have hloop : ∀ e : FibSetEdge n,
      e ∈ (fibonacciSumSetGraph n).loopSet U ↔
        ∃ i j : ℕ, i ∈ U.1 ∧ j ∈ U.1 ∧ i ≠ j ∧ IsFib (i + j) ∧ e = s((U, i), (U, j)) := fun e ↦
    ⟨fun h ↦ fibonacciSumSetGraph_isLoopAt_iff.mp h,
      fun h ↦ fibonacciSumSetGraph_isLoopAt_iff.mpr h⟩
  have hset : (fibonacciSumSetGraph n).incidenceSet U \
      (fibonacciSumSetGraph n).loopSet U =
      ((T_out ∪ T_in : Finset (FibSetEdge n)) : Set (FibSetEdge n)) := by
    ext e
    simp only [Set.mem_sdiff, hinc, hloop, Finset.mem_coe, Finset.mem_union, T_out, T_in,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, P_out, P_in, Finset.mem_product]
    constructor
    · rintro ⟨⟨W, i, j, hi, hj, hne, hfib, rfl⟩, hnotloop⟩
      have hWU : W ≠ U := fun hWU ↦ hnotloop ⟨i, j, hi, hWU ▸ hj, hne, hfib,
        congrArg (fun X ↦ s((U, i), (X, j))) hWU⟩
      by_cases hjU : j ∈ U.1
      · right
        exact ⟨(i, j), ⟨⟨hi, W.2.1 hj⟩, hne, hfib, hjU⟩, W, ⟨hWU, hj⟩, rfl⟩
      · left
        exact ⟨(i, j), ⟨⟨hi, W.2.1 hj⟩, hne, hfib, hjU⟩, W, hj, rfl⟩
    · rintro (⟨⟨i, j⟩, ⟨⟨hi, _⟩, hne, hfib, hjU⟩, W, hjW, rfl⟩ |
          ⟨⟨i, j⟩, ⟨⟨hi, _⟩, hne, hfib, _⟩, W, ⟨hWU, hjW⟩, rfl⟩)
      · have hWU : W ≠ U := fun h ↦ hjU (h ▸ hjW)
        refine ⟨⟨W, i, j, hi, hjW, hne, hfib, rfl⟩, ?_⟩
        rintro ⟨i', j', _, _, _, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hWU (Prod.mk.inj h2).1
        · exact hWU (Prod.mk.inj h2).1
      · refine ⟨⟨W, i, j, hi, hjW, hne, hfib, rfl⟩, ?_⟩
        rintro ⟨i', j', _, _, _, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hWU (Prod.mk.inj h2).1
        · exact hWU (Prod.mk.inj h2).1
  have hdisj : Disjoint T_out T_in := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [T_out, T_in, P_out, P_in, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at he1 he2
    obtain ⟨⟨i₁, j₁⟩, ⟨_, _, _, hj₁⟩, W₁, hj₁W, rfl⟩ := he1
    obtain ⟨⟨i₂, j₂⟩, ⟨_, _, _, hj₂⟩, W₂, ⟨_, _⟩, heq⟩ := he2
    have hW₁U : W₁ ≠ U := fun h ↦ hj₁ (h ▸ hj₁W)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hj₁ ((Prod.mk.inj h2).2 ▸ hj₂)
    · exact hW₁U (Prod.mk.inj h1).1.symm
  have hout_card : T_out.card = P_out.card * 2 ^ (n - 1) := by
    rw [Finset.card_biUnion]
    · trans (∑ p ∈ P_out, 2 ^ (n - 1))
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := Finset.mem_filter.mp hp
        have hjIcc : p.2 ∈ Finset.Icc 1 n := (Finset.mem_product.mp hp'.1).2
        rw [Finset.card_image_of_injOn, card_fibVertex_containing hn hjIcc]
        intro W₁ hW₁ W₂ _ h
        have hjW₁ : p.2 ∈ W₁.1 := (Finset.mem_filter.mp hW₁).2
        have hW₁U : W₁ ≠ U := fun heq ↦ hp'.2.2.2 (heq ▸ hjW₁)
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (Prod.mk.inj h2).1
        · exact absurd (Prod.mk.inj h2).1 hW₁U
      · simp
    · intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      obtain ⟨W₁, hj₁W, rfl⟩ := he1
      obtain ⟨W₂, _, heq⟩ := he2
      have hp₁' := Finset.mem_filter.mp hp₁
      have hW₁U : W₁ ≠ U := fun h ↦ hp₁'.2.2.2 (h ▸ hj₁W)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hne (Prod.ext (Prod.mk.inj h1).2.symm (Prod.mk.inj h2).2.symm)
      · exact hW₁U (Prod.mk.inj h1).1.symm
  have hin_card : T_in.card = P_in.card * (2 ^ (n - 1) - 1) := by
    rw [Finset.card_biUnion]
    · trans (∑ p ∈ P_in, (2 ^ (n - 1) - 1))
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := Finset.mem_filter.mp hp
        have hjIcc : p.2 ∈ Finset.Icc 1 n := (Finset.mem_product.mp hp'.1).2
        have hUmem : U ∈ (Finset.univ : Finset (FibVertex n)).filter (fun W ↦ p.2 ∈ W.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ U, hp'.2.2.2⟩
        rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hUmem,
          card_fibVertex_containing hn hjIcc]
        intro W₁ hW₁ W₂ _ h
        have hW₁U : W₁ ≠ U := (Finset.mem_erase.mp hW₁).1
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (Prod.mk.inj h2).1
        · exact absurd (Prod.mk.inj h2).1 hW₁U
      · simp
    · intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and] at he1 he2
      obtain ⟨W₁, ⟨hW₁U, _⟩, rfl⟩ := he1
      obtain ⟨W₂, ⟨_, _⟩, heq⟩ := he2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hne (Prod.ext (Prod.mk.inj h1).2.symm (Prod.mk.inj h2).2.symm)
      · exact hW₁U (Prod.mk.inj h1).1.symm
  rw [(fibonacciSumSetGraph n).nonloopIncidenceCount_def, hset, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hdisj, hout_card, hin_card]

private theorem card_in_pairs_eq_two_mul_fibLoopCount (n : ℕ) (U : FibVertex n) :
    ((U.1 ×ˢ Finset.Icc 1 n).filter
        (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∈ U.1)).card =
      2 * fibLoopCount n U := by
  let P_in := (U.1 ×ˢ Finset.Icc 1 n).filter
    (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∈ U.1)
  have hpart : P_in.card = (P_in.filter (fun p ↦ p.1 < p.2)).card +
      (P_in.filter (fun p ↦ ¬ p.1 < p.2)).card :=
    (card_filter_add_not P_in (fun p ↦ p.1 < p.2)).symm
  have hlt : P_in.filter (fun p ↦ p.1 < p.2) =
      (U.1 ×ˢ U.1).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2)) := by
    ext ⟨i, j⟩
    simp only [P_in, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hiU, _⟩, _, hfib, hjU⟩, hlt⟩
      exact ⟨⟨hiU, hjU⟩, hlt, hfib⟩
    · rintro ⟨⟨hiU, hjU⟩, hlt, hfib⟩
      exact ⟨⟨⟨hiU, U.2.1 hjU⟩, Nat.ne_of_lt hlt, hfib, hjU⟩, hlt⟩
  have hgt : (P_in.filter (fun p ↦ ¬ p.1 < p.2)).card =
      ((U.1 ×ˢ U.1).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [P_in, Finset.mem_filter, Finset.mem_product] at hp ⊢
      have hfib_ji : IsFib (j + i) := by
        have hcomm : j + i = i + j := Nat.add_comm j i
        rw [hcomm]
        exact hp.1.2.2.1
      exact ⟨⟨hp.1.2.2.2, hp.1.1.1⟩, by omega, hfib_ji⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro ⟨i, j⟩ hp
      simp only [P_in, Finset.mem_filter, Finset.mem_product] at hp ⊢
      have hfib_ji : IsFib (j + i) := by
        have hcomm : j + i = i + j := Nat.add_comm j i
        rw [hcomm]
        exact hp.2.2
      refine ⟨(j, i), ⟨⟨⟨hp.1.2, U.2.1 hp.1.1⟩, by omega, hfib_ji, hp.1.1⟩, by omega⟩, rfl⟩
  rw [hpart, hlt, hgt, ← two_mul, fibLoopCount_eq_card]

/-- Exact vertex-degree formula in $G^F_{A^{(n)}}$ (`Thm-2.7`): for $n \ge 1$ and every
vertex $U$, $d(U) = |\{(i, j) \in U \times A^{(n)} : i \neq j,\ i + j \in \mathcal{F}\}|
\cdot 2^{n-1}$. -/
theorem fibonacciSumSetGraph_degree_eq {n : ℕ} (hn : 1 ≤ n) (U : FibVertex n) :
    (fibonacciSumSetGraph n).degree U =
      ((U.1 ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))).card *
        2 ^ (n - 1) := by
  let G := fibonacciSumSetGraph n
  rw [G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet U),
    ← fibLoopCount_def, nonloopIncidenceCount_fibonacciSumSetGraph hn U,
    ← card_in_pairs_eq_two_mul_fibLoopCount n U]
  let P_U := (U.1 ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))
  let P_out := (U.1 ×ˢ Finset.Icc 1 n).filter
    (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∉ U.1)
  let P_in := (U.1 ×ˢ Finset.Icc 1 n).filter
    (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2) ∧ p.2 ∈ U.1)
  have hpart : P_out.card + P_in.card = P_U.card := by
    have h := card_filter_add_not P_U (fun p ↦ p.2 ∉ U.1)
    have h1 : P_U.filter (fun p ↦ p.2 ∉ U.1) = P_out := by
      ext p; simp only [P_U, P_out, Finset.mem_filter]; tauto
    have h2 : P_U.filter (fun p ↦ ¬ p.2 ∉ U.1) = P_in := by
      ext p; simp only [P_U, P_in, Finset.mem_filter]; tauto
    rwa [h1, h2] at h
  have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  calc
    P_out.card * 2 ^ (n - 1) + P_in.card * (2 ^ (n - 1) - 1) + P_in.card
        = P_out.card * 2 ^ (n - 1) + P_in.card * ((2 ^ (n - 1) - 1) + 1) := by ring
    _ = P_out.card * 2 ^ (n - 1) + P_in.card * 2 ^ (n - 1) := by
        congr 2; omega
    _ = (P_out.card + P_in.card) * 2 ^ (n - 1) := by ring
    _ = P_U.card * 2 ^ (n - 1) := by rw [hpart]

/-- **Theorem 2.7** (`Thm-2.7`): every vertex in $G^F_{A^{(n)}}$ has even degree. -/
theorem fibonacciSumSetGraph_even_degree (n : ℕ) (U : FibVertex n) :
    Even ((fibonacciSumSetGraph n).degree U) := by
  rcases n with _ | _ | n
  · obtain ⟨x, hx⟩ := U.2.2
    have hmem := U.2.1 hx
    simp at hmem
  · rw [fibonacciSumSetGraph_degree_eq (by omega)]
    have hemp : ((U.1 ×ˢ Finset.Icc 1 1).filter
        (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))) = ∅ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
        iff_false, not_and]
      intro ⟨hiU, hj⟩ hne _
      have hi1 := Finset.mem_Icc.mp (U.2.1 hiU)
      omega
    rw [hemp, Finset.card_empty, zero_mul]
    exact Even.zero
  · rw [fibonacciSumSetGraph_degree_eq (by omega)]
    have hpow : 2 ^ (n + 1 + 1 - 1) = 2 * 2 ^ n := by
      have hsub : n + 1 + 1 - 1 = n + 1 := by omega
      rw [hsub, pow_succ']
    rw [hpow]
    exact ⟨((U.1 ×ˢ Finset.Icc 1 (n + 1 + 1)).filter
      (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))).card * 2 ^ n, by ring⟩

/-- Every Fibonacci-sum set-graph $G^F_{A^{(n)}}$ is an even multigraph (`Thm-2.7`). -/
theorem fibonacciSumSetGraph_isEven (n : ℕ) :
    (fibonacciSumSetGraph n).IsEven :=
  (fibonacciSumSetGraph n).isEven_iff_forall_even_degree.mpr
    fun U _ ↦ fibonacciSumSetGraph_even_degree n U

/-! ### Corollary 2.8: Eulerianity of $G^F_{A^{(n)}}$ -/

private theorem fibonacciSumSetGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciSumSetGraph n).Connected := by
  rw [Graph.connected_iff_forall_reachable, vertexSet_fibonacciSumSetGraph]
  refine ⟨⟨topFibVertex n hn, Set.mem_univ _⟩, fun U W _ _ ↦ ?_⟩
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · have hUW : U = W := by
      ext x
      have hU := U.2.1
      have hW := W.2.1
      obtain ⟨u, hu⟩ := U.2.2
      obtain ⟨w, hw⟩ := W.2.2
      have hu1 := Finset.mem_Icc.mp (hU hu)
      have hw1 := Finset.mem_Icc.mp (hW hw)
      constructor
      · intro hx
        have hx1 := Finset.mem_Icc.mp (hU hx)
        have : x = w := by omega
        rwa [this]
      · intro hx
        have hx1 := Finset.mem_Icc.mp (hW hx)
        have : x = u := by omega
        rwa [this]
    subst hUW
    have hmem : U ∈ V(fibonacciSumSetGraph 1) := by
      rw [vertexSet_fibonacciSumSetGraph]
      exact Set.mem_univ U
    exact Reachable.refl hmem
  · let T := topFibVertex n hn
    have hreach_top : ∀ X : FibVertex n, (fibonacciSumSetGraph n).Reachable X T := by
      intro X
      obtain ⟨i, hiX⟩ := X.2.2
      have hi_bounds := Finset.mem_Icc.mp (X.2.1 hiX)
      obtain ⟨j, hj1, hjn, hij, hfib⟩ := fibPartner_exists hn2 hi_bounds.1 hi_bounds.2
      have hadj : (fibonacciSumSetGraph n).Adj X T :=
        fibonacciSumSetGraph_adj_iff.mpr
          ⟨i, hiX, j, (topFibVertex_val n hn).symm ▸ Finset.mem_Icc.mpr ⟨hj1, hjn⟩, hij, hfib⟩
      obtain ⟨e, he⟩ := hadj
      exact he.reachable
    exact (hreach_top U).trans (hreach_top W).symm

/-- **Corollary 2.8** (`Cor-2.8`): for every $n \ge 1$, the Fibonacci-sum set-graph
$G^F_{A^{(n)}}$ admits an Eulerian circuit. -/
theorem fibonacciSumSetGraph_hasEulerianCircuit {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciSumSetGraph n).HasEulerianCircuit := by
  rw [(fibonacciSumSetGraph n).hasEulerianCircuit_iff, vertexSet_fibonacciSumSetGraph]
  exact ⟨⟨topFibVertex n hn, Set.mem_univ _⟩,
    (fibonacciSumSetGraph_connected hn).isActiveConnected,
    fibonacciSumSetGraph_isEven n⟩

end Papers.arxiv_1802_02452

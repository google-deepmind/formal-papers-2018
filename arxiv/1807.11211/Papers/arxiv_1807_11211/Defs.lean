module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.Expansion
public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Balanced 3-Partite Construction, and Berge-$K_4$ Families (`arXiv:1807.11211v1`)

Foundational definitions, extremal arithmetic identities, balanced complete $3$-partite triple
systems, and family Turán bridges for András Gyárfás, *The Turán number of Berge-$K_4$ in triple
systems* (`arXiv:1807.11211v1`, Section 1 and Section 2 arithmetic):

1. **Extremal function $f(n)$ and arithmetic identities**: `balancedPartiteCount`, residue-class
   closed forms, the sharp first-difference identities (repairing Observation 3 for $n = 3k$), the
   exact three-step difference identity, and Proposition 9 (`toomany_inequality`, `main.tex:377`).
2. **Complete $3$-partite triple systems**: `IsThreePartition`, `completeThreePartite`,
   `balancedThreePartite`, Berge-$K_4$-freeness of every $3$-partite triple system, optimality of
   balanced part sizes (`Abstract`, `main.tex:111–112`), and the universal lower bound
   `balancedPartiteCount n ≤ bergeExtremalNumber 3 n completeGraphFour`.
3. **Berge-$K_4$ families and the $10$-vertex expansion $B^*$**: `bergeK4Family`,
   `bergeK4Expansion`, `bergeK4WithoutExpansion`, `ContainsBoundedBergeK4`, equivalence of
   `turanNumber 3 bergeK4Family n` with `bergeExtremalNumber 3 n completeGraphFour`, uniqueness
   of $B^*$ as the $10$-vertex non-isolated member of $\mathcal{B}(K_4)$, and characterization of
   `IsFree bergeK4WithoutExpansion` via `¬ ContainsBoundedBergeK4 H 9`.
4. **Auxiliary $3$-uniform patterns**: `k4MinusEdge` ($K_4^3 - e$) and
   `completeTripleFour` ($K_4^3$).
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Extremal function $f(n)$ and arithmetic identities -/

/-- The complete graph $K_4$ on `Fin 4`. -/
abbrev completeGraphFour : SimpleGraph (Fin 4) := ⊤

/-- The complete graph $K_3$ on `Fin 3`. -/
abbrev completeGraphThree : SimpleGraph (Fin 3) := ⊤

/-- `completeGraphFour` is non-empty (`≠ ⊥`). -/
theorem completeGraphFour_ne_bot : completeGraphFour ≠ ⊥ := by
  intro h
  have hadj : completeGraphFour.Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- `completeGraphFour` has $6$ edges. -/
theorem card_edgeFinset_completeGraphFour : #completeGraphFour.edgeFinset = 6 := by
  decide

/-- `completeGraphFour.edgeSet` has cardinality $6$. -/
theorem card_edgeSet_completeGraphFour : Fintype.card completeGraphFour.edgeSet = 6 := by
  decide

/-- The balanced $3$-partite triple count
$f(n) = \lfloor n / 3 \rfloor \lfloor (n + 1) / 3 \rfloor \lfloor (n + 2) / 3 \rfloor$
(`main.tex:125`). -/
@[expose]
def balancedPartiteCount (n : ℕ) : ℕ :=
  (n / 3) * ((n + 1) / 3) * ((n + 2) / 3)

/-- Definitional unfolding of `balancedPartiteCount`. -/
lemma balancedPartiteCount_def (n : ℕ) :
    balancedPartiteCount n = (n / 3) * ((n + 1) / 3) * ((n + 2) / 3) := rfl

/-- The trace capacity function $\Phi(m) = m + \lfloor m^2 / 3 \rfloor$. -/
@[expose]
def traceBound (m : ℕ) : ℕ := m + m ^ 2 / 3

/-- Definitional unfolding of `traceBound`. -/
lemma traceBound_def (m : ℕ) : traceBound m = m + m ^ 2 / 3 := rfl

@[simp] theorem balancedPartiteCount_zero : balancedPartiteCount 0 = 0 := rfl
@[simp] theorem balancedPartiteCount_one : balancedPartiteCount 1 = 0 := rfl
@[simp] theorem balancedPartiteCount_two : balancedPartiteCount 2 = 0 := rfl
@[simp] theorem balancedPartiteCount_three : balancedPartiteCount 3 = 1 := rfl
@[simp] theorem balancedPartiteCount_four : balancedPartiteCount 4 = 2 := rfl
@[simp] theorem balancedPartiteCount_five : balancedPartiteCount 5 = 4 := rfl
@[simp] theorem balancedPartiteCount_six : balancedPartiteCount 6 = 8 := rfl
@[simp] theorem balancedPartiteCount_seven : balancedPartiteCount 7 = 12 := rfl
@[simp] theorem balancedPartiteCount_eight : balancedPartiteCount 8 = 18 := rfl
@[simp] theorem balancedPartiteCount_nine : balancedPartiteCount 9 = 27 := rfl
@[simp] theorem balancedPartiteCount_ten : balancedPartiteCount 10 = 36 := rfl

/-- Closed form $f(3k) = k^3$. -/
theorem balancedPartiteCount_three_mul (k : ℕ) :
    balancedPartiteCount (3 * k) = k ^ 3 := by
  have h0 : 3 * k / 3 = k := by omega
  have h1 : (3 * k + 1) / 3 = k := by omega
  have h2 : (3 * k + 2) / 3 = k := by omega
  rw [balancedPartiteCount_def, h0, h1, h2]
  ring

/-- Closed form $f(3k + 1) = k^3 + k^2$. -/
theorem balancedPartiteCount_three_mul_add_one (k : ℕ) :
    balancedPartiteCount (3 * k + 1) = k ^ 3 + k ^ 2 := by
  have h0 : (3 * k + 1) / 3 = k := by omega
  have h1 : (3 * k + 1 + 1) / 3 = k := by omega
  have h2 : (3 * k + 1 + 2) / 3 = k + 1 := by omega
  rw [balancedPartiteCount_def, h0, h1, h2]
  ring

/-- Closed form $f(3k + 2) = k^3 + 2k^2 + k$. -/
theorem balancedPartiteCount_three_mul_add_two (k : ℕ) :
    balancedPartiteCount (3 * k + 2) = k ^ 3 + 2 * k ^ 2 + k := by
  have h0 : (3 * k + 2) / 3 = k := by omega
  have h1 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
  have h2 : (3 * k + 2 + 2) / 3 = k + 1 := by omega
  rw [balancedPartiteCount_def, h0, h1, h2]
  ring

/-- Sharp repaired **Observation 3 (`main.tex:160–161`)** for $n = 3k$ ($k \ge 1$):
$f(3k) - f(3k - 1) = k^2$. -/
theorem balancedPartiteCount_sub_pred_three_mul {k : ℕ} (hk : 1 ≤ k) :
    balancedPartiteCount (3 * k) - balancedPartiteCount (3 * k - 1) = k ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpred : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
  rw [hpred, balancedPartiteCount_three_mul, balancedPartiteCount_three_mul_add_two]
  have hsub : (m + 1) ^ 3 = (m ^ 3 + 2 * m ^ 2 + m) + (m + 1) ^ 2 := by ring
  rw [hsub, Nat.add_sub_cancel_left]

/-- **Observation 3 (`main.tex:162`)** for $n = 3k + 1$:
$f(3k + 1) - f(3k) = k^2$. -/
theorem balancedPartiteCount_sub_pred_three_mul_add_one (k : ℕ) :
    balancedPartiteCount (3 * k + 1) - balancedPartiteCount (3 * k) = k ^ 2 := by
  rw [balancedPartiteCount_three_mul_add_one, balancedPartiteCount_three_mul]
  omega

/-- **Observation 3 (`main.tex:163`)** for $n = 3k + 2$:
$f(3k + 2) - f(3k + 1) = k^2 + k$. -/
theorem balancedPartiteCount_sub_pred_three_mul_add_two (k : ℕ) :
    balancedPartiteCount (3 * k + 2) - balancedPartiteCount (3 * k + 1) = k ^ 2 + k := by
  rw [balancedPartiteCount_three_mul_add_two, balancedPartiteCount_three_mul_add_one]
  have hsub : k ^ 3 + 2 * k ^ 2 + k = (k ^ 3 + k ^ 2) + (k ^ 2 + k) := by ring
  rw [hsub, Nat.add_sub_cancel_left]

/-- Exact three-step recurrence $f(n + 3) = f(n) + 1 + n + \lfloor n^2 / 3 \rfloor$ for all $n$. -/
theorem balancedPartiteCount_add_three (n : ℕ) :
    balancedPartiteCount (n + 3) = balancedPartiteCount n + 1 + traceBound n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, Nat.mod_lt n (by decide), (Nat.div_add_mod n 3).symm⟩
  rcases r with _ | _ | _
  · simp only [Nat.add_zero]
    have hstep : 3 * k + 3 = 3 * (k + 1) := by ring
    have hsq : (3 * k) ^ 2 / 3 = 3 * k ^ 2 := by
      have hmul : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hstep, balancedPartiteCount_three_mul, balancedPartiteCount_three_mul, traceBound_def, hsq]
    ring
  · have hstep : 3 * k + 1 + 3 = 3 * (k + 1) + 1 := by ring
    have hsq : (3 * k + 1) ^ 2 / 3 = 3 * k ^ 2 + 2 * k := by
      have hmul : (3 * k + 1) ^ 2 = 1 + 3 * (3 * k ^ 2 + 2 * k) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
      simp
    rw [hstep, balancedPartiteCount_three_mul_add_one, balancedPartiteCount_three_mul_add_one,
      traceBound_def, hsq]
    ring
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) with
      hlt | rfl
    · omega
    · have hstep : 3 * k + 2 + 3 = 3 * (k + 1) + 2 := by ring
      have hsq : (3 * k + 2) ^ 2 / 3 = 3 * k ^ 2 + 4 * k + 1 := by
        have hmul : (3 * k + 2) ^ 2 = 1 + 3 * (3 * k ^ 2 + 4 * k + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
        simp
      rw [hstep, balancedPartiteCount_three_mul_add_two, balancedPartiteCount_three_mul_add_two,
        traceBound_def, hsq]
      ring

/-- Three-step difference identity $f(n) - f(n - 3) = 1 + \Phi(n - 3)$ for $3 \le n$. -/
theorem balancedPartiteCount_sub_three {n : ℕ} (hn : 3 ≤ n) :
    balancedPartiteCount n - balancedPartiteCount (n - 3) = 1 + traceBound (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, balancedPartiteCount_add_three]
  omega

/-- **Proposition 9 (`main.tex:377`)**: for every $n \ge 6$ and
$0 \le \alpha \le 1$,
$9(f(n) - f(n - 1)) - 3(1 + \alpha)(n - 3) - (1 - \alpha)^2 (n - 3)^2 - 3 \ge 0$. -/
theorem toomany_inequality {n : ℕ} (hn : 6 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ 9 * ((balancedPartiteCount n - balancedPartiteCount (n - 1) : ℕ) : ℝ) -
      3 * (1 + α) * ((n - 3 : ℕ) : ℝ) -
      (1 - α) ^ 2 * ((n - 3 : ℕ) : ℝ) ^ 2 - 3 := by
  have hα_sub : 0 ≤ 1 - α := by linarith
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, Nat.mod_lt n (by decide), (Nat.div_add_mod n 3).symm⟩
  have hk2 : 2 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  rcases r with _ | _ | _
  · simp only [Nat.add_zero]
    rw [balancedPartiteCount_sub_pred_three_mul (by omega)]
    have hn3 : ((3 * k - 3 : ℕ) : ℝ) = 3 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hn3]
    push_cast
    have hid : 9 * (k : ℝ) ^ 2 - 3 * (1 + α) * (3 * k - 3) -
        (1 - α) ^ 2 * (3 * k - 3) ^ 2 - 3 =
        α * (1 - α) * (3 * k - 3) ^ 2 + α * (3 * k - 3) * (3 * k - 6) + (9 * k - 3) := by ring
    rw [hid]
    have h1 : 0 ≤ α * (1 - α) * (3 * (k : ℝ) - 3) ^ 2 := by positivity
    have h2 : 0 ≤ α * (3 * (k : ℝ) - 3) * (3 * k - 6) :=
      mul_nonneg (mul_nonneg hα0 (by linarith)) (by linarith)
    linarith
  · have hpred : 3 * k + 1 - 1 = 3 * k := by omega
    rw [hpred, balancedPartiteCount_sub_pred_three_mul_add_one]
    have hn3 : ((3 * k + 1 - 3 : ℕ) : ℝ) = 3 * (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hn3]
    push_cast
    have hid : 9 * (k : ℝ) ^ 2 - 3 * (1 + α) * (3 * k - 2) -
        (1 - α) ^ 2 * (3 * k - 2) ^ 2 - 3 =
        α * (1 - α) * (3 * k - 2) ^ 2 + α * (3 * k - 2) * (3 * k - 5) + (3 * k - 1) := by ring
    rw [hid]
    have h1 : 0 ≤ α * (1 - α) * (3 * (k : ℝ) - 2) ^ 2 := by positivity
    have h2 : 0 ≤ α * (3 * (k : ℝ) - 2) * (3 * k - 5) :=
      mul_nonneg (mul_nonneg hα0 (by linarith)) (by linarith)
    linarith
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) with
      hlt | rfl
    · omega
    · have hpred : 3 * k + 2 - 1 = 3 * k + 1 := by omega
      rw [hpred, balancedPartiteCount_sub_pred_three_mul_add_two]
      have hn3 : ((3 * k + 2 - 3 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hn3]
      push_cast
      have hid : 9 * ((k : ℝ) ^ 2 + k) - 3 * (1 + α) * (3 * k - 1) -
          (1 - α) ^ 2 * (3 * k - 1) ^ 2 - 3 =
          α * (1 - α) * (3 * k - 1) ^ 2 + α * (3 * k - 1) * (3 * k - 4) + (6 * k - 1) := by ring
      rw [hid]
      have h1 : 0 ≤ α * (1 - α) * (3 * (k : ℝ) - 1) ^ 2 := by positivity
      have h2 : 0 ≤ α * (3 * (k : ℝ) - 1) * (3 * k - 4) :=
        mul_nonneg (mul_nonneg hα0 (by linarith)) (by linarith)
      linarith

/-- Superadditivity of `traceBound`: $\Phi(a) + \Phi(b) \le \Phi(a + b)$. -/
theorem traceBound_add_le (a b : ℕ) :
    traceBound a + traceBound b ≤ traceBound (a + b) := by
  rw [traceBound_def, traceBound_def, traceBound_def]
  have hsum_sq : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    have heq : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
    omega
  have hsq : a ^ 2 / 3 + b ^ 2 / 3 ≤ (a + b) ^ 2 / 3 := by
    calc a ^ 2 / 3 + b ^ 2 / 3
        ≤ (a ^ 2 + b ^ 2) / 3 := Nat.div_add_div_le_add_div
      _ ≤ (a + b) ^ 2 / 3 := Nat.div_le_div_right hsum_sq
  omega

/-- For $m \ge 3$, $2m \le \Phi(m)$. -/
theorem two_mul_le_traceBound {m : ℕ} (hm : 3 ≤ m) : 2 * m ≤ traceBound m := by
  rw [traceBound_def]
  have hdiv : m ≤ m ^ 2 / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  omega

/-- For $b \ge 3$ and any $a$, $2a + \Phi(b) \le \Phi(a + b)$. -/
theorem two_mul_add_traceBound_le {b : ℕ} (hb : 3 ≤ b) (a : ℕ) :
    2 * a + traceBound b ≤ traceBound (a + b) := by
  rw [traceBound_def, traceBound_def]
  have hdiv : b ^ 2 / 3 + a ≤ (a + b) ^ 2 / 3 := by
    have hmul : b ^ 2 + a * 3 ≤ (a + b) ^ 2 := by nlinarith
    have h3 : 0 < 3 := by decide
    calc b ^ 2 / 3 + a
        = (b ^ 2 + a * 3) / 3 := (Nat.add_mul_div_right (b ^ 2) a h3).symm
      _ ≤ (a + b) ^ 2 / 3 := Nat.div_le_div_right hmul
  omega

/-- For $u \ge 1$, $4 + \Phi(u) \le \Phi(u + 2)$. -/
theorem four_add_traceBound_le {u : ℕ} (hu : 1 ≤ u) :
    4 + traceBound u ≤ traceBound (u + 2) := by
  rw [traceBound_def, traceBound_def]
  have hdiv : u ^ 2 / 3 + 2 ≤ (u + 2) ^ 2 / 3 := by
    have hmul : u ^ 2 + 3 * 2 ≤ (u + 2) ^ 2 := by nlinarith
    have h3 : 0 < 3 := by decide
    calc u ^ 2 / 3 + 2
        = (u ^ 2 + 3 * 2) / 3 := (Nat.add_mul_div_left (u ^ 2) 2 h3).symm
      _ ≤ (u + 2) ^ 2 / 3 := Nat.div_le_div_right hmul
  omega

/-- For $u \ge 2$, $3 + \Phi(u) \le \Phi(u + 1)$. -/
theorem three_add_traceBound_le {u : ℕ} (hu : 2 ≤ u) :
    3 + traceBound u ≤ traceBound (u + 1) := by
  rw [traceBound_def, traceBound_def]
  have hdiv : u ^ 2 / 3 + 2 ≤ (u + 1) ^ 2 / 3 := by
    rcases eq_or_lt_of_le hu with rfl | hu3
    · decide
    · have hmul : u ^ 2 + 3 * 2 ≤ (u + 1) ^ 2 := by nlinarith
      have h3 : 0 < 3 := by decide
      calc u ^ 2 / 3 + 2
          = (u ^ 2 + 3 * 2) / 3 := (Nat.add_mul_div_left (u ^ 2) 2 h3).symm
        _ ≤ (u + 1) ^ 2 / 3 := Nat.div_le_div_right hmul
  omega

/-- Exact Turán bound for $K_4$-free simple graphs: if `G` on `V` is `CliqueFree 4`, then
`#G.edgeFinset ≤ (Fintype.card V) ^ 2 / 3`. -/
theorem card_edgeFinset_le_sq_div_three_of_cliqueFree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 3 := by
  classical
  obtain ⟨H, _, hmax⟩ := SimpleGraph.exists_isTuranMaximal (V := V) (r := 3) (by decide)
  have hle : #G.edgeFinset ≤ #H.edgeFinset := hmax.2 hcf
  obtain ⟨φ⟩ := hmax.nonempty_iso_turanGraph
  have hcard : #H.edgeFinset = SimpleGraph.turanNumber (Fintype.card V) 3 :=
    φ.card_edgeFinset_eq
  rw [SimpleGraph.turanNumber_eq] at hcard
  set m := Fintype.card V
  obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < 3 ∧ m = 3 * q + r :=
    ⟨m / 3, m % 3, Nat.mod_lt m (by decide), (Nat.div_add_mod m 3).symm⟩
  have hmod_eq : m % 3 = r := by omega
  rw [hmod_eq] at hcard
  have hturan : (m ^ 2 - r ^ 2) * (3 - 1) / (2 * 3) + r.choose 2 = m ^ 2 / 3 := by
    rcases r with _ | _ | _
    · rw [Nat.add_zero] at hm
      rw [hm]
      have h1 : (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
      rw [Nat.zero_pow (by decide), Nat.sub_zero,
        show (3 - 1 : ℕ) = 2 by decide, show (2 * 3 : ℕ) = 6 by decide]
      have h2 : (3 * q) ^ 2 * 2 = 6 * (3 * q ^ 2) := by ring
      rw [h2, h1, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
      simp
    · rw [hm]
      have hsq1 : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
      have hsub : (3 * q + 1) ^ 2 - 1 ^ 2 = 3 * (3 * q ^ 2 + 2 * q) := by
        rw [hsq1, one_pow, Nat.add_sub_cancel]
      have hmul : 3 * (3 * q ^ 2 + 2 * q) * (3 - 1) = 6 * (3 * q ^ 2 + 2 * q) := by ring
      have hsq2 : (3 * q + 1) ^ 2 = 1 + 3 * (3 * q ^ 2 + 2 * q) := by ring
      rw [hsub, hmul, show (2 * 3 : ℕ) = 6 by decide, Nat.mul_div_right _ (by decide),
        hsq2, Nat.add_mul_div_left _ _ (by decide)]
      simp
    · rcases Nat.lt_succ_iff_lt_or_eq.mp
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) with hlt | rfl
      · omega
      · rw [hm]
        have hsq1 : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q) + 4 := by ring
        have hsub : (3 * q + 2) ^ 2 - 2 ^ 2 = 3 * (3 * q ^ 2 + 4 * q) := by
          rw [hsq1, show 2 ^ 2 = 4 by decide, Nat.add_sub_cancel]
        have hmul : 3 * (3 * q ^ 2 + 4 * q) * (3 - 1) = 6 * (3 * q ^ 2 + 4 * q) := by ring
        have hsq2 : (3 * q + 2) ^ 2 = 1 + 3 * (3 * q ^ 2 + 4 * q + 1) := by ring
        rw [hsub, hmul, show (2 * 3 : ℕ) = 6 by decide, Nat.mul_div_right _ (by decide),
          hsq2, Nat.add_mul_div_left _ _ (by decide)]
        have hc2 : (2 : ℕ).choose 2 = 1 := by decide
        rw [hc2]
        omega
  omega

/-! ### 2. Complete $3$-partite triple systems and the universal lower bound -/

/-- `(A, B, C)` is a pairwise-disjoint $3$-partition of a finite vertex type `V`. -/
structure IsThreePartition {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V) : Prop where
  disjoint_ab : Disjoint A B
  disjoint_ac : Disjoint A C
  disjoint_bc : Disjoint B C
  union_eq_univ : A ∪ B ∪ C = univ

/-- In any $3$-partition `(A, B, C)` of `V`, `#A + #B + #C = Fintype.card V`. -/
theorem IsThreePartition.card_add_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A B C : Finset V} (hP : IsThreePartition A B C) :
    #A + #B + #C = Fintype.card V := by
  have hdisj : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hP.disjoint_ac, hP.disjoint_bc⟩
  have hcard := congrArg Finset.card hP.union_eq_univ
  rw [card_union_of_disjoint hdisj, card_union_of_disjoint hP.disjoint_ab, card_univ] at hcard
  exact hcard

/-- The complete $3$-partite triple system on parts `A, B, C : Finset V`, consisting of all
triples `{a, b, c}` with `a ∈ A`, `b ∈ B`, `c ∈ C` (`Abstract`, `main.tex:111–112`). -/
@[expose]
def completeThreePartite {V : Type*} [Fintype V] [DecidableEq V]
    (A B C : Finset V) (hP : IsThreePartition A B C) : UniformHypergraph 3 V where
  edges := (A ×ˢ B ×ˢ C).image (fun p ↦ {p.1, p.2.1, p.2.2})
  edge_card e he := by
    rcases mem_image.mp he with ⟨⟨a, b, c⟩, hp, rfl⟩
    rcases mem_product.mp hp with ⟨ha, hbc⟩
    rcases mem_product.mp hbc with ⟨hb, hc⟩
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hP.disjoint_ab ha (h ▸ hb)
    have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp hP.disjoint_ac ha (h ▸ hc)
    have hbc' : b ≠ c := fun h ↦ Finset.disjoint_left.mp hP.disjoint_bc hb (h ▸ hc)
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc']

/-- Membership characterization for `(completeThreePartite A B C hP).edges`. -/
theorem mem_completeThreePartite_edges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A B C : Finset V} {hP : IsThreePartition A B C} {e : Finset V} :
    e ∈ (completeThreePartite A B C hP).edges ↔
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, {a, b, c} = e := by
  simp only [completeThreePartite, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩

/-- The complete $3$-partite triple system on `A, B, C` has `#A * #B * #C` triples. -/
theorem card_edges_completeThreePartite {V : Type*} [Fintype V] [DecidableEq V]
    {A B C : Finset V} (hP : IsThreePartition A B C) :
    #(completeThreePartite A B C hP).edges = #A * #B * #C := by
  rw [completeThreePartite, card_image_of_injOn, card_product, card_product, mul_assoc]
  intro ⟨a₁, b₁, c₁⟩ hp₁ ⟨a₂, b₂, c₂⟩ hp₂ hEq
  dsimp only at hEq
  rcases mem_product.mp hp₁ with ⟨ha₁, hbc₁⟩
  rcases mem_product.mp hbc₁ with ⟨hb₁, hc₁⟩
  rcases mem_product.mp hp₂ with ⟨ha₂, hbc₂⟩
  rcases mem_product.mp hbc₂ with ⟨hb₂, hc₂⟩
  have hmemA : a₁ ∈ ({a₂, b₂, c₂} : Finset V) := by rw [← hEq]; simp
  have ha : a₁ = a₂ := by
    rcases mem_insert.mp hmemA with rfl | hrest
    · rfl
    · rcases mem_insert.mp hrest with rfl | hrest'
      · exact False.elim (Finset.disjoint_left.mp hP.disjoint_ab ha₁ hb₂)
      · exact False.elim
          (Finset.disjoint_left.mp hP.disjoint_ac ha₁ (mem_singleton.mp hrest' ▸ hc₂))
  have hmemB : b₁ ∈ ({a₂, b₂, c₂} : Finset V) := by rw [← hEq]; simp
  have hb : b₁ = b₂ := by
    rcases mem_insert.mp hmemB with rfl | hrest
    · exact False.elim (Finset.disjoint_left.mp hP.disjoint_ab ha₂ hb₁)
    · rcases mem_insert.mp hrest with rfl | hrest'
      · rfl
      · exact False.elim
          (Finset.disjoint_left.mp hP.disjoint_bc hb₁ (mem_singleton.mp hrest' ▸ hc₂))
  have hmemC : c₁ ∈ ({a₂, b₂, c₂} : Finset V) := by rw [← hEq]; simp
  have hc : c₁ = c₂ := by
    rcases mem_insert.mp hmemC with rfl | hrest
    · exact False.elim (Finset.disjoint_left.mp hP.disjoint_ac ha₂ hc₁)
    · rcases mem_insert.mp hrest with rfl | hrest'
      · exact False.elim (Finset.disjoint_left.mp hP.disjoint_bc hb₂ hc₁)
      · exact mem_singleton.mp hrest'
  exact Prod.ext ha (Prod.ext hb hc)

/-- Every complete $3$-partite triple system is Berge-$K_4$-free. -/
theorem isBergeFree_completeThreePartite {V : Type*} [Fintype V] [DecidableEq V]
    {A B C : Finset V} (hP : IsThreePartition A B C) :
    (completeThreePartite A B C hP).IsBergeFree completeGraphFour := by
  rw [isBergeFree_iff, containsBerge_iff]
  rintro ⟨b⟩
  let partIdx : V → Fin 3 := fun v ↦
    if v ∈ A then 0 else if v ∈ B then 1 else 2
  obtain ⟨i, j, hij, hcol⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 4 ↦ partIdx (b.toVert i)) (by decide)
  let eG : completeGraphFour.edgeSet := ⟨s(i, j), completeGraphFour.mem_edgeSet.mpr hij⟩
  have hvi : b.toVert i ∈ (b.toEdge eG).1 := b.mem_toEdge eG (Sym2.mem_mk_left i j)
  have hvj : b.toVert j ∈ (b.toEdge eG).1 := b.mem_toEdge eG (Sym2.mem_mk_right i j)
  have hne_v : b.toVert i ≠ b.toVert j := b.toVert.injective.ne hij
  rcases mem_completeThreePartite_edges_iff.mp (b.toEdge eG).2 with
    ⟨x, hxA, y, hyB, z, hzC, hxyz⟩
  rw [← hxyz] at hvi hvj
  have hxpart : partIdx x = 0 := by simp [partIdx, hxA]
  have hypart : partIdx y = 1 := by
    have hyA : y ∉ A := Finset.disjoint_right.mp hP.disjoint_ab hyB
    simp [partIdx, hyA, hyB]
  have hzpart : partIdx z = 2 := by
    have hzA : z ∉ A := Finset.disjoint_right.mp hP.disjoint_ac hzC
    have hzB : z ∉ B := Finset.disjoint_right.mp hP.disjoint_bc hzC
    simp [partIdx, hzA, hzB]
  rcases mem_insert.mp hvi with h1 | h1 <;>
    rcases mem_insert.mp hvj with h2 | h2
  · exact hne_v (h1.trans h2.symm)
  · rcases mem_insert.mp h2 with h2 | h2
    · rw [h1, h2, hxpart, hypart] at hcol
      exact absurd hcol (by decide)
    · rw [h1, mem_singleton.mp h2, hxpart, hzpart] at hcol
      exact absurd hcol (by decide)
  · rcases mem_insert.mp h1 with h1 | h1
    · rw [h1, h2, hypart, hxpart] at hcol
      exact absurd hcol (by decide)
    · rw [mem_singleton.mp h1, h2, hzpart, hxpart] at hcol
      exact absurd hcol (by decide)
  · rcases mem_insert.mp h1 with h1 | h1 <;>
      rcases mem_insert.mp h2 with h2 | h2
    · exact hne_v (h1.trans h2.symm)
    · rw [h1, mem_singleton.mp h2, hypart, hzpart] at hcol
      exact absurd hcol (by decide)
    · rw [mem_singleton.mp h1, h2, hzpart, hypart] at hcol
      exact absurd hcol (by decide)
    · exact hne_v ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)

/-- Integer product maximization for $3$ parts via quadratic energy descent:
whenever $a + b + c = n$, $a b c \le f(n)$. -/
theorem mul_three_le_balancedPartiteCount {a b c n : ℕ} (hsum : a + b + c = n) :
    a * b * c ≤ balancedPartiteCount n := by
  suffices ∀ E (x y z : ℕ), x ^ 2 + y ^ 2 + z ^ 2 = E → x + y + z = n →
      x * y * z ≤ balancedPartiteCount n from
    this (a ^ 2 + b ^ 2 + c ^ 2) a b c rfl hsum
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro x y z hE hxyz
    by_cases hxy : x + 2 ≤ y
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      have hsub : x + 2 + d - 1 = x + d + 1 := by omega
      have hlt : (x + 1) ^ 2 + (x + 2 + d - 1) ^ 2 + z ^ 2 < E := by
        rw [← hE, hsub]
        nlinarith
      have hprod : x * (x + 2 + d) * z ≤ (x + 1) * (x + 2 + d - 1) * z := by
        rw [hsub]
        nlinarith
      exact hprod.trans (ih _ hlt (x + 1) (x + 2 + d - 1) z rfl (by omega))
    · by_cases hyx : y + 2 ≤ x
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
        have hsub : y + 2 + d - 1 = y + d + 1 := by omega
        have hlt : (y + 2 + d - 1) ^ 2 + (y + 1) ^ 2 + z ^ 2 < E := by
          rw [← hE, hsub]
          nlinarith
        have hprod : (y + 2 + d) * y * z ≤ (y + 2 + d - 1) * (y + 1) * z := by
          rw [hsub]
          nlinarith
        exact hprod.trans (ih _ hlt (y + 2 + d - 1) (y + 1) z rfl (by omega))
      · by_cases hxz : x + 2 ≤ z
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxz
          have hsub : x + 2 + d - 1 = x + d + 1 := by omega
          have hlt : (x + 1) ^ 2 + y ^ 2 + (x + 2 + d - 1) ^ 2 < E := by
            rw [← hE, hsub]
            nlinarith
          have hprod : x * y * (x + 2 + d) ≤ (x + 1) * y * (x + 2 + d - 1) := by
            rw [hsub]
            nlinarith
          exact hprod.trans (ih _ hlt (x + 1) y (x + 2 + d - 1) rfl (by omega))
        · by_cases hzx : z + 2 ≤ x
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hzx
            have hsub : z + 2 + d - 1 = z + d + 1 := by omega
            have hlt : (z + 2 + d - 1) ^ 2 + y ^ 2 + (z + 1) ^ 2 < E := by
              rw [← hE, hsub]
              nlinarith
            have hprod : (z + 2 + d) * y * z ≤ (z + 2 + d - 1) * y * (z + 1) := by
              rw [hsub]
              nlinarith
            exact hprod.trans (ih _ hlt (z + 2 + d - 1) y (z + 1) rfl (by omega))
          · by_cases hyz : y + 2 ≤ z
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyz
              have hsub : y + 2 + d - 1 = y + d + 1 := by omega
              have hlt : x ^ 2 + (y + 1) ^ 2 + (y + 2 + d - 1) ^ 2 < E := by
                rw [← hE, hsub]
                nlinarith
              have hprod : x * y * (y + 2 + d) ≤ x * (y + 1) * (y + 2 + d - 1) := by
                rw [hsub]
                nlinarith
              exact hprod.trans (ih _ hlt x (y + 1) (y + 2 + d - 1) rfl (by omega))
            · by_cases hzy : z + 2 ≤ y
              · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hzy
                have hsub : z + 2 + d - 1 = z + d + 1 := by omega
                have hlt : x ^ 2 + (z + 2 + d - 1) ^ 2 + (z + 1) ^ 2 < E := by
                  rw [← hE, hsub]
                  nlinarith
                have hprod : x * (z + 2 + d) * z ≤ x * (z + 2 + d - 1) * (z + 1) := by
                  rw [hsub]
                  nlinarith
                exact hprod.trans (ih _ hlt x (z + 2 + d - 1) (z + 1) rfl (by omega))
              · obtain ⟨k, r, hr, hnr⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
                  ⟨n / 3, n % 3, Nat.mod_lt n (by decide), (Nat.div_add_mod n 3).symm⟩
                rw [hnr] at hxyz ⊢
                rcases r with _ | _ | _
                · simp only [Nat.add_zero] at hxyz ⊢
                  rw [balancedPartiteCount_three_mul]
                  have heq : x = k ∧ y = k ∧ z = k := by omega
                  rcases heq with ⟨rfl, rfl, rfl⟩
                  exact le_of_eq (by ring)
                · rw [balancedPartiteCount_three_mul_add_one]
                  have hperm : (x = k ∧ y = k ∧ z = k + 1) ∨
                      (x = k ∧ y = k + 1 ∧ z = k) ∨
                      (x = k + 1 ∧ y = k ∧ z = k) := by omega
                  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    exact le_of_eq (by ring)
                · rcases Nat.lt_succ_iff_lt_or_eq.mp
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) with hlt | rfl
                  · omega
                  · rw [balancedPartiteCount_three_mul_add_two]
                    have hperm : (x = k ∧ y = k + 1 ∧ z = k + 1) ∨
                        (x = k + 1 ∧ y = k ∧ z = k + 1) ∨
                        (x = k + 1 ∧ y = k + 1 ∧ z = k) := by omega
                    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                      exact le_of_eq (by ring)

/-- Every complete $3$-partite triple system on `V` has at most `balancedPartiteCount |V|`
triples (`Abstract`, `main.tex:111–112`). -/
theorem card_edges_completeThreePartite_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B C : Finset V} (hP : IsThreePartition A B C) :
    #(completeThreePartite A B C hP).edges ≤ balancedPartiteCount (Fintype.card V) := by
  rw [card_edges_completeThreePartite]
  exact mul_three_le_balancedPartiteCount hP.card_add_eq

/-- Residue-class part `A_r = {i : Fin n | i.1 % 3 = r}` for the canonical balanced $3$-partition
of `Fin n`. -/
@[expose]
def modThreePart (n r : ℕ) : Finset (Fin n) :=
  univ.filter (fun i : Fin n ↦ i.1 % 3 = r)

/-- Exact cardinality of `modThreePart n r` for `r < 3`. -/
theorem card_modThreePart (n : ℕ) {r : ℕ} (hr : r < 3) :
    #(modThreePart n r) = (n + 2 - r) / 3 := by
  rw [← card_range ((n + 2 - r) / 3)]
  refine card_bij (fun i _ ↦ i.1 / 3) ?_ ?_ ?_
  · intro i hi
    have hmod : i.1 % 3 = r := (mem_filter.mp hi).2
    have hdiv : i.1 = 3 * (i.1 / 3) + r := by
      have := (Nat.div_add_mod i.1 3).symm
      omega
    have hi_lt : i.1 < n := i.2
    have hle_div : i.1 / 3 + 1 ≤ (n + 2 - r) / 3 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    exact mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ hq
    have hm1 : i₁.1 % 3 = r := (mem_filter.mp hi₁).2
    have hm2 : i₂.1 % 3 = r := (mem_filter.mp hi₂).2
    have hd1 := (Nat.div_add_mod i₁.1 3).symm
    have hd2 := (Nat.div_add_mod i₂.1 3).symm
    exact Fin.ext (by omega)
  · intro q hq
    have hq_le : (q + 1) * 3 ≤ n + 2 - r :=
      (Nat.le_div_iff_mul_le (by decide)).mp (Nat.succ_le_of_lt (mem_range.mp hq))
    have hlt : 3 * q + r < n := by omega
    refine ⟨⟨3 * q + r, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega

/-- The canonical residue-class parts `(modThreePart n 2, modThreePart n 1, modThreePart n 0)` form
a $3$-partition of `Fin n`. -/
theorem isThreePartition_modThreePart (n : ℕ) :
    IsThreePartition (modThreePart n 2) (modThreePart n 1) (modThreePart n 0) where
  disjoint_ab := disjoint_filter.mpr fun _ _ h2 h1 ↦ by omega
  disjoint_ac := disjoint_filter.mpr fun _ _ h2 h0 ↦ by omega
  disjoint_bc := disjoint_filter.mpr fun _ _ h1 h0 ↦ by omega
  union_eq_univ := by
    ext i
    simp only [modThreePart, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega

/-- The canonical balanced complete $3$-partite triple system on `Fin n` (`Abstract`,
`main.tex:111–112`). -/
@[expose]
def balancedThreePartite (n : ℕ) : UniformHypergraph 3 (Fin n) :=
  completeThreePartite (modThreePart n 2) (modThreePart n 1) (modThreePart n 0)
    (isThreePartition_modThreePart n)

/-- The canonical balanced $3$-partition satisfies
$\lfloor n / 3 \rfloor = |A| \le |B| \le |C| = \lceil n / 3 \rceil = (n + 2) / 3$
(`main.tex:112`). -/
theorem balanced_modThreePart_cards (n : ℕ) :
    #(modThreePart n 2) = n / 3 ∧
      #(modThreePart n 1) = (n + 1) / 3 ∧
      #(modThreePart n 0) = (n + 2) / 3 ∧
      #(modThreePart n 2) ≤ #(modThreePart n 1) ∧
      #(modThreePart n 1) ≤ #(modThreePart n 0) := by
  have c2 := card_modThreePart n (show 2 < 3 by decide)
  have c1 := card_modThreePart n (show 1 < 3 by decide)
  have c0 := card_modThreePart n (show 0 < 3 by decide)
  have h01 : n / 3 ≤ (n + 1) / 3 := Nat.div_le_div_right (by omega)
  have h12 : (n + 1) / 3 ≤ (n + 2) / 3 := Nat.div_le_div_right (by omega)
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> omega

/-- `balancedThreePartite n` has exactly `balancedPartiteCount n` triples. -/
@[simp]
theorem card_edges_balancedThreePartite (n : ℕ) :
    #(balancedThreePartite n).edges = balancedPartiteCount n := by
  rcases balanced_modThreePart_cards n with ⟨c2, c1, c0, _, _⟩
  rw [balancedThreePartite, card_edges_completeThreePartite, c2, c1, c0, balancedPartiteCount_def]

/-- `balancedThreePartite n` is Berge-$K_4$-free for every $n$. -/
theorem isBergeFree_balancedThreePartite (n : ℕ) :
    (balancedThreePartite n).IsBergeFree completeGraphFour :=
  isBergeFree_completeThreePartite (isThreePartition_modThreePart n)

/-- Universal lower bound $f(n) \le \mathrm{ex}_3(n, \mathcal{B}(K_4))$ for all $n$. -/
theorem balancedPartiteCount_le_bergeExtremalNumber (n : ℕ) :
    balancedPartiteCount n ≤ bergeExtremalNumber 3 n completeGraphFour := by
  rw [← card_edges_balancedThreePartite n]
  exact card_edges_le_bergeExtremalNumber (isBergeFree_balancedThreePartite n)

/-! ### 3. Berge-$K_4$ hypergraph families and the $10$-vertex expansion $B^*$ -/

/-- The $3$-uniform expansion $B^*$ of $K_4$ (`main.tex:128, 139`), realized via
`SimpleGraph.uniformExpansion completeGraphFour 3` on $10$ vertices with $6$ triples. -/
abbrev bergeK4Expansion :
    UniformHypergraph 3 (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) :=
  completeGraphFour.uniformExpansion 3

/-- The expansion $B^*$ of $K_4$ has $10$ vertices, $6$ triples, and is an exact Berge-$K_4$
(`main.tex:128`). -/
theorem bergeK4Expansion_cards :
    Fintype.card (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) = 10 ∧
      #bergeK4Expansion.edges = 6 ∧
      bergeK4Expansion.IsExactBerge completeGraphFour := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, card_edgeFinset_completeGraphFour]
  · rw [SimpleGraph.card_edges_uniformExpansion]
    simp only [show 2 ≤ 3 by decide, ↓reduceIte]
    exact card_edgeFinset_completeGraphFour
  · rw [isExactBerge_iff]
    let edgeFn : completeGraphFour.edgeSet →
        Finset (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) := fun e ↦
      let eFin : ↥completeGraphFour.edgeFinset := ⟨e.1, completeGraphFour.mem_edgeFinset.mpr e.2⟩
      eFin.1.toFinset.image Sum.inl ∪
        (univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (eFin, i))
    have hmem : ∀ e, edgeFn e ∈ bergeK4Expansion.edges := fun e ↦ by
      rw [SimpleGraph.mem_edges_uniformExpansion_iff]
      exact ⟨by decide, ⟨e.1, completeGraphFour.mem_edgeFinset.mpr e.2⟩, rfl⟩
    have hinj : Function.Injective edgeFn := by
      intro e₁ e₂ hEq
      apply Subtype.ext
      apply Sym2.ext
      intro w
      have hiff : (Sum.inl w : Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) ∈
          edgeFn e₁ ↔ Sum.inl w ∈ edgeFn e₂ := by rw [hEq]
      simpa [edgeFn] using hiff
    let b : BergeCopy completeGraphFour bergeK4Expansion :=
      { toVert := Function.Embedding.inl
        toEdge := ⟨fun e ↦ ⟨edgeFn e, hmem e⟩,
          fun _ _ hEq ↦ hinj (Subtype.mk.inj hEq)⟩
        mem_toEdge := fun e w hw ↦
          mem_union_left _ (mem_image.mpr ⟨w, Sym2.mem_toFinset.mpr hw, rfl⟩) }
    refine ⟨b, b.toEdge.injective, fun ⟨f, hf⟩ ↦ ?_⟩
    rw [SimpleGraph.mem_edges_uniformExpansion_iff] at hf
    rcases hf with ⟨_, eFin, rfl⟩
    exact ⟨⟨eFin.1, completeGraphFour.mem_edgeFinset.mp eFin.2⟩, Subtype.ext rfl⟩

/-- The family $\mathcal{B} = \mathcal{B}(K_4)$ of non-isolated $3$-uniform Berge-$K_4$
hypergraphs (`main.tex:118, 124, 128`). -/
@[expose]
def bergeK4Family : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)) :=
  {F | F.2.IsExactBerge completeGraphFour ∧ ∀ v : Fin F.1, ∃ e ∈ F.2.edges, v ∈ e}

/-- The reduced forbidden family $\mathcal{B} \setminus \{B^*\}$ (`Corollary 2`, `main.tex:139`),
excluding hypergraphs isomorphic to the $10$-vertex expansion $B^*$. -/
@[expose]
def bergeK4WithoutExpansion : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)) :=
  {F ∈ bergeK4Family | ¬ F.2.IsIso bergeK4Expansion}

/-- `H` contains a Berge-$K_4$ copy whose $6$ triples span at most `bound` vertices in total. -/
@[expose]
def ContainsBoundedBergeK4 {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (bound : ℕ) : Prop :=
  ∃ b : BergeCopy completeGraphFour H,
    #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)) ≤ bound

/-- Any bounded-vertex Berge-$K_4$ copy is a Berge-$K_4$ copy. -/
theorem ContainsBoundedBergeK4.containsBerge {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {bound : ℕ} (h : ContainsBoundedBergeK4 H bound) :
    H.ContainsBerge completeGraphFour := by
  rcases h with ⟨b, _⟩
  exact containsBerge_iff.mpr ⟨b⟩

/-- Monotonicity of `ContainsBoundedBergeK4` in the vertex bound. -/
theorem ContainsBoundedBergeK4.mono_bound {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {b₁ b₂ : ℕ} (h : ContainsBoundedBergeK4 H b₁) (hle : b₁ ≤ b₂) :
    ContainsBoundedBergeK4 H b₂ :=
  let ⟨b, hb⟩ := h
  ⟨b, hb.trans hle⟩

/-- Monotonicity of `ContainsBoundedBergeK4` along hyperedge inclusions `H.edges ⊆ H'.edges`. -/
theorem ContainsBoundedBergeK4.mono_edges {V : Type*} [DecidableEq V]
    {H H' : UniformHypergraph 3 V} {bound : ℕ} (h : ContainsBoundedBergeK4 H bound)
    (hsub : H.edges ⊆ H'.edges) : ContainsBoundedBergeK4 H' bound := by
  rcases h with ⟨b, hb⟩
  let b' : BergeCopy completeGraphFour H' :=
    { toVert := b.toVert
      toEdge := ⟨fun e ↦ ⟨(b.toEdge e).1, hsub (b.toEdge e).2⟩,
        fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
      mem_toEdge := fun e _ hw ↦ b.mem_toEdge e hw }
  exact ⟨b', hb⟩

/-- Monotonicity of `ContainsBoundedBergeK4` along induced subhypergraphs. -/
theorem ContainsBoundedBergeK4.of_induce {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {bound : ℕ}
    (h : ContainsBoundedBergeK4 (H.induce S) bound) :
    ContainsBoundedBergeK4 H bound :=
  h.mono_edges (fun _ he ↦ (mem_induce_edges_iff.mp he).1)

/-- Push `ContainsBoundedBergeK4` along a hypergraph isomorphism. -/
theorem ContainsBoundedBergeK4.mapIso {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {H : UniformHypergraph 3 V} {H' : UniformHypergraph 3 V'}
    (eH : H.Iso H') {bound : ℕ} (h : ContainsBoundedBergeK4 H bound) :
    ContainsBoundedBergeK4 H' bound := by
  rcases h with ⟨b, hb⟩
  let b' : BergeCopy completeGraphFour H' :=
    { toVert := b.toVert.trans eH.toEquiv.toEmbedding
      toEdge := ⟨fun e ↦ ⟨(b.toEdge e).1.map eH.toEquiv.toEmbedding,
          eH.map_mem_edges_iff.mpr (b.toEdge e).2⟩,
        fun _ _ hEq ↦ b.toEdge.injective
          (Subtype.ext (Finset.map_injective eH.toEquiv.toEmbedding (Subtype.mk.inj hEq)))⟩
      mem_toEdge := fun e _ hw ↦ mem_map.mpr ⟨b.toVert _, b.mem_toEdge e hw, rfl⟩ }
  refine ⟨b', ?_⟩
  have hsub : (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b'.toEdge e).1) ⊆
      ((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)).map
        eH.toEquiv.toEmbedding := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨e, _, hve⟩
    rcases mem_map.mp hve with ⟨u, hu, rfl⟩
    exact mem_map.mpr ⟨u, mem_biUnion.mpr ⟨e, mem_univ e, hu⟩, rfl⟩
  exact (card_le_card hsub).trans (by rw [card_map]; exact hb)

/-- On a finite vertex type of cardinality at most `bound`, `ContainsBoundedBergeK4 H bound` is
equivalent to `H.ContainsBerge completeGraphFour`. -/
theorem containsBoundedBergeK4_iff_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {bound : ℕ} (hcard : Fintype.card V ≤ bound) :
    ContainsBoundedBergeK4 H bound ↔ H.ContainsBerge completeGraphFour := by
  refine ⟨fun h ↦ h.containsBerge, fun h ↦ ?_⟩
  rcases containsBerge_iff.mp h with ⟨b⟩
  exact ⟨b, (card_le_univ _).trans hcard⟩

private lemma card_sdiff_core_le_one {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (b : BergeCopy completeGraphFour H) (e : completeGraphFour.edgeSet) :
    #((b.toEdge e).1 \ (univ : Finset (Fin 4)).image b.toVert) ≤ 1 := by
  rcases e with ⟨e₀, he₀⟩
  refine Sym2.ind (fun u w huw ↦ ?_) e₀ he₀
  have hne : u ≠ w := completeGraphFour.mem_edgeSet.mp huw
  have hu : b.toVert u ∈ (b.toEdge ⟨s(u, w), huw⟩).1 :=
    b.mem_toEdge ⟨s(u, w), huw⟩ (Sym2.mem_mk_left u w)
  have hw : b.toVert w ∈ (b.toEdge ⟨s(u, w), huw⟩).1 :=
    b.mem_toEdge ⟨s(u, w), huw⟩ (Sym2.mem_mk_right u w)
  have hpair_sub : ({b.toVert u, b.toVert w} : Finset V) ⊆
      (b.toEdge ⟨s(u, w), huw⟩).1 ∩ (univ : Finset (Fin 4)).image b.toVert := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_inter.mpr ⟨hu, mem_image.mpr ⟨u, mem_univ u, rfl⟩⟩
    · rw [mem_singleton.mp hx']
      exact mem_inter.mpr ⟨hw, mem_image.mpr ⟨w, mem_univ w, rfl⟩⟩
  have h2 : 2 ≤ #((b.toEdge ⟨s(u, w), huw⟩).1 ∩ (univ : Finset (Fin 4)).image b.toVert) := by
    calc 2 = #({b.toVert u, b.toVert w} : Finset V) :=
          (card_pair (b.toVert.injective.ne hne)).symm
      _ ≤ _ := card_le_card hpair_sub
  have h3 : #(b.toEdge ⟨s(u, w), huw⟩).1 = 3 := H.edge_card _ (b.toEdge _).2
  have hsdiff := card_sdiff_add_card_inter (b.toEdge ⟨s(u, w), huw⟩).1
    ((univ : Finset (Fin 4)).image b.toVert)
  omega

/-- The $6$ triples of any Berge-$K_4$ copy in a $3$-uniform hypergraph span between $4$ and $10$
vertices (`main.tex:128`). -/
theorem card_biUnion_bergeCopy_completeGraphFour_le_ten {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (b : BergeCopy completeGraphFour H) :
    4 ≤ #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)) ∧
      #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)) ≤ 10 := by
  set U := (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)
  set C := (univ : Finset (Fin 4)).image b.toVert
  have hCsub : C ⊆ U := by
    intro v hv
    rcases mem_image.mp hv with ⟨i, _, rfl⟩
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    let eG : completeGraphFour.edgeSet := ⟨s(i, j), completeGraphFour.mem_edgeSet.mpr hij⟩
    exact mem_biUnion.mpr ⟨eG, mem_univ eG, b.mem_toEdge eG (Sym2.mem_mk_left i j)⟩
  have hCcard : #C = 4 := by
    rw [card_image_of_injective _ b.toVert.injective, card_univ, Fintype.card_fin]
  have h4 : 4 ≤ #U := hCcard ▸ card_le_card hCsub
  have hdiff_sub : U \ C ⊆
      (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1 \ C) := by
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvU, hvC⟩
    rcases mem_biUnion.mp hvU with ⟨e, he, hve⟩
    exact mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hve, hvC⟩⟩
  have hdiff_le : #(U \ C) ≤ 6 := by
    calc #(U \ C)
        ≤ #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1 \ C)) :=
          card_le_card hdiff_sub
      _ ≤ ∑ e ∈ (univ : Finset completeGraphFour.edgeSet), #((b.toEdge e).1 \ C) :=
          card_biUnion_le
      _ ≤ ∑ _e ∈ (univ : Finset completeGraphFour.edgeSet), 1 :=
          sum_le_sum fun e _ ↦ card_sdiff_core_le_one b e
      _ = 6 := by rw [sum_const, card_univ, card_edgeSet_completeGraphFour, smul_eq_mul, mul_one]
  have hu_eq : #(U \ C) + #C = #U := card_sdiff_add_card_eq_card hCsub
  exact ⟨h4, by omega⟩

/-- Every member `F ∈ bergeK4Family` has $6$ triples and $4 \le m \le 10$ vertices, with
$m = 10$ if and only if `F.2.IsIso bergeK4Expansion` (`main.tex:128`). -/
theorem mem_bergeK4Family_vertex_bounds {F : Σ m : ℕ, UniformHypergraph 3 (Fin m)}
    (hF : F ∈ bergeK4Family) :
    #F.2.edges = 6 ∧ 4 ≤ F.1 ∧ F.1 ≤ 10 ∧ (F.1 = 10 ↔ F.2.IsIso bergeK4Expansion) := by
  rcases F with ⟨m, H⟩
  rcases hF with ⟨hexact, hact⟩
  dsimp only at hexact hact ⊢
  rcases isExactBerge_iff.mp hexact with ⟨b, hbij⟩
  have hHedges : #H.edges = 6 := by
    have hEq := Fintype.card_congr (Equiv.ofBijective b.toEdge hbij)
    rw [Fintype.card_coe] at hEq
    exact hEq.symm.trans card_edgeSet_completeGraphFour
  set U := (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)
  have hU_univ : U = univ := by
    ext v
    simp only [mem_univ, iff_true]
    rcases hact v with ⟨e, heH, hve⟩
    rcases hbij.2 ⟨e, heH⟩ with ⟨eG, heG⟩
    have hv' : v ∈ (b.toEdge eG).1 := by
      have : (b.toEdge eG).1 = e := congrArg Subtype.val heG
      rwa [this]
    exact mem_biUnion.mpr ⟨eG, mem_univ eG, hv'⟩
  have hUcard : #U = m := by rw [hU_univ, card_univ, Fintype.card_fin]
  rcases card_biUnion_bergeCopy_completeGraphFour_le_ten b with ⟨h4, h10⟩
  rw [hUcard] at h4 h10
  refine ⟨hHedges, h4, h10, ?_⟩
  constructor
  · intro hm10
    subst hm10
    set C := (univ : Finset (Fin 4)).image b.toVert
    have hCcard : #C = 4 := by
      rw [card_image_of_injective _ b.toVert.injective, card_univ, Fintype.card_fin]
    have hUC : #(univ \ C) = 6 := by
      have := card_sdiff_add_card_eq_card (subset_univ C)
      rw [card_univ, Fintype.card_fin, hCcard] at this
      omega
    have hbi_eq : univ \ C =
        (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1 \ C) := by
      apply eq_of_subset_of_card_le
      · intro v hv
        rcases mem_sdiff.mp hv with ⟨_, hvC⟩
        have hvU : v ∈ U := hU_univ.symm ▸ mem_univ v
        rcases mem_biUnion.mp hvU with ⟨e, he, hve⟩
        exact mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hve, hvC⟩⟩
      · calc #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1 \ C))
            ≤ ∑ e ∈ (univ : Finset completeGraphFour.edgeSet), #((b.toEdge e).1 \ C) :=
              card_biUnion_le
          _ ≤ ∑ _e ∈ (univ : Finset completeGraphFour.edgeSet), 1 :=
              sum_le_sum fun e _ ↦ card_sdiff_core_le_one b e
          _ = 6 := by
              rw [sum_const, card_univ, card_edgeSet_completeGraphFour, smul_eq_mul, mul_one]
          _ = #(univ \ C) := hUC.symm
    have hsum_eq :
        ∑ e ∈ (univ : Finset completeGraphFour.edgeSet), #((b.toEdge e).1 \ C) = 6 := by
      apply le_antisymm
      · calc ∑ e ∈ (univ : Finset completeGraphFour.edgeSet), #((b.toEdge e).1 \ C)
            ≤ ∑ _e ∈ (univ : Finset completeGraphFour.edgeSet), 1 :=
              sum_le_sum fun e _ ↦ card_sdiff_core_le_one b e
          _ = 6 := by
              rw [sum_const, card_univ, card_edgeSet_completeGraphFour, smul_eq_mul, mul_one]
      · calc 6 = #(univ \ C) := hUC.symm
          _ = #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1 \ C)) :=
              congrArg Finset.card hbi_eq
          _ ≤ ∑ e ∈ (univ : Finset completeGraphFour.edgeSet), #((b.toEdge e).1 \ C) :=
              card_biUnion_le
    have hone : ∀ e : completeGraphFour.edgeSet, #((b.toEdge e).1 \ C) = 1 := by
      intro e
      by_contra hne1
      have hle1 : #((b.toEdge e).1 \ C) ≤ 1 := card_sdiff_core_le_one b e
      have hlt6 : ∑ e' ∈ (univ : Finset completeGraphFour.edgeSet), #((b.toEdge e').1 \ C) <
          ∑ _e' ∈ (univ : Finset completeGraphFour.edgeSet), 1 :=
        sum_lt_sum (fun e' _ ↦ card_sdiff_core_le_one b e') ⟨e, mem_univ e, by omega⟩
      rw [sum_const, card_univ, card_edgeSet_completeGraphFour, smul_eq_mul, mul_one,
        hsum_eq] at hlt6
      exact Nat.lt_irrefl 6 hlt6
    let outVert : completeGraphFour.edgeSet → Fin 10 := fun e ↦
      Classical.choose (card_eq_one.mp (hone e))
    have hsdiff_eq : ∀ e, (b.toEdge e).1 \ C = {outVert e} := fun e ↦
      Classical.choose_spec (card_eq_one.mp (hone e))
    have hout_mem : ∀ e, outVert e ∈ (b.toEdge e).1 \ C := fun e ↦ by
      rw [hsdiff_eq e]
      exact mem_singleton_self _
    let toEdgeSet : ↥completeGraphFour.edgeFinset → completeGraphFour.edgeSet :=
      fun eFin ↦ ⟨eFin.1, completeGraphFour.mem_edgeFinset.mp eFin.2⟩
    let φFun : (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) → Fin 10 :=
      Sum.elim b.toVert (fun p ↦ outVert (toEdgeSet p.1))
    have hsurj : Function.Surjective φFun := by
      intro v
      by_cases hvC : v ∈ C
      · rcases mem_image.mp hvC with ⟨i, _, rfl⟩
        exact ⟨Sum.inl i, rfl⟩
      · have hv_bi : v ∈
            (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1 \ C) :=
          hbi_eq ▸ mem_sdiff.mpr ⟨mem_univ v, hvC⟩
        rcases mem_biUnion.mp hv_bi with ⟨e, _, hve⟩
        rw [hsdiff_eq e, mem_singleton] at hve
        let eFin : ↥completeGraphFour.edgeFinset :=
          ⟨e.1, completeGraphFour.mem_edgeFinset.mpr e.2⟩
        exact ⟨Sum.inr (eFin, ⟨0, by decide⟩), hve.symm⟩
    have hbij_φ : Function.Bijective φFun :=
      (Fintype.bijective_iff_surjective_and_card φFun).mpr
        ⟨hsurj, by rw [bergeK4Expansion_cards.1, Fintype.card_fin]⟩
    let φEquiv := (Equiv.ofBijective φFun hbij_φ).symm
    have hedge_eq : ∀ e : completeGraphFour.edgeSet,
        (b.toEdge e).1 = e.1.toFinset.map b.toVert ∪ {outVert e} := by
      intro e
      rcases e with ⟨e₀, he₀⟩
      refine Sym2.ind (fun u w huw ↦ ?_) e₀ he₀
      have hne : u ≠ w := completeGraphFour.mem_edgeSet.mp huw
      let eG : completeGraphFour.edgeSet := ⟨s(u, w), huw⟩
      have hsub : s(u, w).toFinset.map b.toVert ∪ {outVert eG} ⊆ (b.toEdge eG).1 := by
        refine union_subset (fun v hv ↦ ?_)
          (singleton_subset_iff.mpr (mem_sdiff.mp (hout_mem eG)).1)
        rcases mem_map.mp hv with ⟨x, hx, rfl⟩
        exact b.mem_toEdge eG (Sym2.mem_toFinset.mp hx)
      apply (eq_of_subset_of_card_le hsub ?_).symm
      have hdisj : Disjoint (s(u, w).toFinset.map b.toVert) {outVert eG} := by
        rw [disjoint_singleton_right]
        intro hmem
        rcases mem_map.mp hmem with ⟨x, _, hEq⟩
        exact (mem_sdiff.mp (hout_mem eG)).2 (mem_image.mpr ⟨x, mem_univ x, hEq⟩)
      rw [card_union_of_disjoint hdisj, card_map,
        show s(u, w).toFinset = {u, w} by ext; simp, card_pair hne, card_singleton,
        H.edge_card _ (b.toEdge eG).2]
    refine isIso_iff.mpr ⟨{ toEquiv := φEquiv, mem_edges_iff := fun f _ ↦ ?_ }⟩
    have hmap_edge : ∀ eFin : ↥completeGraphFour.edgeFinset,
        ((b.toEdge (toEdgeSet eFin)).1).map φEquiv.toEmbedding =
          eFin.1.toFinset.image Sum.inl ∪
            (univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (eFin, i)) := by
      intro eFin
      rw [hedge_eq (toEdgeSet eFin)]
      ext x
      simp only [mem_map, mem_union, mem_singleton, mem_image, mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨v, (⟨w, hw, rfl⟩ | rfl), rfl⟩
        · have h1 : φEquiv (b.toVert w) = Sum.inl w := by
            apply φEquiv.symm.injective
            simp [φEquiv, φFun]
          rw [h1]
          exact Or.inl ⟨w, hw, rfl⟩
        · have h2 : φEquiv (outVert (toEdgeSet eFin)) = Sum.inr (eFin, ⟨0, by decide⟩) := by
            apply φEquiv.symm.injective
            simp [φEquiv, φFun]
          rw [h2]
          exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨i, rfl⟩)
        · refine ⟨b.toVert w, Or.inl ⟨w, hw, rfl⟩, ?_⟩
          apply φEquiv.symm.injective
          simp [φEquiv, φFun]
        · refine ⟨outVert (toEdgeSet eFin), Or.inr rfl, ?_⟩
          apply φEquiv.symm.injective
          have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst hi0
          simp [φEquiv, φFun]
    rw [SimpleGraph.mem_edges_uniformExpansion_iff]
    constructor
    · intro hfH
      rcases hbij.2 ⟨f, hfH⟩ with ⟨eG, heG⟩
      have hf_eq : f = (b.toEdge eG).1 := (congrArg Subtype.val heG).symm
      subst hf_eq
      let eFin : ↥completeGraphFour.edgeFinset :=
        ⟨eG.1, completeGraphFour.mem_edgeFinset.mpr eG.2⟩
      exact ⟨by decide, eFin, (hmap_edge eFin).symm⟩
    · rintro ⟨_, eFin, heq⟩
      have hf_eq : f = (b.toEdge (toEdgeSet eFin)).1 :=
        Finset.map_injective φEquiv.toEmbedding (heq.symm.trans (hmap_edge eFin).symm)
      rw [hf_eq]
      exact (b.toEdge (toEdgeSet eFin)).2
  · intro hiso
    rcases isIso_iff.mp hiso with ⟨φ⟩
    have hc := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_fin, bergeK4Expansion_cards.1] at hc
    exact hc

/-- Membership in `bergeK4WithoutExpansion` is equivalent to membership in `bergeK4Family` with
at most $9$ vertices (`main.tex:128, 139, 406`). -/
theorem mem_bergeK4WithoutExpansion_iff {F : Σ m : ℕ, UniformHypergraph 3 (Fin m)} :
    F ∈ bergeK4WithoutExpansion ↔ F ∈ bergeK4Family ∧ F.1 ≤ 9 := by
  constructor
  · rintro ⟨hF, hniso⟩
    rcases mem_bergeK4Family_vertex_bounds hF with ⟨_, _, hle10, hiff10⟩
    have hne10 : F.1 ≠ 10 := fun h10 ↦ hniso (hiff10.mp h10)
    exact ⟨hF, by omega⟩
  · rintro ⟨hF, hle9⟩
    rcases mem_bergeK4Family_vertex_bounds hF with ⟨_, _, _, hiff10⟩
    exact ⟨hF, fun hiso ↦ by have := hiff10.mpr hiso; omega⟩

private lemma subtype_image_val {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x
  simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private lemma exists_bergeK4Family_embed_of_bergeCopy {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (b : BergeCopy completeGraphFour H) :
    ∃ F ∈ bergeK4Family,
      F.1 = #((univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)) ∧
      F.2.Embeds H := by
  set U := (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)
  set m := #U
  let ψ : ↥U ≃ Fin m := U.equivFin
  let E_U : Finset (Finset ↥U) :=
    (univ : Finset completeGraphFour.edgeSet).image (fun e ↦ (b.toEdge e).1.subtype (· ∈ U))
  let H_U : UniformHypergraph 3 ↥U :=
    { edges := E_U
      edge_card := fun f hf ↦ by
        rcases mem_image.mp hf with ⟨e, _, rfl⟩
        have heU : (b.toEdge e).1 ⊆ U := fun x hx ↦ mem_biUnion.mpr ⟨e, mem_univ e, hx⟩
        rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val heU]
        exact H.edge_card _ (b.toEdge e).2 }
  let H_m : UniformHypergraph 3 (Fin m) := H_U.mapEquiv ψ
  have hcore_U : ∀ i : Fin 4, b.toVert i ∈ U := fun i ↦ by
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    let eG : completeGraphFour.edgeSet := ⟨s(i, j), completeGraphFour.mem_edgeSet.mpr hij⟩
    exact mem_biUnion.mpr ⟨eG, mem_univ eG, b.mem_toEdge eG (Sym2.mem_mk_left i j)⟩
  let b_U : BergeCopy completeGraphFour H_U :=
    { toVert := ⟨fun i ↦ ⟨b.toVert i, hcore_U i⟩,
        fun i₁ i₂ hEq ↦ b.toVert.injective (congrArg Subtype.val hEq)⟩
      toEdge := ⟨fun e ↦ ⟨(b.toEdge e).1.subtype (· ∈ U), mem_image.mpr ⟨e, mem_univ e, rfl⟩⟩,
        fun e₁ e₂ hEq ↦ by
          have h1 : (b.toEdge e₁).1 ⊆ U := fun x hx ↦ mem_biUnion.mpr ⟨e₁, mem_univ e₁, hx⟩
          have h2 : (b.toEdge e₂).1 ⊆ U := fun x hx ↦ mem_biUnion.mpr ⟨e₂, mem_univ e₂, hx⟩
          have hval : (b.toEdge e₁).1 = (b.toEdge e₂).1 := by
            rw [← subtype_image_val h1, ← subtype_image_val h2, Subtype.mk.inj hEq]
          exact b.toEdge.injective (Subtype.ext hval)⟩
      mem_toEdge := fun e w hw ↦ mem_subtype.mpr (b.mem_toEdge e hw) }
  have hbij_U : Function.Bijective b_U.toEdge := by
    refine ⟨b_U.toEdge.injective, fun ⟨f, hf⟩ ↦ ?_⟩
    rcases mem_image.mp hf with ⟨e, _, rfl⟩
    exact ⟨e, Subtype.ext rfl⟩
  have hexact_U : H_U.IsExactBerge completeGraphFour := isExactBerge_iff.mpr ⟨b_U, hbij_U⟩
  have hexact_m : H_m.IsExactBerge completeGraphFour :=
    (isExactBerge_congr SimpleGraph.Iso.refl (H_U.isoMapEquiv ψ)).mp hexact_U
  have hact_m : ∀ v : Fin m, ∃ e ∈ H_m.edges, v ∈ e := by
    intro v
    let u : ↥U := ψ.symm v
    rcases mem_biUnion.mp u.2 with ⟨eG, _, hu_e⟩
    have he_U : (b.toEdge eG).1.subtype (· ∈ U) ∈ H_U.edges :=
      mem_image.mpr ⟨eG, mem_univ eG, rfl⟩
    refine ⟨((b.toEdge eG).1.subtype (· ∈ U)).map ψ.toEmbedding,
      map_mem_mapEquiv_edges_iff.mpr he_U, ?_⟩
    exact mem_map.mpr ⟨u, mem_subtype.mpr hu_e, ψ.apply_symm_apply v⟩
  have hemb : H_m.Embeds H := by
    refine embeds_iff.mpr ⟨Subtype.val ∘ ψ.symm, isEmbed_iff.mpr
      ⟨Subtype.val_injective.comp ψ.symm.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    have he' : e.map ψ.symm.toEmbedding ∈ H_U.edges := mem_mapEquiv_edges_iff.mp he
    rcases mem_image.mp he' with ⟨eG, _, hsub_eq⟩
    have heU : (b.toEdge eG).1 ⊆ U := fun x hx ↦ mem_biUnion.mpr ⟨eG, mem_univ eG, hx⟩
    have himg : e.image (Subtype.val ∘ ψ.symm) = (b.toEdge eG).1 := by
      have himg_map : e.image (Subtype.val ∘ ψ.symm) =
          (e.map ψ.symm.toEmbedding).image Subtype.val := by
        ext x
        simp only [mem_image, Function.comp_apply, mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨v, hv, hxv⟩ ↦ ⟨ψ.symm v, ⟨v, hv, rfl⟩, hxv⟩,
          fun ⟨_, ⟨v, hv, rfl⟩, hxv⟩ ↦ ⟨v, hv, hxv⟩⟩
      rw [himg_map, ← hsub_eq, subtype_image_val heU]
    rw [himg]
    exact (b.toEdge eG).2
  exact ⟨⟨m, H_m⟩, ⟨hexact_m, hact_m⟩, rfl, hemb⟩

/-- A $3$-uniform hypergraph `H` is `bergeK4Family`-free iff `H` is Berge-$K_4$-free. -/
theorem isFree_bergeK4Family_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsFree bergeK4Family ↔ H.IsBergeFree completeGraphFour := by
  rw [isFree_iff, isBergeFree_iff, containsBerge_iff]
  constructor
  · rintro hfree ⟨b⟩
    rcases exists_bergeK4Family_embed_of_bergeCopy b with ⟨F, hF, _, hemb⟩
    exact hfree F hF hemb
  · intro hnberge F hF hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    rcases isExactBerge_iff.mp hF.1 with ⟨bF, _⟩
    let fEmb : Fin F.1 ↪ V := ⟨f, hfinj⟩
    have hsub : (F.2.mapEmb fEmb).edges ⊆ H.edges := by
      intro e he
      rcases mem_mapEmb_edges_iff.mp he with ⟨e₀, he₀, rfl⟩
      have himg : e₀.map fEmb = e₀.image f := by ext; simp [fEmb]
      rw [himg]
      exact (isHom_iff.mp hfhom) e₀ he₀
    exact hnberge ⟨(bF.mapEmb fEmb).mapEdgesSubset hsub⟩

/-- A $3$-uniform hypergraph `H` is `bergeK4WithoutExpansion`-free iff `H` contains no Berge-$K_4$
copy spanning at most $9$ vertices (`main.tex:139, 406`). -/
theorem isFree_bergeK4WithoutExpansion_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    H.IsFree bergeK4WithoutExpansion ↔ ¬ ContainsBoundedBergeK4 H 9 := by
  rw [isFree_iff]
  constructor
  · rintro hfree ⟨b, hb9⟩
    rcases exists_bergeK4Family_embed_of_bergeCopy b with ⟨F, hF, hFcard, hemb⟩
    exact hfree F (mem_bergeK4WithoutExpansion_iff.mpr ⟨hF, hFcard ▸ hb9⟩) hemb
  · intro hn9 F hF hemb
    rcases mem_bergeK4WithoutExpansion_iff.mp hF with ⟨hFfam, hF9⟩
    rcases isExactBerge_iff.mp hFfam.1 with ⟨bF, _⟩
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let fEmb : Fin F.1 ↪ V := ⟨f, hfinj⟩
    have hmemH : ∀ e : completeGraphFour.edgeSet, (bF.toEdge e).1.map fEmb ∈ H.edges := fun e ↦ by
      have himg : (bF.toEdge e).1.map fEmb = (bF.toEdge e).1.image f := by ext; simp [fEmb]
      rw [himg]
      exact (isHom_iff.mp hfhom) _ (bF.toEdge e).2
    let bH : BergeCopy completeGraphFour H :=
      { toVert := bF.toVert.trans fEmb
        toEdge := ⟨fun e ↦ ⟨(bF.toEdge e).1.map fEmb, hmemH e⟩,
          fun _ _ hEq ↦ bF.toEdge.injective
            (Subtype.ext (Finset.map_injective fEmb (Subtype.mk.inj hEq)))⟩
        mem_toEdge := fun e _ hw ↦ mem_map.mpr ⟨bF.toVert _, bF.mem_toEdge e hw, rfl⟩ }
    refine hn9 ⟨bH, ?_⟩
    have hbi_sub :
        (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (bH.toEdge e).1) ⊆
          (univ : Finset (Fin F.1)).map fEmb := by
      intro v hv
      rcases mem_biUnion.mp hv with ⟨eG, _, hve⟩
      rcases mem_map.mp hve with ⟨u, _, rfl⟩
      exact mem_map.mpr ⟨u, mem_univ u, rfl⟩
    exact (card_le_card hbi_sub).trans (by rw [card_map, card_univ, Fintype.card_fin]; exact hF9)

/-- Equivalence of the family Turán number `turanNumber 3 bergeK4Family n` with the canonical
Berge extremal number `bergeExtremalNumber 3 n completeGraphFour` for all $n \in \mathbb{N}$. -/
theorem turanNumber_bergeK4Family_eq_bergeExtremalNumber (n : ℕ) :
    turanNumber 3 bergeK4Family n = bergeExtremalNumber 3 n completeGraphFour := by
  apply le_antisymm
  · have hempty : (empty 3 (Fin n)).IsFree bergeK4Family :=
      isFree_bergeK4Family_iff.mpr (isBergeFree_empty_of_ne_bot completeGraphFour_ne_bot)
    rcases exists_isFree_card_edges_eq_turanNumber hempty with ⟨H, hH, hEq⟩
    rw [← hEq]
    exact card_edges_le_bergeExtremalNumber (isFree_bergeK4Family_iff.mp hH)
  · rw [bergeExtremalNumber_def]
    refine csSup_le ⟨0, empty 3 (Fin n),
      isBergeFree_empty_of_ne_bot completeGraphFour_ne_bot, by simp⟩ ?_
    rintro m ⟨H, hfree, rfl⟩
    exact card_edges_le_turanNumber (isFree_bergeK4Family_iff.mpr hfree)

/-- Universal monotonicity
$\mathrm{ex}_3(n, \mathcal{B}) \le \mathrm{ex}_3(n, \mathcal{B} \setminus \{B^*\})$
for all $n \in \mathbb{N}$. -/
theorem bergeExtremalNumber_le_turanNumber_bergeK4WithoutExpansion (n : ℕ) :
    bergeExtremalNumber 3 n completeGraphFour ≤ turanNumber 3 bergeK4WithoutExpansion n := by
  rw [← turanNumber_bergeK4Family_eq_bergeExtremalNumber]
  exact turanNumber_mono_family (fun x (hx : x ∈ bergeK4WithoutExpansion) ↦ hx.1) n

/-! ### 4. Auxiliary $3$-uniform patterns $K_4^3 - e$ and $K_4^3$ -/

/-- The $3$-uniform hypergraph $K_4^3 - e$ on `Fin 4` with three triples
`{0, 1, 2}`, `{0, 1, 3}`, `{1, 2, 3}` (`main.tex:167`). -/
@[expose] def k4MinusEdge : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | h1
    · decide
    · rcases mem_insert.mp h1 with rfl | h2
      · decide
      · rw [mem_singleton.mp h2]
        decide

/-- Explicit hyperedge set of `k4MinusEdge`. -/
theorem k4MinusEdge_edges :
    k4MinusEdge.edges = {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} := rfl

/-- The complete $3$-uniform hypergraph $K_4^3$ on `Fin 4` (`complete 3 (Fin 4)`). -/
abbrev completeTripleFour : UniformHypergraph 3 (Fin 4) := complete 3 (Fin 4)

/-- Definitional equation for `completeTripleFour`. -/
theorem completeTripleFour_def : completeTripleFour = complete 3 (Fin 4) := rfl

/-- `k4MinusEdge` has $3$ triples and `completeTripleFour` has $4$ triples. -/
theorem card_edges_k4MinusEdge_and_completeTripleFour :
    #k4MinusEdge.edges = 3 ∧ #completeTripleFour.edges = 4 := by
  refine ⟨by decide, ?_⟩
  rw [card_edges_complete, Fintype.card_fin]
  decide

end Papers.arxiv_1807_11211

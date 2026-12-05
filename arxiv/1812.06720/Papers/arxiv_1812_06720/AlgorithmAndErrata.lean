module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milena Veneva and Alexander Ayriyan, "Symbolic Algorithm for Solving SLAEs with Heptadiagonal
Coefficient Matrices", arXiv:1812.06720v1 (https://arxiv.org/abs/1812.06720, DOI:
10.26456/mmg/2018-633). Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_1812_06720.Stability

/-!
# Unrolled Algorithm 1 Equivalence, Literal-Algorithm Counterexamples, and Non-Degenerate Witnesses

This module connects the unified symbolic solver (`heptaMatrixSolve`) to the unrolled pseudocode of
Algorithm 1 (`arXiv:1812.06720v1`, Section 2, lines 163–231), models the literal single-replacement
`flag` and positive-threshold `ε` variants from the source text, provides compiling counterexamples
on genuine $7 \times 7$ invertible heptadiagonal matrices, and establishes non-vacuity on a
non-degenerate $7 \times 7$ heptadiagonal matrix with all seven diagonals nonzero and a vanishing
leading pivot:

1. **Unrolled Algorithm 1 boundary equations (`N ≥ 6`)**: `heptaX_last`, `heptaX_sub_two`,
   `heptaX_sub_three`, `heptaX_of_add_three_lt`, and `hepta_unrolled_eq_of_six_le` showing exact
   agreement with lines 170–227 (with `x_{j+3}` for the line-226 typographical subscript `x_{x+3}`
   and without the `flag` guard).
2. **Literal Algorithm 1 (`heptaAlgoFlagMu`, `heptaAlgoEpsMu`, `heptaAlgoEpsX`)**: conditional
   faithfulness when `flag` does not suppress a vanishing pivot
   (`heptaAlgoFlag_eq_heptaMu_of_flag_free`) together with compiling $7 \times 7$ counterexamples
   showing:
   - the single-replacement `flag` discrepancy (`counterexample_algo1_flag_bug_fin_seven`),
   - the positive numerical threshold `ε > 0` discrepancy
     (`counterexample_algo1_eps_pos_fin_seven`),
   - unperturbed leading minor vanishing in Equation (2)
     (`counterexample_unperturbed_minor_fin_seven`).
3. **Intended-domain non-vacuity**: `witness_nondegenerate_heptadiag_fin_seven` constructs an
   explicit invertible $7 \times 7$ heptadiagonal matrix over `ℚ` with $\det(A) = -1$, vanishing
   leading pivot $d_0 = 0$, and every entry on all seven diagonals strictly positive, verifying
   Equation (1), Equation (2), and exact system solving `A *ᵥ heptaMatrixSolve A y = y`.

## Main declarations

* `Papers.arxiv_1812_06720.heptaX_last`, `Papers.arxiv_1812_06720.heptaX_sub_two`,
  `Papers.arxiv_1812_06720.heptaX_sub_three`, `Papers.arxiv_1812_06720.heptaX_of_add_three_lt`,
  `Papers.arxiv_1812_06720.hepta_unrolled_eq_of_six_le`.
* `Papers.arxiv_1812_06720.heptaAlgoFlagAt`, `Papers.arxiv_1812_06720.heptaAlgoFlagFlag`,
  `Papers.arxiv_1812_06720.heptaAlgoFlagMu`,
  `Papers.arxiv_1812_06720.heptaAlgoFlag_eq_heptaMu_of_flag_free`,
  `Papers.arxiv_1812_06720.heptaAlgoFlag_flag_free_witness_fin_seven`.
* `Papers.arxiv_1812_06720.heptaRealAt`, `Papers.arxiv_1812_06720.heptaAlgoEpsAt`,
  `Papers.arxiv_1812_06720.heptaAlgoEpsFlag`,
  `Papers.arxiv_1812_06720.heptaAlgoEpsFlag_zero_eq_decide`,
  `Papers.arxiv_1812_06720.heptaAlgoEpsMu`, `Papers.arxiv_1812_06720.heptaAlgoEpsZ`,
  `Papers.arxiv_1812_06720.heptaAlgoEpsX`.
* `Papers.arxiv_1812_06720.counterexample_algo1_flag_bug_fin_seven`,
  `Papers.arxiv_1812_06720.counterexample_algo1_eps_pos_fin_seven`,
  `Papers.arxiv_1812_06720.counterexample_unperturbed_minor_fin_seven`.
* `Papers.arxiv_1812_06720.witnessL`, `Papers.arxiv_1812_06720.witnessU`,
  `Papers.arxiv_1812_06720.witnessA`,
  `Papers.arxiv_1812_06720.witness_nondegenerate_heptadiag_fin_seven`.

## Source correspondence

* `arXiv:1812.06720v1`, Section 2 (Algorithm 1, lines 163–239) and Section 3 (lines 353–403).

## Implementation notes

* Compiling counterexamples and verified repairs for the `flag` guard, positive `ε` threshold,
  and unperturbed leading principal minors; see `README.md`.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_1812_06720

noncomputable section

section UnrolledEquivalence

variable {K : Type*} [Field K]

/-- Last coordinate of the backward sweep (`N = n + 1`): `x_{N-1} = z_{N-1}`. -/
theorem heptaX_last {n : ℕ} (cStar bStar aStar d a b c y : Fin (n + 1) → K) :
    heptaX cStar bStar aStar d a b c y (Fin.last n) =
      heptaZ cStar bStar aStar d a b c y n := by
  rw [heptaX_eq]
  simp

/-- Second-to-last coordinate of the backward sweep (`N = n + 2`):
`x_{N-2} = z_{N-2} - α_{N-2} x_{N-1}`. -/
theorem heptaX_sub_two {n : ℕ} (cStar bStar aStar d a b c y : Fin (n + 2) → K) :
    heptaX cStar bStar aStar d a b c y ⟨n, by omega⟩ =
      heptaZ cStar bStar aStar d a b c y n -
        heptaAlpha cStar bStar aStar d a b c n *
          heptaX cStar bStar aStar d a b c y ⟨n + 1, by omega⟩ := by
  rw [heptaX_eq]
  have h1 : (⟨n, by omega⟩ : Fin (n + 2)).val + 1 < n + 2 := by dsimp; omega
  have h2 : ¬ (⟨n, by omega⟩ : Fin (n + 2)).val + 2 < n + 2 := by dsimp; omega
  have h3 : ¬ (⟨n, by omega⟩ : Fin (n + 2)).val + 3 < n + 2 := by dsimp; omega
  rw [dite_eq_left h1, dite_eq_right h2, dite_eq_right h3, sub_zero, sub_zero]

/-- Third-to-last coordinate of the backward sweep (`N = n + 3`):
`x_{N-3} = z_{N-3} - α_{N-3} x_{N-2} - β_{N-3} x_{N-1}`. -/
theorem heptaX_sub_three {n : ℕ} (cStar bStar aStar d a b c y : Fin (n + 3) → K) :
    heptaX cStar bStar aStar d a b c y ⟨n, by omega⟩ =
      heptaZ cStar bStar aStar d a b c y n -
        heptaAlpha cStar bStar aStar d a b c n *
          heptaX cStar bStar aStar d a b c y ⟨n + 1, by omega⟩ -
        heptaBeta cStar bStar aStar d a b c n *
          heptaX cStar bStar aStar d a b c y ⟨n + 2, by omega⟩ := by
  rw [heptaX_eq]
  have h1 : (⟨n, by omega⟩ : Fin (n + 3)).val + 1 < n + 3 := by dsimp; omega
  have h2 : (⟨n, by omega⟩ : Fin (n + 3)).val + 2 < n + 3 := by dsimp; omega
  have h3 : ¬ (⟨n, by omega⟩ : Fin (n + 3)).val + 3 < n + 3 := by dsimp; omega
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right h3, sub_zero]

/-- General backward-sweep coordinate (`j ≤ N - 4`):
`x_j = z_j - α_j x_{j+1} - β_j x_{j+2} - γ_j x_{j+3}`. -/
theorem heptaX_of_add_three_lt {N : ℕ} (cStar bStar aStar d a b c y : Fin N → K)
    {j : Fin N} (hj : j.val + 3 < N) :
    heptaX cStar bStar aStar d a b c y j =
      heptaZ cStar bStar aStar d a b c y j.val -
        heptaAlpha cStar bStar aStar d a b c j.val *
          heptaX cStar bStar aStar d a b c y ⟨j.val + 1, by omega⟩ -
        heptaBeta cStar bStar aStar d a b c j.val *
          heptaX cStar bStar aStar d a b c y ⟨j.val + 2, by omega⟩ -
        heptaGamma cStar bStar aStar d a b c j.val *
          heptaX cStar bStar aStar d a b c y ⟨j.val + 3, hj⟩ := by
  rw [heptaX_eq]
  have h1 : j.val + 1 < N := by omega
  have h2 : j.val + 2 < N := by omega
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left hj]

/-- Equivalence of the unified recurrence with the unrolled phase formulas for `N = m + 6 ≥ 6`:
initial steps `0, 1, 2` and general step formulas `3 ≤ i < N` (without a `flag` restriction and
testing exact zero in `RatFunc K`). -/
theorem hepta_unrolled_eq_of_six_le {m : ℕ} (cStar bStar aStar d a b c y : Fin (m + 6) → K) :
    (heptaMuRaw cStar bStar aStar d a b c 0 = RatFunc.C (d 0) ∧
      heptaDelta cStar bStar aStar d a b c 1 = RatFunc.C (aStar 1) ∧
      heptaMuRaw cStar bStar aStar d a b c 1 =
        RatFunc.C (d 1) -
          heptaAlpha cStar bStar aStar d a b c 0 * heptaDelta cStar bStar aStar d a b c 1 ∧
      heptaDelta cStar bStar aStar d a b c 2 =
        RatFunc.C (aStar 2) -
          heptaAlpha cStar bStar aStar d a b c 0 * RatFunc.C (bStar 2) ∧
      heptaMuRaw cStar bStar aStar d a b c 2 =
        RatFunc.C (d 2) -
          heptaAlpha cStar bStar aStar d a b c 1 * heptaDelta cStar bStar aStar d a b c 2 -
          heptaBeta cStar bStar aStar d a b c 0 * RatFunc.C (bStar 2)) ∧
      (∀ i : Fin (m + 6), 3 ≤ i.val →
        heptaDelta cStar bStar aStar d a b c i.val =
          RatFunc.C (aStar i) -
            heptaAlpha cStar bStar aStar d a b c (i.val - 2) * RatFunc.C (bStar i) -
            RatFunc.C (cStar i) * (heptaBeta cStar bStar aStar d a b c (i.val - 3) -
              heptaAlpha cStar bStar aStar d a b c (i.val - 3) *
                heptaAlpha cStar bStar aStar d a b c (i.val - 2)) ∧
        heptaXi cStar bStar aStar d a b c i.val =
          RatFunc.C (bStar i) -
            heptaAlpha cStar bStar aStar d a b c (i.val - 3) * RatFunc.C (cStar i) ∧
        heptaMuRaw cStar bStar aStar d a b c i.val =
          RatFunc.C (d i) -
            heptaAlpha cStar bStar aStar d a b c (i.val - 1) *
              heptaDelta cStar bStar aStar d a b c i.val -
            heptaBeta cStar bStar aStar d a b c (i.val - 2) *
              heptaXi cStar bStar aStar d a b c i.val -
            heptaGamma cStar bStar aStar d a b c (i.val - 3) * RatFunc.C (cStar i) ∧
        heptaZ cStar bStar aStar d a b c y i.val =
          (RatFunc.C (y i) -
            heptaDelta cStar bStar aStar d a b c i.val *
              heptaZ cStar bStar aStar d a b c y (i.val - 1) -
            heptaXi cStar bStar aStar d a b c i.val *
              heptaZ cStar bStar aStar d a b c y (i.val - 2) -
            RatFunc.C (cStar i) *
              heptaZ cStar bStar aStar d a b c y (i.val - 3)) /
            heptaMu cStar bStar aStar d a b c i.val) := by
  have hf2 : (⟨2, by omega⟩ : Fin (m + 6)) = 2 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < m + 6 by omega)])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi ↦ ?_⟩
  · simpa [heptaDiagAt_of_lt _ (show 0 < m + 6 by omega)] using
      heptaMuRaw_zero cStar bStar aStar d a b c
  · simpa [heptaDiagAt_of_lt _ (show 1 < m + 6 by omega)] using
      heptaDelta_one cStar bStar aStar d a b c
  · simpa [heptaDiagAt_of_lt _ (show 1 < m + 6 by omega)] using
      heptaMuRaw_one cStar bStar aStar d a b c
  · simpa [heptaDiagAt_of_lt _ (show 2 < m + 6 by omega), hf2] using
      heptaDelta_two cStar bStar aStar d a b c
  · simpa [heptaDiagAt_of_lt _ (show 2 < m + 6 by omega), hf2] using
      heptaMuRaw_two cStar bStar aStar d a b c
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [heptaDiagAt_of_lt _ i.isLt] using heptaDelta_of_three_le cStar bStar aStar d a b c hi
    · simpa [heptaDiagAt_of_lt _ i.isLt] using heptaXi_of_three_le cStar bStar aStar d a b c hi
    · simpa [heptaDiagAt_of_lt _ i.isLt] using heptaMuRaw_of_three_le cStar bStar aStar d a b c hi
    · simpa [heptaDiagAt_of_lt _ i.isLt] using
        heptaZ_of_three_le cStar bStar aStar d a b c y hi

end UnrolledEquivalence

/-! ### 2. Literal Algorithm 1 (`flag` guard and `ε` threshold) and counterexamples -/

section LiteralAlgorithm

variable {N : ℕ}

/-- Single-replacement step tuple `(flag_after, δ, ξ, μRaw, μ, α, β, γ)` with exact zero test
guarded by `if !flag` over any field `K`. -/
@[expose] def heptaAlgoFlagAt {K : Type*} [Field K]
    (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    Bool × RatFunc K × RatFunc K × RatFunc K × RatFunc K × RatFunc K × RatFunc K × RatFunc K :=
  let flagPrev := if h1 : 1 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).1 else false
  let α₁ := if h1 : 1 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.1 else 0
  let β₁ := if h1 : 1 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.1 else 0
  let γ₁ := if h1 : 1 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.2 else 0
  let α₂ := if h2 : 2 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.1 else 0
  let β₂ := if h2 : 2 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.1 else 0
  let γ₂ := if h2 : 2 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.2 else 0
  let α₃ := if h3 : 3 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.1 else 0
  let β₃ := if h3 : 3 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.1 else 0
  let γ₃ := if h3 : 3 ≤ i then
    (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.2 else 0
  let aStarI := if 1 ≤ i then heptaDiagAt aStar i else 0
  let bStarI := if 2 ≤ i then heptaDiagAt bStar i else 0
  let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
  let δ := aStarI - α₂ * bStarI - cStarI * (β₃ - α₃ * α₂)
  let ξ := bStarI - α₃ * cStarI
  let μRaw := heptaDiagAt d i - α₁ * δ - β₂ * ξ - γ₃ * cStarI
  let trig : Bool := by
    classical
    exact (!flagPrev) && decide (μRaw = 0)
  let flagNext := flagPrev || trig
  let μ := if trig then (RatFunc.X : RatFunc K) else μRaw
  let α := (heptaDiagAt a i - β₁ * δ - γ₂ * ξ) / μ
  let β := (heptaDiagAt b i - γ₁ * δ) / μ
  let γ := heptaDiagAt c i / μ
  (flagNext, δ, ξ, μRaw, μ, α, β, γ)
termination_by i

/-- Boolean `flag` state after step `i` in `heptaAlgoFlagAt`. -/
@[expose] def heptaAlgoFlagFlag {K : Type*} [Field K] (cStar bStar aStar d a b c : Fin N → K)
    (i : ℕ) : Bool :=
  (heptaAlgoFlagAt cStar bStar aStar d a b c i).1

/-- Pivot $\mu_i$ produced by the literal `if !flag` rule `heptaAlgoFlagAt`. -/
@[expose] def heptaAlgoFlagMu {K : Type*} [Field K] (cStar bStar aStar d a b c : Fin N → K)
    (i : ℕ) : RatFunc K :=
  (heptaAlgoFlagAt cStar bStar aStar d a b c i).2.2.2.2.1

private lemma heptaAlgoFlagAt_unfold {K : Type*} [Field K]
    (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaAlgoFlagAt cStar bStar aStar d a b c i =
      let flagPrev := if 1 ≤ i then heptaAlgoFlagFlag cStar bStar aStar d a b c (i - 1) else false
      let α₁ := if 1 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.1 else 0
      let β₁ := if 1 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.1 else 0
      let γ₁ := if 1 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.2 else 0
      let α₂ := if 2 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.1 else 0
      let β₂ := if 2 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.1 else 0
      let γ₂ := if 2 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.2 else 0
      let α₃ := if 3 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.1 else 0
      let β₃ := if 3 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.1 else 0
      let γ₃ := if 3 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.2 else 0
      let aStarI := if 1 ≤ i then heptaDiagAt aStar i else 0
      let bStarI := if 2 ≤ i then heptaDiagAt bStar i else 0
      let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
      let δ := aStarI - α₂ * bStarI - cStarI * (β₃ - α₃ * α₂)
      let ξ := bStarI - α₃ * cStarI
      let μRaw := heptaDiagAt d i - α₁ * δ - β₂ * ξ - γ₃ * cStarI
      let trig : Bool := by
        classical
        exact (!flagPrev) && decide (μRaw = 0)
      let flagNext := flagPrev || trig
      let μ := if trig then (RatFunc.X : RatFunc K) else μRaw
      let α := (heptaDiagAt a i - β₁ * δ - γ₂ * ξ) / μ
      let β := (heptaDiagAt b i - γ₁ * δ) / μ
      let γ := heptaDiagAt c i / μ
      (flagNext, δ, ξ, μRaw, μ, α, β, γ) := by
  conv_lhs => unfold heptaAlgoFlagAt
  rfl

private lemma heptaAlgoFlagAt_eq_heptaLUAt_of_forall_le {K : Type*} [Field K]
    (cStar bStar aStar d a b c : Fin N → K) (k : ℕ)
    (hnonzero : ∀ j : ℕ, j ≤ k → heptaMuRaw cStar bStar aStar d a b c j ≠ 0) :
    (heptaAlgoFlagAt cStar bStar aStar d a b c k).1 = false ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c k).2.1 =
        heptaDelta cStar bStar aStar d a b c k ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c k).2.2.1 =
        heptaXi cStar bStar aStar d a b c k ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c k).2.2.2.1 =
        heptaMuRaw cStar bStar aStar d a b c k ∧
      heptaAlgoFlagMu cStar bStar aStar d a b c k =
        heptaMu cStar bStar aStar d a b c k ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c k).2.2.2.2.2.1 =
        heptaAlpha cStar bStar aStar d a b c k ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c k).2.2.2.2.2.2.1 =
        heptaBeta cStar bStar aStar d a b c k ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c k).2.2.2.2.2.2.2 =
        heptaGamma cStar bStar aStar d a b c k := by
  induction k using Nat.strongRecOn with
  | ind i ih =>
    have hfPrev : (if 1 ≤ i then heptaAlgoFlagFlag cStar bStar aStar d a b c (i - 1) else false) =
        false := by
      split_ifs with h1
      · exact (ih (i - 1) (by omega) fun j hj ↦ hnonzero j (by omega)).1
      · rfl
    have hα₁ : (if 1 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.1 else 0) =
        if 1 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 1) else 0 := by
      split_ifs with h1
      · exact (ih (i - 1) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.1
      · rfl
    have hβ₁ : (if 1 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.1 else 0) =
        if 1 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 1) else 0 := by
      split_ifs with h1
      · exact (ih (i - 1) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.2.1
      · rfl
    have hγ₁ : (if 1 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.2 else 0) =
        if 1 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 1) else 0 := by
      split_ifs with h1
      · exact (ih (i - 1) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.2.2
      · rfl
    have hα₂ : (if 2 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.1 else 0) =
        if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0 := by
      split_ifs with h2
      · exact (ih (i - 2) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.1
      · rfl
    have hβ₂ : (if 2 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.1 else 0) =
        if 2 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 2) else 0 := by
      split_ifs with h2
      · exact (ih (i - 2) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.2.1
      · rfl
    have hγ₂ : (if 2 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.2 else 0) =
        if 2 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 2) else 0 := by
      split_ifs with h2
      · exact (ih (i - 2) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.2.2
      · rfl
    have hα₃ : (if 3 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.1 else 0) =
        if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0 := by
      split_ifs with h3
      · exact (ih (i - 3) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.1
      · rfl
    have hβ₃ : (if 3 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.1 else 0) =
        if 3 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 3) else 0 := by
      split_ifs with h3
      · exact (ih (i - 3) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.2.1
      · rfl
    have hγ₃ : (if 3 ≤ i then
        (heptaAlgoFlagAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.2 else 0) =
        if 3 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 3) else 0 := by
      split_ifs with h3
      · exact (ih (i - 3) (by omega) fun j hj ↦ hnonzero j (by omega)).2.2.2.2.2.2.2
      · rfl
    have hraw :
        heptaDiagAt d i -
          (if 1 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 1) else 0) *
            ((if 1 ≤ i then heptaDiagAt aStar i else 0) -
              (if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0) *
                (if 2 ≤ i then heptaDiagAt bStar i else 0) -
              (if 3 ≤ i then heptaDiagAt cStar i else 0) *
                ((if 3 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 3) else 0) -
                  (if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0) *
                    (if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0))) -
          (if 2 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 2) else 0) *
            ((if 2 ≤ i then heptaDiagAt bStar i else 0) -
              (if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0) *
                (if 3 ≤ i then heptaDiagAt cStar i else 0)) -
          (if 3 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 3) else 0) *
            (if 3 ≤ i then heptaDiagAt cStar i else 0) ≠ 0 := by
      have hmr := heptaMuRaw_eq cStar bStar aStar d a b c i
      rw [heptaDelta_eq, heptaXi_eq] at hmr
      rw [← hmr]
      exact hnonzero i (le_refl i)
    classical
    have hstep := heptaAlgoFlagAt_unfold cStar bStar aStar d a b c i
    dsimp only at hstep
    rw [hfPrev, hα₁, hβ₁, hγ₁, hα₂, hβ₂, hγ₂, hα₃, hβ₃, hγ₃] at hstep
    have hdec : decide
        (heptaDiagAt d i -
          (if 1 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 1) else 0) *
            ((if 1 ≤ i then heptaDiagAt aStar i else 0) -
              (if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0) *
                (if 2 ≤ i then heptaDiagAt bStar i else 0) -
              (if 3 ≤ i then heptaDiagAt cStar i else 0) *
                ((if 3 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 3) else 0) -
                  (if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0) *
                    (if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0))) -
          (if 2 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 2) else 0) *
            ((if 2 ≤ i then heptaDiagAt bStar i else 0) -
              (if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0) *
                (if 3 ≤ i then heptaDiagAt cStar i else 0)) -
          (if 3 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 3) else 0) *
            (if 3 ≤ i then heptaDiagAt cStar i else 0) = 0) = false :=
      decide_eq_false hraw
    have hstep' : heptaAlgoFlagAt cStar bStar aStar d a b c i =
        (false, heptaDelta cStar bStar aStar d a b c i, heptaXi cStar bStar aStar d a b c i,
          heptaMuRaw cStar bStar aStar d a b c i, heptaMu cStar bStar aStar d a b c i,
          heptaAlpha cStar bStar aStar d a b c i, heptaBeta cStar bStar aStar d a b c i,
          heptaGamma cStar bStar aStar d a b c i) := by
      rw [hstep]
      have hδ := (heptaDelta_eq cStar bStar aStar d a b c i).symm
      have hξ := (heptaXi_eq cStar bStar aStar d a b c i).symm
      have hmr := heptaMuRaw_eq cStar bStar aStar d a b c i
      have hrep : heptaPivotReplaced cStar bStar aStar d a b c i = false := by
        by_contra ht
        simp only [Bool.not_eq_false] at ht
        exact hnonzero i (le_refl i) ((heptaPivotReplaced_eq_true_iff _ _ _ _ _ _ _ i).mp ht)
      have hμ : heptaMu cStar bStar aStar d a b c i = heptaMuRaw cStar bStar aStar d a b c i := by
        rw [heptaMu_eq, hrep]
        rfl
      have hα := heptaAlpha_eq cStar bStar aStar d a b c i
      have hβ := heptaBeta_eq cStar bStar aStar d a b c i
      have hγ := heptaGamma_eq cStar bStar aStar d a b c i
      simp only [Bool.not_false, Bool.true_and, Bool.false_or, hdec, Bool.false_eq_true, ↓reduceIte]
      rw [hδ, hξ, ← hmr, ← hμ, ← hα, ← hβ, ← hγ]
    simp [heptaAlgoFlagMu, hstep']

/-- When no raw pivot at indices `j : Fin N` vanishes in `RatFunc K` (so `flag` remains `false`
throughout), the single-flag symbolic LU state coincides at every index `i : Fin N` with the
unguarded `RatFunc K` recurrence. -/
theorem heptaAlgoFlag_eq_heptaMu_of_flag_free {K : Type*} [Field K]
    (cStar bStar aStar d a b c : Fin N → K)
    (hnonzero : ∀ j : Fin N, heptaMuRaw cStar bStar aStar d a b c j.val ≠ 0) (i : Fin N) :
    (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).1 = false ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).2.1 =
        heptaDelta cStar bStar aStar d a b c i.val ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).2.2.1 =
        heptaXi cStar bStar aStar d a b c i.val ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).2.2.2.1 =
        heptaMuRaw cStar bStar aStar d a b c i.val ∧
      heptaAlgoFlagMu cStar bStar aStar d a b c i.val =
        heptaMu cStar bStar aStar d a b c i.val ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).2.2.2.2.2.1 =
        heptaAlpha cStar bStar aStar d a b c i.val ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).2.2.2.2.2.2.1 =
        heptaBeta cStar bStar aStar d a b c i.val ∧
      (heptaAlgoFlagAt cStar bStar aStar d a b c i.val).2.2.2.2.2.2.2 =
        heptaGamma cStar bStar aStar d a b c i.val :=
  heptaAlgoFlagAt_eq_heptaLUAt_of_forall_le cStar bStar aStar d a b c i.val
    fun j hj ↦ hnonzero ⟨j, Nat.lt_of_le_of_lt hj i.isLt⟩

/-- Non-vacuity witness for `heptaAlgoFlag_eq_heptaMu_of_flag_free`: the invertible
$7 \times 7$ upper unitriangular `(0, 3)`-banded matrix `heptadiag 0 0 0 1 1 1 1` over `ℚ` has
all upper bands nonzero, determinant `1`, and no vanishing raw pivots across `Fin 7`. -/
theorem heptaAlgoFlag_flag_free_witness_fin_seven :
    (let z : Fin 7 → ℚ := 0
    let o : Fin 7 → ℚ := 1
    let A : Matrix (Fin 7) (Fin 7) ℚ := heptadiag z z z o o o o
    IsHeptadiagonal A ∧ A.det = 1 ∧
      (∀ j : Fin 7, heptaMuRaw z z z o o o o j.val ≠ 0) ∧
      ∀ i : Fin 7,
        heptaAlgoFlagFlag z z z o o o o i.val = false ∧
          heptaAlgoFlagMu z z z o o o o i.val = heptaMu z z z o o o o i.val ∧
          heptaMu z z z o o o o i.val = 1) := by
  intro z o A
  have hdiagZ : ∀ k : ℕ, heptaDiagAt z k = 0 := fun k ↦ by
    by_cases hk : k < 7
    · rw [heptaDiagAt_of_lt _ hk]; simp [z]
    · rw [heptaDiagAt_of_ge _ (not_lt.mp hk)]
  have hraw : ∀ j : Fin 7, heptaMuRaw z z z o o o o j.val = 1 := fun j ↦ by
    have hδ : heptaDelta z z z o o o o j.val = 0 := by
      rw [heptaDelta_eq]
      simp only [hdiagZ, ite_self, zero_mul, sub_zero, mul_zero]
    have hξ : heptaXi z z z o o o o j.val = 0 := by
      rw [heptaXi_eq]
      simp only [hdiagZ, ite_self, mul_zero, sub_zero]
    rw [heptaMuRaw_eq, hδ, hξ, heptaDiagAt_of_lt _ j.isLt]
    simp only [hdiagZ, ite_self, mul_zero, sub_zero, o]
    simp
  have hnz : ∀ j : Fin 7, heptaMuRaw z z z o o o o j.val ≠ 0 := fun j ↦ by
    rw [hraw j]; exact one_ne_zero
  have hband : IsHeptadiagonal A := isHeptadiagonal_heptadiag z z z o o o o
  have hUtri : A.IsUpperTriangular := fun i j hij ↦ by
    have hlt : j.val < i.val := hij
    dsimp [A]
    rcases (by omega : i.val = j.val + 1 ∨ i.val = j.val + 2 ∨
        i.val = j.val + 3 ∨ (i : ℤ) - (j : ℤ) > 3) with h1 | h2 | h3 | hgt
    · rw [heptadiag_apply_subOne _ _ _ _ _ _ _ h1]; rfl
    · rw [heptadiag_apply_subTwo _ _ _ _ _ _ _ h2]; rfl
    · rw [heptadiag_apply_subThree _ _ _ _ _ _ _ h3]; rfl
    · exact heptadiag_apply_of_dist_gt _ _ _ _ _ _ _ (Or.inl hgt)
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hUtri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp [A]
    rw [heptadiag_apply_self]
    rfl
  refine ⟨hband, hdet, hnz, fun i ↦ ?_⟩
  have hfg := heptaAlgoFlag_eq_heptaMu_of_flag_free z z z o o o o hnz i
  have hrep : heptaPivotReplaced z z z o o o o i.val = false := by
    by_contra ht
    simp only [Bool.not_eq_false] at ht
    exact hnz i ((heptaPivotReplaced_eq_true_iff _ _ _ _ _ _ _ i.val).mp ht)
  have hμ1 : heptaMu z z z o o o o i.val = 1 := by
    simp only [heptaMu_eq, hrep, Bool.false_eq_true, ↓reduceIte, hraw i]
  exact ⟨hfg.1, hfg.2.2.2.2.1, hμ1⟩

/-- Counterexample for single-replacement `flag` guard: the $7 \times 7$ heptadiagonal matrix
with upper-left $4 \times 4$ block $\mathrm{swap}(0,2)\mathrm{swap}(1,3)$ and $I_3$ on the lower
right is invertible ($\det(A) = 1$), yet under the single-replacement `if !flag` rule:
1. `flag` is triggered at `i = 0` (`μ₀ = RatFunc.X`),
2. `μ₁ = 0` identically in `RatFunc ℝ`, causing division by zero at index `1`,
3. the product `∏ i, heptaAlgoFlagMu ... i.val = 0 ≠ 1 = A.det` (refuting determinant recovery),
4. whereas the repaired solver `heptaMatrixSolve` keeps every `heptaMu ≠ 0`, preserves
   determinant factorization at $\mathrm{symb} = 0$, and solves `A *ᵥ heptaMatrixSolve A y = y` for
   every `y`. -/
theorem counterexample_algo1_flag_bug_fin_seven :
    (let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 2 * Equiv.swap 1 3
    let A : Matrix (Fin 7) (Fin 7) ℝ := σ.permMatrix ℝ
    let cStar := heptaSubVec A 3
    let bStar := heptaSubVec A 2
    let aStar := heptaSubVec A 1
    let d := heptaSupVec A 0
    let a := heptaSupVec A 1
    let b := heptaSupVec A 2
    let c := heptaSupVec A 3
    IsHeptadiagonal A ∧ A.det = 1 ∧
      heptaAlgoFlagFlag cStar bStar aStar d a b c 0 = true ∧
      heptaAlgoFlagMu cStar bStar aStar d a b c 1 = 0 ∧
      (∏ i : Fin 7, heptaAlgoFlagMu cStar bStar aStar d a b c i.val) = 0 ∧
      (∀ i : Fin 7, heptaMu cStar bStar aStar d a b c i.val ≠ 0) ∧
      RatFunc.eval (RingHom.id ℝ) 0
        (∏ i : Fin 7, heptaMu cStar bStar aStar d a b c i.val) = A.det ∧
      ∀ y : Fin 7 → ℝ, A.mulVec (heptaMatrixSolve A y) = y) := by
  intro σ A cStar bStar aStar d a b c
  have hA_eq : ∀ i j : Fin 7, A i j = if σ i = j then (1 : ℝ) else 0 := fun i j ↦ by
    simp [A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hEntry : ∀ i j : Fin 7, σ i ≠ j → A i j = 0 := fun i j h ↦ by
    rw [hA_eq, ite_eq_right h]
  have hband : IsHeptadiagonal A := by
    rw [isHeptadiagonal_def]
    intro i j hij
    refine hEntry i j ?_
    fin_cases i <;> fin_cases j <;> simp only at hij ⊢ <;> first | (exfalso; omega) | decide
  have hdet : A.det = 1 := by
    change (σ.permMatrix ℝ).det = 1
    rw [Matrix.det_permutation]
    have hsign : Equiv.Perm.sign σ = 1 := by
      simp [σ, Equiv.Perm.sign_mul]
    simp [hsign]
  have hd0 : d 0 = 0 := by
    dsimp [d]; rw [heptaSupVec_apply_of_lt _ 0 (by omega)]; exact hEntry _ _ (by decide)
  have hd1 : d 1 = 0 := by
    dsimp [d]; rw [heptaSupVec_apply_of_lt _ 0 (by decide)]; exact hEntry _ _ (by decide)
  have ha0 : a 0 = 0 := by
    dsimp [a]; rw [heptaSupVec_apply_of_lt _ 1 (by decide)]; exact hEntry _ _ (by decide)
  have haS1 : aStar 1 = 0 := by
    dsimp [aStar]; rw [heptaSubVec_apply_of_le _ 1 (by decide)]; exact hEntry _ _ (by decide)
  have hc0 : c 0 = 0 := by
    dsimp [c]; rw [heptaSupVec_apply_of_lt _ 3 (by decide)]; exact hEntry _ _ (by decide)
  have hstep0 : heptaAlgoFlagAt cStar bStar aStar d a b c 0 =
      (true, 0, 0, 0, RatFunc.X, 0, heptaDiagAt b 0 / RatFunc.X, 0) := by
    classical
    rw [heptaAlgoFlagAt_unfold]
    have hdiag : heptaDiagAt d 0 = 0 := by
      rw [heptaDiagAt_of_lt _ (by omega)]; change RatFunc.C (d 0) = 0; rw [hd0, map_zero]
    have hdiagA : heptaDiagAt a 0 = 0 := by
      rw [heptaDiagAt_of_lt _ (by omega)]; change RatFunc.C (a 0) = 0; rw [ha0, map_zero]
    have hdiagC : heptaDiagAt c 0 = 0 := by
      rw [heptaDiagAt_of_lt _ (by omega)]; change RatFunc.C (c 0) = 0; rw [hc0, map_zero]
    simp only [show ¬ 1 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, show ¬ 3 ≤ 0 by omega, ↓reduceIte,
      Bool.not_false, Bool.true_and, Bool.false_or, hdiag, hdiagA, hdiagC, mul_zero, sub_zero,
      decide_true, zero_div]
  have hflag0 : heptaAlgoFlagFlag cStar bStar aStar d a b c 0 = true := by
    rw [heptaAlgoFlagFlag, hstep0]
  have hmu1 : heptaAlgoFlagMu cStar bStar aStar d a b c 1 = 0 := by
    classical
    rw [heptaAlgoFlagMu, heptaAlgoFlagAt_unfold]
    have hdiagD1 : heptaDiagAt d 1 = 0 := by
      rw [heptaDiagAt_of_lt _ (by omega)]; change RatFunc.C (d 1) = 0; rw [hd1, map_zero]
    have hdiagA1 : heptaDiagAt aStar 1 = 0 := by
      rw [heptaDiagAt_of_lt _ (by omega)]; change RatFunc.C (aStar 1) = 0; rw [haS1, map_zero]
    simp only [Nat.le_refl, ↓reduceIte, show ¬ 2 ≤ 1 by omega, show ¬ 3 ≤ 1 by omega,
      heptaAlgoFlagFlag, hstep0, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      hdiagD1, hdiagA1, mul_zero, sub_zero]
  have hprod0 : (∏ i : Fin 7, heptaAlgoFlagMu cStar bStar aStar d a b c i.val) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 7)) hmu1
  refine ⟨hband, hdet, hflag0, hmu1, hprod0, fun i ↦ heptaMu_ne_zero _ _ _ _ _ _ _ i.val, ?_,
    fun y ↦ mulVec_heptaMatrixSolve_of_det_ne_zero hband (by rw [hdet]; exact one_ne_zero) y⟩
  rw [eval_zero_prod_heptaMu_eq_det, heptadiag_extract_eq_of_isHeptadiagonal hband]

/-- Extract the `i`-th entry of `v : Fin N → ℝ` over `ℝ`, returning `0` when `i ≥ N`. -/
@[expose] def heptaRealAt (v : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : i < N then v ⟨i, h⟩ else 0

@[simp]
theorem heptaRealAt_of_lt (v : Fin N → ℝ) {i : ℕ} (h : i < N) :
    heptaRealAt v i = v ⟨i, h⟩ := by
  simp [heptaRealAt, h]

@[simp]
theorem heptaRealAt_of_ge (v : Fin N → ℝ) {i : ℕ} (h : N ≤ i) :
    heptaRealAt v i = 0 := by
  simp [heptaRealAt, not_lt.mpr h]

/-- Combined real-scalar and symbolic LU state `(flagAfter, μReal, αReal, βReal, γReal, δ, ξ,
μRaw, μ, α, β, γ)` over `ℝ` with threshold `ε : ℝ`, testing `|μRaw| < ε` while `!flag`. -/
@[expose] def heptaAlgoEpsAt (cStar bStar aStar d a b c : Fin N → ℝ) (ε : ℝ) (i : ℕ) :
    Bool × ℝ × ℝ × ℝ × ℝ × RatFunc ℝ × RatFunc ℝ × RatFunc ℝ × RatFunc ℝ ×
      RatFunc ℝ × RatFunc ℝ × RatFunc ℝ :=
  let flagPrev := if h1 : 1 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).1 else false
  let α₁R := if h1 : 1 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.1 else 0
  let β₁R := if h1 : 1 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.1 else 0
  let γ₁R := if h1 : 1 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.1 else 0
  let α₂R := if h2 : 2 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.1 else 0
  let β₂R := if h2 : 2 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.1 else 0
  let γ₂R := if h2 : 2 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.1 else 0
  let α₃R := if h3 : 3 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.1 else 0
  let β₃R := if h3 : 3 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.1 else 0
  let γ₃R := if h3 : 3 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.1 else 0
  let aSR := if 1 ≤ i then heptaRealAt aStar i else 0
  let bSR := if 2 ≤ i then heptaRealAt bStar i else 0
  let cSR := if 3 ≤ i then heptaRealAt cStar i else 0
  let δR := aSR - α₂R * bSR - cSR * (β₃R - α₃R * α₂R)
  let ξR := bSR - α₃R * cSR
  let μRawR := heptaRealAt d i - α₁R * δR - β₂R * ξR - γ₃R * cSR
  let α₁ := if h1 : 1 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.2.2.2.2.2.1 else 0
  let β₁ := if h1 : 1 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.2.2.2.2.2.2.1 else 0
  let γ₁ := if h1 : 1 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.2.2.2.2.2.2.2 else 0
  let α₂ := if h2 : 2 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.2.2.2.2.2.1 else 0
  let β₂ := if h2 : 2 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.2.2.2.2.2.2.1 else 0
  let γ₂ := if h2 : 2 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.2.2.2.2.2.2.2 else 0
  let α₃ := if h3 : 3 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.2.2.2.2.2.1 else 0
  let β₃ := if h3 : 3 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.2.2.2.2.2.2.1 else 0
  let γ₃ := if h3 : 3 ≤ i then
    (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.2.2.2.2.2.2.2 else 0
  let aStarI := if 1 ≤ i then heptaDiagAt aStar i else 0
  let bStarI := if 2 ≤ i then heptaDiagAt bStar i else 0
  let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
  let δ := aStarI - α₂ * bStarI - cStarI * (β₃ - α₃ * α₂)
  let ξ := bStarI - α₃ * cStarI
  let μRaw := heptaDiagAt d i - α₁ * δ - β₂ * ξ - γ₃ * cStarI
  let trig : Bool := by
    classical
    exact (!flagPrev) && decide (|μRawR| < ε)
  let flagNext := flagPrev || trig
  let μ := if trig then (RatFunc.X : RatFunc ℝ) else μRaw
  let α := (heptaDiagAt a i - β₁ * δ - γ₂ * ξ) / μ
  let β := (heptaDiagAt b i - γ₁ * δ) / μ
  let γ := heptaDiagAt c i / μ
  let αR := (heptaRealAt a i - β₁R * δR - γ₂R * ξR) / μRawR
  let βR := (heptaRealAt b i - γ₁R * δR) / μRawR
  let γR := heptaRealAt c i / μRawR
  (flagNext, μRawR, αR, βR, γR, δ, ξ, μRaw, μ, α, β, γ)
termination_by i

/-- Boolean `flag` after step `i` in `heptaAlgoEpsAt`. -/
@[expose] def heptaAlgoEpsFlag (cStar bStar aStar d a b c : Fin N → ℝ) (ε : ℝ) (i : ℕ) : Bool :=
  (heptaAlgoEpsAt cStar bStar aStar d a b c ε i).1

/-- Pivot $\mu_i$ produced by the threshold-`ε` variant `heptaAlgoEpsAt`. -/
@[expose] def heptaAlgoEpsMu (cStar bStar aStar d a b c : Fin N → ℝ) (ε : ℝ) (i : ℕ) :
    RatFunc ℝ :=
  (heptaAlgoEpsAt cStar bStar aStar d a b c ε i).2.2.2.2.2.2.2.2.1

/-- Downward sweep `z_i` in the threshold-`ε` variant `heptaAlgoEpsAt`. -/
@[expose] def heptaAlgoEpsZ (cStar bStar aStar d a b c y : Fin N → ℝ) (ε : ℝ) (i : ℕ) :
    RatFunc ℝ :=
  let st := heptaAlgoEpsAt cStar bStar aStar d a b c ε i
  let δ := st.2.2.2.2.2.1
  let ξ := st.2.2.2.2.2.2.1
  let μ := st.2.2.2.2.2.2.2.2.1
  let z₁ := if h1 : 1 ≤ i then heptaAlgoEpsZ cStar bStar aStar d a b c y ε (i - 1) else 0
  let z₂ := if h2 : 2 ≤ i then heptaAlgoEpsZ cStar bStar aStar d a b c y ε (i - 2) else 0
  let z₃ := if h3 : 3 ≤ i then heptaAlgoEpsZ cStar bStar aStar d a b c y ε (i - 3) else 0
  let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
  (heptaDiagAt y i - δ * z₁ - ξ * z₂ - cStarI * z₃) / μ
termination_by i

/-- Upward sweep `x_j` in the threshold-`ε` variant `heptaAlgoEpsAt`. -/
@[expose] def heptaAlgoEpsX (cStar bStar aStar d a b c y : Fin N → ℝ) (ε : ℝ) (j : Fin N) :
    RatFunc ℝ :=
  let st := heptaAlgoEpsAt cStar bStar aStar d a b c ε j.val
  let α := st.2.2.2.2.2.2.2.2.2.1
  let β := st.2.2.2.2.2.2.2.2.2.2.1
  let γ := st.2.2.2.2.2.2.2.2.2.2.2
  let t1 := if h1 : j.val + 1 < N then
    α * heptaAlgoEpsX cStar bStar aStar d a b c y ε ⟨j.val + 1, h1⟩ else 0
  let t2 := if h2 : j.val + 2 < N then
    β * heptaAlgoEpsX cStar bStar aStar d a b c y ε ⟨j.val + 2, h2⟩ else 0
  let t3 := if h3 : j.val + 3 < N then
    γ * heptaAlgoEpsX cStar bStar aStar d a b c y ε ⟨j.val + 3, h3⟩ else 0
  heptaAlgoEpsZ cStar bStar aStar d a b c y ε j.val - t1 - t2 - t3
termination_by N - j.val

private lemma heptaAlgoEpsAt_unfold (cStar bStar aStar d a b c : Fin N → ℝ) (ε : ℝ) (i : ℕ) :
    heptaAlgoEpsAt cStar bStar aStar d a b c ε i =
      let flagPrev := if 1 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).1 else false
      let α₁R := if 1 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.1 else 0
      let β₁R := if 1 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.1 else 0
      let γ₁R := if 1 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.1 else 0
      let α₂R := if 2 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.1 else 0
      let β₂R := if 2 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.1 else 0
      let γ₂R := if 2 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.1 else 0
      let α₃R := if 3 ≤ i then (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.1 else 0
      let β₃R := if 3 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.1 else 0
      let γ₃R := if 3 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.1 else 0
      let aSR := if 1 ≤ i then heptaRealAt aStar i else 0
      let bSR := if 2 ≤ i then heptaRealAt bStar i else 0
      let cSR := if 3 ≤ i then heptaRealAt cStar i else 0
      let δR := aSR - α₂R * bSR - cSR * (β₃R - α₃R * α₂R)
      let ξR := bSR - α₃R * cSR
      let μRawR := heptaRealAt d i - α₁R * δR - β₂R * ξR - γ₃R * cSR
      let α₁ := if 1 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.2.2.2.2.2.1 else 0
      let β₁ := if 1 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.2.2.2.2.2.2.1 else 0
      let γ₁ := if 1 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).2.2.2.2.2.2.2.2.2.2.2 else 0
      let α₂ := if 2 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.2.2.2.2.2.1 else 0
      let β₂ := if 2 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.2.2.2.2.2.2.1 else 0
      let γ₂ := if 2 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 2)).2.2.2.2.2.2.2.2.2.2.2 else 0
      let α₃ := if 3 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.2.2.2.2.2.1 else 0
      let β₃ := if 3 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.2.2.2.2.2.2.1 else 0
      let γ₃ := if 3 ≤ i then
        (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 3)).2.2.2.2.2.2.2.2.2.2.2 else 0
      let aStarI := if 1 ≤ i then heptaDiagAt aStar i else 0
      let bStarI := if 2 ≤ i then heptaDiagAt bStar i else 0
      let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
      let δ := aStarI - α₂ * bStarI - cStarI * (β₃ - α₃ * α₂)
      let ξ := bStarI - α₃ * cStarI
      let μRaw := heptaDiagAt d i - α₁ * δ - β₂ * ξ - γ₃ * cStarI
      let trig : Bool := by
        classical
        exact (!flagPrev) && decide (|μRawR| < ε)
      let flagNext := flagPrev || trig
      let μ := if trig then (RatFunc.X : RatFunc ℝ) else μRaw
      let α := (heptaDiagAt a i - β₁ * δ - γ₂ * ξ) / μ
      let β := (heptaDiagAt b i - γ₁ * δ) / μ
      let γ := heptaDiagAt c i / μ
      let αR := (heptaRealAt a i - β₁R * δR - γ₂R * ξR) / μRawR
      let βR := (heptaRealAt b i - γ₁R * δR) / μRawR
      let γR := heptaRealAt c i / μRawR
      (flagNext, μRawR, αR, βR, γR, δ, ξ, μRaw, μ, α, β, γ) := by
  conv_lhs => unfold heptaAlgoEpsAt
  rfl

/-- Evaluating `heptaAlgoEpsFlag` at step `0` tests `|d 0| < ε`. -/
theorem heptaAlgoEpsFlag_zero_eq_decide {n : ℕ} (cStar bStar aStar d a b c : Fin (n + 1) → ℝ)
    (ε : ℝ) :
    heptaAlgoEpsFlag cStar bStar aStar d a b c ε 0 = decide (|d 0| < ε) := by
  classical
  rw [heptaAlgoEpsFlag, heptaAlgoEpsAt_unfold]
  simp only [show ¬ 1 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, show ¬ 3 ≤ 0 by omega, ↓reduceIte,
    Bool.not_false, Bool.true_and, Bool.false_or, mul_zero, sub_zero,
    heptaRealAt_of_lt _ (Nat.zero_lt_succ n)]
  rfl

/-- Counterexample for positive threshold `ε > 0`: for every `ε > 0`, the $7 \times 7$
invertible diagonal (hence heptadiagonal) matrix $A = \mathrm{diag}(\varepsilon / 2, 1, \dots, 1)$
has $\det(A) = \varepsilon / 2 \neq 0$, yet testing `|μ₀| < ε` replaces the nonzero pivot
$\mu_0 = \varepsilon / 2$ by `RatFunc.X`. Consequently:
1. `RatFunc.eval (RingHom.id ℝ) 0 (∏ i, heptaAlgoEpsMu ... i.val) = 0 ≠ A.det`,
2. for `y = Pi.single 0 1`, `heptaAlgoEpsX ... 0` has denominator `Polynomial.X` vanishing at `0`,
   so `RatFunc.eval (RingHom.id ℝ) 0 (heptaAlgoEpsX ... 0) = 0 ≠ (A⁻¹ *ᵥ y) 0`,
3. whereas `heptaMatrixSolve` solves `A *ᵥ heptaMatrixSolve A y = y` exactly. -/
theorem counterexample_algo1_eps_pos_fin_seven {ε : ℝ} (hε : 0 < ε) :
    (let d₀ : Fin 7 → ℝ := fun i ↦ if i = 0 then ε / 2 else 1
    let A : Matrix (Fin 7) (Fin 7) ℝ := Matrix.diagonal d₀
    let cStar := heptaSubVec A 3
    let bStar := heptaSubVec A 2
    let aStar := heptaSubVec A 1
    let d := heptaSupVec A 0
    let a := heptaSupVec A 1
    let b := heptaSupVec A 2
    let c := heptaSupVec A 3
    let y : Fin 7 → ℝ := Pi.single 0 1
    let x0 := heptaAlgoEpsX cStar bStar aStar d a b c y ε 0
    IsHeptadiagonal A ∧ A.det = ε / 2 ∧ A.det ≠ 0 ∧
      heptaAlgoEpsMu cStar bStar aStar d a b c ε 0 = RatFunc.X ∧
      RatFunc.eval (RingHom.id ℝ) 0
        (∏ i : Fin 7, heptaAlgoEpsMu cStar bStar aStar d a b c ε i.val) = 0 ∧
      x0.denom.eval 0 = 0 ∧
      RatFunc.eval (RingHom.id ℝ) 0 x0 ≠ (A⁻¹ *ᵥ y) 0 ∧
      A.mulVec (heptaMatrixSolve A y) = y) := by
  intro d₀ A cStar bStar aStar d a b c y x0
  have hband : IsHeptadiagonal A := by
    rw [isHeptadiagonal_def]
    intro i j hij
    exact Matrix.diagonal_apply_ne d₀ fun h ↦ by subst h; omega
  have hdet : A.det = ε / 2 := by
    rw [show A = Matrix.diagonal d₀ from rfl, Matrix.det_diagonal, Fin.prod_univ_seven]
    simp [d₀]
  have hdet_ne : A.det ≠ 0 := by rw [hdet]; linarith
  have hstep0 : heptaAlgoEpsAt cStar bStar aStar d a b c ε 0 =
      (true, ε / 2, 0, 0, 0, 0, 0, RatFunc.C (ε / 2), RatFunc.X, 0, 0, 0) := by
    classical
    rw [heptaAlgoEpsAt_unfold]
    have ha0 : heptaDiagAt a 0 = 0 := by rw [heptaDiagAt_of_lt _ (by omega)]; simp [a, A]
    have hb0 : heptaDiagAt b 0 = 0 := by rw [heptaDiagAt_of_lt _ (by omega)]; simp [b, A]
    have hc0 : heptaDiagAt c 0 = 0 := by rw [heptaDiagAt_of_lt _ (by omega)]; simp [c, A]
    have haR0 : heptaRealAt a 0 = 0 := by rw [heptaRealAt_of_lt _ (by omega)]; simp [a, A]
    have hbR0 : heptaRealAt b 0 = 0 := by rw [heptaRealAt_of_lt _ (by omega)]; simp [b, A]
    have hcR0 : heptaRealAt c 0 = 0 := by rw [heptaRealAt_of_lt _ (by omega)]; simp [c, A]
    have hd0 : heptaDiagAt d 0 = RatFunc.C (ε / 2) := by
      rw [heptaDiagAt_of_lt _ (by omega)]; simp [d, A, d₀]
    have hdec : decide (|ε / 2| < ε) = true :=
      decide_eq_true (by rw [abs_of_pos (by linarith)]; linarith)
    have hdR0 : heptaRealAt d 0 = ε / 2 := by
      rw [heptaRealAt_of_lt _ (by omega)]; simp [d, A, d₀]
    simp only [show ¬ 1 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, show ¬ 3 ≤ 0 by omega, ↓reduceIte,
      Bool.not_false, Bool.true_and, Bool.false_or, ha0, hb0, hc0, haR0, hbR0, hcR0, hd0, hdR0,
      hdec, mul_zero, sub_zero, zero_div]
  have hmu0 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 0 = RatFunc.X := by
    rw [heptaAlgoEpsMu, hstep0]
  have hstep_ge : ∀ i : ℕ, 1 ≤ i → i < 7 →
      (heptaAlgoEpsAt cStar bStar aStar d a b c ε i).1 = true ∧
      heptaAlgoEpsMu cStar bStar aStar d a b c ε i = 1 := by
    intro i hi1 hi7
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hflagPrev : (heptaAlgoEpsAt cStar bStar aStar d a b c ε (i - 1)).1 = true := by
        rcases eq_or_lt_of_le hi1 with rfl | hgt
        · rw [show 1 - 1 = 0 from rfl, hstep0]
        · exact (ih (i - 1) (by omega) (by omega) (by omega)).1
      classical
      rw [heptaAlgoEpsMu, heptaAlgoEpsAt_unfold]
      have haSi : (if 1 ≤ i then heptaDiagAt aStar i else 0) = 0 := by
        dsimp [aStar]
        rw [ite_eq_left hi1, heptaDiagAt_of_lt _ hi7,
          heptaSubVec_apply_of_le _ 1 (by simpa using hi1)]
        have hne : (⟨i, hi7⟩ : Fin 7) ≠ ⟨i - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [A, Matrix.diagonal_apply_ne _ hne]
      have hbSi : (if 2 ≤ i then heptaDiagAt bStar i else 0) = 0 := by
        split_ifs with h2
        · dsimp [bStar]
          rw [heptaDiagAt_of_lt _ hi7, heptaSubVec_apply_of_le _ 2 (by simpa using h2)]
          have hne : (⟨i, hi7⟩ : Fin 7) ≠ ⟨i - 2, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [A, Matrix.diagonal_apply_ne _ hne]
        · rfl
      have hcSi : (if 3 ≤ i then heptaDiagAt cStar i else 0) = 0 := by
        split_ifs with h3
        · dsimp [cStar]
          rw [heptaDiagAt_of_lt _ hi7, heptaSubVec_apply_of_le _ 3 (by simpa using h3)]
          have hne : (⟨i, hi7⟩ : Fin 7) ≠ ⟨i - 3, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [A, Matrix.diagonal_apply_ne _ hne]
        · rfl
      have hdi : heptaDiagAt d i = 1 := by
        dsimp [d]
        rw [heptaDiagAt_of_lt _ hi7, heptaSupVec_apply_of_lt _ 0 (by omega)]
        have hne0 : (⟨i, hi7⟩ : Fin 7) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [A, d₀, hne0]
      dsimp only
      rw [ite_eq_left hi1, hflagPrev]
      simp only [Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
        haSi, hbSi, hcSi, hdi, mul_zero, sub_zero, zero_mul, and_self]
  have hprod : (∏ i : Fin 7, heptaAlgoEpsMu cStar bStar aStar d a b c ε i.val) = RatFunc.X := by
    rw [Fin.prod_univ_seven, Fin.val_zero, hmu0]
    have h1 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 1 = 1 :=
      (hstep_ge 1 (by omega) (by omega)).2
    have h2 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 2 = 1 :=
      (hstep_ge 2 (by omega) (by omega)).2
    have h3 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 3 = 1 :=
      (hstep_ge 3 (by omega) (by omega)).2
    have h4 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 4 = 1 :=
      (hstep_ge 4 (by omega) (by omega)).2
    have h5 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 5 = 1 :=
      (hstep_ge 5 (by omega) (by omega)).2
    have h6 : heptaAlgoEpsMu cStar bStar aStar d a b c ε 6 = 1 :=
      (hstep_ge 6 (by omega) (by omega)).2
    change RatFunc.X * heptaAlgoEpsMu cStar bStar aStar d a b c ε 1 *
        heptaAlgoEpsMu cStar bStar aStar d a b c ε 2 *
        heptaAlgoEpsMu cStar bStar aStar d a b c ε 3 *
        heptaAlgoEpsMu cStar bStar aStar d a b c ε 4 *
        heptaAlgoEpsMu cStar bStar aStar d a b c ε 5 *
        heptaAlgoEpsMu cStar bStar aStar d a b c ε 6 = RatFunc.X
    rw [h1, h2, h3, h4, h5, h6]
    ring
  have hx0 : x0 = (RatFunc.X : RatFunc ℝ)⁻¹ := by
    dsimp [x0]
    conv_lhs => unfold heptaAlgoEpsX
    rw [Fin.val_zero, hstep0]
    have hz0 : heptaAlgoEpsZ cStar bStar aStar d a b c y ε 0 = (RatFunc.X : RatFunc ℝ)⁻¹ := by
      conv_lhs => unfold heptaAlgoEpsZ
      have hy0 : heptaDiagAt y 0 = 1 := by
        rw [heptaDiagAt_of_lt _ (by omega)]; simp [y]
      rw [hstep0, hy0]
      simp
    simp [hz0]
  have hden0 : x0.denom.eval 0 = 0 := by
    rw [hx0, show (RatFunc.X : RatFunc ℝ)⁻¹ =
      algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X by simp]
    rw [RatFunc.denom_div (1 : ℝ[X]) Polynomial.X_ne_zero]
    simp
  have hev0 : RatFunc.eval (RingHom.id ℝ) 0 x0 = 0 := by
    rw [RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero (by rw [Polynomial.eval₂_id]; exact hden0)]
  have hinv0 : (A⁻¹ *ᵥ y) 0 = 2 / ε := by
    have hinv_diag : A⁻¹ = Matrix.diagonal (fun i ↦ (d₀ i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show A = Matrix.diagonal d₀ from rfl, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : d₀ i ≠ 0 := by dsimp [d₀]; split_ifs <;> linarith
        simp [mul_inv_cancel₀ hne]
      · simp [hij]
    rw [hinv_diag, Matrix.mulVec_diagonal]
    simp [d₀, y]
  refine ⟨hband, hdet, hdet_ne, hmu0, ?_, hden0, ?_,
    mulVec_heptaMatrixSolve_of_det_ne_zero hband hdet_ne y⟩
  · rw [hprod, RatFunc.eval_X]
  · rw [hev0, hinv0]
    have h2 : (2 / ε : ℝ) ≠ 0 := div_ne_zero two_ne_zero (by linarith)
    exact h2.symm

/-- Counterexample for unperturbed leading minors: on the invertible $7 \times 7$ heptadiagonal
matrix from `counterexample_algo1_flag_bug_fin_seven`, the unperturbed leading principal minors
$M_0$ and $M_1$ vanish, so $\prod_{i=0}^{5} M_i = 0$ (dividing by $0$ in the unperturbed minor
ratio formula), whereas for `heptaPerturbed` every leading minor is nonzero and the perturbed
minor-ratio telescoping identity holds. -/
theorem counterexample_unperturbed_minor_fin_seven :
    (let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 2 * Equiv.swap 1 3
    let A : Matrix (Fin 7) (Fin 7) ℝ := σ.permMatrix ℝ
    let cStar := heptaSubVec A 3
    let bStar := heptaSubVec A 2
    let aStar := heptaSubVec A 1
    let d := heptaSupVec A 0
    let a := heptaSupVec A 1
    let b := heptaSupVec A 2
    let c := heptaSupVec A 3
    IsHeptadiagonal A ∧ A.det = 1 ∧
      leadingPrincipalMinor A 0 = 0 ∧
      (∏ i : Fin 6, leadingPrincipalMinor A i.castSucc) = 0 ∧
      (∀ k : Fin 7, leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) k ≠ 0) ∧
      (∏ i : Fin 7, heptaMu cStar bStar aStar d a b c i.val) =
        (∏ i : Fin 7, leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i) /
          (∏ i : Fin 6,
            leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i.castSucc)) := by
  intro σ A cStar bStar aStar d a b c
  have hband : IsHeptadiagonal A := (counterexample_algo1_flag_bug_fin_seven).1
  have hdet : A.det = 1 := (counterexample_algo1_flag_bug_fin_seven).2.1
  have hm0 : leadingPrincipalMinor A 0 = 0 := by
    rw [leadingPrincipalMinor_zero]
    have hA00 : A 0 0 = if σ 0 = 0 then (1 : ℝ) else 0 := by
      simp [A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hne : σ 0 ≠ 0 := by decide
    rw [hA00, ite_eq_right hne]
  have hprod0 : (∏ i : Fin 6, leadingPrincipalMinor A i.castSucc) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 6)) hm0
  have heq2 := prod_heptaMu_eq_prod_leadingPrincipalMinors_div cStar bStar aStar d a b c
  exact ⟨hband, hdet, hm0, hprod0,
    fun k ↦ leadingPrincipalMinor_heptaPerturbed_ne_zero cStar bStar aStar d a b c k, heq2.2.1⟩

end LiteralAlgorithm

/-! ### 3. Concrete non-degenerate `7 × 7` intended-domain witness -/

section NonVacuityWitness

/-- Lower unitriangular factor of the $7 \times 7$ non-degenerate witness matrix. -/
@[expose] def witnessL : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun i j ↦
    if i.val < j.val then 0
    else if i = j then 1
    else if i.val = 4 ∧ j.val = 1 then 0
    else if i.val ≤ 1 then 0
    else if i.val = 5 ∧ j.val ≤ 1 then 0
    else if i.val = 6 ∧ j.val ≤ 2 then 0
    else 1

/-- Upper unitriangular factor of the $7 \times 7$ non-degenerate witness matrix. -/
@[expose] def witnessU : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun i j ↦
    if j.val < i.val then 0
    else if i = j then 1
    else if i.val = 0 ∧ 5 ≤ j.val then 0
    else if i.val = 1 ∧ 4 ≤ j.val then 0
    else if i.val = 2 ∧ 6 ≤ j.val then 0
    else 1

/-- Explicit $7 \times 7$ invertible heptadiagonal witness matrix over `ℚ` formed as
`witnessL * (Equiv.swap 0 1).permMatrix ℚ * witnessU`. -/
@[expose] def witnessA : Matrix (Fin 7) (Fin 7) ℚ :=
  witnessL * ((Equiv.swap (0 : Fin 7) 1).permMatrix ℚ) * witnessU

private def witnessLInt : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ => 0
  | 1, 1 => 1 | 1, _ => 0
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, _ => 0
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, _ => 0
  | 4, 0 => 1 | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 1 | 4, _ => 0
  | 5, 2 => 1 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 1 | 5, _ => 0
  | 6, 3 => 1 | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 1 | 6, _ => 0
  | _, _ => 0

private def witnessUInt : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, _ => 0
  | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, _ => 0
  | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 1 | 2, _ => 0
  | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => 1 | 3, _ => 0
  | 4, 4 => 1 | 4, 5 => 1 | 4, 6 => 1 | 4, _ => 0
  | 5, 5 => 1 | 5, 6 => 1 | 5, _ => 0
  | 6, 6 => 1 | 6, _ => 0
  | _, _ => 0

private def witnessTableInt : ℕ → ℕ → ℤ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, _ => 0
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 3 | 2, 4 => 2 | 2, 5 => 1 | 2, 6 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 3 | 3, 5 => 2 | 3, 6 => 1
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 3 | 4, 5 => 3 | 4, 6 => 2
  | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 3 | 5, 5 => 4 | 5, 6 => 3
  | 6, 0 => 0 | 6, 1 => 0 | 6, 2 => 0 | 6, 3 => 1 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 4
  | _, _ => 0

private lemma witnessL_eq_int :
    witnessL = (Matrix.of fun i j : Fin 7 ↦ witnessLInt i.val j.val).map (Int.castRingHom ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessL, witnessLInt]

private lemma witnessU_eq_int :
    witnessU = (Matrix.of fun i j : Fin 7 ↦ witnessUInt i.val j.val).map (Int.castRingHom ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessU, witnessUInt]

private lemma witnessP_eq_int :
    ((Equiv.swap (0 : Fin 7) 1).permMatrix ℚ) =
      ((Equiv.swap (0 : Fin 7) 1).permMatrix ℤ).map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.map_apply]
  split_ifs <;> simp

private lemma witnessA_int_mul :
    (Matrix.of fun i j : Fin 7 ↦ witnessLInt i.val j.val) *
        ((Equiv.swap (0 : Fin 7) 1).permMatrix ℤ) *
        (Matrix.of fun i j : Fin 7 ↦ witnessUInt i.val j.val) =
      Matrix.of fun i j : Fin 7 ↦ witnessTableInt i.val j.val := by
  have hLP : ∀ i j : Fin 7,
      ((Matrix.of fun r c : Fin 7 ↦ witnessLInt r.val c.val) *
        ((Equiv.swap (0 : Fin 7) 1).permMatrix ℤ)) i j =
        witnessLInt i.val (Equiv.swap (0 : Fin 7) 1 j).val := fun i j ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 7) 1 j)]
    · simp
    · intro k _ hk
      have hne : Equiv.swap (0 : Fin 7) 1 k ≠ j := fun h ↦
        hk (by rw [← h, Equiv.swap_apply_self])
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hsw : ∀ k : Fin 7, Equiv.swap (0 : Fin 7) 1 k = ![1, 0, 2, 3, 4, 5, 6] k := fun k ↦ by
    fin_cases k <;> decide
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [hLP, Matrix.of_apply, hsw]
  fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_seven] <;> decide

private lemma witnessA_eq_table :
    witnessA =
      (Matrix.of fun i j : Fin 7 ↦ witnessTableInt i.val j.val).map (Int.castRingHom ℚ) := by
  dsimp [witnessA]
  rw [witnessL_eq_int, witnessP_eq_int, witnessU_eq_int]
  simp only [← RingHom.mapMatrix_apply, ← map_mul, witnessA_int_mul]
  rfl

/-- Intended-domain non-vacuity witness: the explicit invertible $7 \times 7$ heptadiagonal
matrix `witnessA` over `ℚ` has $\det(A) = -1$, vanishing leading diagonal entry $d_0 = 0$
(triggering symbolic replacement at index `0`), and all seven diagonals (`cStar`, `bStar`,
`aStar`, `d` for `i ≥ 1`, `a`, `b`, `c`) strictly positive on their active bands, satisfying
determinant factorization at $\mathrm{symb} = 0$ and
`witnessA *ᵥ heptaMatrixSolve witnessA y = y`. -/
theorem witness_nondegenerate_heptadiag_fin_seven :
    (let cStar := heptaSubVec witnessA 3
    let bStar := heptaSubVec witnessA 2
    let aStar := heptaSubVec witnessA 1
    let d := heptaSupVec witnessA 0
    let a := heptaSupVec witnessA 1
    let b := heptaSupVec witnessA 2
    let c := heptaSupVec witnessA 3
    IsHeptadiagonal witnessA ∧ witnessA.det = -1 ∧ d 0 = 0 ∧
      heptaPivotReplaced cStar bStar aStar d a b c 0 = true ∧
      (∀ i : Fin 7, 3 ≤ i.val → 0 < cStar i) ∧
      (∀ i : Fin 7, 2 ≤ i.val → 0 < bStar i) ∧
      (∀ i : Fin 7, 1 ≤ i.val → 0 < aStar i) ∧
      (∀ i : Fin 7, 1 ≤ i.val → 0 < d i) ∧
      (∀ i : Fin 7, i.val + 1 < 7 → 0 < a i) ∧
      (∀ i : Fin 7, i.val + 2 < 7 → 0 < b i) ∧
      (∀ i : Fin 7, i.val + 3 < 7 → 0 < c i) ∧
      RatFunc.eval (RingHom.id ℚ) 0
        (∏ i : Fin 7, heptaMu cStar bStar aStar d a b c i.val) = witnessA.det ∧
      ∀ y : Fin 7 → ℚ, witnessA.mulVec (heptaMatrixSolve witnessA y) = y) := by
  intro cStar bStar aStar d a b c
  have hLtri : witnessL.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
    dsimp [witnessL]; rw [ite_eq_left hij']
  have hUtri : witnessU.IsUpperTriangular := fun i j hij ↦ by
    have hij' : j.val < i.val := hij
    dsimp [witnessU]; rw [ite_eq_left hij']
  have hLdet : witnessL.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hLtri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp [witnessL]; simp
  have hUdet : witnessU.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hUtri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp [witnessU]; simp
  have hPdet : ((Equiv.swap (0 : Fin 7) 1).permMatrix ℚ).det = -1 := by
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by decide : (0 : Fin 7) ≠ 1)]
    norm_num
  have hdet : witnessA.det = -1 := by
    dsimp [witnessA]
    rw [Matrix.det_mul, Matrix.det_mul, hLdet, hPdet, hUdet]
    norm_num
  have hband : IsHeptadiagonal witnessA := by
    rw [witnessA_eq_table, isHeptadiagonal_def]
    intro i j hij
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_eq_zero]
    fin_cases i <;> fin_cases j <;> simp only at hij ⊢ <;>
      first | (exfalso; omega) | simp [witnessTableInt]
  have hd0 : d 0 = 0 := by
    dsimp [d]; rw [heptaSupVec_apply_of_lt _ 0 (by omega), witnessA_eq_table]
    simp [witnessTableInt]
  have hrep0 : heptaPivotReplaced cStar bStar aStar d a b c 0 = true := by
    rw [heptaPivotReplaced_eq_true_iff, heptaMuRaw_zero, heptaDiagAt_of_lt _ (by omega)]
    change RatFunc.C (d 0) = 0
    rw [hd0, map_zero]
  have hcS : ∀ i : Fin 7, 3 ≤ i.val → 0 < cStar i := fun i hi ↦ by
    dsimp [cStar]; rw [heptaSubVec_apply_of_le _ 3 hi, witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  have hbS : ∀ i : Fin 7, 2 ≤ i.val → 0 < bStar i := fun i hi ↦ by
    dsimp [bStar]; rw [heptaSubVec_apply_of_le _ 2 hi, witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  have haS : ∀ i : Fin 7, 1 ≤ i.val → 0 < aStar i := fun i hi ↦ by
    dsimp [aStar]; rw [heptaSubVec_apply_of_le _ 1 hi, witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  have hd_pos : ∀ i : Fin 7, 1 ≤ i.val → 0 < d i := fun i hi ↦ by
    dsimp [d]; rw [heptaSupVec_apply_of_lt _ 0 (by omega), witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  have ha_pos : ∀ i : Fin 7, i.val + 1 < 7 → 0 < a i := fun i hi ↦ by
    dsimp [a]; rw [heptaSupVec_apply_of_lt _ 1 hi, witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  have hb_pos : ∀ i : Fin 7, i.val + 2 < 7 → 0 < b i := fun i hi ↦ by
    dsimp [b]; rw [heptaSupVec_apply_of_lt _ 2 hi, witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  have hc_pos : ∀ i : Fin 7, i.val + 3 < 7 → 0 < c i := fun i hi ↦ by
    dsimp [c]; rw [heptaSupVec_apply_of_lt _ 3 hi, witnessA_eq_table]
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | simp [witnessTableInt]
  refine ⟨hband, hdet, hd0, hrep0, hcS, hbS, haS, hd_pos, ha_pos, hb_pos, hc_pos, ?_,
    fun y ↦ mulVec_heptaMatrixSolve_of_det_ne_zero hband (by rw [hdet]; norm_num) y⟩
  rw [eval_zero_prod_heptaMu_eq_det, heptadiag_extract_eq_of_isHeptadiagonal hband]

end NonVacuityWitness

end

end Papers.arxiv_1812_06720

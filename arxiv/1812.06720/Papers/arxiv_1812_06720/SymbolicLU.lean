module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milena Veneva and Alexander Ayriyan, "Symbolic Algorithm for Solving SLAEs with Heptadiagonal
Coefficient Matrices", arXiv:1812.06720v1 (https://arxiv.org/abs/1812.06720, DOI:
10.26456/mmg/2018-633). Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_1812_06720.Defs

/-!
# Symbolic Heptadiagonal LU Factorization and Thomas Sweep over `RatFunc K`

Formalization of the symbolic LU factorization and forward/backward sweep over the rational function
field $K(\mathrm{symb})$ (`RatFunc K`, with `RatFunc.X` modeling $\mathrm{symb}$) for Algorithm 1
of Veneva–Ayriyan (`arXiv:1812.06720v1`, Section 2):

1. **Symbolic LU recurrence**: `heptaDelta`, `heptaXi`, `heptaMuRaw`, `heptaPivotReplaced`,
   `heptaMu`, `heptaAlpha`, `heptaBeta`, `heptaGamma` (testing exact vanishing in `RatFunc K` at
   every step without the single-replacement `flag` guard), together with unconditional pivot
   nonvanishing `heptaMu_ne_zero`.
2. **Forward and backward sweeps**: `heptaZ`, `heptaX`, `heptaSolve` (reduced cancellation followed
   by evaluation at $\mathrm{symb} = 0$ via `RatFunc.eval (RingHom.id K) 0`), and the matrix-level
   wrapper `heptaMatrixSolve`.
3. **Exact matrix factorization and linear solve on the perturbed matrix**: `heptaL` (lower
   triangular with lower bandwidth 3), `heptaU` (unit upper triangular with upper bandwidth 3),
   `heptaPerturbed`, `heptaL_mul_heptaU`, `heptaL_mulVec_heptaZ`, `heptaU_mulVec_heptaX`, and
   `heptaPerturbed_mulVec_heptaX`.

## Main declarations

* `Papers.arxiv_1812_06720.heptaDelta`, `Papers.arxiv_1812_06720.heptaXi`,
  `Papers.arxiv_1812_06720.heptaMuRaw`, `Papers.arxiv_1812_06720.heptaPivotReplaced`,
  `Papers.arxiv_1812_06720.heptaMu`, `Papers.arxiv_1812_06720.heptaAlpha`,
  `Papers.arxiv_1812_06720.heptaBeta`, `Papers.arxiv_1812_06720.heptaGamma`,
  `Papers.arxiv_1812_06720.heptaMu_ne_zero`.
* `Papers.arxiv_1812_06720.heptaZ`, `Papers.arxiv_1812_06720.heptaX`,
  `Papers.arxiv_1812_06720.heptaSolve`, `Papers.arxiv_1812_06720.heptaMatrixSolve`.
* `Papers.arxiv_1812_06720.heptaL`, `Papers.arxiv_1812_06720.heptaU`,
  `Papers.arxiv_1812_06720.heptaPerturbed`, `Papers.arxiv_1812_06720.isLowerTriangular_heptaL`,
  `Papers.arxiv_1812_06720.isUpperUnitriangular_heptaU`,
  `Papers.arxiv_1812_06720.heptaL_mul_heptaU`, `Papers.arxiv_1812_06720.heptaL_mulVec_heptaZ`,
  `Papers.arxiv_1812_06720.heptaU_mulVec_heptaX`,
  `Papers.arxiv_1812_06720.heptaPerturbed_mulVec_heptaX`.

## Source correspondence

* `arXiv:1812.06720v1`, Section 2 (Algorithm 1, lines 140–239): symbolic LU recurrence, downward
  sweep `z`, upward sweep `x`, and reduced substitution `symb := 0` (repaired without `flag`,
  testing exact zero in `RatFunc K`).

## Implementation notes

* Removes the single-replacement `flag` guard (`if !flag`) in Algorithm 1 and tests exact vanishing
  in `RatFunc K` so every identically zero pivot is replaced by `RatFunc.X`; uses `x_{j+3}` in place
  of the line-226 typographical subscript `x_{x+3}`. See `README.md`.
-/

public section

namespace Papers.arxiv_1812_06720

noncomputable section

section SymbolicRecurrence

variable {N : ℕ} {K : Type*} [Field K]

/-- Lift the `i`-th entry of a vector `v : Fin N → K` into `RatFunc K`, returning `0` when
`i ≥ N`. -/
@[expose] def heptaDiagAt (v : Fin N → K) (i : ℕ) : RatFunc K :=
  if h : i < N then RatFunc.C (v ⟨i, h⟩) else 0

@[simp]
theorem heptaDiagAt_of_lt (v : Fin N → K) {i : ℕ} (h : i < N) :
    heptaDiagAt v i = RatFunc.C (v ⟨i, h⟩) := by
  simp [heptaDiagAt, h]

@[simp]
theorem heptaDiagAt_of_ge (v : Fin N → K) {i : ℕ} (h : N ≤ i) :
    heptaDiagAt v i = 0 := by
  simp [heptaDiagAt, not_lt.mpr h]

/-- Recursive step tuple `(δ, ξ, μRaw, replaced, μ, α, β, γ)` at row index `i` for the
symbolic heptadiagonal LU decomposition over `RatFunc K`. -/
@[expose] def heptaLUAt (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    RatFunc K × RatFunc K × RatFunc K × Bool × RatFunc K × RatFunc K × RatFunc K × RatFunc K :=
  let α₁ := if h1 : 1 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.1 else 0
  let β₁ := if h1 : 1 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.1 else 0
  let γ₁ := if h1 : 1 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 1)).2.2.2.2.2.2.2 else 0
  let α₂ := if h2 : 2 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.1 else 0
  let β₂ := if h2 : 2 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.1 else 0
  let γ₂ := if h2 : 2 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 2)).2.2.2.2.2.2.2 else 0
  let α₃ := if h3 : 3 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.1 else 0
  let β₃ := if h3 : 3 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.1 else 0
  let γ₃ := if h3 : 3 ≤ i then (heptaLUAt cStar bStar aStar d a b c (i - 3)).2.2.2.2.2.2.2 else 0
  let aStarI := if 1 ≤ i then heptaDiagAt aStar i else 0
  let bStarI := if 2 ≤ i then heptaDiagAt bStar i else 0
  let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
  let δ := aStarI - α₂ * bStarI - cStarI * (β₃ - α₃ * α₂)
  let ξ := bStarI - α₃ * cStarI
  let μRaw := heptaDiagAt d i - α₁ * δ - β₂ * ξ - γ₃ * cStarI
  let replaced := by
    classical
    exact decide (μRaw = 0)
  let μ := by
    classical
    exact if μRaw = 0 then (RatFunc.X : RatFunc K) else μRaw
  let α := (heptaDiagAt a i - β₁ * δ - γ₂ * ξ) / μ
  let β := (heptaDiagAt b i - γ₁ * δ) / μ
  let γ := heptaDiagAt c i / μ
  (δ, ξ, μRaw, replaced, μ, α, β, γ)
termination_by i

/-- Symbolic first-subdiagonal multiplier $\delta_i$ of $L$ over `RatFunc K`. -/
@[expose] def heptaDelta (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).1

/-- Symbolic second-subdiagonal multiplier $\xi_i$ of $L$ over `RatFunc K`
(including $\xi_2 = b_2^*$). -/
@[expose] def heptaXi (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).2.1

/-- Unreplaced symbolic pivot expression $\tilde{\mu}_i$ over `RatFunc K` before checking
$\tilde{\mu}_i = 0$. -/
@[expose] def heptaMuRaw (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).2.2.1

/-- Boolean indicator recording whether $\tilde{\mu}_i = 0$ in `RatFunc K` required substituting
`RatFunc.X` at index `i`. -/
@[expose] def heptaPivotReplaced (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : Bool :=
  (heptaLUAt cStar bStar aStar d a b c i).2.2.2.1

/-- Symbolic diagonal pivot $\mu_i$ of $L$ over `RatFunc K`, equal to `RatFunc.X` when
$\tilde{\mu}_i = 0$ and $\tilde{\mu}_i$ otherwise. -/
@[expose] def heptaMu (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).2.2.2.2.1

/-- Symbolic first-superdiagonal multiplier $\alpha_i$ of $U$ over `RatFunc K`. -/
@[expose] def heptaAlpha (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).2.2.2.2.2.1

/-- Symbolic second-superdiagonal multiplier $\beta_i$ of $U$ over `RatFunc K`. -/
@[expose] def heptaBeta (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).2.2.2.2.2.2.1

/-- Symbolic third-superdiagonal multiplier $\gamma_i$ of $U$ over `RatFunc K`. -/
@[expose] def heptaGamma (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) : RatFunc K :=
  (heptaLUAt cStar bStar aStar d a b c i).2.2.2.2.2.2.2

private lemma heptaLUAt_unfold (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaLUAt cStar bStar aStar d a b c i =
      let α₁ := if 1 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 1) else 0
      let β₁ := if 1 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 1) else 0
      let γ₁ := if 1 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 1) else 0
      let α₂ := if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0
      let β₂ := if 2 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 2) else 0
      let γ₂ := if 2 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 2) else 0
      let α₃ := if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0
      let β₃ := if 3 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 3) else 0
      let γ₃ := if 3 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 3) else 0
      let aStarI := if 1 ≤ i then heptaDiagAt aStar i else 0
      let bStarI := if 2 ≤ i then heptaDiagAt bStar i else 0
      let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
      let δ := aStarI - α₂ * bStarI - cStarI * (β₃ - α₃ * α₂)
      let ξ := bStarI - α₃ * cStarI
      let μRaw := heptaDiagAt d i - α₁ * δ - β₂ * ξ - γ₃ * cStarI
      let replaced := by
        classical
        exact decide (μRaw = 0)
      let μ := by
        classical
        exact if μRaw = 0 then (RatFunc.X : RatFunc K) else μRaw
      let α := (heptaDiagAt a i - β₁ * δ - γ₂ * ξ) / μ
      let β := (heptaDiagAt b i - γ₁ * δ) / μ
      let γ := heptaDiagAt c i / μ
      (δ, ξ, μRaw, replaced, μ, α, β, γ) := by
  conv_lhs => unfold heptaLUAt
  rfl

/-- Unified recurrence equation for `heptaDelta`. -/
theorem heptaDelta_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaDelta cStar bStar aStar d a b c i =
      (if 1 ≤ i then heptaDiagAt aStar i else 0) -
        (if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0) *
          (if 2 ≤ i then heptaDiagAt bStar i else 0) -
        (if 3 ≤ i then heptaDiagAt cStar i else 0) *
          ((if 3 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 3) else 0) -
            (if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0) *
              (if 2 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 2) else 0)) := by
  dsimp [heptaDelta]
  rw [heptaLUAt_unfold]

/-- Unified recurrence equation for `heptaXi`. -/
theorem heptaXi_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaXi cStar bStar aStar d a b c i =
      (if 2 ≤ i then heptaDiagAt bStar i else 0) -
        (if 3 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 3) else 0) *
          (if 3 ≤ i then heptaDiagAt cStar i else 0) := by
  dsimp [heptaXi]
  rw [heptaLUAt_unfold]

/-- Unified recurrence equation for `heptaMuRaw`. -/
theorem heptaMuRaw_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaMuRaw cStar bStar aStar d a b c i =
      heptaDiagAt d i -
        (if 1 ≤ i then heptaAlpha cStar bStar aStar d a b c (i - 1) else 0) *
          heptaDelta cStar bStar aStar d a b c i -
        (if 2 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 2) else 0) *
          heptaXi cStar bStar aStar d a b c i -
        (if 3 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 3) else 0) *
          (if 3 ≤ i then heptaDiagAt cStar i else 0) := by
  dsimp [heptaMuRaw, heptaDelta, heptaXi]
  rw [heptaLUAt_unfold]

/-- Characterization of `heptaPivotReplaced` in terms of `heptaMuRaw = 0`. -/
theorem heptaPivotReplaced_eq_true_iff (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaPivotReplaced cStar bStar aStar d a b c i = true ↔
      heptaMuRaw cStar bStar aStar d a b c i = 0 := by
  classical
  dsimp [heptaPivotReplaced, heptaMuRaw]
  rw [heptaLUAt_unfold]
  simp

/-- Unified formula for `heptaMu` in terms of `heptaMuRaw` and
`heptaPivotReplaced`. -/
theorem heptaMu_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaMu cStar bStar aStar d a b c i =
      if heptaPivotReplaced cStar bStar aStar d a b c i then RatFunc.X
      else heptaMuRaw cStar bStar aStar d a b c i := by
  classical
  have hu := heptaLUAt_unfold cStar bStar aStar d a b c i
  simp [heptaMu, heptaPivotReplaced, heptaMuRaw, hu]

/-- Alternative characterization of `heptaMu` as `heptaMuRaw` plus `RatFunc.X` when
replaced. -/
theorem heptaMu_eq_raw_add (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaMu cStar bStar aStar d a b c i =
      heptaMuRaw cStar bStar aStar d a b c i +
        if heptaPivotReplaced cStar bStar aStar d a b c i then RatFunc.X else 0 := by
  rw [heptaMu_eq]
  split_ifs with h
  · rw [(heptaPivotReplaced_eq_true_iff _ _ _ _ _ _ _ i).mp h, zero_add]
  · rw [add_zero]

/-- Every symbolic diagonal pivot `heptaMu` is nonzero in `RatFunc K`. -/
theorem heptaMu_ne_zero (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaMu cStar bStar aStar d a b c i ≠ 0 := by
  rw [heptaMu_eq]
  split_ifs with h
  · exact RatFunc.X_ne_zero
  · exact fun h0 ↦ h ((heptaPivotReplaced_eq_true_iff _ _ _ _ _ _ _ i).mpr h0)

/-- Unified recurrence equation for `heptaAlpha`. -/
theorem heptaAlpha_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaAlpha cStar bStar aStar d a b c i =
      (heptaDiagAt a i -
        (if 1 ≤ i then heptaBeta cStar bStar aStar d a b c (i - 1) else 0) *
          heptaDelta cStar bStar aStar d a b c i -
        (if 2 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 2) else 0) *
          heptaXi cStar bStar aStar d a b c i) /
        heptaMu cStar bStar aStar d a b c i := by
  classical
  dsimp [heptaAlpha, heptaDelta, heptaXi, heptaMu]
  rw [heptaLUAt_unfold]

/-- Unified recurrence equation for `heptaBeta`. -/
theorem heptaBeta_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaBeta cStar bStar aStar d a b c i =
      (heptaDiagAt b i -
        (if 1 ≤ i then heptaGamma cStar bStar aStar d a b c (i - 1) else 0) *
          heptaDelta cStar bStar aStar d a b c i) /
        heptaMu cStar bStar aStar d a b c i := by
  classical
  dsimp [heptaBeta, heptaDelta, heptaMu]
  rw [heptaLUAt_unfold]

/-- Unified recurrence equation for `heptaGamma`. -/
theorem heptaGamma_eq (cStar bStar aStar d a b c : Fin N → K) (i : ℕ) :
    heptaGamma cStar bStar aStar d a b c i =
      heptaDiagAt c i / heptaMu cStar bStar aStar d a b c i := by
  classical
  dsimp [heptaGamma, heptaMu]
  rw [heptaLUAt_unfold]

/-! ### Specialized base (`0, 1, 2`) and general (`i ≥ 3`) recurrence equations -/

@[simp]
theorem heptaDelta_zero (cStar bStar aStar d a b c : Fin N → K) :
    heptaDelta cStar bStar aStar d a b c 0 = 0 := by
  simp [heptaDelta_eq]

@[simp]
theorem heptaXi_zero (cStar bStar aStar d a b c : Fin N → K) :
    heptaXi cStar bStar aStar d a b c 0 = 0 := by
  simp [heptaXi_eq]

/-- Initial raw pivot expression $\tilde{\mu}_0 = d_0$ over `RatFunc K`. -/
theorem heptaMuRaw_zero (cStar bStar aStar d a b c : Fin N → K) :
    heptaMuRaw cStar bStar aStar d a b c 0 = heptaDiagAt d 0 := by
  simp [heptaMuRaw_eq]

/-- Initial first superdiagonal multiplier $\alpha_0 = a_0 / \mu_0$ over `RatFunc K`. -/
theorem heptaAlpha_zero (cStar bStar aStar d a b c : Fin N → K) :
    heptaAlpha cStar bStar aStar d a b c 0 =
      heptaDiagAt a 0 / heptaMu cStar bStar aStar d a b c 0 := by
  simp [heptaAlpha_eq]

/-- Initial second superdiagonal multiplier $\beta_0 = b_0 / \mu_0$ over `RatFunc K`. -/
theorem heptaBeta_zero (cStar bStar aStar d a b c : Fin N → K) :
    heptaBeta cStar bStar aStar d a b c 0 =
      heptaDiagAt b 0 / heptaMu cStar bStar aStar d a b c 0 := by
  simp [heptaBeta_eq]

/-- Initial third superdiagonal multiplier $\gamma_0 = c_0 / \mu_0$ over `RatFunc K`. -/
theorem heptaGamma_zero (cStar bStar aStar d a b c : Fin N → K) :
    heptaGamma cStar bStar aStar d a b c 0 =
      heptaDiagAt c 0 / heptaMu cStar bStar aStar d a b c 0 := by
  simp [heptaGamma_eq]

/-- First-row subdiagonal multiplier $\delta_1 = a_1^*$ over `RatFunc K`. -/
theorem heptaDelta_one (cStar bStar aStar d a b c : Fin N → K) :
    heptaDelta cStar bStar aStar d a b c 1 = heptaDiagAt aStar 1 := by
  simp [heptaDelta_eq]

@[simp]
theorem heptaXi_one (cStar bStar aStar d a b c : Fin N → K) :
    heptaXi cStar bStar aStar d a b c 1 = 0 := by
  simp [heptaXi_eq]

/-- First-row unreplaced pivot $\tilde{\mu}_1 = d_1 - \alpha_0 \delta_1$ over `RatFunc K`. -/
theorem heptaMuRaw_one (cStar bStar aStar d a b c : Fin N → K) :
    heptaMuRaw cStar bStar aStar d a b c 1 =
      heptaDiagAt d 1 -
        heptaAlpha cStar bStar aStar d a b c 0 * heptaDelta cStar bStar aStar d a b c 1 := by
  simp [heptaMuRaw_eq]

/-- First-row multiplier $\alpha_1 = (a_1 - \beta_0 \delta_1) / \mu_1$ over `RatFunc K`. -/
theorem heptaAlpha_one (cStar bStar aStar d a b c : Fin N → K) :
    heptaAlpha cStar bStar aStar d a b c 1 =
      (heptaDiagAt a 1 -
        heptaBeta cStar bStar aStar d a b c 0 * heptaDelta cStar bStar aStar d a b c 1) /
        heptaMu cStar bStar aStar d a b c 1 := by
  simp [heptaAlpha_eq]

/-- First-row multiplier $\beta_1 = (b_1 - \gamma_0 \delta_1) / \mu_1$ over `RatFunc K`. -/
theorem heptaBeta_one (cStar bStar aStar d a b c : Fin N → K) :
    heptaBeta cStar bStar aStar d a b c 1 =
      (heptaDiagAt b 1 -
        heptaGamma cStar bStar aStar d a b c 0 * heptaDelta cStar bStar aStar d a b c 1) /
        heptaMu cStar bStar aStar d a b c 1 := by
  simp [heptaBeta_eq]

/-- First-row multiplier $\gamma_1 = c_1 / \mu_1$ over `RatFunc K`. -/
theorem heptaGamma_one (cStar bStar aStar d a b c : Fin N → K) :
    heptaGamma cStar bStar aStar d a b c 1 =
      heptaDiagAt c 1 / heptaMu cStar bStar aStar d a b c 1 := by
  simp [heptaGamma_eq]

/-- Second-row subdiagonal multiplier $\delta_2 = a_2^* - \alpha_0 b_2^*$ over `RatFunc K`. -/
theorem heptaDelta_two (cStar bStar aStar d a b c : Fin N → K) :
    heptaDelta cStar bStar aStar d a b c 2 =
      heptaDiagAt aStar 2 - heptaAlpha cStar bStar aStar d a b c 0 * heptaDiagAt bStar 2 := by
  simp [heptaDelta_eq]

/-- Second-row second-subdiagonal multiplier $\xi_2 = b_2^*$ over `RatFunc K`. -/
theorem heptaXi_two (cStar bStar aStar d a b c : Fin N → K) :
    heptaXi cStar bStar aStar d a b c 2 = heptaDiagAt bStar 2 := by
  simp [heptaXi_eq]

/-- Second-row unreplaced pivot $\tilde{\mu}_2 = d_2 - \alpha_1 \delta_2 - \beta_0 b_2^*$ over
`RatFunc K`. -/
theorem heptaMuRaw_two (cStar bStar aStar d a b c : Fin N → K) :
    heptaMuRaw cStar bStar aStar d a b c 2 =
      heptaDiagAt d 2 -
        heptaAlpha cStar bStar aStar d a b c 1 * heptaDelta cStar bStar aStar d a b c 2 -
        heptaBeta cStar bStar aStar d a b c 0 * heptaDiagAt bStar 2 := by
  simp [heptaMuRaw_eq, heptaXi_two]

/-- Second-row multiplier $\alpha_2 = (a_2 - \beta_1 \delta_2 - \gamma_0 b_2^*) / \mu_2$ over
`RatFunc K`. -/
theorem heptaAlpha_two (cStar bStar aStar d a b c : Fin N → K) :
    heptaAlpha cStar bStar aStar d a b c 2 =
      (heptaDiagAt a 2 -
        heptaBeta cStar bStar aStar d a b c 1 * heptaDelta cStar bStar aStar d a b c 2 -
        heptaGamma cStar bStar aStar d a b c 0 * heptaDiagAt bStar 2) /
        heptaMu cStar bStar aStar d a b c 2 := by
  simp [heptaAlpha_eq, heptaXi_two]

/-- Second-row multiplier $\beta_2 = (b_2 - \gamma_1 \delta_2) / \mu_2$ over `RatFunc K`. -/
theorem heptaBeta_two (cStar bStar aStar d a b c : Fin N → K) :
    heptaBeta cStar bStar aStar d a b c 2 =
      (heptaDiagAt b 2 -
        heptaGamma cStar bStar aStar d a b c 1 * heptaDelta cStar bStar aStar d a b c 2) /
        heptaMu cStar bStar aStar d a b c 2 := by
  simp [heptaBeta_eq]

/-- Second-row multiplier $\gamma_2 = c_2 / \mu_2$ over `RatFunc K`. -/
theorem heptaGamma_two (cStar bStar aStar d a b c : Fin N → K) :
    heptaGamma cStar bStar aStar d a b c 2 =
      heptaDiagAt c 2 / heptaMu cStar bStar aStar d a b c 2 := by
  simp [heptaGamma_eq]

/-- General recurrence for `heptaDelta` at row indices `i ≥ 3`. -/
theorem heptaDelta_of_three_le (cStar bStar aStar d a b c : Fin N → K) {i : ℕ} (hi : 3 ≤ i) :
    heptaDelta cStar bStar aStar d a b c i =
      heptaDiagAt aStar i - heptaAlpha cStar bStar aStar d a b c (i - 2) * heptaDiagAt bStar i -
        heptaDiagAt cStar i * (heptaBeta cStar bStar aStar d a b c (i - 3) -
          heptaAlpha cStar bStar aStar d a b c (i - 3) *
            heptaAlpha cStar bStar aStar d a b c (i - 2)) := by
  rw [heptaDelta_eq]
  have h1 : 1 ≤ i := by omega
  have h2 : 2 ≤ i := by omega
  simp [h1, h2, hi]

/-- General recurrence for `heptaXi` at row indices `i ≥ 3`. -/
theorem heptaXi_of_three_le (cStar bStar aStar d a b c : Fin N → K) {i : ℕ} (hi : 3 ≤ i) :
    heptaXi cStar bStar aStar d a b c i =
      heptaDiagAt bStar i -
        heptaAlpha cStar bStar aStar d a b c (i - 3) * heptaDiagAt cStar i := by
  rw [heptaXi_eq]
  have h2 : 2 ≤ i := by omega
  simp [h2, hi]

/-- General recurrence for `heptaMuRaw` at row indices `i ≥ 3`. -/
theorem heptaMuRaw_of_three_le (cStar bStar aStar d a b c : Fin N → K) {i : ℕ} (hi : 3 ≤ i) :
    heptaMuRaw cStar bStar aStar d a b c i =
      heptaDiagAt d i -
        heptaAlpha cStar bStar aStar d a b c (i - 1) * heptaDelta cStar bStar aStar d a b c i -
        heptaBeta cStar bStar aStar d a b c (i - 2) * heptaXi cStar bStar aStar d a b c i -
        heptaGamma cStar bStar aStar d a b c (i - 3) * heptaDiagAt cStar i := by
  rw [heptaMuRaw_eq]
  have h1 : 1 ≤ i := by omega
  have h2 : 2 ≤ i := by omega
  simp [h1, h2, hi]

/-- General recurrence for `heptaAlpha` at row indices `i ≥ 3`. -/
theorem heptaAlpha_of_three_le (cStar bStar aStar d a b c : Fin N → K) {i : ℕ} (hi : 3 ≤ i) :
    heptaAlpha cStar bStar aStar d a b c i =
      (heptaDiagAt a i -
        heptaBeta cStar bStar aStar d a b c (i - 1) * heptaDelta cStar bStar aStar d a b c i -
        heptaGamma cStar bStar aStar d a b c (i - 2) * heptaXi cStar bStar aStar d a b c i) /
        heptaMu cStar bStar aStar d a b c i := by
  rw [heptaAlpha_eq]
  have h1 : 1 ≤ i := by omega
  have h2 : 2 ≤ i := by omega
  simp [h1, h2]

/-- General recurrence for `heptaBeta` at row indices `i ≥ 3`. -/
theorem heptaBeta_of_three_le (cStar bStar aStar d a b c : Fin N → K) {i : ℕ} (hi : 3 ≤ i) :
    heptaBeta cStar bStar aStar d a b c i =
      (heptaDiagAt b i -
        heptaGamma cStar bStar aStar d a b c (i - 1) * heptaDelta cStar bStar aStar d a b c i) /
        heptaMu cStar bStar aStar d a b c i := by
  rw [heptaBeta_eq]
  have h1 : 1 ≤ i := by omega
  simp [h1]

/-! ### Forward (`z`) and backward (`x`) Thomas sweeps -/

/-- Forward-sweep intermediate vector `z_i` solving $L z = y$ over `RatFunc K`. -/
@[expose] def heptaZ (cStar bStar aStar d a b c y : Fin N → K) (i : ℕ) : RatFunc K :=
  let z₁ := if h1 : 1 ≤ i then heptaZ cStar bStar aStar d a b c y (i - 1) else 0
  let z₂ := if h2 : 2 ≤ i then heptaZ cStar bStar aStar d a b c y (i - 2) else 0
  let z₃ := if h3 : 3 ≤ i then heptaZ cStar bStar aStar d a b c y (i - 3) else 0
  let δ := heptaDelta cStar bStar aStar d a b c i
  let ξ := heptaXi cStar bStar aStar d a b c i
  let cStarI := if 3 ≤ i then heptaDiagAt cStar i else 0
  (heptaDiagAt y i - δ * z₁ - ξ * z₂ - cStarI * z₃) / heptaMu cStar bStar aStar d a b c i
termination_by i

/-- Unified forward-sweep recurrence equation for `heptaZ`. -/
theorem heptaZ_eq (cStar bStar aStar d a b c y : Fin N → K) (i : ℕ) :
    heptaZ cStar bStar aStar d a b c y i =
      (heptaDiagAt y i -
        heptaDelta cStar bStar aStar d a b c i *
          (if 1 ≤ i then heptaZ cStar bStar aStar d a b c y (i - 1) else 0) -
        heptaXi cStar bStar aStar d a b c i *
          (if 2 ≤ i then heptaZ cStar bStar aStar d a b c y (i - 2) else 0) -
        (if 3 ≤ i then heptaDiagAt cStar i else 0) *
          (if 3 ≤ i then heptaZ cStar bStar aStar d a b c y (i - 3) else 0)) /
        heptaMu cStar bStar aStar d a b c i := by
  conv_lhs => unfold heptaZ
  simp

/-- Initial forward-sweep coordinate `z_0 = y_0 / μ_0` over `RatFunc K`. -/
theorem heptaZ_zero (cStar bStar aStar d a b c y : Fin N → K) :
    heptaZ cStar bStar aStar d a b c y 0 =
      heptaDiagAt y 0 / heptaMu cStar bStar aStar d a b c 0 := by
  rw [heptaZ_eq]
  simp

/-- First-row forward-sweep coordinate `z_1 = (y_1 - δ_1 z_0) / μ_1` over `RatFunc K`. -/
theorem heptaZ_one (cStar bStar aStar d a b c y : Fin N → K) :
    heptaZ cStar bStar aStar d a b c y 1 =
      (heptaDiagAt y 1 -
        heptaDelta cStar bStar aStar d a b c 1 * heptaZ cStar bStar aStar d a b c y 0) /
        heptaMu cStar bStar aStar d a b c 1 := by
  rw [heptaZ_eq]
  simp

/-- Second-row forward-sweep coordinate `z_2 = (y_2 - δ_2 z_1 - b_2^* z_0) / μ_2` over
`RatFunc K`. -/
theorem heptaZ_two (cStar bStar aStar d a b c y : Fin N → K) :
    heptaZ cStar bStar aStar d a b c y 2 =
      (heptaDiagAt y 2 -
        heptaDelta cStar bStar aStar d a b c 2 * heptaZ cStar bStar aStar d a b c y 1 -
        heptaDiagAt bStar 2 * heptaZ cStar bStar aStar d a b c y 0) /
        heptaMu cStar bStar aStar d a b c 2 := by
  rw [heptaZ_eq]
  simp [heptaXi_two]

/-- General forward-sweep recurrence for `heptaZ` at row indices `i ≥ 3`. -/
theorem heptaZ_of_three_le (cStar bStar aStar d a b c y : Fin N → K) {i : ℕ} (hi : 3 ≤ i) :
    heptaZ cStar bStar aStar d a b c y i =
      (heptaDiagAt y i -
        heptaDelta cStar bStar aStar d a b c i * heptaZ cStar bStar aStar d a b c y (i - 1) -
        heptaXi cStar bStar aStar d a b c i * heptaZ cStar bStar aStar d a b c y (i - 2) -
        heptaDiagAt cStar i * heptaZ cStar bStar aStar d a b c y (i - 3)) /
        heptaMu cStar bStar aStar d a b c i := by
  rw [heptaZ_eq]
  have h1 : 1 ≤ i := by omega
  have h2 : 2 ≤ i := by omega
  simp [h1, h2, hi]

/-- Backward-sweep rational solution vector `x_j` solving $U x = z$ over `RatFunc K`. -/
@[expose] def heptaX (cStar bStar aStar d a b c y : Fin N → K) (j : Fin N) : RatFunc K :=
  let t1 := if h1 : j.val + 1 < N then
    heptaAlpha cStar bStar aStar d a b c j.val *
      heptaX cStar bStar aStar d a b c y ⟨j.val + 1, h1⟩
    else 0
  let t2 := if h2 : j.val + 2 < N then
    heptaBeta cStar bStar aStar d a b c j.val *
      heptaX cStar bStar aStar d a b c y ⟨j.val + 2, h2⟩
    else 0
  let t3 := if h3 : j.val + 3 < N then
    heptaGamma cStar bStar aStar d a b c j.val *
      heptaX cStar bStar aStar d a b c y ⟨j.val + 3, h3⟩
    else 0
  heptaZ cStar bStar aStar d a b c y j.val - t1 - t2 - t3
termination_by N - j.val

/-- Unified backward-sweep recurrence equation for `heptaX`. -/
theorem heptaX_eq (cStar bStar aStar d a b c y : Fin N → K) (j : Fin N) :
    heptaX cStar bStar aStar d a b c y j =
      heptaZ cStar bStar aStar d a b c y j.val -
        (if h1 : j.val + 1 < N then
          heptaAlpha cStar bStar aStar d a b c j.val *
            heptaX cStar bStar aStar d a b c y ⟨j.val + 1, h1⟩
          else 0) -
        (if h2 : j.val + 2 < N then
          heptaBeta cStar bStar aStar d a b c j.val *
            heptaX cStar bStar aStar d a b c y ⟨j.val + 2, h2⟩
          else 0) -
        (if h3 : j.val + 3 < N then
          heptaGamma cStar bStar aStar d a b c j.val *
            heptaX cStar bStar aStar d a b c y ⟨j.val + 3, h3⟩
          else 0) := by
  conv_lhs => unfold heptaX

/-- Evaluated symbolic solution in $K^N$, cancelling common polynomial factors in `RatFunc K` and
substituting $\mathrm{symb} = 0$ via `RatFunc.eval (RingHom.id K) 0`. -/
@[expose] def heptaSolve (cStar bStar aStar d a b c y : Fin N → K) (j : Fin N) : K :=
  RatFunc.eval (RingHom.id K) 0 (heptaX cStar bStar aStar d a b c y j)

theorem heptaSolve_def (cStar bStar aStar d a b c y : Fin N → K) (j : Fin N) :
    heptaSolve cStar bStar aStar d a b c y j =
      RatFunc.eval (RingHom.id K) 0 (heptaX cStar bStar aStar d a b c y j) := rfl

/-- Matrix-level symbolic heptadiagonal solver extracting the seven diagonals of `A` and
evaluating `heptaSolve` at $\mathrm{symb} = 0$. -/
@[expose] def heptaMatrixSolve (A : Matrix (Fin N) (Fin N) K) (y : Fin N → K) : Fin N → K :=
  heptaSolve (heptaSubVec A 3) (heptaSubVec A 2) (heptaSubVec A 1) (heptaSupVec A 0)
    (heptaSupVec A 1) (heptaSupVec A 2) (heptaSupVec A 3) y

theorem heptaMatrixSolve_def (A : Matrix (Fin N) (Fin N) K) (y : Fin N → K) :
    heptaMatrixSolve A y =
      heptaSolve (heptaSubVec A 3) (heptaSubVec A 2) (heptaSubVec A 1) (heptaSupVec A 0)
        (heptaSupVec A 1) (heptaSupVec A 2) (heptaSupVec A 3) y := rfl

/-! ### 2. Explicit `L`, `U`, and perturbed matrix over `RatFunc K` -/

/-- Lower `(3, 0)`-banded triangular factor `L` over `RatFunc K`. -/
@[expose] def heptaL (cStar bStar aStar d a b c : Fin N → K) :
    Matrix (Fin N) (Fin N) (RatFunc K) :=
  Matrix.of fun (i j : Fin N) ↦
    if i.val = j.val then heptaMu cStar bStar aStar d a b c i.val
    else if i.val = j.val + 1 then heptaDelta cStar bStar aStar d a b c i.val
    else if i.val = j.val + 2 then heptaXi cStar bStar aStar d a b c i.val
    else if i.val = j.val + 3 then RatFunc.C (cStar i)
    else 0

/-- Unit upper `(0, 3)`-banded triangular factor `U` over `RatFunc K`. -/
@[expose] def heptaU (cStar bStar aStar d a b c : Fin N → K) :
    Matrix (Fin N) (Fin N) (RatFunc K) :=
  Matrix.of fun (i j : Fin N) ↦
    if j.val = i.val then 1
    else if j.val = i.val + 1 then heptaAlpha cStar bStar aStar d a b c i.val
    else if j.val = i.val + 2 then heptaBeta cStar bStar aStar d a b c i.val
    else if j.val = i.val + 3 then heptaGamma cStar bStar aStar d a b c i.val
    else 0

/-- Diagonal perturbation of `heptadiag cStar bStar aStar d a b c` over `RatFunc K` obtained by
adding `RatFunc.X` at each index `i` where `heptaPivotReplaced` holds. -/
@[expose] def heptaPerturbed (cStar bStar aStar d a b c : Fin N → K) :
    Matrix (Fin N) (Fin N) (RatFunc K) :=
  (heptadiag cStar bStar aStar d a b c).map RatFunc.C +
    Matrix.diagonal fun i ↦
      if heptaPivotReplaced cStar bStar aStar d a b c i.val then RatFunc.X else 0

theorem heptaL_def (cStar bStar aStar d a b c : Fin N → K) :
    heptaL cStar bStar aStar d a b c =
      Matrix.of fun (i j : Fin N) ↦
        if i.val = j.val then heptaMu cStar bStar aStar d a b c i.val
        else if i.val = j.val + 1 then heptaDelta cStar bStar aStar d a b c i.val
        else if i.val = j.val + 2 then heptaXi cStar bStar aStar d a b c i.val
        else if i.val = j.val + 3 then RatFunc.C (cStar i)
        else 0 := rfl

theorem heptaU_def (cStar bStar aStar d a b c : Fin N → K) :
    heptaU cStar bStar aStar d a b c =
      Matrix.of fun (i j : Fin N) ↦
        if j.val = i.val then 1
        else if j.val = i.val + 1 then heptaAlpha cStar bStar aStar d a b c i.val
        else if j.val = i.val + 2 then heptaBeta cStar bStar aStar d a b c i.val
        else if j.val = i.val + 3 then heptaGamma cStar bStar aStar d a b c i.val
        else 0 := rfl

theorem heptaPerturbed_def (cStar bStar aStar d a b c : Fin N → K) :
    heptaPerturbed cStar bStar aStar d a b c =
      (heptadiag cStar bStar aStar d a b c).map RatFunc.C +
        Matrix.diagonal fun i ↦
          if heptaPivotReplaced cStar bStar aStar d a b c i.val then RatFunc.X else 0 := rfl

@[simp, grind =]
theorem heptaL_apply_self (cStar bStar aStar d a b c : Fin N → K) (i : Fin N) :
    heptaL cStar bStar aStar d a b c i i = heptaMu cStar bStar aStar d a b c i.val := by
  simp [heptaL]

@[simp, grind =]
theorem heptaU_apply_self (cStar bStar aStar d a b c : Fin N → K) (i : Fin N) :
    heptaU cStar bStar aStar d a b c i i = 1 := by
  simp [heptaU]

theorem heptaL_apply_subOne (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : i.val = j.val + 1) :
    heptaL cStar bStar aStar d a b c i j = heptaDelta cStar bStar aStar d a b c i.val := by
  dsimp [heptaL]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaL_apply_subTwo (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : i.val = j.val + 2) :
    heptaL cStar bStar aStar d a b c i j = heptaXi cStar bStar aStar d a b c i.val := by
  dsimp [heptaL]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaL_apply_subThree (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : i.val = j.val + 3) :
    heptaL cStar bStar aStar d a b c i j = RatFunc.C (cStar i) := by
  dsimp [heptaL]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaL_apply_of_out (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : i.val < j.val ∨ i.val > j.val + 3) :
    heptaL cStar bStar aStar d a b c i j = 0 := by
  dsimp [heptaL]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaU_apply_supOne (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : j.val = i.val + 1) :
    heptaU cStar bStar aStar d a b c i j = heptaAlpha cStar bStar aStar d a b c i.val := by
  dsimp [heptaU]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaU_apply_supTwo (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : j.val = i.val + 2) :
    heptaU cStar bStar aStar d a b c i j = heptaBeta cStar bStar aStar d a b c i.val := by
  dsimp [heptaU]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaU_apply_supThree (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : j.val = i.val + 3) :
    heptaU cStar bStar aStar d a b c i j = heptaGamma cStar bStar aStar d a b c i.val := by
  dsimp [heptaU]; split_ifs <;> first | exact (by omega) | rfl

theorem heptaU_apply_of_out (cStar bStar aStar d a b c : Fin N → K) {i j : Fin N}
    (hij : j.val < i.val ∨ j.val > i.val + 3) :
    heptaU cStar bStar aStar d a b c i j = 0 := by
  dsimp [heptaU]; split_ifs <;> first | exact (by omega) | rfl

/-- `heptaL` is lower triangular. -/
theorem isLowerTriangular_heptaL (cStar bStar aStar d a b c : Fin N → K) :
    (heptaL cStar bStar aStar d a b c).IsLowerTriangular := fun _ _ hij ↦
  heptaL_apply_of_out cStar bStar aStar d a b c (Or.inl hij)

/-- `heptaL` is heptadiagonal (in fact `(3, 0)`-banded, as proved in `heptaL_apply_of_out`). -/
theorem isHeptadiagonal_heptaL (cStar bStar aStar d a b c : Fin N → K) :
    IsHeptadiagonal (heptaL cStar bStar aStar d a b c) := by
  rw [isHeptadiagonal_def]
  intro i j hij
  exact heptaL_apply_of_out cStar bStar aStar d a b c (by omega)

/-- `heptaU` is upper triangular. -/
theorem isUpperTriangular_heptaU (cStar bStar aStar d a b c : Fin N → K) :
    (heptaU cStar bStar aStar d a b c).IsUpperTriangular := fun _ _ hij ↦
  heptaU_apply_of_out cStar bStar aStar d a b c (Or.inl hij)

/-- `heptaU` is upper unitriangular (`Matrix.IsUpperUnitriangular`). -/
theorem isUpperUnitriangular_heptaU (cStar bStar aStar d a b c : Fin N → K) :
    (heptaU cStar bStar aStar d a b c).IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).mpr
    ⟨isUpperTriangular_heptaU cStar bStar aStar d a b c, fun i ↦ heptaU_apply_self _ _ _ _ _ _ _ i⟩

/-- `heptaU` is heptadiagonal (in fact `(0, 3)`-banded, as proved in `heptaU_apply_of_out`). -/
theorem isHeptadiagonal_heptaU (cStar bStar aStar d a b c : Fin N → K) :
    IsHeptadiagonal (heptaU cStar bStar aStar d a b c) := by
  rw [isHeptadiagonal_def]
  intro i j hij
  exact heptaU_apply_of_out cStar bStar aStar d a b c (by omega)

/-- `heptaPerturbed` equals `heptadiag` with shifted main diagonal. -/
theorem heptaPerturbed_eq_heptadiag (cStar bStar aStar d a b c : Fin N → K) :
    heptaPerturbed cStar bStar aStar d a b c =
      heptadiag (RatFunc.C ∘ cStar) (RatFunc.C ∘ bStar) (RatFunc.C ∘ aStar)
        (fun i ↦ RatFunc.C (d i) +
          if heptaPivotReplaced cStar bStar aStar d a b c i.val then RatFunc.X else 0)
        (RatFunc.C ∘ a) (RatFunc.C ∘ b) (RatFunc.C ∘ c) := by
  rw [heptaPerturbed_def, heptadiag_map, heptadiag_add_diagonal]
  rfl

/-! ### 3. Exact `L * U = A_pert`, forward sweep, and backward sweep proofs -/

private lemma sum_fin_band_lower {R : Type*} [AddCommMonoid R] (i : Fin N) (f : Fin N → R)
    (hf : ∀ k : Fin N, i.val < k.val ∨ i.val > k.val + 3 → f k = 0) :
    ∑ k : Fin N, f k =
      f i + (if h1 : 1 ≤ i.val then f ⟨i.val - 1, by omega⟩ else 0) +
        (if h2 : 2 ≤ i.val then f ⟨i.val - 2, by omega⟩ else 0) +
        (if h3 : 3 ≤ i.val then f ⟨i.val - 3, by omega⟩ else 0) := by
  classical
  let s1 : Finset (Fin N) := if h1 : 1 ≤ i.val then {⟨i.val - 1, by omega⟩} else ∅
  let s2 : Finset (Fin N) := if h2 : 2 ≤ i.val then {⟨i.val - 2, by omega⟩} else ∅
  let s3 : Finset (Fin N) := if h3 : 3 ≤ i.val then {⟨i.val - 3, by omega⟩} else ∅
  have hsum : ∑ k : Fin N, f k = ∑ k ∈ ({i} ∪ s1 ∪ s2 ∪ s3 : Finset (Fin N)), f k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    refine hf k ?_
    by_contra hnot
    apply hk
    simp only [Finset.mem_union, Finset.mem_singleton, s1, s2, s3]
    have hc : k.val = i.val ∨ k.val + 1 = i.val ∨ k.val + 2 = i.val ∨ k.val + 3 = i.val := by
      omega
    rcases hc with h0 | h1 | h2 | h3
    · left; left; left; exact Fin.ext h0
    · left; left; right
      rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    · left; right
      rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    · right
      rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
  rw [hsum]
  have hd3 : Disjoint ({i} ∪ s1 ∪ s2) s3 := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton, s1, s2, s3]
    intro k hk hks3
    split_ifs at hks3 with h3
    · rw [Finset.mem_singleton] at hks3
      have hkv : k.val = i.val - 3 := by rw [hks3]
      rcases hk with ((rfl | hk1) | hk2)
      · omega
      · split_ifs at hk1 with h1
        · rw [Finset.mem_singleton] at hk1; have := congrArg Fin.val hk1; dsimp at this; omega
        · simp at hk1
      · split_ifs at hk2 with h2
        · rw [Finset.mem_singleton] at hk2; have := congrArg Fin.val hk2; dsimp at this; omega
        · simp at hk2
    · simp at hks3
  have hd2 : Disjoint ({i} ∪ s1) s2 := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton, s1, s2]
    intro k hk hks2
    split_ifs at hks2 with h2
    · rw [Finset.mem_singleton] at hks2
      have hkv : k.val = i.val - 2 := by rw [hks2]
      rcases hk with rfl | hk1
      · omega
      · split_ifs at hk1 with h1
        · rw [Finset.mem_singleton] at hk1; have := congrArg Fin.val hk1; dsimp at this; omega
        · simp at hk1
    · simp at hks2
  have hd1 : Disjoint ({i} : Finset (Fin N)) s1 := by
    simp only [Finset.disjoint_left, Finset.mem_singleton, s1]
    rintro k rfl hks1
    split_ifs at hks1 with h1
    · rw [Finset.mem_singleton] at hks1; have := congrArg Fin.val hks1; dsimp at this; omega
    · simp at hks1
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hs1 : ∑ k ∈ s1, f k = if h1 : 1 ≤ i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
    dsimp [s1]; split_ifs <;> simp
  have hs2 : ∑ k ∈ s2, f k = if h2 : 2 ≤ i.val then f ⟨i.val - 2, by omega⟩ else 0 := by
    dsimp [s2]; split_ifs <;> simp
  have hs3 : ∑ k ∈ s3, f k = if h3 : 3 ≤ i.val then f ⟨i.val - 3, by omega⟩ else 0 := by
    dsimp [s3]; split_ifs <;> simp
  rw [hs1, hs2, hs3]

private lemma sum_fin_band_upper {R : Type*} [AddCommMonoid R] (i : Fin N) (f : Fin N → R)
    (hf : ∀ k : Fin N, k.val < i.val ∨ k.val > i.val + 3 → f k = 0) :
    ∑ k : Fin N, f k =
      f i + (if h1 : i.val + 1 < N then f ⟨i.val + 1, h1⟩ else 0) +
        (if h2 : i.val + 2 < N then f ⟨i.val + 2, h2⟩ else 0) +
        (if h3 : i.val + 3 < N then f ⟨i.val + 3, h3⟩ else 0) := by
  classical
  let s1 : Finset (Fin N) := if h1 : i.val + 1 < N then {⟨i.val + 1, h1⟩} else ∅
  let s2 : Finset (Fin N) := if h2 : i.val + 2 < N then {⟨i.val + 2, h2⟩} else ∅
  let s3 : Finset (Fin N) := if h3 : i.val + 3 < N then {⟨i.val + 3, h3⟩} else ∅
  have hsum : ∑ k : Fin N, f k = ∑ k ∈ ({i} ∪ s1 ∪ s2 ∪ s3 : Finset (Fin N)), f k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    refine hf k ?_
    by_contra hnot
    apply hk
    simp only [Finset.mem_union, Finset.mem_singleton, s1, s2, s3]
    have hc : k.val = i.val ∨ k.val = i.val + 1 ∨ k.val = i.val + 2 ∨ k.val = i.val + 3 := by
      omega
    rcases hc with h0 | h1 | h2 | h3
    · left; left; left; exact Fin.ext h0
    · left; left; right
      rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    · left; right
      rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    · right
      rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
  rw [hsum]
  have hd3 : Disjoint ({i} ∪ s1 ∪ s2) s3 := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton, s1, s2, s3]
    intro k hk hks3
    split_ifs at hks3 with h3
    · rw [Finset.mem_singleton] at hks3
      have hkv : k.val = i.val + 3 := by rw [hks3]
      rcases hk with ((rfl | hk1) | hk2)
      · omega
      · split_ifs at hk1 with h1
        · rw [Finset.mem_singleton] at hk1; have := congrArg Fin.val hk1; dsimp at this; omega
        · simp at hk1
      · split_ifs at hk2 with h2
        · rw [Finset.mem_singleton] at hk2; have := congrArg Fin.val hk2; dsimp at this; omega
        · simp at hk2
    · simp at hks3
  have hd2 : Disjoint ({i} ∪ s1) s2 := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton, s1, s2]
    intro k hk hks2
    split_ifs at hks2 with h2
    · rw [Finset.mem_singleton] at hks2
      have hkv : k.val = i.val + 2 := by rw [hks2]
      rcases hk with rfl | hk1
      · omega
      · split_ifs at hk1 with h1
        · rw [Finset.mem_singleton] at hk1; have := congrArg Fin.val hk1; dsimp at this; omega
        · simp at hk1
    · simp at hks2
  have hd1 : Disjoint ({i} : Finset (Fin N)) s1 := by
    simp only [Finset.disjoint_left, Finset.mem_singleton, s1]
    rintro k rfl hks1
    split_ifs at hks1 with h1
    · rw [Finset.mem_singleton] at hks1; have := congrArg Fin.val hks1; dsimp at this; omega
    · simp at hks1
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hs1 : ∑ k ∈ s1, f k = if h1 : i.val + 1 < N then f ⟨i.val + 1, h1⟩ else 0 := by
    dsimp [s1]; split_ifs <;> simp
  have hs2 : ∑ k ∈ s2, f k = if h2 : i.val + 2 < N then f ⟨i.val + 2, h2⟩ else 0 := by
    dsimp [s2]; split_ifs <;> simp
  have hs3 : ∑ k ∈ s3, f k = if h3 : i.val + 3 < N then f ⟨i.val + 3, h3⟩ else 0 := by
    dsimp [s3]; split_ifs <;> simp
  rw [hs1, hs2, hs3]

private lemma heptaU_mul_zero_of_lt {cStar bStar aStar d a b c : Fin N → K} {i j : Fin N}
    (hij : i.val > j.val) :
    (heptaL cStar bStar aStar d a b c i i *
        heptaU cStar bStar aStar d a b c i j) = 0 := by
  rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl hij), mul_zero]

private lemma heptaLU_band_sum_eq_zero_of_lt {cStar bStar aStar d a b c : Fin N → K}
    {i j : Fin N} (hij : (i : ℤ) - (j : ℤ) > 3) :
    (heptaL cStar bStar aStar d a b c i i * heptaU cStar bStar aStar d a b c i j +
      (if h1 : 1 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0)) +
      (if h2 : 2 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) +
      (if h3 : 3 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
  have h0 : heptaU cStar bStar aStar d a b c i j = 0 :=
    heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by omega))
  have h1 : (if h1 : 1 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
        heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
    split_ifs with h1'
    · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)), mul_zero]
    · rfl
  have h2 : (if h2 : 2 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
        heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) = 0 := by
    split_ifs with h2'
    · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)), mul_zero]
    · rfl
  have h3 : (if h3 : 3 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
        heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
    split_ifs with h3'
    · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)), mul_zero]
    · rfl
  rw [h0, mul_zero, h1, h2, h3, add_zero, add_zero, add_zero]

private lemma heptaLU_band_sum_eq_zero_of_gt {cStar bStar aStar d a b c : Fin N → K}
    {i j : Fin N} (hij : (j : ℤ) - (i : ℤ) > 3) :
    (heptaL cStar bStar aStar d a b c i i * heptaU cStar bStar aStar d a b c i j +
      (if h1 : 1 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0)) +
      (if h2 : 2 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) +
      (if h3 : 3 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
  have h0 : heptaU cStar bStar aStar d a b c i j = 0 :=
    heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by omega))
  have h1 : (if h1 : 1 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
        heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
    split_ifs with h1'
    · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
    · rfl
  have h2 : (if h2 : 2 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
        heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) = 0 := by
    split_ifs with h2'
    · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
    · rfl
  have h3 : (if h3 : 3 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
        heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
    split_ifs with h3'
    · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
    · rfl
  rw [h0, mul_zero, h1, h2, h3, add_zero, add_zero, add_zero]

/-- Exact symbolic LU factorization: `heptaL * Matrix.heptaU = Matrix.heptaPerturbed`. -/
theorem heptaL_mul_heptaU (cStar bStar aStar d a b c : Fin N → K) :
    heptaL cStar bStar aStar d a b c * heptaU cStar bStar aStar d a b c =
      heptaPerturbed cStar bStar aStar d a b c := by
  have hμne : ∀ m, heptaMu cStar bStar aStar d a b c m ≠ 0 :=
    heptaMu_ne_zero cStar bStar aStar d a b c
  rw [heptaPerturbed_eq_heptadiag]
  ext i j
  rw [Matrix.mul_apply]
  have hband := sum_fin_band_lower i
    (fun k ↦ heptaL cStar bStar aStar d a b c i k * heptaU cStar bStar aStar d a b c k j)
    fun k hk ↦ by rw [heptaL_apply_of_out cStar bStar aStar d a b c hk, zero_mul]
  rw [hband]
  by_cases h0 : j.val = i.val
  · have hij : i = j := Fin.ext h0.symm
    subst hij
    rw [heptaL_apply_self, heptaU_apply_self, mul_one, heptadiag_apply_self]
    have ht1 : (if h1 : 1 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ i else 0) =
        if 1 ≤ i.val then
          heptaAlpha cStar bStar aStar d a b c (i.val - 1) *
            heptaDelta cStar bStar aStar d a b c i.val else 0 := by
      split_ifs with h1
      · rw [heptaL_apply_subOne _ _ _ _ _ _ _ (by dsimp; omega),
          heptaU_apply_supOne _ _ _ _ _ _ _ (by dsimp; omega), mul_comm]
      · rfl
    have ht2 : (if h2 : 2 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ i else 0) =
        if 2 ≤ i.val then
          heptaBeta cStar bStar aStar d a b c (i.val - 2) *
            heptaXi cStar bStar aStar d a b c i.val else 0 := by
      split_ifs with h2
      · rw [heptaL_apply_subTwo _ _ _ _ _ _ _ (by dsimp; omega),
          heptaU_apply_supTwo _ _ _ _ _ _ _ (by dsimp; omega), mul_comm]
      · rfl
    have ht3 : (if h3 : 3 ≤ i.val then
        heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
          heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ i else 0) =
        if 3 ≤ i.val then
          heptaGamma cStar bStar aStar d a b c (i.val - 3) *
            RatFunc.C (cStar i) else 0 := by
      split_ifs with h3
      · rw [heptaL_apply_subThree _ _ _ _ _ _ _ (by dsimp; omega),
          heptaU_apply_supThree _ _ _ _ _ _ _ (by dsimp; omega), mul_comm]
      · rfl
    rw [ht1, ht2, ht3]
    have hμeq := heptaMu_eq_raw_add cStar bStar aStar d a b c i.val
    have hraw := heptaMuRaw_eq cStar bStar aStar d a b c i.val
    simp only [heptaDiagAt_of_lt _ i.isLt] at hraw
    rw [hμeq, hraw]
    split_ifs <;> ring
  · by_cases h1 : j.val = i.val + 1
    · rw [heptadiag_apply_supOne _ _ _ _ _ _ _ h1, heptaL_apply_self,
        heptaU_apply_supOne _ _ _ _ _ _ _ h1]
      have ht1 : (if h1' : 1 ≤ i.val then
          heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
            heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) =
          if 1 ≤ i.val then
            heptaBeta cStar bStar aStar d a b c (i.val - 1) *
              heptaDelta cStar bStar aStar d a b c i.val else 0 := by
        split_ifs with h1'
        · rw [heptaL_apply_subOne _ _ _ _ _ _ _ (by dsimp; omega),
            heptaU_apply_supTwo _ _ _ _ _ _ _ (by dsimp; omega), mul_comm]
        · rfl
      have ht2 : (if h2' : 2 ≤ i.val then
          heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
            heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) =
          if 2 ≤ i.val then
            heptaGamma cStar bStar aStar d a b c (i.val - 2) *
              heptaXi cStar bStar aStar d a b c i.val else 0 := by
        split_ifs with h2'
        · rw [heptaL_apply_subTwo _ _ _ _ _ _ _ (by dsimp; omega),
            heptaU_apply_supThree _ _ _ _ _ _ _ (by dsimp; omega), mul_comm]
        · rfl
      have ht3 : (if h3' : 3 ≤ i.val then
          heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
            heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
        split_ifs with h3'
        · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
        · rfl
      rw [ht1, ht2, ht3, add_zero]
      have hα := heptaAlpha_eq cStar bStar aStar d a b c i.val
      simp only [heptaDiagAt_of_lt _ i.isLt] at hα
      rw [hα, mul_div_cancel₀ _ (hμne i.val)]
      split_ifs <;> first | (simp; done) | (simp; ring)
    · by_cases h2 : j.val = i.val + 2
      · rw [heptadiag_apply_supTwo _ _ _ _ _ _ _ h2, heptaL_apply_self,
          heptaU_apply_supTwo _ _ _ _ _ _ _ h2]
        have ht1 : (if h1' : 1 ≤ i.val then
            heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
              heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) =
            if 1 ≤ i.val then
              heptaGamma cStar bStar aStar d a b c (i.val - 1) *
                heptaDelta cStar bStar aStar d a b c i.val else 0 := by
          split_ifs with h1'
          · rw [heptaL_apply_subOne _ _ _ _ _ _ _ (by dsimp; omega),
              heptaU_apply_supThree _ _ _ _ _ _ _ (by dsimp; omega), mul_comm]
          · rfl
        have ht2 : (if h2' : 2 ≤ i.val then
            heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
              heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) = 0 := by
          split_ifs with h2'
          · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
          · rfl
        have ht3 : (if h3' : 3 ≤ i.val then
            heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
              heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
          split_ifs with h3'
          · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
          · rfl
        rw [ht1, ht2, ht3, add_zero, add_zero]
        have hβ := heptaBeta_eq cStar bStar aStar d a b c i.val
        simp only [heptaDiagAt_of_lt _ i.isLt] at hβ
        rw [hβ, mul_div_cancel₀ _ (hμne i.val)]
        split_ifs <;> simp
      · by_cases h3 : j.val = i.val + 3
        · rw [heptadiag_apply_supThree _ _ _ _ _ _ _ h3, heptaL_apply_self,
            heptaU_apply_supThree _ _ _ _ _ _ _ h3]
          have ht1 : (if h1' : 1 ≤ i.val then
              heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
                heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
            split_ifs with h1'
            · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
            · rfl
          have ht2 : (if h2' : 2 ≤ i.val then
              heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
                heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) = 0 := by
            split_ifs with h2'
            · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
            · rfl
          have ht3 : (if h3' : 3 ≤ i.val then
              heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
                heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) = 0 := by
            split_ifs with h3'
            · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)), mul_zero]
            · rfl
          rw [ht1, ht2, ht3, add_zero, add_zero, add_zero]
          have hγ := heptaGamma_eq cStar bStar aStar d a b c i.val
          simp only [heptaDiagAt_of_lt _ i.isLt] at hγ
          rw [hγ, mul_div_cancel₀ _ (hμne i.val)]
          rfl
        · by_cases h4 : i.val = j.val + 1
          · have hi1 : 1 ≤ i.val := by omega
            rw [heptadiag_apply_subOne _ _ _ _ _ _ _ h4, heptaU_mul_zero_of_lt (by omega),
              zero_add]
            have ht1 : (if h1' : 1 ≤ i.val then
                heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
                  heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) =
                heptaDelta cStar bStar aStar d a b c i.val := by
              rw [dite_eq_left hi1, heptaL_apply_subOne _ _ _ _ _ _ _ (by dsimp; omega)]
              have heq : (⟨i.val - 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
              rw [heq, heptaU_apply_self, mul_one]
            have ht2 : (if h2' : 2 ≤ i.val then
                heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
                  heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) =
                if 2 ≤ i.val then
                  heptaXi cStar bStar aStar d a b c i.val *
                    heptaAlpha cStar bStar aStar d a b c (i.val - 2) else 0 := by
              split_ifs with h2'
              · rw [heptaL_apply_subTwo _ _ _ _ _ _ _ (by dsimp; omega),
                  heptaU_apply_supOne _ _ _ _ _ _ _ (by dsimp; omega)]
              · rfl
            have ht3 : (if h3' : 3 ≤ i.val then
                heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
                  heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) =
                if 3 ≤ i.val then
                  RatFunc.C (cStar i) *
                    heptaBeta cStar bStar aStar d a b c (i.val - 3) else 0 := by
              split_ifs with h3'
              · rw [heptaL_apply_subThree _ _ _ _ _ _ _ (by dsimp; omega),
                  heptaU_apply_supTwo _ _ _ _ _ _ _ (by dsimp; omega)]
              · rfl
            rw [ht1, ht2, ht3]
            have hδ := heptaDelta_eq cStar bStar aStar d a b c i.val
            have hξ := heptaXi_eq cStar bStar aStar d a b c i.val
            simp only [heptaDiagAt_of_lt _ i.isLt, hi1, ↓reduceIte] at hδ hξ
            rw [hδ, hξ]
            split_ifs <;> simp <;> ring
          · by_cases h5 : i.val = j.val + 2
            · have hi2 : 2 ≤ i.val := by omega
              rw [heptadiag_apply_subTwo _ _ _ _ _ _ _ h5, heptaU_mul_zero_of_lt (by omega),
                zero_add]
              have ht1 : (if h1' : 1 ≤ i.val then
                  heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
                    heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
                split_ifs with h1'
                · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)), mul_zero]
                · rfl
              have ht2 : (if h2' : 2 ≤ i.val then
                  heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
                    heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) =
                  heptaXi cStar bStar aStar d a b c i.val := by
                rw [dite_eq_left hi2, heptaL_apply_subTwo _ _ _ _ _ _ _ (by dsimp; omega)]
                have heq : (⟨i.val - 2, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
                rw [heq, heptaU_apply_self, mul_one]
              have ht3 : (if h3' : 3 ≤ i.val then
                  heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
                    heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) =
                  if 3 ≤ i.val then
                    RatFunc.C (cStar i) *
                      heptaAlpha cStar bStar aStar d a b c (i.val - 3) else 0 := by
                split_ifs with h3'
                · rw [heptaL_apply_subThree _ _ _ _ _ _ _ (by dsimp; omega),
                    heptaU_apply_supOne _ _ _ _ _ _ _ (by dsimp; omega)]
                · rfl
              rw [ht1, ht2, ht3, zero_add]
              have hξ := heptaXi_eq cStar bStar aStar d a b c i.val
              simp only [heptaDiagAt_of_lt _ i.isLt, hi2, ↓reduceIte] at hξ
              rw [hξ]
              split_ifs <;> first | (simp; done) | (simp; ring)
            · by_cases h6 : i.val = j.val + 3
              · have hi3 : 3 ≤ i.val := by omega
                rw [heptadiag_apply_subThree _ _ _ _ _ _ _ h6, heptaU_mul_zero_of_lt (by omega),
                  zero_add]
                have ht1 : (if h1' : 1 ≤ i.val then
                    heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
                      heptaU cStar bStar aStar d a b c ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
                  split_ifs with h1'
                  · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)), mul_zero]
                  · rfl
                have ht2 : (if h2' : 2 ≤ i.val then
                    heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
                      heptaU cStar bStar aStar d a b c ⟨i.val - 2, by omega⟩ j else 0) = 0 := by
                  split_ifs with h2'
                  · rw [heptaU_apply_of_out _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)), mul_zero]
                  · rfl
                have ht3 : (if h3' : 3 ≤ i.val then
                    heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
                      heptaU cStar bStar aStar d a b c ⟨i.val - 3, by omega⟩ j else 0) =
                    RatFunc.C (cStar i) := by
                  rw [dite_eq_left hi3, heptaL_apply_subThree _ _ _ _ _ _ _ (by dsimp; omega)]
                  have heq : (⟨i.val - 3, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
                  rw [heq, heptaU_apply_self, mul_one]
                rw [ht1, ht2, ht3, zero_add, zero_add]
                rfl
              · have hdist : (i : ℤ) - (j : ℤ) > 3 ∨ (j : ℤ) - (i : ℤ) > 3 := by omega
                rw [heptadiag_apply_of_dist_gt _ _ _ _ _ _ _ hdist]
                rcases hdist with hgt | hgt
                · exact heptaLU_band_sum_eq_zero_of_lt hgt
                · exact heptaLU_band_sum_eq_zero_of_gt hgt

/-- The forward sweep satisfies $L z = y$ over `RatFunc K`. -/
theorem heptaL_mulVec_heptaZ (cStar bStar aStar d a b c y : Fin N → K) :
    (heptaL cStar bStar aStar d a b c).mulVec (fun i ↦ heptaZ cStar bStar aStar d a b c y i.val) =
      RatFunc.C ∘ y := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hband := sum_fin_band_lower i
    (fun k ↦ heptaL cStar bStar aStar d a b c i k * heptaZ cStar bStar aStar d a b c y k.val)
    fun k hk ↦ by rw [heptaL_apply_of_out cStar bStar aStar d a b c hk, zero_mul]
  rw [hband, heptaL_apply_self]
  have ht1 : (if h1 : 1 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 1, by omega⟩ *
        heptaZ cStar bStar aStar d a b c y (i.val - 1) else 0) =
      if 1 ≤ i.val then
        heptaDelta cStar bStar aStar d a b c i.val *
          heptaZ cStar bStar aStar d a b c y (i.val - 1) else 0 := by
    split_ifs with h1
    · rw [heptaL_apply_subOne _ _ _ _ _ _ _ (by dsimp; omega)]
    · rfl
  have ht2 : (if h2 : 2 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 2, by omega⟩ *
        heptaZ cStar bStar aStar d a b c y (i.val - 2) else 0) =
      if 2 ≤ i.val then
        heptaXi cStar bStar aStar d a b c i.val *
          heptaZ cStar bStar aStar d a b c y (i.val - 2) else 0 := by
    split_ifs with h2
    · rw [heptaL_apply_subTwo _ _ _ _ _ _ _ (by dsimp; omega)]
    · rfl
  have ht3 : (if h3 : 3 ≤ i.val then
      heptaL cStar bStar aStar d a b c i ⟨i.val - 3, by omega⟩ *
        heptaZ cStar bStar aStar d a b c y (i.val - 3) else 0) =
      if 3 ≤ i.val then
        RatFunc.C (cStar i) * heptaZ cStar bStar aStar d a b c y (i.val - 3) else 0 := by
    split_ifs with h3
    · rw [heptaL_apply_subThree _ _ _ _ _ _ _ (by dsimp; omega)]
    · rfl
  rw [ht1, ht2, ht3]
  have hz := heptaZ_eq cStar bStar aStar d a b c y i.val
  simp only [heptaDiagAt_of_lt _ i.isLt] at hz
  rw [hz, mul_div_cancel₀ _ (heptaMu_ne_zero cStar bStar aStar d a b c i.val)]
  split_ifs <;> simp <;> ring

/-- The backward sweep satisfies $U x = z$ over `RatFunc K`. -/
theorem heptaU_mulVec_heptaX (cStar bStar aStar d a b c y : Fin N → K) :
    (heptaU cStar bStar aStar d a b c).mulVec (heptaX cStar bStar aStar d a b c y) =
      fun i ↦ heptaZ cStar bStar aStar d a b c y i.val := by
  ext j
  rw [Matrix.mulVec, dotProduct]
  have hband := sum_fin_band_upper j
    (fun k ↦ heptaU cStar bStar aStar d a b c j k * heptaX cStar bStar aStar d a b c y k)
    fun k hk ↦ by rw [heptaU_apply_of_out cStar bStar aStar d a b c hk, zero_mul]
  rw [hband, heptaU_apply_self, one_mul]
  have ht1 : (if h1 : j.val + 1 < N then
      heptaU cStar bStar aStar d a b c j ⟨j.val + 1, h1⟩ *
        heptaX cStar bStar aStar d a b c y ⟨j.val + 1, h1⟩ else 0) =
      if h1 : j.val + 1 < N then
        heptaAlpha cStar bStar aStar d a b c j.val *
          heptaX cStar bStar aStar d a b c y ⟨j.val + 1, h1⟩ else 0 := by
    split_ifs with h1
    · rw [heptaU_apply_supOne _ _ _ _ _ _ _ (by dsimp)]
    · rfl
  have ht2 : (if h2 : j.val + 2 < N then
      heptaU cStar bStar aStar d a b c j ⟨j.val + 2, h2⟩ *
        heptaX cStar bStar aStar d a b c y ⟨j.val + 2, h2⟩ else 0) =
      if h2 : j.val + 2 < N then
        heptaBeta cStar bStar aStar d a b c j.val *
          heptaX cStar bStar aStar d a b c y ⟨j.val + 2, h2⟩ else 0 := by
    split_ifs with h2
    · rw [heptaU_apply_supTwo _ _ _ _ _ _ _ (by dsimp)]
    · rfl
  have ht3 : (if h3 : j.val + 3 < N then
      heptaU cStar bStar aStar d a b c j ⟨j.val + 3, h3⟩ *
        heptaX cStar bStar aStar d a b c y ⟨j.val + 3, h3⟩ else 0) =
      if h3 : j.val + 3 < N then
        heptaGamma cStar bStar aStar d a b c j.val *
          heptaX cStar bStar aStar d a b c y ⟨j.val + 3, h3⟩ else 0 := by
    split_ifs with h3
    · rw [heptaU_apply_supThree _ _ _ _ _ _ _ (by dsimp)]
    · rfl
  rw [ht1, ht2, ht3]
  rw [heptaX_eq]
  ring

/-- Combined symbolic system identity: `heptaPerturbed *ᵥ heptaX = RatFunc.C ∘ y`. -/
theorem heptaPerturbed_mulVec_heptaX (cStar bStar aStar d a b c y : Fin N → K) :
    (heptaPerturbed cStar bStar aStar d a b c).mulVec (heptaX cStar bStar aStar d a b c y) =
      RatFunc.C ∘ y := by
  rw [← heptaL_mul_heptaU, ← Matrix.mulVec_mulVec, heptaU_mulVec_heptaX, heptaL_mulVec_heptaZ]

end SymbolicRecurrence

end

end Papers.arxiv_1812_06720

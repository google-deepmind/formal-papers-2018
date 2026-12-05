module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Elisabetta
   Bergamini, Oded Green, David A. Bader, Henning Meyerhenke, "Scalable Katz Ranking Computation
   in Large Static and Dynamic Graphs", arXiv:1807.03847, https://arxiv.org/abs/1807.03847.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03847.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Per-Node Katz Centrality Bounds, Monotonicity, Sharpness, and ε-Separation

Formalization of Section 3.1 and Appendix A of *Scalable Katz Ranking Computation in Large Static
and Dynamic Graphs* (`arXiv:1807.03847`).

## Main definitions

* `gammaWith`, `gamma`: tail multiplier `γ = deg_max / (1 - α · deg_max)` (Theorem 1).
* `lowerBound`, `undirectedLowerBound`, `upperBoundWith`, `upperBound`: directed/undirected
  per-node lower bounds `ℓ_r(v)` and upper bounds `u_r(v)` (Section 3.1).
* `defaultAlpha`: the default attenuation factor `α = 1 / (1 + deg_max)` (Section 3.1).
* `IsSeparated`, `IsEpsSeparated`: node separation and `ε`-separation (Definition 1,
  ).
* `RankingCriterion`, `TopKCriterion`, `ScoreCriterion`, `PairCriterion`: the four stopping
  criteria of Section 3.1.

## Main results

* `lowerBound_le_katzCentrality`, `undirectedLowerBound_le_katzCentrality`: validity of directed
  and improved undirected lower bounds (Section 3.1).
* `katzCentrality_le_upperBound`, `katzCentrality_le_upperBound_of_lt_inv`: **Theorem 1**,
  upper-bound correctness for all `r ≥ 1` (and `r = 0`).
* `lowerBound_mono`, `undirectedLowerBound_mono`, `upperBound_anti`: **Lemma 2**
  (, Appendix A), monotonicity of `ℓ_i(x)` and antitonicity of `u_i(x)`.
* `upperBound_eq_katzCentrality_of_outRegular`, `upperBound_eq_katzCentrality_completeGraph`:
  **Lemma 3** (Section 3.1 & Appendix A), sharpness `u_i(x) = c(x)` on complete graphs `K_n` (and
  all out-regular digraphs), together with divergence
  `not_summable_katzTerm_completeGraph_of_one_le` for `δ ≥ 1`.
* `katzCentrality_lt_of_isSeparated`, `katzCentrality_sub_lt_of_isEpsSeparated`,
  `eventually_scoreCriterion`, `eventually_rankingCriterion`, `eventually_isSeparated_of_lt`,
  `topKCriterion_card_iff_rankingCriterion`: ranking guarantees and eventual convergence of all
  stopping criteria.
-/

public section

namespace Papers.arxiv_1807_03847

open Filter Topology

section BoundsDefs

variable {V : Type*} [Fintype V]

/-- Tail-bound multiplier `γ(d, α) = d / (1 - α · d)` parameterized by a degree bound `d : ℕ`. -/
noncomputable def gammaWith (d : ℕ) (α : ℝ) : ℝ :=
  (d : ℝ) / (1 - α * (d : ℝ))

/-- The graph tail multiplier `γ = deg_max / (1 - α · deg_max)` from Theorem 1. -/
noncomputable def gamma (G : Digraph V) (α : ℝ) : ℝ :=
  gammaWith (maxOutDegree G) α

/-- `gammaWith d α` is nonnegative when `0 ≤ α` and `α · d < 1`. -/
theorem gammaWith_nonneg {d : ℕ} {α : ℝ} (hα : α * (d : ℝ) < 1) : 0 ≤ gammaWith d α := by
  unfold gammaWith
  exact div_nonneg (Nat.cast_nonneg d) (by linarith)

/-- `gammaWith` is monotone in the degree bound `d` on the convergence region `α · d₂ < 1`. -/
theorem gammaWith_mono {d₁ d₂ : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hd : d₁ ≤ d₂)
    (hα2 : α * (d₂ : ℝ) < 1) : gammaWith d₁ α ≤ gammaWith d₂ α := by
  have hd' : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd
  have h1 : 0 < 1 - α * (d₁ : ℝ) := by nlinarith
  have h2 : 0 < 1 - α * (d₂ : ℝ) := by linarith
  unfold gammaWith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Key algebraic identity `(1 + α · γ) · d = γ` (avoiding division by `γ` when `d = 0`),
underlying the proof of Lemma 2. -/
theorem one_add_mul_gammaWith_mul_eq {d : ℕ} {α : ℝ} (hα : α * (d : ℝ) < 1) :
    (1 + α * gammaWith d α) * (d : ℝ) = gammaWith d α := by
  have hne : 1 - α * (d : ℝ) ≠ 0 := by linarith
  unfold gammaWith
  field_simp [hne]
  ring

/-- Directed per-node lower bound `ℓ_r(v) = ∑_{i=1}^r ω_i(v) · α^i` (Section 3.1). -/
noncomputable def lowerBound (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) : ℝ :=
  partialKatz G α r v

/-- `lowerBound G α r v` equals `partialKatz G α r v`. -/
theorem lowerBound_eq_partialKatz (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    lowerBound G α r v = partialKatz G α r v := by rfl

/-- Improved per-node lower bound `ℓ_r(v) = ∑_{i=1}^r ω_i(v) · α^i + ω_r(v) · α^{r+1}` for
undirected (symmetric) graphs (Section 3.1, Algorithm 1). -/
noncomputable def undirectedLowerBound (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) : ℝ :=
  partialKatz G α r v + α ^ (r + 1) * (walkCount G r v : ℝ)

/-- Formula for `undirectedLowerBound G α r v`. -/
theorem undirectedLowerBound_eq (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    undirectedLowerBound G α r v = partialKatz G α r v + α ^ (r + 1) * (walkCount G r v : ℝ) := by
  rfl

/-- Per-node upper bound parameterized by an arbitrary upper bound `d ≥ deg_max`:
`u_r(v; d) = c_r(v) + α^{r+1} · ω_r(v) · γ(d, α)`. -/
noncomputable def upperBoundWith (d : ℕ) (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) : ℝ :=
  partialKatz G α r v + α ^ (r + 1) * (walkCount G r v : ℝ) * gammaWith d α

/-- Formula for `upperBoundWith d G α r v`. -/
theorem upperBoundWith_eq (d : ℕ) (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    upperBoundWith d G α r v =
      partialKatz G α r v + α ^ (r + 1) * (walkCount G r v : ℝ) * gammaWith d α := by
  rfl

/-- Per-node upper bound `u_r(v) := ∑_{i=1}^r α^i · ω_i(v) + α^{r+1} · ω_r(v) · γ` from
Theorem 1. -/
noncomputable def upperBound (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) : ℝ :=
  upperBoundWith (maxOutDegree G) G α r v

/-- `upperBound G α r v` equals `upperBoundWith (maxOutDegree G) G α r v`. -/
theorem upperBound_eq_upperBoundWith (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    upperBound G α r v = upperBoundWith (maxOutDegree G) G α r v := by
  rfl

/-- Formula for `gammaWith d α`. -/
theorem gammaWith_eq (d : ℕ) (α : ℝ) : gammaWith d α = (d : ℝ) / (1 - α * (d : ℝ)) := by rfl

/-- Formula for `gamma G α`. -/
theorem gamma_eq (G : Digraph V) (α : ℝ) : gamma G α = gammaWith (maxOutDegree G) α := by rfl

/-- The generally-accepted default attenuation factor `α = 1 / (1 + deg_max)` used in Section 3.1
and Section 5. -/
noncomputable def defaultAlpha (G : Digraph V) : ℝ :=
  1 / (1 + (maxOutDegree G : ℝ))

/-- `defaultAlpha G` is strictly positive. -/
theorem defaultAlpha_pos (G : Digraph V) : 0 < defaultAlpha G := by
  unfold defaultAlpha
  have : (0 : ℝ) < 1 + (maxOutDegree G : ℝ) := by positivity
  exact div_pos one_pos this

/-- `defaultAlpha G` always satisfies the convergence condition `α · deg_max < 1` (Section 3.1). -/
theorem defaultAlpha_mul_maxOutDegree_lt_one (G : Digraph V) :
    defaultAlpha G * (maxOutDegree G : ℝ) < 1 := by
  unfold defaultAlpha
  have hpos : (0 : ℝ) < 1 + (maxOutDegree G : ℝ) := by positivity
  rw [one_div_mul_eq_div, div_lt_one hpos]
  linarith

end BoundsDefs

section LowerAndUpperBounds

variable {V : Type*} [Fintype V]

/-- Validity of the directed lower bound `ℓ_r(v) ≤ c(v)` (Section 3.1). -/
theorem lowerBound_le_katzCentrality (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (r : ℕ) (v : V) :
    lowerBound G α r v ≤ katzCentrality G α v := by
  rw [lowerBound, katzCentrality_eq_partialKatz_add_tail G hα0 hα r v]
  have htail : 0 ≤ ∑' j : ℕ, α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ) :=
    tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _)
  linarith

/-- The undirected lower bound improves upon the directed lower bound whenever `0 ≤ α`. -/
theorem lowerBound_le_undirectedLowerBound (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (r : ℕ) (v : V) :
    lowerBound G α r v ≤ undirectedLowerBound G α r v := by
  unfold lowerBound undirectedLowerBound
  have hterm : 0 ≤ α ^ (r + 1) * (walkCount G r v : ℝ) :=
    mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _)
  linarith

/-- Validity of the improved undirected lower bound `c_r(v) + α^{r+1} · ω_r(v) ≤ c(v)` for
symmetric digraphs and `r ≥ 1` (Section 3.1). -/
theorem undirectedLowerBound_le_katzCentrality {G : Digraph V}
    (hSymm : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) {r : ℕ} (hr : 1 ≤ r) (v : V) :
    undirectedLowerBound G α r v ≤ katzCentrality G α v := by
  have hw : (walkCount G r v : ℝ) ≤ (walkCount G (r + 1) v : ℝ) := by
    exact_mod_cast walkCount_le_walkCount_succ_of_symm hSymm hr v
  calc undirectedLowerBound G α r v
      = partialKatz G α r v + α ^ (r + 1) * (walkCount G r v : ℝ) := rfl
    _ ≤ partialKatz G α r v + α ^ (r + 1) * (walkCount G (r + 1) v : ℝ) := by
        gcongr
    _ = lowerBound G α (r + 1) v := (partialKatz_succ G α r v).symm
    _ ≤ katzCentrality G α v := lowerBound_le_katzCentrality G hα0 hα (r + 1) v

/-- Generalized Theorem 1: for any upper bound `d ≥ deg_max` with
`0 ≤ α` and `α · d < 1`, `u_r(v; d)` upper-bounds `c(v)` for all `r : ℕ`. -/
theorem katzCentrality_le_upperBoundWith {d : ℕ} (G : Digraph V) (hd : maxOutDegree G ≤ d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (d : ℝ) < 1) (r : ℕ) (v : V) :
    katzCentrality G α v ≤ upperBoundWith d G α r v := by
  have hαG : α * (maxOutDegree G : ℝ) < 1 := by
    have hd' : (maxOutDegree G : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  rw [katzCentrality_eq_partialKatz_add_tail G hα0 hαG r v, upperBoundWith]
  have htail_le :
      ∑' j : ℕ, α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ) ≤
        α ^ (r + 1) * (walkCount G r v : ℝ) * gammaWith d α := by
    let q : ℝ := α * (d : ℝ)
    have hq0 : 0 ≤ q := mul_nonneg hα0 (Nat.cast_nonneg d)
    have hgeom : Summable (fun j : ℕ ↦ α ^ (r + 1) * (walkCount G r v : ℝ) * (d : ℝ) * q ^ j) :=
      (summable_geometric_of_lt_one hq0 hα).mul_left _
    have hts : Summable (fun j : ℕ ↦ α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ)) := by
      have hs := (summable_katzTerm G hα0 hαG v).comp_injective (add_left_injective r)
      refine hs.congr fun j ↦ ?_
      simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm j r]
    have hpt : ∀ j : ℕ, α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ) ≤
        α ^ (r + 1) * (walkCount G r v : ℝ) * (d : ℝ) * q ^ j := fun j ↦ by
      have hw : walkCount G (r + (j + 1)) v ≤ d ^ (j + 1) * walkCount G r v :=
        (walkCount_add_le G r (j + 1) v).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd (j + 1)))
      have hw' : (walkCount G (r + j + 1) v : ℝ) ≤ (d : ℝ) ^ (j + 1) * (walkCount G r v : ℝ) := by
        simpa only [Nat.add_assoc, Nat.cast_mul, Nat.cast_pow] using
          (Nat.cast_le (α := ℝ)).mpr hw
      calc α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ)
          ≤ α ^ (r + j + 1) * ((d : ℝ) ^ (j + 1) * (walkCount G r v : ℝ)) :=
            mul_le_mul_of_nonneg_left hw' (pow_nonneg hα0 _)
        _ = α ^ (r + 1) * (walkCount G r v : ℝ) * (d : ℝ) * q ^ j := by
            simp only [q, mul_pow, pow_add, pow_succ]
            ring
    calc ∑' j : ℕ, α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ)
        ≤ ∑' j : ℕ, α ^ (r + 1) * (walkCount G r v : ℝ) * (d : ℝ) * q ^ j :=
          hts.tsum_le_tsum hpt hgeom
      _ = α ^ (r + 1) * (walkCount G r v : ℝ) * (d : ℝ) * ∑' j : ℕ, q ^ j := by
          rw [tsum_mul_left]
      _ = α ^ (r + 1) * (walkCount G r v : ℝ) * (d : ℝ) * (1 - q)⁻¹ := by
          rw [tsum_geometric_of_lt_one hq0 hα]
      _ = α ^ (r + 1) * (walkCount G r v : ℝ) * gammaWith d α := by
          unfold gammaWith
          simp only [q, div_eq_mul_inv]
          ring
  linarith

/-- **Theorem 1** (, Section 3.1): for any `r : ℕ` (in particular
`r ≥ 1`), `v ∈ V`, `0 ≤ α`, and `α · deg_max < 1`, the value
`u_r(v) = c_r(v) + α^{r+1} · ω_r(v) · γ` is an upper bound on `c(v)`. -/
theorem katzCentrality_le_upperBound (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (r : ℕ) (v : V) :
    katzCentrality G α v ≤ upperBound G α r v :=
  katzCentrality_le_upperBoundWith G le_rfl hα0 hα r v

/-- **Theorem 1** stated with the paper's explicit hypothesis
`α < 1 / deg_max` (for `deg_max > 0`, holding for all `r : ℕ`, in particular `r ≥ 1`). -/
theorem katzCentrality_le_upperBound_of_lt_inv (G : Digraph V) (hd : 0 < maxOutDegree G)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / (maxOutDegree G : ℝ)) (r : ℕ) (v : V) :
    katzCentrality G α v ≤ upperBound G α r v := by
  have hd' : (0 : ℝ) < (maxOutDegree G : ℝ) := by exact_mod_cast hd
  have hmul : α * (maxOutDegree G : ℝ) < 1 := by
    rwa [lt_div_iff₀ hd'] at hα
  exact katzCentrality_le_upperBound G hα0 hmul r v

/-- For the default attenuation factor `α = 1 / (1 + deg_max)`, the Katz series converges and
Theorem 1 yields a valid upper bound at every iteration (Section 3.1). -/
theorem katzCentrality_le_upperBound_defaultAlpha (G : Digraph V) (r : ℕ) (v : V) :
    katzCentrality G (defaultAlpha G) v ≤ upperBound G (defaultAlpha G) r v :=
  katzCentrality_le_upperBound G (defaultAlpha_pos G).le
    (defaultAlpha_mul_maxOutDegree_lt_one G) r v

end LowerAndUpperBounds

section MonotonicityAndConvergence

variable {V : Type*} [Fintype V]

/-- **Lemma 2 (, lower-bound part)**: for each `x ∈ V` and `0 ≤ α`, the
directed lower bound `ℓ_i(x)` is non-decreasing in `i`. -/
theorem lowerBound_mono (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α) (x : V) :
    Monotone (fun i : ℕ ↦ lowerBound G α i x) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [lowerBound, lowerBound, partialKatz_succ]
  have hterm : 0 ≤ α ^ (i + 1) * (walkCount G (i + 1) x : ℝ) :=
    mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _)
  linarith

/-- **Lemma 2 (, undirected lower-bound part)**: for a symmetric
(undirected) graph, `0 ≤ α`, and `1 ≤ i ≤ j`, the improved undirected lower bound `ℓ_i(x)` is
non-decreasing in `i`. -/
theorem undirectedLowerBound_mono {G : Digraph V}
    (hSymm : ∀ ⦃u w : V⦄, G.Adj u w → G.Adj w u) {α : ℝ} (hα0 : 0 ≤ α) (x : V)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    undirectedLowerBound G α i x ≤ undirectedLowerBound G α j x := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      undirectedLowerBound G α k x ≤ undirectedLowerBound G α (k + 1) x := fun k hk ↦ by
    unfold undirectedLowerBound
    rw [partialKatz_succ]
    have hw : (walkCount G k x : ℝ) ≤ (walkCount G (k + 1) x : ℝ) := by
      exact_mod_cast walkCount_le_walkCount_succ_of_symm hSymm hk x
    have h1 : α ^ (k + 1) * (walkCount G k x : ℝ) ≤ α ^ (k + 1) * (walkCount G (k + 1) x : ℝ) :=
      mul_le_mul_of_nonneg_left hw (pow_nonneg hα0 _)
    have h2 : 0 ≤ α ^ (k + 2) * (walkCount G (k + 1) x : ℝ) :=
      mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m with
  | zero => simp
  | succ m ih =>
    calc undirectedLowerBound G α i x
        ≤ undirectedLowerBound G α (i + m) x := ih (Nat.le_add_right i m)
      _ ≤ undirectedLowerBound G α (i + m + 1) x :=
          hstep (i + m) (Nat.le_trans hi (Nat.le_add_right i m))

/-- Generalized **Lemma 2 (, upper-bound part)**: for any `d ≥ deg_max`,
`0 ≤ α`, and `α · d < 1`, `u_i(x; d)` is non-increasing in `i`. -/
theorem upperBoundWith_anti {d : ℕ} (G : Digraph V) (hd : maxOutDegree G ≤ d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (d : ℝ) < 1) (x : V) :
    Antitone (fun i : ℕ ↦ upperBoundWith d G α i x) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  unfold upperBoundWith
  rw [partialKatz_succ]
  have hw : (walkCount G (i + 1) x : ℝ) ≤ (d : ℝ) * (walkCount G i x : ℝ) := by
    have hnat : walkCount G (i + 1) x ≤ d * walkCount G i x :=
      (walkCount_succ_le G i x).trans (Nat.mul_le_mul_right _ hd)
    exact_mod_cast hnat
  have hγ0 : 0 ≤ gammaWith d α := gammaWith_nonneg hα
  have hfac : 0 ≤ α ^ (i + 1) * (1 + α * gammaWith d α) := by positivity
  have hid : (1 + α * gammaWith d α) * (d : ℝ) = gammaWith d α :=
    one_add_mul_gammaWith_mul_eq hα
  have hdiff :
      α ^ (i + 1) * (walkCount G (i + 1) x : ℝ) +
          α ^ (i + 2) * (walkCount G (i + 1) x : ℝ) * gammaWith d α ≤
        α ^ (i + 1) * (walkCount G i x : ℝ) * gammaWith d α := by
    calc α ^ (i + 1) * (walkCount G (i + 1) x : ℝ) +
            α ^ (i + 2) * (walkCount G (i + 1) x : ℝ) * gammaWith d α
        = α ^ (i + 1) * (1 + α * gammaWith d α) * (walkCount G (i + 1) x : ℝ) := by
          rw [pow_succ]; ring
      _ ≤ α ^ (i + 1) * (1 + α * gammaWith d α) * ((d : ℝ) * (walkCount G i x : ℝ)) :=
          mul_le_mul_of_nonneg_left hw hfac
      _ = α ^ (i + 1) * (walkCount G i x : ℝ) * ((1 + α * gammaWith d α) * (d : ℝ)) := by ring
      _ = α ^ (i + 1) * (walkCount G i x : ℝ) * gammaWith d α := by rw [hid]
  linarith

/-- **Lemma 2 (, upper-bound part, Section 3.1 & Appendix A)**: for each
`x ∈ V`, `0 ≤ α`, and `α · deg_max < 1`, `u_i(x)` is non-increasing in `i`. -/
theorem upperBound_anti (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (x : V) :
    Antitone (fun i : ℕ ↦ upperBound G α i x) :=
  upperBoundWith_anti G le_rfl hα0 hα x

/-- Geometric upper bound on the per-node gap `u_r(x) - ℓ_r(x)`:
`u_r(x) - ℓ_r(x) ≤ α · (α · deg_max)^r · γ`. -/
theorem upperBound_sub_lowerBound_le (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (r : ℕ) (x : V) :
    upperBound G α r x - lowerBound G α r x ≤
      α * (α * (maxOutDegree G : ℝ)) ^ r * gamma G α := by
  unfold upperBound upperBoundWith lowerBound gamma
  have hγ0 : 0 ≤ gammaWith (maxOutDegree G) α := gammaWith_nonneg hα
  have hw : (walkCount G r x : ℝ) ≤ (maxOutDegree G : ℝ) ^ r := by
    exact_mod_cast walkCount_le_maxOutDegree_pow G r x
  have h1 : α ^ (r + 1) * (walkCount G r x : ℝ) * gammaWith (maxOutDegree G) α ≤
      α ^ (r + 1) * (maxOutDegree G : ℝ) ^ r * gammaWith (maxOutDegree G) α := by
    gcongr
  have h2 : α ^ (r + 1) * (maxOutDegree G : ℝ) ^ r * gammaWith (maxOutDegree G) α =
      α * (α * (maxOutDegree G : ℝ)) ^ r * gammaWith (maxOutDegree G) α := by
    rw [pow_succ', mul_pow]
    ring
  linarith

/-- The bound gap `u_r(x) - ℓ_r(x)` tends to `0` as `r → ∞`. -/
theorem tendsto_upperBound_sub_lowerBound (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (x : V) :
    Tendsto (fun r : ℕ ↦ upperBound G α r x - lowerBound G α r x) atTop (𝓝 0) := by
  have hq0 : 0 ≤ α * (maxOutDegree G : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg _)
  have hpow : Tendsto (fun r : ℕ ↦ (α * (maxOutDegree G : ℝ)) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hα
  have htop : Tendsto (fun r : ℕ ↦ α * (α * (maxOutDegree G : ℝ)) ^ r * gamma G α)
      atTop (𝓝 0) := by
    simpa using (hpow.const_mul α).mul_const (gamma G α)
  refine squeeze_zero (fun r ↦ ?_) (fun r ↦ upperBound_sub_lowerBound_le G hα0 hα r x) htop
  have hle := lowerBound_le_katzCentrality G hα0 hα r x
  have hge := katzCentrality_le_upperBound G hα0 hα r x
  linarith

/-- The directed lower bounds `ℓ_r(x)` converge to `c(x)` as `r → ∞`. -/
theorem tendsto_lowerBound_katzCentrality (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (x : V) :
    Tendsto (fun r : ℕ ↦ lowerBound G α r x) atTop (𝓝 (katzCentrality G α x)) := by
  have h := (summable_katzTerm G hα0 hα x).hasSum.tendsto_sum_nat
  simpa only [← partialKatz_eq_sum, ← lowerBound_eq_partialKatz, ← katzCentrality_eq_tsum] using h

/-- The upper bounds `u_r(x)` converge to `c(x)` as `r → ∞`. -/
theorem tendsto_upperBound_katzCentrality (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (x : V) :
    Tendsto (fun r : ℕ ↦ upperBound G α r x) atTop (𝓝 (katzCentrality G α x)) := by
  have hadd := (tendsto_lowerBound_katzCentrality G hα0 hα x).add
    (tendsto_upperBound_sub_lowerBound G hα0 hα x)
  simpa using hadd

/-- For a symmetric graph, the improved undirected lower bounds also converge to `c(x)`. -/
theorem tendsto_undirectedLowerBound_katzCentrality {G : Digraph V}
    (hSymm : ∀ ⦃u w : V⦄, G.Adj u w → G.Adj w u) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (x : V) :
    Tendsto (fun r : ℕ ↦ undirectedLowerBound G α r x) atTop (𝓝 (katzCentrality G α x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_lowerBound_katzCentrality G hα0 hα x) tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun r ↦ lowerBound_le_undirectedLowerBound G hα0 r x
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact undirectedLowerBound_le_katzCentrality hSymm hα0 hα hr x

end MonotonicityAndConvergence

section CompleteGraphSharpness

variable {V : Type*} [Fintype V]

/-- Closed-form Katz centrality on any `d`-out-regular digraph: `c(x) = (α d) / (1 - α d)`
(Appendix A). -/
theorem katzCentrality_of_outRegular {G : Digraph V} {d : ℕ}
    (hreg : ∀ v : V, outDegree G v = d) {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (d : ℝ) < 1) (x : V) :
    katzCentrality G α x = (α * (d : ℝ)) / (1 - α * (d : ℝ)) := by
  let δ : ℝ := α * (d : ℝ)
  have hδ0 : 0 ≤ δ := mul_nonneg hα0 (Nat.cast_nonneg d)
  rw [katzCentrality_eq_tsum]
  have hterm : ∀ k : ℕ, α ^ (k + 1) * (walkCount G (k + 1) x : ℝ) = δ * δ ^ k := fun k ↦ by
    rw [walkCount_of_outRegular hreg (k + 1) x, Nat.cast_pow, ← mul_pow, pow_succ']
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hδ0 hα, div_eq_mul_inv]
  rfl

/-- Sharpness of Theorem 1 on any `d`-out-regular digraph: `u_i(x) = c(x)` for all `x ∈ V` and
`i ∈ ℕ`. -/
theorem upperBound_eq_katzCentrality_of_outRegular {G : Digraph V} {d : ℕ}
    (hreg : ∀ v : V, outDegree G v = d) {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (d : ℝ) < 1)
    (i : ℕ) (x : V) :
    upperBound G α i x = katzCentrality G α x := by
  have : Nonempty V := ⟨x⟩
  have hmax : maxOutDegree G = d := maxOutDegree_eq_of_outRegular hreg
  rw [katzCentrality_of_outRegular hreg hα0 hα x]
  unfold upperBound upperBoundWith gammaWith
  rw [hmax, walkCount_of_outRegular hreg i x, Nat.cast_pow]
  let δ : ℝ := α * (d : ℝ)
  have hne : 1 - δ ≠ 0 := by linarith
  have hpart : partialKatz G α i x = δ * (1 - δ ^ i) / (1 - δ) := by
    rw [partialKatz_eq_sum]
    have hterm : ∀ j : ℕ, α ^ (j + 1) * (walkCount G (j + 1) x : ℝ) = δ * δ ^ j := fun j ↦ by
      rw [walkCount_of_outRegular hreg (j + 1) x, Nat.cast_pow, ← mul_pow, pow_succ']
    simp_rw [hterm, ← Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range i, δ ^ j) * (1 - δ) = 1 - δ ^ i := by
      have h := geom_sum_mul_neg δ i
      linarith
    rw [eq_div_iff hne]
    calc δ * (∑ j ∈ Finset.range i, δ ^ j) * (1 - δ)
        = δ * ((∑ j ∈ Finset.range i, δ ^ j) * (1 - δ)) := by ring
      _ = δ * (1 - δ ^ i) := by rw [hgeom]
  rw [hpart]
  have hrem : α ^ (i + 1) * (d : ℝ) ^ i * ((d : ℝ) / (1 - δ)) = δ ^ (i + 1) / (1 - δ) := by
    simp only [δ, mul_pow, pow_succ]
    field_simp [hne]
  rw [hrem, ← add_div]
  congr 1
  rw [pow_succ']
  ring

/-- Closed-form Katz centrality on the complete graph `K_n` (`ofSimpleGraph ⊤`):
`c(x) = δ / (1 - δ)` where `δ = α · (|V| - 1)` (Appendix A). -/
theorem katzCentrality_completeGraph {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * ((Fintype.card V - 1 : ℕ) : ℝ) < 1) (x : V) :
    katzCentrality (ofSimpleGraph (⊤ : SimpleGraph V)) α x =
      (α * ((Fintype.card V - 1 : ℕ) : ℝ)) / (1 - α * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  classical
  refine katzCentrality_of_outRegular (fun v ↦ ?_) hα0 hα x
  rw [outDegree_ofSimpleGraph, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton]

/-- **Lemma 3 (Complete graph sharpness, Section 3.1 & Appendix A)**: if `G` is a complete graph
(`ofSimpleGraph ⊤`), then `u_i(x) = c(x)` for all `x ∈ V` and `i ∈ ℕ`. -/
theorem upperBound_eq_katzCentrality_completeGraph {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * ((Fintype.card V - 1 : ℕ) : ℝ) < 1) (i : ℕ) (x : V) :
    upperBound (ofSimpleGraph (⊤ : SimpleGraph V)) α i x =
      katzCentrality (ofSimpleGraph (⊤ : SimpleGraph V)) α x := by
  classical
  refine upperBound_eq_katzCentrality_of_outRegular (fun v ↦ ?_) hα0 hα i x
  rw [outDegree_ofSimpleGraph, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton]

/-- Divergence on the complete graph when `δ = α · (|V| - 1) ≥ 1` (Appendix A, proof of
Lemma 3). -/
theorem not_summable_katzTerm_completeGraph_of_one_le {α : ℝ}
    (hα : 1 ≤ α * ((Fintype.card V - 1 : ℕ) : ℝ)) (x : V) :
    ¬ Summable (fun k : ℕ ↦
        α ^ (k + 1) * (walkCount (ofSimpleGraph (⊤ : SimpleGraph V)) (k + 1) x : ℝ)) := by
  intro hs
  have htend := hs.tendsto_atTop_zero
  have hge : ∀ k : ℕ, (1 : ℝ) ≤
      α ^ (k + 1) * (walkCount (ofSimpleGraph (⊤ : SimpleGraph V)) (k + 1) x : ℝ) := fun k ↦ by
    rw [walkCount_completeGraph, Nat.cast_pow, ← mul_pow]
    exact one_le_pow₀ hα
  have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend hge
  linarith

end CompleteGraphSharpness

section SeparationAndCriteria

variable {V : Type*}

/-- Node `w` is *separated* ahead of node `v` by lower/upper bounds `(ℓ, u)` iff `ℓ(w) > u(v)`
(Section 3.1). -/
def IsSeparated (ℓ u : V → ℝ) (w v : V) : Prop :=
  u v < ℓ w

/-- Characterization of `IsSeparated`. -/
theorem isSeparated_iff {ℓ u : V → ℝ} {w v : V} : IsSeparated ℓ u w v ↔ u v < ℓ w := by rfl

/-- **Definition 1** (, Section 3.1): given `ε > 0`, node `w` is
`ε`-*separated* ahead of node `v` (for `ℓ(w) ≥ ℓ(v)`) iff `ℓ(w) > u(v) - ε`. -/
def IsEpsSeparated (ℓ u : V → ℝ) (ε : ℝ) (w v : V) : Prop :=
  u v - ε < ℓ w

/-- Characterization of `IsEpsSeparated`. -/
theorem isEpsSeparated_iff {ℓ u : V → ℝ} {ε : ℝ} {w v : V} :
    IsEpsSeparated ℓ u ε w v ↔ u v - ε < ℓ w := by rfl

/-- Separated nodes are `ε`-separated for every `ε > 0` (Section 3.1). -/
theorem isEpsSeparated_of_isSeparated {ℓ u : V → ℝ} {ε : ℝ} (hε : 0 < ε) {w v : V}
    (hsep : IsSeparated ℓ u w v) : IsEpsSeparated ℓ u ε w v := by
  unfold IsSeparated at hsep
  unfold IsEpsSeparated
  linarith

/-- If `(ℓ, u)` are valid bounds on `c` and `w` is separated ahead of `v`, then `c(w) > c(v)`
(Section 3.1). -/
theorem score_lt_of_isSeparated {c ℓ u : V → ℝ} {w v : V}
    (hℓ : ℓ w ≤ c w) (hu : c v ≤ u v) (hsep : IsSeparated ℓ u w v) :
    c v < c w := by
  unfold IsSeparated at hsep
  linarith

/-- Nodes with equal scores can never be strictly separated by valid bounds (Section 3.1). -/
theorem not_isSeparated_of_eq {c ℓ u : V → ℝ} {w v : V}
    (hℓ : ℓ w ≤ c w) (hu : c v ≤ u v) (heq : c w = c v) :
    ¬ IsSeparated ℓ u w v := by
  intro hsep
  have hlt := score_lt_of_isSeparated hℓ hu hsep
  linarith

/-- If `(ℓ, u)` are valid bounds on `c` and `w` is `ε`-separated ahead of `v`, then
`c(v) - c(w) < ε` (Section 3.1): ranking `w` before `v` can only invert pairs whose true scores
differ by strictly less than `ε`. -/
theorem score_sub_lt_of_isEpsSeparated {c ℓ u : V → ℝ} {ε : ℝ} {w v : V}
    (hℓ : ℓ w ≤ c w) (hu : c v ≤ u v) (hsep : IsEpsSeparated ℓ u ε w v) :
    c v - c w < ε := by
  unfold IsEpsSeparated at hsep
  linarith

/-- **Ranking criterion** (Section 3.1): every ordered pair `(w, v)` with `ℓ(w) ≥ ℓ(v)` is
`ε`-separated. -/
def RankingCriterion (ℓ u : V → ℝ) (ε : ℝ) : Prop :=
  ∀ w v : V, ℓ v ≤ ℓ w → IsEpsSeparated ℓ u ε w v

/-- **Top-`k` criterion** (Section 3.1): there exists a set `S` of `min k |V|` top nodes (with
respect to `ℓ`) whose members are pairwise `ε`-separated (whenever `ℓ(v) ≤ ℓ(w)`) and
`ε`-separated from all nodes outside `S`. -/
def TopKCriterion [Fintype V] (ℓ u : V → ℝ) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = min k (Fintype.card V) ∧
    (∀ w ∈ S, ∀ v ∈ S, ℓ v ≤ ℓ w → IsEpsSeparated ℓ u ε w v) ∧
    (∀ w ∈ S, ∀ v ∉ S, ℓ v ≤ ℓ w ∧ IsEpsSeparated ℓ u ε w v)

/-- **Score criterion** (Section 3.1): `u(v) - ℓ(v) < ε` for every node `v ∈ V`. -/
def ScoreCriterion (ℓ u : V → ℝ) (ε : ℝ) : Prop :=
  ∀ v : V, u v - ℓ v < ε

/-- Characterization of `ScoreCriterion`. -/
theorem scoreCriterion_iff {ℓ u : V → ℝ} {ε : ℝ} :
    ScoreCriterion ℓ u ε ↔ ∀ v : V, u v - ℓ v < ε := by rfl

/-- **Pair criterion** (Section 3.1): two given nodes `w, v` are `ε`-separated in order of
decreasing lower bound. -/
def PairCriterion (ℓ u : V → ℝ) (ε : ℝ) (w v : V) : Prop :=
  (ℓ v ≤ ℓ w ∧ IsEpsSeparated ℓ u ε w v) ∨ (ℓ w ≤ ℓ v ∧ IsEpsSeparated ℓ u ε v w)

/-- Under the ranking criterion, any ordering consistent with non-increasing `ℓ` yields a correct
ranking up to pairs with score difference `< ε` (Section 3.1). -/
theorem rankingCriterion_implies_score_order {c ℓ u : V → ℝ} {ε : ℝ}
    (hℓ : ∀ x, ℓ x ≤ c x) (hu : ∀ x, c x ≤ u x) (hrc : RankingCriterion ℓ u ε)
    {w v : V} (hle : ℓ v ≤ ℓ w) : c v - c w < ε :=
  score_sub_lt_of_isEpsSeparated (hℓ w) (hu v) (hrc w v hle)

/-- Under the score criterion, both `ℓ(v)` and `u(v)` approximate the true score `c(v)` within an
additive error strictly less than `ε` (Section 3.1). -/
theorem scoreCriterion_implies_abs_sub_lt {c ℓ u : V → ℝ} {ε : ℝ}
    (hℓ : ∀ x, ℓ x ≤ c x) (hu : ∀ x, c x ≤ u x) (hsc : ScoreCriterion ℓ u ε) (v : V) :
    |c v - ℓ v| < ε ∧ |u v - c v| < ε := by
  have hlv := hℓ v
  have huv := hu v
  have hgap := hsc v
  constructor
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

/-- The score criterion implies the ranking criterion. -/
theorem scoreCriterion_implies_rankingCriterion {ℓ u : V → ℝ} {ε : ℝ}
    (hsc : ScoreCriterion ℓ u ε) : RankingCriterion ℓ u ε := fun w v hle ↦ by
  unfold IsEpsSeparated
  have hv := hsc v
  linarith

/-- For `k = |V|`, the top-`k` criterion reduces identically to the ranking criterion
(Section 3.1). -/
theorem topKCriterion_card_iff_rankingCriterion [Fintype V] (ℓ u : V → ℝ) (ε : ℝ) :
    TopKCriterion ℓ u ε (Fintype.card V) ↔ RankingCriterion ℓ u ε := by
  constructor
  · rintro ⟨S, hcard, hS, _⟩ w v hle
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    rw [hSuniv] at hS
    exact hS w (Finset.mem_univ w) v (Finset.mem_univ v) hle
  · intro hrc
    refine ⟨Finset.univ, by simp, fun w _ v _ hle ↦ hrc w v hle, fun _ _ v hv ↦ ?_⟩
    exact (hv (Finset.mem_univ v)).elim

/-- For any `ε > 0`, `0 ≤ α`, and `α · deg_max < 1`, the score criterion eventually holds for all
sufficiently large `r` (and hence all four stopping criteria terminate). -/
theorem eventually_scoreCriterion [Fintype V] (G : Digraph V) {α ε : ℝ}
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ScoreCriterion (lowerBound G α r) (upperBound G α r) ε := by
  have hq0 : 0 ≤ α * (maxOutDegree G : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg _)
  have hpow : Tendsto (fun r : ℕ ↦ (α * (maxOutDegree G : ℝ)) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hα
  have htop : Tendsto (fun r : ℕ ↦ α * (α * (maxOutDegree G : ℝ)) ^ r * gamma G α)
      atTop (𝓝 0) := by
    simpa using (hpow.const_mul α).mul_const (gamma G α)
  have hev : ∀ᶠ r in atTop, α * (α * (maxOutDegree G : ℝ)) ^ r * gamma G α < ε :=
    htop.eventually (gt_mem_nhds hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  refine ⟨R, fun r hr v ↦ ?_⟩
  exact (upperBound_sub_lowerBound_le G hα0 hα r v).trans_lt (hR r hr)

/-- Eventual convergence of the ranking criterion (and in particular, any two nodes—even with
equal Katz score—eventually become `ε`-separated for every `ε > 0`, Section 3.1). -/
theorem eventually_rankingCriterion [Fintype V] (G : Digraph V) {α ε : ℝ}
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, RankingCriterion (lowerBound G α r) (upperBound G α r) ε := by
  obtain ⟨R, hR⟩ := eventually_scoreCriterion G hα0 hα hε
  exact ⟨R, fun r hr ↦ scoreCriterion_implies_rankingCriterion (hR r hr)⟩

/-- Any two nodes with strictly distinct Katz scores `c(v) < c(w)` eventually become strictly
separated (`ℓ_r(w) > u_r(v)`). -/
theorem eventually_isSeparated_of_lt [Fintype V] (G : Digraph V) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) {w v : V}
    (hlt : katzCentrality G α v < katzCentrality G α w) :
    ∃ R : ℕ, ∀ r ≥ R, IsSeparated (lowerBound G α r) (upperBound G α r) w v := by
  have hsub : Tendsto (fun r : ℕ ↦ lowerBound G α r w - upperBound G α r v) atTop
      (𝓝 (katzCentrality G α w - katzCentrality G α v)) :=
    (tendsto_lowerBound_katzCentrality G hα0 hα w).sub
      (tendsto_upperBound_katzCentrality G hα0 hα v)
  have hev : ∀ᶠ r in atTop, 0 < lowerBound G α r w - upperBound G α r v :=
    hsub.eventually (lt_mem_nhds (sub_pos.mpr hlt))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  exact ⟨R, fun r hr ↦ by unfold IsSeparated; linarith [hR r hr]⟩

end SeparationAndCriteria

end Papers.arxiv_1807_03847

end

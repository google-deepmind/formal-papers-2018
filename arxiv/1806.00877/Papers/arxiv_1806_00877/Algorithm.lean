module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Zhuoran Yang, Zhaoran Wang,
   Mingyi Hong, "Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual
   Optimization", arXiv:1806.00877 (v4), https://arxiv.org/abs/1806.00877. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_1806_00877.Defs

/-!
# `PD-DistIAG` Double-Averaging Algorithm & Consensus Tracking (`arXiv:1806.00877v4`)

Formalizes the primal-dual distributed incremental aggregated gradient (`PD-DistIAG`) algorithm,
its sample last-visit counters, primal and dual gradient tracking surrogates, network-averaged
trajectories, consensus Lyapunov dispersion measures, bounded sample-delay condition, and the
network-wide double-averaging gradient-tracking identity (Lemma 1), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1806_00877.visitCounter`, `PDDistIAGState`, `pdDistIAGRun`, `pdPrimal`,
  `pdDual`, `pdPrimalTracker`, `pdDualTracker`, `evalPrimalSampleGrad`, `evalDualSampleGrad`:
  `PD-DistIAG` counter, state, and exact primal-dual update recursions.
- `Papers.arxiv_1806_00877.networkAvg`, `avgPrimalParam`, `avgPrimalTracker`, `aggDualGrad`,
  `rmsConsensusDispersion`, `consensusError`, `gradConsensusError`, `consensusRate`:
  network averages, aggregated dual gradients, RMS consensus Lyapunov functions, and spectral
  consensus contraction rate.
- `Papers.arxiv_1806_00877.IsBoundedSampleDelay`: bounded sample-visit delay assumption.
- `Papers.arxiv_1806_00877.avgPrimalTracker_eq_double_avg`: double-averaging primal gradient
  tracking identity (Lemma 1).

## Source correspondence

- `algorithm_betterProof.tex` (Section 3): Algorithm 1, Eq. (12),
  Eq. (13), Eq. (14), Eq. (15) (`visitCounter`, `pdPrimal`,
  `pdDual`, `pdPrimalTracker`, `pdDualTracker`), Lemma 1, Eq. (16)
  (`avgPrimalTracker_eq_double_avg`), Assumption A1 (`IsBoundedSampleDelay`).
- `append_betterProof_typo.tex`: Eq. (A.3), Eq. (A.4) (`avgPrimalTracker`,
  `aggDualGrad`), Eq. (A.10) (`consensusError`, `gradConsensusError`).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4`.
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. `PD-DistIAG` Counters, Iterates & Gradient Surrogates -/

/-- Sample last-visit counter `τ_p^t` initialized by `τ_p^0 = 0` and updated for `t ≥ 1` by
`τ_{p_t}^t = t` and `τ_p^t = τ_p^{t-1}` for `p ≠ p_t`. -/
def visitCounter {M : ℕ} (pSeq : ℕ → Fin M) : ℕ → Fin M → ℕ
  | 0, _ => 0
  | t + 1, p => if p = pSeq (t + 1) then t + 1 else visitCounter pSeq t p

@[simp, grind =]
theorem visitCounter_zero {M : ℕ} (pSeq : ℕ → Fin M) (p : Fin M) :
    visitCounter pSeq 0 p = 0 := by rfl

@[simp, grind =]
theorem visitCounter_succ {M : ℕ} (pSeq : ℕ → Fin M) (t : ℕ) (p : Fin M) :
    visitCounter pSeq (t + 1) p =
      if p = pSeq (t + 1) then t + 1 else visitCounter pSeq t p := by rfl

/-- At every iteration `t`, the last-visit counter satisfies `τ_p^t ≤ t`. -/
theorem visitCounter_le {M : ℕ} (pSeq : ℕ → Fin M) (t : ℕ) (p : Fin M) :
    visitCounter pSeq t p ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [visitCounter_succ]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

/-- Bundled memory state of `PD-DistIAG` at step `k : ℕ`, holding `(θ^{k+1}, w^{k+1})`,
gradient surrogates `(s^k, d^k)`, and the stored per-sample gradient tables at step `k`. -/
@[ext]
structure PDDistIAGState (N M d : ℕ) where
  /-- Local primal parameters `θ_i^{k+1}` at iteration `k + 1`. -/
  primal : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Local dual parameters `w_i^{k+1}` at iteration `k + 1`. -/
  dual : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Primal gradient trackers `s_i^k` after `k` updates (`s_i^0 = 0`). -/
  primalTracker : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Dual gradient trackers `d_i^k` after `k` updates (`d_i^0 = 0`). -/
  dualTracker : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Stored per-sample primal gradients at step `k` (initialized to `0` at `k = 0`). -/
  primalTable : Fin N → Fin M → EuclideanSpace ℝ (Fin d)
  /-- Stored per-sample dual gradients at step `k` (initialized to `0` at `k = 0`). -/
  dualTable : Fin N → Fin M → EuclideanSpace ℝ (Fin d)

/-- Primitive-recursive execution of `PD-DistIAG` starting at `k = 0` with `(θ^1, w^1)` and
zero-initialized trackers and gradient tables. -/
noncomputable def pdDistIAGRun {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → PDDistIAGState N M d
  | 0 =>
    { primal := θInit
      dual := wInit
      primalTracker := 0
      dualTracker := 0
      primalTable := 0
      dualTable := 0 }
  | k + 1 =>
    let prev := pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit k
    let pt := pSeq (k + 1)
    let newPrimalGrad : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ localPrimalGrad (Ap pt) ρ (prev.primal i) (prev.dual i)
    let newDualGrad : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ localDualGrad (Ap pt) (Cp pt) (bpi pt i) (prev.primal i) (prev.dual i)
    let sNext : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
      (∑ j : Fin N, W i j • prev.primalTracker j) +
        (M : ℝ)⁻¹ • (newPrimalGrad i - prev.primalTable i pt)
    let dNext : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
      prev.dualTracker i + (M : ℝ)⁻¹ • (newDualGrad i - prev.dualTable i pt)
    { primal := fun i ↦ (∑ j : Fin N, W i j • prev.primal j) - γ₁ • sNext i
      dual := fun i ↦ prev.dual i + γ₂ • dNext i
      primalTracker := sNext
      dualTracker := dNext
      primalTable := fun i p ↦ if p = pt then newPrimalGrad i else prev.primalTable i p
      dualTable := fun i p ↦ if p = pt then newDualGrad i else prev.dualTable i p }

/-- Local primal iterate `θ_i^t` of `PD-DistIAG` for `t ≥ 1` (with `θ_i^0 = 0` at `t = 0`). -/
noncomputable def pdPrimal {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 => (pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit k).primal

/-- Local dual iterate `w_i^t` of `PD-DistIAG` for `t ≥ 1` (with `w_i^0 = 0` at `t = 0`). -/
noncomputable def pdDual {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 => (pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit k).dual

/-- Primal gradient surrogate `s_i^t` of `PD-DistIAG` (`s_i^0 = 0`). -/
noncomputable def pdPrimalTracker {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  (pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t).primalTracker

/-- Dual gradient surrogate `d_i^t` of `PD-DistIAG` (`d_i^0 = 0`). -/
noncomputable def pdDualTracker {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  (pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t).dualTracker

/-- Evaluated primal sample gradient with zero-initialization convention at `τ = 0`. -/
noncomputable def evalPrimalSampleGrad {N M d : ℕ}
    (Ap : Fin M → Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (τ : ℕ) (i : Fin N) (p : Fin M) : EuclideanSpace ℝ (Fin d) :=
  if τ = 0 then 0 else localPrimalGrad (Ap p) ρ (θSeq τ i) (wSeq τ i)

theorem evalPrimalSampleGrad_def {N M d : ℕ}
    (Ap : Fin M → Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (τ : ℕ) (i : Fin N) (p : Fin M) :
    evalPrimalSampleGrad Ap ρ θSeq wSeq τ i p =
      if τ = 0 then 0 else localPrimalGrad (Ap p) ρ (θSeq τ i) (wSeq τ i) := by rfl

@[simp, grind =]
theorem evalPrimalSampleGrad_zero {N M d : ℕ}
    (Ap : Fin M → Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (p : Fin M) :
    evalPrimalSampleGrad Ap ρ θSeq wSeq 0 i p = 0 := by rfl

@[simp, grind =]
theorem evalPrimalSampleGrad_succ {N M d : ℕ}
    (Ap : Fin M → Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin N) (p : Fin M) :
    evalPrimalSampleGrad Ap ρ θSeq wSeq (k + 1) i p =
      localPrimalGrad (Ap p) ρ (θSeq (k + 1) i) (wSeq (k + 1) i) := by rfl

/-- Evaluated dual sample gradient with zero-initialization convention at `τ = 0`. -/
noncomputable def evalDualSampleGrad {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (τ : ℕ) (i : Fin N) (p : Fin M) : EuclideanSpace ℝ (Fin d) :=
  if τ = 0 then 0 else localDualGrad (Ap p) (Cp p) (bpi p i) (θSeq τ i) (wSeq τ i)

theorem evalDualSampleGrad_def {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (τ : ℕ) (i : Fin N) (p : Fin M) :
    evalDualSampleGrad Ap Cp bpi θSeq wSeq τ i p =
      if τ = 0 then 0 else localDualGrad (Ap p) (Cp p) (bpi p i) (θSeq τ i) (wSeq τ i) := by rfl

@[simp, grind =]
theorem evalDualSampleGrad_zero {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (p : Fin M) :
    evalDualSampleGrad Ap Cp bpi θSeq wSeq 0 i p = 0 := by rfl

@[simp, grind =]
theorem evalDualSampleGrad_succ {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (θSeq wSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin N) (p : Fin M) :
    evalDualSampleGrad Ap Cp bpi θSeq wSeq (k + 1) i p =
      localDualGrad (Ap p) (Cp p) (bpi p i) (θSeq (k + 1) i) (wSeq (k + 1) i) := by rfl

private lemma pdDistIAGRun_tables_eq_visitCounter {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∀ i p, (pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit k).primalTable i p =
      evalPrimalSampleGrad Ap ρ
        (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
        (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
        (visitCounter pSeq k p) i p) ∧
    (∀ i p, (pdDistIAGRun W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit k).dualTable i p =
      evalDualSampleGrad Ap Cp bpi
        (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
        (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
        (visitCounter pSeq k p) i p) := by
  induction k with
  | zero => simp [pdDistIAGRun, visitCounter, evalPrimalSampleGrad, evalDualSampleGrad]
  | succ k ih =>
    refine ⟨fun i p ↦ ?_, fun i p ↦ ?_⟩
    · simp only [pdDistIAGRun, visitCounter_succ]
      split_ifs with hp
      · subst hp; rfl
      · exact ih.1 i p
    · simp only [pdDistIAGRun, visitCounter_succ]
      split_ifs with hp
      · subst hp; rfl
      · exact ih.2 i p

@[simp, grind =]
theorem pdPrimal_zero {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit 0 i = 0 := by rfl

@[simp, grind =]
theorem pdDual_zero {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit 0 i = 0 := by rfl

@[simp, grind =]
theorem pdPrimal_one {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit 1 i = θInit i := by rfl

@[simp, grind =]
theorem pdDual_one {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit 1 i = wInit i := by rfl

@[simp, grind =]
theorem pdPrimalTracker_zero {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit 0 i = 0 := by rfl

@[simp, grind =]
theorem pdDualTracker_zero {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdDualTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit 0 i = 0 := by rfl

/-- Exact `PD-DistIAG` primal gradient tracker recursion (`eq:s_upd`) for iteration `t + 1 ≥ 1`. -/
theorem pdPrimalTracker_succ {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let sSeq := pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let pt := pSeq (t + 1)
    sSeq (t + 1) i = (∑ j : Fin N, W i j • sSeq t j) +
      (M : ℝ)⁻¹ • (evalPrimalSampleGrad Ap ρ θSeq wSeq (t + 1) i pt -
        evalPrimalSampleGrad Ap ρ θSeq wSeq (visitCounter pSeq t pt) i pt) := by
  have htab := (pdDistIAGRun_tables_eq_visitCounter W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t).1
  simp only [pdPrimalTracker, pdDistIAGRun, htab, evalPrimalSampleGrad_succ, pdPrimal, pdDual]

/-- Exact `PD-DistIAG` dual gradient tracker recursion (`eq:d_upd`) for iteration `t + 1 ≥ 1`. -/
theorem pdDualTracker_succ {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let dSeq := pdDualTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let pt := pSeq (t + 1)
    dSeq (t + 1) i = dSeq t i +
      (M : ℝ)⁻¹ • (evalDualSampleGrad Ap Cp bpi θSeq wSeq (t + 1) i pt -
        evalDualSampleGrad Ap Cp bpi θSeq wSeq (visitCounter pSeq t pt) i pt) := by
  have htab := (pdDistIAGRun_tables_eq_visitCounter W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t).2
  simp only [pdDualTracker, pdDistIAGRun, htab, evalDualSampleGrad_succ, pdPrimal, pdDual]

/-- Exact `PD-DistIAG` primal parameter update (`eq:pd_alg`) from `t + 1` to `t + 2`. -/
@[simp, grind =]
theorem pdPrimal_succ_succ {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 2) i =
      (∑ j : Fin N, W i j • pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) j) -
        γ₁ • pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) i := by rfl

/-- Exact `PD-DistIAG` dual parameter update (`eq:pd_alg`) from `t + 1` to `t + 2`. -/
@[simp, grind =]
theorem pdDual_succ_succ {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 2) i =
      pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) i +
        γ₂ • pdDualTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) i := by rfl

/-! ### 2. Network Averages, Consensus Dispersion & Sample-Delay Condition -/

/-- Network average `N⁻¹ • ∑ i, x i` of an `N`-agent family of vectors. -/
noncomputable def networkAvg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, x i

theorem networkAvg_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    networkAvg x = (N : ℝ)⁻¹ • ∑ i : Fin N, x i := by rfl

/-- Network-averaged primal iterate `θ̄(t) = N⁻¹ • ∑ i, θ_i^t`. -/
noncomputable def avgPrimalParam {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  networkAvg (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t)

theorem avgPrimalParam_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    avgPrimalParam W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t =
      (N : ℝ)⁻¹ • ∑ i : Fin N, pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i := by rfl

/-- Network-averaged primal gradient tracker `g_θ(t) = N⁻¹ • ∑ i, s_i^t`. -/
noncomputable def avgPrimalTracker {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  networkAvg (pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t)

theorem avgPrimalTracker_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    avgPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t =
      (N : ℝ)⁻¹ • ∑ i : Fin N, pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i := by rfl

/-- Sample-aggregated dual gradient
`g_{w_i}(t) = M⁻¹ • ∑ p, (A_p θ_i^{τ_p^t} - C_p w_i^{τ_p^t} - b_{p,i})`. -/
noncomputable def aggDualGrad {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
  let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
  (M : ℝ)⁻¹ • ∑ p : Fin M,
    localDualGrad (Ap p) (Cp p) (bpi p i)
      (θSeq (visitCounter pSeq t p) i) (wSeq (visitCounter pSeq t p) i)

theorem aggDualGrad_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    aggDualGrad W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i =
      (M : ℝ)⁻¹ • ∑ p : Fin M,
        localDualGrad (Ap p) (Cp p) (bpi p i)
          (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (visitCounter pSeq t p) i)
          (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (visitCounter pSeq t p) i) := by rfl

/-- Normalized RMS dispersion `N⁻¹ * √(∑ i, ‖x_i - x̄‖^2)` across `N` agents, used for both
primal consensus error `E_c(t)` and gradient tracker consensus error `E_g(t)`. -/
noncomputable def rmsConsensusDispersion {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖x i - networkAvg x‖ ^ 2)

theorem rmsConsensusDispersion_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    rmsConsensusDispersion x =
      (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖x i - networkAvg x‖ ^ 2) := by rfl

/-- Primal consensus Lyapunov error `E_c(t) = N⁻¹ * √(∑ i, ‖θ_i^t - θ̄(t)‖^2)`. -/
noncomputable def consensusError {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  rmsConsensusDispersion (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t)

theorem consensusError_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t =
      rmsConsensusDispersion (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t) := by rfl

/-- Gradient-tracker consensus Lyapunov error `E_g(t) = N⁻¹ * √(∑ i, ‖s_i^t - g_θ(t)‖^2)`. -/
noncomputable def gradConsensusError {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  rmsConsensusDispersion (pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t)

theorem gradConsensusError_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gradConsensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t =
      rmsConsensusDispersion (pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t) := by rfl

/-- Network consensus contraction factor `λ = ‖W - N⁻¹ 11^T‖₂` in spectral (`ℓ²` operator) norm. -/
noncomputable def consensusRate {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ‖W - Matrix.completeConsensus (Fin N)‖

theorem consensusRate_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    consensusRate W = ‖W - Matrix.completeConsensus (Fin N)‖ := by rfl

/-- Bounded sample-selection delay condition: every sample `p` satisfies `|t - τ_p^t| ≤ M` for
all iterations `t ≥ 1`. -/
def IsBoundedSampleDelay {M : ℕ} (pSeq : ℕ → Fin M) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ p : Fin M, |(t : ℤ) - (visitCounter pSeq t p : ℤ)| ≤ (M : ℤ)

theorem isBoundedSampleDelay_def {M : ℕ} (pSeq : ℕ → Fin M) :
    IsBoundedSampleDelay pSeq ↔
      ∀ t : ℕ, 1 ≤ t → ∀ p : Fin M, |(t : ℤ) - (visitCounter pSeq t p : ℤ)| ≤ (M : ℤ) := by
  exact Iff.rfl

@[simp, grind =]
theorem isBoundedSampleDelay_iff {M : ℕ} (pSeq : ℕ → Fin M) :
    IsBoundedSampleDelay pSeq ↔
      ∀ t : ℕ, 1 ≤ t → ∀ p : Fin M, |(t : ℤ) - (visitCounter pSeq t p : ℤ)| ≤ (M : ℤ) := by
  exact Iff.rfl

/-! ### 3. Double-Averaging Gradient Tracking Identity -/

private lemma sum_weighted_eq_sum_of_colStochastic {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ∑ j : Fin N, W i j • x j = ∑ j : Fin N, x j := by
  have hcol : (1 : Fin N → ℝ) ᵥ* W = 1 := (mem_doublyStochastic.mp hW).2.2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  have hj : ∑ i : Fin N, W i j = 1 := by
    simpa [vecMul, dotProduct] using congrFun hcol j
  rw [hj, one_smul]

/-- **Double-averaging primal gradient tracking**: when `W` is doubly stochastic, for every
iteration `t ≥ 0` (in particular all `t ≥ 1`), the network-averaged primal gradient surrogate
`g_θ(t)` equals `(N * M)⁻¹ • ∑ i, ∑ p, ∇_θ J_{i,p}(θ_i^{τ_p^t}, w_i^{τ_p^t})`, the double
average of local past sample gradients. -/
theorem avgPrimalTracker_eq_double_avg {N M d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    avgPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t =
      ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M,
        evalPrimalSampleGrad Ap ρ θSeq wSeq (visitCounter pSeq t p) i p := by
  dsimp only
  induction t with
  | zero =>
    simp [avgPrimalTracker_def]
  | succ t ih =>
    rw [avgPrimalTracker_def]
    have hstep : ∑ i : Fin N, pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) i =
        (∑ i : Fin N, pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i) +
        (M : ℝ)⁻¹ • ∑ i : Fin N,
          (evalPrimalSampleGrad Ap ρ
              (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
              (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
              (t + 1) i (pSeq (t + 1)) -
            evalPrimalSampleGrad Ap ρ
              (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
              (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
              (visitCounter pSeq t (pSeq (t + 1))) i (pSeq (t + 1))) := by
      simp_rw [pdPrimalTracker_succ]
      rw [Finset.sum_add_distrib, sum_weighted_eq_sum_of_colStochastic hW, Finset.smul_sum]
    rw [hstep, smul_add, ← avgPrimalTracker_def, ih, smul_smul, ← mul_inv, ← smul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit (f : Fin M → EuclideanSpace ℝ (Fin d)) :
        ∑ p : Fin M, f p = (∑ p ∈ Finset.univ.erase (pSeq (t + 1)), f p) + f (pSeq (t + 1)) := by
      rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    rw [hsplit, hsplit fun p ↦ evalPrimalSampleGrad Ap ρ _ _ (visitCounter pSeq (t + 1) p) i p]
    have herase :
        ∑ p ∈ Finset.univ.erase (pSeq (t + 1)),
          evalPrimalSampleGrad Ap ρ
            (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (visitCounter pSeq (t + 1) p) i p =
        ∑ p ∈ Finset.univ.erase (pSeq (t + 1)),
          evalPrimalSampleGrad Ap ρ
            (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (visitCounter pSeq t p) i p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ pSeq (t + 1) := (Finset.mem_erase.mp hp).1
      simp [visitCounter_succ, hne]
    rw [herase]
    simp only [visitCounter_succ, ↓reduceIte]
    abel

/-- Because `θ_i^0 = 0` and `w_i^0 = 0`, `evalPrimalSampleGrad` on `PD-DistIAG` iterates agrees
everywhere with `localPrimalGrad (Ap p) ρ (θ_i^τ) (w_i^τ)`. -/
@[simp]
theorem evalPrimalSampleGrad_pdIter_eq {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (τ : ℕ) (i : Fin N) (p : Fin M) :
    evalPrimalSampleGrad Ap ρ
      (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
      (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit) τ i p =
    localPrimalGrad (Ap p) ρ
      (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit τ i)
      (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit τ i) := by
  cases τ <;> simp [localPrimalGrad_apply]

/-- Unfolded `(A.3)` form of `avgPrimalTracker_eq_double_avg`:
`g_θ(t) = (N * M)⁻¹ • ∑ i, ∑ p, (ρ θ_i^{τ_p^t} + A_p^T w_i^{τ_p^t})`. -/
theorem avgPrimalTracker_eq_sum_localPrimalGrad {N M d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    avgPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t =
      ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M,
        localPrimalGrad (Ap p) ρ (θSeq (visitCounter pSeq t p) i)
          (wSeq (visitCounter pSeq t p) i) := by
  simpa using avgPrimalTracker_eq_double_avg hW Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t

/-- Dual tracker sample-averaging identity: for every agent `i` and iteration `t`,
`d_i^t = M⁻¹ • ∑ p, evalDualSampleGrad (τ_p^t)`. -/
theorem pdDualTracker_eq_sample_avg {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    pdDualTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i =
      (M : ℝ)⁻¹ • ∑ p : Fin M,
        evalDualSampleGrad Ap Cp bpi θSeq wSeq (visitCounter pSeq t p) i p := by
  dsimp only
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pdDualTracker_succ, ih, ← smul_add]
    congr 1
    have hsplit (f : Fin M → EuclideanSpace ℝ (Fin d)) :
        ∑ p : Fin M, f p = (∑ p ∈ Finset.univ.erase (pSeq (t + 1)), f p) + f (pSeq (t + 1)) := by
      rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    rw [hsplit, hsplit fun p ↦ evalDualSampleGrad Ap Cp bpi _ _ (visitCounter pSeq (t + 1) p) i p]
    have herase :
        ∑ p ∈ Finset.univ.erase (pSeq (t + 1)),
          evalDualSampleGrad Ap Cp bpi
            (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (visitCounter pSeq (t + 1) p) i p =
        ∑ p ∈ Finset.univ.erase (pSeq (t + 1)),
          evalDualSampleGrad Ap Cp bpi
            (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit)
            (visitCounter pSeq t p) i p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ pSeq (t + 1) := (Finset.mem_erase.mp hp).1
      simp [visitCounter_succ, hne]
    rw [herase]
    simp only [visitCounter_succ, ↓reduceIte]
    abel

/-- Under `IsBoundedSampleDelay pSeq`, for every `t ≥ M + 1` and sample `p`, `1 ≤ τ_p^t` and
`t - M ≤ τ_p^t`. -/
theorem le_visitCounter_of_isBoundedSampleDelay {M : ℕ} {pSeq : ℕ → Fin M}
    (hbd : IsBoundedSampleDelay pSeq) {t : ℕ} (ht : M + 1 ≤ t) (p : Fin M) :
    t - M ≤ visitCounter pSeq t p ∧ 1 ≤ visitCounter pSeq t p := by
  have h1 : 1 ≤ t := by omega
  have habs := hbd t h1 p
  have hle : (t : ℤ) - (visitCounter pSeq t p : ℤ) ≤ (M : ℤ) := (abs_le.mp habs).2
  omega

/-- Under `IsBoundedSampleDelay pSeq`, for every `t ≥ M + 1`, the dual gradient surrogate `d_i^t`
equals `aggDualGrad ... t i` (`g_{w_i}(t)` in `(A.4)`). -/
theorem pdDualTracker_eq_aggDualGrad_of_ge {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : M + 1 ≤ t) (i : Fin N) :
    pdDualTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i =
      aggDualGrad W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i := by
  rw [pdDualTracker_eq_sample_avg, aggDualGrad_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨_, hpos⟩ := le_visitCounter_of_isBoundedSampleDelay hbd ht p
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : visitCounter pSeq t p ≠ 0)
  rw [hk, evalDualSampleGrad_succ]

/-- Network-averaged primal parameter update `θ̄(t + 1) = θ̄(t) - γ₁ g_θ(t)` for all `t ≥ 1`
when `W` is doubly stochastic. -/
theorem avgPrimalParam_succ {N M d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    avgPrimalParam W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) =
      avgPrimalParam W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t -
        γ₁ • avgPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [avgPrimalParam_def, avgPrimalTracker_def, pdPrimal_succ_succ, Finset.sum_sub_distrib,
    sum_weighted_eq_sum_of_colStochastic hW, ← Finset.smul_sum, smul_sub, smul_comm (N : ℝ)⁻¹ γ₁]

end Papers.arxiv_1806_00877

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.SelectionAndFiltration

import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Boundary Zero-Free Transfer and Sequential $(S)_+$ Compactness for Finite-Rank Degree

Analytic transfer results for Section 2 of Mohammad Niksirat (`arXiv:1805.07335v2`):

1. **Boundedness and embedding predicates**: `IsBoundedMap` (boundedness on bounded sets),
   `IsBoundedBelowCLM` (closed-range linear topological embeddings), `IsHilbertEpsSelection`
   ($\varepsilon$-graph approximations in the induced Hilbert norm on `F.subspace n`), and
   `regApproxMap` ($\tilde{T}_{n, \varepsilon_n} = T_{n, \varepsilon_n} + \varepsilon J_n$).
2. **Gap stability under duality regularization** (`exists_pos_notMem_closure_perturbDuality`):
   if $D \subseteq Y$ is bounded and $0 \notin \mathrm{cl}\, T(\partial D)$, then for sufficiently
   small $\varepsilon > 0$ we have $0 \notin \mathrm{cl}\, T^s(\partial D)$ for all
   $s \in [0, \varepsilon]$.
3. **Sequential weak/$(S)_+$ limit engine**
   (`exists_zero_mem_closure_of_tendsto_regApproxMap_inner_le_zero`): extracts a strong accumulation
   point $z \in \overline{D}$ and $0 \in \mathrm{cl}\, T^\varepsilon(z)$ from any sequence of
   convex combinations of finite-rank approximations satisfying the asymptotic $(S)_+$ inner-product
   bound, yielding:
   - boundary zero-free transfer and selection homotopy invariance
     (`exists_threshold_regApproxMap_frontier_ne_zero`);
   - zero-freeness of the dimensional reduction homotopy
     (`exists_threshold_orthHomotopy_frontier_ne_zero`);
   - strong convergence of finite-rank zeros to a true solution $y \in D$ with $0 \in T(y)$
     (`exists_mem_zero_mem_of_forall_pos_exists_perturbDuality`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 2
(lines 193–309 and 383–457): Equation (2.1), Lemma 2.1 (boundary zero-free transfer, lines
204–289), Proposition 2.2 (regularization gap, lines 291–309), Equation (2.8) (homotopy
non-vanishing, lines 383–423), and Theorem 2.5 (solvability, lines 428–457).

## Formalization notes

- In `main.tex` (line 193 and Lemma 2.1, lines 204–210), the $\varepsilon_n$-selection bound must
  hold in the induced Hilbert norm on $Y_n$ (`IsHilbertEpsSelection`) with filtration-calibrated
  tolerance $\varepsilon_n \cdot \text{`filtrationScale`}\ F\ n \to 0$, the operator
  $T : Y \to 2^{X^*}$ must be locally bounded (`IsLocallyBoundedMap T`, which holds automatically
  when $Y = X$), and $i : Y \to X$ must be bounded below (`IsBoundedBelowCLM i`, i.e., a
  closed-range linear topological embedding, without requiring dense range) so that
  $i(z_n) \to i(z)$ implies $z_n \to z \in \partial D$.
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u v

/-! ### Boundedness, embeddings, Hilbert-norm $\varepsilon$-selections, and $\tilde{T}$ -/

section Predicates

/-- A multivalued map `T : Y → Set Z` is bounded on bounded sets if `setImage T B` is bounded
whenever `B ⊆ Y` is bounded. -/
def IsBoundedMap {Y Z : Type*} [Bornology Y] [Bornology Z] (T : Y → Set Z) : Prop :=
  ∀ B : Set Y, Bornology.IsBounded B → Bornology.IsBounded (setImage T B)

theorem isBoundedMap_def {Y Z : Type*} [Bornology Y] [Bornology Z] (T : Y → Set Z) :
    IsBoundedMap T = ∀ B : Set Y, Bornology.IsBounded B → Bornology.IsBounded (setImage T B) := by
  unfold IsBoundedMap; rfl

@[simp, grind =] theorem isBoundedMap_iff {Y Z : Type*} [Bornology Y] [Bornology Z]
    {T : Y → Set Z} :
    IsBoundedMap T ↔ ∀ B : Set Y, Bornology.IsBounded B → Bornology.IsBounded (setImage T B) :=
  Iff.rfl

/-- Boundedness on bounded sets implies local boundedness on any seminormed space. -/
theorem IsBoundedMap.isLocallyBoundedMap {Y Z : Type*} [SeminormedAddCommGroup Y] [Bornology Z]
    {T : Y → Set Z} (hT : IsBoundedMap T) : IsLocallyBoundedMap T := fun y ↦
  ⟨Metric.ball y 1, Metric.ball_mem_nhds y zero_lt_one, hT _ Metric.isBounded_ball⟩

/-- Uniform norm bound on `setImage T B` for a bounded set `B` under `IsBoundedMap T`. -/
theorem IsBoundedMap.exists_norm_le {Y Z : Type*} [Bornology Y] [SeminormedAddCommGroup Z]
    {T : Y → Set Z} (hT : IsBoundedMap T) {B : Set Y} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B, ∀ z ∈ T y, ‖z‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hT B hB)
  exact ⟨max C 0, le_max_right C 0, fun y hy z hz ↦
    (hC z (mem_setImage_iff.mpr ⟨y, hy, hz⟩)).trans (le_max_left C 0)⟩

/-- `shiftDual T f` preserves `IsBoundedMap`. -/
theorem IsBoundedMap.shiftDual {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Bornology Y] {T : Y → Set (StrongDual ℝ X)} (hT : IsBoundedMap T) (f : StrongDual ℝ X) :
    IsBoundedMap (shiftDual T f) := by
  intro B hB
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_le hB
  refine isBounded_iff_forall_norm_le.mpr ⟨C + ‖f‖, fun g hg ↦ ?_⟩
  obtain ⟨y, hy, xstar, hxstar, rfl⟩ := mem_setImage_iff.mp hg
  exact (norm_sub_le xstar f).trans (add_le_add (hC y hy xstar hxstar) le_rfl)

/-- `perturbDuality i T ε` preserves `IsBoundedMap` on any normed domain `Y`. -/
theorem IsBoundedMap.perturbDuality {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)} (hT : IsBoundedMap T) (ε : ℝ) :
    IsBoundedMap (perturbDuality i T ε) := by
  intro B hB
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_le hB
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hB
  let R₀ := max R 0
  refine isBounded_iff_forall_norm_le.mpr
    ⟨C + |ε| * (‖i‖ * R₀), fun g hg ↦ ?_⟩
  obtain ⟨y, hy, xstar, hxstar, rfl⟩ := mem_setImage_iff.mp hg
  have hyR : ‖y‖ ≤ R₀ := by
    have h1 : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    exact h1.trans (le_max_left R 0)
  calc
    ‖xstar + ε • NormedSpace.dualityMap ℝ (i y)‖ ≤
        ‖xstar‖ + ‖ε • NormedSpace.dualityMap ℝ (i y)‖ := norm_add_le _ _
    _ = ‖xstar‖ + |ε| * ‖i y‖ := by
      rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_dualityMap]
    _ ≤ C + |ε| * (‖i‖ * R₀) :=
      add_le_add (hC y hy xstar hxstar)
        (mul_le_mul_of_nonneg_left ((i.le_opNorm y).trans
          (mul_le_mul_of_nonneg_left hyR (norm_nonneg i))) (abs_nonneg ε))

/-- `shiftDual T f` preserves `IsLocallyBoundedMap`. -/
theorem IsLocallyBoundedMap.shiftDual {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] {T : Y → Set (StrongDual ℝ X)} (hT : IsLocallyBoundedMap T)
    (f : StrongDual ℝ X) : IsLocallyBoundedMap (shiftDual T f) := by
  intro y
  obtain ⟨U, hU, hUbdd⟩ := hT y
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hUbdd
  refine ⟨U, hU, isBounded_iff_forall_norm_le.mpr ⟨max C 0 + ‖f‖, fun g hg ↦ ?_⟩⟩
  obtain ⟨u, hu, xstar, hxstar, rfl⟩ := mem_setImage_iff.mp hg
  exact (norm_sub_le xstar f).trans
    (add_le_add ((hC xstar (mem_setImage_iff.mpr ⟨u, hu, hxstar⟩)).trans (le_max_left C 0)) le_rfl)

/-- `perturbDuality i T ε` preserves `IsLocallyBoundedMap` on any normed domain `Y`. -/
theorem IsLocallyBoundedMap.perturbDuality {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)} (hT : IsLocallyBoundedMap T) (ε : ℝ) :
    IsLocallyBoundedMap (perturbDuality i T ε) := by
  intro y
  obtain ⟨U, hU, hUbdd⟩ := hT y
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hUbdd
  refine ⟨U ∩ Metric.ball y 1, Filter.inter_mem hU (Metric.ball_mem_nhds y zero_lt_one),
    isBounded_iff_forall_norm_le.mpr ⟨max C 0 + |ε| * (‖i‖ * (‖y‖ + 1)), fun g hg ↦ ?_⟩⟩
  obtain ⟨u, ⟨huU, huB⟩, xstar, hxstar, rfl⟩ := mem_setImage_iff.mp hg
  have hu_norm : ‖u‖ ≤ ‖y‖ + 1 := by
    have hd : ‖u - y‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp huB
    calc
      ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by simpa using norm_add_le (u - y) y
      _ ≤ ‖y‖ + 1 := by linarith
  calc
    ‖xstar + ε • NormedSpace.dualityMap ℝ (i u)‖ ≤
        ‖xstar‖ + ‖ε • NormedSpace.dualityMap ℝ (i u)‖ := norm_add_le _ _
    _ = ‖xstar‖ + |ε| * ‖i u‖ := by
      rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_dualityMap]
    _ ≤ max C 0 + |ε| * (‖i‖ * (‖y‖ + 1)) :=
      add_le_add ((hC xstar (mem_setImage_iff.mpr ⟨u, huU, hxstar⟩)).trans (le_max_left C 0))
        (mul_le_mul_of_nonneg_left ((i.le_opNorm u).trans
          (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg i))) (abs_nonneg ε))

/-- Global norm bound on any sequence `xstar k ∈ T (u k)` along a convergent sequence `u k → z₀`
under `IsLocallyBoundedMap T`. -/
theorem exists_forall_norm_le_of_isLocallyBoundedMap_tendsto
    {Y Z : Type*} [TopologicalSpace Y] [SeminormedAddCommGroup Z]
    {T : Y → Set Z} (hbdd : IsLocallyBoundedMap T)
    {u : ℕ → Y} {z₀ : Y} (hu : Tendsto u atTop (𝓝 z₀))
    {xstar : ℕ → Z} (hxstar : ∀ k, xstar k ∈ T (u k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖xstar k‖ ≤ C := by
  obtain ⟨C₀, hC₀_nn, hC₀_ev⟩ := hbdd.exists_norm_le_of_tendsto hu
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC₀_ev
  let S := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun j ↦ ‖xstar j‖)
  refine ⟨max C₀ S, hC₀_nn.trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact (Finset.le_sup' (fun j ↦ ‖xstar j‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  · exact (hN _ (by omega) (xstar k) (hxstar k)).trans (le_max_left _ _)

/-- Vanishing on `Set.range i` suffices for `0 ∈ perturbDuality i T ε z₀` whenever
`xstar₀ ∈ T z₀` and `T` is maximal monotone along `i` (no `DenseRange i` required). -/
theorem zero_mem_perturbDuality_of_forall_eval_eq_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    {z₀ : Y} {xstar₀ : StrongDual ℝ X} (hxstar₀ : xstar₀ ∈ T z₀) {ε : ℝ}
    (hzero : ∀ v : Y, (xstar₀ + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v) = 0) :
    (0 : StrongDual ℝ X) ∈ perturbDuality i T ε z₀ := by
  rw [mem_perturbDuality_iff, zero_sub]
  refine (isMaximalMonotoneAlong_iff.mp hT).1.2 fun {y xstar} hxstar ↦ ?_
  have hev := hzero (y - z₀)
  simp only [add_apply] at hev
  have hmono := hT.isMonotoneAlong hxstar hxstar₀
  simp only [sub_apply, neg_apply] at hmono ⊢
  linarith

/-- Eventual monotonicity lower bound along perturbed selections `xstar k ∈ T (u k)` where
`z k ⇀ z₀` weakly, `u k - z k → 0` in norm, and `w k → z₀` in norm (using Rockafellar's pullback
local boundedness without requiring `IsBoundedMap T`). -/
theorem tendsto_monotone_approx_shift_lower_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    {z u w : ℕ → Y} {z₀ : Y}
    (hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (z k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)))
    (hu_diff : Tendsto (fun k ↦ u k - z k) atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 z₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ k, xstar k ∈ T (u k)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, -δ < xstar k (i (z k - w k)) := by
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (u k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    have h1 : Tendsto (fun k ↦ g (u k - z k)) atTop (𝓝 0) := by
      have hg0 : g 0 = 0 := map_zero g
      exact hg0 ▸ (g.continuous.tendsto 0).comp hu_diff
    have h2 : Tendsto (fun k ↦ g (z k)) atTop (𝓝 (g z₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak g
    simpa only [zero_add, map_sub, sub_add_cancel] using h1.add h2
  let ζ : ℕ → Y := fun k ↦ w k + (u k - z k)
  have hζ : Tendsto ζ atTop (𝓝 z₀) := by simpa [ζ] using hw.add hu_diff
  intro δ hδ
  filter_upwards [tendsto_monotone_approx_lower_bound hT.isMonotoneAlong
    (isMaximalMonotoneAlong_iff.mp hT).2 hu_weak hxstar hζ δ hδ] with k hk
  have hvec : u k - ζ k = z k - w k := by dsimp [ζ]; abel
  rwa [hvec] at hk

/-- A continuous linear map `i : Y →L[ℝ] X` is bounded below if `c * ‖y‖ ≤ ‖i y‖` for some `c > 0`.
-/
def IsBoundedBelowCLM {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (i : Y →L[ℝ] X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ y : Y, c * ‖y‖ ≤ ‖i y‖

theorem isBoundedBelowCLM_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (i : Y →L[ℝ] X) :
    IsBoundedBelowCLM i = ∃ c : ℝ, 0 < c ∧ ∀ y : Y, c * ‖y‖ ≤ ‖i y‖ := by
  unfold IsBoundedBelowCLM; rfl

@[simp, grind =] theorem isBoundedBelowCLM_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {i : Y →L[ℝ] X} :
    IsBoundedBelowCLM i ↔ ∃ c : ℝ, 0 < c ∧ ∀ y : Y, c * ‖y‖ ≤ ‖i y‖ := by
  unfold IsBoundedBelowCLM; exact Iff.rfl

/-- The identity operator on `X` is bounded below with constant `1`. -/
theorem isBoundedBelowCLM_id (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    IsBoundedBelowCLM (ContinuousLinearMap.id ℝ X) :=
  ⟨1, zero_lt_one, fun y ↦ by simp⟩

/-- A bounded-below continuous linear map reflects norm convergence. -/
theorem IsBoundedBelowCLM.tendsto_of_tendsto_map {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {i : Y →L[ℝ] X}
    (hi : IsBoundedBelowCLM i) {u : ℕ → Y} {y : Y}
    (hu : Tendsto (fun n ↦ i (u n)) atTop (𝓝 (i y))) : Tendsto u atTop (𝓝 y) := by
  obtain ⟨c, hc, hbound⟩ := hi
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (c * ε) (mul_pos hc hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN' := hN n hn
  rw [dist_eq_norm] at hN' ⊢
  have h1 : c * ‖u n - y‖ ≤ ‖i (u n) - i y‖ := by
    rw [← map_sub]; exact hbound (u n - y)
  exact lt_of_mul_lt_mul_left (h1.trans_lt hN') hc.le

/-- Continuous single-valued $\varepsilon$-graph selection on `F.subspace n` measured in the
induced Hilbert norm `F.hilbertNorm n`. -/
def IsHilbertEpsSelection {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (n : ℕ) (A : F.subspace n → Set (F.subspace n))
    (ε : ℝ) (f : F.subspace n → F.subspace n) : Prop :=
  Continuous f ∧ ∀ x : F.subspace n, ∃ z₁ : F.subspace n, ∃ z₂ ∈ A z₁,
    F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f x - z₂) < ε

theorem isHilbertEpsSelection_def {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (n : ℕ) (A : F.subspace n → Set (F.subspace n))
    (ε : ℝ) (f : F.subspace n → F.subspace n) :
    IsHilbertEpsSelection F n A ε f =
      (Continuous f ∧ ∀ x : F.subspace n, ∃ z₁ : F.subspace n, ∃ z₂ ∈ A z₁,
        F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f x - z₂) < ε) := by
  unfold IsHilbertEpsSelection; rfl

@[simp, grind =] theorem isHilbertEpsSelection_iff {Y : Type u} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : BrowderTonFiltration Y} {n : ℕ}
    {A : F.subspace n → Set (F.subspace n)} {ε : ℝ} {f : F.subspace n → F.subspace n} :
    IsHilbertEpsSelection F n A ε f ↔
      Continuous f ∧ ∀ x : F.subspace n, ∃ z₁ : F.subspace n, ∃ z₂ ∈ A z₁,
        F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f x - z₂) < ε := by
  unfold IsHilbertEpsSelection; exact Iff.rfl

/-- Strict positivity `0 < ε` of any `IsHilbertEpsSelection`. -/
theorem IsHilbertEpsSelection.pos {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : BrowderTonFiltration Y} {n : ℕ} {A : F.subspace n → Set (F.subspace n)}
    {ε : ℝ} {f : F.subspace n → F.subspace n} (hf : IsHilbertEpsSelection F n A ε f) : 0 < ε := by
  obtain ⟨z₁, _, _, h1, _⟩ := hf.2 0
  exact (F.hilbertNorm_nonneg n _).trans_lt h1

/-- Monotonicity of `IsHilbertEpsSelection` in `ε`. -/
theorem IsHilbertEpsSelection.mono {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : BrowderTonFiltration Y} {n : ℕ} {A : F.subspace n → Set (F.subspace n)}
    {ε₁ ε₂ : ℝ} {f : F.subspace n → F.subspace n}
    (hf : IsHilbertEpsSelection F n A ε₁ f) (hε : ε₁ ≤ ε₂) :
    IsHilbertEpsSelection F n A ε₂ f :=
  ⟨hf.1, fun x ↦ let ⟨z₁, z₂, hz₂, h1, h2⟩ := hf.2 x
    ⟨z₁, z₂, hz₂, h1.trans_le hε, h2.trans_le hε⟩⟩

/-- Finite-rank regularized approximation
$\tilde{T}_{n, \varepsilon_n}(x) = f(x) + \varepsilon J_n(x)$ on `F.subspace n`. -/
noncomputable def regApproxMap {X : Type v} {Y : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (n : ℕ)
    (f : F.subspace n → F.subspace n) (ε : ℝ) (x : F.subspace n) : F.subspace n :=
  f x + ε • F.approxDuality i n (x : Y)

theorem regApproxMap_def {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (n : ℕ)
    (f : F.subspace n → F.subspace n) (ε : ℝ) :
    regApproxMap F i n f ε = fun x ↦ f x + ε • F.approxDuality i n (x : Y) := by
  unfold regApproxMap; rfl

@[simp, grind =] theorem regApproxMap_apply {X : Type v} {Y : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (n : ℕ)
    (f : F.subspace n → F.subspace n) (ε : ℝ) (x : F.subspace n) :
    regApproxMap F i n f ε x = f x + ε • F.approxDuality i n (x : Y) := by
  unfold regApproxMap; rfl

/-- Continuity of `regApproxMap F i n f ε` whenever `f` is continuous. -/
theorem continuous_regApproxMap {X : Type v} {Y : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (n : ℕ)
    {f : F.subspace n → F.subspace n} (hf : Continuous f) (ε : ℝ) :
    Continuous (regApproxMap F i n f ε) := by
  have h2 : Continuous (fun x : F.subspace n ↦ ε • F.approxDuality i n (x : Y)) :=
    (continuous_const_smul ε).comp ((F.continuous_approxDuality i n).comp continuous_subtype_val)
  exact hf.add h2

end Predicates

/-! ### Regularization gap stability (`main.tex` Proposition 2.2, lines 291–309) -/

section GapStability

private lemma isBounded_frontier {Y : Type*} [NormedAddCommGroup Y] {D : Set Y}
    (hDbdd : Bornology.IsBounded D) : Bornology.IsBounded (frontier D) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
  exact (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
    ⟨R, fun _ hx ↦ Metric.isClosed_closedBall.closure_subset_iff.mpr hR
      (frontier_subset_closure hx)⟩

/-- **Regularization gap stability**: if $D \subseteq Y$ is bounded and
$0 \notin \mathrm{cl}\, T(\partial D)$, then there exists $\varepsilon_0 > 0$ such that
$0 \notin \mathrm{cl}\, T^s(\partial D)$ for every $s \in [0, \varepsilon_0]$. -/
theorem exists_pos_notMem_closure_perturbDuality {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Y →L[ℝ] X) {T : Y → Set (StrongDual ℝ X)} {D : Set Y}
    (hDbdd : Bornology.IsBounded D)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ s ∈ Set.Icc (0 : ℝ) ε₀,
      (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T s) (frontier D)) := by
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp (isBounded_frontier hDbdd)
  let M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  let ε₀ : ℝ := r / (‖i‖ * M + 1)
  have hε₀ : 0 < ε₀ := div_pos hr_pos (by positivity)
  refine ⟨ε₀, hε₀, fun s hs hmem ↦ ?_⟩
  have hgap : 0 < r - s * (‖i‖ * M) := by
    have hsm : s * (‖i‖ * M) ≤ ε₀ * (‖i‖ * M) :=
      mul_le_mul_of_nonneg_right hs.2 (by positivity)
    have hlt : ε₀ * (‖i‖ * M) < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨g, hg_img, hg_dist⟩ :=
    Metric.mem_closure_iff.mp hmem (r - s * (‖i‖ * M)) hgap
  obtain ⟨z, hz_fr, zstar, hzstar, rfl⟩ := mem_setImage_iff.mp hg_img
  have hz_norm : ‖z‖ ≤ M := by
    have h1 : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz_fr
    exact h1.trans (le_max_left R 0)
  have hzstar_ge : r ≤ ‖zstar‖ := by
    by_contra! hlt
    have hin : zstar ∈ Metric.ball (0 : StrongDual ℝ X) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    exact hr_ball hin (subset_closure (mem_setImage_iff.mpr ⟨z, hz_fr, hzstar⟩))
  have hnorm_g : r - s * (‖i‖ * M) ≤ ‖zstar + s • NormedSpace.dualityMap ℝ (i z)‖ := by
    have htri : ‖zstar‖ ≤ ‖zstar + s • NormedSpace.dualityMap ℝ (i z)‖ +
        ‖s • NormedSpace.dualityMap ℝ (i z)‖ := by
      simpa using norm_sub_le (zstar + s • NormedSpace.dualityMap ℝ (i z))
        (s • NormedSpace.dualityMap ℝ (i z))
    have hJ : ‖s • NormedSpace.dualityMap ℝ (i z)‖ ≤ s * (‖i‖ * M) := by
      rw [norm_smul, Real.norm_of_nonneg hs.1, NormedSpace.norm_dualityMap]
      exact mul_le_mul_of_nonneg_left
        ((i.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg i))) hs.1
    linarith
  rw [dist_zero_left] at hg_dist
  linarith

end GapStability

/-! ### Sequential weak / $(S)_+$ limit engine (`main.tex` lines 204–289, 387–457) -/

section SequentialLimitEngine

private lemma exists_subseq_tendsto_weak_of_bounded_uniformConvex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {u : ℕ → E} (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (z : E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : E) R)
  obtain ⟨_, ⟨z, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦
    ⟨u k, hR (Set.mem_range_self k), rfl⟩
  exact ⟨z, φ, hφ, hlim⟩

private lemma exists_subseq_tendsto_weakDual_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {xstar : ℕ → StrongDual ℝ E} {C : ℝ} (hC : ∀ k, ‖xstar k‖ ≤ C) :
    ∃ (f : StrongDual ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ StrongDual.toWeakDual (xstar (φ k))) atTop
        (𝓝 (StrongDual.toWeakDual f)) := by
  have hrefl_dual := TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual (0 : StrongDual ℝ E) C)
  obtain ⟨_, ⟨f, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦
    ⟨xstar k, mem_closedBall_zero_iff.mpr (hC k), rfl⟩
  exact ⟨f, φ, hφ, tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
      (NormedSpace.inclusionInDoubleDual ℝ E x)⟩

/-- Filtration norm-equivalence scale $\|(j|_{H_n})^{-1}\| + 1 \ge 1$ on `F.subspace n`. -/
noncomputable def filtrationScale {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (n : ℕ) : ℝ :=
  ‖((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n)‖ + 1

theorem filtrationScale_def {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (n : ℕ) :
    filtrationScale F n =
      ‖((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n)‖ + 1 := by
  unfold filtrationScale; rfl

theorem one_le_filtrationScale {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (n : ℕ) : 1 ≤ filtrationScale F n :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem filtrationScale_pos {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : BrowderTonFiltration Y) (n : ℕ) : 0 < filtrationScale F n :=
  zero_lt_one.trans_le (one_le_filtrationScale F n)

private lemma exists_zero_mem_closure_of_regApproxMap_comb
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {ε : ℝ} (hε : 0 < ε) {S : Set Y} (hSbdd : Bornology.IsBounded S)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ε₁ ε₂ : ℕ → ℝ}
    (hε₁_scale : Tendsto (fun k ↦ ε₁ k * filtrationScale F (n k)) atTop (𝓝 0))
    (hε₂_scale : Tendsto (fun k ↦ ε₂ k * filtrationScale F (n k)) atTop (𝓝 0))
    {f₁ f₂ : ∀ k, F.subspace (n k) → F.subspace (n k)}
    (hf₁ : ∀ k, IsHilbertEpsSelection F (n k) (fun x ↦ F.approxMap i (n k) T x.1) (ε₁ k) (f₁ k))
    (hf₂ : ∀ k, IsHilbertEpsSelection F (n k) (fun x ↦ F.approxMap i (n k) T x.1) (ε₂ k) (f₂ k))
    {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1)
    {z : ∀ k, F.subspace (n k)} (hzS : ∀ k, (z k : Y) ∈ S)
    (hinner_le : ∀ z₀ : Y, ∃ w : ∀ k, F.subspace (n k),
      Tendsto (fun k ↦ (w k : Y)) atTop (𝓝 z₀) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
          F.hilbertInner (n k)
            ((1 - t k) • regApproxMap F i (n k) (f₁ k) ε (z k) +
              t k • regApproxMap F i (n k) (f₂ k) ε (z k)) (z k - w k) < δ)
    (heval_zero : ∀ v₀ : Y, ∃ v : ∀ k, F.subspace (n k),
      Tendsto (fun k ↦ (v k : Y)) atTop (𝓝 v₀) ∧
        Tendsto (fun k ↦
          F.hilbertInner (n k)
            ((1 - t k) • regApproxMap F i (n k) (f₁ k) ε (z k) +
              t k • regApproxMap F i (n k) (f₂ k) ε (z k)) (v k)) atTop (𝓝 0)) :
    ∃ z₀ ∈ closure S, (0 : StrongDual ℝ X) ∈ perturbDuality i T ε z₀ := by
  have hε₁_pos (k : ℕ) : 0 < ε₁ k := (hf₁ k).pos
  have hε₂_pos (k : ℕ) : 0 < ε₂ k := (hf₂ k).pos
  have hε₁_le_scale (k : ℕ) : ε₁ k ≤ ε₁ k * filtrationScale F (n k) :=
    le_mul_of_one_le_right (hε₁_pos k).le (one_le_filtrationScale F (n k))
  have hε₂_le_scale (k : ℕ) : ε₂ k ≤ ε₂ k * filtrationScale F (n k) :=
    le_mul_of_one_le_right (hε₂_pos k).le (one_le_filtrationScale F (n k))
  have hε₁ : Tendsto ε₁ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε₁_scale
      (fun k ↦ (hε₁_pos k).le) hε₁_le_scale
  have hε₂ : Tendsto ε₂ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε₂_scale
      (fun k ↦ (hε₂_pos k).le) hε₂_le_scale
  have hSbdd_range : Bornology.IsBounded (Set.range fun k ↦ (z k : Y)) :=
    hSbdd.subset (Set.range_subset_iff.mpr hzS)
  obtain ⟨z₀, φ₁, hφ₁, hz_weak⟩ :=
    exists_subseq_tendsto_weak_of_bounded_uniformConvex hSbdd_range
  obtain ⟨t₀, ht₀, φ₂, hφ₂, ht_tend⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ ht (φ₁ k))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hn_ψ : Tendsto (fun k ↦ n (ψ k)) atTop atTop := hn.comp hψ.tendsto_atTop
  have hz_weak_ψ :
      Tendsto (fun k ↦ toWeakSpace ℝ Y ((z (ψ k) : Y))) atTop (𝓝 (toWeakSpace ℝ Y z₀)) :=
    hz_weak.comp hφ₂.tendsto_atTop
  have ht_ψ : Tendsto (fun k ↦ t (ψ k)) atTop (𝓝 t₀) := ht_tend
  have hε₁_ψ : Tendsto (fun k ↦ ε₁ (ψ k)) atTop (𝓝 0) := hε₁.comp hψ.tendsto_atTop
  have hε₂_ψ : Tendsto (fun k ↦ ε₂ (ψ k)) atTop (𝓝 0) := hε₂.comp hψ.tendsto_atTop
  have hε₁_scale_ψ : Tendsto (fun k ↦ ε₁ (ψ k) * filtrationScale F (n (ψ k))) atTop (𝓝 0) :=
    hε₁_scale.comp hψ.tendsto_atTop
  have hε₂_scale_ψ : Tendsto (fun k ↦ ε₂ (ψ k) * filtrationScale F (n (ψ k))) atTop (𝓝 0) :=
    hε₂_scale.comp hψ.tendsto_atTop
  choose u₁ z₂₁ hx₁_mem hu₁_dist hf₁_dist using fun k ↦ (hf₁ k).2 (z k)
  choose xstar₁ hxstar₁_mem hxstar₁_eq using fun k ↦ F.mem_approxMap_iff.mp (hx₁_mem k)
  choose u₂ z₂₂ hx₂_mem hu₂_dist hf₂_dist using fun k ↦ (hf₂ k).2 (z k)
  choose xstar₂ hxstar₂_mem hxstar₂_eq using fun k ↦ F.mem_approxMap_iff.mp (hx₂_mem k)
  obtain ⟨Rs, hRs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hSbdd
  let R₀ := max Rs 0
  have hz_norm (k : ℕ) : ‖(z k : Y)‖ ≤ R₀ := by
    have h1 : ‖(z k : Y)‖ ≤ Rs := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRs (hzS k)
    exact h1.trans (le_max_left Rs 0)
  have hu₁_norm_diff (k : ℕ) : ‖(u₁ k : Y) - (z k : Y)‖ ≤ ‖F.embed‖ * ε₁ k := by
    rw [← Submodule.coe_sub]
    exact (F.norm_le_opNorm_embed_mul_hilbertNorm (n k) (u₁ k - z k)).trans
      (mul_le_mul_of_nonneg_left
        (by rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
            exact (hu₁_dist k).le) (norm_nonneg F.embed))
  have hu₂_norm_diff (k : ℕ) : ‖(u₂ k : Y) - (z k : Y)‖ ≤ ‖F.embed‖ * ε₂ k := by
    rw [← Submodule.coe_sub]
    exact (F.norm_le_opNorm_embed_mul_hilbertNorm (n k) (u₂ k - z k)).trans
      (mul_le_mul_of_nonneg_left
        (by rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
            exact (hu₂_dist k).le) (norm_nonneg F.embed))
  have hu₁_diff_ψ : Tendsto (fun k ↦ (u₁ (ψ k) : Y) - (z (ψ k) : Y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₁ (ψ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
        (𝓝 ‖F.embed‖)).mul hε₁_ψ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) (fun k ↦ hu₁_norm_diff (ψ k))
  have hu₂_diff_ψ : Tendsto (fun k ↦ (u₂ (ψ k) : Y) - (z (ψ k) : Y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₂ (ψ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
        (𝓝 ‖F.embed‖)).mul hε₂_ψ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) (fun k ↦ hu₂_norm_diff (ψ k))
  obtain ⟨w, hw_tend_n, hw_inner⟩ := hinner_le z₀
  have hw_tend_ψ : Tendsto (fun k ↦ (w (ψ k) : Y)) atTop (𝓝 z₀) := hw_tend_n.comp hψ.tendsto_atTop
  have hw_bdd : ∃ Rw : ℝ, 0 ≤ Rw ∧ ∀ k, ‖(w k : Y)‖ ≤ Rw := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw_tend_n) 1 zero_lt_one
    let Mw := max
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun m ↦ ‖(w m : Y)‖))
      (‖z₀‖ + 1)
    refine ⟨Mw, by positivity, fun k ↦ ?_⟩
    by_cases hk : k ≤ N
    · have hle : ‖(w k : Y)‖ ≤
          (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
            (fun m ↦ ‖(w m : Y)‖) :=
        Finset.le_sup' (fun m ↦ ‖(w m : Y)‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      exact hle.trans (le_max_left _ _)
    · have h1 := hN k (by omega)
      rw [dist_eq_norm] at h1
      calc
        ‖(w k : Y)‖ ≤ ‖(w k : Y) - z₀‖ + ‖z₀‖ := by simpa using norm_add_le ((w k : Y) - z₀) z₀
        _ ≤ 1 + ‖z₀‖ := add_le_add h1.le le_rfl
        _ ≤ Mw := (by linarith : 1 + ‖z₀‖ ≤ ‖z₀‖ + 1).trans (le_max_right _ _)
  obtain ⟨Rw, hRw0, hRw⟩ := hw_bdd
  have hH_zw_bound (k : ℕ) :
      F.hilbertNorm (n k) (z k - w k) ≤ filtrationScale F (n k) * (R₀ + Rw) := by
    refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n k) (z k - w k)).trans ?_
    have hnorm : ‖z k - w k‖ ≤ R₀ + Rw := by
      change ‖(z k : Y) - (w k : Y)‖ ≤ R₀ + Rw
      exact (norm_sub_le _ _).trans (add_le_add (hz_norm k) (hRw k))
    have hsc : ‖((F.subspaceEquiv (n k)).symm : F.subspace (n k) →L[ℝ] F.hilbertSubspace (n k))‖ ≤
        filtrationScale F (n k) := le_add_of_nonneg_right zero_le_one
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsc (by positivity))
  have hmono_lower : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      -δ < (1 - t (ψ k)) * xstar₁ (ψ k) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) +
        t (ψ k) * xstar₂ (ψ k) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) := by
    intro δ hδ
    have h1 := tendsto_monotone_approx_shift_lower_bound hT hz_weak_ψ hu₁_diff_ψ hw_tend_ψ
      (fun k ↦ hxstar₁_mem (ψ k)) (δ / 2) (half_pos hδ)
    have h2 := tendsto_monotone_approx_shift_lower_bound hT hz_weak_ψ hu₂_diff_ψ hw_tend_ψ
      (fun k ↦ hxstar₂_mem (ψ k)) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with k hk1 hk2
    have ht_nonneg : 0 ≤ t (ψ k) := (ht (ψ k)).1
    have h1t_nonneg : 0 ≤ 1 - t (ψ k) := sub_nonneg.mpr (ht (ψ k)).2
    have hcomb1 := mul_le_mul_of_nonneg_left hk1.le h1t_nonneg
    have hcomb2 := mul_le_mul_of_nonneg_left hk2.le ht_nonneg
    linarith
  have hJ_zw_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) < δ := by
    intro δ hδ
    have hεδ : 0 < ε * δ := mul_pos hε hδ
    have hεδ4 : 0 < ε * δ / 4 := by positivity
    have h1 := hψ.tendsto_atTop.eventually (hw_inner (ε * δ / 4) hεδ4)
    have h2 := hmono_lower (ε * δ / 4) hεδ4
    have h3 : ∀ᶠ k in atTop, ε₁ (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) < ε * δ / 4 := by
      have ht1 :
          Tendsto (fun k ↦ ε₁ (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw)) atTop (𝓝 0) := by
        simpa using hε₁_scale_ψ.mul tendsto_const_nhds
      filter_upwards [ht1.eventually (Iio_mem_nhds hεδ4)] with k hk using hk
    have h4 : ∀ᶠ k in atTop, ε₂ (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) < ε * δ / 4 := by
      have ht2 :
          Tendsto (fun k ↦ ε₂ (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw)) atTop (𝓝 0) := by
        simpa using hε₂_scale_ψ.mul tendsto_const_nhds
      filter_upwards [ht2.eventually (Iio_mem_nhds hεδ4)] with k hk using hk
    filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
    have hsel1 : |F.hilbertInner (n (ψ k))
        (f₁ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₁ (ψ k)))
        (z (ψ k) - w (ψ k))| ≤ ε₁ (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
      refine (F.abs_hilbertInner_le (n (ψ k)) _ _).trans ?_
      have hd1 : F.hilbertNorm (n (ψ k))
          (f₁ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₁ (ψ k))) ≤ ε₁ (ψ k) := by
        rw [hxstar₁_eq (ψ k)]; exact (hf₁_dist (ψ k)).le
      exact (mul_le_mul hd1 (hH_zw_bound (ψ k))
        (F.hilbertNorm_nonneg _ _) (hε₁_pos (ψ k)).le).trans_eq (by ring)
    have hsel2 : |F.hilbertInner (n (ψ k))
        (f₂ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₂ (ψ k)))
        (z (ψ k) - w (ψ k))| ≤ ε₂ (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
      refine (F.abs_hilbertInner_le (n (ψ k)) _ _).trans ?_
      have hd2 : F.hilbertNorm (n (ψ k))
          (f₂ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₂ (ψ k))) ≤ ε₂ (ψ k) := by
        rw [hxstar₂_eq (ψ k)]; exact (hf₂_dist (ψ k)).le
      exact (mul_le_mul hd2 (hH_zw_bound (ψ k))
        (F.hilbertNorm_nonneg _ _) (hε₂_pos (ψ k)).le).trans_eq (by ring)
    have hcomb_sel :
        |(1 - t (ψ k)) * F.hilbertInner (n (ψ k))
            (f₁ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₁ (ψ k))) (z (ψ k) - w (ψ k)) +
          t (ψ k) * F.hilbertInner (n (ψ k))
            (f₂ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₂ (ψ k))) (z (ψ k) - w (ψ k))| <
          ε * δ / 2 := by
      have ht_nn : 0 ≤ t (ψ k) := (ht (ψ k)).1
      have h1t_nn : 0 ≤ 1 - t (ψ k) := sub_nonneg.mpr (ht (ψ k)).2
      calc
        |_ + _| ≤ |(1 - t (ψ k)) * _| + |t (ψ k) * _| := abs_add_le _ _
        _ = (1 - t (ψ k)) * |_| + t (ψ k) * |_| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t_nn, abs_of_nonneg ht_nn]
        _ ≤ (1 - t (ψ k)) * (ε * δ / 4) + t (ψ k) * (ε * δ / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsel1.trans hk3.le) h1t_nn)
            (mul_le_mul_of_nonneg_left (hsel2.trans hk4.le) ht_nn)
        _ = ε * δ / 4 := by ring
        _ < ε * δ / 2 := by linarith
    have hid : F.hilbertInner (n (ψ k))
        ((1 - t (ψ k)) • regApproxMap F i (n (ψ k)) (f₁ (ψ k)) ε (z (ψ k)) +
          t (ψ k) • regApproxMap F i (n (ψ k)) (f₂ (ψ k)) ε (z (ψ k))) (z (ψ k) - w (ψ k)) =
        ((1 - t (ψ k)) * F.hilbertInner (n (ψ k))
            (f₁ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₁ (ψ k))) (z (ψ k) - w (ψ k)) +
          t (ψ k) * F.hilbertInner (n (ψ k))
            (f₂ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₂ (ψ k))) (z (ψ k) - w (ψ k))) +
        ((1 - t (ψ k)) * xstar₁ (ψ k) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) +
          t (ψ k) * xstar₂ (ψ k) (i ((z (ψ k) : Y) - (w (ψ k) : Y)))) +
        ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) := by
      simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
        F.hilbertInner_sub_left, F.hilbertInner_approxDual, F.hilbertInner_approxDuality,
        Submodule.coe_sub]
      ring
    have heps_lt : ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
        (i ((z (ψ k) : Y) - (w (ψ k) : Y))) < ε * δ := by
      linarith [hk1, hk2, (abs_lt.mp hcomb_sel).1]
    exact lt_of_mul_lt_mul_left heps_lt hε.le
  have hJ_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - z₀)) < δ := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    have h1 := hJ_zw_upper (δ / 2) hδ2
    have h2 : ∀ᶠ k in atTop, ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) < δ / 2 := by
      have ht : Tendsto (fun k ↦ ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖)) atTop (𝓝 0) := by
        have hwn := (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend_ψ)
        simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hwn)
      filter_upwards [ht.eventually (Iio_mem_nhds hδ2)] with k hk using hk
    filter_upwards [h1, h2] with k hk1 hk2
    have hsplit : NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - z₀)) =
        NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) +
        NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀)) := by
      rw [← map_add, ← map_add]
      exact congrArg (NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)))
        (congrArg i (sub_add_sub_cancel _ _ _).symm)
    have htail : |NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀))| ≤
        ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) := by
      calc
        |NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀))| ≤
            ‖NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))‖ * ‖i ((w (ψ k) : Y) - z₀)‖ :=
          (NormedSpace.dualityMap ℝ _).le_opNorm _
        _ = ‖i (z (ψ k) : Y)‖ * ‖i ((w (ψ k) : Y) - z₀)‖ := by
          rw [NormedSpace.norm_dualityMap]
        _ ≤ (‖i‖ * R₀) * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) :=
          mul_le_mul ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz_norm (ψ k))
            (norm_nonneg i))) (i.le_opNorm _) (norm_nonneg _) (by positivity)
    linarith [(abs_le.mp htail).2]
  have hi_tend : Tendsto (fun k ↦ i (z (ψ k) : Y)) atTop (𝓝 (i z₀)) :=
    tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt i hz_weak_ψ hJ_upper
  have hz_norm_tend : Tendsto (fun k ↦ (z (ψ k) : Y)) atTop (𝓝 z₀) :=
    hi.tendsto_of_tendsto_map hi_tend
  have hz₀_cl : z₀ ∈ closure S :=
    mem_closure_of_tendsto hz_norm_tend (Eventually.of_forall fun k ↦ hzS (ψ k))
  have hu₁_norm_ψ : Tendsto (fun k ↦ (u₁ (ψ k) : Y)) atTop (𝓝 z₀) := by
    simpa using hu₁_diff_ψ.add hz_norm_tend
  have hu₂_norm_ψ : Tendsto (fun k ↦ (u₂ (ψ k) : Y)) atTop (𝓝 z₀) := by
    simpa using hu₂_diff_ψ.add hz_norm_tend
  obtain ⟨Cx₁, hCx₁0, hxstar₁_norm_ψ⟩ :=
    exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hbdd hu₁_norm_ψ
      (fun k ↦ hxstar₁_mem (ψ k))
  obtain ⟨Cx₂, _, hxstar₂_norm_ψ⟩ :=
    exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hbdd hu₂_norm_ψ
      (fun k ↦ hxstar₂_mem (ψ k))
  let Cx : ℝ := max Cx₁ Cx₂
  have hCx0 : 0 ≤ Cx := hCx₁0.trans (le_max_left _ _)
  have hxstar₁_ψ (k : ℕ) : ‖xstar₁ (ψ k)‖ ≤ Cx :=
    (hxstar₁_norm_ψ k).trans (le_max_left _ _)
  have hxstar₂_ψ (k : ℕ) : ‖xstar₂ (ψ k)‖ ≤ Cx :=
    (hxstar₂_norm_ψ k).trans (le_max_right _ _)
  have hreflX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  obtain ⟨f₁_lim, ρ₁, hρ₁, hf₁_wstar⟩ :=
    exists_subseq_tendsto_weakDual_of_norm_le hreflX hxstar₁_ψ
  obtain ⟨f₂_lim, ρ₂, hρ₂, hf₂_wstar⟩ :=
    exists_subseq_tendsto_weakDual_of_norm_le hreflX (fun k ↦ hxstar₂_ψ (ρ₁ k))
  let χ : ℕ → ℕ := ψ ∘ ρ₁ ∘ ρ₂
  have hχ : StrictMono χ := hψ.comp (hρ₁.comp hρ₂)
  have hz_norm_χ : Tendsto (fun k ↦ (z (χ k) : Y)) atTop (𝓝 z₀) :=
    hz_norm_tend.comp (hρ₁.comp hρ₂).tendsto_atTop
  have hu₁_norm_χ : Tendsto (fun k ↦ (u₁ (χ k) : Y)) atTop (𝓝 z₀) := by
    have hdiff : Tendsto (fun k ↦ (u₁ (χ k) : Y) - (z (χ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₁ (χ k)) atTop (𝓝 0) := by
        simpa using Tendsto.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
          (hε₁.comp hχ.tendsto_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hbound (fun _ ↦ norm_nonneg _)
        (fun k ↦ hu₁_norm_diff (χ k))
    simpa using hdiff.add hz_norm_χ
  have hu₂_norm_χ : Tendsto (fun k ↦ (u₂ (χ k) : Y)) atTop (𝓝 z₀) := by
    have hdiff : Tendsto (fun k ↦ (u₂ (χ k) : Y) - (z (χ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₂ (χ k)) atTop (𝓝 0) := by
        simpa using Tendsto.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
          (hε₂.comp hχ.tendsto_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hbound (fun _ ↦ norm_nonneg _)
        (fun k ↦ hu₂_norm_diff (χ k))
    simpa using hdiff.add hz_norm_χ
  have hf₁_mem_Tz₀ : f₁_lim ∈ T z₀ :=
    mem_of_tendsto_norm_of_tendsto_weakDual hT hu₁_norm_χ (fun k ↦ hxstar₁_mem (χ k))
      (hf₁_wstar.comp hρ₂.tendsto_atTop)
  have hf₂_mem_Tz₀ : f₂_lim ∈ T z₀ :=
    mem_of_tendsto_norm_of_tendsto_weakDual hT hu₂_norm_χ (fun k ↦ hxstar₂_mem (χ k)) hf₂_wstar
  let xstar₀ : StrongDual ℝ X := (1 - t₀) • f₁_lim + t₀ • f₂_lim
  have hxstar₀_mem : xstar₀ ∈ T z₀ :=
    convex_apply_of_isMaximalMonotoneGraphAlong (isMaximalMonotoneAlong_iff.mp hT).1 z₀
      hf₁_mem_Tz₀ hf₂_mem_Tz₀ (sub_nonneg.mpr ht₀.2) ht₀.1 (sub_add_cancel 1 t₀)
  have hzero_on_Y : ∀ v₀ : Y, (xstar₀ + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀) = 0 := by
    intro v₀
    obtain ⟨v, hv_tend_n, hlim_zero_n⟩ := heval_zero v₀
    have hv_tend_χ : Tendsto (fun k ↦ (v (χ k) : Y)) atTop (𝓝 v₀) := hv_tend_n.comp hχ.tendsto_atTop
    have hv_bdd : ∃ Rv : ℝ, 0 ≤ Rv ∧ ∀ k, ‖(v k : Y)‖ ≤ Rv := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_tend_n) 1 zero_lt_one
      let Mv := max
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          (fun m ↦ ‖(v m : Y)‖))
        (‖v₀‖ + 1)
      refine ⟨Mv, by positivity, fun k ↦ ?_⟩
      by_cases hk : k ≤ N
      · have hle : ‖(v k : Y)‖ ≤
            (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
              (fun m ↦ ‖(v m : Y)‖) :=
          Finset.le_sup' (fun m ↦ ‖(v m : Y)‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        exact hle.trans (le_max_left _ _)
      · have h1 := hN k (by omega)
        rw [dist_eq_norm] at h1
        calc
          ‖(v k : Y)‖ ≤ ‖(v k : Y) - v₀‖ + ‖v₀‖ := by simpa using norm_add_le ((v k : Y) - v₀) v₀
          _ ≤ 1 + ‖v₀‖ := add_le_add h1.le le_rfl
          _ ≤ Mv := (by linarith : 1 + ‖v₀‖ ≤ ‖v₀‖ + 1).trans (le_max_right _ _)
    obtain ⟨Rv, hRv0, hRv⟩ := hv_bdd
    have hlim_zero : Tendsto (fun k ↦
        F.hilbertInner (n (χ k))
          ((1 - t (χ k)) • regApproxMap F i (n (χ k)) (f₁ (χ k)) ε (z (χ k)) +
            t (χ k) • regApproxMap F i (n (χ k)) (f₂ (χ k)) ε (z (χ k))) (v (χ k)))
        atTop (𝓝 0) :=
      hlim_zero_n.comp hχ.tendsto_atTop
    have hlim_rhs : Tendsto (fun k ↦
        F.hilbertInner (n (χ k))
          ((1 - t (χ k)) • regApproxMap F i (n (χ k)) (f₁ (χ k)) ε (z (χ k)) +
            t (χ k) • regApproxMap F i (n (χ k)) (f₂ (χ k)) ε (z (χ k))) (v (χ k)))
        atTop (𝓝 ((xstar₀ + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀))) := by
      have hid (k : ℕ) :
          F.hilbertInner (n (χ k))
            ((1 - t (χ k)) • regApproxMap F i (n (χ k)) (f₁ (χ k)) ε (z (χ k)) +
              t (χ k) • regApproxMap F i (n (χ k)) (f₂ (χ k)) ε (z (χ k))) (v (χ k)) =
          ((1 - t (χ k)) * F.hilbertInner (n (χ k))
              (f₁ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₁ (χ k))) (v (χ k)) +
            t (χ k) * F.hilbertInner (n (χ k))
              (f₂ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₂ (χ k))) (v (χ k))) +
          ((1 - t (χ k)) * xstar₁ (χ k) (i (v (χ k) : Y)) +
            t (χ k) * xstar₂ (χ k) (i (v (χ k) : Y))) +
          ε * NormedSpace.dualityMap ℝ (i (z (χ k) : Y)) (i (v (χ k) : Y)) := by
        simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
          F.hilbertInner_sub_left, F.hilbertInner_approxDual, F.hilbertInner_approxDuality]
        ring
      have herr_sel1 : Tendsto (fun k ↦ F.hilbertInner (n (χ k))
          (f₁ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₁ (χ k))) (v (χ k)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound :
            Tendsto (fun k ↦ ε₁ (χ k) * filtrationScale F (n (χ k)) * Rv) atTop (𝓝 0) := by
          simpa using Tendsto.mul (hε₁_scale.comp hχ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        refine (F.abs_hilbertInner_le (n (χ k)) _ _).trans ?_
        have hd1 : F.hilbertNorm (n (χ k))
            (f₁ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₁ (χ k))) ≤ ε₁ (χ k) := by
          rw [hxstar₁_eq (χ k)]; exact (hf₁_dist (χ k)).le
        have hv1 : F.hilbertNorm (n (χ k)) (v (χ k)) ≤ filtrationScale F (n (χ k)) * Rv := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (χ k)) (v (χ k))).trans ?_
          have hsc : ‖((F.subspaceEquiv (n (χ k))).symm :
              F.subspace (n (χ k)) →L[ℝ] F.hilbertSubspace (n (χ k)))‖ ≤
              filtrationScale F (n (χ k)) := le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc hRv0)
        exact (mul_le_mul hd1 hv1 (F.hilbertNorm_nonneg _ _) (hε₁_pos (χ k)).le).trans_eq (by ring)
      have herr_sel2 : Tendsto (fun k ↦ F.hilbertInner (n (χ k))
          (f₂ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₂ (χ k))) (v (χ k)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound :
            Tendsto (fun k ↦ ε₂ (χ k) * filtrationScale F (n (χ k)) * Rv) atTop (𝓝 0) := by
          simpa using Tendsto.mul (hε₂_scale.comp hχ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        refine (F.abs_hilbertInner_le (n (χ k)) _ _).trans ?_
        have hd2 : F.hilbertNorm (n (χ k))
            (f₂ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₂ (χ k))) ≤ ε₂ (χ k) := by
          rw [hxstar₂_eq (χ k)]; exact (hf₂_dist (χ k)).le
        have hv2 : F.hilbertNorm (n (χ k)) (v (χ k)) ≤ filtrationScale F (n (χ k)) * Rv := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (χ k)) (v (χ k))).trans ?_
          have hsc : ‖((F.subspaceEquiv (n (χ k))).symm :
              F.subspace (n (χ k)) →L[ℝ] F.hilbertSubspace (n (χ k)))‖ ≤
              filtrationScale F (n (χ k)) := le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc hRv0)
        exact (mul_le_mul hd2 hv2 (F.hilbertNorm_nonneg _ _) (hε₂_pos (χ k)).le).trans_eq (by ring)
      have ht_χ : Tendsto (fun k ↦ t (χ k)) atTop (𝓝 t₀) :=
        ht_ψ.comp (hρ₁.comp hρ₂).tendsto_atTop
      have hx1_eval :
          Tendsto (fun k ↦ xstar₁ (χ k) (i (v (χ k) : Y))) atTop (𝓝 (f₁_lim (i v₀))) := by
        have hdiff : Tendsto (fun k ↦ xstar₁ (χ k) (i ((v (χ k) : Y) - v₀))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hbound_lim : Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
            simpa using
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cx) atTop (𝓝 Cx)).mul
                ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                  (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend_χ)))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            hbound_lim (fun _ ↦ norm_nonneg _)
            fun k ↦ ?_
          rw [Real.norm_eq_abs]
          exact ((xstar₁ (χ k)).le_opNorm _).trans
            (mul_le_mul (hxstar₁_ψ (ρ₁ (ρ₂ k))) (i.le_opNorm _) (norm_nonneg _) hCx0)
        have hbase : Tendsto (fun k ↦ xstar₁ (χ k) (i v₀)) atTop (𝓝 (f₁_lim (i v₀))) :=
          (tendsto_iff_forall_eval_tendsto_topDualPairing.mp (hf₁_wstar.comp hρ₂.tendsto_atTop))
            (i v₀)
        simpa [map_sub, sub_add_cancel] using hdiff.add hbase
      have hx2_eval :
          Tendsto (fun k ↦ xstar₂ (χ k) (i (v (χ k) : Y))) atTop (𝓝 (f₂_lim (i v₀))) := by
        have hdiff : Tendsto (fun k ↦ xstar₂ (χ k) (i ((v (χ k) : Y) - v₀))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hbound_lim : Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
            simpa using
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cx) atTop (𝓝 Cx)).mul
                ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                  (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend_χ)))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            hbound_lim (fun _ ↦ norm_nonneg _)
            fun k ↦ ?_
          rw [Real.norm_eq_abs]
          exact ((xstar₂ (χ k)).le_opNorm _).trans
            (mul_le_mul (hxstar₂_ψ (ρ₁ (ρ₂ k))) (i.le_opNorm _) (norm_nonneg _) hCx0)
        have hbase : Tendsto (fun k ↦ xstar₂ (χ k) (i v₀)) atTop (𝓝 (f₂_lim (i v₀))) :=
          (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hf₂_wstar) (i v₀)
        simpa [map_sub, sub_add_cancel] using hdiff.add hbase
      have hJ_eval : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (i (z (χ k) : Y)) (i (v (χ k) : Y)))
          atTop (𝓝 (NormedSpace.dualityMap ℝ (i z₀) (i v₀))) := by
        have hJ_cont : Continuous (fun p : StrongDual ℝ X × X ↦ p.1 p.2) :=
          isBoundedBilinearMap_apply.continuous
        have hpair : Tendsto (fun k ↦
            (NormedSpace.dualityMap ℝ (i (z (χ k) : Y)), i (v (χ k) : Y))) atTop
            (𝓝 (NormedSpace.dualityMap ℝ (i z₀), i v₀)) := by
          rw [nhds_prod_eq]
          exact ((continuous_dualityMap.tendsto (i z₀)).comp
              (i.continuous.tendsto z₀ |>.comp hz_norm_χ)).prodMk
            (i.continuous.tendsto v₀ |>.comp hv_tend_χ)
        exact (hJ_cont.tendsto (NormedSpace.dualityMap ℝ (i z₀), i v₀)).comp hpair
      have hterm1 : Tendsto (fun k ↦
          (1 - t (χ k)) * F.hilbertInner (n (χ k))
            (f₁ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₁ (χ k))) (v (χ k)) +
          t (χ k) * F.hilbertInner (n (χ k))
            (f₂ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₂ (χ k))) (v (χ k)))
          atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.sub ht_χ).mul herr_sel1).add (ht_χ.mul herr_sel2)
      have hterm2 : Tendsto (fun k ↦
          (1 - t (χ k)) * xstar₁ (χ k) (i (v (χ k) : Y)) +
          t (χ k) * xstar₂ (χ k) (i (v (χ k) : Y)))
          atTop (𝓝 (xstar₀ (i v₀))) := by
        simpa [xstar₀, add_apply, smul_apply, smul_eq_mul] using
          ((tendsto_const_nhds.sub ht_χ).mul hx1_eval).add (ht_χ.mul hx2_eval)
      have hsum := (hterm1.add hterm2).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ε) atTop (𝓝 ε)).mul hJ_eval)
      rw [zero_add, ← smul_eq_mul, ← smul_apply, ← add_apply] at hsum
      exact Tendsto.congr (fun k ↦ (hid k).symm) hsum
    exact tendsto_nhds_unique (b := (0 : ℝ)) hlim_rhs hlim_zero
  exact ⟨z₀, hz₀_cl, zero_mem_perturbDuality_of_forall_eval_eq_zero hT hxstar₀_mem hzero_on_Y⟩

/-- **Boundary zero-free transfer and selection homotopy stability** (`main.tex` Lemma 2.1,
lines 204–210, and Equation (2.5), line 339): if
$0 \notin \mathrm{cl}\, T^\varepsilon(\partial D)$, there exist $N \in \mathbb{N}$ and $\delta > 0$
such that for all $n \ge N$, all Hilbert-norm selections $f_1, f_2$ of $T_n|_{Y_n}$ with scaled
tolerances $\varepsilon_1 \cdot \text{`filtrationScale`}\ F\ n < \delta$ and
$\varepsilon_2 \cdot \text{`filtrationScale`}\ F\ n < \delta$, and all $t \in [0, 1]$, the convex
combination $(1 - t)\tilde{T}^{(1)}_{n,\varepsilon_1} + t\tilde{T}^{(2)}_{n,\varepsilon_2}$ has
no zeros on $\partial D_n$. -/
theorem exists_threshold_regApproxMap_frontier_ne_zero
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D))) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ {ε₁ ε₂ : ℝ},
      ε₁ * filtrationScale F n < δ → ε₂ * filtrationScale F n < δ →
      ∀ {f₁ f₂ : F.subspace n → F.subspace n},
        IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) ε₁ f₁ →
        IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) ε₂ f₂ →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (F.slice n D),
          (1 - t) • regApproxMap F i n f₁ ε z + t • regApproxMap F i n f₂ ε z ≠ 0 := by
  by_contra! hall
  choose n hn ε₁ ε₂ hε₁_lt hε₂_lt f₁ f₂ hf₁ hf₂ t ht z hz hzero using
    fun k : ℕ ↦ hall k (1 / ((k : ℝ) + 1)) (by positivity)
  have hε₁_scale : Tendsto (fun k ↦ ε₁ k * filtrationScale F (n k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (hf₁ k).pos.le (filtrationScale_pos F (n k)).le)
      (fun k ↦ (hε₁_lt k).le)
  have hε₂_scale : Tendsto (fun k ↦ ε₂ k * filtrationScale F (n k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (hf₂ k).pos.le (filtrationScale_pos F (n k)).le)
      (fun k ↦ (hε₂_lt k).le)
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨z₀, hz₀_fr, hmem⟩ := exists_zero_mem_closure_of_regApproxMap_comb F hi hT hbdd
    hε (isBounded_frontier hDbdd)
    hn_top hε₁_scale hε₂_scale hf₁ hf₂ ht
    (fun k ↦ F.frontier_slice_subset (n k) hD (hz k))
    (fun z₁ ↦ by
      obtain ⟨w_seq, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₁
      exact ⟨fun k ↦ ⟨w_seq (n k), hw_mem (n k)⟩, hw_tend.comp hn_top,
        fun δ hδ ↦ Eventually.of_forall fun k ↦ by
          rw [hzero k, F.hilbertInner_zero_left]; exact hδ⟩)
    (fun v₁ ↦ by
      obtain ⟨v_seq, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₁
      exact ⟨fun k ↦ ⟨v_seq (n k), hv_mem (n k)⟩, hv_tend.comp hn_top,
        Tendsto.congr (fun k ↦ by rw [hzero k, F.hilbertInner_zero_left]) tendsto_const_nhds⟩)
  rw [isClosed_frontier.closure_eq] at hz₀_fr
  exact h0 (subset_closure (mem_setImage_iff.mpr ⟨z₀, hz₀_fr, hmem⟩))

/-- **Orthogonal suspension homotopy boundary non-vanishing** (`main.tex` Equation (2.8),
lines 383–423): for any orthogonal splitting $Y_{m+1} = \iota_m(Y_m) \oplus \ker P_m$, the convex
homotopy $(1 - t)\tilde{T}_{m+1,\varepsilon_{m+1}} + t S_{m+1,\varepsilon_{m+1}}$ has no zeros on
$\partial D_{m+1}$ for all sufficiently large $m$ and sufficiently small scaled tolerances. -/
theorem exists_threshold_orthHomotopy_frontier_ne_zero
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D)))
    (ι : ∀ m : ℕ, F.subspace m →L[ℝ] F.subspace (m + 1))
    (hι_val : ∀ (m : ℕ) (u : F.subspace m), ((ι m u : F.subspace (m + 1)) : Y) = (u : Y))
    (P : ∀ m : ℕ, F.subspace (m + 1) →L[ℝ] F.subspace m)
    (hPι : ∀ (m : ℕ) (u : F.subspace m), P m (ι m u) = u)
    (horth : ∀ (m : ℕ) (x y : F.subspace (m + 1)),
      F.hilbertInner (m + 1) (x - ι m (P m x)) (ι m (P m y)) = 0)
    (hres : ∀ (m : ℕ) {ε' : ℝ} {f : F.subspace (m + 1) → F.subspace (m + 1)},
      IsHilbertEpsSelection F (m + 1) (fun x ↦ F.approxMap i (m + 1) T x.1) ε' f →
      IsHilbertEpsSelection F m (fun u ↦ F.approxMap i m T u.1) ε' (fun u ↦ P m (f (ι m u)))) :
    ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ ∀ m ≥ M, ∀ {ε' : ℝ},
      ε' * filtrationScale F (m + 1) < δ → ε' * filtrationScale F m < δ →
      ∀ {f : F.subspace (m + 1) → F.subspace (m + 1)},
        IsHilbertEpsSelection F (m + 1) (fun x ↦ F.approxMap i (m + 1) T x.1) ε' f →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (F.slice (m + 1) D),
          (1 - t) • regApproxMap F i (m + 1) f ε z +
            t • (ι m (P m (regApproxMap F i (m + 1) f ε z)) + (z - ι m (P m z))) ≠ 0 := by
  by_contra! hall
  choose m hm ε' hε'_succ hε'_curr f hf t ht z hz hzero using
    fun k : ℕ ↦ hall k (1 / ((k : ℝ) + 1)) (by positivity)
  have hε'_succ_scale : Tendsto (fun k ↦ ε' k * filtrationScale F (m k + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (hf k).pos.le (filtrationScale_pos F (m k + 1)).le)
      (fun k ↦ (hε'_succ k).le)
  have hε'_curr_scale : Tendsto (fun k ↦ ε' k * filtrationScale F (m k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (hf k).pos.le (filtrationScale_pos F (m k)).le)
      (fun k ↦ (hε'_curr k).le)
  have hnot_one : ∀ᶠ k in atTop, t k ≠ 1 := by
    by_contra! hfreq
    obtain ⟨ρ, hρ, ht1⟩ := Filter.frequently_iff_seq_forall.mp hfreq
    let z' : ∀ k, F.subspace (m (ρ k)) := fun k ↦ P (m (ρ k)) (z (ρ k))
    have hz'_eq (k : ℕ) : ι (m (ρ k)) (z' k) = z (ρ k) := by
      have h0 := hzero (ρ k)
      rw [ht1 k, sub_self, zero_smul, zero_add, one_smul] at h0
      have hP0 : P (m (ρ k)) (regApproxMap F i (m (ρ k) + 1) (f (ρ k)) ε (z (ρ k))) = 0 := by
        have hP := congrArg (P (m (ρ k))) h0
        simpa [map_add, map_sub, hPι] using hP
      rw [hP0, map_zero, zero_add, sub_eq_zero] at h0
      exact h0.symm
    have hreg_z' (k : ℕ) :
        regApproxMap F i (m (ρ k))
          (fun u ↦ P (m (ρ k)) (f (ρ k) (ι (m (ρ k)) u))) ε (z' k) = 0 := by
      have h0 := hzero (ρ k)
      rw [ht1 k, sub_self, zero_smul, zero_add, one_smul] at h0
      have hP0 : P (m (ρ k)) (regApproxMap F i (m (ρ k) + 1) (f (ρ k)) ε (z (ρ k))) = 0 := by
        have hP := congrArg (P (m (ρ k))) h0
        simpa [map_add, map_sub, hPι] using hP
      rw [← hz'_eq k] at hP0
      have hJ : P (m (ρ k)) (F.approxDuality i (m (ρ k) + 1)
          ((ι (m (ρ k)) (z' k) : F.subspace (m (ρ k) + 1)) : Y)) =
          F.approxDuality i (m (ρ k)) ((z' k : F.subspace (m (ρ k))) : Y) := by
        rw [← sub_eq_zero, ← F.hilbertInner_self_eq_zero (m (ρ k))]
        set d := P (m (ρ k)) (F.approxDuality i (m (ρ k) + 1)
          ((ι (m (ρ k)) (z' k) : F.subspace (m (ρ k) + 1)) : Y)) -
          F.approxDuality i (m (ρ k)) ((z' k : F.subspace (m (ρ k))) : Y)
        have horth2 := horth (m (ρ k)) (F.approxDuality i (m (ρ k) + 1)
          ((ι (m (ρ k)) (z' k) : F.subspace (m (ρ k) + 1)) : Y)) (ι (m (ρ k)) d)
        rw [hPι (m (ρ k)) d, F.hilbertInner_sub_left, sub_eq_zero,
          F.hilbertInner_approxDuality, hι_val, hι_val] at horth2
        have horth3 : F.hilbertInner (m (ρ k)) d d =
            F.hilbertInner (m (ρ k)) (P (m (ρ k)) (F.approxDuality i (m (ρ k) + 1)
              ((ι (m (ρ k)) (z' k) : F.subspace (m (ρ k) + 1)) : Y))) d -
            F.hilbertInner (m (ρ k)) (F.approxDuality i (m (ρ k)) (z' k : Y)) d := by
          simp [d, F.hilbertInner_sub_left]
        rw [horth3, F.hilbertInner_approxDuality]
        have hisom : ∀ u v : F.subspace (m (ρ k)),
            F.hilbertInner (m (ρ k)) u v =
              F.hilbertInner (m (ρ k) + 1) (ι (m (ρ k)) u) (ι (m (ρ k)) v) := by
          intro u v
          rw [F.hilbertInner_def, F.hilbertInner_def]
          change inner ℝ (((F.subspaceEquiv (m (ρ k))).symm u : F.H))
            (((F.subspaceEquiv (m (ρ k))).symm v : F.H)) =
            inner ℝ (((F.subspaceEquiv (m (ρ k) + 1)).symm (ι (m (ρ k)) u) : F.H))
              (((F.subspaceEquiv (m (ρ k) + 1)).symm (ι (m (ρ k)) v) : F.H))
          congr 1 <;> exact F.injective_embed (by
            rw [F.embed_coe_subspaceEquiv_symm, F.embed_coe_subspaceEquiv_symm, hι_val])
        rw [hisom _ d, hι_val, ← horth2, sub_self]
      simpa [regApproxMap_apply, map_add, map_smul, hJ] using hP0
    have hm_ρ : Tendsto (fun k ↦ m (ρ k)) atTop atTop :=
      (tendsto_atTop_mono hm tendsto_id).comp hρ
    obtain ⟨z₀, hz₀_fr, hmem⟩ := exists_zero_mem_closure_of_regApproxMap_comb F hi hT hbdd
      hε (isBounded_frontier hDbdd) hm_ρ
      (hε'_curr_scale.comp hρ) (hε'_curr_scale.comp hρ)
      (fun k ↦ hres (m (ρ k)) (hf (ρ k))) (fun k ↦ hres (m (ρ k)) (hf (ρ k)))
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (fun k ↦ by
        rw [← hι_val (m (ρ k)) (z' k), hz'_eq k]
        exact F.frontier_slice_subset (m (ρ k) + 1) hD (hz (ρ k)))
      (fun z₁ ↦ by
        obtain ⟨w_seq, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₁
        exact ⟨fun k ↦ ⟨w_seq (m (ρ k)), hw_mem (m (ρ k))⟩, hw_tend.comp hm_ρ,
          fun δ hδ ↦ Eventually.of_forall fun k ↦ by
            rw [sub_self, zero_smul, zero_add, one_smul, hreg_z' k, F.hilbertInner_zero_left]
            exact hδ⟩)
      (fun v₁ ↦ by
        obtain ⟨v_seq, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₁
        exact ⟨fun k ↦ ⟨v_seq (m (ρ k)), hv_mem (m (ρ k))⟩, hv_tend.comp hm_ρ,
          Tendsto.congr (fun k ↦ by
            rw [sub_self, zero_smul, zero_add, one_smul, hreg_z' k, F.hilbertInner_zero_left])
            tendsto_const_nhds⟩)
    rw [isClosed_frontier.closure_eq] at hz₀_fr
    exact h0 (subset_closure (mem_setImage_iff.mpr ⟨z₀, hz₀_fr, hmem⟩))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hnot_one
  let m' : ℕ → ℕ := fun k ↦ m (k + K) + 1
  have hshiftK : Tendsto (fun k : ℕ ↦ k + K) atTop atTop :=
    Filter.tendsto_add_atTop_nat K
  have hm_shift : Tendsto (fun k ↦ m (k + K)) atTop atTop :=
    (tendsto_atTop_mono hm tendsto_id).comp hshiftK
  have hm' : Tendsto m' atTop atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp hm_shift
  have hg_rel (k : ℕ) :
      regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)) =
        -(t (k + K) / (1 - t (k + K))) •
          (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) := by
    have h0 := hzero (k + K)
    have h1t_ne : 1 - t (k + K) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hK (k + K) (Nat.le_add_left K k)))
    have hP0 : P (m (k + K)) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) = 0 := by
      have hP := congrArg (P (m (k + K))) h0
      have hsum : (1 - t (k + K)) + t (k + K) = 1 := sub_add_cancel 1 _
      have hP' : ((1 - t (k + K)) + t (k + K)) •
          P (m (k + K)) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) = 0 := by
        rw [add_smul]
        simpa [map_add, map_smul, map_sub, hPι] using hP
      rwa [hsum, one_smul] at hP'
    rw [hP0, map_zero, zero_add] at h0
    have h1 : (1 - t (k + K)) • regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)) =
        -(t (k + K) • (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K))))) :=
      eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg ((1 - t (k + K))⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ h1t_ne, one_smul, smul_neg, smul_smul,
      ← div_eq_inv_mul, ← neg_smul] at h2
    exact h2
  obtain ⟨z₀, hz₀_fr, hmem⟩ := exists_zero_mem_closure_of_regApproxMap_comb F hi hT hbdd
    hε (isBounded_frontier hDbdd) hm'
    (hε'_succ_scale.comp hshiftK)
    (hε'_succ_scale.comp hshiftK)
    (fun k ↦ hf (k + K)) (fun k ↦ hf (k + K))
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (fun k ↦ F.frontier_slice_subset (m' k) hD (hz (k + K)))
    (fun z₁ ↦ by
      obtain ⟨w_seq, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₁
      let w_lift : ∀ k, F.subspace (m' k) :=
        fun k ↦ ι (m (k + K)) ⟨w_seq (m (k + K)), hw_mem (m (k + K))⟩
      refine ⟨w_lift, ?_, fun δ hδ ↦ ?_⟩
      · refine (hw_tend.comp hm_shift).congr fun k ↦ ?_
        exact (hι_val (m (k + K)) ⟨w_seq (m (k + K)), hw_mem (m (k + K))⟩).symm
      · refine Eventually.of_forall fun k ↦ ?_
        rw [sub_self, zero_smul, zero_add, one_smul, hg_rel k, F.hilbertInner_smul_left]
        have horth_w : F.hilbertInner (m' k)
            (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) (w_lift k) = 0 := by
          have h := horth (m (k + K)) (z (k + K)) (w_lift k)
          rwa [hPι] at h
        have horth_p : F.hilbertInner (m' k)
            (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K))))
            (ι (m (k + K)) (P (m (k + K)) (z (k + K)))) = 0 :=
          horth (m (k + K)) (z (k + K)) (z (k + K))
        have hsplit : F.hilbertInner (m' k)
            (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) (z (k + K) - w_lift k) =
            F.hilbertInner (m' k)
              (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K))))
              (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) := by
          have hvec : z (k + K) - w_lift k =
              (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) +
                (ι (m (k + K)) (P (m (k + K)) (z (k + K))) - w_lift k) := by abel
          rw [hvec, F.hilbertInner_add_right, add_eq_left, F.hilbertInner_sub_right, horth_p,
            horth_w, sub_zero]
        rw [hsplit, F.hilbertInner_self_eq_hilbertNorm_sq]
        have hc_nn : 0 ≤ t (k + K) / (1 - t (k + K)) :=
          div_nonneg (ht (k + K)).1 (sub_nonneg.mpr (ht (k + K)).2)
        have hnonpos : -(t (k + K) / (1 - t (k + K))) *
            F.hilbertNorm (m' k)
              (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg (F.hilbertNorm (m' k)
            (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))))]
        exact hnonpos.trans_lt hδ)
    (fun v₁ ↦ by
      obtain ⟨v_seq, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₁
      let v_lift : ∀ k, F.subspace (m' k) :=
        fun k ↦ ι (m (k + K)) ⟨v_seq (m (k + K)), hv_mem (m (k + K))⟩
      refine ⟨v_lift, ?_, ?_⟩
      · refine (hv_tend.comp hm_shift).congr fun k ↦ ?_
        exact (hι_val (m (k + K)) ⟨v_seq (m (k + K)), hv_mem (m (k + K))⟩).symm
      · refine Tendsto.congr (fun k ↦ ?_) tendsto_const_nhds
        rw [sub_self, zero_smul, zero_add, one_smul, hg_rel k, F.hilbertInner_smul_left]
        have horth_v : F.hilbertInner (m' k)
            (z (k + K) - ι (m (k + K)) (P (m (k + K)) (z (k + K)))) (v_lift k) = 0 := by
          have h := horth (m (k + K)) (z (k + K)) (v_lift k)
          rwa [hPι] at h
        rw [horth_v, mul_zero])
  rw [isClosed_frontier.closure_eq] at hz₀_fr
  exact h0 (subset_closure (mem_setImage_iff.mpr ⟨z₀, hz₀_fr, hmem⟩))

/-- **Fixed-$\varepsilon$ interior perturbation existence**: if
$0 \notin \mathrm{cl}\, T(\partial D)$, $0 \notin \mathrm{cl}\, T^\varepsilon(\partial D)$, and
finite-rank regularized approximations $\tilde{T}_{n_k, \varepsilon_{n_k}}$ admit zeros in
$D_{n_k}$ along $n_k \to \infty$, then there exists $z_\varepsilon \in D$ such that
$0 \in T^\varepsilon(z_\varepsilon)$. -/
theorem exists_mem_perturbDuality_of_eventually_exists_regApproxMap_zero
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0_eps : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D)))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ε_seq : ℕ → ℝ}
    (hε_scale : Tendsto (fun k ↦ ε_seq k * filtrationScale F (n k)) atTop (𝓝 0))
    {f_seq : ∀ k, F.subspace (n k) → F.subspace (n k)}
    (hf_seq : ∀ k, IsHilbertEpsSelection F (n k) (fun x ↦ F.approxMap i (n k) T x.1)
      (ε_seq k) (f_seq k))
    (hzeros : ∀ k, ∃ z ∈ F.slice (n k) D, regApproxMap F i (n k) (f_seq k) ε z = 0) :
    ∃ z_eps ∈ D, (0 : StrongDual ℝ X) ∈ perturbDuality i T ε z_eps := by
  choose z hzD hz0 using hzeros
  obtain ⟨z₀, hz₀_cl, hmem⟩ := exists_zero_mem_closure_of_regApproxMap_comb F hi hT hbdd
    hε hDbdd hn hε_scale hε_scale
    hf_seq hf_seq (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun k ↦ F.mem_slice_iff.mp (hzD k))
    (fun z₁ ↦ by
      obtain ⟨w_seq, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₁
      exact ⟨fun k ↦ ⟨w_seq (n k), hw_mem (n k)⟩, hw_tend.comp hn,
        fun δ hδ ↦ Eventually.of_forall fun k ↦ by
          rw [sub_self, zero_smul, zero_add, one_smul, hz0 k, F.hilbertInner_zero_left]
          exact hδ⟩)
    (fun v₁ ↦ by
      obtain ⟨v_seq, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₁
      exact ⟨fun k ↦ ⟨v_seq (n k), hv_mem (n k)⟩, hv_tend.comp hn,
        Tendsto.congr (fun k ↦ by
          rw [sub_self, zero_smul, zero_add, one_smul, hz0 k, F.hilbertInner_zero_left])
          tendsto_const_nhds⟩)
  have hz₀_not_fr : z₀ ∉ frontier D := fun hfr ↦
    h0_eps (subset_closure (mem_setImage_iff.mpr ⟨z₀, hfr, hmem⟩))
  have hz₀_D : z₀ ∈ D := by
    have hmem_diff : z₀ ∈ closure D \ frontier D := ⟨hz₀_cl, hz₀_not_fr⟩
    rwa [closure_sdiff_frontier, hD.interior_eq] at hmem_diff
  exact ⟨z₀, hz₀_D, hmem⟩

/-- **Solvability extraction** (`main.tex` Theorem 2.5, lines 428–457): if
$0 \notin \mathrm{cl}\, T(\partial D)$ and for every $\varepsilon \in (0, \varepsilon_0)$ there
exists $z_\varepsilon \in D$ with $0 \in T^\varepsilon(z_\varepsilon)$, then there exists
$y \in D$ with $0 \in T(y)$. -/
theorem exists_mem_zero_mem_of_forall_pos_exists_perturbDuality
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D)))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsol : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ z_eps ∈ D, (0 : StrongDual ℝ X) ∈ perturbDuality i T ε z_eps) :
    ∃ y ∈ D, (0 : StrongDual ℝ X) ∈ T y := by
  let eps_seq : ℕ → ℝ := fun k ↦ min (ε₀ / 2) (1 / ((k : ℝ) + 1))
  have heps_pos (k : ℕ) : 0 < eps_seq k := lt_min (half_pos hε₀) (by positivity)
  have heps_lt (k : ℕ) : eps_seq k < ε₀ :=
    (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have heps_tend : Tendsto eps_seq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ (heps_pos k).le) (fun _ ↦ min_le_right _ _)
  choose z hzD hz_mem using fun k ↦ hsol (eps_seq k) (heps_pos k) (heps_lt k)
  obtain ⟨z₀, φ, hφ, hz_weak⟩ :=
    exists_subseq_tendsto_weak_of_bounded_uniformConvex
      (hDbdd.subset (Set.range_subset_iff.mpr hzD))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
  let M := max R 0
  have hz_norm (k : ℕ) : ‖z k‖ ≤ M := by
    have h1 : ‖z k‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hzD k)
    exact h1.trans (le_max_left R 0)
  have hxstar_mem (k : ℕ) : -(eps_seq k • NormedSpace.dualityMap ℝ (i (z k))) ∈ T (z k) := by
    have h := mem_perturbDuality_iff.mp (hz_mem k)
    rwa [zero_sub] at h
  have hxstar_tend : Tendsto (fun k ↦ -(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k)))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun k ↦ eps_seq (φ k) * (‖i‖ * M)) atTop (𝓝 0) := by
      simpa using (heps_tend.comp hφ.tendsto_atTop).mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hlim (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (heps_pos _).le, NormedSpace.norm_dualityMap]
    exact mul_le_mul_of_nonneg_left
      ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz_norm _) (norm_nonneg i)))
      (heps_pos _).le
  have hz₀_mem : (0 : StrongDual ℝ X) ∈ T z₀ := by
    refine (isMaximalMonotoneAlong_iff.mp hT).1.2 fun y ystar hystar ↦ ?_
    have hseq_nonneg (k : ℕ) :
        0 ≤ (ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k))))))
          (i (y - z (φ k))) :=
      hT.isMonotoneAlong hystar (hxstar_mem (φ k))
    have hlim_pair : Tendsto (fun k ↦
        (ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k))))))
          (i (y - z (φ k)))) atTop (𝓝 ((ystar - 0) (i (y - z₀)))) := by
      have hf_tend : Tendsto (fun k ↦
          ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k))))))
          atTop (𝓝 (ystar - 0)) := tendsto_const_nhds.sub hxstar_tend
      have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (i (y - z (φ k)))) atTop
          (𝓝 (toWeakSpace ℝ X (i (y - z₀)))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro g
        have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak (g.comp i)
        simpa only [ContinuousLinearMap.comp_apply, map_sub] using
          tendsto_const_nhds.sub hev
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hδ2 : 0 < δ / 2 := by positivity
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hf_tend) (δ / (2 * (‖i‖ * (‖y‖ + M) + 1)))
        (div_pos hδ (by positivity))
      have heval : Tendsto (fun k ↦ (ystar - 0) (i (y - z (φ k)))) atTop
          (𝓝 ((ystar - 0) (i (y - z₀)))) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (ystar - 0)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp heval) (δ / 2) hδ2
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hn1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
      have hn2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
      rw [dist_eq_norm] at hn1
      rw [Real.dist_eq] at hn2 ⊢
      have hbound : |((ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k)))))) -
          (ystar - 0)) (i (y - z (φ k)))| < δ / 2 := by
        have h1 : ‖i (y - z (φ k))‖ ≤ ‖i‖ * (‖y‖ + M) + 1 := by
          calc
            ‖i (y - z (φ k))‖ ≤ ‖i‖ * ‖y - z (φ k)‖ := i.le_opNorm _
            _ ≤ ‖i‖ * (‖y‖ + ‖z (φ k)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg i)
            _ ≤ ‖i‖ * (‖y‖ + M) :=
              mul_le_mul_of_nonneg_left (by linarith [hz_norm (φ k)]) (norm_nonneg i)
            _ ≤ ‖i‖ * (‖y‖ + M) + 1 := le_add_of_nonneg_right zero_le_one
        have h2 : |((ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k)))))) -
            (ystar - 0)) (i (y - z (φ k)))| <
            (δ / (2 * (‖i‖ * (‖y‖ + M) + 1))) * (‖i‖ * (‖y‖ + M) + 1) := by
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans_lt ?_
          exact mul_lt_mul_of_nonneg_of_pos hn1 h1 (norm_nonneg _) (by positivity)
        have h3 : (δ / (2 * (‖i‖ * (‖y‖ + M) + 1))) * (‖i‖ * (‖y‖ + M) + 1) = δ / 2 := by
          have hpos : ‖i‖ * (‖y‖ + M) + 1 ≠ 0 := by positivity
          field_simp [hpos]
        linarith
      have htri : |(ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k))))))
          (i (y - z (φ k))) - (ystar - 0) (i (y - z₀))| ≤
          |((ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k)))))) - (ystar - 0))
            (i (y - z (φ k)))| + |(ystar - 0) (i (y - z (φ k))) - (ystar - 0) (i (y - z₀))| := by
        simpa [sub_apply] using
          abs_sub_le
            ((ystar - (-(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k))))))
              (i (y - z (φ k))))
            ((ystar - 0) (i (y - z (φ k))))
            ((ystar - 0) (i (y - z₀)))
      linarith
    have hnonneg := ge_of_tendsto' hlim_pair hseq_nonneg
    simpa using hnonneg
  have hJ_nonpos (k : ℕ) :
      NormedSpace.dualityMap ℝ (i (z (φ k))) (i (z (φ k) - z₀)) ≤ 0 := by
    have hmono := hT.isMonotoneAlong hz₀_mem (hxstar_mem (φ k))
    have hdecomp : (0 - -(eps_seq (φ k) • NormedSpace.dualityMap ℝ (i (z (φ k)))))
        (i (z₀ - z (φ k))) =
        -(eps_seq (φ k) * NormedSpace.dualityMap ℝ (i (z (φ k))) (i (z (φ k) - z₀))) := by
      have hneg : z₀ - z (φ k) = -(z (φ k) - z₀) := (neg_sub (z (φ k)) z₀).symm
      rw [hneg, map_neg, map_neg]
      simp only [zero_sub, neg_neg, smul_apply, smul_eq_mul]
    rw [hdecomp] at hmono
    have hprod_nonpos :
        eps_seq (φ k) * NormedSpace.dualityMap ℝ (i (z (φ k))) (i (z (φ k) - z₀)) ≤ 0 := by
      linarith
    exact nonpos_of_mul_nonpos_right hprod_nonpos (heps_pos (φ k))
  have hi_tend : Tendsto (fun k ↦ i (z (φ k))) atTop (𝓝 (i z₀)) :=
    tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt i hz_weak
      (fun δ hδ ↦ Eventually.of_forall fun k ↦ (hJ_nonpos k).trans_lt hδ)
  have hz_norm_tend : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 z₀) :=
    hi.tendsto_of_tendsto_map hi_tend
  have hz₀_cl : z₀ ∈ closure D :=
    mem_closure_of_tendsto hz_norm_tend (Eventually.of_forall fun k ↦ hzD (φ k))
  have hz₀_not_fr : z₀ ∉ frontier D := fun hfr ↦
    h0 (subset_closure (mem_setImage_iff.mpr ⟨z₀, hfr, hz₀_mem⟩))
  have hz₀_D : z₀ ∈ D := by
    have hmem_diff : z₀ ∈ closure D \ frontier D := ⟨hz₀_cl, hz₀_not_fr⟩
    rwa [closure_sdiff_frontier, hD.interior_eq] at hmem_diff
  exact ⟨z₀, hz₀_D, hz₀_mem⟩

end SequentialLimitEngine

end Papers.arxiv_1805_07335

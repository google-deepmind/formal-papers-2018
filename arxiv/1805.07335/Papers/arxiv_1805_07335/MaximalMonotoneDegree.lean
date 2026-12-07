module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.DegreeTheory

import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Maximal Monotone Topological Degree, Normalization, and Solvability

Stabilized finite-rank degree and solvability theorem (`arXiv:1805.07335v2`, Section 2):

1. **Eventual constancy of finite-rank Brouwer degrees**
   (`eventually_constant_finiteDimBrouwerDegree`,
   `regularizedMaximalMonotoneDegree`): combines same-level selection homotopy invariance with
   stepwise dimensional stabilization (`stepwise_finiteDimBrouwerDegree_eq`) to define the
   stabilized degree $\deg(T + \varepsilon J \circ i, D, 0) \in \mathbb{Z}$.
2. **Maximal monotone topological degree** (`maximalMonotoneDegree`, `maximalMonotoneDegreeAt`,
   `main.tex` Definition 2.3, Equation (2.4), lines 311–325): proves stabilization as
   $\varepsilon \to 0^+$ when $0 \notin \mathrm{cl}\, T(\partial D)$, together with duality-map
   normalization $\deg(J, D, 0) = 1$ for $0 \in D$ (`maximalMonotoneDegree_dualityMap`).
3. **Solvability Theorem** (`exists_mem_zero_mem_of_maximalMonotoneDegree_ne_zero`,
   `main.tex` Theorem 2.5, lines 428–433):
   $\deg(T, D, 0) \neq 0 \implies \exists y \in D,\; 0 \in T(y)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 2:
- Definition 2.3 and Equation (2.4) (lines 311–325)
- Proposition 2.4 (stabilization in $n$, lines 327–423)
- Theorem 2.5 (solvability, lines 428–457)
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u v

/-! ### Private weak-compactness helpers -/

section WeakHelpers

private lemma exists_subseq_weak_uc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {u : ℕ → E} (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (z : E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := E)) (0 : E) R)
  obtain ⟨_, ⟨z, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦ ⟨u k, hR (Set.mem_range_self k), rfl⟩
  exact ⟨z, φ, hφ, hlim⟩

private lemma exists_subseq_weakDual_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {xstar : ℕ → StrongDual ℝ E} {C : ℝ} (hC : ∀ k, ‖xstar k‖ ≤ C) :
    ∃ (f : StrongDual ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ StrongDual.toWeakDual (xstar (φ k))) atTop
        (𝓝 (StrongDual.toWeakDual f)) := by
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl) (0 : StrongDual ℝ E) C)
  obtain ⟨_, ⟨f, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦
    ⟨xstar k, mem_closedBall_zero_iff.mpr (hC k), rfl⟩
  exact ⟨f, φ, hφ, tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
      (NormedSpace.inclusionInDoubleDual ℝ E x)⟩

end WeakHelpers

/-! ### Stabilization of finite-rank regularized Brouwer degrees -/

section DegreeStabilization

/-- **Eventual constancy of finite-rank Brouwer degrees** (`main.tex` Proposition 2.4,
lines 327–423): for $0 \notin \mathrm{cl}\, T^\varepsilon(\partial D)$, there exist
$N_0 \in \mathbb{N}$, $\delta_0 > 0$, and $d \in \mathbb{Z}$ such that $\tilde{T}_{n,\varepsilon'}$
is nonvanishing on $\partial D_n$ and $\deg_B(\tilde{T}_{n,\varepsilon'}, D_n, 0) = d$ for every
$n \ge N_0$, every $\varepsilon' > 0$ with
$\varepsilon' \cdot \text{`filtrationScale`}\ F\ n < \delta_0$, and every Hilbert-norm
$\varepsilon'$-selection $f$ of $T_n$. -/
theorem eventually_constant_finiteDimBrouwerDegree
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D))) :
    ∃ (N₀ : ℕ) (δ₀ : ℝ) (d : ℤ), 0 < δ₀ ∧ ∀ n ≥ N₀, ∀ {ε' : ℝ},
      ε' * filtrationScale F n < δ₀ →
      ∀ {f : F.subspace n → F.subspace n},
        IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) ε' f →
        (∀ z ∈ frontier (F.slice n D), regApproxMap F i n f ε z ≠ 0) ∧
          finiteDimBrouwerDegree (regApproxMap F i n f ε) (F.slice n D) 0 = d := by
  obtain ⟨M₁, δ₁, hδ₁, hbase⟩ :=
    exists_threshold_regApproxMap_frontier_ne_zero F hi hT hbdd hD hDbdd hε h0
  obtain ⟨M₂, δ₂, hδ₂, hstep⟩ :=
    stepwise_finiteDimBrouwerDegree_eq F hi hT hbdd hD hDbdd hε h0
  let N₀ := max M₁ M₂
  let δ₀ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  let eps_ref (n : ℕ) : ℝ := δ₀ / (2 * filtrationScale F n)
  have heps_ref_pos (n : ℕ) : 0 < eps_ref n :=
    div_pos hδ₀ (mul_pos two_pos (filtrationScale_pos F n))
  have heps_ref_lt (n : ℕ) : eps_ref n * filtrationScale F n < δ₀ := by
    have hne : filtrationScale F n ≠ 0 := (filtrationScale_pos F n).ne'
    calc
      (δ₀ / (2 * filtrationScale F n)) * filtrationScale F n = δ₀ / 2 := by field_simp [hne]
      _ < δ₀ := half_lt_self hδ₀
  choose f_ref hf_ref_cont hf_ref_sel using fun n : ℕ ↦
    F.exists_approxMap_hilbertNorm_epsSelection (i := i) n hT hbdd (heps_ref_pos n)
  have hf_ref (n : ℕ) :
      IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) (eps_ref n) (f_ref n) :=
    isHilbertEpsSelection_iff.mpr ⟨hf_ref_cont n, hf_ref_sel n⟩
  have hsame (n : ℕ) (hn : n ≥ N₀) {ε' : ℝ} (hε' : ε' * filtrationScale F n < δ₀)
      {f : F.subspace n → F.subspace n}
      (hf : IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) ε' f) :
      finiteDimBrouwerDegree (regApproxMap F i n f ε) (F.slice n D) 0 =
        finiteDimBrouwerDegree (regApproxMap F i n (f_ref n) ε) (F.slice n D) 0 := by
    let H : ℝ → F.subspace n → F.subspace n :=
      fun t z ↦ (1 - t) • regApproxMap F i n (f_ref n) ε z + t • regApproxMap F i n f ε z
    have hH_cont : Continuous (Function.uncurry H) :=
      (((continuous_const.sub continuous_fst).smul
        ((continuous_regApproxMap F i n (hf_ref_cont n) ε).comp continuous_snd)).add
        (continuous_fst.smul
          ((continuous_regApproxMap F i n (isHilbertEpsSelection_iff.mp hf).1 ε).comp
            continuous_snd)))
    have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice n D) (fun _ ↦ 0) :=
      ⟨F.isOpen_slice n hD, F.isBounded_slice n hDbdd, hH_cont.continuousOn, continuousOn_const,
        fun t ht ⟨z, hz, hHz⟩ ↦ hbase n ((le_max_left M₁ M₂).trans hn)
          ((heps_ref_lt n).trans_le (min_le_left δ₁ δ₂))
          (hε'.trans_le (min_le_left δ₁ δ₂)) (hf_ref n) hf t ht z hz hHz⟩
    have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = regApproxMap F i n f ε := by ext z; simp [H]
    have hH0 : H 0 = regApproxMap F i n (f_ref n) ε := by ext z; simp [H]
    rw [hH1, hH0] at hinv
    exact hinv
  have hconst_ref (n : ℕ) (hn : n ≥ N₀) :
      finiteDimBrouwerDegree (regApproxMap F i n (f_ref n) ε) (F.slice n D) 0 =
        finiteDimBrouwerDegree (regApproxMap F i N₀ (f_ref N₀) ε) (F.slice N₀ D) 0 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hstep m ((le_max_right M₁ M₂).trans hm)
        ((heps_ref_lt m).trans_le (min_le_right δ₁ δ₂))
        ((heps_ref_lt (m + 1)).trans_le (min_le_right δ₁ δ₂))
        (hf_ref m) (hf_ref (m + 1)), ih]
  refine ⟨N₀, δ₀, finiteDimBrouwerDegree (regApproxMap F i N₀ (f_ref N₀) ε) (F.slice N₀ D) 0,
    hδ₀, fun n hn {ε'} hε' {f} hf ↦ ⟨fun z hz ↦ ?_, ?_⟩⟩
  · have h1 := hbase n ((le_max_left M₁ M₂).trans hn)
      (hε'.trans_le (min_le_left δ₁ δ₂)) (hε'.trans_le (min_le_left δ₁ δ₂))
      hf hf 0 ⟨le_rfl, zero_le_one⟩ z hz
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h1
  · rw [hsame n hn hε' hf, hconst_ref n hn]

/-- Regularized maximal monotone degree $\deg(T + \varepsilon J \circ i, D, 0) \in \mathbb{Z}$,
defined as the stabilized value of $\deg_B(\tilde{T}_{n,\varepsilon'}, D_n, 0)$ for large $n$ and
small $\varepsilon' \cdot \text{`filtrationScale`}\ F\ n$. -/
noncomputable def regularizedMaximalMonotoneDegree
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X))
    (D : Set Y) (ε : ℝ) : ℤ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : IsBoundedBelowCLM i ∧ IsMaximalMonotoneAlong i T ∧ IsLocallyBoundedMap T ∧
        IsOpen D ∧ Bornology.IsBounded D ∧ 0 < ε ∧
        (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D)) ↦
      (eventually_constant_finiteDimBrouwerDegree F h.1 h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
        h.2.2.2.2.2.2).choose_spec.choose_spec.choose)
    (fun _ ↦ 0)

/-- Identification of `regularizedMaximalMonotoneDegree F i T D ε` with the finite-rank Brouwer
degree $\deg_B(\tilde{T}_{n,\varepsilon'}, D_n, 0)$ for sufficiently large $n$ and small scaled
tolerance $\varepsilon' \cdot \text{`filtrationScale`}\ F\ n$. -/
theorem eventually_eq_regularizedMaximalMonotoneDegree
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D))) :
    ∃ (N₀ : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ n ≥ N₀, ∀ {ε' : ℝ},
      ε' * filtrationScale F n < δ₀ →
      ∀ {f : F.subspace n → F.subspace n},
        IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) ε' f →
        (∀ z ∈ frontier (F.slice n D), regApproxMap F i n f ε z ≠ 0) ∧
          finiteDimBrouwerDegree (regApproxMap F i n f ε) (F.slice n D) 0 =
            regularizedMaximalMonotoneDegree F i T D ε := by
  classical
  have hcond : IsBoundedBelowCLM i ∧ IsMaximalMonotoneAlong i T ∧ IsLocallyBoundedMap T ∧
      IsOpen D ∧ Bornology.IsBounded D ∧ 0 < ε ∧
      (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D)) :=
    ⟨hi, hT, hbdd, hD, hDbdd, hε, h0⟩
  rw [regularizedMaximalMonotoneDegree, dite_eq_left hcond]
  have hex := eventually_constant_finiteDimBrouwerDegree F hi hT hbdd hD hDbdd hε h0
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose_spec.1,
    hex.choose_spec.choose_spec.choose_spec.2⟩

/-- Independence of `regularizedMaximalMonotoneDegree F i T D ε` from
$\varepsilon \in (0, \varepsilon_0]$ whenever $0 \notin \mathrm{cl}\, T^s(\partial D)$ for all
$s \in (0, \varepsilon_0]$. -/
theorem regularizedMaximalMonotoneDegree_eq_of_forall_Ioc
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε₀ : ℝ} (hgap : ∀ s ∈ Set.Ioc (0 : ℝ) ε₀,
      (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T s) (frontier D)))
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ∈ Set.Ioc (0 : ℝ) ε₀) (hε₂ : ε₂ ∈ Set.Ioc (0 : ℝ) ε₀) :
    regularizedMaximalMonotoneDegree F i T D ε₁ =
      regularizedMaximalMonotoneDegree F i T D ε₂ := by
  have hhom : ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ M, ∀ {ε' : ℝ},
      ε' * filtrationScale F n < δ →
      ∀ {f : F.subspace n → F.subspace n},
        IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) ε' f →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (F.slice n D),
          (1 - t) • regApproxMap F i n f ε₁ z + t • regApproxMap F i n f ε₂ z ≠ 0 := by
    by_contra! hall
    choose n hn ε' hε'_lt f hf t ht z hz hzero using
      fun k : ℕ ↦ hall k (1 / ((k : ℝ) + 1)) (by positivity)
    have hε'_pos (k : ℕ) : 0 < ε' k := (hf k).pos
    have hε'_scale : Tendsto (fun k ↦ ε' k * filtrationScale F (n k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun k ↦ mul_nonneg (hε'_pos k).le (filtrationScale_pos F (n k)).le)
        (fun k ↦ (hε'_lt k).le)
    have hε'_zero : Tendsto ε' atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε'_scale
        (fun k ↦ (hε'_pos k).le)
        (fun k ↦ le_mul_of_one_le_right (hε'_pos k).le (one_le_filtrationScale F (n k)))
    have hfr_bdd : Bornology.IsBounded (frontier D) := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
      exact (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
        ⟨R, fun _ hx ↦ Metric.isClosed_closedBall.closure_subset_iff.mpr hR
          (frontier_subset_closure hx)⟩
    have hz_fr (k : ℕ) : (z k : Y) ∈ frontier D := F.frontier_slice_subset (n k) hD (hz k)
    obtain ⟨z₀, φ₁, hφ₁, hz_weak⟩ := exists_subseq_weak_uc
      (hfr_bdd.subset (Set.range_subset_iff.mpr hz_fr))
    obtain ⟨t₀, ht₀, φ₂, hφ₂, ht_tend⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ ht (φ₁ k))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ : StrictMono ψ := hφ₁.comp hφ₂
    have hn_ψ : Tendsto (fun k ↦ n (ψ k)) atTop atTop :=
      (tendsto_atTop_mono hn tendsto_id).comp hψ.tendsto_atTop
    have hz_weak_ψ :
        Tendsto (fun k ↦ toWeakSpace ℝ Y ((z (ψ k) : Y))) atTop (𝓝 (toWeakSpace ℝ Y z₀)) :=
      hz_weak.comp hφ₂.tendsto_atTop
    let s_seq (k : ℕ) : ℝ := (1 - t k) * ε₁ + t k * ε₂
    let s₀ : ℝ := (1 - t₀) * ε₁ + t₀ * ε₂
    have hs_mem : s₀ ∈ Set.Ioc (0 : ℝ) ε₀ := by
      refine ⟨?_, ?_⟩
      · by_cases ht0 : t₀ = 0
        · dsimp [s₀]; rw [ht0]; simpa using hε₁.1
        · have ht_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht0)
          have h1 : 0 ≤ (1 - t₀) * ε₁ := mul_nonneg (sub_nonneg.mpr ht₀.2) hε₁.1.le
          have h2 : 0 < t₀ * ε₂ := mul_pos ht_pos hε₂.1
          linarith
      · have h1 : (1 - t₀) * ε₁ ≤ (1 - t₀) * ε₀ :=
          mul_le_mul_of_nonneg_left hε₁.2 (sub_nonneg.mpr ht₀.2)
        have h2 : t₀ * ε₂ ≤ t₀ * ε₀ := mul_le_mul_of_nonneg_left hε₂.2 ht₀.1
        linarith
    have hs_tend : Tendsto (fun k ↦ s_seq (ψ k)) atTop (𝓝 s₀) :=
      ((tendsto_const_nhds.sub ht_tend).mul tendsto_const_nhds).add
        (ht_tend.mul tendsto_const_nhds)
    have hzero' (k : ℕ) : regApproxMap F i (n k) (f k) (s_seq k) (z k) = 0 := by
      have hcomb : (1 - t k) • regApproxMap F i (n k) (f k) ε₁ (z k) +
          t k • regApproxMap F i (n k) (f k) ε₂ (z k) =
          regApproxMap F i (n k) (f k) (s_seq k) (z k) := by
        simp only [regApproxMap_apply, s_seq]
        ext
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, add_smul, smul_add, smul_smul]
        have ht_sum : (1 - t k) + t k = 1 := sub_add_cancel 1 _
        have h1 : (1 - t k) • (f k (z k) : Y) +
            ((1 - t k) * ε₁) • (F.approxDuality i (n k) (z k : Y) : Y) +
            (t k • (f k (z k) : Y) + (t k * ε₂) • (F.approxDuality i (n k) (z k : Y) : Y)) =
            ((1 - t k) + t k) • (f k (z k) : Y) +
              ((1 - t k) * ε₁ + t k * ε₂) • (F.approxDuality i (n k) (z k : Y) : Y) := by
          rw [add_smul, add_smul]; abel
        rw [h1, ht_sum, one_smul, add_smul]
      rw [← hcomb]; exact hzero k
    choose u_sel z_sel hx_sel hu_dist hf_dist using
      fun k ↦ (isHilbertEpsSelection_iff.mp (hf k)).2 (z k)
    choose xstar hxstar_mem hxstar_eq using hx_sel
    obtain ⟨Rs, hRs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hfr_bdd
    let R₀ := max Rs 0
    have hz_norm (k : ℕ) : ‖(z k : Y)‖ ≤ R₀ := by
      have h1 : ‖(z k : Y)‖ ≤ Rs := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRs (hz_fr k)
      exact h1.trans (le_max_left Rs 0)
    have hu_norm_diff (k : ℕ) : ‖(u_sel k : Y) - (z k : Y)‖ ≤ ‖F.embed‖ * ε' k := by
      rw [← Submodule.coe_sub]
      refine (F.norm_le_opNorm_embed_mul_hilbertNorm (n k) (u_sel k - z k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F.embed)
      rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
      exact (hu_dist k).le
    have hu_diff_ψ : Tendsto (fun k ↦ (u_sel (ψ k) : Y) - (z (ψ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (ψ k)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
          (𝓝 ‖F.embed‖)).mul (hε'_zero.comp hψ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun k ↦ hu_norm_diff (ψ k))
    obtain ⟨w_raw, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₀
    let w : ∀ k, F.subspace (n k) := fun k ↦ ⟨w_raw (n k), hw_mem (n k)⟩
    have hw_tend_ψ : Tendsto (fun k ↦ (w (ψ k) : Y)) atTop (𝓝 z₀) := hw_tend.comp hn_ψ
    have hw_bdd : ∃ Rw : ℝ, 0 ≤ Rw ∧ ∀ k, ‖(w k : Y)‖ ≤ Rw := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hw_tend.comp
        (tendsto_atTop_mono hn tendsto_id))) 1 zero_lt_one
      let Mw := max ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun j ↦ ‖(w j : Y)‖)) (‖z₀‖ + 1)
      refine ⟨Mw, by positivity, fun k ↦ ?_⟩
      by_cases hk : k ≤ N
      · exact (Finset.le_sup' (fun j ↦ ‖(w j : Y)‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
      · have h1 := hN k (by omega); rw [dist_eq_norm] at h1
        calc
          ‖(w k : Y)‖ ≤ ‖(w k : Y) - z₀‖ + ‖z₀‖ := by simpa using norm_add_le ((w k : Y) - z₀) z₀
          _ ≤ 1 + ‖z₀‖ := add_le_add h1.le le_rfl
          _ ≤ Mw := (by linarith : 1 + ‖z₀‖ ≤ ‖z₀‖ + 1).trans (le_max_right _ _)
    obtain ⟨Rw, hRw0, hRw⟩ := hw_bdd
    have hJ_zw_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) < δ := by
      intro δ hδ
      have hεδ : 0 < s₀ * δ := mul_pos hs_mem.1 hδ
      have hεδ2 : 0 < s₀ * δ / 2 := by positivity
      have hs_diff : Tendsto (fun k ↦ (s₀ - s_seq (ψ k)) * (‖i‖ * R₀ * (‖i‖ * (R₀ + Rw))))
          atTop (𝓝 0) := by
        have hsub : Tendsto (fun k ↦ s₀ - s_seq (ψ k)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ s₀) atTop (𝓝 s₀)).sub hs_tend
        simpa using hsub.mul tendsto_const_nhds
      have h1 := tendsto_monotone_approx_shift_lower_bound hT hz_weak_ψ hu_diff_ψ hw_tend_ψ
        (fun k ↦ hxstar_mem (ψ k)) (s₀ * δ / 2) hεδ2
      have h2 : ∀ᶠ k in atTop,
          ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) +
            |(s₀ - s_seq (ψ k)) * (‖i‖ * R₀ * (‖i‖ * (R₀ + Rw)))| < s₀ * δ / 2 := by
        have ht3 : Tendsto (fun k ↦ ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) +
            |(s₀ - s_seq (ψ k)) * (‖i‖ * R₀ * (‖i‖ * (R₀ + Rw)))|) atTop (𝓝 0) := by
          simpa using
            (Tendsto.mul (hε'_scale.comp hψ.tendsto_atTop)
              (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ R₀ + Rw) atTop (𝓝 (R₀ + Rw)))).add
              (tendsto_zero_iff_norm_tendsto_zero.mp hs_diff)
        filter_upwards [ht3.eventually (Iio_mem_nhds hεδ2)] with k hk using hk
      filter_upwards [h1, h2] with k hk1 hk2
      have hsel : |F.hilbertInner (n (ψ k))
          (f (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar (ψ k)))
          (z (ψ k) - w (ψ k))| ≤
          ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
        refine (F.abs_hilbertInner_le (n (ψ k)) _ _).trans ?_
        have hd : F.hilbertNorm (n (ψ k))
            (f (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar (ψ k))) ≤ ε' (ψ k) := by
          rw [hxstar_eq (ψ k)]; exact (hf_dist (ψ k)).le
        have hw_h : F.hilbertNorm (n (ψ k)) (z (ψ k) - w (ψ k)) ≤
            filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (ψ k)) _).trans ?_
          have hnorm : ‖z (ψ k) - w (ψ k)‖ ≤ R₀ + Rw := by
            change ‖(z (ψ k) : Y) - (w (ψ k) : Y)‖ ≤ R₀ + Rw
            exact (norm_sub_le _ _).trans (add_le_add (hz_norm (ψ k)) (hRw (ψ k)))
          have hsc : ‖((F.subspaceEquiv (n (ψ k))).symm :
              F.subspace (n (ψ k)) →L[ℝ] F.hilbertSubspace (n (ψ k)))‖ ≤
              filtrationScale F (n (ψ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc (by positivity))
        exact (mul_le_mul hd hw_h (F.hilbertNorm_nonneg _ _) (hε'_pos (ψ k)).le).trans_eq (by ring)
      have hJ_bound : |NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
          (i ((z (ψ k) : Y) - (w (ψ k) : Y)))| ≤ ‖i‖ * R₀ * (‖i‖ * (R₀ + Rw)) := by
        calc
          |NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y)))| ≤
              ‖NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))‖ *
                ‖i ((z (ψ k) : Y) - (w (ψ k) : Y))‖ :=
            (NormedSpace.dualityMap ℝ _).le_opNorm _
          _ = ‖i (z (ψ k) : Y)‖ * ‖i ((z (ψ k) : Y) - (w (ψ k) : Y))‖ := by
            rw [NormedSpace.norm_dualityMap]
          _ ≤ (‖i‖ * R₀) * (‖i‖ * (R₀ + Rw)) :=
            mul_le_mul ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz_norm (ψ k))
              (norm_nonneg i))) ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (add_le_add (hz_norm (ψ k)) (hRw (ψ k))))
                (norm_nonneg i))) (norm_nonneg _) (by positivity)
      have hJ_diff_bound : |(s₀ - s_seq (ψ k)) * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
          (i ((z (ψ k) : Y) - (w (ψ k) : Y)))| ≤
          |(s₀ - s_seq (ψ k)) * (‖i‖ * R₀ * (‖i‖ * (R₀ + Rw)))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖i‖ * R₀ * (‖i‖ * (R₀ + Rw)))]
        exact mul_le_mul_of_nonneg_left hJ_bound (abs_nonneg _)
      have hid := congrArg (fun x ↦ F.hilbertInner (n (ψ k)) x (z (ψ k) - w (ψ k))) (hzero' (ψ k))
      rw [F.hilbertInner_zero_left] at hid
      simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
        F.hilbertInner_approxDuality, Submodule.coe_sub] at hid
      have hsel1 := (abs_le.mp hsel).1
      simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual, Submodule.coe_sub] at hsel1
      have hJ_split : s₀ * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
            (i ((z (ψ k) : Y) - (w (ψ k) : Y))) =
          s_seq (ψ k) * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
            (i ((z (ψ k) : Y) - (w (ψ k) : Y))) +
          (s₀ - s_seq (ψ k)) * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
            (i ((z (ψ k) : Y) - (w (ψ k) : Y))) := by ring
      have heps_lt : s₀ * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
          (i ((z (ψ k) : Y) - (w (ψ k) : Y))) < s₀ * δ := by
        linarith [hid, hsel1, hJ_split, (abs_le.mp hJ_diff_bound).1,
          (abs_le.mp hJ_diff_bound).2, hk1, hk2]
      exact lt_of_mul_lt_mul_left heps_lt hs_mem.1.le
    have hJ_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - z₀)) < δ := by
      intro δ hδ
      have hδ2 : 0 < δ / 2 := by positivity
      have h1 := hJ_zw_upper (δ / 2) hδ2
      have h2 : ∀ᶠ k in atTop, ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) < δ / 2 := by
        have ht : Tendsto (fun k ↦ ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖)) atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖ * R₀) atTop (𝓝 (‖i‖ * R₀))).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend_ψ)))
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
          _ = ‖i (z (ψ k) : Y)‖ * ‖i ((w (ψ k) : Y) - z₀)‖ := by rw [NormedSpace.norm_dualityMap]
          _ ≤ (‖i‖ * R₀) * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) :=
            mul_le_mul ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz_norm (ψ k))
              (norm_nonneg i))) (i.le_opNorm _) (norm_nonneg _) (by positivity)
      linarith [(abs_le.mp htail).2]
    have hz_norm_tend : Tendsto (fun k ↦ (z (ψ k) : Y)) atTop (𝓝 z₀) :=
      hi.tendsto_of_tendsto_map
        (tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt i hz_weak_ψ hJ_upper)
    have hz₀_fr : z₀ ∈ frontier D :=
      isClosed_frontier.mem_of_tendsto hz_norm_tend (Eventually.of_forall fun k ↦ hz_fr (ψ k))
    have hu_norm_ψ : Tendsto (fun k ↦ (u_sel (ψ k) : Y)) atTop (𝓝 z₀) := by
      simpa using hu_diff_ψ.add hz_norm_tend
    obtain ⟨Cx, hCx0, hxstar_ψ⟩ :=
      exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hbdd hu_norm_ψ
        (fun k ↦ hxstar_mem (ψ k))
    have hreflX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := X)
    obtain ⟨f_lim, ρ, hρ, hf_wstar⟩ :=
      exists_subseq_weakDual_le hreflX hxstar_ψ
    let χ : ℕ → ℕ := ψ ∘ ρ
    have hχ : StrictMono χ := hψ.comp hρ
    have hz_norm_χ : Tendsto (fun k ↦ (z (χ k) : Y)) atTop (𝓝 z₀) :=
      hz_norm_tend.comp hρ.tendsto_atTop
    have hu_norm_χ : Tendsto (fun k ↦ (u_sel (χ k) : Y)) atTop (𝓝 z₀) := by
      have hdiff : Tendsto (fun k ↦ (u_sel (χ k) : Y) - (z (χ k) : Y)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (χ k)) atTop (𝓝 0) := by
          simpa using Tendsto.mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
            (hε'_zero.comp hχ.tendsto_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) (fun k ↦ hu_norm_diff (χ k))
      simpa using hdiff.add hz_norm_χ
    have hf_mem : f_lim ∈ T z₀ :=
      mem_of_tendsto_norm_of_tendsto_weakDual hT hu_norm_χ (fun k ↦ hxstar_mem (χ k)) hf_wstar
    have hzero_on_Y (v₀ : Y) : (f_lim + s₀ • NormedSpace.dualityMap ℝ (i z₀)) (i v₀) = 0 := by
      obtain ⟨v_raw, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₀
      let v : ∀ k, F.subspace (n k) := fun k ↦ ⟨v_raw (n k), hv_mem (n k)⟩
      have hv_tend_χ : Tendsto (fun k ↦ (v (χ k) : Y)) atTop (𝓝 v₀) :=
        (hv_tend.comp hn_ψ).comp hρ.tendsto_atTop
      have hv_bdd : ∃ Rv : ℝ, 0 ≤ Rv ∧ ∀ k, ‖(v k : Y)‖ ≤ Rv := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hv_tend.comp
          (tendsto_atTop_mono hn tendsto_id))) 1 zero_lt_one
        let Mv := max ((Finset.range (N + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun j ↦ ‖(v j : Y)‖)) (‖v₀‖ + 1)
        refine ⟨Mv, by positivity, fun k ↦ ?_⟩
        by_cases hk : k ≤ N
        · exact (Finset.le_sup' (fun j ↦ ‖(v j : Y)‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
        · have h1 := hN k (by omega); rw [dist_eq_norm] at h1
          calc
            ‖(v k : Y)‖ ≤ ‖(v k : Y) - v₀‖ + ‖v₀‖ := by simpa using norm_add_le ((v k : Y) - v₀) v₀
            _ ≤ 1 + ‖v₀‖ := add_le_add h1.le le_rfl
            _ ≤ Mv := (by linarith : 1 + ‖v₀‖ ≤ ‖v₀‖ + 1).trans (le_max_right _ _)
      obtain ⟨Rv, hRv0, hRv⟩ := hv_bdd
      have herr_sel : Tendsto (fun k ↦ F.hilbertInner (n (χ k))
          (f (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar (χ k))) (v (χ k)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ε' (χ k) * filtrationScale F (n (χ k)) * Rv)
            atTop (𝓝 0) := by
          simpa using Tendsto.mul (hε'_scale.comp hχ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        refine (F.abs_hilbertInner_le (n (χ k)) _ _).trans ?_
        have hd : F.hilbertNorm (n (χ k))
            (f (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar (χ k))) ≤ ε' (χ k) := by
          rw [hxstar_eq (χ k)]; exact (hf_dist (χ k)).le
        have hv : F.hilbertNorm (n (χ k)) (v (χ k)) ≤ filtrationScale F (n (χ k)) * Rv := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (χ k)) _).trans ?_
          have hsc : ‖((F.subspaceEquiv (n (χ k))).symm :
              F.subspace (n (χ k)) →L[ℝ] F.hilbertSubspace (n (χ k)))‖ ≤
              filtrationScale F (n (χ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc hRv0)
        exact (mul_le_mul hd hv (F.hilbertNorm_nonneg _ _) (hε'_pos (χ k)).le).trans_eq (by ring)
      have hx_eval :
          Tendsto (fun k ↦ xstar (χ k) (i (v (χ k) : Y))) atTop (𝓝 (f_lim (i v₀))) := by
        have hdiff : Tendsto (fun k ↦ xstar (χ k) (i ((v (χ k) : Y) - v₀))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hbound_lim :
              Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
            simpa using
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cx) atTop (𝓝 Cx)).mul
                ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                  (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend_χ)))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_
          rw [Real.norm_eq_abs]
          exact ((xstar (χ k)).le_opNorm _).trans
            (mul_le_mul (hxstar_ψ (ρ k)) (i.le_opNorm _) (norm_nonneg _) hCx0)
        have hbase : Tendsto (fun k ↦ xstar (χ k) (i v₀)) atTop (𝓝 (f_lim (i v₀))) :=
          (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hf_wstar) (i v₀)
        simpa [map_sub, sub_add_cancel] using hdiff.add hbase
      have hJ_eval :
          Tendsto (fun k ↦ s_seq (χ k) * NormedSpace.dualityMap ℝ (i (z (χ k) : Y)) (i (v (χ k)
            : Y)))
            atTop (𝓝 (s₀ * NormedSpace.dualityMap ℝ (i z₀) (i v₀))) := by
        have hJ_cont : Continuous (fun p : StrongDual ℝ X × X ↦ p.1 p.2) :=
          isBoundedBilinearMap_apply.continuous
        have hpair : Tendsto (fun k ↦
            (NormedSpace.dualityMap ℝ (i (z (χ k) : Y)), i (v (χ k) : Y))) atTop
            (𝓝 (NormedSpace.dualityMap ℝ (i z₀), i v₀)) := by
          rw [nhds_prod_eq]
          exact ((continuous_dualityMap.tendsto (i z₀)).comp
              (i.continuous.tendsto z₀ |>.comp hz_norm_χ)).prodMk
            (i.continuous.tendsto v₀ |>.comp hv_tend_χ)
        exact (hs_tend.comp hρ.tendsto_atTop).mul
          ((hJ_cont.tendsto (NormedSpace.dualityMap ℝ (i z₀), i v₀)).comp hpair)
      have hsum := (herr_sel.add hx_eval).add hJ_eval
      rw [zero_add, ← smul_eq_mul, ← smul_apply, ← add_apply] at hsum
      have hlim_rhs : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
          (𝓝 ((f_lim + s₀ • NormedSpace.dualityMap ℝ (i z₀)) (i v₀))) := by
        refine Tendsto.congr (fun k ↦ ?_) hsum
        have h0k := congrArg (fun x ↦ F.hilbertInner (n (χ k)) x (v (χ k))) (hzero' (χ k))
        rw [F.hilbertInner_zero_left] at h0k
        simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
          F.hilbertInner_approxDuality] at h0k
        simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual]
        linarith
      exact tendsto_nhds_unique (b := (0 : ℝ)) hlim_rhs tendsto_const_nhds
    exact hgap s₀ hs_mem (subset_closure (mem_setImage_iff.mpr
      ⟨z₀, hz₀_fr, zero_mem_perturbDuality_of_forall_eval_eq_zero hT hf_mem hzero_on_Y⟩))
  obtain ⟨M, δ, hδ, hhom_ne⟩ := hhom
  obtain ⟨N₁, δ₁, hδ₁, hdeg₁⟩ :=
    eventually_eq_regularizedMaximalMonotoneDegree F hi hT hbdd hD hDbdd
      hε₁.1 (hgap ε₁ hε₁)
  obtain ⟨N₂, δ₂, hδ₂, hdeg₂⟩ :=
    eventually_eq_regularizedMaximalMonotoneDegree F hi hT hbdd hD hDbdd
      hε₂.1 (hgap ε₂ hε₂)
  let n := max M (max N₁ N₂)
  let δ_tot := min δ (min δ₁ δ₂)
  have hδ_tot : 0 < δ_tot := lt_min hδ (lt_min hδ₁ hδ₂)
  let eps' : ℝ := δ_tot / (2 * filtrationScale F n)
  have heps'_pos : 0 < eps' := div_pos hδ_tot (mul_pos two_pos (filtrationScale_pos F n))
  have heps'_lt : eps' * filtrationScale F n < δ_tot := by
    have hne : filtrationScale F n ≠ 0 := (filtrationScale_pos F n).ne'
    calc
      (δ_tot / (2 * filtrationScale F n)) * filtrationScale F n = δ_tot / 2 := by field_simp [hne]
      _ < δ_tot := half_lt_self hδ_tot
  obtain ⟨f, hf_cont, hf_sel⟩ :=
    F.exists_approxMap_hilbertNorm_epsSelection (i := i) n hT hbdd heps'_pos
  have hf : IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n T x.1) eps' f :=
    isHilbertEpsSelection_iff.mpr ⟨hf_cont, hf_sel⟩
  let H : ℝ → F.subspace n → F.subspace n :=
    fun t z ↦ (1 - t) • regApproxMap F i n f ε₁ z + t • regApproxMap F i n f ε₂ z
  have hH_cont : Continuous (Function.uncurry H) :=
    (((continuous_const.sub continuous_fst).smul
      ((continuous_regApproxMap F i n hf_cont ε₁).comp continuous_snd)).add
      (continuous_fst.smul ((continuous_regApproxMap F i n hf_cont ε₂).comp continuous_snd)))
  have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice n D) (fun _ ↦ 0) :=
    ⟨F.isOpen_slice n hD, F.isBounded_slice n hDbdd, hH_cont.continuousOn, continuousOn_const,
      fun t ht ⟨z, hz, hHz⟩ ↦ hhom_ne n (le_max_left M _) (heps'_lt.trans_le (min_le_left _ _))
        hf t ht z hz hHz⟩
  have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
  have hH1 : H 1 = regApproxMap F i n f ε₂ := by ext z; simp [H]
  have hH0 : H 0 = regApproxMap F i n f ε₁ := by ext z; simp [H]
  rw [hH1, hH0] at hinv
  rw [← (hdeg₁ n ((le_max_left N₁ N₂).trans (le_max_right M _))
        (heps'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hf).2,
      ← (hdeg₂ n ((le_max_right N₁ N₂).trans (le_max_right M _))
        (heps'_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hf).2, hinv]

end DegreeStabilization

/-! ### Maximal monotone topological degree, normalization, and Solvability Theorem -/

section MaximalMonotoneDegree

/-- **Topological degree of a maximal monotone map** (`main.tex` Definition 2.3, Equation (2.4),
lines 311–325): for $T : Y \to 2^{X^*}$ maximal monotone along a closed-range linear embedding $i$
and locally bounded (`IsLocallyBoundedMap T`), and $D \subseteq Y$ open and bounded with
$0 \notin \mathrm{cl}\, T(\partial D)$,
$$\deg(T, D, 0) := \lim_{\varepsilon \to 0^+} \deg(T + \varepsilon J \circ i, D, 0) \in
  \mathbb{Z}.$$ -/
noncomputable def maximalMonotoneDegree
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X))
    (D : Set Y) : ℤ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : IsBoundedBelowCLM i ∧ IsMaximalMonotoneAlong i T ∧ IsLocallyBoundedMap T ∧
        IsOpen D ∧ Bornology.IsBounded D ∧
        (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D)) ↦
      regularizedMaximalMonotoneDegree F i T D
        ((exists_pos_notMem_closure_perturbDuality i
          h.2.2.2.2.1 h.2.2.2.2.2).choose / 2))
    (fun _ ↦ 0)

/-- **Maximal monotone topological degree at a target value** $\deg(T, D, p) := \deg(T - p, D, 0)$.
-/
noncomputable def maximalMonotoneDegreeAt
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X))
    (D : Set Y) (p : StrongDual ℝ X) : ℤ :=
  maximalMonotoneDegree F i (shiftDual T p) D

theorem maximalMonotoneDegreeAt_def
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X))
    (D : Set Y) (p : StrongDual ℝ X) :
    maximalMonotoneDegreeAt F i T D p = maximalMonotoneDegree F i (shiftDual T p) D := by
  unfold maximalMonotoneDegreeAt; rfl

/-- Agreement of `regularizedMaximalMonotoneDegree F i T D ε` with `maximalMonotoneDegree F i T D`
for any $\varepsilon > 0$ such that $0 \notin \mathrm{cl}\, T^s(\partial D)$ for all
$s \in (0, \varepsilon]$. -/
theorem regularizedMaximalMonotoneDegree_eq_maximalMonotoneDegree_of_forall_Ioc
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D)))
    {ε : ℝ} (hε : 0 < ε) (hgap : ∀ s ∈ Set.Ioc (0 : ℝ) ε,
      (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T s) (frontier D))) :
    regularizedMaximalMonotoneDegree F i T D ε = maximalMonotoneDegree F i T D := by
  classical
  have hcond : IsBoundedBelowCLM i ∧ IsMaximalMonotoneAlong i T ∧ IsLocallyBoundedMap T ∧
      IsOpen D ∧ Bornology.IsBounded D ∧
      (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D)) :=
    ⟨hi, hT, hbdd, hD, hDbdd, h0⟩
  rw [maximalMonotoneDegree, dite_eq_left hcond]
  have hex := exists_pos_notMem_closure_perturbDuality i hDbdd h0
  let ε₀ := hex.choose
  have hε₀ : 0 < ε₀ := hex.choose_spec.1
  have hgap₀ := hex.choose_spec.2
  let ε_min := min ε (ε₀ / 2)
  have hε_min : 0 < ε_min := lt_min hε (half_pos hε₀)
  have h1 := regularizedMaximalMonotoneDegree_eq_of_forall_Ioc F hi hT hbdd hD hDbdd
    hgap ⟨hε, le_rfl⟩ ⟨hε_min, min_le_left _ _⟩
  have h2 := regularizedMaximalMonotoneDegree_eq_of_forall_Ioc F hi hT hbdd hD hDbdd
    (fun s hs ↦ hgap₀ s ⟨hs.1.le, hs.2⟩) ⟨half_pos hε₀, half_le_self hε₀.le⟩
    ⟨hε_min, (min_le_right _ _).trans (half_le_self hε₀.le)⟩
  exact h1.trans h2.symm

/-- Existence of a regularization threshold $\varepsilon_0 > 0$ such that
`regularizedMaximalMonotoneDegree F i T D ε = maximalMonotoneDegree F i T D` for all
$\varepsilon \in (0, \varepsilon_0)$. -/
theorem exists_pos_forall_regularizedMaximalMonotoneDegree_eq
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D))) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      regularizedMaximalMonotoneDegree F i T D ε = maximalMonotoneDegree F i T D := by
  obtain ⟨ε₀, hε₀, hgap⟩ := exists_pos_notMem_closure_perturbDuality i hDbdd h0
  refine ⟨ε₀, hε₀, fun ε hε ↦
    regularizedMaximalMonotoneDegree_eq_maximalMonotoneDegree_of_forall_Ioc
    F hi hT hbdd hD hDbdd h0 hε.1
    (fun s hs ↦ hgap s ⟨hs.1.le, hs.2.trans hε.2.le⟩)⟩

/-- The single-valued duality map $x \mapsto \{J(x)\}$ is bounded on bounded sets (`IsBoundedMap`),
since $\|J(x)\| = \|x\|$. -/
theorem isBoundedMap_dualityMap (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] :
    IsBoundedMap (fun x : X ↦ ({NormedSpace.dualityMap ℝ x} : Set (StrongDual ℝ X))) := by
  rw [isBoundedMap_iff]
  intro B hB
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hB
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun g hg ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_setImage_iff.mp hg
  rw [NormedSpace.norm_dualityMap]
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact hxR.trans (le_max_left R 0)

/-- **Normalization of maximal monotone degree** (`main.tex`, lines 522, 611, 650):
$\deg(J, D, 0) = 1$ for any open bounded set $D \subseteq X$ containing $0$. -/
theorem maximalMonotoneDegree_dualityMap {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    (F : BrowderTonFiltration X) {D : Set X} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (h0D : (0 : X) ∈ D) :
    maximalMonotoneDegree F (ContinuousLinearMap.id ℝ X)
      (fun x : X ↦ ({NormedSpace.dualityMap ℝ x} : Set (StrongDual ℝ X))) D = 1 := by
  let Jset : X → Set (StrongDual ℝ X) := fun x ↦ {NormedSpace.dualityMap ℝ x}
  have hJ_mono : IsMaximalMonotoneAlong (ContinuousLinearMap.id ℝ X) Jset := by
    rw [← isMaximalMonotoneOnSpace_def]; exact isMaximalMonotoneOnSpace_dualityMap
  have hJ_bdd : IsLocallyBoundedMap Jset := (isBoundedMap_dualityMap X).isLocallyBoundedMap
  have h0_not_fr : (0 : X) ∉ frontier D := fun hfr ↦ by
    have hnot := hfr.2; rw [hD.interior_eq] at hnot; exact hnot h0D
  have h0_gap : ∀ s ≥ (0 : ℝ),
      (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality (ContinuousLinearMap.id ℝ X) Jset s)
        (frontier D)) := by
    intro s hs hcl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    choose x hx_fr hx_mem using fun k ↦ mem_setImage_iff.mp (hseq_mem k)
    have hnorm_lim : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 0) := by
      have hn := tendsto_zero_iff_norm_tendsto_zero.mp hseq_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hm := hx_mem k
      rw [mem_perturbDuality_iff, mem_singleton_iff, ContinuousLinearMap.id_apply] at hm
      have hseq_eq : seq k = (1 + s) • NormedSpace.dualityMap ℝ (x k) := by
        rw [add_smul, one_smul]
        exact eq_add_of_sub_eq hm
      rw [hseq_eq, norm_smul, Real.norm_of_nonneg (by linarith), NormedSpace.norm_dualityMap]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    have hx_tend : Tendsto x atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
    exact h0_not_fr (isClosed_frontier.mem_of_tendsto hx_tend (Eventually.of_forall hx_fr))
  have h0_J : (0 : StrongDual ℝ X) ∉ closure (setImage Jset (frontier D)) := by
    have h := h0_gap 0 le_rfl
    have heq : perturbDuality (ContinuousLinearMap.id ℝ X) Jset 0 = Jset := by
      ext x f; simp [perturbDuality, Jset]
    rwa [heq] at h
  rw [← regularizedMaximalMonotoneDegree_eq_maximalMonotoneDegree_of_forall_Ioc
    F (isBoundedBelowCLM_id X) hJ_mono hJ_bdd hD hDbdd h0_J zero_lt_one
    (fun s hs ↦ h0_gap s hs.1.le)]
  obtain ⟨N₀, δ₀, hδ₀, hdeg⟩ := eventually_eq_regularizedMaximalMonotoneDegree
    F (isBoundedBelowCLM_id X) hJ_mono hJ_bdd hD hDbdd zero_lt_one
    (h0_gap 1 zero_le_one)
  let eps' : ℝ := δ₀ / (2 * filtrationScale F N₀)
  have heps'_pos : 0 < eps' := div_pos hδ₀ (mul_pos two_pos (filtrationScale_pos F N₀))
  have heps'_lt : eps' * filtrationScale F N₀ < δ₀ := by
    have hne : filtrationScale F N₀ ≠ 0 := (filtrationScale_pos F N₀).ne'
    calc
      (δ₀ / (2 * filtrationScale F N₀)) * filtrationScale F N₀ = δ₀ / 2 := by field_simp [hne]
      _ < δ₀ := half_lt_self hδ₀
  let f₀ : F.subspace N₀ → F.subspace N₀ :=
    fun x ↦ F.approxDuality (ContinuousLinearMap.id ℝ X) N₀ (x : X)
  have hf₀_cont : Continuous f₀ :=
    (F.continuous_approxDuality (ContinuousLinearMap.id ℝ X) N₀).comp continuous_subtype_val
  have hf₀_sel : IsHilbertEpsSelection F N₀
      (fun x ↦ F.approxMap (ContinuousLinearMap.id ℝ X) N₀ Jset x.1) eps' f₀ :=
    isHilbertEpsSelection_iff.mpr ⟨hf₀_cont, fun x ↦ ⟨x, f₀ x,
      F.mem_approxMap_iff.mpr ⟨NormedSpace.dualityMap ℝ (x : X), mem_singleton _, rfl⟩,
      by simpa [sub_self, F.hilbertNorm_zero] using heps'_pos,
      by simpa [sub_self, F.hilbertNorm_zero] using heps'_pos⟩⟩
  rw [← (hdeg N₀ le_rfl heps'_lt hf₀_sel).2]
  let H : ℝ → F.subspace N₀ → F.subspace N₀ :=
    fun t x ↦ (1 - t) • x + t • regApproxMap F (ContinuousLinearMap.id ℝ X) N₀ f₀ 1 x
  have hH_cont : Continuous (Function.uncurry H) :=
    (((continuous_const.sub continuous_fst).smul continuous_snd).add
      (continuous_fst.smul
        ((continuous_regApproxMap F (ContinuousLinearMap.id ℝ X) N₀ hf₀_cont 1).comp
          continuous_snd)))
  have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice N₀ D) (fun _ ↦ 0) := by
    refine ⟨F.isOpen_slice N₀ hD, F.isBounded_slice N₀ hDbdd, hH_cont.continuousOn,
      continuousOn_const, fun t ht ⟨x, hx_fr, hHx⟩ ↦ ?_⟩
    have hx_amb_fr : (x : X) ∈ frontier D := F.frontier_slice_subset N₀ hD hx_fr
    have hx_ne : (x : X) ≠ 0 := fun hx0 ↦ h0_not_fr (hx0 ▸ hx_amb_fr)
    have hinner := congrArg (fun u ↦ F.hilbertInner N₀ u x) hHx
    rw [F.hilbertInner_zero_left] at hinner
    simp only [H, regApproxMap_apply, f₀, F.hilbertInner_add_left, F.hilbertInner_smul_left,
      F.hilbertInner_self_eq_hilbertNorm_sq, F.hilbertInner_approxDuality,
      ContinuousLinearMap.id_apply, NormedSpace.dualityMap_apply_self,
      RCLike.ofReal_real_eq_id, id_eq] at hinner
    have hpos1 : 0 ≤ (1 - t) * F.hilbertNorm N₀ x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    have hpos2 : 0 ≤ t * (‖(x : X)‖ ^ 2 + 1 * ‖(x : X)‖ ^ 2) :=
      mul_nonneg ht.1 (by positivity)
    have hsum_pos : 0 < (1 - t) * F.hilbertNorm N₀ x ^ 2 +
        t * (‖(x : X)‖ ^ 2 + 1 * ‖(x : X)‖ ^ 2) := by
      by_cases ht0 : t = 0
      · rw [ht0, sub_zero, one_mul, zero_mul, add_zero]
        have hxH_ne : x ≠ 0 := fun hx0 ↦ hx_ne (congrArg Subtype.val hx0)
        have hhn : 0 < F.hilbertNorm N₀ x :=
          lt_of_le_of_ne (F.hilbertNorm_nonneg N₀ x)
            (Ne.symm (mt (F.hilbertNorm_eq_zero N₀).mp hxH_ne))
        exact sq_pos_of_pos hhn
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hxn_pos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx_ne
        have h2_pos : 0 < t * (‖(x : X)‖ ^ 2 + 1 * ‖(x : X)‖ ^ 2) :=
          mul_pos ht_pos (by positivity)
        linarith
    linarith
  have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
  have hH1 : H 1 = regApproxMap F (ContinuousLinearMap.id ℝ X) N₀ f₀ 1 := by ext x; simp [H]
  have hH0 : H 0 = id := by ext x; simp [H]
  rw [hH1, hH0] at hinv
  rw [hinv]
  exact finiteDimBrouwerDegree_id (F.isOpen_slice N₀ hD) (F.isBounded_slice N₀ hDbdd) h0D

/-- **Solvability Theorem** (`main.tex` Theorem 2.5, lines 428–433): if $D \subseteq Y$ is open and
bounded, $T : Y \to 2^{X^*}$ is maximal monotone along a closed-range linear embedding $i$ and
locally bounded with $0 \notin \mathrm{cl}\, T(\partial D)$, and $\deg(T, D, 0) \neq 0$, then there
exists $y \in D$ such that $0 \in T(y)$. -/
theorem exists_mem_zero_mem_of_maximalMonotoneDegree_ne_zero
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage T (frontier D)))
    (hdeg : maximalMonotoneDegree F i T D ≠ 0) :
    ∃ y ∈ D, (0 : StrongDual ℝ X) ∈ T y := by
  obtain ⟨ε₀, hε₀, hgap⟩ := exists_pos_notMem_closure_perturbDuality i hDbdd h0
  refine exists_mem_zero_mem_of_forall_pos_exists_perturbDuality hi hT hD hDbdd h0
    hε₀ fun ε hε_pos hε_lt ↦ ?_
  have hreg_eq := regularizedMaximalMonotoneDegree_eq_maximalMonotoneDegree_of_forall_Ioc
    F hi hT hbdd hD hDbdd h0 hε_pos
    (fun s hs ↦ hgap s ⟨hs.1.le, hs.2.trans hε_lt.le⟩)
  have hreg_ne : regularizedMaximalMonotoneDegree F i T D ε ≠ 0 := by rwa [hreg_eq]
  obtain ⟨N₀, δ₀, hδ₀, hdeg_eq⟩ := eventually_eq_regularizedMaximalMonotoneDegree
    F hi hT hbdd hD hDbdd hε_pos (hgap ε ⟨hε_pos.le, hε_lt.le⟩)
  let n_seq : ℕ → ℕ := fun k ↦ k + N₀
  let eps_seq : ℕ → ℝ := fun k ↦
    min (δ₀ / (2 * filtrationScale F (n_seq k)))
      (1 / (((k : ℝ) + 1) * filtrationScale F (n_seq k)))
  have heps_pos (k : ℕ) : 0 < eps_seq k :=
    lt_min (div_pos hδ₀ (mul_pos two_pos (filtrationScale_pos F (n_seq k))))
      (div_pos zero_lt_one (mul_pos (by positivity) (filtrationScale_pos F (n_seq k))))
  have heps_scale_lt (k : ℕ) : eps_seq k * filtrationScale F (n_seq k) < δ₀ := by
    have hle : eps_seq k * filtrationScale F (n_seq k) ≤
        (δ₀ / (2 * filtrationScale F (n_seq k))) * filtrationScale F (n_seq k) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (filtrationScale_pos F (n_seq k)).le
    have hne : filtrationScale F (n_seq k) ≠ 0 := (filtrationScale_pos F (n_seq k)).ne'
    have hhalf : (δ₀ / (2 * filtrationScale F (n_seq k))) * filtrationScale F (n_seq k) =
        δ₀ / 2 := by field_simp [hne]
    linarith [half_lt_self hδ₀]
  have heps_scale_tend :
      Tendsto (fun k ↦ eps_seq k * filtrationScale F (n_seq k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (heps_pos k).le (filtrationScale_pos F (n_seq k)).le)
      fun k ↦ by
        have hle : eps_seq k * filtrationScale F (n_seq k) ≤
            (1 / (((k : ℝ) + 1) * filtrationScale F (n_seq k))) * filtrationScale F (n_seq k) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (filtrationScale_pos F (n_seq k)).le
        have hne : filtrationScale F (n_seq k) ≠ 0 := (filtrationScale_pos F (n_seq k)).ne'
        have hdiv : (1 / (((k : ℝ) + 1) * filtrationScale F (n_seq k))) *
            filtrationScale F (n_seq k) = 1 / ((k : ℝ) + 1) := by field_simp [hne]
        linarith
  choose f_seq hf_cont hf_sel using fun k ↦
    F.exists_approxMap_hilbertNorm_epsSelection (i := i) (n_seq k) hT hbdd (heps_pos k)
  have hf_isl (k : ℕ) : IsHilbertEpsSelection F (n_seq k)
      (fun x ↦ F.approxMap i (n_seq k) T x.1) (eps_seq k) (f_seq k) :=
    isHilbertEpsSelection_iff.mpr ⟨hf_cont k, hf_sel k⟩
  refine exists_mem_perturbDuality_of_eventually_exists_regApproxMap_zero
    F hi hT hbdd hD hDbdd hε_pos (hgap ε ⟨hε_pos.le, hε_lt.le⟩)
    (tendsto_add_atTop_nat N₀) heps_scale_tend hf_isl fun k ↦ ?_
  obtain ⟨hfr_ne, hdeg_val⟩ := hdeg_eq (n_seq k) (Nat.le_add_left N₀ k)
    (heps_scale_lt k) (hf_isl k)
  have hadm : Dynamics.IsAdmissibleTriple
      (regApproxMap F i (n_seq k) (f_seq k) ε) (F.slice (n_seq k) D) 0 :=
    ⟨F.isOpen_slice (n_seq k) hD, F.isBounded_slice (n_seq k) hDbdd,
      (continuous_regApproxMap F i (n_seq k) (hf_cont k) ε).continuousOn,
      fun ⟨z, hz, hzero⟩ ↦ hfr_ne z hz hzero⟩
  exact exists_mem_and_eq_of_finiteDimBrouwerDegree_ne_zero hadm (by rwa [hdeg_val])

end MaximalMonotoneDegree


end Papers.arxiv_1805_07335

module

/- Source paper attribution (adapted work):
Title: Spectral bounds for non-uniform hypergraphs using weighted clique expansion
Authors: Ashwin Guha, Ambedkar Dukkipati
Source: https://arxiv.org/abs/1808.04553 (arXiv:1808.04553v1, 2018-08-14)
Copyright: Copyright © 2018 Ashwin Guha and Ambedkar Dukkipati
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty: Provided without warranties (see CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_1808_04553.FiedlerRayleigh

/-!
# Edge Boundary, Edge-Density, Max-Cut, and Isoperimetric Bounds

This module formalizes edge boundaries (`edgeBoundary`), edge density (`edgeDensitySet`), max-cut
(`maxCut`), isoperimetric numbers (`isoperimetricNumber`), the indicator Rayleigh sandwich,
Lemma 3.1, Theorem 3.2, the repaired Theorem 3.3, and Theorem 3.4 from Section 3 (lines 259–307)
of Guha and Dukkipati (`arXiv:1808.04553v1`).

## Main declarations

- **Boundary & connectivity parameters**: `edgeBoundary`, `edgeBoundary_def`,
  `mem_edgeBoundary_iff`, `edgeBoundary_subset_edgeFinset`, `card_edgeBoundary_decidable`,
  `edgeBoundary_empty`, `edgeBoundary_univ`, `edgeBoundary_compl`, `edgeDensitySet`,
  `edgeDensitySet_def`, `maxCut`, `maxCut_def`, `edgeBoundary_card_le_maxCut`,
  `exists_edgeBoundary_card_eq_maxCut`, `isoperimetricNumber`, `isoperimetricNumber_def`,
  `isoperimetricNumber_le_of_mem`, `le_isoperimetricNumber_of_forall`.
- **Indicator quadratic form**: `dotProduct_cliqueLapMatrix_indicator`,
  `cliqueLap_rayleigh_indicator_sandwich`.
- **Connectivity bounds (`Lemma 3.1`, `Theorems 3.2–3.4`)**: `edgeBoundary_card_lower_bound`,
  `edgeBoundary_card_upper_bound`, `edgeDensitySet_lower_bound`, `edgeDensitySet_upper_bound`,
  `maxCut_le`, `isUniform_maxCut_le`, `le_isoperimetricNumber`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 3 (lines 259–303):
  - Definitions: `edgeBoundary`, `edgeDensitySet`, `maxCut`, `isoperimetricNumber`.
  - Indicator quadratic form (lines 274–284): `dotProduct_cliqueLapMatrix_indicator`,
    `cliqueLap_rayleigh_indicator_sandwich`.
  - Lemma 3.1 (lines 264–284): `edgeBoundary_card_lower_bound`,
    `edgeBoundary_card_upper_bound`.
  - Theorem 3.2 (lines 288–292): `edgeDensitySet_lower_bound`,
    `edgeDensitySet_upper_bound`.
  - Theorem 3.3 (repaired, lines 294–297): `maxCut_le`, `isUniform_maxCut_le`.
  - Theorem 3.4 (lines 299–303): `le_isoperimetricNumber`.

## Implementation notes

- **Totalized parameter guards**: `edgeDensitySet` requires `1 ≤ |S| < |V|` for nonzero
  denominator (`Theorem 3.2`); `edgeBoundary_card_upper_bound` and `maxCut_le` require
  `2 ≤ minRank H`; `le_isoperimetricNumber` requires `2 ≤ |V|` so the feasible family
  `{S : 0 < |S| ≤ |V|/2}` is nonempty.

## Formalization notes

- **Printed rank parameter in Theorem 3.3 (line 296)**: `fs_conf_05.tex` prints
  `\mathrm{mc}(H) \le \frac{n \lambda_n}{4(k_{\max} - 1)}`, whereas the proof from Lemma 3.1
  requires `k_{\min} - 1` in the denominator. `maxCut_le` formalizes the repaired `minRank - 1`
  bound; counterexamples to `maxRank - 1` appear in `Papers.arxiv_1808_04553.ConnectivityExamples`
  (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

/-! ### 1. Edge Boundary, Edge-Density, Max-Cut, and Isoperimetric Number -/

section BoundaryAndConnectivityParams

variable {V : Type*} [Fintype V]

/-- The *edge boundary* `∂ S = E(S, V \ S)` of a vertex subset `S : Finset V` in `H`: the finset
of hyperedges of `H` intersecting both `S` and its complement. -/
noncomputable def edgeBoundary (H : Hypergraph V) (S : Finset V) : Finset (Finset V) := by
  classical exact H.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S)

/-- Definitional unfolding of `Papers.arxiv_1808_04553.edgeBoundary`. -/
lemma edgeBoundary_def (H : Hypergraph V) (S : Finset V) :
    edgeBoundary H S =
      by classical exact H.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S) :=
  rfl

/-- Membership characterization of `edgeBoundary`. -/
@[simp, grind =]
theorem mem_edgeBoundary_iff {H : Hypergraph V} {S e : Finset V} :
    e ∈ edgeBoundary H S ↔ (e : Set V) ∈ E(H) ∧ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S) := by
  classical simp [edgeBoundary_def]

/-- Every boundary hyperedge belongs to `H.edgeFinset`. -/
theorem edgeBoundary_subset_edgeFinset (H : Hypergraph V) (S : Finset V) :
    edgeBoundary H S ⊆ H.edgeFinset := by
  intro e he
  rw [mem_edgeBoundary_iff] at he
  exact mem_edgeFinset.mpr he.1

/-- On a decidable vertex type, `(edgeBoundary H S).card` evaluates with the caller's
`DecidableEq V` instance. -/
theorem card_edgeBoundary_decidable [DecidableEq V] (H : Hypergraph V) (S : Finset V) :
    (edgeBoundary H S).card =
      (H.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S)).card := by
  rw [edgeBoundary_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- The edge boundary of the empty set is empty. -/
@[simp, grind =]
theorem edgeBoundary_empty (H : Hypergraph V) : edgeBoundary H ∅ = ∅ := by
  ext e; simp

/-- The edge boundary of the full vertex finset is empty. -/
@[simp, grind =]
theorem edgeBoundary_univ (H : Hypergraph V) : edgeBoundary H Finset.univ = ∅ := by
  ext e; simp

/-- Complementing a vertex subset preserves its edge boundary. -/
@[simp, grind =]
theorem edgeBoundary_compl [DecidableEq V] (H : Hypergraph V) (S : Finset V) :
    edgeBoundary H Sᶜ = edgeBoundary H S := by
  ext e
  simp only [mem_edgeBoundary_iff, Finset.mem_compl]
  tauto

/-- The *edge-density* `ρ(S) = |∂ S| / (|S| (|V| - |S|))` of a vertex subset
`S : Finset V` in `H` (totalized to `0` when `S = ∅` or `S = univ`). -/
noncomputable def edgeDensitySet (H : Hypergraph V) (S : Finset V) : ℝ :=
  ((edgeBoundary H S).card : ℝ) / ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ))

/-- Definitional unfolding of `Papers.arxiv_1808_04553.edgeDensitySet`. -/
lemma edgeDensitySet_def (H : Hypergraph V) (S : Finset V) :
    edgeDensitySet H S =
      ((edgeBoundary H S).card : ℝ) / ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) :=
  rfl

/-- The *max-cut* `mc(H) = max { |∂ S| : S ⊆ V }` of a hypergraph `H`. -/
noncomputable def maxCut (H : Hypergraph V) : ℕ := by
  classical exact Finset.univ.sup fun S : Finset V ↦ (edgeBoundary H S).card

/-- Definitional unfolding of `Papers.arxiv_1808_04553.maxCut`. -/
lemma maxCut_def (H : Hypergraph V) :
    maxCut H = by classical exact Finset.univ.sup fun S : Finset V ↦ (edgeBoundary H S).card :=
  rfl

/-- Every vertex subset `S` has edge boundary size at most `maxCut H`. -/
theorem edgeBoundary_card_le_maxCut (H : Hypergraph V) (S : Finset V) :
    (edgeBoundary H S).card ≤ maxCut H := by
  classical
  rw [maxCut_def]
  exact Finset.le_sup (f := fun T : Finset V ↦ (edgeBoundary H T).card) (Finset.mem_univ S)

/-- There exists a vertex subset `S : Finset V` attaining `maxCut H`. -/
theorem exists_edgeBoundary_card_eq_maxCut (H : Hypergraph V) :
    ∃ S : Finset V, (edgeBoundary H S).card = maxCut H := by
  classical
  rw [maxCut_def]
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset V)) ⟨∅, Finset.mem_univ ∅⟩
    (fun T : Finset V ↦ (edgeBoundary H T).card)
  exact ⟨S, hS.symm⟩

/-- The *isoperimetric number* `φ(H) = inf { |∂ S| / |S| : 0 < |S| ≤ |V| / 2 }` of a hypergraph
`H` (`0` when `|V| < 2`). -/
noncomputable def isoperimetricNumber (H : Hypergraph V) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset V,
    0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧ r = ((edgeBoundary H S).card : ℝ) / (S.card : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_1808_04553.isoperimetricNumber`. -/
lemma isoperimetricNumber_def (H : Hypergraph V) :
    isoperimetricNumber H = sInf {r : ℝ | ∃ S : Finset V,
      0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
        r = ((edgeBoundary H S).card : ℝ) / (S.card : ℝ)} :=
  rfl

/-- Every feasible subset `S` (`0 < |S|` and `2 * |S| ≤ |V|`) gives an upper bound on
`isoperimetricNumber H`. -/
theorem isoperimetricNumber_le_of_mem {H : Hypergraph V} {S : Finset V}
    (hSpos : 0 < S.card) (hShalf : 2 * S.card ≤ Fintype.card V) :
    isoperimetricNumber H ≤ ((edgeBoundary H S).card : ℝ) / (S.card : ℝ) := by
  rw [isoperimetricNumber_def]
  refine csInf_le ⟨0, ?_⟩ ⟨S, hSpos, hShalf, rfl⟩
  rintro _ ⟨T, _, _, rfl⟩
  positivity

/-- Lower bound principle for `isoperimetricNumber H` when `2 ≤ |V|`. -/
theorem le_isoperimetricNumber_of_forall {H : Hypergraph V} (hcard : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      c ≤ ((edgeBoundary H S).card : ℝ) / (S.card : ℝ)) :
    c ≤ isoperimetricNumber H := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hneV
  have hne : {r : ℝ | ∃ S : Finset V, 0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
      r = ((edgeBoundary H S).card : ℝ) / (S.card : ℝ)}.Nonempty := by
    refine ⟨_, {v₀}, by simp, by simp [hcard], rfl⟩
  rw [isoperimetricNumber_def]
  refine le_csInf hne ?_
  rintro _ ⟨S, hSpos, hShalf, rfl⟩
  exact hc S hSpos hShalf

end BoundaryAndConnectivityParams

/-! ### 2. Indicator Quadratic Form and Rayleigh Sandwich -/

section IndicatorRayleigh

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_indicator_cut_eq (S : Finset V) (f : V → V → ℝ) :
    (∑ i : V, ∑ j : V, if i ∈ S ∧ j ∉ S then f i j else 0) =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
  have hrow : ∀ i : V,
      (∑ j : V, if i ∈ S ∧ j ∉ S then f i j else 0) =
        if i ∈ S then ∑ j ∈ Sᶜ, f i j else 0 := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    · simp [hi]
  simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_indicator_cut_symm_eq (S : Finset V) (f : V → V → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i : V, ∑ j : V, if i ∉ S ∧ j ∈ S then f i j else 0) =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
  rw [Finset.sum_comm]
  have hcongr : (∑ j : V, ∑ i : V, if i ∉ S ∧ j ∈ S then f i j else 0) =
      ∑ j : V, ∑ i : V, if j ∈ S ∧ i ∉ S then f j i else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, hsym i j]
  rw [hcongr]
  exact sum_indicator_cut_eq S f

/-- For the indicator vector `w` of `S : Finset V`, the Laplacian quadratic form `w ⬝ᵥ L(H) *ᵥ w`
counts the sum of `|e ∩ S| * |e \ S|` over all boundary hyperedges `e ∈ edgeBoundary H S`. -/
theorem dotProduct_cliqueLapMatrix_indicator (H : Hypergraph V) (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
        (cliqueLapMatrix H ℝ *ᵥ fun v ↦ if v ∈ S then (1 : ℝ) else 0) =
      ∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) := by
  let w : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  change w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w) = _
  rw [dotProduct_cliqueLapMatrix_mulVec H w]
  have hsq : ∀ i j : V, cliqueAdjMatrix H ℝ i j * (w i - w j) ^ 2 =
      (if i ∈ S ∧ j ∉ S then cliqueAdjMatrix H ℝ i j else 0) +
        (if i ∉ S ∧ j ∈ S then cliqueAdjMatrix H ℝ i j else 0) := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [w, hi, hj]
  have hsplit : ∑ i : V, ∑ j : V, cliqueAdjMatrix H ℝ i j * (w i - w j) ^ 2 =
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, cliqueAdjMatrix H ℝ i j := by
    simp_rw [hsq, Finset.sum_add_distrib]
    rw [sum_indicator_cut_eq S (cliqueAdjMatrix H ℝ),
      sum_indicator_cut_symm_eq S (cliqueAdjMatrix H ℝ)
        (fun i j ↦ (isSymm_cliqueAdjMatrix H ℝ).apply j i), two_mul]
  rw [hsplit, show (2 : ℝ)⁻¹ * (2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, cliqueAdjMatrix H ℝ i j) =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, cliqueAdjMatrix H ℝ i j by ring]
  have hadj : ∀ i ∈ S, ∀ j ∈ Sᶜ, cliqueAdjMatrix H ℝ i j =
      ∑ e ∈ H.edgeFinset, if i ∈ e ∧ j ∈ e then (1 : ℝ) else 0 := fun i hi j hj ↦ by
    have hij : i ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi)
    rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, cliqueAdjCount_of_ne_decidable H hij,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  calc ∑ i ∈ S, ∑ j ∈ Sᶜ, cliqueAdjMatrix H ℝ i j
      = ∑ i ∈ S, ∑ j ∈ Sᶜ, ∑ e ∈ H.edgeFinset, if i ∈ e ∧ j ∈ e then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hadj i hi j hj
    _ = ∑ e ∈ H.edgeFinset, ∑ i ∈ S, ∑ j ∈ Sᶜ, if i ∈ e ∧ j ∈ e then (1 : ℝ) else 0 := by
        simp_rw [Finset.sum_comm (s := Sᶜ)]; exact Finset.sum_comm
    _ = ∑ e ∈ H.edgeFinset, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp_rw [show ∀ i j : V, (if i ∈ e ∧ j ∈ e then (1 : ℝ) else 0) =
            (if i ∈ e then (1 : ℝ) else 0) * (if j ∈ e then (1 : ℝ) else 0) from
          fun i j ↦ by by_cases hi : i ∈ e <;> by_cases hj : j ∈ e <;> simp [hi, hj],
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        congr 3 <;> ext x <;> simp [and_comm]
    _ = ∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) := by
        symm
        refine Finset.sum_subset (edgeBoundary_subset_edgeFinset H S) fun e he heB ↦ ?_
        rw [mem_edgeBoundary_iff] at heB; push Not at heB
        by_cases h1 : ∃ u ∈ e, u ∈ S
        · simp [Finset.sdiff_eq_empty_iff_subset.mpr (heB (mem_edgeFinset.mp he) h1)]
        · push Not at h1
          have hinter : e ∩ S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
            h1 x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
          simp [hinter]

private lemma sum_sq_sub_indicator (S : Finset V) :
    ∑ i : V, ∑ j : V,
        ((if i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then (1 : ℝ) else 0)) ^ 2 =
      2 * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) := by
  have hterm : ∀ i j : V,
      ((if i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then (1 : ℝ) else 0)) ^ 2 =
        (if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0) + (if i ∉ S ∧ j ∈ S then (1 : ℝ) else 0) :=
    fun i j ↦ by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_indicator_cut_eq S (fun _ _ ↦ (1 : ℝ)),
    sum_indicator_cut_symm_eq S (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl]
  ring

private lemma indicator_ne_const {S : Finset V} (hS1 : 1 ≤ S.card) (hS2 : S.card < Fintype.card V) :
    ∀ c : ℝ, (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ≠ fun _ ↦ c := by
  intro c hc
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hS1
  have hne : S ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h
    rw [Finset.card_univ] at this
    omega
  obtain ⟨v, _, hv⟩ : ∃ v ∈ Finset.univ, v ∉ S := by
    by_contra! hall
    exact hne (Finset.eq_univ_iff_forall.mpr fun x ↦ hall x (Finset.mem_univ x))
  have hcu := congr_fun hc u
  have hcv := congr_fun hc v
  simp only [hu, hv, ↓reduceIte] at hcu hcv
  linarith

/-- Indicator Rayleigh sandwich for any nonempty proper subset `S : Finset V`. -/
theorem cliqueLap_rayleigh_indicator_sandwich (H : Hypergraph V) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : S.card < Fintype.card V) :
    cliqueLapSecondEigenvalue H ≤
      (Fintype.card V : ℝ) *
        (∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ)) /
        ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) ∧
    (Fintype.card V : ℝ) *
        (∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ)) /
        ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) ≤
      cliqueLapMaxEigenvalue H := by
  have hs := cliqueLap_rayleigh_fiedler_sandwich H (indicator_ne_const hS1 hS2)
  rw [dotProduct_cliqueLapMatrix_indicator H S, sum_sq_sub_indicator S] at hs
  have h2 :
      2 * (Fintype.card V : ℝ) *
          (∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ)) /
          (2 * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) =
        (Fintype.card V : ℝ) *
          (∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ)) /
          ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) := by
    ring
  simpa only [h2] using hs

end IndicatorRayleigh

/-! ### 3. Edge Boundary, Edge-Density, Max-Cut, and Isoperimetric Bounds -/

section ConnectivityBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_inter_mul_card_sdiff_le {H : Hypergraph V} {S e : Finset V}
    (he : e ∈ edgeBoundary H S) :
    ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) ≤ (H.maxRank : ℝ) ^ 2 / 4 := by
  have heE : (e : Set V) ∈ E(H) := (mem_edgeBoundary_iff.mp he).1
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hcard_le : e.card ≤ H.maxRank := by
    simpa [Set.ncard_coe_finset] using H.le_maxRank_of_mem hEfin heE
  have hsum : (e ∩ S).card + (e \ S).card = e.card := Finset.card_inter_add_card_sdiff e S
  have hsum_r : ((e ∩ S).card : ℝ) + ((e \ S).card : ℝ) ≤ (H.maxRank : ℝ) := by
    exact_mod_cast hsum.trans_le hcard_le
  nlinarith [sq_nonneg (((e ∩ S).card : ℝ) - ((e \ S).card : ℝ))]

private lemma minRank_sub_one_le_card_inter_mul_card_sdiff {H : Hypergraph V} {S e : Finset V}
    (he : e ∈ edgeBoundary H S) :
    (minRank H : ℝ) - 1 ≤ ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) := by
  obtain ⟨heE, ⟨u, hue, huS⟩, ⟨v, hve, hvS⟩⟩ := mem_edgeBoundary_iff.mp he
  have hmin : minRank H ≤ e.card := by
    simpa [Set.ncard_coe_finset] using minRank_le_of_mem heE
  have ha : 1 ≤ (e ∩ S).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hue, huS⟩⟩
  have hb : 1 ≤ (e \ S).card := Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hve, hvS⟩⟩
  have hsum : (e ∩ S).card + (e \ S).card = e.card := Finset.card_inter_add_card_sdiff e S
  have ha_r : (1 : ℝ) ≤ ((e ∩ S).card : ℝ) := by exact_mod_cast ha
  have hb_r : (1 : ℝ) ≤ ((e \ S).card : ℝ) := by exact_mod_cast hb
  have hmin_r : (minRank H : ℝ) ≤ ((e ∩ S).card : ℝ) + ((e \ S).card : ℝ) := by
    exact_mod_cast hmin.trans_eq hsum.symm
  nlinarith [mul_nonneg (sub_nonneg.mpr ha_r) (sub_nonneg.mpr hb_r)]

/-- Lower bound on the edge boundary size `|∂ S|` in terms of the algebraic connectivity
`cliqueLapSecondEigenvalue H` and `H.maxRank`. -/
theorem edgeBoundary_card_lower_bound [Nonempty V] (H : Hypergraph V) (S : Finset V) :
    4 * cliqueLapSecondEigenvalue H * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
        ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) ≤
      ((edgeBoundary H S).card : ℝ) := by
  by_cases hS1 : 1 ≤ S.card
  · by_cases hS2 : S.card < Fintype.card V
    · have hs := (cliqueLap_rayleigh_indicator_sandwich H hS1 hS2).1
      have hprod_pos : (0 : ℝ) < (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS2))
      have hquad_le :
          ∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) ≤
            ((edgeBoundary H S).card : ℝ) * ((H.maxRank : ℝ) ^ 2 / 4) := by
        calc ∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ)
            ≤ ∑ _e ∈ edgeBoundary H S, (H.maxRank : ℝ) ^ 2 / 4 :=
              Finset.sum_le_sum fun e he ↦ card_inter_mul_card_sdiff_le he
          _ = ((edgeBoundary H S).card : ℝ) * ((H.maxRank : ℝ) ^ 2 / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hmul :
          cliqueLapSecondEigenvalue H * ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) ≤
            (Fintype.card V : ℝ) *
              (((edgeBoundary H S).card : ℝ) * ((H.maxRank : ℝ) ^ 2 / 4)) := by
        have h1 := (le_div_iff₀ hprod_pos).mp hs
        nlinarith [hquad_le]
      by_cases hmax0 : H.maxRank = 0
      · have hemp : edgeBoundary H S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          have heE : (e : Set V) ∈ E(H) := (mem_edgeBoundary_iff.mp he).1
          have hle0 : e.card ≤ 0 := by
            simpa [hmax0, Set.ncard_coe_finset] using
              H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))) heE
          obtain ⟨_, ⟨u, hue, _⟩, _⟩ := mem_edgeBoundary_iff.mp he
          have hpos : 0 < e.card := Finset.card_pos.mpr ⟨u, hue⟩
          omega
        simp [hmax0, hemp]
      · have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2 :=
          mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
            (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmax0)))
        rw [div_le_iff₀ hden_pos]
        linarith
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hS2)]
  · simp [show S.card = 0 by omega]

/-- Upper bound on the edge boundary size `|∂ S|` in terms of the largest Laplacian eigenvalue
`cliqueLapMaxEigenvalue H` and `minRank H` (when `2 ≤ minRank H`). -/
theorem edgeBoundary_card_upper_bound [Nonempty V] (H : Hypergraph V) (hmin : 2 ≤ minRank H)
    (S : Finset V) :
    ((edgeBoundary H S).card : ℝ) ≤
      cliqueLapMaxEigenvalue H * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
        ((Fintype.card V : ℝ) * ((minRank H : ℝ) - 1)) := by
  by_cases hS1 : 1 ≤ S.card
  · by_cases hS2 : S.card < Fintype.card V
    · have hs := (cliqueLap_rayleigh_indicator_sandwich H hS1 hS2).2
      have hprod_pos : (0 : ℝ) < (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS2))
      have hmin_pos : (0 : ℝ) < (minRank H : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (minRank H : ℝ) := by exact_mod_cast hmin
        linarith
      have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) * ((minRank H : ℝ) - 1) :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hmin_pos
      have hquad_ge :
          ((edgeBoundary H S).card : ℝ) * ((minRank H : ℝ) - 1) ≤
            ∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) := by
        calc ((edgeBoundary H S).card : ℝ) * ((minRank H : ℝ) - 1)
            = ∑ _e ∈ edgeBoundary H S, ((minRank H : ℝ) - 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ e ∈ edgeBoundary H S, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) :=
              Finset.sum_le_sum fun e he ↦ minRank_sub_one_le_card_inter_mul_card_sdiff he
      have h1 := (div_le_iff₀ hprod_pos).mp hs
      rw [le_div_iff₀ hden_pos]
      nlinarith [hquad_ge]
    · have hSu : S = Finset.univ := Finset.eq_univ_of_card S
        (le_antisymm (Finset.card_le_univ S) (Nat.le_of_not_lt hS2))
      simp [hSu]
  · simp [Finset.card_eq_zero.mp (show S.card = 0 by omega)]

/-- Lower bound on the edge-density `edgeDensitySet H S` of any nonempty proper subset `S`. -/
theorem edgeDensitySet_lower_bound (H : Hypergraph V) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : S.card < Fintype.card V) :
    4 * cliqueLapSecondEigenvalue H / ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) ≤
      edgeDensitySet H S := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hprod_pos : (0 : ℝ) < (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS2))
  rw [edgeDensitySet_def, le_div_iff₀ hprod_pos]
  calc 4 * cliqueLapSecondEigenvalue H / ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) *
        ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ))
      = 4 * cliqueLapSecondEigenvalue H * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
          ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) := by ring
    _ ≤ ((edgeBoundary H S).card : ℝ) := edgeBoundary_card_lower_bound H S

/-- Upper bound on the edge-density `edgeDensitySet H S` of any nonempty proper subset `S` when
`2 ≤ minRank H`. -/
theorem edgeDensitySet_upper_bound (H : Hypergraph V) (hmin : 2 ≤ minRank H) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : S.card < Fintype.card V) :
    edgeDensitySet H S ≤
      cliqueLapMaxEigenvalue H / ((Fintype.card V : ℝ) * ((minRank H : ℝ) - 1)) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hprod_pos : (0 : ℝ) < (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS2))
  rw [edgeDensitySet_def, div_le_iff₀ hprod_pos]
  calc ((edgeBoundary H S).card : ℝ)
      ≤ cliqueLapMaxEigenvalue H * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
          ((Fintype.card V : ℝ) * ((minRank H : ℝ) - 1)) := edgeBoundary_card_upper_bound H hmin S
    _ = cliqueLapMaxEigenvalue H / ((Fintype.card V : ℝ) * ((minRank H : ℝ) - 1)) *
          ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ)) := by ring

/-- Repaired upper bound on the max-cut `maxCut H` in terms of `cliqueLapMaxEigenvalue H` and
`minRank H` (when `2 ≤ minRank H`). -/
theorem maxCut_le (H : Hypergraph V) (hmin : 2 ≤ minRank H) :
    (maxCut H : ℝ) ≤
      (Fintype.card V : ℝ) * cliqueLapMaxEigenvalue H / (4 * ((minRank H : ℝ) - 1)) := by
  by_cases hne : Nonempty V
  · obtain ⟨S, hS⟩ := exists_edgeBoundary_card_eq_maxCut H
    rw [← hS]
    have hsum : (S.card : ℝ) + ((Fintype.card V - S.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Finset.card_le_univ S)
    have hprod :
        (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((S.card : ℝ) - ((Fintype.card V - S.card : ℕ) : ℝ))]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmin_pos : (0 : ℝ) < (minRank H : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (minRank H : ℝ) := by exact_mod_cast hmin
      linarith
    have hden1 : (0 : ℝ) < (Fintype.card V : ℝ) * ((minRank H : ℝ) - 1) := mul_pos hn_pos hmin_pos
    calc ((edgeBoundary H S).card : ℝ)
        ≤ cliqueLapMaxEigenvalue H * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
            ((Fintype.card V : ℝ) * ((minRank H : ℝ) - 1)) :=
          edgeBoundary_card_upper_bound H hmin S
      _ ≤ cliqueLapMaxEigenvalue H * ((Fintype.card V : ℝ) ^ 2 / 4) /
            ((Fintype.card V : ℝ) * ((minRank H : ℝ) - 1)) := by
          rw [mul_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (cliqueLapMaxEigenvalue_nonneg H)) hden1.le
      _ = (Fintype.card V : ℝ) * cliqueLapMaxEigenvalue H / (4 * ((minRank H : ℝ) - 1)) := by
          have hn0 : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hn0]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    obtain ⟨S, hS⟩ := exists_edgeBoundary_card_eq_maxCut H
    rw [← hS, Subsingleton.elim S ∅, edgeBoundary_empty]; simp

/-- Upper bound on the max-cut `maxCut H` for a `k`-uniform hypergraph (`2 ≤ k`). -/
theorem isUniform_maxCut_le {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) :
    (maxCut H : ℝ) ≤
      (Fintype.card V : ℝ) * cliqueLapMaxEigenvalue H / (4 * ((k : ℝ) - 1)) := by
  by_cases hne : E(H).Nonempty
  · have hmin : minRank H = k := isUniform_minRank_eq hu hne
    have hbound := maxCut_le H (hmin ▸ hk)
    rwa [hmin] at hbound
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨S, hS⟩ := exists_edgeBoundary_card_eq_maxCut H
    have hemp : edgeBoundary H S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have heE := (mem_edgeBoundary_iff.mp he).1; rw [hne] at heE; exact Set.notMem_empty _ heE
    rw [← hS, hemp, Finset.card_empty, Nat.cast_zero]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (cliqueLapMaxEigenvalue_nonneg H))
      (mul_nonneg (by norm_num) (by linarith))

/-- Lower bound on the isoperimetric number `isoperimetricNumber H` (discrete Cheeger inequality)
when `2 ≤ |V|`. -/
theorem le_isoperimetricNumber (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) :
    2 * cliqueLapSecondEigenvalue H / (H.maxRank : ℝ) ^ 2 ≤ isoperimetricNumber H := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine le_isoperimetricNumber_of_forall hcard fun S hSpos hShalf ↦ ?_
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSc_ge : (Fintype.card V : ℝ) / 2 ≤ ((Fintype.card V - S.card : ℕ) : ℝ) := by
    have hnat : Fintype.card V ≤ 2 * (Fintype.card V - S.card) := by
      have := Finset.card_le_univ S; omega
    have hr : (Fintype.card V : ℝ) ≤ 2 * ((Fintype.card V - S.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hstep1 :
      4 * cliqueLapSecondEigenvalue H * ((Fintype.card V - S.card : ℕ) : ℝ) /
          ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) ≤
        ((edgeBoundary H S).card : ℝ) / (S.card : ℝ) := by
    have hS_ne : (S.card : ℝ) ≠ 0 := hS_pos.ne'
    calc 4 * cliqueLapSecondEigenvalue H * ((Fintype.card V - S.card : ℕ) : ℝ) /
          ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2)
        = 4 * cliqueLapSecondEigenvalue H * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
            ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) / (S.card : ℝ) := by field_simp [hS_ne]
      _ ≤ ((edgeBoundary H S).card : ℝ) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right (edgeBoundary_card_lower_bound H S) hS_pos.le
  have hnum :
      4 * cliqueLapSecondEigenvalue H * ((Fintype.card V : ℝ) / 2) ≤
        4 * cliqueLapSecondEigenvalue H * ((Fintype.card V - S.card : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hSc_ge (mul_nonneg (by norm_num) (cliqueLapSecondEigenvalue_nonneg H))
  have hdiv := div_le_div_of_nonneg_right hnum (mul_nonneg hn_pos.le (sq_nonneg (H.maxRank : ℝ)))
  have hleft :
      4 * cliqueLapSecondEigenvalue H * ((Fintype.card V : ℝ) / 2) /
          ((Fintype.card V : ℝ) * (H.maxRank : ℝ) ^ 2) =
        2 * cliqueLapSecondEigenvalue H / (H.maxRank : ℝ) ^ 2 := by
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    by_cases hmax0 : (H.maxRank : ℝ) = 0
    · simp [hmax0]
    · field_simp [hn_ne, hmax0]; ring
  exact (hleft ▸ hdiv).trans hstep1

end ConnectivityBounds

end Papers.arxiv_1808_04553

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v2,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Computability.KolmogorovComplexity.Invariance

import PaperLib.Computability.KolmogorovComplexity.Kraft
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Single-Source Kolmogorov Extractors

This module defines total and partial single-source Kolmogorov extractor sets `EXT` and `EXTp`,
the optimal dimension extraction threshold `thresholdRatio`, basic monotonicity, inclusion, and
endpoint properties, and edge pseudo-density and induced edge counts on `MultiHypergraph`.

## Main declarations

- `Papers.arxiv_1806_05936.EXT`: set of pairs `(α, β) ∈ [0, 1]²` admitting `k` total
  computable dimension extractors.
- `Papers.arxiv_1806_05936.EXTp`: set of pairs `(α, β) ∈ [0, 1]²` admitting `k` partial
  computable dimension extractors.
- `Papers.arxiv_1806_05936.thresholdRatio`: optimal extraction threshold
  `k * α / (1 + (k - 1) * α)`.
- `Papers.arxiv_1806_05936.EXT_subset_EXTp`, `Papers.arxiv_1806_05936.EXT.mono`,
  `Papers.arxiv_1806_05936.EXTp.mono`: inclusion and monotonicity of extractor sets.
- `Papers.arxiv_1806_05936.ext_of_le`, `Papers.arxiv_1806_05936.ext_zero_right`,
  `Papers.arxiv_1806_05936.ext_one_left`: boundary constructions via identity / constant maps.
- `Papers.arxiv_1806_05936.pseudoDensity`, `Papers.arxiv_1806_05936.inducedEdges`,
  `Papers.arxiv_1806_05936.edgeCount`: hypergraph edge pseudo-density and induced edge count on
  `MultiHypergraph`.

## Source correspondence

- `dimension_extractors_6.tex`, Definition 1.5 (lines 142–144, `EXT`),
  Definition 1.8 (lines 299–301, `EXTp`), and Definitions 3.1–3.3 (lines 387–404, `k`-hypergraph,
  `pseudoDensity`, `inducedEdges`, `edgeCount`).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability
open scoped Finset

section ExtractorDefinitions

/-- Set of pairs `(α, β) ∈ [0, 1] × [0, 1]` for which `k` total computable functions extract
plain Kolmogorov dimension `β` from strings of dimension `α`. -/
def EXT (k : ℕ) : Set (ℝ × ℝ) :=
  {p | 1 ≤ k ∧ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ (f : ℕ → ℕ) (Γ : Fin k → List Bool → List Bool) (d : ℕ),
      Computable f ∧ Function.Injective f ∧ (∀ i : Fin k, Computable (Γ i)) ∧
      ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
        (∀ i : Fin k, (Γ i σ).length = n) ∧
        (p.1 * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ i : Fin k,
            p.2 * ((Γ i σ).length : ℝ) - (d : ℝ) ≤ (plainComplexity (Γ i σ) : ℝ))}

/-- Definitional unfolding for `EXT`. -/
theorem EXT_def (k : ℕ) :
    EXT k =
      {p | 1 ≤ k ∧ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ (f : ℕ → ℕ) (Γ : Fin k → List Bool → List Bool) (d : ℕ),
          Computable f ∧ Function.Injective f ∧ (∀ i : Fin k, Computable (Γ i)) ∧
          ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
            (∀ i : Fin k, (Γ i σ).length = n) ∧
            (p.1 * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
              ∃ i : Fin k,
                p.2 * ((Γ i σ).length : ℝ) - (d : ℝ) ≤ (plainComplexity (Γ i σ) : ℝ))} := by
  rfl

/-- Membership characterization for `EXT`. -/
@[simp, grind =] theorem mem_EXT_iff {k : ℕ} {α β : ℝ} :
    (α, β) ∈ EXT k ↔
      1 ≤ k ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ (f : ℕ → ℕ) (Γ : Fin k → List Bool → List Bool) (d : ℕ),
          Computable f ∧ Function.Injective f ∧ (∀ i : Fin k, Computable (Γ i)) ∧
          ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
            (∀ i : Fin k, (Γ i σ).length = n) ∧
            (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
              ∃ i : Fin k,
                β * ((Γ i σ).length : ℝ) - (d : ℝ) ≤ (plainComplexity (Γ i σ) : ℝ)) := by
  rw [EXT_def]
  rfl

/-- Set of pairs `(α, β) ∈ [0, 1] × [0, 1]` for which `k` partial computable functions extract
plain Kolmogorov dimension `β` from strings of dimension `α`. -/
def EXTp (k : ℕ) : Set (ℝ × ℝ) :=
  {p | 1 ≤ k ∧ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ (f : ℕ → ℕ) (Γ : Fin k → List Bool →. List Bool) (d : ℕ),
      Computable f ∧ Function.Injective f ∧ (∀ i : Fin k, Partrec (Γ i)) ∧
      ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
        (∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
        (p.1 * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ (i : Fin k) (τ : List Bool),
            τ ∈ Γ i σ ∧ p.2 * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ))}

/-- Definitional unfolding for `EXTp`. -/
theorem EXTp_def (k : ℕ) :
    EXTp k =
      {p | 1 ≤ k ∧ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ (f : ℕ → ℕ) (Γ : Fin k → List Bool →. List Bool) (d : ℕ),
          Computable f ∧ Function.Injective f ∧ (∀ i : Fin k, Partrec (Γ i)) ∧
          ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
            (∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
            (p.1 * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
              ∃ (i : Fin k) (τ : List Bool),
                τ ∈ Γ i σ ∧ p.2 * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ))} := by
  rfl

/-- Membership characterization for `EXTp`. -/
@[simp, grind =] theorem mem_EXTp_iff {k : ℕ} {α β : ℝ} :
    (α, β) ∈ EXTp k ↔
      1 ≤ k ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ (f : ℕ → ℕ) (Γ : Fin k → List Bool →. List Bool) (d : ℕ),
          Computable f ∧ Function.Injective f ∧ (∀ i : Fin k, Partrec (Γ i)) ∧
          ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
            (∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
            (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
              ∃ (i : Fin k) (τ : List Bool),
                τ ∈ Γ i σ ∧ β * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ)) := by
  rw [EXTp_def]
  rfl

/-- Every total extractor pair is also a partial extractor pair: `EXT k ⊆ EXTp k`. -/
theorem EXT_subset_EXTp (k : ℕ) : EXT k ⊆ EXTp k := by
  rintro ⟨α, β⟩ h
  rw [mem_EXT_iff] at h
  rw [mem_EXTp_iff]
  rcases h with ⟨hk, hα, hβ, f, Γ, d, hf, hinj, hΓ, hspec⟩
  refine ⟨hk, hα, hβ, f, fun i σ ↦ Part.some (Γ i σ), d, hf, hinj,
    fun i ↦ (hΓ i).partrec, fun n σ hlen ↦ ?_⟩
  obtain ⟨hlenΓ, himp⟩ := hspec n σ hlen
  refine ⟨fun i τ hτ ↦ ?_, fun hC ↦ ?_⟩
  · rw [Part.mem_some_iff] at hτ
    exact hτ ▸ hlenΓ i
  · obtain ⟨i, hi⟩ := himp hC
    exact ⟨i, Γ i σ, Part.mem_some _, hi⟩

/-- Monotonicity of `EXT k`: weakening source dimension bound (`α₁ ≤ α₂`) and strengthening target
dimension bound (`β₂ ≤ β₁`) preserves membership in `EXT k`. -/
theorem EXT.mono {k : ℕ} {α₁ α₂ β₁ β₂ : ℝ} (h : (α₁, β₁) ∈ EXT k)
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) (hβ₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ β₁) :
    (α₂, β₂) ∈ EXT k := by
  rw [mem_EXT_iff] at h ⊢
  rcases h with ⟨hk, hα₁, hβ₁, f, Γ, d, hf, hinj, hΓ, hspec⟩
  refine ⟨hk, ⟨hα₁.1.trans hα₁₂, hα₂⟩, ⟨hβ₀, hβ₂₁.trans hβ₁.2⟩, f, Γ, d, hf, hinj, hΓ,
    fun n σ hlen ↦ ?_⟩
  obtain ⟨hlenΓ, himp⟩ := hspec n σ hlen
  refine ⟨hlenΓ, fun hC ↦ ?_⟩
  have hC₁ : α₁ * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) := by
    have hmul : α₁ * (σ.length : ℝ) ≤ α₂ * (σ.length : ℝ) :=
      mul_le_mul_of_nonneg_right hα₁₂ (Nat.cast_nonneg _)
    linarith
  obtain ⟨i, hi⟩ := himp hC₁
  refine ⟨i, ?_⟩
  have hmul : β₂ * ((Γ i σ).length : ℝ) ≤ β₁ * ((Γ i σ).length : ℝ) :=
    mul_le_mul_of_nonneg_right hβ₂₁ (Nat.cast_nonneg _)
  linarith

/-- Monotonicity of `EXTp k` in `(α, β)` on `[0, 1]²`. -/
theorem EXTp.mono {k : ℕ} {α₁ α₂ β₁ β₂ : ℝ} (h : (α₁, β₁) ∈ EXTp k)
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) (hβ₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ β₁) :
    (α₂, β₂) ∈ EXTp k := by
  rw [mem_EXTp_iff] at h ⊢
  rcases h with ⟨hk, hα₁, hβ₁, f, Γ, d, hf, hinj, hΓ, hspec⟩
  refine ⟨hk, ⟨hα₁.1.trans hα₁₂, hα₂⟩, ⟨hβ₀, hβ₂₁.trans hβ₁.2⟩, f, Γ, d, hf, hinj, hΓ,
    fun n σ hlen ↦ ?_⟩
  obtain ⟨hlenΓ, himp⟩ := hspec n σ hlen
  refine ⟨hlenΓ, fun hC ↦ ?_⟩
  have hC₁ : α₁ * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) := by
    have hmul : α₁ * (σ.length : ℝ) ≤ α₂ * (σ.length : ℝ) :=
      mul_le_mul_of_nonneg_right hα₁₂ (Nat.cast_nonneg _)
    linarith
  obtain ⟨i, τ, hτ, hτC⟩ := himp hC₁
  refine ⟨i, τ, hτ, ?_⟩
  have hmul : β₂ * (τ.length : ℝ) ≤ β₁ * (τ.length : ℝ) :=
    mul_le_mul_of_nonneg_right hβ₂₁ (Nat.cast_nonneg _)
  linarith

/-- Optimal single-source extraction threshold `k * α / (1 + (k - 1) * α)` for `k` extractors at
input dimension `α`. -/
noncomputable def thresholdRatio (k : ℕ) (α : ℝ) : ℝ :=
  (k : ℝ) * α / (1 + ((k : ℝ) - 1) * α)

/-- Definitional unfolding for `thresholdRatio`. -/
theorem thresholdRatio_def (k : ℕ) (α : ℝ) :
    thresholdRatio k α = (k : ℝ) * α / (1 + ((k : ℝ) - 1) * α) := by rfl

@[simp, grind =] lemma thresholdRatio_one (α : ℝ) : thresholdRatio 1 α = α := by
  simp [thresholdRatio_def]

@[simp, grind =] lemma thresholdRatio_zero_right (k : ℕ) : thresholdRatio k 0 = 0 := by
  simp [thresholdRatio_def]

@[simp, grind =] lemma thresholdRatio_one_right {k : ℕ} (hk : 1 ≤ k) :
    thresholdRatio k 1 = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [thresholdRatio_def, mul_one, mul_one]
  have hden : 1 + ((k : ℝ) - 1) = (k : ℝ) := by ring
  rw [hden, div_self hk0]

/-- Denominator `1 + (k - 1) * α` is strictly positive whenever `k ≥ 1` and `α ≥ 0`. -/
lemma one_add_sub_one_mul_pos {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α) :
    0 < 1 + ((k : ℝ) - 1) * α := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  positivity

/-- Bounds `thresholdRatio k α ∈ (0, 1)` when `k ≥ 1` and `α ∈ (0, 1)`. -/
lemma thresholdRatio_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    thresholdRatio k α ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden := one_add_sub_one_mul_pos hk hα0.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [thresholdRatio_def]
  refine ⟨div_pos (mul_pos hkpos hα0) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith

/-- Whenever `β ≤ α` with `α, β ∈ [0, 1]` and `k ≥ 1`, `(α, β) ∈ EXT k` via the identity map. -/
theorem ext_of_le {k : ℕ} (hk : 1 ≤ k) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβα : β ≤ α) : (α, β) ∈ EXT k := by
  rw [mem_EXT_iff]
  refine ⟨hk, hα, hβ, id, fun _ ↦ id, 0, Computable.id, Function.injective_id,
    fun _ ↦ Computable.id, fun n σ hlen ↦ ⟨fun _ ↦ hlen, fun hC ↦ ?_⟩⟩
  refine ⟨⟨0, by omega⟩, ?_⟩
  have hmul : β * (σ.length : ℝ) ≤ α * (σ.length : ℝ) :=
    mul_le_mul_of_nonneg_right hβα (Nat.cast_nonneg _)
  simp only [Nat.cast_zero, add_zero, sub_zero, id_eq] at hC ⊢
  linarith

/-- For every `k ≥ 1` and `α ∈ [0, 1]`, `(α, 0) ∈ EXT k`. -/
theorem ext_zero_right {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (α, 0) ∈ EXT k :=
  ext_of_le hk hα ⟨le_rfl, zero_le_one⟩ hα.1

/-- For every `k ≥ 1` and `β ∈ [0, 1]`, `(1, β) ∈ EXT k`. -/
theorem ext_one_left {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (1, β) ∈ EXT k :=
  ext_of_le hk ⟨zero_le_one, le_rfl⟩ hβ hβ.2

/-- Increasing the extractor count preserves `EXT`: if `k₁ ≤ k₂` and `1 ≤ k₁`, then
`EXT k₁ ⊆ EXT k₂`. -/
theorem EXT.mono_k {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) : EXT k₁ ⊆ EXT k₂ := by
  rintro ⟨α, β⟩ h
  rw [mem_EXT_iff] at h ⊢
  rcases h with ⟨_, hα, hβ, f, Γ, d, hf, hinj, hΓ, hspec⟩
  refine ⟨hk₁.trans hk, hα, hβ, f, fun i ↦ if hi : i.1 < k₁ then Γ ⟨i.1, hi⟩ else Γ ⟨0, hk₁⟩,
    d, hf, hinj, fun i ↦ ?_, fun n σ hlen ↦ ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hΓ ⟨i.1, hi⟩
    · exact hΓ ⟨0, hk₁⟩
  · obtain ⟨hlenΓ, himp⟩ := hspec n σ hlen
    refine ⟨fun i ↦ ?_, fun hC ↦ ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hlenΓ ⟨i.1, hi⟩
      · exact hlenΓ ⟨0, hk₁⟩
    · obtain ⟨i, hi⟩ := himp hC
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, ?_⟩
      simpa [i.2] using hi

/-- Increasing the extractor count preserves `EXTp`: if `k₁ ≤ k₂` and `1 ≤ k₁`, then
`EXTp k₁ ⊆ EXTp k₂`. -/
theorem EXTp.mono_k {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) : EXTp k₁ ⊆ EXTp k₂ := by
  rintro ⟨α, β⟩ h
  rw [mem_EXTp_iff] at h ⊢
  rcases h with ⟨_, hα, hβ, f, Γ, d, hf, hinj, hΓ, hspec⟩
  refine ⟨hk₁.trans hk, hα, hβ, f, fun i ↦ if hi : i.1 < k₁ then Γ ⟨i.1, hi⟩ else Γ ⟨0, hk₁⟩,
    d, hf, hinj, fun i ↦ ?_, fun n σ hlen ↦ ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hΓ ⟨i.1, hi⟩
    · exact hΓ ⟨0, hk₁⟩
  · obtain ⟨hlenΓ, himp⟩ := hspec n σ hlen
    refine ⟨fun i τ hτ ↦ ?_, fun hC ↦ ?_⟩
    · dsimp only at hτ
      split_ifs at hτ with hi
      · exact hlenΓ ⟨i.1, hi⟩ τ hτ
      · exact hlenΓ ⟨0, hk₁⟩ τ hτ
    · obtain ⟨i, τ, hτ, hτC⟩ := himp hC
      exact ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, τ, by simpa [i.2] using hτ, hτC⟩

end ExtractorDefinitions

section HypergraphDefinitions

variable {V E : Type*}

/-- Edge pseudo-density `|E(G)| / |V(G)|^k` of a `MultiHypergraph`. -/
noncomputable def pseudoDensity (G : MultiHypergraph V E) (k : ℕ) : ℝ :=
  (#G.edges : ℝ) / (#G.verts : ℝ) ^ k

/-- Definitional unfolding for `pseudoDensity`. -/
theorem pseudoDensity_def (G : MultiHypergraph V E) (k : ℕ) :
    pseudoDensity G k = (#G.edges : ℝ) / (#G.verts : ℝ) ^ k := by rfl

lemma pseudoDensity_nonneg (G : MultiHypergraph V E) (k : ℕ) : 0 ≤ pseudoDensity G k := by
  rw [pseudoDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- The set `E(U)` of hyperedges of `G` whose incident vertices all belong to `U`. -/
noncomputable def inducedEdges (G : MultiHypergraph V E) (U : Finset V) : Finset E :=
  (G.induce U).edges

/-- Definitional unfolding for `inducedEdges`. -/
theorem inducedEdges_def (G : MultiHypergraph V E) (U : Finset V) :
    inducedEdges G U = (G.induce U).edges := by rfl

@[simp, grind =] lemma mem_inducedEdges_iff {G : MultiHypergraph V E} {U : Finset V} {e : E} :
    e ∈ inducedEdges G U ↔ e ∈ G.edges ∧ G.inc e ⊆ U := by
  rw [inducedEdges_def, MultiHypergraph.mem_induce_edges_iff]

/-- Number `e(U) = |E(U)|` of hyperedges of `G` contained in a vertex subset `U`. -/
noncomputable def edgeCount (G : MultiHypergraph V E) (U : Finset V) : ℕ :=
  #(inducedEdges G U)

/-- Definitional unfolding for `edgeCount`. -/
theorem edgeCount_def (G : MultiHypergraph V E) (U : Finset V) :
    edgeCount G U = #(inducedEdges G U) := by rfl

@[simp, grind =] lemma edgeCount_empty (G : MultiHypergraph V E)
    (hnonempty : ∀ e ∈ G.edges, (G.inc e).Nonempty) :
    edgeCount G ∅ = 0 := by
  rw [edgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_inducedEdges_iff] at he
  obtain ⟨v, hv⟩ := hnonempty e he.1
  exact Finset.notMem_empty v (he.2 hv)

lemma edgeCount_mono {G : MultiHypergraph V E} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    edgeCount G U₁ ≤ edgeCount G U₂ := by
  rw [edgeCount_def, edgeCount_def]
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_inducedEdges_iff] at he ⊢
  exact ⟨he.1, he.2.trans h⟩

lemma edgeCount_le_card_edges (G : MultiHypergraph V E) (U : Finset V) :
    edgeCount G U ≤ #G.edges := by
  rw [edgeCount_def]
  refine Finset.card_le_card fun e he ↦ (mem_inducedEdges_iff.mp he).1

lemma edgeCount_eq_zero_of_isUniform_of_card_lt {G : MultiHypergraph V E} {k : ℕ}
    (hk : G.IsUniform k) {U : Finset V} (hU : #U < k) :
    edgeCount G U = 0 := by
  rw [edgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_inducedEdges_iff] at he
  have hcard := (Finset.card_le_card he.2).trans_lt hU
  rw [hk e he.1] at hcard
  exact lt_irrefl k hcard

lemma edgeCount_univ [Fintype V] (G : MultiHypergraph V E) :
    edgeCount G Finset.univ = #G.edges := by
  rw [edgeCount_def]
  congr 1
  ext e
  simp [Finset.subset_univ]

/-- Canonical `1`-uniform multi-hypergraph on `Fin (2 ^ n)` whose `2 ^ n` hyperedges are the
singleton vertex sets `{v}`. -/
def singletonHypergraph (n : ℕ) : MultiHypergraph (Fin (2 ^ n)) (Fin (2 ^ n)) where
  verts := Finset.univ
  edges := Finset.univ
  inc v := {v}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding for `singletonHypergraph`. -/
theorem singletonHypergraph_def (n : ℕ) :
    (singletonHypergraph n).verts = Finset.univ ∧
      (singletonHypergraph n).edges = Finset.univ ∧
      ∀ v : Fin (2 ^ n), (singletonHypergraph n).inc v = {v} :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

lemma singletonHypergraph_spec (n : ℕ) :
    (singletonHypergraph n).verts = Finset.univ ∧
      (singletonHypergraph n).IsUniform 1 ∧
      #(singletonHypergraph n).edges = 2 ^ n ∧
      ∀ U : Finset (Fin (2 ^ n)), edgeCount (singletonHypergraph n) U = #U := by
  refine ⟨rfl, fun _ _ ↦ Finset.card_singleton _, by simp [singletonHypergraph], fun U ↦ ?_⟩
  rw [edgeCount_def]
  congr 1
  ext v
  simp [singletonHypergraph]

end HypergraphDefinitions

section SanityWitnesses

/-- Non-vacuity witness: `(1/2, 1/2) ∈ EXT 2 ∩ EXTp 2` and `edgeCount` on a 3-cycle edge. -/
theorem exists_nontrivial_ext_witness :
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ EXT 2 ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ EXTp 2 ∧
      edgeCount MultiHypergraph.regularCycleWitness {0, 1} = 1 := by
  refine ⟨ext_of_le (by omega) (by norm_num) (by norm_num) le_rfl,
    EXT_subset_EXTp 2 (ext_of_le (by omega) (by norm_num) (by norm_num) le_rfl), ?_⟩
  rw [edgeCount_def, inducedEdges_def]
  have hfilter : (MultiHypergraph.regularCycleWitness.induce {0, 1}).edges = {0} := by
    ext e
    rw [MultiHypergraph.mem_induce_edges_iff, MultiHypergraph.regularCycleWitness_def.2.1,
      Finset.mem_singleton]
    fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Finset.mem_univ,
        MultiHypergraph.regularCycleWitness_def, true_and] <;>
      decide
  rw [hfilter, Finset.card_singleton]

end SanityWitnesses

end Papers.arxiv_1806_05936

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_1812_09290.QuantumDefs
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Definitions for Round Elimination in Exact Communication Complexity

This module defines the shared graph parameters, communication problems, and exact classical,
quantum, entanglement-assisted, and non-signaling communication protocol models used across the
formalization of Briët, Buhrman, Leung, Piovesan, and Speelman, *Round elimination in exact
communication complexity* (`arXiv:1812.09290`).

## Main definitions

* `Papers.arxiv_1812_09290.binEntropyBits`: base-2 binary entropy `H(p)`.
* `Papers.arxiv_1812_09290.HasOrthogonalRep`, `Papers.arxiv_1812_09290.orthogonalRank`:
  complex orthonormal representations and the orthogonal rank `ξ(G)`.
* `Papers.arxiv_1812_09290.hammingDistGraph`, `Papers.arxiv_1812_09290.gkGraph`,
  `Papers.arxiv_1812_09290.listGraph`, `Papers.arxiv_1812_09290.kListFamily`,
  `Papers.arxiv_1812_09290.kSubsetListFamily`: graphs `H(n, d)`, `G_K`, `G_L`, and list
  families.
* `Papers.arxiv_1812_09290.ClassicalProtocol`: deterministic interactive two-party protocols
  where Bob produces the output from the transcript and his input, together with round-bounded
  communication complexities (`classicalCC`, `oneRoundClassicalCC`, `twoRoundClassicalCC`,
  `fourRoundClassicalCC`).
* `Papers.arxiv_1812_09290.QuantumProtocol`: multi-round unitary interactive quantum
  communication protocols (Yao–Kremer model) with final POVM measurement by Bob, together with
  `quantumCC`, `oneRoundQuantumCC`, `twoRoundQuantumCC`, and `rRoundQuantumCC`.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### 1. Base-2 Binary Entropy -/

section BinaryEntropy

/-- The base-2 binary entropy function `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)`, defined via
Mathlib's natural-logarithm `Real.binEntropy`. -/
@[expose] noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Base-2 logarithmic expansion of `binEntropyBits`. -/
theorem binEntropyBits_eq_logb (p : ℝ) :
    binEntropyBits p = -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]
  ring

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog]

/-- Symmetry of base-2 binary entropy: `H(1 - p) = H(p)`. -/
theorem binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits, binEntropyBits, Real.binEntropy_one_sub]

/-- Nonnegativity of `binEntropyBits` on `[0, 1]`. -/
theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_nonneg (by norm_num))

/-- Strict positivity of `binEntropyBits` on `(0, 1)`. -/
theorem binEntropyBits_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEntropyBits p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))

/-- Upper bound `H(p) ≤ 1`. -/
theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_one hlog).mpr Real.binEntropy_le_log_two

/-- `binEntropyBits` is strictly increasing on `[0, 1 / 2]`. -/
theorem binEntropyBits_strictMonoOn : StrictMonoOn binEntropyBits (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [one_div] at hx hy
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) hlog

/-- Continuity of `binEntropyBits`. -/
@[fun_prop]
theorem binEntropyBits_continuous : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const _

end BinaryEntropy

/-! ### 2. Complex Orthonormal Representations and Orthogonal Rank -/

section OrthogonalRank

variable {V W : Type*}

/-- A `d`-dimensional complex orthonormal representation of a simple graph `G` assigns a unit
vector in `ℂ^d` to each vertex such that adjacent vertices receive orthogonal vectors. -/
@[expose] def HasOrthogonalRep (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ φ : V → EuclideanSpace ℂ (Fin d),
    (∀ u, ‖φ u‖ = 1) ∧ ∀ u v, G.Adj u v → inner ℂ (φ u) (φ v) = 0

/-- Equivalence between unit-vector and nonzero-vector complex orthogonal representations. -/
theorem hasOrthogonalRep_iff_exists_ne_zero (G : SimpleGraph V) (d : ℕ) :
    HasOrthogonalRep G d ↔
      ∃ f : V → Fin d → ℂ, (∀ u, f u ≠ 0) ∧
        ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0 := by
  constructor
  · rintro ⟨φ, hnorm, horth⟩
    refine ⟨fun u ↦ (φ u).ofLp, fun u h0 ↦ ?_, fun u v huv ↦ ?_⟩
    · have h1 := hnorm u
      have hφ : φ u = 0 := WithLp.ofLp_injective 2 h0
      rw [hφ, norm_zero] at h1
      exact zero_ne_one h1
    · have h := horth u v huv
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  · rintro ⟨f, hne, horth⟩
    let v : V → EuclideanSpace ℂ (Fin d) := fun u ↦ WithLp.toLp 2 (f u)
    have hv : ∀ u, ‖v u‖ ≠ 0 := fun u h0 ↦ hne u (by
      have := norm_eq_zero.mp h0
      exact congrArg WithLp.ofLp this)
    refine ⟨fun u ↦ ((‖v u‖⁻¹ : ℝ) : ℂ) • v u, fun u ↦ ?_, fun u w huw ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hv u)]
    · rw [inner_smul_left, inner_smul_right]
      have h0 : inner ℂ (v u) (v w) = 0 := by
        simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth u w huw
      rw [h0, mul_zero, mul_zero]

/-- Monotonicity of complex orthonormal representability in ambient dimension. -/
theorem HasOrthogonalRep.mono {G : SimpleGraph V} {d d' : ℕ} (h : HasOrthogonalRep G d)
    (hle : d ≤ d') : HasOrthogonalRep G d' := by
  rw [hasOrthogonalRep_iff_exists_ne_zero] at h ⊢
  obtain ⟨f, hne, horth⟩ := h
  let g : V → Fin d' → ℂ := fun u k ↦ if hk : k.val < d then f u ⟨k.val, hk⟩ else 0
  refine ⟨g, fun u hg ↦ hne u (funext fun k ↦ by
    simpa [g, k.isLt] using congr_fun hg (Fin.castLE hle k)), fun u v huv ↦ ?_⟩
  have hfilt : (∑ k : Fin d', star (g u k) * g v k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d' ↦ k.val < d), star (g u k) * g v k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val < d <;> simp [g, hk]
  rw [hfilt, ← horth u v huv]
  exact (Finset.sum_bij (fun (k : Fin d) _ ↦ Fin.castLE hle k) (fun k _ ↦ by simp [k.isLt])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hle h)
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ by simp [g, k.isLt])).symm

/-- Subgraphs inherit complex orthonormal representations. -/
theorem HasOrthogonalRep.anti {G H : SimpleGraph V} {d : ℕ} (h : HasOrthogonalRep H d)
    (hle : G ≤ H) : HasOrthogonalRep G d :=
  let ⟨φ, hnorm, horth⟩ := h
  ⟨φ, hnorm, fun u v huv ↦ horth u v (hle huv)⟩

/-- Pulling back a complex orthonormal representation along a graph homomorphism. -/
theorem HasOrthogonalRep.comap {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : HasOrthogonalRep H d) (f : G →g H) : HasOrthogonalRep G d :=
  let ⟨φ, hnorm, horth⟩ := h
  ⟨fun v ↦ φ (f v), fun v ↦ hnorm (f v), fun u v huv ↦ horth (f u) (f v) (f.map_rel huv)⟩

/-- Graph isomorphisms preserve `d`-dimensional complex orthonormal representability. -/
theorem HasOrthogonalRep.congr {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ} (e : G ≃g H) :
    HasOrthogonalRep G d ↔ HasOrthogonalRep H d :=
  ⟨fun h ↦ h.comap e.symm.toHom, fun h ↦ h.comap e.toHom⟩

/-- A graph has a `0`-dimensional orthonormal representation iff its vertex set is empty. -/
@[simp]
theorem hasOrthogonalRep_zero_iff (G : SimpleGraph V) : HasOrthogonalRep G 0 ↔ IsEmpty V := by
  rw [hasOrthogonalRep_iff_exists_ne_zero]
  exact ⟨fun ⟨_, hne, _⟩ ↦ ⟨fun u ↦ hne u (funext fun k ↦ Fin.elim0 k)⟩,
    fun _ ↦ ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩

/-- Every proper `d`-coloring induces a `d`-dimensional complex orthonormal representation. -/
theorem HasOrthogonalRep.of_coloring {G : SimpleGraph V} {d : ℕ} (C : G.Coloring (Fin d)) :
    HasOrthogonalRep G d := by
  refine ⟨fun u ↦ EuclideanSpace.single (C u) 1, fun u ↦ by simp, fun u v huv ↦ ?_⟩
  rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_eq_of_ne (C.valid huv),
    mul_zero]

/-- Every `d`-colorable graph admits a `d`-dimensional complex orthonormal representation. -/
theorem HasOrthogonalRep.of_colorable {G : SimpleGraph V} {d : ℕ} (hc : G.Colorable d) :
    HasOrthogonalRep G d :=
  let ⟨C⟩ := hc
  HasOrthogonalRep.of_coloring C

/-- Every finite simple graph admits an orthonormal representation in dimension `|V|`. -/
theorem exists_hasOrthogonalRep_card [Fintype V] (G : SimpleGraph V) :
    HasOrthogonalRep G (Fintype.card V) :=
  HasOrthogonalRep.of_colorable G.colorable_of_fintype

/-- The complex orthogonal rank `ξ(G)` of a finite simple graph `G`: the minimum dimension `d`
admitting a `d`-dimensional complex orthonormal representation of `G`. -/
noncomputable def orthogonalRank [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card V, exists_hasOrthogonalRep_card G⟩

/-- Every finite simple graph has a complex orthonormal representation in dimension `ξ(G)`. -/
theorem hasOrthogonalRep_orthogonalRank [Fintype V] (G : SimpleGraph V) :
    HasOrthogonalRep G (orthogonalRank G) :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card V, exists_hasOrthogonalRep_card G⟩

/-- Upper bound on `orthogonalRank` from an explicit orthonormal representation. -/
theorem orthogonalRank_le_of_hasOrthogonalRep [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : HasOrthogonalRep G d) : orthogonalRank G ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card V, exists_hasOrthogonalRep_card G⟩ d h

/-- Characterization of `orthogonalRank G ≤ d`. -/
theorem orthogonalRank_le_iff [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    orthogonalRank G ≤ d ↔ HasOrthogonalRep G d :=
  ⟨fun hle ↦ (hasOrthogonalRep_orthogonalRank G).mono hle, orthogonalRank_le_of_hasOrthogonalRep⟩

/-- Every nonempty finite simple graph has strictly positive orthogonal rank. -/
theorem orthogonalRank_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < orthogonalRank G := by
  by_contra h0
  exact not_isEmpty_of_nonempty V ((hasOrthogonalRep_zero_iff G).mp
    ((Nat.eq_zero_of_not_pos h0) ▸ hasOrthogonalRep_orthogonalRank G))

/-- The orthogonal rank of a finite graph is at most its number of vertices. -/
theorem orthogonalRank_le_card [Fintype V] (G : SimpleGraph V) :
    orthogonalRank G ≤ Fintype.card V :=
  orthogonalRank_le_of_hasOrthogonalRep (exists_hasOrthogonalRep_card G)

/-- Monotonicity of orthogonal rank under subgraph inclusion. -/
@[gcongr]
theorem orthogonalRank_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    orthogonalRank G ≤ orthogonalRank H :=
  orthogonalRank_le_of_hasOrthogonalRep ((hasOrthogonalRep_orthogonalRank H).anti h)

/-- Graph homomorphisms give an inequality on orthogonal rank. -/
theorem orthogonalRank_le_of_hom [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : orthogonalRank G ≤ orthogonalRank H :=
  orthogonalRank_le_of_hasOrthogonalRep ((hasOrthogonalRep_orthogonalRank H).comap f)

/-- Graph isomorphisms preserve complex orthogonal rank. -/
theorem Iso.orthogonalRank_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : orthogonalRank G = orthogonalRank H :=
  le_antisymm (orthogonalRank_le_of_hom e.toHom) (orthogonalRank_le_of_hom e.symm.toHom)

/-- The orthogonal rank is bounded above by the chromatic number: `ξ(G) ≤ χ(G)`. -/
theorem orthogonalRank_le_chromaticNumber [Fintype V] (G : SimpleGraph V) :
    orthogonalRank G ≤ G.chromaticNumber.toNat :=
  orthogonalRank_le_of_hasOrthogonalRep
    (HasOrthogonalRep.of_colorable G.colorable_chromaticNumber_of_fintype)

/-- Every clique of `G` has cardinality at most `ξ(G)`. -/
theorem card_le_orthogonalRank_of_isClique [Fintype V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsClique (s : Set V)) : s.card ≤ orthogonalRank G := by
  classical
  obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank G
  have hO : Orthonormal ℂ (fun v : s ↦ φ v.1) := by
    rw [orthonormal_iff_ite]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    by_cases huv : u = v
    · subst huv
      simp [inner_self_eq_norm_sq_to_K, hnorm u]
    · have hne : (⟨u, hu⟩ : s) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
      simp only [hne, ↓reduceIte]
      exact horth u v (hs hu hv huv)
  have hli := hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe, finrank_euclideanSpace_fin] using hcard

/-- The clique number lower bounds the orthogonal rank: `ω(G) ≤ ξ(G)`. -/
theorem cliqueNum_le_orthogonalRank [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum ≤ orthogonalRank G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact card_le_orthogonalRank_of_isClique hs.isClique

/-- The `t`-fold suspension `∇^t G` of `G`: adds `t` universal vertices pairwise adjacent to each
other and to every vertex of `G`. -/
@[expose] def suspensionGraph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V ⊕ Fin t) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm, ne_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp_all⟩

/-- Suspension shifts complex orthogonal rank by `t`: `ξ(∇^t G) = ξ(G) + t`. -/
theorem orthogonalRank_suspensionGraph [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    orthogonalRank (suspensionGraph G t) = orthogonalRank G + t := by
  classical
  refine le_antisymm ?_ ?_
  · set d := orthogonalRank G
    obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank G
    let pad : V → EuclideanSpace ℂ (Fin (d + t)) := fun u ↦
      WithLp.toLp 2 fun k : Fin (d + t) ↦
        if hk : k.val < d then (φ u).ofLp ⟨k.val, hk⟩ else 0
    have hpad_inner : ∀ u v : V, inner ℂ (pad u) (pad v) = inner ℂ (φ u) (φ v) := fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      simp only [Pi.star_apply]
      have hfilt :
          (∑ k : Fin (d + t), (pad v).ofLp k * star ((pad u).ofLp k)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (d + t) ↦ k.val < d),
            (pad v).ofLp k * star ((pad u).ofLp k) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [pad]; split_ifs <;> simp
      rw [hfilt]
      exact Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin d))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
          Fin.ext rfl⟩)
        (fun k hk ↦ by simp [pad, (Finset.mem_filter.mp hk).2])
    refine orthogonalRank_le_of_hasOrthogonalRep ⟨fun x ↦ match x with
      | Sum.inl u => pad u
      | Sum.inr i => EuclideanSpace.single ⟨d + i.val, by omega⟩ 1, ?_, ?_⟩
    · rintro (u | i)
      · have hsq : ((‖pad u‖ ^ 2 : ℝ) : ℂ) = ((‖φ u‖ ^ 2 : ℝ) : ℂ) := by
          have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pad u)
          have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ u)
          rw [hpad_inner] at h1
          simpa [Complex.ofReal_pow] using h1.symm.trans h2
        have hsq' : ‖pad u‖ ^ 2 = 1 ^ 2 := by
          rw [← hnorm u]; exact Complex.ofReal_injective hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq'
      · simp
    · rintro (u | i) (v | j) hxy
      · rw [hpad_inner]; exact horth u v hxy
      · rw [EuclideanSpace.inner_single_right]; simp [pad, show ¬ (d + j.val < d) by omega]
      · rw [EuclideanSpace.inner_single_left]; simp [pad, show ¬ (d + i.val < d) by omega]
      · rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single]
        have hne : (⟨d + j.val, by omega⟩ : Fin (d + t)) ≠ ⟨d + i.val, by omega⟩ := fun h ↦
          hxy (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm
        rw [Pi.single_eq_of_ne hne.symm, mul_zero]
  · set D := orthogonalRank (suspensionGraph G t)
    obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank (suspensionGraph G t)
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin D)) :=
      Submodule.span ℂ (Set.range fun i : Fin t ↦ φ (Sum.inr i))
    have hO : Orthonormal ℂ (fun i : Fin t ↦ φ (Sum.inr i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij; simp [inner_self_eq_norm_sq_to_K, hnorm]
      · simp only [hij, ↓reduceIte]
        exact horth (Sum.inr i) (Sum.inr j) hij
    have hfinW : Module.finrank ℂ W = t := by
      rw [finrank_span_eq_card hO.linearIndependent, Fintype.card_fin]
    have hle : t ≤ D := by
      have h := Submodule.finrank_le W
      rw [hfinW, finrank_euclideanSpace_fin] at h
      exact h
    have hfinWperp : Module.finrank ℂ Wᗮ = D - t := by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [hfinW, finrank_euclideanSpace_fin] at hsum
      omega
    let b := (stdOrthonormalBasis ℂ Wᗮ).reindex (finCongr hfinWperp)
    have hmem : ∀ u : V, φ (Sum.inl u) ∈ Wᗮ := fun u ↦ by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact horth (Sum.inr i) (Sum.inl u) trivial
    have hrep : HasOrthogonalRep G (D - t) :=
      ⟨fun u ↦ b.repr ⟨φ (Sum.inl u), hmem u⟩,
        fun u ↦ by rw [LinearIsometryEquiv.norm_map]; exact hnorm (Sum.inl u),
        fun u v huv ↦ by rw [LinearIsometryEquiv.inner_map_map]; exact horth (Sum.inl u) _ huv⟩
    have hle' := orthogonalRank_le_of_hasOrthogonalRep hrep
    omega

end OrthogonalRank

/-! ### 3. Hamming Distance Graphs, List Graphs, and Special Families -/

section GraphsAndLists

/-- The graph `H(n, d)` on `{0, 1}^n` where two bit strings are adjacent iff their Hamming
distance is exactly `d`. -/
@[expose] def hammingDistGraph (n d : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := x ≠ y ∧ hammingDist x y = d
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `hammingDistGraph`. -/
theorem hammingDistGraph_adj {n d : ℕ} {x y : Fin n → Bool} :
    (hammingDistGraph n d).Adj x y ↔ x ≠ y ∧ hammingDist x y = d :=
  Iff.rfl

/-- For `d > 0`, adjacency in `H(n, d)` is equivalent to `hammingDist x y = d`. -/
theorem hammingDistGraph_adj_of_pos {n d : ℕ} (hd : 0 < d) {x y : Fin n → Bool} :
    (hammingDistGraph n d).Adj x y ↔ hammingDist x y = d :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun hxy ↦ by subst hxy; simp at h; omega, h⟩⟩

/-- The graph `G_K` on `{0, 1}^n` where two bit strings are adjacent iff their Hamming distance
is at least `n / 2` (and nonzero). -/
@[expose] def gkGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := x ≠ y ∧ n / 2 ≤ hammingDist x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `gkGraph`. -/
theorem gkGraph_adj {n : ℕ} {x y : Fin n → Bool} :
    (gkGraph n).Adj x y ↔ x ≠ y ∧ n / 2 ≤ hammingDist x y :=
  Iff.rfl

/-- The confusability graph `G_L` associated with a list family `L : Finset (Finset X)`: two
distinct elements are adjacent iff they appear together in some list `S ∈ L`. -/
@[expose] def listGraph {X : Type*} (L : Finset (Finset X)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ S ∈ L, x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ ⟨hne, S, hS, hx, hy⟩ ↦ ⟨hne.symm, S, hS, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `listGraph`. -/
theorem listGraph_adj {X : Type*} {L : Finset (Finset X)} {x y : X} :
    (listGraph L).Adj x y ↔ x ≠ y ∧ ∃ S ∈ L, x ∈ S ∧ y ∈ S :=
  Iff.rfl

/-- Maximum cardinality `ω(L) = max { |S| | S ∈ L }` of a list in `L`. -/
@[expose] def maxListCard {X : Type*} (L : Finset (Finset X)) : ℕ :=
  L.sup Finset.card

/-- Every list in `L` has size at most `maxListCard L`. -/
theorem card_le_maxListCard {X : Type*} {L : Finset (Finset X)} {S : Finset X} (hS : S ∈ L) :
    S.card ≤ maxListCard L :=
  Finset.le_sup (f := Finset.card) hS

/-- A nonempty list family attains `maxListCard L`. -/
theorem exists_mem_card_eq_maxListCard {X : Type*} {L : Finset (Finset X)} (hL : L.Nonempty) :
    ∃ S ∈ L, S.card = maxListCard L := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image L Finset.card hL
  refine ⟨S, hS, le_antisymm (card_le_maxListCard hS) ?_⟩
  exact Finset.sup_le fun T hT ↦ hmax T hT

/-- Every list `S ∈ L` is a clique in `listGraph L`. -/
theorem isClique_of_mem_listFamily {X : Type*} {L : Finset (Finset X)} {S : Finset X}
    (hS : S ∈ L) : (listGraph L).IsClique (S : Set X) :=
  fun _ hx _ hy hne ↦ ⟨hne, S, hS, hx, hy⟩

/-- The largest list size lower bounds the chromatic number of `G_L`: `ω(L) ≤ χ(G_L)`. -/
theorem maxListCard_le_chromaticNumber {X : Type*} [Finite X] (L : Finset (Finset X)) :
    maxListCard L ≤ (listGraph L).chromaticNumber.toNat := by
  have := Fintype.ofFinite X
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [maxListCard]
  · obtain ⟨S, hS, hcard⟩ := exists_mem_card_eq_maxListCard hL
    have hclq : S.card ≤ (listGraph L).cliqueNum :=
      (isClique_of_mem_listFamily hS).card_le_cliqueNum
    have hchi : (listGraph L).cliqueNum ≤ (listGraph L).chromaticNumber.toNat := by
      have h1 := (listGraph L).cliqueNum_le_chromaticNumber
      have hle : (listGraph L).chromaticNumber ≤ (Fintype.card X : ℕ∞) :=
        (listGraph L).colorable_of_fintype.chromaticNumber_le
      have hne : (listGraph L).chromaticNumber ≠ ⊤ :=
        ne_of_lt (hle.trans_lt (WithTop.coe_lt_top _))
      exact_mod_cast (ENat.natCast_toNat hne).symm ▸ h1
    omega

/-- The family `binom([N], k)` of all `k`-element subsets of `Fin N`. -/
@[expose] def kSubsetListFamily (N k : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard k

/-- When `2 ≤ k ≤ N`, the graph of `binom([N], k)` is the complete graph `⊤` on `Fin N`. -/
theorem listGraph_kSubsetListFamily {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    listGraph (kSubsetListFamily N k) = (⊤ : SimpleGraph (Fin N)) := by
  ext x y
  simp only [listGraph_adj, SimpleGraph.top_adj, kSubsetListFamily, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, and_iff_left_iff_imp]
  intro hxy
  have hcard : ({x, y} : Finset (Fin N)).card = 2 := Finset.card_pair hxy
  have hrem : k - 2 ≤ (Finset.univ \ ({x, y} : Finset (Fin N))).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
  refine ⟨{x, y} ∪ T, ?_, Finset.mem_union_left _ (Finset.mem_insert_self x _),
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  have hdisj : Disjoint ({x, y} : Finset (Fin N)) T :=
    Finset.disjoint_left.mpr fun z hz hT ↦ (Finset.mem_sdiff.mp (hTsub hT)).2 hz
  rw [Finset.card_union_of_disjoint hdisj, hcard, hTcard]
  omega

/-- For `k ≤ N`, `maxListCard (kSubsetListFamily N k) = k`. -/
theorem maxListCard_kSubsetListFamily {N k : ℕ} (hkN : k ≤ N) :
    maxListCard (kSubsetListFamily N k) = k := by
  have hne : (kSubsetListFamily N k).Nonempty := by
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa using hkN)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
  obtain ⟨S, hS, hcard⟩ := exists_mem_card_eq_maxListCard hne
  rw [← hcard, (Finset.mem_powersetCard.mp hS).2]

/-- A subset `S ⊆ {0, 1}^n` is `d`-equidistant if every pair of distinct elements has Hamming
distance `d`. -/
@[expose] def IsEquidistant (n d : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → hammingDist x y = d

/-- The family `L_d` of all `d`-equidistant subsets of `{0, 1}^n` of maximal cardinality. -/
noncomputable def equidistantMaxFamily (n d : ℕ) : Finset (Finset (Fin n → Bool)) := by
  classical
  let allEq := (Finset.univ : Finset (Finset (Fin n → Bool))).filter (IsEquidistant n d)
  let M := allEq.sup Finset.card
  exact allEq.filter (fun S ↦ S.card = M)

/-- The family `K = L_{n/2} ∪ ... ∪ L_n` of maximal equidistant lists of distance in
`{n/2, ..., n}`. -/
@[expose] noncomputable def kListFamily (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  (Finset.Icc (n / 2) n).biUnion (equidistantMaxFamily n)

/-- Every `S ∈ equidistantMaxFamily n d` is `d`-equidistant. -/
theorem isEquidistant_of_mem_equidistantMaxFamily {n d : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S ∈ equidistantMaxFamily n d) : IsEquidistant n d S := by
  classical
  simp only [equidistantMaxFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact hS.1

/-- For `1 ≤ d ≤ n`, every list in `equidistantMaxFamily n d` has cardinality at least `2`. -/
theorem two_le_card_of_mem_equidistantMaxFamily {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {S : Finset (Fin n → Bool)} (hS : S ∈ equidistantMaxFamily n d) : 2 ≤ S.card := by
  classical
  simp only [equidistantMaxFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  let x₀ : Fin n → Bool := fun _ ↦ false
  let y₀ : Fin n → Bool := fun i ↦ decide (i.val < d)
  have hdist : hammingDist x₀ y₀ = d := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x₀ i ≠ y₀ i) =
        Finset.univ.filter fun i : Fin n ↦ i.val < d := by
      ext i; simp [x₀, y₀]
    rw [hammingDist, hfilt]
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < d).card = (Finset.range d).card := by
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hdn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hne : x₀ ≠ y₀ := fun h ↦ by rw [h, hammingDist_self] at hdist; omega
  have hpair_eq : IsEquidistant n d ({x₀, y₀} : Finset (Fin n → Bool)) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdist
    · rw [hammingDist_comm]; exact hdist
    · exact absurd rfl hab
  have hmem : ({x₀, y₀} : Finset (Fin n → Bool)) ∈
      (Finset.univ : Finset (Finset (Fin n → Bool))).filter (IsEquidistant n d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair_eq⟩
  have hle := Finset.le_sup (f := Finset.card) hmem
  rw [Finset.card_pair hne] at hle
  omega

/-- For even `n ≥ 2`, the confusability graph of `kListFamily n` is `gkGraph n`. -/
theorem listGraph_kListFamily {n : ℕ} (hn : 2 ≤ n) :
    listGraph (kListFamily n) = gkGraph n := by
  classical
  ext x y
  simp only [listGraph_adj, gkGraph_adj, kListFamily, Finset.mem_biUnion, Finset.mem_Icc]
  refine and_congr_right fun hxy ↦ ⟨?_, ?_⟩
  · rintro ⟨S, ⟨d, ⟨hd1, _⟩, hSd⟩, hx, hy⟩
    rw [isEquidistant_of_mem_equidistantMaxFamily hSd x hx y hy hxy]
    exact hd1
  · intro hdist
    set d := hammingDist x y
    have hd_le : d ≤ n := by
      simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
    have hd1 : 1 ≤ d := by omega
    let allEq := (Finset.univ : Finset (Finset (Fin n → Bool))).filter (IsEquidistant n d)
    have hallEq_ne : allEq.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩⟩
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image allEq Finset.card hallEq_ne
    have hS₀_in : S₀ ∈ equidistantMaxFamily n d := by
      simp only [equidistantMaxFamily, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.mp hS₀_mem).2,
        le_antisymm (Finset.le_sup (f := Finset.card) hS₀_mem)
          (Finset.sup_le fun T hT ↦ hS₀_max T hT)⟩
    have h2 := two_le_card_of_mem_equidistantMaxFamily hd1 hd_le hS₀_in
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
    have huv_dist : hammingDist u v = d :=
      isEquidistant_of_mem_equidistantMaxFamily hS₀_in u hu v hv huv
    let A := Finset.univ.filter fun i : Fin n ↦ u i ≠ v i
    let B := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
    have hcardAB : A.card = B.card := huv_dist
    obtain ⟨e₁⟩ := Fintype.truncEquivOfCardEq (by simpa [Fintype.card_coe] using hcardAB :
      Fintype.card {i : Fin n // i ∈ A} = Fintype.card {i : Fin n // i ∈ B})
    obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp only [Fintype.card_coe, hcardAB] :
      Fintype.card {i : Fin n // i ∉ A} = Fintype.card {i : Fin n // i ∉ B})
    let π : Fin n ≃ Fin n :=
      (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ B)))
    have hπ_mem : ∀ i : Fin n, π i ∈ B ↔ i ∈ A := fun i ↦ by
      by_cases hi : i ∈ A
      · have : π i = (e₁ ⟨i, hi⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_pos hi]
        rw [this]; simp [hi, (e₁ ⟨i, hi⟩).2]
      · have : π i = (e₂ ⟨i, hi⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_neg hi]
        rw [this]; simp [hi, (e₂ ⟨i, hi⟩).2]
    let f : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun w j ↦ xor (xor (w (π.symm j)) (u (π.symm j))) (x j)
        invFun := fun z i ↦ xor (xor (z (π i)) (x (π i))) (u i)
        left_inv := fun w ↦ funext fun i ↦ by
          simp only [Equiv.symm_apply_apply]
          cases w i <;> cases u i <;> cases x (π i) <;> rfl
        right_inv := fun z ↦ funext fun j ↦ by
          simp only [Equiv.apply_symm_apply]
          cases z j <;> cases u (π.symm j) <;> cases x j <;> rfl }
    have hf_iso : ∀ a b, hammingDist (f a) (f b) = hammingDist a b := by
      intro a b
      unfold hammingDist
      refine Finset.card_bij (fun j _ ↦ π.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.coe_fn_mk] at hj ⊢
        intro heq; apply hj; rw [heq]
      · intro j₁ _ j₂ _ h; exact π.symm.injective h
      · intro i hi
        refine ⟨π i, ?_, π.symm_apply_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.coe_fn_mk,
          Equiv.symm_apply_apply] at hi ⊢
        intro heq
        apply hi
        cases ha : a i <;> cases hb : b i <;> cases hu' : u i <;> cases hx' : x (π i) <;>
          simp [ha, hb, hu', hx'] at heq ⊢
    have hfu : f u = x := funext fun j ↦ by
      simp only [f, Equiv.coe_fn_mk]
      cases u (π.symm j) <;> cases x j <;> rfl
    have hfv : f v = y := funext fun j ↦ by
      simp only [f, Equiv.coe_fn_mk]
      have hiff : j ∈ B ↔ π.symm j ∈ A := by
        have := hπ_mem (π.symm j)
        rwa [Equiv.apply_symm_apply] at this
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases hv' : v (π.symm j) <;> cases hu' : u (π.symm j) <;>
        cases hx' : x j <;> cases hy' : y j <;> simp [hv', hu', hx', hy'] at hiff ⊢
    let S := S₀.image f
    have hS_eq : IsEquidistant n d S := by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      rw [hf_iso]
      exact isEquidistant_of_mem_equidistantMaxFamily hS₀_in a' ha' b' hb'
        fun h ↦ hab (congrArg f h)
    have hS_card : S.card = S₀.card := Finset.card_image_of_injective S₀ f.injective
    have hS_in : S ∈ equidistantMaxFamily n d := by
      simp only [equidistantMaxFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hS₀_in ⊢
      exact ⟨hS_eq, hS_card.trans hS₀_in.2⟩
    exact ⟨S, ⟨d, ⟨hdist, hd_le⟩, hS_in⟩,
      Finset.mem_image.mpr ⟨u, hu, hfu⟩, Finset.mem_image.mpr ⟨v, hv, hfv⟩⟩

end GraphsAndLists

/-! ### 4. Classical Exact Communication Protocols (Bob Outputs Locally) -/

section ClassicalProtocols

/-- The two parties in a two-party communication protocol. -/
inductive Speaker where
  /-- Alice, holding input `x : X`. -/
  | alice
  /-- Bob, holding input `y : Y` and producing the final output. -/
  | bob
  deriving DecidableEq, Repr

/-- A deterministic two-party communication protocol tree where Alice holds `x : X`, Bob holds
`y : Y`, internal nodes transmit one bit from either Alice or Bob, and each leaf applies Bob's
local output function `Y → Z` to Bob's input. -/
inductive ClassicalProtocol (X Y Z : Type*) where
  /-- Protocol terminates; Bob locally computes `out y`. -/
  | output (out : Y → Z)
  /-- Alice sends one bit `send x` and continues with `ifFalse` or `ifTrue`. -/
  | alice (send : X → Bool) (ifFalse ifTrue : ClassicalProtocol X Y Z)
  /-- Bob sends one bit `send y` and continues with `ifFalse` or `ifTrue`. -/
  | bob (send : Y → Bool) (ifFalse ifTrue : ClassicalProtocol X Y Z)

namespace ClassicalProtocol

variable {X Y Z : Type*}

/-- The output of a classical protocol on inputs `(x, y)`. -/
@[expose] def run : ClassicalProtocol X Y Z → X → Y → Z
  | .output out, _, y => out y
  | .alice send p₀ p₁, x, y => cond (send x) (p₁.run x y) (p₀.run x y)
  | .bob send p₀ p₁, x, y => cond (send y) (p₁.run x y) (p₀.run x y)

/-- Worst-case number of bits transmitted by the protocol (tree depth). -/
@[expose] def depth : ClassicalProtocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of leaves (transcripts) of a classical protocol. -/
@[expose] def leafCount : ClassicalProtocol X Y Z → ℕ
  | .output _ => 1
  | .alice _ p₀ p₁ => p₀.leafCount + p₁.leafCount
  | .bob _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- Every protocol has at least one leaf. -/
theorem leafCount_pos (p : ClassicalProtocol X Y Z) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.zero_lt_one
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp only [leafCount]; omega

/-- A protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (p : ClassicalProtocol X Y Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp [leafCount, depth]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [leafCount, depth, pow_succ, mul_two]
    have h0 : 2 ^ p₀.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h1 : 2 ^ p₁.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- The leaf reached on inputs `(x, y)`. -/
@[expose] def leaf : (p : ClassicalProtocol X Y Z) → X → Y → Fin p.leafCount
  | .output _, _, _ => ⟨0, Nat.zero_lt_one⟩
  | .alice send p₀ p₁, x, y =>
    cond (send x) (Fin.natAdd p₀.leafCount (p₁.leaf x y)) (Fin.castAdd p₁.leafCount (p₀.leaf x y))
  | .bob send p₀ p₁, x, y =>
    cond (send y) (Fin.natAdd p₀.leafCount (p₁.leaf x y)) (Fin.castAdd p₁.leafCount (p₀.leaf x y))

/-- Bob's local output function at each leaf. -/
@[expose] def leafOut : (p : ClassicalProtocol X Y Z) → Fin p.leafCount → Y → Z
  | .output out => fun _ ↦ out
  | .alice _ p₀ p₁ => Fin.append p₀.leafOut p₁.leafOut
  | .bob _ p₀ p₁ => Fin.append p₀.leafOut p₁.leafOut

/-- Alice's side of the combinatorial rectangle for each leaf. -/
@[expose] def leafAlice : (p : ClassicalProtocol X Y Z) → Fin p.leafCount → Set X
  | .output _ => fun _ ↦ Set.univ
  | .alice send p₀ p₁ =>
    Fin.append (fun i ↦ {x | send x = false} ∩ p₀.leafAlice i)
      (fun i ↦ {x | send x = true} ∩ p₁.leafAlice i)
  | .bob _ p₀ p₁ => Fin.append p₀.leafAlice p₁.leafAlice

/-- Bob's side of the combinatorial rectangle for each leaf. -/
@[expose] def leafBob : (p : ClassicalProtocol X Y Z) → Fin p.leafCount → Set Y
  | .output _ => fun _ ↦ Set.univ
  | .alice _ p₀ p₁ => Fin.append p₀.leafBob p₁.leafBob
  | .bob send p₀ p₁ =>
    Fin.append (fun i ↦ {y | send y = false} ∩ p₀.leafBob i)
      (fun i ↦ {y | send y = true} ∩ p₁.leafBob i)

/-- The protocol reaches leaf `i` on `(x, y)` iff `x ∈ leafAlice i` and `y ∈ leafBob i`. -/
theorem leaf_eq_iff {p : ClassicalProtocol X Y Z} {x : X} {y : Y} {i : Fin p.leafCount} :
    p.leaf x y = i ↔ x ∈ p.leafAlice i ∧ y ∈ p.leafBob i := by
  have hcn : ∀ {m n : ℕ} (a : Fin m) (b : Fin n), Fin.castAdd n a ≠ Fin.natAdd m b :=
    fun a b h ↦ by have := congrArg Fin.val h; simp at this; omega
  induction p with
  | output _ =>
    simp only [leaf, leafAlice, leafBob, Set.mem_univ, and_self, iff_true]
    exact Fin.ext (by have := i.isLt; simp only [leafCount] at this; dsimp; omega)
  | alice send p₀ p₁ ih₀ ih₁ =>
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · cases h : send x
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_left, true_and]
        exact (Fin.castAdd_inj.trans ih₀)
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_left, Bool.true_eq_false, false_and, iff_false]
        exact (hcn _ _).symm
    · cases h : send x
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_right, Bool.false_eq_true, false_and, iff_false]
        exact hcn _ _
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_right, true_and]
        exact ((Fin.natAdd_injective _ _).eq_iff.trans ih₁)
  | bob send p₀ p₁ ih₀ ih₁ =>
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · cases h : send y
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_left, true_and]
        exact (Fin.castAdd_inj.trans ih₀)
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_left, Bool.true_eq_false, false_and, and_false, iff_false]
        exact (hcn _ _).symm
    · cases h : send y
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_right, Bool.false_eq_true, false_and, and_false, iff_false]
        exact hcn _ _
      · simp only [leafCount, leaf, leafAlice, leafBob, h, cond, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Fin.append_right, true_and]
        exact ((Fin.natAdd_injective _ _).eq_iff.trans ih₁)

/-- The output of `p` on `(x, y)` equals the leaf's output function evaluated at `y`. -/
theorem run_eq_leafOut_leaf (p : ClassicalProtocol X Y Z) (x : X) (y : Y) :
    p.run x y = p.leafOut (p.leaf x y) y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;> simp [run, leaf, leafOut, h, cond, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases h : send y <;> simp [run, leaf, leafOut, h, cond, ih₀, ih₁]

/-- Predicate that a protocol is one-round from Alice to Bob (no `bob` message nodes). -/
@[expose] def OnlyAlice : ClassicalProtocol X Y Z → Prop
  | .output _ => True
  | .alice _ p₀ p₁ => p₀.OnlyAlice ∧ p₁.OnlyAlice
  | .bob _ _ _ => False

/-- Number of speaker-alternation rounds given the previous speaker. -/
@[expose] def roundsFrom : Option Speaker → ClassicalProtocol X Y Z → ℕ
  | _, .output _ => 0
  | cur, .alice _ p₀ p₁ =>
    (if cur = some .alice then 0 else 1) +
      max (p₀.roundsFrom (some .alice)) (p₁.roundsFrom (some .alice))
  | cur, .bob _ p₀ p₁ =>
    (if cur = some .bob then 0 else 1) +
      max (p₀.roundsFrom (some .bob)) (p₁.roundsFrom (some .bob))

/-- Total number of communication rounds of a classical protocol. -/
@[expose] def rounds (p : ClassicalProtocol X Y Z) : ℕ :=
  p.roundsFrom none

/-- A one-round Alice-to-Bob protocol uses at most one round. -/
theorem rounds_le_one_of_onlyAlice {p : ClassicalProtocol X Y Z} (hp : p.OnlyAlice) :
    p.rounds ≤ 1 := by
  have haux : ∀ (q : ClassicalProtocol X Y Z), q.OnlyAlice → q.roundsFrom (some .alice) = 0 := by
    intro q hq
    induction q with
    | output _ => rfl
    | alice _ q₀ q₁ ih₀ ih₁ => simp [roundsFrom, ih₀ hq.1, ih₁ hq.2]
    | bob _ _ _ => exact False.elim hq
  cases p with
  | output _ => simp [rounds, roundsFrom]
  | alice _ p₀ p₁ => simp [rounds, roundsFrom, haux p₀ hp.1, haux p₁ hp.2]
  | bob _ _ _ => exact False.elim hp

/-- In a one-round Alice-to-Bob protocol, the leaf reached does not depend on Bob's input. -/
theorem leaf_eq_of_onlyAlice {p : ClassicalProtocol X Y Z} (hp : p.OnlyAlice)
    (x : X) (y y' : Y) : p.leaf x y = p.leaf x y' := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;> simp [leaf, h, ih₀ hp.1, ih₁ hp.2]
  | bob _ _ _ => exact False.elim hp

/-- Alice sends `n` bits (`Fin n → Bool`) and continues with `cont`. -/
def aliceSend : (n : ℕ) → (X → Fin n → Bool) →
    ((Fin n → Bool) → ClassicalProtocol X Y Z) → ClassicalProtocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | n + 1, msg, cont =>
    .alice (fun x ↦ msg x 0)
      (aliceSend n (fun x ↦ Fin.tail (msg x)) fun m ↦ cont (Fin.cons false m))
      (aliceSend n (fun x ↦ Fin.tail (msg x)) fun m ↦ cont (Fin.cons true m))

/-- Running `aliceSend` runs the continuation on Alice's message. -/
@[simp]
theorem run_aliceSend (n : ℕ) (msg : X → Fin n → Bool)
    (cont : (Fin n → Bool) → ClassicalProtocol X Y Z) (x : X) (y : Y) :
    (aliceSend n msg cont).run x y = (cont (msg x)).run x y := by
  induction n with
  | zero => rw [aliceSend, Subsingleton.elim (msg x) Fin.elim0]
  | succ n ih =>
    simp only [aliceSend, run, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg x)]
    cases msg x 0 <;> rfl

/-- Depth bound for `aliceSend`. -/
theorem depth_aliceSend_le {n d : ℕ} {msg : X → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z} (h : ∀ m, (cont m).depth ≤ d) :
    (aliceSend n msg cont).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [aliceSend] using h _
  | succ n ih =>
    simp only [aliceSend, depth]
    have h₀ := ih (msg := fun x ↦ Fin.tail (msg x)) (cont := fun m ↦ cont (Fin.cons false m))
      fun m ↦ h _
    have h₁ := ih (msg := fun x ↦ Fin.tail (msg x)) (cont := fun m ↦ cont (Fin.cons true m))
      fun m ↦ h _
    omega

/-- `aliceSend` followed by `OnlyAlice` continuations is `OnlyAlice`. -/
theorem onlyAlice_aliceSend {n : ℕ} {msg : X → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z} (h : ∀ m, (cont m).OnlyAlice) :
    (aliceSend n msg cont).OnlyAlice := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    exact ⟨ih (msg := fun x ↦ Fin.tail (msg x)) (fun m ↦ h _),
      ih (msg := fun x ↦ Fin.tail (msg x)) (fun m ↦ h _)⟩

/-- Round bound for `aliceSend` starting from Alice's turn. -/
theorem roundsFrom_aliceSend_le {n r : ℕ} {msg : X → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z}
    (h : ∀ m, (cont m).roundsFrom (some .alice) ≤ r) :
    (aliceSend n msg cont).roundsFrom (some .alice) ≤ r := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [aliceSend, roundsFrom, ↓reduceIte, zero_add, max_le_iff]
    exact ⟨ih (msg := fun x ↦ Fin.tail (msg x)) (fun m ↦ h _),
      ih (msg := fun x ↦ Fin.tail (msg x)) (fun m ↦ h _)⟩

/-- Round bound for `aliceSend` from any prior speaker. -/
theorem roundsFrom_aliceSend_le_succ {cur : Option Speaker} {n r : ℕ} {msg : X → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z}
    (h : ∀ m, (cont m).roundsFrom (some .alice) ≤ r) :
    (aliceSend n msg cont).roundsFrom cur ≤ r + 1 := by
  cases n with
  | zero =>
    have h0 := h Fin.elim0
    cases hm : cont Fin.elim0 with
    | output _ => simp [aliceSend, hm, roundsFrom]
    | alice s p₀ p₁ =>
      simp only [aliceSend, hm, roundsFrom] at h0 ⊢
      split_ifs <;> omega
    | bob s p₀ p₁ =>
      simp only [aliceSend, hm, roundsFrom] at h0 ⊢
      split_ifs <;> omega
  | succ n =>
    simp only [aliceSend, roundsFrom]
    have h₀ := roundsFrom_aliceSend_le (msg := fun x ↦ Fin.tail (msg x))
      (cont := fun m ↦ cont (Fin.cons false m)) (fun m ↦ h _)
    have h₁ := roundsFrom_aliceSend_le (msg := fun x ↦ Fin.tail (msg x))
      (cont := fun m ↦ cont (Fin.cons true m)) (fun m ↦ h _)
    split_ifs <;> omega

/-- Bob sends `n` bits (`Fin n → Bool`) and continues with `cont`. -/
def bobSend : (n : ℕ) → (Y → Fin n → Bool) →
    ((Fin n → Bool) → ClassicalProtocol X Y Z) → ClassicalProtocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | n + 1, msg, cont =>
    .bob (fun y ↦ msg y 0)
      (bobSend n (fun y ↦ Fin.tail (msg y)) fun m ↦ cont (Fin.cons false m))
      (bobSend n (fun y ↦ Fin.tail (msg y)) fun m ↦ cont (Fin.cons true m))

/-- Running `bobSend` runs the continuation on Bob's message. -/
@[simp]
theorem run_bobSend (n : ℕ) (msg : Y → Fin n → Bool)
    (cont : (Fin n → Bool) → ClassicalProtocol X Y Z) (x : X) (y : Y) :
    (bobSend n msg cont).run x y = (cont (msg y)).run x y := by
  induction n with
  | zero => rw [bobSend, Subsingleton.elim (msg y) Fin.elim0]
  | succ n ih =>
    simp only [bobSend, run, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg y)]
    cases msg y 0 <;> rfl

/-- Depth bound for `bobSend`. -/
theorem depth_bobSend_le {n d : ℕ} {msg : Y → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z} (h : ∀ m, (cont m).depth ≤ d) :
    (bobSend n msg cont).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [bobSend] using h _
  | succ n ih =>
    simp only [bobSend, depth]
    have h₀ := ih (msg := fun y ↦ Fin.tail (msg y)) (cont := fun m ↦ cont (Fin.cons false m))
      fun m ↦ h _
    have h₁ := ih (msg := fun y ↦ Fin.tail (msg y)) (cont := fun m ↦ cont (Fin.cons true m))
      fun m ↦ h _
    omega

/-- Round bound for `bobSend` starting from Bob's turn. -/
theorem roundsFrom_bobSend_le {n r : ℕ} {msg : Y → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z}
    (h : ∀ m, (cont m).roundsFrom (some .bob) ≤ r) :
    (bobSend n msg cont).roundsFrom (some .bob) ≤ r := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [bobSend, roundsFrom, ↓reduceIte, zero_add, max_le_iff]
    exact ⟨ih (msg := fun y ↦ Fin.tail (msg y)) (fun m ↦ h _),
      ih (msg := fun y ↦ Fin.tail (msg y)) (fun m ↦ h _)⟩

/-- Round bound for `bobSend` from any prior speaker. -/
theorem roundsFrom_bobSend_le_succ {cur : Option Speaker} {n r : ℕ} {msg : Y → Fin n → Bool}
    {cont : (Fin n → Bool) → ClassicalProtocol X Y Z}
    (h : ∀ m, (cont m).roundsFrom (some .bob) ≤ r) :
    (bobSend n msg cont).roundsFrom cur ≤ r + 1 := by
  cases n with
  | zero =>
    have h0 := h Fin.elim0
    cases hm : cont Fin.elim0 with
    | output _ => simp [bobSend, hm, roundsFrom]
    | alice s p₀ p₁ =>
      simp only [bobSend, hm, roundsFrom] at h0 ⊢
      split_ifs <;> omega
    | bob s p₀ p₁ =>
      simp only [bobSend, hm, roundsFrom] at h0 ⊢
      split_ifs <;> omega
  | succ n =>
    simp only [bobSend, roundsFrom]
    have h₀ := roundsFrom_bobSend_le (msg := fun y ↦ Fin.tail (msg y))
      (cont := fun m ↦ cont (Fin.cons false m)) (fun m ↦ h _)
    have h₁ := roundsFrom_bobSend_le (msg := fun y ↦ Fin.tail (msg y))
      (cont := fun m ↦ cont (Fin.cons true m)) (fun m ↦ h _)
    split_ifs <;> omega

/-- Embedding any `Cslib.Communication.Protocol` (transcript-determined output) into
`ClassicalProtocol` with identical output and depth. -/
def ofCslibProtocol : Cslib.Communication.Protocol X Y Z → ClassicalProtocol X Y Z
  | .output z => .output (fun _ ↦ z)
  | .alice s p₀ p₁ => .alice s (ofCslibProtocol p₀) (ofCslibProtocol p₁)
  | .bob s p₀ p₁ => .bob s (ofCslibProtocol p₀) (ofCslibProtocol p₁)

/-- `ofCslibProtocol` preserves outputs. -/
@[simp]
theorem run_ofCslibProtocol (p : Cslib.Communication.Protocol X Y Z) (x : X) (y : Y) :
    (ofCslibProtocol p).run x y = p.run x y := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [ofCslibProtocol, run, ih₀, ih₁]

/-- `ofCslibProtocol` preserves depth. -/
@[simp]
theorem depth_ofCslibProtocol (p : Cslib.Communication.Protocol X Y Z) :
    (ofCslibProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [ofCslibProtocol, depth, ih₀, ih₁]

/-- A classical protocol solves `f` on promise domain `D ⊆ X × Y` if `p.run x y = f x y` for all
`(x, y) ∈ D`. -/
@[expose] def SolvesOn (p : ClassicalProtocol X Y Z) (D : Set (X × Y)) (f : X → Y → Z) : Prop :=
  ∀ x y, (x, y) ∈ D → p.run x y = f x y

end ClassicalProtocol

/-- Exact multi-round classical communication complexity of `f` on promise domain `D`. -/
@[expose] noncomputable def classicalCC {X Y Z : Type*} (D : Set (X × Y)) (f : X → Y → Z) : ℕ∞ :=
  ⨅ p : {p : ClassicalProtocol X Y Z // p.SolvesOn D f}, (p.1.depth : ℕ∞)

/-- Exact one-round (Alice to Bob) classical communication complexity of `f` on `D`. -/
@[expose] noncomputable def oneRoundClassicalCC {X Y Z : Type*} (D : Set (X × Y))
    (f : X → Y → Z) : ℕ∞ :=
  ⨅ p : {p : ClassicalProtocol X Y Z // p.OnlyAlice ∧ p.SolvesOn D f}, (p.1.depth : ℕ∞)

/-- Exact `r`-round classical communication complexity of `f` on `D`. -/
@[expose] noncomputable def rRoundClassicalCC {X Y Z : Type*} (r : ℕ) (D : Set (X × Y))
    (f : X → Y → Z) : ℕ∞ :=
  ⨅ p : {p : ClassicalProtocol X Y Z // p.rounds ≤ r ∧ p.SolvesOn D f}, (p.1.depth : ℕ∞)

/-- Multi-round classical communication complexity is at most one-round complexity. -/
theorem classicalCC_le_oneRoundClassicalCC {X Y Z : Type*} (D : Set (X × Y)) (f : X → Y → Z) :
    classicalCC D f ≤ oneRoundClassicalCC D f :=
  le_iInf fun ⟨p, _, hsol⟩ ↦ iInf_le_of_le ⟨p, hsol⟩ le_rfl

/-- Multi-round classical communication complexity is at most `r`-round complexity. -/
theorem classicalCC_le_rRoundClassicalCC {X Y Z : Type*} (r : ℕ) (D : Set (X × Y))
    (f : X → Y → Z) : classicalCC D f ≤ rRoundClassicalCC r D f :=
  le_iInf fun ⟨p, _, hsol⟩ ↦ iInf_le_of_le ⟨p, hsol⟩ le_rfl

/-- Upper bound on `classicalCC` from an explicit protocol. -/
theorem classicalCC_le_of_protocol {X Y Z : Type*} {D : Set (X × Y)} {f : X → Y → Z}
    (p : ClassicalProtocol X Y Z) (hp : p.SolvesOn D f) : classicalCC D f ≤ p.depth :=
  iInf_le (fun q : {q : ClassicalProtocol X Y Z // q.SolvesOn D f} ↦ (q.1.depth : ℕ∞)) ⟨p, hp⟩

/-- Upper bound on `oneRoundClassicalCC` from an explicit one-round protocol. -/
theorem oneRoundClassicalCC_le_of_protocol {X Y Z : Type*} {D : Set (X × Y)} {f : X → Y → Z}
    (p : ClassicalProtocol X Y Z) (h1 : p.OnlyAlice) (hp : p.SolvesOn D f) :
    oneRoundClassicalCC D f ≤ p.depth :=
  iInf_le (fun q : {q : ClassicalProtocol X Y Z // q.OnlyAlice ∧ q.SolvesOn D f} ↦ (q.1.depth : ℕ∞))
    ⟨p, h1, hp⟩

/-- Upper bound on `rRoundClassicalCC` from an explicit `r`-round protocol. -/
theorem rRoundClassicalCC_le_of_protocol {X Y Z : Type*} {r : ℕ} {D : Set (X × Y)}
    {f : X → Y → Z} (p : ClassicalProtocol X Y Z) (hr : p.rounds ≤ r) (hp : p.SolvesOn D f) :
    rRoundClassicalCC r D f ≤ p.depth :=
  iInf_le
    (fun q : {q : ClassicalProtocol X Y Z // q.rounds ≤ r ∧ q.SolvesOn D f} ↦ (q.1.depth : ℕ∞))
    ⟨p, hr, hp⟩

end ClassicalProtocols

/-! ### 5. Promise Equality and List Communication Problems -/

section Problems

/-- Promise domain for the promise equality problem associated with a graph `G`: pairs `(x, y)`
that are either equal or adjacent in `G`. -/
@[expose] def promiseEqDomain {X : Type*} (G : SimpleGraph X) : Set (X × X) :=
  {p | p.1 = p.2 ∨ G.Adj p.1 p.2}

/-- Target Boolean function for promise equality: `true` iff `x = y`. -/
@[expose] def promiseEqFun {X : Type*} [DecidableEq X] (x y : X) : Bool :=
  decide (x = y)

/-- Promise domain for the `L`-list problem: pairs `(x, S)` with `S ∈ L` and `x ∈ S`. -/
@[expose] def listDomain {X : Type*} (L : Finset (Finset X)) : Set (X × Finset X) :=
  {p | p.2 ∈ L ∧ p.1 ∈ p.2}

/-- Target function for the list problem: Bob outputs Alice's element `x`. -/
@[expose] def listFun {X : Type*} (x : X) (_ : Finset X) : X :=
  x

end Problems


section DefsAPI

theorem binEntropyBits_eq_div (p : ℝ) : binEntropyBits p = Real.binEntropy p / Real.log 2 :=
  rfl

@[simp]
theorem suspensionGraph_adj_inl_inl {V : Type*} {G : SimpleGraph V} {t : ℕ} {u v : V} :
    (suspensionGraph G t).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp]
theorem suspensionGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {t : ℕ} {u : V}
    {i : Fin t} : (suspensionGraph G t).Adj (Sum.inl u) (Sum.inr i) :=
  trivial

@[simp]
theorem suspensionGraph_adj_inr_inl {V : Type*} {G : SimpleGraph V} {t : ℕ} {i : Fin t}
    {v : V} : (suspensionGraph G t).Adj (Sum.inr i) (Sum.inl v) :=
  trivial

@[simp]
theorem suspensionGraph_adj_inr_inr {V : Type*} {G : SimpleGraph V} {t : ℕ} {i j : Fin t} :
    (suspensionGraph G t).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j :=
  Iff.rfl

instance instDecidableRelHammingDistGraphAdj (n d : ℕ) :
    DecidableRel (hammingDistGraph n d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ hammingDist x y = d))

theorem mem_kListFamily_iff {n : ℕ} {S : Finset (Fin n → Bool)} :
    S ∈ kListFamily n ↔ ∃ d ∈ Finset.Icc (n / 2) n, S ∈ equidistantMaxFamily n d := by
  simp only [kListFamily, Finset.mem_biUnion]

@[simp]
theorem maxListCard_empty {X : Type*} : maxListCard (∅ : Finset (Finset X)) = 0 :=
  rfl

theorem listFun_apply {X : Type*} (x : X) (S : Finset X) : listFun x S = x :=
  rfl

theorem promiseEqFun_apply {X : Type*} [DecidableEq X] (x y : X) :
    promiseEqFun x y = decide (x = y) :=
  rfl

@[simp]
theorem ClassicalProtocol.run_output {X Y Z : Type*} (out : Y → Z) (x : X) (y : Y) :
    (ClassicalProtocol.output (X := X) out).run x y = out y :=
  rfl

@[simp]
theorem ClassicalProtocol.run_alice {X Y Z : Type*} (send : X → Bool)
    (p₀ p₁ : ClassicalProtocol X Y Z) (x : X) (y : Y) :
    (ClassicalProtocol.alice send p₀ p₁).run x y =
      cond (send x) (p₁.run x y) (p₀.run x y) :=
  rfl

@[simp]
theorem ClassicalProtocol.run_bob {X Y Z : Type*} (send : Y → Bool)
    (p₀ p₁ : ClassicalProtocol X Y Z) (x : X) (y : Y) :
    (ClassicalProtocol.bob send p₀ p₁).run x y =
      cond (send y) (p₁.run x y) (p₀.run x y) :=
  rfl

@[simp]
theorem ClassicalProtocol.depth_output {X Y Z : Type*} (out : Y → Z) :
    (ClassicalProtocol.output (X := X) out).depth = 0 :=
  rfl

@[simp]
theorem ClassicalProtocol.depth_alice {X Y Z : Type*} (send : X → Bool)
    (p₀ p₁ : ClassicalProtocol X Y Z) :
    (ClassicalProtocol.alice send p₀ p₁).depth = max p₀.depth p₁.depth + 1 :=
  rfl

@[simp]
theorem ClassicalProtocol.depth_bob {X Y Z : Type*} (send : Y → Bool)
    (p₀ p₁ : ClassicalProtocol X Y Z) :
    (ClassicalProtocol.bob send p₀ p₁).depth = max p₀.depth p₁.depth + 1 :=
  rfl

@[simp]
theorem ClassicalProtocol.roundsFrom_output {X Y Z : Type*} (cur : Option Speaker)
    (out : Y → Z) :
    (ClassicalProtocol.output (X := X) out).roundsFrom cur = 0 :=
  rfl

@[simp]
theorem ClassicalProtocol.roundsFrom_alice {X Y Z : Type*} (cur : Option Speaker)
    (send : X → Bool) (p₀ p₁ : ClassicalProtocol X Y Z) :
    (ClassicalProtocol.alice send p₀ p₁).roundsFrom cur =
      (if cur = some .alice then 0 else 1) +
        max (p₀.roundsFrom (some .alice)) (p₁.roundsFrom (some .alice)) :=
  rfl

@[simp]
theorem ClassicalProtocol.roundsFrom_bob {X Y Z : Type*} (cur : Option Speaker)
    (send : Y → Bool) (p₀ p₁ : ClassicalProtocol X Y Z) :
    (ClassicalProtocol.bob send p₀ p₁).roundsFrom cur =
      (if cur = some .bob then 0 else 1) +
        max (p₀.roundsFrom (some .bob)) (p₁.roundsFrom (some .bob)) :=
  rfl

theorem ClassicalProtocol.rounds_eq_roundsFrom {X Y Z : Type*} (p : ClassicalProtocol X Y Z) :
    p.rounds = p.roundsFrom none :=
  rfl

theorem exists_optimal_classicalProtocol {X Y Z : Type*} {D : Set (X × Y)} {f : X → Y → Z}
    (hlt : classicalCC D f < ⊤) :
    ∃ p : ClassicalProtocol X Y Z, p.SolvesOn D f ∧ classicalCC D f = (p.depth : ℕ∞) := by
  classical
  have hne_p : ∃ p₀ : ClassicalProtocol X Y Z, p₀.SolvesOn D f := by
    by_contra hno
    push Not at hno
    have : IsEmpty {p : ClassicalProtocol X Y Z // p.SolvesOn D f} :=
      ⟨fun ⟨p, hp⟩ ↦ hno p hp⟩
    exact hlt.ne (by simp [classicalCC])
  obtain ⟨p₀, hp₀⟩ := hne_p
  let S : Set ℕ := {d | ∃ p : ClassicalProtocol X Y Z, p.SolvesOn D f ∧ p.depth = d}
  have hne : S.Nonempty := ⟨p₀.depth, p₀, hp₀, rfl⟩
  let d₀ := Nat.find hne
  obtain ⟨p, hp, hpd⟩ := Nat.find_spec hne
  refine ⟨p, hp, le_antisymm (classicalCC_le_of_protocol p hp) ?_⟩
  refine le_iInf fun ⟨q, hq⟩ ↦ ?_
  have hle : d₀ ≤ q.depth := Nat.find_min' hne ⟨q, hq, rfl⟩
  have hle' : p.depth ≤ q.depth := hpd.trans_le hle
  exact_mod_cast hle'

end DefsAPI

end Papers.arxiv_1812_09290

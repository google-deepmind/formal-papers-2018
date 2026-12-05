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

public import Papers.arxiv_1812_09290.Defs
public import Papers.arxiv_1812_09290.QuantumProtocols

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Quantum and Entanglement-Assisted List Protocols

This module formalizes Sections 4.3 and 4.4 and the quantum round-elimination conjecture from
Section 1.2 of Briët, Buhrman, Leung, Piovesan, and Speelman, *"Round elimination in exact
communication complexity"* (`arXiv:1812.09290`):

## Main definitions
* `Papers.arxiv_1812_09290.GKOrthogonalRankSuperPolyConjecture`: the conjecture
  `ξ(G_K) ≥ n ^ ω(1)` (Section 1.2).
* `Papers.arxiv_1812_09290.EntangledTwoRoundProtocol`: two-round entanglement-assisted classical
  communication protocol (shared pure entangled state, Bob's local Kraus measurement + classical
  message, Alice's local Kraus measurement + classical reply, Bob's local POVM).
* `Papers.arxiv_1812_09290.NonSignalingCorrelation` and
  `Papers.arxiv_1812_09290.OneRoundNSProtocol`: bipartite non-signaling correlations and
  one-round non-signaling communication protocols (Section 4.4).

## Main results
* `Papers.arxiv_1812_09290.exists_twoRound_quantum_kListFamily` and
  `Papers.arxiv_1812_09290.twoRoundQuantumCC_kListFamily_le`: two-round exact quantum protocol
  for `K-list` where Bob sends `1` qubit and Alice replies with `⌈log₂ n⌉ + 1` qubits
  (`thm:simple2rnd`).
* `Papers.arxiv_1812_09290.oneRoundQuantumCC_kListFamily_superlog_of_conjecture`: the
  conjecture `ξ(G_K) ≥ n ^ ω(1)` implies super-logarithmic one-round exact quantum communication
  complexity for `K-list` (Section 1.2).
* `Papers.arxiv_1812_09290.exists_entangled_twoRound_kListFamily`: two-round
  entanglement-assisted protocol for `K-list` where Bob sends `1` classical bit and Alice replies
  with `⌈log₂ n⌉ + 2` classical bits (`lem:entang`).
* `Papers.arxiv_1812_09290.oneRoundNSCC_list`: one-round non-signaling protocol for `L-list`
  using `⌈log₂ ω(L)⌉` bits, together with optimality (Section 4.4 Lemma).
-/

public section

namespace Papers.arxiv_1812_09290

open Cslib.Quantum
open scoped Matrix ComplexOrder

/-! ### 1. Linear-Algebra and Equidistant-List Helpers -/

section Helpers

/-- Extending two orthonormal vectors `w₀, w₁` in `EuclideanSpace ℂ κ` to a unitary matrix `U`
whose columns at two distinct indices `i₀, i₁ : κ` are `w₀, w₁`. -/
private theorem exists_unitary_two_cols {κ : Type*} [Fintype κ] [DecidableEq κ]
    {i₀ i₁ : κ} (hne : i₀ ≠ i₁) (w₀ w₁ : EuclideanSpace ℂ κ)
    (h0 : ‖w₀‖ = 1) (h1 : ‖w₁‖ = 1) (horth : inner ℂ w₀ w₁ = 0) :
    ∃ U : Matrix κ κ ℂ, U ∈ Matrix.unitaryGroup κ ℂ ∧
      (∀ k, U k i₀ = w₀.ofLp k) ∧ (∀ k, U k i₁ = w₁.ofLp k) := by
  classical
  let v : Fin 2 → EuclideanSpace ℂ κ := ![w₀, w₁]
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b
    · simp [v, inner_self_eq_norm_sq_to_K, h0]
    · simp [v, horth]
    · simp only [v, Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← inner_conj_symm, horth, map_zero]
    · simp [v, inner_self_eq_norm_sq_to_K, h1]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ :=
    finrank_euclideanSpace
  let W : Submodule ℂ (EuclideanSpace ℂ κ) := Submodule.span ℂ (Set.range v)
  have hfinW : Module.finrank ℂ W = 2 := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hfinWperp : Module.finrank ℂ Wᗮ = Fintype.card {k : κ // k ≠ i₀ ∧ k ≠ i₁} := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hfinW, hfin] at hsum
    have hrest : Fintype.card {k : κ // k ≠ i₀ ∧ k ≠ i₁} = Fintype.card κ - 2 := by
      have hcard : (Finset.univ \ ({i₀, i₁} : Finset κ)).card = Fintype.card κ - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hne]
      rw [← hcard]
      refine Fintype.card_of_subtype (Finset.univ \ ({i₀, i₁} : Finset κ)) fun k ↦ ?_
      simp
    omega
  let eperp : Fin (Module.finrank ℂ Wᗮ) ≃ {k : κ // k ≠ i₀ ∧ k ≠ i₁} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hfinWperp])
  let bperp := (stdOrthonormalBasis ℂ Wᗮ).reindex eperp
  let col (j : κ) : EuclideanSpace ℂ κ :=
    if h0' : j = i₀ then w₀
    else if h1' : j = i₁ then w₁
    else (bperp ⟨j, h0', h1'⟩ : EuclideanSpace ℂ κ)
  have hw0W : w₀ ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hw1W : w₁ ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hcol_orth : Orthonormal ℂ col := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    by_cases h10 : j₁ = i₀
    · rw [h10]
      by_cases h20 : j₂ = i₀
      · rw [h20]; simp [col, inner_self_eq_norm_sq_to_K, h0]
      · by_cases h21 : j₂ = i₁
        · rw [h21]; simp [col, hne, hne.symm, horth]
        · simp only [col, ↓reduceDIte, h20, h21, Ne.symm h20, ↓reduceIte]
          exact (Submodule.mem_orthogonal W _).mp (bperp ⟨j₂, h20, h21⟩).2 w₀ hw0W
    · by_cases h11 : j₁ = i₁
      · rw [h11]
        by_cases h20 : j₂ = i₀
        · rw [h20]; simp only [col, hne.symm, ↓reduceDIte, ↓reduceIte]
          rw [← inner_conj_symm, horth, map_zero]
        · by_cases h21 : j₂ = i₁
          · rw [h21]; simp [col, hne.symm, inner_self_eq_norm_sq_to_K, h1]
          · simp only [col, hne.symm, ↓reduceDIte, h20, h21, Ne.symm h21, ↓reduceIte]
            exact (Submodule.mem_orthogonal W _).mp (bperp ⟨j₂, h20, h21⟩).2 w₁ hw1W
      · by_cases h20 : j₂ = i₀
        · rw [h20]
          simp only [col, h10, h11, ↓reduceDIte, ↓reduceIte]
          have h := (Submodule.mem_orthogonal W _).mp (bperp ⟨j₁, h10, h11⟩).2 w₀ hw0W
          rw [← inner_conj_symm, h, map_zero]
        · by_cases h21 : j₂ = i₁
          · rw [h21]
            simp only [col, h10, h11, hne.symm, ↓reduceDIte, ↓reduceIte]
            have h := (Submodule.mem_orthogonal W _).mp (bperp ⟨j₁, h10, h11⟩).2 w₁ hw1W
            rw [← inner_conj_symm, h, map_zero]
          · simp only [col, h10, h11, h20, h21, ↓reduceDIte]
            have h := orthonormal_iff_ite.mp bperp.orthonormal ⟨j₁, h10, h11⟩ ⟨j₂, h20, h21⟩
            have heq : (⟨j₁, h10, h11⟩ : {k : κ // k ≠ i₀ ∧ k ≠ i₁}) =
                ⟨j₂, h20, h21⟩ ↔ j₁ = j₂ := Subtype.ext_iff
            simpa [heq] using h
  let U : Matrix κ κ ℂ := Matrix.of fun k j ↦ (col j).ofLp k
  refine ⟨U, ?_, fun k ↦ by simp [U, col], fun k ↦ by simp [U, col, hne.symm]⟩
  rw [Matrix.mem_unitaryGroup_iff']
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi := orthonormal_iff_ite.mp hcol_orth j₁ j₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, mul_comm] using hi

/-- Every list `L ∈ kListFamily n` (for `2 ≤ n`) has a unique common Hamming distance `d` with
`n / 2 ≤ d ≤ n`. -/
private theorem exists_dist_of_mem_kListFamily {n : ℕ}
    {L : Finset (Fin n → Bool)} (hL : L ∈ kListFamily n) :
    ∃ d, n / 2 ≤ d ∧ d ≤ n ∧ IsEquidistant n d L := by
  simp only [mem_kListFamily_iff, Finset.mem_Icc] at hL
  obtain ⟨d, ⟨hd1, hdn⟩, hLd⟩ := hL
  exact ⟨d, hd1, hdn, isEquidistant_of_mem_equidistantMaxFamily hLd⟩

/-- Inner product of phase-encoded strings `x, y : Fin n → Bool` equals `(n - 2 * d(x, y)) / n`. -/
private theorem sum_neg_one_pow_xor {n : ℕ} (x y : Fin n → Bool) :
    (∑ i : Fin n, (if x i then (-1 : ℂ) else 1) * (if y i then (-1 : ℂ) else 1)) =
      ((n : ℂ) - 2 * (hammingDist x y : ℂ)) := by
  have hterm : ∀ i : Fin n,
      (if x i then (-1 : ℂ) else 1) * (if y i then (-1 : ℂ) else 1) =
        if x i ≠ y i then (-1 : ℂ) else 1 := fun i ↦ by
    cases x i <;> cases y i <;> norm_num
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i : Fin n ↦ x i ≠ y i)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i),
      if x i ≠ y i then (-1 : ℂ) else 1) = -(hammingDist x y : ℂ) := by
    trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i), (-1 : ℂ)
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · rw [Finset.sum_const, nsmul_eq_mul]; unfold hammingDist; ring
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i),
      if x i ≠ y i then (-1 : ℂ) else 1) = (n : ℂ) - (hammingDist x y : ℂ) := by
    trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i), (1 : ℂ)
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i : Fin n ↦ x i ≠ y i)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      have htotC : (hammingDist x y : ℂ) +
          ((Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i)).card : ℂ) = (n : ℂ) := by
        unfold hammingDist; exact_mod_cast htot
      linear_combination htotC
  rw [h1, h2]; ring

end Helpers

/-! ### 2. Two-Round Exact Quantum Protocol for `K-list` (`thm:simple2rnd`) -/

section SimpleTwoRound

/-- **Theorem (`thm:simple2rnd`, explicit round-by-round form)**: for every positive even integer
`n ≥ 2`, there is a two-round exact quantum protocol for `K-list` in which Bob sends `1` qubit and
Alice replies with `⌈log₂ n⌉ + 1` qubits. -/
theorem exists_twoRound_quantum_kListFamily {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ (UB : Finset (Fin n → Bool) → Matrix (Fin 1 × Fin (2 ^ 1)) (Fin 1 × Fin (2 ^ 1)) ℂ)
      (hUB : ∀ L, UB L ∈ Matrix.unitaryGroup (Fin 1 × Fin (2 ^ 1)) ℂ)
      (UA : (Fin n → Bool) →
        Matrix ((Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (Nat.clog 2 n + 1)))
          ((Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (Nat.clog 2 n + 1))) ℂ)
      (hUA : ∀ x, UA x ∈ Matrix.unitaryGroup
        ((Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (Nat.clog 2 n + 1))) ℂ)
      (meas : Finset (Fin n → Bool) → POVM (Fin n → Bool) (Fin (2 ^ (Nat.clog 2 n + 1)) × Fin 1)),
      let S : QuantumProtocol.Scheme (Fin n → Bool) (Finset (Fin n → Bool)) (Fin n → Bool) :=
        { dA := 1, dB := 1, hdA := Nat.zero_lt_one, hdB := Nat.zero_lt_one,
          proto := .bob 1 UB hUB (.alice (Nat.clog 2 n + 1) UA hUA (.finish meas)) }
      S.numRounds = 2 ∧ S.numQubits = Nat.clog 2 n + 2 ∧
      S.SolvesExact (listDomain (kListFamily n)) listFun := by
  classical
  set ℓ := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) n
  have h2l_pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- Pick the unique distance `d(L)` for each list `L ∈ kListFamily n`.
  let distOf (L : Finset (Fin n → Bool)) : ℕ :=
    if h : L ∈ kListFamily n then (exists_dist_of_mem_kListFamily h).choose else n
  have hdist_spec : ∀ L ∈ kListFamily n,
      n / 2 ≤ distOf L ∧ distOf L ≤ n ∧ IsEquidistant n (distOf L) L := fun L hL ↦ by
    simp only [distOf, hL, ↓reduceDIte]
    exact (exists_dist_of_mem_kListFamily hL).choose_spec
  have hratio_mem : ∀ L : Finset (Fin n → Bool),
      0 ≤ (n : ℝ) / (2 * (distOf L : ℝ)) ∧ (n : ℝ) / (2 * (distOf L : ℝ)) ≤ 1 := by
    intro L
    by_cases hL : L ∈ kListFamily n
    · have hspec := hdist_spec L hL
      obtain ⟨m, hm⟩ := heven
      have h2d : n ≤ 2 * distOf L := by omega
      have hd_pos : (0 : ℝ) < distOf L := by exact_mod_cast (by omega : 0 < distOf L)
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast h2d
    · simp only [distOf, hL, ↓reduceDIte]
      refine ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let γ (L : Finset (Fin n → Bool)) : ℝ := Real.sqrt (1 - (n : ℝ) / (2 * (distOf L : ℝ)))
  let β (L : Finset (Fin n → Bool)) : ℝ := Real.sqrt ((n : ℝ) / (2 * (distOf L : ℝ)))
  have hγβ_sq : ∀ L, γ L ^ 2 + β L ^ 2 = 1 := fun L ↦ by
    have hr := hratio_mem L
    dsimp only [γ, β]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hr.1]; ring
  -- Round 1 unitary for Bob on `Fin 1 × Fin 2`: prepares `γ |0⟩ + β |1⟩`.
  let UB (L : Finset (Fin n → Bool)) :
      Matrix (Fin 1 × Fin (2 ^ 1)) (Fin 1 × Fin (2 ^ 1)) ℂ :=
    Matrix.of fun r c ↦
      if r.2.val = 0 ∧ c.2.val = 0 then (γ L : ℂ)
      else if r.2.val = 0 ∧ c.2.val = 1 then (β L : ℂ)
      else if r.2.val = 1 ∧ c.2.val = 0 then (β L : ℂ)
      else -(γ L : ℂ)
  have hUB : ∀ L, UB L ∈ Matrix.unitaryGroup (Fin 1 × Fin (2 ^ 1)) ℂ := by
    intro L
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁; fin_cases a₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
      Matrix.one_apply]
    have hsqC : ((γ L : ℂ) ^ 2 + (β L : ℂ) ^ 2) = 1 := by exact_mod_cast hγβ_sq L
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [UB, Fin.sum_univ_two, Complex.conj_ofReal]
    · linear_combination hsqC
    · ring
    · ring
    · linear_combination hsqC
  -- Basis encoding `(flag, i) ↦ flag * 2 ^ ℓ + i` into `Fin (2 ^ (ℓ + 1))`.
  let idx0 : Fin (2 ^ (ℓ + 1)) := ⟨0, Nat.two_pow_pos (ℓ + 1)⟩
  let idx1 (i : Fin n) : Fin (2 ^ (ℓ + 1)) :=
    ⟨2 ^ ℓ + i.val, by rw [pow_succ, mul_two]; omega⟩
  have hidx_ne : ∀ i : Fin n, idx1 i ≠ idx0 := fun i h ↦ by
    have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
  have hidx_inj : Function.Injective idx1 := fun i j h ↦ by
    have := congrArg Fin.val h; dsimp [idx1] at this; exact Fin.ext (by omega)
  -- Target orthogonal unit vectors `v₀` and `v₁ x` in `EuclideanSpace ℂ (Fin (2 ^ (ℓ + 1)))`.
  let v₀ : EuclideanSpace ℂ (Fin (2 ^ (ℓ + 1))) := ket idx0
  let v₁ (x : Fin n → Bool) : EuclideanSpace ℂ (Fin (2 ^ (ℓ + 1))) :=
    WithLp.toLp 2 fun k : Fin (2 ^ (ℓ + 1)) ↦
      if h : 2 ^ ℓ ≤ k.val ∧ k.val < 2 ^ ℓ + n then
        ((1 / Real.sqrt n : ℝ) : ℂ) * (if x ⟨k.val - 2 ^ ℓ, by omega⟩ then (-1 : ℂ) else 1)
      else 0
  have hv₀_norm : ‖v₀‖ = 1 := norm_ket idx0
  have hv₁_inner : ∀ x y : Fin n → Bool,
      inner ℂ (v₁ x) (v₁ y) = ((n : ℂ) - 2 * (hammingDist x y : ℂ)) / (n : ℂ) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hfilt : (∑ k : Fin (2 ^ (ℓ + 1)), (v₁ y).ofLp k * star ((v₁ x).ofLp k)) =
        ∑ i : Fin n, ((1 / (n : ℝ) : ℝ) : ℂ) *
          ((if x i then (-1 : ℂ) else 1) * (if y i then (-1 : ℂ) else 1)) := by
      have hsub : (∑ k : Fin (2 ^ (ℓ + 1)), (v₁ y).ofLp k * star ((v₁ x).ofLp k)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (ℓ + 1)) ↦ 2 ^ ℓ ≤ k.val ∧ k.val < 2 ^ ℓ + n),
            (v₁ y).ofLp k * star ((v₁ x).ofLp k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [v₁]
        split_ifs <;> simp
      rw [hsub]
      refine Finset.sum_bij (fun k hk ↦ (⟨k.val - 2 ^ ℓ, by
            have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega))
        (fun i _ ↦ ⟨idx1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [idx1]; omega⟩, Fin.ext (by dsimp [idx1]; omega)⟩)
        (fun k hk ↦ ?_)
      have hcond := (Finset.mem_filter.mp hk).2
      simp only [v₁, hcond.1, hcond.2, and_self, ↓reduceDIte, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hconj : ∀ b : Bool, (starRingEnd ℂ) (if b then (-1 : ℂ) else 1) =
          if b then (-1 : ℂ) else 1 := fun b ↦ by cases b <;> simp
      rw [hconj]
      have hsq : ((1 / Real.sqrt n : ℝ) : ℂ) * ((1 / Real.sqrt n : ℝ) : ℂ) =
          ((1 / (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      linear_combination ((if x ⟨k.val - 2 ^ ℓ, by omega⟩ then (-1 : ℂ) else 1) *
        (if y ⟨k.val - 2 ^ ℓ, by omega⟩ then (-1 : ℂ) else 1)) * hsq
    rw [hfilt, ← Finset.mul_sum, sum_neg_one_pow_xor]
    simp [div_eq_mul_inv, mul_comm]
  have hv₁_norm : ∀ x : Fin n → Bool, ‖v₁ x‖ = 1 := fun x ↦ by
    have hsq : ((‖v₁ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h1 : ((‖v₁ x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (v₁ x) (v₁ x) := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h1, hv₁_inner, hammingDist_self]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      simp [div_self hnC]
    have hsqR : ‖v₁ x‖ ^ 2 = 1 ^ 2 := by simpa using Complex.ofReal_injective hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsqR
  have hv₀₁_orth : ∀ x : Fin n → Bool, inner ℂ v₀ (v₁ x) = 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = idx0
    · subst hk; simp [v₁, idx0]
    · simp [v₀, ket, PiLp.ofLp_single, Pi.single_eq_of_ne hk]
  -- Embed `v₀, v₁ x` into Alice's joint space `(Fin 2 × Fin 1) × Fin (2 ^ (ℓ + 1))` with private
  -- state fixed to `(0, 0)`.
  let a0 : Fin (2 ^ 1) × Fin 1 := (⟨0, by norm_num⟩, 0)
  let a1 : Fin (2 ^ 1) × Fin 1 := (⟨1, by norm_num⟩, 0)
  let w₀ : EuclideanSpace ℂ ((Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (ℓ + 1))) :=
    WithLp.toLp 2 fun p ↦ if p.1 = a0 then v₀.ofLp p.2 else 0
  let w₁ (x : Fin n → Bool) : EuclideanSpace ℂ ((Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (ℓ + 1))) :=
    WithLp.toLp 2 fun p ↦ if p.1 = a0 then (v₁ x).ofLp p.2 else 0
  have hw_inner : ∀ (u w : EuclideanSpace ℂ (Fin (2 ^ (ℓ + 1)))),
      inner ℂ (WithLp.toLp 2 fun p : (Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (ℓ + 1)) ↦
          if p.1 = a0 then u.ofLp p.2 else 0)
        (WithLp.toLp 2 fun p : (Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (ℓ + 1)) ↦
          if p.1 = a0 then w.ofLp p.2 else 0) = inner ℂ u w := fun u w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a0 (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp
  have hw₀_norm : ‖w₀‖ = 1 := by
    have hsq : ((‖w₀‖ ^ 2 : ℝ) : ℂ) = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ((‖w₀‖ ^ 2 : ℝ) : ℂ) = inner ℂ w₀ w₀ := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      have h2 : ((‖v₀‖ ^ 2 : ℝ) : ℂ) = inner ℂ v₀ v₀ := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h1, h2]; exact hw_inner v₀ v₀
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← hv₀_norm]; exact Complex.ofReal_injective hsq)
  have hw₁_norm : ∀ x, ‖w₁ x‖ = 1 := fun x ↦ by
    have hsq : ((‖w₁ x‖ ^ 2 : ℝ) : ℂ) = ((‖v₁ x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ((‖w₁ x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (w₁ x) (w₁ x) := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      have h2 : ((‖v₁ x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (v₁ x) (v₁ x) := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h1, h2]; exact hw_inner (v₁ x) (v₁ x)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← hv₁_norm x]; exact Complex.ofReal_injective hsq)
  have hw₀₁_orth : ∀ x, inner ℂ w₀ (w₁ x) = 0 := fun x ↦ by
    dsimp only [w₀, w₁]; rw [hw_inner, hv₀₁_orth]
  have hi_ne : (a0, idx0) ≠ (a1, idx0) := fun h ↦ by
    have := congrArg (fun p : (Fin (2 ^ 1) × Fin 1) × Fin (2 ^ (ℓ + 1)) ↦ p.1.1.val) h
    simp [a0, a1] at this
  choose UA hUA hUA0 hUA1 using fun x ↦
    exists_unitary_two_cols hi_ne w₀ (w₁ x) hw₀_norm (hw₁_norm x) (hw₀₁_orth x)
  -- Final Bob pure state on `Fin (2 ^ (ℓ + 1)) × Fin 1`: `φ L x = γ(L) v₀ + β(L) v₁(x)`.
  let φ (L : Finset (Fin n → Bool)) (x : Fin n → Bool) :
      EuclideanSpace ℂ (Fin (2 ^ (ℓ + 1)) × Fin 1) :=
    WithLp.toLp 2 fun p ↦ (γ L : ℂ) * v₀.ofLp p.1 + (β L : ℂ) * (v₁ x).ofLp p.1
  have hφ_inner : ∀ L x y,
      inner ℂ (φ L x) (φ L y) =
        ((γ L : ℂ) ^ 2) + ((β L : ℂ) ^ 2) * inner ℂ (v₁ x) (v₁ y) := by
    intro L x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, φ]
    have hsum1 : ∀ k, (∑ _b : Fin 1, ((γ L : ℂ) * v₀.ofLp k + (β L : ℂ) * (v₁ y).ofLp k) *
        star ((γ L : ℂ) * v₀.ofLp k + (β L : ℂ) * (v₁ x).ofLp k)) =
        ((γ L : ℂ) * v₀.ofLp k + (β L : ℂ) * (v₁ y).ofLp k) *
        star ((γ L : ℂ) * v₀.ofLp k + (β L : ℂ) * (v₁ x).ofLp k) := fun _ ↦ by simp
    simp_rw [hsum1]
    have hexpand : ∀ k,
        ((γ L : ℂ) * v₀.ofLp k + (β L : ℂ) * (v₁ y).ofLp k) *
          star ((γ L : ℂ) * v₀.ofLp k + (β L : ℂ) * (v₁ x).ofLp k) =
        (γ L : ℂ) ^ 2 * (v₀.ofLp k * star (v₀.ofLp k)) +
        (γ L : ℂ) * (β L : ℂ) * ((v₁ y).ofLp k * star (v₀.ofLp k)) +
        (β L : ℂ) * (γ L : ℂ) * (v₀.ofLp k * star ((v₁ x).ofLp k)) +
        (β L : ℂ) ^ 2 * ((v₁ y).ofLp k * star ((v₁ x).ofLp k)) := fun k ↦ by
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hi00 : ∑ k, v₀.ofLp k * star (v₀.ofLp k) = 1 := by
      have h : inner ℂ v₀ v₀ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
      rw [hv₀_norm, one_pow, Complex.ofReal_one, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct] at h
      exact h
    have hi0y : ∑ k, (v₁ y).ofLp k * star (v₀.ofLp k) = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hv₀₁_orth y
    have hix0 : ∑ k, v₀.ofLp k * star ((v₁ x).ofLp k) = 0 := by
      have h : inner ℂ (v₁ x) v₀ = 0 := by rw [← inner_conj_symm, hv₀₁_orth x, map_zero]
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h
    have hixy : ∑ k, (v₁ y).ofLp k * star ((v₁ x).ofLp k) = inner ℂ (v₁ x) (v₁ y) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hi00, hi0y, hix0, hixy]; ring
  have hφ_norm : ∀ L x, ‖φ L x‖ = 1 := fun L x ↦ by
    have hsq : ((‖φ L x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h1 : ((‖φ L x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (φ L x) (φ L x) := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h1, hφ_inner, hv₁_inner, hammingDist_self]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hsqC : (γ L : ℂ) ^ 2 + (β L : ℂ) ^ 2 = 1 := by exact_mod_cast hγβ_sq L
      simp [div_self hnC, hsqC]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using Complex.ofReal_injective hsq)
  have hφ_orth : ∀ L ∈ kListFamily n, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → inner ℂ (φ L x) (φ L y) = 0 := by
    intro L hL x hx y hy hxy
    have hspec := hdist_spec L hL
    have hdist : hammingDist x y = distOf L := hspec.2.2 x hx y hy hxy
    rw [hφ_inner, hv₁_inner, hdist]
    have hr := hratio_mem L
    have hd_pos : (0 : ℝ) < distOf L := by exact_mod_cast (by omega : 0 < distOf L)
    have hγ2 : (γ L : ℂ) ^ 2 = 1 - (n : ℂ) / (2 * (distOf L : ℂ)) := by
      rw [← Complex.ofReal_pow]
      have h : γ L ^ 2 = 1 - (n : ℝ) / (2 * (distOf L : ℝ)) := Real.sq_sqrt (by linarith)
      rw [h]; push_cast; rfl
    have hβ2 : (β L : ℂ) ^ 2 = (n : ℂ) / (2 * (distOf L : ℂ)) := by
      rw [← Complex.ofReal_pow]
      have h : β L ^ 2 = (n : ℝ) / (2 * (distOf L : ℝ)) := Real.sq_sqrt hr.1
      rw [h]; push_cast; rfl
    rw [hγ2, hβ2]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hdC : (distOf L : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    field_simp [hnC, hdC]
    ring
  -- Build Bob's POVM for each `L` via `orthogonality_lemma_pure`!
  have hmeas_ex : ∀ L : Finset (Fin n → Bool),
      ∃ M : POVM (Fin n → Bool) (Fin (2 ^ (ℓ + 1)) × Fin 1),
        L ∈ kListFamily n → ∀ x ∈ L, M.densityProb (pureState (φ L x)) x = 1 := by
    intro L
    by_cases hL : L ∈ kListFamily n
    · obtain ⟨P, Pperp, hPpsd, hPperp_psd, hsumP, hPtr, hPperptr⟩ :=
        (orthogonality_lemma_pure (fun x : L ↦ φ L x.1) (fun x ↦ hφ_norm L x.1)).mp
          (fun x y hxy ↦ hφ_orth L hL x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h)))
      let x₀ : Fin n → Bool := fun _ ↦ false
      let ops : (Fin n → Bool) → Matrix (Fin (2 ^ (ℓ + 1)) × Fin 1) (Fin (2 ^ (ℓ + 1)) × Fin 1) ℂ :=
        fun z ↦ (if hz : z ∈ L then P ⟨z, hz⟩ else 0) + (if z = x₀ then Pperp else 0)
      refine ⟨⟨ops, fun z ↦ ?_, ?_⟩, fun _ x hx ↦ ?_⟩
      · dsimp only [ops]
        refine Matrix.PosSemidef.add ?_ ?_
        · split_ifs with hz
          · exact hPpsd ⟨z, hz⟩
          · exact Matrix.PosSemidef.zero
        · split_ifs
          · exact hPperp_psd
          · exact Matrix.PosSemidef.zero
      · simp only [ops, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h1 : (∑ z : Fin n → Bool, if hz : z ∈ L then P ⟨z, hz⟩ else 0) = ∑ z : L, P z := by
          trans ∑ z ∈ Finset.univ.filter (· ∈ L), if hz : z ∈ L then P ⟨z, hz⟩ else 0
          · exact (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              simp [hz]).symm
          · refine Finset.sum_bij (fun z hz ↦ (⟨z, (Finset.mem_filter.mp hz).2⟩ : L))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun z _ ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
              (fun z hz ↦ by
                have hzm : z ∈ L := (Finset.mem_filter.mp hz).2
                simp [hzm])
        rw [h1, hsumP]
      · dsimp only [POVM.densityProb, ops]
        simp only [hx, ↓reduceDIte, add_mul, Matrix.trace_add]
        have h1 := hPtr ⟨x, hx⟩ ⟨x, hx⟩
        simp only [↓reduceIte] at h1
        rw [h1]
        by_cases hx0 : x = x₀
        · subst hx0
          simp only [↓reduceIte]
          rw [hPperptr ⟨x₀, hx⟩, add_zero, Complex.one_re]
        · simp only [hx0, ↓reduceIte, zero_mul, Matrix.trace_zero, add_zero, Complex.one_re]
    · exact ⟨POVM.const (fun _ ↦ false), fun h ↦ absurd h hL⟩
  choose meas hmeas using hmeas_ex
  refine ⟨UB, hUB, UA, hUA, meas, rfl,
    (by simp only [QuantumProtocol.Scheme.numQubits_eq, QuantumProtocol.numQubits_bob,
      QuantumProtocol.numQubits_alice, QuantumProtocol.numQubits_finish]; omega), ?_⟩
  -- Verify exactness: compute the final state after Round 1 (Bob) and Round 2 (Alice)!
  intro x L hmem
  simp only [QuantumProtocol.Scheme.prob_eq_outProb, QuantumProtocol.outProb_bob,
    QuantumProtocol.outProb_alice, QuantumProtocol.outProb_finish,
    QuantumProtocol.Scheme.initState_eq_ket, listFun_apply]
  set ψ₁ := bobStep 1 (UB L) (ket ((0 : Fin 1), (0 : Fin 1)))
  set ψ₂ := aliceStep (ℓ + 1) (UA x) ψ₁
  -- Compute `ψ₁ ((m, 0), 0)`: equals `γ L` for `m = 0` and `β L` for `m = 1`.
  have hψ₁ : ∀ p : (Fin (2 ^ 1) × Fin 1) × Fin 1,
      ψ₁.ofLp p = if p.1.1.val = 0 then (γ L : ℂ) else (β L : ℂ) := by
    rintro ⟨⟨m, a⟩, b⟩
    fin_cases a; fin_cases b
    simp only [ψ₁, bobStep_apply, ket, PiLp.ofLp_single]
    rw [Finset.sum_eq_single (0 : Fin 1) (fun c _ hc ↦ absurd (Subsingleton.elim c 0) hc) (by simp)]
    simp only [UB, Matrix.of_apply]
    fin_cases m <;> simp
  -- Compute `ψ₂ (a, (k, b))`: equals `if a = a0 then (φ L x).ofLp (k, b) else 0`!
  have hψ₂ : ∀ p : (Fin (2 ^ 1) × Fin 1) × (Fin (2 ^ (ℓ + 1)) × Fin 1),
      ψ₂.ofLp p = if p.1 = a0 then (φ L x).ofLp p.2 else 0 := by
    rintro ⟨a, ⟨k, b⟩⟩
    fin_cases b
    simp only [ψ₂, aliceStep_apply, hψ₁, Fintype.sum_prod_type, Finset.univ_unique,
      Finset.sum_singleton]
    have hsum2 : (∑ x₁ : Fin (2 ^ 1), UA x (a, k) ((x₁, default), idx0) *
          (if x₁.val = 0 then (γ L : ℂ) else (β L : ℂ))) =
        UA x (a, k) (a0, idx0) * (γ L : ℂ) + UA x (a, k) (a1, idx0) * (β L : ℂ) := by
      rw [show (Finset.univ : Finset (Fin (2 ^ 1))) = {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} by
        decide, Finset.sum_pair (by decide)]
      rfl
    rw [hsum2, hUA0 x (a, k), hUA1 x (a, k)]
    dsimp only [w₀, w₁, φ]
    split_ifs with ha <;> ring
  -- Partial trace over Alice's register equals `pureState (φ L x)`!
  have hpt : partialTraceLeft (pureState ψ₂) = pureState (φ L x) := by
    ext p q
    simp only [partialTraceLeft_apply, pureState_apply, hψ₂]
    rw [Finset.sum_eq_single a0 (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp
  change (meas L).densityProb (partialTraceLeft (pureState ψ₂)) x = 1
  rw [hpt]
  exact hmeas L hmem.1 x hmem.2

/-- **Theorem (`thm:simple2rnd`, complexity bound)**: for every positive even integer `n ≥ 2`,
the two-round exact quantum communication complexity of `K-list` is at most `⌈log₂ n⌉ + 2`
qubits. -/
theorem twoRoundQuantumCC_kListFamily_le {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    rRoundQuantumCC 2 (listDomain (kListFamily n)) listFun ≤ (Nat.clog 2 n + 2 : ℕ∞) := by
  obtain ⟨UB, hUB, UA, hUA, meas, hr, hq, hsol⟩ := exists_twoRound_quantum_kListFamily hn heven
  let S : QuantumProtocol.Scheme (Fin n → Bool) (Finset (Fin n → Bool)) (Fin n → Bool) :=
    { dA := 1, dB := 1, hdA := Nat.zero_lt_one, hdB := Nat.zero_lt_one,
      proto := .bob 1 UB hUB (.alice (Nat.clog 2 n + 1) UA hUA (.finish meas)) }
  exact (rRoundQuantumCC_le_of_scheme S hr.le hsol).trans (by exact_mod_cast hq.le)

end SimpleTwoRound

/-! ### 3. Quantum Round-Elimination Conjecture and Implication (Section 1.2) -/

section Conjecture

/-- **Conjecture (Section 1.2)**: the orthogonal rank of `G_K` grows super-polynomially in `n`
(`ξ(G_K) ≥ n ^ ω(1)` for even `n`). -/
def GKOrthogonalRankSuperPolyConjecture : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → (n : ℝ) ^ k ≤ (orthogonalRank (gkGraph n) : ℝ)

/-- **Section 1.2 implication**: assuming `GKOrthogonalRankSuperPolyConjecture`, the one-round
exact quantum communication complexity of `K-list` is super-logarithmic in `n`. -/
theorem oneRoundQuantumCC_kListFamily_superlog_of_conjecture
    (hconj : GKOrthogonalRankSuperPolyConjecture) :
    ∀ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      C * Real.logb 2 (n : ℝ) ≤
        ((oneRoundQuantumCC (listDomain (kListFamily n)) listFun).toNat : ℝ) := by
  intro C
  set k := Nat.ceil (max C 0) + 1
  obtain ⟨N₀, hN₀⟩ := hconj k
  refine ⟨max N₀ 2, fun n hn heven ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have h1q := oneRoundQuantumCC_list (kListFamily n)
  rw [listGraph_kListFamily hn2] at h1q
  rw [h1q, ENat.toNat_natCast]
  have hrank := hN₀ n ((le_max_left _ _).trans hn) heven
  have hclog : (orthogonalRank (gkGraph n) : ℝ) ≤
      (2 : ℝ) ^ (Nat.clog 2 (orthogonalRank (gkGraph n))) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (orthogonalRank (gkGraph n))
  have hpow_le : (n : ℝ) ^ k ≤ (2 : ℝ) ^ (Nat.clog 2 (orthogonalRank (gkGraph n))) :=
    hrank.trans hclog
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) hpow_le
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hCk : C ≤ (k : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
    dsimp only [k]; push_cast; linarith
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  exact (mul_le_mul_of_nonneg_right hCk hlogn_nn).trans hlog

end Conjecture

/-! ### 4. Entanglement-Assisted Two-Round Protocol (`lem:entang`, Section 4.4) -/

section EntanglementAssisted

/-- Applying local linear operators `K_A` on Alice's space `A` and `K_B` on Bob's space `B`
to a bipartite state `ψ ∈ EuclideanSpace ℂ (A × B)`. -/
def applyLocalOp {A B : Type*} [Fintype A] [Fintype B]
    (KA : Matrix A A ℂ) (KB : Matrix B B ℂ) (ψ : EuclideanSpace ℂ (A × B)) :
    EuclideanSpace ℂ (A × B) :=
  WithLp.toLp 2 fun p ↦ ∑ a : A, ∑ b : B, KA p.1 a * KB p.2 b * ψ.ofLp (a, b)

/-- A two-round entanglement-assisted classical communication protocol (Bob sends `bobBits` bits,
Alice replies with `aliceBits` bits, Bob produces output in `R` via a local POVM). -/
structure EntangledTwoRoundProtocol (X Y R : Type*) [Fintype R] where
  /-- Alice's local shared-entanglement Hilbert space index type. -/
  A : Type
  /-- Bob's local shared-entanglement Hilbert space index type. -/
  B : Type
  /-- Fintype instance for Alice's local entanglement register. -/
  [fintypeA : Fintype A]
  /-- Fintype instance for Bob's local entanglement register. -/
  [fintypeB : Fintype B]
  /-- Decidable equality for Alice's local entanglement register. -/
  [decEqA : DecidableEq A]
  /-- Decidable equality for Bob's local entanglement register. -/
  [decEqB : DecidableEq B]
  /-- Input-independent shared entangled pure state `|Ψ⟩_{AB}`. -/
  initState : EuclideanSpace ℂ (A × B)
  /-- The shared entangled state is a unit vector. -/
  hinit : ‖initState‖ = 1
  /-- Classical bits sent by Bob in Round 1. -/
  bobBits : ℕ
  /-- Classical bits sent by Alice in Round 2. -/
  aliceBits : ℕ
  /-- Bob's local Kraus operators for Round 1 measurement outcome `m₁`. -/
  bobKraus : Y → Fin (2 ^ bobBits) → Matrix B B ℂ
  /-- Completeness of Bob's local instrument: `∑ m₁, K_{B, m₁}ᴴ K_{B, m₁} = I`. -/
  hbobKraus : ∀ y, ∑ m₁ : Fin (2 ^ bobBits), (bobKraus y m₁)ᴴ * bobKraus y m₁ = 1
  /-- Alice's local Kraus operators for Round 2 outcome `m₂` given `x` and Bob's message `m₁`. -/
  aliceKraus : X → Fin (2 ^ bobBits) → Fin (2 ^ aliceBits) → Matrix A A ℂ
  /-- Completeness of Alice's local instrument: `∑ m₂, K_{A, m₂}ᴴ K_{A, m₂} = I`. -/
  haliceKraus : ∀ x m₁,
    ∑ m₂ : Fin (2 ^ aliceBits), (aliceKraus x m₁ m₂)ᴴ * aliceKraus x m₁ m₂ = 1
  /-- Bob's final local POVM conditioned on his input `y` and transcript `(m₁, m₂)`. -/
  finalMeas : Y → Fin (2 ^ bobBits) → Fin (2 ^ aliceBits) → POVM R B

attribute [local instance] EntangledTwoRoundProtocol.fintypeA EntangledTwoRoundProtocol.fintypeB
  EntangledTwoRoundProtocol.decEqA EntangledTwoRoundProtocol.decEqB

/-- Output probability of `P : EntangledTwoRoundProtocol X Y R` producing `r` on `(x, y)`. -/
noncomputable def EntangledTwoRoundProtocol.outProb {X Y R : Type*} [Fintype R]
    (P : EntangledTwoRoundProtocol X Y R) (x : X) (y : Y) (r : R) : ℝ :=
  ∑ m₁ : Fin (2 ^ P.bobBits), ∑ m₂ : Fin (2 ^ P.aliceBits),
    (P.finalMeas y m₁ m₂).densityProb
      (partialTraceLeft (pureState (applyLocalOp (P.aliceKraus x m₁ m₂) (P.bobKraus y m₁)
        P.initState))) r

/-- Output probabilities of an entanglement-assisted protocol are nonnegative. -/
theorem EntangledTwoRoundProtocol.outProb_nonneg {X Y R : Type*} [Fintype R]
    (P : EntangledTwoRoundProtocol X Y R) (x : X) (y : Y) (r : R) :
    0 ≤ P.outProb x y r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    POVM.densityProb_nonneg _ (posSemidef_partialTraceLeft (posSemidef_pureState _)) r

/-- Output probabilities of an entanglement-assisted protocol sum to `1`. -/
theorem EntangledTwoRoundProtocol.sum_outProb {X Y R : Type*} [Fintype R]
    (P : EntangledTwoRoundProtocol X Y R) (x : X) (y : Y) :
    ∑ r : R, P.outProb x y r = 1 := by
  dsimp only [outProb]
  rw [Finset.sum_comm]
  have h1 : ∀ m₁ : Fin (2 ^ P.bobBits),
      (∑ r : R, ∑ m₂ : Fin (2 ^ P.aliceBits),
        (P.finalMeas y m₁ m₂).densityProb
          (partialTraceLeft (pureState (applyLocalOp (P.aliceKraus x m₁ m₂) (P.bobKraus y m₁)
            P.initState))) r) =
      ∑ m₂ : Fin (2 ^ P.aliceBits),
        ‖applyLocalOp (P.aliceKraus x m₁ m₂) (P.bobKraus y m₁) P.initState‖ ^ 2 := fun m₁ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [POVM.sum_densityProb, trace_partialTraceLeft, trace_pureState, Complex.ofReal_re]
  simp_rw [h1]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  have hsqC : ∀ (v : EuclideanSpace ℂ (P.A × P.B)),
      ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := fun v ↦ by
    rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
  have hinner : ∀ m₁ : Fin (2 ^ P.bobBits),
      ∑ m₂ : Fin (2 ^ P.aliceBits),
        ((‖applyLocalOp (P.aliceKraus x m₁ m₂) (P.bobKraus y m₁) P.initState‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : P.A, ∑ b : P.B,
        (∑ b' : P.B, P.bobKraus y m₁ b b' * P.initState.ofLp (a, b')) *
        star (∑ b' : P.B, P.bobKraus y m₁ b b' * P.initState.ofLp (a, b')) := by
    intro m₁
    simp_rw [hsqC, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      Pi.star_apply]
    dsimp only [applyLocalOp]
    let φ : P.A → P.B → ℂ := fun a b ↦ ∑ b' : P.B, P.bobKraus y m₁ b b' * P.initState.ofLp (a, b')
    have hfactor : ∀ m₂ a b, (∑ a' : P.A, ∑ b' : P.B,
        P.aliceKraus x m₁ m₂ a a' * P.bobKraus y m₁ b b' * P.initState.ofLp (a', b')) =
        ∑ a' : P.A, P.aliceKraus x m₁ m₂ a a' * φ a' b := fun m₂ a b ↦ by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      dsimp only [φ]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by ring
    simp_rw [hfactor, star_sum, star_mul]
    have hKA : ∀ a₁ a₂ : P.A,
        (∑ m₂ : Fin (2 ^ P.aliceBits), ∑ a : P.A,
          star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂) =
        if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
      have h := congrFun (congrFun (P.haliceKraus x m₁) a₁) a₂
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        using h
    trans ∑ b : P.B, ∑ a₁ : P.A, ∑ a₂ : P.A,
        (∑ m₂ : Fin (2 ^ P.aliceBits), ∑ a : P.A,
          star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂) *
        (φ a₂ b * star (φ a₁ b))
    · simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
      trans ∑ b : P.B, ∑ m₂ : Fin (2 ^ P.aliceBits), ∑ a : P.A, ∑ a₂ : P.A, ∑ a₁ : P.A,
          star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂ * (φ a₂ b * star (φ a₁ b))
      · trans ∑ m₂ : Fin (2 ^ P.aliceBits), ∑ b : P.B, ∑ a : P.A, ∑ a₂ : P.A, ∑ a₁ : P.A,
            star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂ *
              (φ a₂ b * star (φ a₁ b))
        · refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ by ring
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        trans ∑ a₁ : P.A, ∑ m₂ : Fin (2 ^ P.aliceBits), ∑ a : P.A, ∑ a₂ : P.A,
            star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂ *
              (φ a₂ b * star (φ a₁ b))
        · trans ∑ m₂ : Fin (2 ^ P.aliceBits), ∑ a₁ : P.A, ∑ a : P.A, ∑ a₂ : P.A,
              star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂ *
                (φ a₂ b * star (φ a₁ b))
          · refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            trans ∑ a : P.A, ∑ a₁ : P.A, ∑ a₂ : P.A,
                star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂ *
                  (φ a₂ b * star (φ a₁ b))
            · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          trans ∑ m₂ : Fin (2 ^ P.aliceBits), ∑ a₂ : P.A, ∑ a : P.A,
              star (P.aliceKraus x m₁ m₂ a a₁) * P.aliceKraus x m₁ m₂ a a₂ *
                (φ a₂ b * star (φ a₁ b))
          · exact Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
    · simp_rw [hKA]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single a₁ (fun a₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
      simp [φ, mul_comm]
  simp_rw [Complex.ofReal_sum, hinner]
  have hKB : ∀ b₁ b₂ : P.B,
      (∑ m₁ : Fin (2 ^ P.bobBits), ∑ b : P.B,
        star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂) =
      if b₁ = b₂ then 1 else 0 := fun b₁ b₂ ↦ by
    have h := congrFun (congrFun (P.hbobKraus y) b₁) b₂
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using h
  have hsum_init : ∑ a : P.A, ∑ b : P.B, P.initState.ofLp (a, b) * star (P.initState.ofLp (a, b)) =
      1 := by
    have h := hsqC P.initState
    rw [P.hinit, one_pow, Complex.ofReal_one, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fintype.sum_prod_type] at h
    exact h.symm
  rw [← hsum_init]
  simp_rw [star_sum, star_mul]
  trans ∑ a : P.A, ∑ b₁ : P.B, ∑ b₂ : P.B,
      (∑ m₁ : Fin (2 ^ P.bobBits), ∑ b : P.B,
        star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂) *
      (P.initState.ofLp (a, b₂) * star (P.initState.ofLp (a, b₁)))
  · simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    trans ∑ m₁ : Fin (2 ^ P.bobBits), ∑ b : P.B, ∑ b₂ : P.B, ∑ b₁ : P.B,
        star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂ *
          (P.initState.ofLp (a, b₂) * star (P.initState.ofLp (a, b₁)))
    · refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ by ring
    · trans ∑ b₁ : P.B, ∑ m₁ : Fin (2 ^ P.bobBits), ∑ b : P.B, ∑ b₂ : P.B,
          star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂ *
            (P.initState.ofLp (a, b₂) * star (P.initState.ofLp (a, b₁)))
      · trans ∑ m₁ : Fin (2 ^ P.bobBits), ∑ b₁ : P.B, ∑ b : P.B, ∑ b₂ : P.B,
            star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂ *
              (P.initState.ofLp (a, b₂) * star (P.initState.ofLp (a, b₁)))
        · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          trans ∑ b : P.B, ∑ b₁ : P.B, ∑ b₂ : P.B,
              star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂ *
                (P.initState.ofLp (a, b₂) * star (P.initState.ofLp (a, b₁)))
          · exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        trans ∑ m₁ : Fin (2 ^ P.bobBits), ∑ b₂ : P.B, ∑ b : P.B,
            star (P.bobKraus y m₁ b b₁) * P.bobKraus y m₁ b b₂ *
              (P.initState.ofLp (a, b₂) * star (P.initState.ofLp (a, b₁)))
        · exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
  · simp_rw [hKB]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_eq_single b₁ (fun b₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
    simp

/-- Exactness of a two-round entanglement-assisted protocol on promise domain `D`. -/
def EntangledTwoRoundProtocol.SolvesExact {X Y R : Type*} [Fintype R]
    (P : EntangledTwoRoundProtocol X Y R) (D : Set (X × Y)) (f : X → Y → R) : Prop :=
  ∀ x y, (x, y) ∈ D → P.outProb x y (f x y) = 1

/-- **Lemma (`lem:entang`)**: for every positive even integer `n ≥ 2`, there exists a two-round
entanglement-assisted protocol solving `K-list` in which Bob sends `1` classical bit and Alice
replies with `⌈log₂ n⌉ + 2` classical bits (using `|Φ_n⟩` and two EPR pairs as shared
entanglement). -/
theorem exists_entangled_twoRound_kListFamily {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ P : EntangledTwoRoundProtocol (Fin n → Bool) (Finset (Fin n → Bool)) (Fin n → Bool),
      P.bobBits = 1 ∧ P.aliceBits = Nat.clog 2 n + 2 ∧
      P.SolvesExact (listDomain (kListFamily n)) listFun := by
  classical
  set ℓ := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h4n_le : 4 * n ≤ 2 ^ (ℓ + 2) := by
    rw [pow_add]; norm_num; omega
  -- Shared entanglement `|Φ_n⟩ ⊗ |Φ⁺⟩ ⊗ |Φ⁺⟩` on `H × H`, `H := Fin n × Fin 2 × Fin 2`.
  let H := Fin n × Fin 2 × Fin 2
  let Ψ : EuclideanSpace ℂ (H × H) :=
    WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((1 / (2 * Real.sqrt n) : ℝ) : ℂ) else 0
  have hΨ_norm : ‖Ψ‖ = 1 := by
    have hsq : ((‖Ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h1 : ((‖Ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ Ψ Ψ := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      simp only [Pi.star_apply, Ψ, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcardH : Fintype.card H = 4 * n := by simp [H]; ring
      rw [hcardH, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        show ((4 * n : ℕ) : ℂ) = (((4 * n : ℕ) : ℝ) : ℂ) by rfl, ← Complex.ofReal_mul]
      congr 1
      push_cast
      have hsq' : (2 * Real.sqrt n) * (2 * Real.sqrt n) = 4 * (n : ℝ) := by
        calc (2 * Real.sqrt n) * (2 * Real.sqrt n) = 4 * (Real.sqrt n * Real.sqrt n) := by ring
          _ = 4 * n := by rw [Real.mul_self_sqrt hn_pos.le]
      field_simp [hsqrt_n_pos.ne']
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using Complex.ofReal_injective hsq)
  -- Distance parameters `γ(L), β(L)` for each list `L`.
  let distOf (L : Finset (Fin n → Bool)) : ℕ :=
    if h : L ∈ kListFamily n then (exists_dist_of_mem_kListFamily h).choose else n
  have hdist_spec : ∀ L ∈ kListFamily n,
      n / 2 ≤ distOf L ∧ distOf L ≤ n ∧ IsEquidistant n (distOf L) L := fun L hL ↦ by
    simp only [distOf, hL, ↓reduceDIte]
    exact (exists_dist_of_mem_kListFamily hL).choose_spec
  have hratio_mem : ∀ L : Finset (Fin n → Bool),
      0 ≤ (n : ℝ) / (2 * (distOf L : ℝ)) ∧ (n : ℝ) / (2 * (distOf L : ℝ)) ≤ 1 := fun L ↦ by
    by_cases hL : L ∈ kListFamily n
    · have hspec := hdist_spec L hL
      obtain ⟨m, hm⟩ := heven
      have h2d : n ≤ 2 * distOf L := by omega
      have hd_pos : (0 : ℝ) < distOf L := by exact_mod_cast (by omega : 0 < distOf L)
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h2d)⟩
    · simp only [distOf, hL, ↓reduceDIte]
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let γ (L : Finset (Fin n → Bool)) : ℝ := Real.sqrt (1 - (n : ℝ) / (2 * (distOf L : ℝ)))
  let β (L : Finset (Fin n → Bool)) : ℝ := Real.sqrt ((n : ℝ) / (2 * (distOf L : ℝ)))
  have hγβ_sq : ∀ L, γ L ^ 2 + β L ^ 2 = 1 := fun L ↦ by
    have hr := hratio_mem L
    dsimp only [γ, β]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hr.1]; ring
  -- Round 1: Bob projects qubit `b₁` onto `|ξ_{m₁}⟩` (resetting `b₁` to `0`):
  -- `ξ 0 = (γ, β)`, `ξ 1 = (β, -γ)`.
  let ξ (L : Finset (Fin n → Bool)) (m₁ b₁ : Fin 2) : ℂ :=
    if m₁ = 0 then (if b₁ = 0 then (γ L : ℂ) else (β L : ℂ))
    else (if b₁ = 0 then (β L : ℂ) else -(γ L : ℂ))
  let bobKraus (L : Finset (Fin n → Bool)) (m₁ : Fin (2 ^ 1)) : Matrix H H ℂ :=
    Matrix.of fun r c ↦
      if r.1 = c.1 ∧ r.2.1 = 0 ∧ r.2.2 = c.2.2 then ξ L ⟨m₁.val, m₁.isLt⟩ c.2.1 else 0
  have hbobKraus : ∀ L, ∑ m₁ : Fin (2 ^ 1), (bobKraus L m₁)ᴴ * bobKraus L m₁ = 1 := by
    intro L
    ext ⟨i₁, a₁, c₁⟩ ⟨i₂, a₂, c₂⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobKraus, Matrix.of_apply]
    simp_rw [show ∀ f : H → ℂ, (∑ x : H, f x) = ∑ i : Fin n, ∑ a : Fin 2, ∑ c : Fin 2,
      f (i, a, c) from fun f ↦ by simp only [H, Fintype.sum_prod_type]]
    have hsimp : ∀ m₁ : Fin (2 ^ 1),
        (∑ i : Fin n, ∑ a : Fin 2, ∑ c : Fin 2,
          star (if i = i₁ ∧ a = 0 ∧ c = c₁ then ξ L ⟨m₁.val, m₁.isLt⟩ a₁ else 0) *
          (if i = i₂ ∧ a = 0 ∧ c = c₂ then ξ L ⟨m₁.val, m₁.isLt⟩ a₂ else 0)) =
        if i₁ = i₂ ∧ c₁ = c₂ then
          star (ξ L ⟨m₁.val, m₁.isLt⟩ a₁) * ξ L ⟨m₁.val, m₁.isLt⟩ a₂ else 0 := fun m₁ ↦ by
      rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ by simp [hi]) (by simp)]
      rw [Finset.sum_eq_single (0 : Fin 2) (fun a _ ha ↦ by simp [ha]) (by simp)]
      rw [Finset.sum_eq_single c₁ (fun c _ hc ↦ by simp [hc]) (by simp)]
      by_cases h12 : i₁ = i₂ ∧ c₁ = c₂
      · simp [h12.1, h12.2]
      · simp [h12]
    simp_rw [hsimp]
    by_cases h12 : i₁ = i₂ ∧ c₁ = c₂
    · have hsqC : (γ L : ℂ) ^ 2 + (β L : ℂ) ^ 2 = 1 := by exact_mod_cast hγβ_sq L
      simp only [h12, ↓reduceIte, Prod.mk.injEq, true_and]
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [Fin.sum_univ_two, ξ, Complex.conj_ofReal]
      · linear_combination hsqC
      · ring
      · ring
      · linear_combination hsqC
    · simp only [h12, ↓reduceIte, Finset.sum_const_zero, Prod.mk.injEq]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.2⟩ h12).symm
  -- Round 2: Alice applies correction `C_{m₁}` on `a₁`, `U_x` on `(a₁, i_A)`, QFT `F_n` on `i_A`,
  -- then measures `i_A` in `{|j⟩}` (`j : Fin n`) and `(a₁, a₂)` in the Bell basis `{|Φ_{p, q}⟩}`!
  -- Roots of unity `ω(j, i) = exp(2πi * j * i / n)`.
  let ω (j i : Fin n) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((j.val * i.val : ℕ) : ℂ) / (n : ℂ))
  have hω_norm : ∀ j i : Fin n, star (ω j i) * ω j i = 1 := fun j i ↦ by
    dsimp only [ω]
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((j.val * i.val : ℕ) : ℂ) / (n : ℂ)) =
        -(2 * Real.pi * Complex.I * ((j.val * i.val : ℕ) : ℂ) / (n : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hqft_orth : ∀ i₁ i₂ : Fin n,
      ∑ j : Fin n, star (ω j i₁) * ω j i₂ = if i₁ = i₂ then (n : ℂ) else 0 := by
    intro i₁ i₂
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [hω_norm, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    · simp only [h12, ↓reduceIte]
      let ζ : ℂ := Complex.exp
        (2 * Real.pi * Complex.I * (((i₂.val : ℤ) - (i₁.val : ℤ) : ℤ) : ℂ) / (n : ℂ))
      have hterm : ∀ j : Fin n, star (ω j i₁) * ω j i₂ = ζ ^ j.val := fun j ↦ by
        dsimp only [ω, ζ]
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]
        have hconj : (starRingEnd ℂ)
            (2 * Real.pi * Complex.I * ((j.val * i₁.val : ℕ) : ℂ) / (n : ℂ)) =
            -(2 * Real.pi * Complex.I * ((j.val * i₁.val : ℕ) : ℂ) / (n : ℂ)) := by
          simp [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [hconj, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hterm]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : (((i₂.val : ℤ) - (i₁.val : ℤ) : ℤ) : ℂ) = (k : ℂ) * (n : ℂ) := by
          have hk' : (2 * Real.pi * Complex.I) *
              ((((i₂.val : ℤ) - (i₁.val : ℤ) : ℤ) : ℂ) / (n : ℂ)) =
              (2 * Real.pi * Complex.I) * (k : ℂ) := by
            linear_combination hk
          have := mul_left_cancel₀ hpi hk'
          exact (div_eq_iff hnC).mp this
        have hZ : (i₂.val : ℤ) - (i₁.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hdiv
        have hlt1 : (i₁.val : ℤ) < n := by exact_mod_cast i₁.isLt
        have hlt2 : (i₂.val : ℤ) < n := by exact_mod_cast i₂.isLt
        have hk0 : k = 0 := by nlinarith
        subst hk0
        exact h12 (Fin.ext (by omega))
      have hζn : ζ ^ n = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I *
            (((i₂.val : ℤ) - (i₁.val : ℤ) : ℤ) : ℂ) / (n : ℂ)) =
            (((i₂.val : ℤ) - (i₁.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hnC]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hgeom : (∑ j : Fin n, ζ ^ j.val) * (ζ - 1) = ζ ^ n - 1 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_mul]
      rw [hζn, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  -- Correction `C_{m₁}` on `a₁`, phase `(-1)^{x_i}` controlled on `a₁`, Bell projection `(p, q)`.
  -- Amplitude `amp x m₁ (j, p, q) c = ⟨j, Φ_{p,q}| (F_n ⊗ I) U_x (I ⊗ C_{m₁} ⊗ I) |c⟩`.
  let corrMat (m₁ : Fin 2) (a' a : Fin 2) : ℂ :=
    if m₁ = 0 then (if a' = a then 1 else 0)
    else (if a' = 0 ∧ a = 1 then -1 else if a' = 1 ∧ a = 0 then 1 else 0)
  let bellBra (p q : Fin 2) (a₁' a₂ : Fin 2) : ℂ :=
    if a₁' = 0 ∧ a₂ = q then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if a₁' = 1 ∧ a₂ ≠ q then (if p = 0 then 1 else -1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else 0
  let amp (x : Fin n → Bool) (m₁ : Fin 2) (j : Fin n) (p q : Fin 2) (c : H) : ℂ :=
    ((1 / Real.sqrt n : ℝ) : ℂ) * ω j c.1 *
      ∑ a' : Fin 2, bellBra p q a' c.2.2 *
        (if a' = 1 ∧ x c.1 then (-1 : ℂ) else 1) * corrMat m₁ a' c.2.1
  -- Encode `(j, p, q) ∈ Fin n × Fin 2 × Fin 2` into `m₂ : Fin (2 ^ (ℓ + 2))` as `4*j + 2*p + q`.
  let encM₂ (j : Fin n) (p q : Fin 2) : Fin (2 ^ (ℓ + 2)) :=
    ⟨4 * j.val + 2 * p.val + q.val, by have := j.isLt; have := p.isLt; have := q.isLt; omega⟩
  let aliceKraus (x : Fin n → Bool) (m₁ : Fin (2 ^ 1)) (m₂ : Fin (2 ^ (ℓ + 2))) : Matrix H H ℂ :=
    if h : m₂.val < 4 * n then
      let j : Fin n := ⟨m₂.val / 4, by omega⟩
      let p : Fin 2 := ⟨(m₂.val % 4) / 2, by omega⟩
      let q : Fin 2 := ⟨m₂.val % 2, by omega⟩
      Matrix.of fun r c ↦ if r = (⟨0, by omega⟩, 0, 0) then amp x ⟨m₁.val, m₁.isLt⟩ j p q c else 0
    else 0
  have hbell_orth : ∀ (a₁' a₂' b₁' b₂' : Fin 2),
      (∑ p : Fin 2, ∑ q : Fin 2, star (bellBra p q a₁' a₂') * bellBra p q b₁' b₂') =
        if a₁' = b₁' ∧ a₂' = b₂' then 1 else 0 := by
    intro a₁' a₂' b₁' b₂'
    have hinv2' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    fin_cases a₁' <;> fin_cases a₂' <;> fin_cases b₁' <;> fin_cases b₂' <;>
      simp [Fin.sum_univ_two, bellBra, Complex.conj_ofReal, hinv2'] <;> norm_num
  have hcorr_orth : ∀ (m₁ a₁ a₂ : Fin 2),
      (∑ a' : Fin 2, star (corrMat m₁ a' a₁) * corrMat m₁ a' a₂) = if a₁ = a₂ then 1 else 0 := by
    intro m₁ a₁ a₂
    fin_cases m₁ <;> fin_cases a₁ <;> fin_cases a₂ <;>
      simp [corrMat]
  have haliceKraus : ∀ x m₁,
      ∑ m₂ : Fin (2 ^ (ℓ + 2)), (aliceKraus x m₁ m₂)ᴴ * aliceKraus x m₁ m₂ = 1 := by
    intro x m₁
    ext c₁ c₂
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hsplit : (∑ m₂ : Fin (2 ^ (ℓ + 2)), ((aliceKraus x m₁ m₂)ᴴ * aliceKraus x m₁ m₂) c₁ c₂) =
        ∑ j : Fin n, ∑ p : Fin 2, ∑ q : Fin 2,
          star (amp x ⟨m₁.val, m₁.isLt⟩ j p q c₁) * amp x ⟨m₁.val, m₁.isLt⟩ j p q c₂ := by
      have hfilt : (∑ m₂ : Fin (2 ^ (ℓ + 2)),
            ((aliceKraus x m₁ m₂)ᴴ * aliceKraus x m₁ m₂) c₁ c₂) =
          ∑ m₂ ∈ Finset.univ.filter (fun m₂ : Fin (2 ^ (ℓ + 2)) ↦ m₂.val < 4 * n),
            ((aliceKraus x m₁ m₂)ᴴ * aliceKraus x m₁ m₂) c₁ c₂ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        by_cases h : m₂.val < 4 * n
        · simp [h]
        · simp [h, aliceKraus]
      rw [hfilt]
      have hprod3 : (∑ j : Fin n, ∑ p : Fin 2, ∑ q : Fin 2,
            star (amp x ⟨m₁.val, m₁.isLt⟩ j p q c₁) * amp x ⟨m₁.val, m₁.isLt⟩ j p q c₂) =
          ∑ t : (Fin n × Fin 2) × Fin 2,
            star (amp x ⟨m₁.val, m₁.isLt⟩ t.1.1 t.1.2 t.2 c₁) *
              amp x ⟨m₁.val, m₁.isLt⟩ t.1.1 t.1.2 t.2 c₂ := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hprod3]
      refine Finset.sum_bij (fun m₂ hm₂ ↦
          (((⟨m₂.val / 4, by have := (Finset.mem_filter.mp hm₂).2; omega⟩ : Fin n),
            (⟨(m₂.val % 4) / 2, by omega⟩ : Fin 2)),
           (⟨m₂.val % 2, by omega⟩ : Fin 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          have h1 := congrArg (fun t ↦ t.1.1.val) h
          have h2 := congrArg (fun t ↦ t.1.2.val) h
          have h3 := congrArg (fun t ↦ t.2.val) h
          dsimp at h1 h2 h3
          exact Fin.ext (by omega))
        (fun ⟨⟨j, p⟩, q⟩ _ ↦ ⟨encM₂ j p q,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [encM₂]; have := j.isLt; have := p.isLt; have := q.isLt; omega⟩,
          Prod.ext (Prod.ext (Fin.ext (by dsimp [encM₂]; have := p.isLt; have := q.isLt; omega))
            (Fin.ext (by dsimp [encM₂]; have := p.isLt; have := q.isLt; omega)))
            (Fin.ext (by dsimp [encM₂]; have := q.isLt; omega))⟩)
        (fun m₂ hm₂ ↦ ?_)
      have hlt := (Finset.mem_filter.mp hm₂).2
      simp only [aliceKraus, hlt, ↓reduceDIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single ((⟨0, by omega⟩, 0, 0) : H) (fun r _ hr ↦ by simp [hr]) (by simp)]
      simp
    rw [hsplit]
    -- Factor out QFT sum over `j` and Bell sum over `(p, q)`!
    have hfactor : ∀ j p q,
        star (amp x ⟨m₁.val, m₁.isLt⟩ j p q c₁) * amp x ⟨m₁.val, m₁.isLt⟩ j p q c₂ =
        (((1 / (n : ℝ) : ℝ) : ℂ) * (star (ω j c₁.1) * ω j c₂.1)) *
        (star (∑ a' : Fin 2, bellBra p q a' c₁.2.2 *
            (if a' = 1 ∧ x c₁.1 then (-1 : ℂ) else 1) * corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
         (∑ b' : Fin 2, bellBra p q b' c₂.2.2 *
            (if b' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) * corrMat ⟨m₁.val, m₁.isLt⟩ b' c₂.2.1)) := by
      intro j p q
      dsimp only [amp]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((1 / Real.sqrt n : ℝ) : ℂ) * ((1 / Real.sqrt n : ℝ) : ℂ) =
          ((1 / (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      rw [← hsq]; ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hqft_orth]
    by_cases h1 : c₁.1 = c₂.1
    · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hinvn : ((1 / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) = 1 := by
        rw [one_div, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hnC]
      simp only [h1, ↓reduceIte, hinvn, one_mul]
      -- Now evaluate the Bell sum over `(p, q)`!
      simp_rw [star_sum, star_mul, Finset.sum_mul_sum]
      trans ∑ a' : Fin 2, ∑ b' : Fin 2,
          (∑ p : Fin 2, ∑ q : Fin 2, star (bellBra p q a' c₁.2.2) * bellBra p q b' c₂.2.2) *
          (star ((if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) * corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
            ((if b' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) * corrMat ⟨m₁.val, m₁.isLt⟩ b' c₂.2.1))
      · simp_rw [Finset.sum_mul]
        trans ∑ a' : Fin 2, ∑ p : Fin 2, ∑ q : Fin 2, ∑ b' : Fin 2,
            star (bellBra p q a' c₁.2.2) * bellBra p q b' c₂.2.2 *
              (star ((if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                  corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
                ((if b' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                  corrMat ⟨m₁.val, m₁.isLt⟩ b' c₂.2.1))
        · trans ∑ p : Fin 2, ∑ a' : Fin 2, ∑ q : Fin 2, ∑ b' : Fin 2,
              star (bellBra p q a' c₁.2.2) * bellBra p q b' c₂.2.2 *
                (star ((if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                    corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
                  ((if b' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                    corrMat ⟨m₁.val, m₁.isLt⟩ b' c₂.2.1))
          · refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun b' _ ↦ by
                simp only [star_mul]; ring
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun a' _ ↦ ?_
          trans ∑ p : Fin 2, ∑ b' : Fin 2, ∑ q : Fin 2,
              star (bellBra p q a' c₁.2.2) * bellBra p q b' c₂.2.2 *
                (star ((if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                    corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
                  ((if b' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                    corrMat ⟨m₁.val, m₁.isLt⟩ b' c₂.2.1))
          · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      · simp_rw [hbell_orth]
        by_cases h22 : c₁.2.2 = c₂.2.2
        · simp only [h22, and_true]
          have hdiag : ∀ a' : Fin 2,
              (∑ b' : Fin 2, (if a' = b' then (1 : ℂ) else 0) *
                (star ((if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                    corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
                  ((if b' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                    corrMat ⟨m₁.val, m₁.isLt⟩ b' c₂.2.1))) =
              star (corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) * corrMat ⟨m₁.val, m₁.isLt⟩ a' c₂.2.1 := by
            intro a'
            rw [Finset.sum_eq_single a' (fun b' _ hb' ↦ by simp [Ne.symm hb']) (by simp)]
            simp only [↓reduceIte, one_mul, star_mul]
            have hsign : star (if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) *
                (if a' = 1 ∧ x c₂.1 then (-1 : ℂ) else 1) = 1 := by
              split_ifs <;> simp
            linear_combination (star (corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁.2.1) *
              corrMat ⟨m₁.val, m₁.isLt⟩ a' c₂.2.1) * hsign
          simp_rw [hdiag, hcorr_orth]
          have heq : (c₁.2.1 = c₂.2.1) ↔ (c₁ = c₂) :=
            ⟨fun h ↦ Prod.ext h1 (Prod.ext h h22), fun h ↦ by rw [h]⟩
          simp [heq]
        · simp only [h22, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd (by rw [h]) h22).symm
    · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (by rw [h]) h1).symm
  -- Compute the post-measurement pure state on Bob's register `H` for any valid `(m₁, j, p, q)`.
  -- Define Bob's normalized state `ψBob L j p q x : EuclideanSpace ℂ H` directly:
  let ψBob (L : Finset (Fin n → Bool)) (j : Fin n) (p q : Fin 2) (x : Fin n → Bool) :
      EuclideanSpace ℂ H :=
    WithLp.toLp 2 fun b : H ↦
      if b.2.1 = 0 then
        ((1 / Real.sqrt n : ℝ) : ℂ) * ω j b.1 *
          (if b.2.2 = q then (γ L : ℂ)
           else (if p = 0 then (1 : ℂ) else -1) *
             (if x b.1 then (-1 : ℂ) else 1) * (β L : ℂ))
      else 0
  have hψBob_inner : ∀ L j p q x y,
      inner ℂ (ψBob L j p q x) (ψBob L j p q y) =
        (γ L : ℂ) ^ 2 + (β L : ℂ) ^ 2 * (((n : ℂ) - 2 * (hammingDist x y : ℂ)) / (n : ℂ)) := by
    intro L j p q x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Pi.star_apply]
    have hinner_i : ∀ i : Fin n,
        (∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          (ψBob L j p q y).ofLp (i, b₁, b₂) * star ((ψBob L j p q x).ofLp (i, b₁, b₂))) =
        ((1 / (n : ℝ) : ℝ) : ℂ) *
          ((γ L : ℂ) ^ 2 + (β L : ℂ) ^ 2 *
            ((if x i then (-1 : ℂ) else 1) * (if y i then (-1 : ℂ) else 1))) := by
      intro i
      rw [Finset.sum_eq_single (0 : Fin 2) (fun b₁ _ hb₁ ↦ by simp [ψBob, hb₁]) (by simp)]
      have hsq : ((1 / Real.sqrt n : ℝ) : ℂ) * ((1 / Real.sqrt n : ℝ) : ℂ) =
          ((1 / (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      have hω1 : ω j i * star (ω j i) = 1 := by rw [mul_comm, hω_norm]
      have hc : (((1 / Real.sqrt n : ℝ) : ℂ) * ω j i) *
          star (((1 / Real.sqrt n : ℝ) : ℂ) * ω j i) = ((1 / (n : ℝ) : ℝ) : ℂ) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        calc
          ((1 / Real.sqrt n : ℝ) : ℂ) * ω j i *
              ((starRingEnd ℂ) (ω j i) * ((1 / Real.sqrt n : ℝ) : ℂ)) =
              (((1 / Real.sqrt n : ℝ) : ℂ) * ((1 / Real.sqrt n : ℝ) : ℂ)) *
                (ω j i * star (ω j i)) := by rw [Complex.star_def]; ring
          _ = ((1 / (n : ℝ) : ℝ) : ℂ) := by rw [hsq, hω1, mul_one]
      have hterm_eq : ∀ u v : ℂ,
          (((1 / Real.sqrt n : ℝ) : ℂ) * ω j i * u) *
            star (((1 / Real.sqrt n : ℝ) : ℂ) * ω j i * v) =
          ((1 / (n : ℝ) : ℝ) : ℂ) * (u * star v) := fun u v ↦ by
        rw [star_mul]
        calc
          ((1 / Real.sqrt n : ℝ) : ℂ) * ω j i * u *
              (star v * star (((1 / Real.sqrt n : ℝ) : ℂ) * ω j i)) =
              ((((1 / Real.sqrt n : ℝ) : ℂ) * ω j i) *
                star (((1 / Real.sqrt n : ℝ) : ℂ) * ω j i)) * (u * star v) := by ring
          _ = ((1 / (n : ℝ) : ℝ) : ℂ) * (u * star v) := by rw [hc]
      fin_cases q <;> fin_cases p <;> cases hx : x i <;> cases hy : y i <;>
        (rw [Fin.sum_univ_two]
         simp only [ψBob, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, hx, hy,
           Bool.false_eq_true]
         rw [hterm_eq, hterm_eq]
         simp only [star_mul, star_neg, star_one, Complex.star_def, Complex.conj_ofReal]
         ring)
    simp_rw [hinner_i, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_neg_one_pow_xor]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hnC]
  have hψBob_norm : ∀ L j p q x, ‖ψBob L j p q x‖ = 1 := fun L j p q x ↦ by
    have hsq : ((‖ψBob L j p q x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h1 : ((‖ψBob L j p q x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (ψBob L j p q x) (ψBob L j p q x) := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h1, hψBob_inner, hammingDist_self]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hsqC : (γ L : ℂ) ^ 2 + (β L : ℂ) ^ 2 = 1 := by exact_mod_cast hγβ_sq L
      simp [div_self hnC, hsqC]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using Complex.ofReal_injective hsq)
  have hψBob_orth : ∀ L ∈ kListFamily n, ∀ j p q, ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      inner ℂ (ψBob L j p q x) (ψBob L j p q y) = 0 := by
    intro L hL j p q x hx y hy hxy
    have hspec := hdist_spec L hL
    have hdist : hammingDist x y = distOf L := hspec.2.2 x hx y hy hxy
    rw [hψBob_inner, hdist]
    have hr := hratio_mem L
    have hd_pos : (0 : ℝ) < distOf L := by exact_mod_cast (by omega : 0 < distOf L)
    have hγ2 : (γ L : ℂ) ^ 2 = 1 - (n : ℂ) / (2 * (distOf L : ℂ)) := by
      rw [← Complex.ofReal_pow]
      have h : γ L ^ 2 = 1 - (n : ℝ) / (2 * (distOf L : ℝ)) := Real.sq_sqrt (by linarith)
      rw [h]; push_cast; rfl
    have hβ2 : (β L : ℂ) ^ 2 = (n : ℂ) / (2 * (distOf L : ℂ)) := by
      rw [← Complex.ofReal_pow]
      have h : β L ^ 2 = (n : ℝ) / (2 * (distOf L : ℝ)) := Real.sq_sqrt hr.1
      rw [h]; push_cast; rfl
    rw [hγ2, hβ2]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hdC : (distOf L : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    field_simp [hnC, hdC]
    ring
  -- Build Bob's final POVM `finalMeas L m₁ m₂` via `orthogonality_lemma_pure` on `ψBob`.
  have hmeas_ex : ∀ (L : Finset (Fin n → Bool)) (m₁ : Fin (2 ^ 1)) (m₂ : Fin (2 ^ (ℓ + 2))),
      ∃ M : POVM (Fin n → Bool) H,
        L ∈ kListFamily n → (h : m₂.val < 4 * n) → ∀ x ∈ L,
          M.densityProb (pureState (ψBob L ⟨m₂.val / 4, by omega⟩ ⟨(m₂.val % 4) / 2, by omega⟩
            ⟨m₂.val % 2, by omega⟩ x)) x = 1 := by
    intro L m₁ m₂
    by_cases hcond : L ∈ kListFamily n ∧ m₂.val < 4 * n
    · set j : Fin n := ⟨m₂.val / 4, by omega⟩
      set p : Fin 2 := ⟨(m₂.val % 4) / 2, by omega⟩
      set q : Fin 2 := ⟨m₂.val % 2, by omega⟩
      obtain ⟨P, Pperp, hPpsd, hPperp_psd, hsumP, hPtr, hPperptr⟩ :=
        (orthogonality_lemma_pure (fun x : L ↦ ψBob L j p q x.1)
          (fun x ↦ hψBob_norm L j p q x.1)).mp
          (fun x y hxy ↦ hψBob_orth L hcond.1 j p q x.1 x.2 y.1 y.2
            (fun h ↦ hxy (Subtype.ext h)))
      let x₀ : Fin n → Bool := fun _ ↦ false
      let ops : (Fin n → Bool) → Matrix H H ℂ :=
        fun z ↦ (if hz : z ∈ L then P ⟨z, hz⟩ else 0) + (if z = x₀ then Pperp else 0)
      refine ⟨⟨ops, fun z ↦ Matrix.PosSemidef.add
        (by split_ifs with hz
            · exact hPpsd ⟨z, hz⟩
            · exact Matrix.PosSemidef.zero)
        (by split_ifs
            · exact hPperp_psd
            · exact Matrix.PosSemidef.zero), ?_⟩, fun _ _ x hx ↦ ?_⟩
      · simp only [ops, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h1 : (∑ z : Fin n → Bool, if hz : z ∈ L then P ⟨z, hz⟩ else 0) = ∑ z : L, P z := by
          trans ∑ z ∈ Finset.univ.filter (· ∈ L), if hz : z ∈ L then P ⟨z, hz⟩ else 0
          · exact (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              simp [hz]).symm
          · refine Finset.sum_bij (fun z hz ↦ (⟨z, (Finset.mem_filter.mp hz).2⟩ : L))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun z _ ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
              (fun z hz ↦ by
                have hzm : z ∈ L := (Finset.mem_filter.mp hz).2
                simp [hzm])
        rw [h1, hsumP]
      · dsimp only [POVM.densityProb, ops]
        simp only [hx, ↓reduceDIte, add_mul, Matrix.trace_add]
        have h1 := hPtr ⟨x, hx⟩ ⟨x, hx⟩
        simp only [↓reduceIte] at h1
        rw [h1]
        by_cases hx0 : x = x₀
        · subst hx0
          simp only [↓reduceIte]
          rw [hPperptr ⟨x₀, hx⟩, add_zero, Complex.one_re]
        · simp only [hx0, ↓reduceIte, zero_mul, Matrix.trace_zero, add_zero, Complex.one_re]
    · exact ⟨POVM.const (fun _ ↦ false), fun hL hlt ↦ absurd ⟨hL, hlt⟩ hcond⟩
  choose finalMeas hfinalMeas using hmeas_ex
  let proto : EntangledTwoRoundProtocol (Fin n → Bool) (Finset (Fin n → Bool)) (Fin n → Bool) :=
    { A := H, B := H, initState := Ψ, hinit := hΨ_norm,
      bobBits := 1, aliceBits := ℓ + 2,
      bobKraus := bobKraus, hbobKraus := hbobKraus,
      aliceKraus := aliceKraus, haliceKraus := haliceKraus,
      finalMeas := finalMeas }
  refine ⟨proto, rfl, rfl, fun x L hmem ↦ ?_⟩
  -- Verify `proto.outProb x L x = 1`!
  dsimp only [EntangledTwoRoundProtocol.outProb, proto]
  rw [listFun_apply]
  -- Evaluate `applyLocalOp (aliceKraus x m₁ m₂) (bobKraus L m₁) Ψ`!
  have hbranch : ∀ (m₁ : Fin (2 ^ 1)) (m₂ : Fin (2 ^ (ℓ + 2))),
      (finalMeas L m₁ m₂).densityProb
        (partialTraceLeft (pureState (applyLocalOp (aliceKraus x m₁ m₂) (bobKraus L m₁) Ψ))) x =
      if m₂.val < 4 * n then 1 / (8 * (n : ℝ)) else 0 := by
    intro m₁ m₂
    by_cases hlt : m₂.val < 4 * n
    · simp only [hlt, ↓reduceIte]
      set j : Fin n := ⟨m₂.val / 4, by omega⟩
      set p : Fin 2 := ⟨(m₂.val % 4) / 2, by omega⟩
      set q : Fin 2 := ⟨m₂.val % 2, by omega⟩
      -- Show `applyLocalOp ... Ψ` equals `(1 / √(8 n)) • |0⟩_A ⊗ ψBob L j p q x`!
      have hstate : ∀ r : H × H,
          (applyLocalOp (aliceKraus x m₁ m₂) (bobKraus L m₁) Ψ).ofLp r =
            if r.1 = (⟨0, by omega⟩, 0, 0) then
              ((1 / (2 * Real.sqrt (2 * n)) : ℝ) : ℂ) * (ψBob L j p q x).ofLp r.2
            else 0 := by
        rintro ⟨rA, rB⟩
        simp only [applyLocalOp, Ψ, mul_ite, mul_zero]
        have hcollapse : (∑ a : H, ∑ b : H,
            if a = b then aliceKraus x m₁ m₂ rA a * bobKraus L m₁ rB b *
              ((1 / (2 * Real.sqrt n) : ℝ) : ℂ) else 0) =
            ∑ c : H, aliceKraus x m₁ m₂ rA c * bobKraus L m₁ rB c *
              ((1 / (2 * Real.sqrt n) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun c _ ↦ by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hcollapse]
        by_cases hrA : rA = (⟨0, by omega⟩, 0, 0)
        · simp only [hrA, ↓reduceIte, aliceKraus, hlt, ↓reduceDIte, Matrix.of_apply, bobKraus]
          by_cases hrB1 : rB.2.1 = 0
          · -- Collapse `c` to `(rB.1, c₁, rB.2.2)`!
            have hsum_c : (∑ c : H, amp x ⟨m₁.val, m₁.isLt⟩ j p q c *
                (if rB.1 = c.1 ∧ rB.2.1 = 0 ∧ rB.2.2 = c.2.2 then ξ L ⟨m₁.val, m₁.isLt⟩ c.2.1
                  else 0) * ((1 / (2 * Real.sqrt n) : ℝ) : ℂ)) =
                ∑ c₁ : Fin 2, amp x ⟨m₁.val, m₁.isLt⟩ j p q (rB.1, c₁, rB.2.2) *
                  ξ L ⟨m₁.val, m₁.isLt⟩ c₁ * ((1 / (2 * Real.sqrt n) : ℝ) : ℂ) := by
              rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single rB.1 (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
              rw [Finset.sum_eq_single rB.2.2 (fun c₂ _ hc₂ ↦ by simp [Ne.symm hc₂]) (by simp)]
              simp [hrB1]
            rw [hsum_c]
            -- Key identity: `∑ c₁, corrMat m₁ a' c₁ * ξ L m₁ c₁ = if a' = 0 then γ L else β L`!
            have hcorr_ξ : ∀ a' : Fin 2,
                (∑ c₁ : Fin 2, corrMat ⟨m₁.val, m₁.isLt⟩ a' c₁ * ξ L ⟨m₁.val, m₁.isLt⟩ c₁) =
                  if a' = 0 then (γ L : ℂ) else (β L : ℂ) := fun a' ↦ by
              fin_cases m₁ <;> fin_cases a' <;> simp [Fin.sum_univ_two, corrMat, ξ]
            have hcomb : (∑ c₁ : Fin 2, amp x ⟨m₁.val, m₁.isLt⟩ j p q (rB.1, c₁, rB.2.2) *
                ξ L ⟨m₁.val, m₁.isLt⟩ c₁) =
                ((1 / Real.sqrt n : ℝ) : ℂ) * ω j rB.1 *
                  (bellBra p q 0 rB.2.2 * (γ L : ℂ) +
                    bellBra p q 1 rB.2.2 * (if x rB.1 then (-1 : ℂ) else 1) * (β L : ℂ)) := by
              dsimp only [amp]
              simp_rw [mul_assoc, ← Finset.mul_sum]
              congr 2
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              rw [Fin.sum_univ_two]
              simp only [Fin.isValue, zero_ne_one, false_and, ↓reduceIte, true_and,
                mul_assoc, ← Finset.mul_sum, hcorr_ξ]
              simp
            rw [← Finset.sum_mul, hcomb]
            have hq_cases : q = 0 ∨ q = 1 := by generalize q = z; fin_cases z <;> simp
            have hrB_cases : rB.2.2 = 0 ∨ rB.2.2 = 1 := by
              generalize rB.2.2 = z; fin_cases z <;> simp
            dsimp only [ψBob]
            simp only [hrB1, ↓reduceIte]
            rcases hq_cases with hq | hq <;> rcases hrB_cases with hrB2 | hrB2 <;>
              (simp [bellBra, hq, hrB2]; try split_ifs) <;> ring
          · simp [hrB1, ψBob]
        · simp only [hrA, ↓reduceIte, aliceKraus, hlt, ↓reduceDIte, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero]
      -- Partial trace over Alice gives `(1 / (8 n)) • pureState (ψBob L j p q x)`!
      have hpt :
          partialTraceLeft (pureState (applyLocalOp (aliceKraus x m₁ m₂) (bobKraus L m₁) Ψ)) =
          ((1 / (8 * (n : ℝ)) : ℝ) : ℂ) • pureState (ψBob L j p q x) := by
        ext r₁ r₂
        simp only [partialTraceLeft_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul, hstate]
        rw [Finset.sum_eq_single ((⟨0, by omega⟩, 0, 0) : H) (fun a _ ha ↦ by simp [ha]) (by simp)]
        simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq8 : ((1 / (2 * Real.sqrt (2 * n)) : ℝ) : ℂ) *
            ((1 / (2 * Real.sqrt (2 * n)) : ℝ) : ℂ) = ((1 / (8 * (n : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          have h : (2 * Real.sqrt (2 * n)) * (2 * Real.sqrt (2 * n)) = 8 * (n : ℝ) := by
            calc (2 * Real.sqrt (2 * n)) * (2 * Real.sqrt (2 * n))
              _ = 4 * (Real.sqrt (2 * n) * Real.sqrt (2 * n)) := by ring
              _ = 4 * (2 * n) := by rw [Real.mul_self_sqrt (by positivity)]
              _ = 8 * n := by ring
          rw [one_div_mul_one_div, h]
        rw [← hsq8]; ring
      rw [hpt]
      dsimp only [POVM.densityProb]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h1 := hfinalMeas L m₁ m₂ hmem.1 hlt x hmem.2
      dsimp only [POVM.densityProb] at h1
      rw [h1, mul_one]
    · simp only [hlt, ↓reduceIte]
      have h0 : applyLocalOp (aliceKraus x m₁ m₂) (bobKraus L m₁) Ψ = 0 := by
        ext r; simp [applyLocalOp, aliceKraus, hlt]
      rw [h0]
      have hp0 : pureState (0 : EuclideanSpace ℂ (H × H)) = 0 := by
        ext a b; simp [pureState_apply]
      have hpt0 : partialTraceLeft (0 : Matrix (H × H) (H × H) ℂ) = 0 := by
        ext a b; simp [partialTraceLeft_apply]
      simp [hp0, hpt0, POVM.densityProb]
  simp_rw [hbranch]
  have hcard_lt :
      (Finset.univ.filter fun m₂ : Fin (2 ^ (ℓ + 2)) ↦ m₂.val < 4 * n).card = 4 * n := by
    have hbij : (Finset.univ.filter fun m₂ : Fin (2 ^ (ℓ + 2)) ↦ m₂.val < 4 * n).card =
        (Finset.range (4 * n)).card :=
      Finset.card_bij (fun m₂ _ ↦ m₂.val)
        (fun m₂ hm₂ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm₂).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) h4n_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  simp only [Finset.sum_ite, Finset.sum_const, hcard_lt, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero, add_zero]
  push_cast
  field_simp [hn_pos.ne']
  ring

end EntanglementAssisted

end Papers.arxiv_1812_09290

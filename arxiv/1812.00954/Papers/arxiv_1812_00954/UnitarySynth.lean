module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_1812_00954.StatePrep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Unitary and Isometry Synthesis via Kliuchnikov–Householder Reflections

This module formalizes arbitrary `K`-column isometry and `N × N` unitary synthesis from Low,
Kliuchnikov, and Schaeffer (`arXiv:1812.00954`, `main.tex:338-350`, Table 1 row 4).

Given orthonormal target columns `{|u_k⟩ | k ∈ Fin K}` in `Qubits n` (`K ≤ 2^n`), Kliuchnikov's
reflection decomposition realizes `W = |0⟩⟨1| ⊗ U + |1⟩⟨0| ⊗ U†` as the product of `K` Householder
reflections `I - 2 |w_k⟩⟨w_k|` about the orthonormal `(n + 1)`-qubit states
`|w_k⟩ = (|1⟩|k⟩ - |0⟩|u_k⟩) / √2`. Each reflection is implemented in the phase-gradient catalyst
subspace as `P_k · R_0 · P_k†`, where `P_k` is `statePrepCatalyst` for `|w_k⟩` and `R_0` is the
exact `(n + 1)`-qubit reflection about `|0^{n+1}⟩` using `8n` T-gates via a Barenco–Margolus
AND-ladder. Sandwiching all `K` reflections between a single Fourier catalyst preparation `F` and
uncomputation `F†` achieves T-count `O(K (N / λ + λ log²(N / δ)))` using `O(log(N / δ))` clean
ancillas and `O(λ log(N / δ))` dirty ancillas, restoring all clean and dirty qubits identically.

## Main definitions

* `householderReflect`: exact Householder reflection `v ↦ v - 2 ⟨w | v⟩ w` on `Qubits m`.
* `ctrlEmbed`: embeds an `n`-qubit state into `Qubits (n + 1)` conditioned on control bit `0`/`1`.
* `kliuchnikovState`: the `(n + 1)`-qubit unit state `|w_k⟩ = (|1⟩|k⟩ - |0⟩|u_k⟩) / √2`.
* `reflectZeroCircuit`: exact `8(m - 1)`-T circuit implementing `I - 2 |0^m⟩⟨0^m|` on system wires.

## Main results

* `kliuchnikov_reflection_product`: `(∏_{k=0}^{K-1} (I - 2 |w_k⟩⟨w_k|)) |1, j⟩ = |0, u_j⟩`.
* `isometrySynth`: arbitrary `K`-column isometry synthesis (`main.tex:338-350`, Table 1 row 4)
  with `O(K (N / λ + λ log²(N / δ)))` T-gates on arbitrary entangled dirty states.
* `unitarySynth`: full `N × N` unitary synthesis corollary (`K = 2^n`).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Householder reflections and Kliuchnikov's isometry decomposition -/

/-- Householder reflection `v ↦ v - 2 ⟨w | v⟩ w` about a vector `w : Qubits m`. -/
@[expose] noncomputable def householderReflect {m : ℕ} (w : Qubits m) :
    Qubits m →ₗ[ℂ] Qubits m where
  toFun v := v - (2 * inner ℂ w v) • w
  map_add' u v := by rw [inner_add_right]; module
  map_smul' c v := by rw [inner_smul_right, RingHom.id_apply]; module

theorem householderReflect_norm_eq {m : ℕ} {w : Qubits m} (hw : ‖w‖ = 1) (v : Qubits m) :
    ‖householderReflect w v‖ = ‖v‖ := by
  have hsq : ‖householderReflect w v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [householderReflect, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_sub_sq (𝕜 := ℂ)]
    have hin : inner ℂ v ((2 * inner ℂ w v) • w) =
        ((2 * ‖inner ℂ w v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, mul_assoc, ← inner_conj_symm v w, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hre : RCLike.re (inner ℂ v ((2 * inner ℂ w v) • w)) = 2 * ‖inner ℂ w v‖ ^ 2 := by
      rw [hin]; simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hnsq : ‖(2 * inner ℂ w v) • w‖ ^ 2 = 4 * ‖inner ℂ w v‖ ^ 2 := by
      rw [norm_smul, hw, mul_one, norm_mul, mul_pow]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]; ring
    rw [hre, hnsq]; ring
  nlinarith [norm_nonneg (householderReflect w v), norm_nonneg v]

theorem householderReflect_conj_unitary {m : ℕ} (U : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (w₀ v : Qubits m) :
    U (householderReflect w₀ (U.symm v)) = householderReflect (U w₀) v := by
  simp only [householderReflect, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul]
  have h : inner ℂ w₀ (U.symm v) = inner ℂ (U w₀) v := by
    rw [← U.inner_map_map w₀ (U.symm v), U.apply_symm_apply]
  rw [h, U.apply_symm_apply]

theorem householderReflect_sub_norm_le {m : ℕ} {w₁ w₂ : Qubits m}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (v : Qubits m) :
    ‖householderReflect w₁ v - householderReflect w₂ v‖ ≤ 4 * ‖w₁ - w₂‖ * ‖v‖ := by
  have hsub : householderReflect w₁ v - householderReflect w₂ v =
      -(2 : ℂ) • (inner ℂ (w₁ - w₂) v • w₁ + inner ℂ w₂ v • (w₁ - w₂)) := by
    simp only [householderReflect, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left]
    module
  rw [hsub, norm_smul]
  have h2 : ‖-(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have h1 : ‖inner ℂ (w₁ - w₂) v • w₁‖ ≤ ‖w₁ - w₂‖ * ‖v‖ := by
    rw [norm_smul, hw₁, mul_one]; exact norm_inner_le_norm _ _
  have h3 : ‖inner ℂ w₂ v • (w₁ - w₂)‖ ≤ ‖w₁ - w₂‖ * ‖v‖ := by
    rw [norm_smul]
    calc ‖inner ℂ w₂ v‖ * ‖w₁ - w₂‖
        ≤ (‖w₂‖ * ‖v‖) * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖w₁ - w₂‖ * ‖v‖ := by rw [hw₂, one_mul, mul_comm]
  have hadd := le_trans (norm_add_le _ _) (add_le_add h1 h3)
  linarith

/-- Embeds an `n`-qubit state `ψ` into `Qubits (n + 1)` with leading control bit `bit`, i.e.,
`|bit⟩ ⊗ |ψ⟩`. -/
@[expose] noncomputable def ctrlEmbed {n : ℕ} (bit : Bool) (ψ : Qubits n) : Qubits (n + 1) :=
  WithLp.toLp 2 fun x ↦ if x 0 = bit then ψ.ofLp (fun j ↦ x j.succ) else 0

theorem inner_ctrlEmbed_same {n : ℕ} (bit : Bool) (ψ₁ ψ₂ : Qubits n) :
    inner ℂ (ctrlEmbed bit ψ₁) (ctrlEmbed bit ψ₂) = inner ℂ ψ₁ ψ₂ := by
  simp only [PiLp.inner_apply, ctrlEmbed, RCLike.inner_apply]
  set S : Finset (Fin (n + 1) → Bool) := Finset.univ.filter fun x ↦ x 0 = bit
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun x _ j ↦ x j.succ) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      funext i
      refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
      exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    · intro y _
      refine ⟨Fin.cons bit y, by simp [S], ?_⟩
      funext j; simp
    · intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      simp [h0]
  · intro x _ hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx]

theorem inner_ctrlEmbed_diff {n : ℕ} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (ψ₁ ψ₂ : Qubits n) :
    inner ℂ (ctrlEmbed b₁ ψ₁) (ctrlEmbed b₂ ψ₂) = 0 := by
  simp only [PiLp.inner_apply, ctrlEmbed, RCLike.inner_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h1 : x 0 = b₁
  · simp [h1, hb]
  · simp [h1]

theorem norm_ctrlEmbed {n : ℕ} (bit : Bool) (ψ : Qubits n) :
    ‖ctrlEmbed bit ψ‖ = ‖ψ‖ := by
  have hsq : ‖ctrlEmbed bit ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 := inner_ctrlEmbed_same bit ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (ctrlEmbed bit ψ), norm_nonneg ψ]

theorem inner_ket_eq {m : ℕ} (a b : Fin m → Bool) :
    inner ℂ (ket a) (ket b) = if a = b then (1 : ℂ) else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ket_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst h; simp
    · simp [h]
  · intro x _ hxa
    simp [hxa]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Kliuchnikov reflection vector `|w_k⟩ = (|1⟩|k⟩ - |0⟩|u_k⟩) / √2` (`main.tex:347`). -/
@[expose] noncomputable def kliuchnikovState {n K : ℕ} (u : Fin K → Qubits n) (k : Fin K) :
    Qubits (n + 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (ctrlEmbed true (ket (spNatToBits n k.1)) - ctrlEmbed false (u k))

theorem norm_kliuchnikovState {n K : ℕ} {u : Fin K → Qubits n} {k : Fin K} (hu : ‖u k‖ = 1) :
    ‖kliuchnikovState u k‖ = 1 := by
  have hsq : ‖kliuchnikovState u k‖ ^ 2 = 1 := by
    simp only [kliuchnikovState]
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num)]
    rw [norm_sub_sq (𝕜 := ℂ), norm_ctrlEmbed, norm_ctrlEmbed, norm_ket, hu,
      inner_ctrlEmbed_diff (by decide)]
    norm_num
  nlinarith [norm_nonneg (kliuchnikovState u k)]

/-- **Exact Kliuchnikov reflection product (`main.tex:346-347`)**: for any `K ≤ 2^n` and orthonormal
columns `u : Fin K → Qubits n`, the product of `K` Householder reflections about `|w_k⟩` maps
`|1⟩|j⟩` to `|0⟩|u_j⟩` for every `j : Fin K`. -/
theorem kliuchnikov_reflection_product {n K : ℕ} (hK : K ≤ 2 ^ n) (u : Fin K → Qubits n)
    (hu : ∀ j k : Fin K, inner ℂ (u j) (u k) = if j = k then 1 else 0) (j : Fin K) :
    (List.finRange K).foldl (fun v k ↦ householderReflect (kliuchnikovState u k) v)
        (ctrlEmbed true (ket (spNatToBits n j.1))) =
      ctrlEmbed false (u j) := by
  have hket_in : ∀ a b : Fin K,
      inner ℂ (ket (spNatToBits n a.1)) (ket (spNatToBits n b.1)) = if a = b then 1 else 0 := by
    intro a b
    rw [inner_ket_eq]
    have hiff : spNatToBits n a.1 = spNatToBits n b.1 ↔ a = b := by
      constructor
      · intro h
        have ha : a.1 < 2 ^ n := lt_of_lt_of_le a.2 hK
        have hb : b.1 < 2 ^ n := lt_of_lt_of_le b.2 hK
        have := congrArg bitsToNat h
        rw [bitsToNat_spNatToBits ha, bitsToNat_spNatToBits hb] at this
        exact Fin.ext this
      · rintro rfl; rfl
    rw [if_congr hiff rfl rfl]
  have hinv2 : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = (2 : ℂ) * ((((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
          rw [mul_assoc, Complex.ofReal_mul]
      _ = (2 : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [h1]
      _ = 1 := by push_cast; norm_num
  have hin1 : ∀ k : Fin K,
      inner ℂ (kliuchnikovState u k) (ctrlEmbed true (ket (spNatToBits n j.1))) =
        if k = j then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := fun k ↦ by
    simp only [kliuchnikovState, inner_smul_left, inner_sub_left, inner_ctrlEmbed_same,
      inner_ctrlEmbed_diff (by decide : false ≠ true), sub_zero, hket_in, Complex.conj_ofReal]
    split_ifs <;> simp
  have hin0 : ∀ k : Fin K,
      inner ℂ (kliuchnikovState u k) (ctrlEmbed false (u j)) =
        if k = j then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := fun k ↦ by
    simp only [kliuchnikovState, inner_smul_left, inner_sub_left, inner_ctrlEmbed_same,
      inner_ctrlEmbed_diff (by decide : true ≠ false), zero_sub, hu, Complex.conj_ofReal]
    split_ifs <;> simp
  have hstep_ne1 : ∀ k : Fin K, k ≠ j →
      householderReflect (kliuchnikovState u k) (ctrlEmbed true (ket (spNatToBits n j.1))) =
        ctrlEmbed true (ket (spNatToBits n j.1)) := fun k hne ↦ by
    simp [householderReflect, hin1, hne]
  have hstep_ne0 : ∀ k : Fin K, k ≠ j →
      householderReflect (kliuchnikovState u k) (ctrlEmbed false (u j)) =
        ctrlEmbed false (u j) := fun k hne ↦ by
    simp [householderReflect, hin0, hne]
  have hstep_eq :
      householderReflect (kliuchnikovState u j) (ctrlEmbed true (ket (spNatToBits n j.1))) =
        ctrlEmbed false (u j) := by
    rw [householderReflect, LinearMap.coe_mk, AddHom.coe_mk, hin1 j]
    simp only [↓reduceIte, kliuchnikovState, smul_smul]
    rw [hinv2, one_smul]; abel
  have hpref : ∀ (m : ℕ) (hm : m ≤ K),
      ((List.finRange m).map fun i ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin K)).foldl
          (fun v k ↦ householderReflect (kliuchnikovState u k) v)
          (ctrlEmbed true (ket (spNatToBits n j.1))) =
        if j.1 < m then ctrlEmbed false (u j) else ctrlEmbed true (ket (spNatToBits n j.1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.finRange_succ_last, List.map_append, List.foldl_append, List.map_singleton,
        List.foldl_cons, List.foldl_nil]
      have hmap_eq : ((List.finRange m).map Fin.castSucc).map
            (fun i : Fin (m + 1) ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin K)) =
          (List.finRange m).map fun i : Fin m ↦
            (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ : Fin K) := by
        rw [List.map_map]; rfl
      rw [hmap_eq, ih (Nat.le_of_succ_le hm)]
      by_cases hlt : j.1 < m
      · have hlt' : j.1 < m + 1 := Nat.lt_succ_of_lt hlt
        have hne : (⟨m, hm⟩ : Fin K) ≠ j := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [hlt, hlt', ↓reduceIte, Fin.val_last]
        exact hstep_ne0 ⟨m, hm⟩ hne
      · by_cases heq : j.1 = m
        · have hlt' : j.1 < m + 1 := by omega
          have hfin : (⟨m, hm⟩ : Fin K) = j := Fin.ext heq.symm
          simp only [hlt, hlt', ↓reduceIte, Fin.val_last, hfin]
          exact hstep_eq
        · have hlt' : ¬(j.1 < m + 1) := by omega
          have hne : (⟨m, hm⟩ : Fin K) ≠ j := fun h ↦ heq (congrArg Fin.val h).symm
          simp only [hlt, hlt', ↓reduceIte, Fin.val_last]
          exact hstep_ne1 ⟨m, hm⟩ hne
  have hfull := hpref K le_rfl
  have hmap_id : (List.finRange K).map (fun i : Fin K ↦ (⟨i.1, i.2⟩ : Fin K)) =
      List.finRange K := by simp
  rw [hmap_id] at hfull
  simpa [j.2] using hfull

/-! ### Exact `8(m - 1)`-T reflection circuit `I - 2 |0^m⟩⟨0^m|` on system wires -/

/-- Three-wire embedding `(a, b, c) : Fin 3 ↪ Fin M`. -/
private def mkEmb3 {M : ℕ} (a b c : Fin M) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin M :=
  ⟨fun i ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c,
   by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem margolusToffoliAt_eval_ket_clean {M : ℕ} (a b c : Fin M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin M → Bool) (hc : x c = false) :
    (margolusToffoliCircuit.mapWires (mkEmb3 a b c hab hac hbc)).eval (ket x) =
      ket (Function.update x c (x a && x b)) := by
  set e := mkEmb3 a b c hab hac hbc
  have hph : ∀ y : Fin 3 → Bool,
      margolusToffoliCircuit.eval (ket y) =
        (if y 0 = true && y 1 = false && y 2 = true then (-1 : ℂ) else 1) •
          ket (Function.update y 2 (y 2 ^^ (y 0 && y 1))) :=
    margolusToffoliCircuit_eval_ket
  rw [LayeredCircuit.eval_mapWires_ket_of_phased hph]
  have he0 : e 0 = a := rfl
  have he1 : e 1 = b := rfl
  have he2 : e 2 = c := rfl
  simp only [Function.comp_apply, he0, he1, he2, hc, Bool.false_eq_true, decide_false,
    Bool.and_false, ↓reduceIte, one_smul, Bool.false_xor]
  congr 1
  funext q
  by_cases hqc : q = c
  · rw [hqc, Function.update_self]
    have h2 := congrFun (glue_comp e (Function.update (x ∘ e) 2 (x a && x b)) x) 2
    simpa [he2] using h2
  · rw [Function.update_of_ne hqc]
    by_cases hqa : q = a
    · rw [hqa]
      have h0 := congrFun (glue_comp e (Function.update (x ∘ e) 2 (x a && x b)) x) 0
      simpa [he0] using h0
    · by_cases hqb : q = b
      · rw [hqb]
        have h1 := congrFun (glue_comp e (Function.update (x ∘ e) 2 (x a && x b)) x) 1
        simpa [he1] using h1
      · refine agreeOff_glue e _ x q fun i hi ↦ ?_
        fin_cases i
        · exact hqa hi.symm
        · exact hqb hi.symm
        · exact hqc hi.symm

/-- Barenco–Margolus AND-ladder computing `x(sys 0) ∧ ... ∧ x(sys (r + 1))` into
`spSelAncWire r` using `4 * (r + 1)` T-gates. -/
private def spAndLadder {m b lMax : ℕ} :
    ∀ r : ℕ, r + 1 < m → LayeredCircuit (spTotalQubits m b lMax)
  | 0, hr =>
    let a := spSysWire (n := m) (b := b) (lMax := lMax) ⟨0, by omega⟩
    let c := spSysWire (n := m) (b := b) (lMax := lMax) ⟨1, hr⟩
    let t := spSelAncWire (n := m) (b := b) (lMax := lMax) ⟨0, by omega⟩
    margolusToffoliCircuit.mapWires (mkEmb3 a c t
      (by intro h; have := congrArg Fin.val h; simp [a, c, spSysWire_val] at this)
      (by intro h; have := congrArg Fin.val h
          simp [a, t, spSysWire_val, spSelAncWire_val] at this; omega)
      (by intro h; have := congrArg Fin.val h
          simp [c, t, spSysWire_val, spSelAncWire_val] at this; omega))
  | r + 1, hr =>
    let prev := spAndLadder r (by omega)
    let a := spSelAncWire (n := m) (b := b) (lMax := lMax) ⟨r, by omega⟩
    let c := spSysWire (n := m) (b := b) (lMax := lMax) ⟨r + 2, hr⟩
    let t := spSelAncWire (n := m) (b := b) (lMax := lMax) ⟨r + 1, by omega⟩
    prev.append (margolusToffoliCircuit.mapWires (mkEmb3 a c t
      (by intro h; have := congrArg Fin.val h
          simp [a, c, spSysWire_val, spSelAncWire_val] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [a, t, spSelAncWire_val] at this)
      (by intro h; have := congrArg Fin.val h
          simp [c, t, spSysWire_val, spSelAncWire_val] at this; omega)))

private theorem spAndLadder_tCount {m b lMax : ℕ} :
    ∀ (r : ℕ) (hr : r + 1 < m), (spAndLadder (m := m) (b := b) (lMax := lMax) r hr).tCount =
      4 * (r + 1)
  | 0, hr => by
    simp [spAndLadder, LayeredCircuit.tCount_mapWires, margolusToffoliCircuit_tCount]
  | r + 1, hr => by
    simp only [spAndLadder, LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      margolusToffoliCircuit_tCount,
      spAndLadder_tCount (m := m) (b := b) (lMax := lMax) r (by omega)]
    ring

private theorem spSelAncWire_inj {m b lMax : ℕ} {j₁ j₂ : Fin m}
    (h : spSelAncWire (b := b) (lMax := lMax) j₁ = spSelAncWire j₂) : j₁ = j₂ :=
  Fin.ext (by have := congrArg Fin.val h; simp [spSelAncWire_val] at this; omega)

private noncomputable def spAndLadderState {m b lMax : ℕ} (r : ℕ)
    (x : Fin (spTotalQubits m b lMax) → Bool) :
    Fin (spTotalQubits m b lMax) → Bool :=
  fun q ↦
    if h : ∃ j : Fin m, j.1 ≤ r ∧ spSelAncWire j = q then
      decide (∀ t : Fin m, t.1 ≤ h.choose.1 + 1 → x (spSysWire t) = true)
    else x q

private theorem spAndLadder_eval_ket {m b lMax : ℕ} :
    ∀ (r : ℕ) (hr : r + 1 < m) (x : Fin (spTotalQubits m b lMax) → Bool),
      (∀ j : Fin m, x (spSelAncWire j) = false) →
      (spAndLadder (m := m) (b := b) (lMax := lMax) r hr).eval (ket x) =
        ket (spAndLadderState r x)
  | 0, hr, x, hanc => by
    simp only [spAndLadder]
    rw [margolusToffoliAt_eval_ket_clean _ _ _ _ _ _ x (hanc ⟨0, by omega⟩)]
    congr 1; funext q
    by_cases hq : q = spSelAncWire ⟨0, by omega⟩
    · subst hq
      rw [Function.update_self]
      have hex : ∃ j : Fin m, j.1 ≤ 0 ∧
          spSelAncWire (b := b) (lMax := lMax) j = spSelAncWire ⟨0, by omega⟩ :=
        ⟨⟨0, by omega⟩, le_rfl, rfl⟩
      have hch : hex.choose = ⟨0, by omega⟩ := spSelAncWire_inj hex.choose_spec.2
      simp only [spAndLadderState, hex, ↓reduceDIte, hch]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h0, h1⟩ t ht
        rcases (show t.1 = 0 ∨ t.1 = 1 by omega) with h | h
        · have : t = ⟨0, by omega⟩ := Fin.ext h; rwa [this]
        · have : t = ⟨1, hr⟩ := Fin.ext h; rwa [this]
      · intro h
        exact ⟨h ⟨0, by omega⟩ (by dsimp only; omega), h ⟨1, hr⟩ (by dsimp only; omega)⟩
    · rw [Function.update_of_ne hq]
      have hn : ¬∃ j : Fin m, j.1 ≤ 0 ∧ spSelAncWire (b := b) (lMax := lMax) j = q := by
        rintro ⟨j, hj0, rfl⟩
        exact hq (congrArg spSelAncWire (Fin.ext (by dsimp only; omega)))
      simp only [spAndLadderState, hn, ↓reduceDIte]
  | r + 1, hr, x, hanc => by
    simp only [spAndLadder, LayeredCircuit.eval_append]
    rw [spAndLadder_eval_ket r (by omega) x hanc]
    have htr_false : spAndLadderState r x (spSelAncWire ⟨r + 1, by omega⟩) = false := by
      have hn : ¬∃ j : Fin m, j.1 ≤ r ∧
          spSelAncWire (b := b) (lMax := lMax) j = spSelAncWire ⟨r + 1, by omega⟩ := by
        rintro ⟨j, hjr, heq⟩
        have hjeq := congrArg Fin.val (spSelAncWire_inj heq); dsimp only at hjeq; omega
      simp only [spAndLadderState, hn, ↓reduceDIte, hanc]
    rw [margolusToffoliAt_eval_ket_clean _ _ _ _ _ _ _ htr_false]
    congr 1; funext q
    by_cases hq : q = spSelAncWire ⟨r + 1, by omega⟩
    · subst hq
      rw [Function.update_self]
      have hex_prev : ∃ j : Fin m, j.1 ≤ r ∧
          spSelAncWire (b := b) (lMax := lMax) j = spSelAncWire ⟨r, by omega⟩ :=
        ⟨⟨r, by omega⟩, le_rfl, rfl⟩
      have hch_prev : hex_prev.choose = ⟨r, by omega⟩ := spSelAncWire_inj hex_prev.choose_spec.2
      have hn_sys : ¬∃ j : Fin m, j.1 ≤ r ∧
          spSelAncWire (b := b) (lMax := lMax) j = spSysWire ⟨r + 2, hr⟩ := by
        rintro ⟨j, _, heq⟩
        have := congrArg Fin.val heq; simp [spSelAncWire_val, spSysWire_val] at this; omega
      have hex_new : ∃ j : Fin m, j.1 ≤ r + 1 ∧
          spSelAncWire (b := b) (lMax := lMax) j = spSelAncWire ⟨r + 1, by omega⟩ :=
        ⟨⟨r + 1, by omega⟩, le_rfl, rfl⟩
      have hch_new : hex_new.choose = ⟨r + 1, by omega⟩ := spSelAncWire_inj hex_new.choose_spec.2
      simp only [spAndLadderState, hex_prev, hn_sys, hex_new, ↓reduceDIte, hch_prev, hch_new]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ t ht
        by_cases ht' : t.1 ≤ r + 1
        · exact h1 t ht'
        · have : t = ⟨r + 2, hr⟩ := Fin.ext (by dsimp only at ht ⊢; omega)
          rwa [this]
      · intro h
        exact ⟨fun t ht ↦ h t (by omega),
          h ⟨r + 2, hr⟩ (by dsimp only; omega)⟩
    · rw [Function.update_of_ne hq]
      by_cases hprev : ∃ j : Fin m, j.1 ≤ r ∧ spSelAncWire (b := b) (lMax := lMax) j = q
      · have hnew : ∃ j : Fin m, j.1 ≤ r + 1 ∧ spSelAncWire (b := b) (lMax := lMax) j = q :=
          ⟨hprev.choose, Nat.le_succ_of_le hprev.choose_spec.1, hprev.choose_spec.2⟩
        have hch : hnew.choose = hprev.choose :=
          spSelAncWire_inj (hnew.choose_spec.2.trans hprev.choose_spec.2.symm)
        simp only [spAndLadderState, hprev, hnew, ↓reduceDIte, hch]
      · have hn_new : ¬∃ j : Fin m, j.1 ≤ r + 1 ∧
            spSelAncWire (b := b) (lMax := lMax) j = q := by
          rintro ⟨j, hj, rfl⟩
          by_cases hjr : j.1 ≤ r
          · exact hprev ⟨j, hjr, rfl⟩
          · exact hq (congrArg spSelAncWire (Fin.ext (by dsimp only; omega)))
        simp only [spAndLadderState, hprev, hn_new, ↓reduceDIte]

/-- Exact circuit flipping all `m` system wires (`X` on `spSysWire 0 .. m - 1`, 0 T-gates). -/
private def spFlipSysCircuit {m b lMax : ℕ} : LayeredCircuit (spTotalQubits m b lMax) :=
  LayeredCircuit.appendList ((List.finRange m).map fun j ↦
    LayeredCircuit.single (CliffordTGate.x (spSysWire j)))

private theorem spFlipSysCircuit_tCount {m b lMax : ℕ} :
    (spFlipSysCircuit (m := m) (b := b) (lMax := lMax)).tCount = 0 := by
  simp [spFlipSysCircuit, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def,
    LayeredCircuit.tCount_single]

private theorem spFlipSysCircuit_eval_ket {m b lMax : ℕ}
    (x : Fin (spTotalQubits m b lMax) → Bool) :
    (spFlipSysCircuit (m := m) (b := b) (lMax := lMax)).eval (ket x) =
      ket (fun q ↦ if q.1 < m then !(x q) else x q) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ m),
      (LayeredCircuit.appendList ((List.finRange k).map fun j ↦
        LayeredCircuit.single (CliffordTGate.x
          (spSysWire (n := m) (b := b) (lMax := lMax) ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)))).eval
          (ket x) =
        ket (fun q ↦ if q.1 < k then !(x q) else x q) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.map_append, LayeredCircuit.eval_appendList,
        List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmap : ((List.finRange k).map Fin.castSucc).map (fun j : Fin (k + 1) ↦
          LayeredCircuit.single (CliffordTGate.x
            (spSysWire (n := m) (b := b) (lMax := lMax) ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩))) =
          (List.finRange k).map fun j : Fin k ↦
            LayeredCircuit.single (CliffordTGate.x
              (spSysWire (n := m) (b := b) (lMax := lMax)
                ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩)) := by
        rw [List.map_map]; rfl
      rw [hmap, ← LayeredCircuit.eval_appendList, ih (Nat.le_of_succ_le hk),
        LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
      congr 1; funext q
      simp only [Fin.val_last]
      by_cases hqk : q = spSysWire ⟨k, hk⟩
      · subst hqk; simp [spSysWire_val]
      · rw [Function.update_of_ne hqk]
        have hne : q.1 ≠ k := fun h ↦ hqk (Fin.ext (by simp [spSysWire_val, h]))
        by_cases hlt : q.1 < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · simp [hlt, show ¬(q.1 < k + 1) by omega]
  simpa [spFlipSysCircuit] using hpref m le_rfl

/-- Exact `(m)`-qubit reflection circuit `I - 2 |0^m⟩⟨0^m|` on the system wires `spSysWire`,
using `8 * (m - 1)` T-gates (`0` if `m = 1`). -/
def reflectZeroCircuit {m b lMax : ℕ} (hm : 1 ≤ m) :
    LayeredCircuit (spTotalQubits m b lMax) :=
  if h2 : 2 ≤ m then
    let lad := spAndLadder (m := m) (b := b) (lMax := lMax) (m - 2) (by omega)
    let zGate := LayeredCircuit.single (CliffordTGate.z (spSelAncWire ⟨m - 2, by omega⟩))
    LayeredCircuit.appendList [spFlipSysCircuit, lad, zGate, lad.dagger, spFlipSysCircuit]
  else
    let zGate := LayeredCircuit.single (CliffordTGate.z (spSysWire ⟨0, hm⟩))
    LayeredCircuit.appendList [spFlipSysCircuit, zGate, spFlipSysCircuit]

theorem reflectZeroCircuit_tCount_le {m b lMax : ℕ} (hm : 1 ≤ m) :
    (reflectZeroCircuit (m := m) (b := b) (lMax := lMax) hm).tCount ≤ 8 * (m - 1) := by
  unfold reflectZeroCircuit
  split_ifs with h2
  · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, spFlipSysCircuit_tCount, LayeredCircuit.tCount_dagger,
      LayeredCircuit.tCount_single, CliffordTGate.isT_z, Bool.false_eq_true, ↓reduceIte,
      spAndLadder_tCount]
    omega
  · simp [spFlipSysCircuit_tCount, LayeredCircuit.tCount_single]

theorem reflectZeroCircuit_eval_ket {m b lMax : ℕ} (hm : 1 ≤ m)
    (x : Fin (spTotalQubits m b lMax) → Bool)
    (hanc : ∀ j : Fin m, x (spSelAncWire j) = false) :
    (reflectZeroCircuit (m := m) (b := b) (lMax := lMax) hm).eval (ket x) =
      (if ∀ j : Fin m, x (spSysWire j) = false then (-1 : ℂ) else 1) • ket x := by
  have hflip_anc : ∀ j : Fin m,
      (fun q : Fin (spTotalQubits m b lMax) ↦ if q.1 < m then !(x q) else x q)
        (spSelAncWire j) = false := fun j ↦ by
    have hn : ¬((spSelAncWire (n := m) (b := b) (lMax := lMax) j).1 < m) := by
      simp [spSelAncWire_val]; omega
    simp [hn, hanc j]
  have hflip_invol : (fun q : Fin (spTotalQubits m b lMax) ↦
      if q.1 < m then !(if q.1 < m then !(x q) else x q)
      else (if q.1 < m then !(x q) else x q)) = x := by
    funext q; split_ifs <;> simp
  by_cases h2 : 2 ≤ m
  · simp only [reflectZeroCircuit, h2, ↓reduceDIte, LayeredCircuit.eval_appendList,
      List.foldl_cons, List.foldl_nil]
    rw [spFlipSysCircuit_eval_ket, spAndLadder_eval_ket (m - 2) (by omega) _ hflip_anc,
      LayeredCircuit.eval_single, CliffordTGate.eval_z_ket]
    have hbit : spAndLadderState (m - 2) (fun q ↦ if q.1 < m then !(x q) else x q)
        (spSelAncWire ⟨m - 2, by omega⟩) = true ↔ ∀ j : Fin m, x (spSysWire j) = false := by
      have hex : ∃ j : Fin m, j.1 ≤ m - 2 ∧
          spSelAncWire (b := b) (lMax := lMax) j = spSelAncWire ⟨m - 2, by omega⟩ :=
        ⟨⟨m - 2, by omega⟩, le_rfl, rfl⟩
      have hch : hex.choose = ⟨m - 2, by omega⟩ := spSelAncWire_inj hex.choose_spec.2
      simp only [spAndLadderState, hex, ↓reduceDIte, hch, decide_eq_true_eq]
      constructor
      · intro h j
        have hj := h j (by omega)
        simp only [spSysWire_val, j.2, ↓reduceIte, Bool.not_eq_true'] at hj
        exact hj
      · intro h j _
        simp only [spSysWire_val, j.2, ↓reduceIte, Bool.not_eq_true']
        exact h j
    rw [if_congr hbit rfl rfl, map_smul, ← spAndLadder_eval_ket (m - 2) (by omega) _ hflip_anc,
      LayeredCircuit.eval_dagger_eval, map_smul, spFlipSysCircuit_eval_ket, hflip_invol]
  · have hm1 : m = 1 := by omega
    simp only [reflectZeroCircuit, h2, ↓reduceDIte, LayeredCircuit.eval_appendList,
      List.foldl_cons, List.foldl_nil]
    rw [spFlipSysCircuit_eval_ket, LayeredCircuit.eval_single, CliffordTGate.eval_z_ket]
    have hbit : (if (spSysWire (n := m) (b := b) (lMax := lMax) ⟨0, hm⟩).1 < m then
        !(x (spSysWire ⟨0, hm⟩)) else x (spSysWire ⟨0, hm⟩)) = true ↔
        ∀ j : Fin m, x (spSysWire j) = false := by
      have hm0 : 0 < m := by omega
      simp only [spSysWire_val, hm0, ↓reduceIte, Bool.not_eq_true']
      constructor
      · intro h0 j; have : j = ⟨0, hm⟩ := Fin.ext (by omega); rwa [this]
      · intro h; exact h ⟨0, hm⟩
    rw [if_congr hbit rfl rfl, map_smul, spFlipSysCircuit_eval_ket, hflip_invol]

theorem reflectZeroCircuit_eval_spEmbedFourier {m b lMax : ℕ} (hm : 1 ≤ m)
    (v : Qubits m) (φ : Qubits (b * 2 ^ lMax)) :
    (reflectZeroCircuit (m := m) (b := b) (lMax := lMax) hm).eval (spEmbedFourier v φ) =
      spEmbedFourier (householderReflect (ket (fun _ ↦ false)) v) φ := by
  have hf_act : ∀ (xs : Fin m → Bool) (xd : Fin (b * 2 ^ lMax) → Bool),
      (reflectZeroCircuit (m := m) (b := b) (lMax := lMax) hm).eval
        (fourierOnReg spGradWire (spBasisState xs xd)) =
      (if xs = fun _ ↦ false then (-1 : ℂ) else 1) •
        fourierOnReg spGradWire (spBasisState xs xd) := by
    intro xs xd
    simp only [fourierOnReg_eq_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul]
    set z : Fin (spTotalQubits m b lMax) → Bool :=
      fun q ↦ if h : ∃ j : Fin b, spGradWire j = q then y h.choose else spBasisState xs xd q
    have hanc : ∀ j : Fin m, z (spSelAncWire j) = false := fun j ↦ by
      have hn : ¬∃ i : Fin b, spGradWire (n := m) (lMax := lMax) i = spSelAncWire j := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        simp [spGradWire_val, spSelAncWire_val] at this; omega
      simp only [z, hn, ↓reduceDIte, spBasisState_apply]
      rw [dite_eq_right (by simp [spSelAncWire_val]; omega :
            ¬((spSelAncWire (n := m) (b := b) (lMax := lMax) j).1 < m)),
        dite_eq_right (by simp [spSelAncWire_val]; omega)]
    rw [reflectZeroCircuit_eval_ket hm z hanc, smul_comm]
    have hiff : (∀ j : Fin m, z (spSysWire j) = false) ↔ xs = fun _ ↦ false := by
      have hsys : ∀ j : Fin m, z (spSysWire j) = xs j := fun j ↦ by
        have hn : ¬∃ i : Fin b, spGradWire (n := m) (lMax := lMax) i = spSysWire j := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          simp [spGradWire_val, spSysWire_val] at this; omega
        simp only [z, hn, ↓reduceDIte, spBasisState_apply]
        rw [dite_eq_left (by simp [spSysWire_val] :
          (spSysWire (n := m) (b := b) (lMax := lMax) j).1 < m)]
        rfl
      simp_rw [hsys]
      exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩
    rw [if_congr hiff rfl rfl]
  rw [spEmbedFourier_eq_sum v φ, spEmbedFourier_eq_sum _ φ, map_sum]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun xd _ ↦ ?_
  rw [map_smul, hf_act, smul_smul]
  congr 1
  have hv_apply : (householderReflect (ket (fun _ ↦ false)) v).ofLp xs =
      (if xs = fun _ ↦ false then (-1 : ℂ) else 1) * v.ofLp xs := by
    simp only [householderReflect, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hin : inner ℂ (ket (fun _ : Fin m ↦ false)) v = v.ofLp (fun _ ↦ false) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, ket_apply]
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hin]
    split_ifs with h
    · subst h; ring
    · ring
  rw [hv_apply]; ring

/-! ### Headline isometry and unitary synthesis theorems (`main.tex:338-350`, Table 1 row 4) -/

/-- **Arbitrary `K`-column isometry synthesis (`main.tex:338-350`, Table 1 row 4)**:
for any `n`, `l ≤ n` (`λ = 2^l`), `K ≤ 2^n`, orthonormal columns `u : Fin K → Qubits n`, and
precision `δ > 0`, with `b = ⌈log₂⌈64(K + 1)(n + 2) / δ⌉⌉ + 1 = O(log(N / δ))`, there is a
Clifford+T circuit on `n + 1` system qubits, `3b + n + 2 = O(log(N / δ))` clean ancillas, and
`b * 2^l = O(λ log(N / δ))` dirty ancillas that approximates `|1, j⟩ ↦ |0, u_j⟩` to `L²` error
`≤ δ * ‖φ‖` for all `j : Fin K` and all entangled dirty states `φ`, restoring all clean and dirty
qubits identically, with T-count
`≤ 24b ⌈log₂⌈32b/δ⌉⌉ + 72b + K · (384 · 2^(n - l) + 64(n + 2)(b · 2^l + n + 2) + 8n)`
(`O(K (N / λ + λ log²(N / δ)))`). -/
theorem isometrySynth {n l K : ℕ} (hl : l ≤ n) (hK : K ≤ 2 ^ n)
    (u : Fin K → Qubits n)
    (hu : ∀ j k : Fin K, inner ℂ (u j) (u k) = if j = k then 1 else 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let b := Nat.clog 2 (Nat.ceil (64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ)) + 1
    ∃ C : LayeredCircuit (spTotalQubits (n + 1) b l),
      C.tCount ≤
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b +
        K * (384 * 2 ^ (n - l) + 64 * (n + 2) * (b * 2 ^ l + n + 2) + 8 * n) ∧
      ∀ (j : Fin K) (φ : Qubits (b * 2 ^ l)),
        ‖C.eval (spEmbedClean (ctrlEmbed true (ket (spNatToBits n j.1))) φ) -
          spEmbedClean (ctrlEmbed false (u j)) φ‖ ≤ δ * ‖φ‖ := by
  intro b
  have hb1 : 1 ≤ b := by omega
  have hberr : 4 * (K : ℝ) * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) ≤ δ / 2 := by
    have hpi : π ≤ 4 := Real.pi_le_four
    have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hceil : 64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ ≤
        (Nat.ceil (64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have hpow : (Nat.ceil (64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ) : ℝ) ≤
        (2 : ℝ) ^ (Nat.clog 2
          (Nat.ceil (64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ))) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h2b : 64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ ≤ (2 : ℝ) ^ b := by
      have hb' : (2 : ℝ) ^ (Nat.clog 2
          (Nat.ceil (64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ))) ≤ (2 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hmul : 64 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b * δ := by
      rwa [div_le_iff₀ hδ] at h2b
    have hK_le : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hKn : (0 : ℝ) ≤ (K : ℝ) * ((n + 2 : ℕ) : ℝ) := by positivity
    have hstep1 : 4 * (K : ℝ) * ((n + 2 : ℕ) : ℝ) * (2 * π) ≤
        32 * ((K + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ hpos]
    linarith
  have hu_norm : ∀ k : Fin K, ‖u k‖ = 1 := fun k ↦ by
    have h := hu k k
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
    have hsq : ‖u k‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      simpa using h)
    nlinarith [norm_nonneg (u k)]
  have hw_norm : ∀ k : Fin K, ‖kliuchnikovState u k‖ = 1 :=
    fun k ↦ norm_kliuchnikovState (hu_norm k)
  let ls : Fin (n + 2) → ℕ := fun w ↦ min w.1 l
  have hls_w : ∀ w : Fin (n + 1), ls w.castSucc ≤ w.1 := fun w ↦ Nat.min_le_left _ _
  have hls_n : ls (Fin.last (n + 1)) ≤ n + 1 := Nat.min_le_left _ _
  have hls_M : ∀ w : Fin (n + 2), ls w ≤ l := fun w ↦ Nat.min_le_right _ _
  let P (k : Fin K) : LayeredCircuit (spTotalQubits (n + 1) b l) :=
    statePrepCatalyst (b := b) (lMax := l) (kliuchnikovState u k) ls hls_w hls_n hls_M
  let R0 : LayeredCircuit (spTotalQubits (n + 1) b l) := reflectZeroCircuit (by omega)
  let R (k : Fin K) : LayeredCircuit (spTotalQubits (n + 1) b l) :=
    LayeredCircuit.appendList [(P k).dagger, R0, P k]
  let Rall : LayeredCircuit (spTotalQubits (n + 1) b l) :=
    LayeredCircuit.appendList ((List.finRange K).map R)
  obtain ⟨F, ph, hph, hFt, hFerr⟩ :=
    fourierState_approx_synthesis b hb1 (show 0 < δ / 4 by linarith)
  set Fe := F.mapWires (spFourierEmb (n := n + 1) (b := b) (lMax := l))
  refine ⟨LayeredCircuit.appendList [Fe, Rall, Fe.dagger], ?_, ?_⟩
  · -- T-count bound.
    have hdiv : 8 * (b : ℝ) / (δ / 4) = 32 * (b : ℝ) / δ := by ring
    rw [hdiv] at hFt
    have hP_tCount : ∀ k : Fin K,
        (P k).tCount ≤ 192 * 2 ^ (n - l) + 32 * (n + 2) * (b * 2 ^ l + n + 2) := by
      intro k
      have hPt := statePrepCatalyst_tCount_le (b := b) (lMax := l) (kliuchnikovState u k)
        ls hls_w hls_n hls_M
      have hgeom : ∑ w : Fin (n + 1), 2 ^ (w.1 - min w.1 l) ≤ 2 * 2 ^ (n + 1 - l) + (n + 1) := by
        have hterm : ∀ w : Fin (n + 1), 2 ^ (w.1 - min w.1 l) ≤
            (if w.1 < l then 1 else 2 ^ (w.1 - l)) := fun w ↦ by
          by_cases hwl : w.1 < l
          · simp [hwl, min_eq_left hwl.le]
          · simp [hwl, min_eq_right (le_of_not_gt hwl)]
        have hsum1 : ∑ w : Fin (n + 1), (if w.1 < l then (1 : ℕ) else 0) ≤ n + 1 := by
          calc ∑ w : Fin (n + 1), (if w.1 < l then (1 : ℕ) else 0)
              ≤ ∑ _ : Fin (n + 1), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = n + 1 := by simp
        have hsum2 : ∑ w : Fin (n + 1), (if l ≤ w.1 then 2 ^ (w.1 - l) else 0) ≤
            2 ^ (n + 1 - l) := by
          have haux : ∀ m : ℕ, ∑ i : Fin m, 2 ^ i.1 = 2 ^ m - 1 := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
              have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
              have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
              omega
          rw [← Finset.sum_filter]
          have hbij : ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) ↦ l ≤ w.1), 2 ^ (w.1 - l) =
              ∑ i : Fin (n + 1 - l), 2 ^ i.1 := by
            refine Finset.sum_bij (fun w hw ↦ ⟨w.1 - l, by
                have := (Finset.mem_filter.mp hw).2; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha c hc h ↦ Fin.ext (by
                have ha' := (Finset.mem_filter.mp ha).2
                have hc' := (Finset.mem_filter.mp hc).2
                have hv := congrArg Fin.val h; dsimp only at hv; omega))
              (fun i _ ↦ ⟨⟨i.1 + l, by omega⟩, by simp, Fin.ext (by dsimp only; omega)⟩)
              (fun _ _ ↦ rfl)
          rw [hbij, haux (n + 1 - l)]; exact Nat.sub_le _ _
        calc ∑ w : Fin (n + 1), 2 ^ (w.1 - min w.1 l)
            ≤ ∑ w : Fin (n + 1),
                ((if w.1 < l then 1 else 0) + (if l ≤ w.1 then 2 ^ (w.1 - l) else 0)) :=
              Finset.sum_le_sum fun w _ ↦ by
                have := hterm w
                by_cases hwl : w.1 < l
                · simpa [hwl, show ¬(l ≤ w.1) by omega] using this
                · simp [hwl, le_of_not_gt hwl]
          _ = (∑ w : Fin (n + 1), if w.1 < l then 1 else 0) +
              (∑ w : Fin (n + 1), if l ≤ w.1 then 2 ^ (w.1 - l) else 0) :=
              Finset.sum_add_distrib
          _ ≤ 2 * 2 ^ (n + 1 - l) + (n + 1) := by omega
      have hsum_step : (∑ w : Fin (n + 1),
            (2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
              16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1))) ≤
          32 * (2 * 2 ^ (n + 1 - l) + (n + 1)) +
            (n + 1) * (32 * (n + 1) + 32 * b * 2 ^ l) := by
        have hterm : ∀ w : Fin (n + 1),
            2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
              16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1) ≤
            32 * 2 ^ (w.1 - min w.1 l) + (32 * (n + 1) + 32 * b * 2 ^ l) := fun w ↦ by
          rw [selectBlocks_pow (hls_w w)]
          have hpow_le : 2 ^ (ls w.castSucc) ≤ 2 ^ l :=
            Nat.pow_le_pow_right (by norm_num) (hls_M w.castSucc)
          have h1 : 1 ≤ 2 ^ (ls w.castSucc) := Nat.one_le_pow _ 2 (by norm_num)
          have hbm : b * (2 ^ (ls w.castSucc) - 1) + b ≤ b * 2 ^ l := by
            have : b * (2 ^ (ls w.castSucc) - 1) + b = b * 2 ^ (ls w.castSucc) := by
              rw [← mul_add_one, Nat.sub_add_cancel h1]
            rw [this]; exact Nat.mul_le_mul_left b hpow_le
          have h32 : 2 * (16 * b * (2 ^ (ls w.castSucc) - 1)) =
              32 * (b * (2 ^ (ls w.castSucc) - 1)) := by ring
          have h32' : 32 * b * 2 ^ l = 32 * (b * 2 ^ l) := by ring
          have hpow_eq : 2 ^ (w.1 - ls w.castSucc) = 2 ^ (w.1 - min w.1 l) := rfl
          have hw_lt : w.1 - ls w.castSucc ≤ n + 1 := by omega
          omega
        calc ∑ w : Fin (n + 1), _
            ≤ ∑ w : Fin (n + 1),
                (32 * 2 ^ (w.1 - min w.1 l) + (32 * (n + 1) + 32 * b * 2 ^ l)) :=
              Finset.sum_le_sum fun w _ ↦ hterm w
          _ = 32 * (∑ w : Fin (n + 1), 2 ^ (w.1 - min w.1 l)) +
              (n + 1) * (32 * (n + 1) + 32 * b * 2 ^ l) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
          _ ≤ 32 * (2 * 2 ^ (n + 1 - l) + (n + 1)) +
              (n + 1) * (32 * (n + 1) + 32 * b * 2 ^ l) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 32 hgeom) _
      have hlast : 2 * (16 * (selectBlocks (2 ^ (n + 1)) (ls (Fin.last (n + 1))) +
            (n + 1 - ls (Fin.last (n + 1)))) +
            16 * b * (2 ^ (ls (Fin.last (n + 1))) - 1)) + 8 * (b - 1) ≤
          32 * 2 ^ (n + 1 - l) + 32 * (n + 1) + 32 * b * 2 ^ l := by
        have hln : ls (Fin.last (n + 1)) = l := min_eq_right (by simp only [Fin.val_last]; omega)
        rw [hln, selectBlocks_pow (by omega)]
        have h1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
        have hbm : b * (2 ^ l - 1) + b = b * 2 ^ l := by
          rw [← mul_add_one, Nat.sub_add_cancel h1]
        have h32 : 2 * (16 * b * (2 ^ l - 1)) = 32 * (b * (2 ^ l - 1)) := by ring
        have h32' : 32 * b * 2 ^ l = 32 * (b * 2 ^ l) := by ring
        omega
      have hpow2 : 2 ^ (n + 1 - l) = 2 * 2 ^ (n - l) := by
        have : n + 1 - l = (n - l) + 1 := by omega
        rw [this, pow_succ']
      have hring : 32 * (n + 2) * (b * 2 ^ l + n + 2) =
          (n + 1) * (32 * (n + 1) + 32 * b * 2 ^ l) +
          32 * (n + 1) + 32 * b * 2 ^ l + 32 * (n + 1) + 32 := by ring
      have hPt' : (P k).tCount ≤ _ := hPt
      omega
    have hR0_t : R0.tCount ≤ 8 * n := by
      have := reflectZeroCircuit_tCount_le (m := n + 1) (b := b) (lMax := l) (by omega)
      simpa [R0] using this
    have hRk_t : ∀ k : Fin K,
        (R k).tCount ≤ 384 * 2 ^ (n - l) + 64 * (n + 2) * (b * 2 ^ l + n + 2) + 8 * n := by
      intro k
      simp only [R, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, LayeredCircuit.tCount_dagger, add_zero]
      have := hP_tCount k
      have h2p : 2 * (32 * (n + 2) * (b * 2 ^ l + n + 2)) =
          64 * (n + 2) * (b * 2 ^ l + n + 2) := by ring
      omega
    have hRall_t : Rall.tCount ≤
        K * (384 * 2 ^ (n - l) + 64 * (n + 2) * (b * 2 ^ l + n + 2) + 8 * n) := by
      simp only [Rall, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def]
      rw [← Fin.sum_univ_def]
      calc ∑ k : Fin K, (R k).tCount
          ≤ ∑ _ : Fin K, (384 * 2 ^ (n - l) + 64 * (n + 2) * (b * 2 ^ l + n + 2) + 8 * n) :=
            Finset.sum_le_sum fun k _ ↦ hRk_t k
        _ = K * (384 * 2 ^ (n - l) + 64 * (n + 2) * (b * 2 ^ l + n + 2) + 8 * n) := by
            simp
    simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.tCount_dagger, Fe, LayeredCircuit.tCount_mapWires, add_zero]
    have hringF : 2 * (b * (12 * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 36)) =
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b := by ring
    omega
  · -- Error bound for every column `j : Fin K` and every dirty state `φ`.
    intro j φ
    -- Extract exact unitary `U k` for each `P k`.
    have hU_ex : ∀ k : Fin K, ∃ U : Qubits (n + 1) ≃ₗᵢ[ℂ] Qubits (n + 1),
        (∀ v φ', (P k).eval (spEmbedFourier v φ') = spEmbedFourier (U v) φ') ∧
        ‖U (ket (fun _ ↦ false)) - kliuchnikovState u k‖ ≤
          ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) := by
      intro k
      obtain ⟨U, hU⟩ := statePrepCatalyst_exists_unitary (b := b) (lMax := l)
        (kliuchnikovState u k) ls hls_w hls_n hls_M
      refine ⟨U, hU, ?_⟩
      let φ₀ : Qubits (b * 2 ^ l) := ket (fun _ ↦ false)
      have herr := statePrepCatalyst_error_le (b := b) (lMax := l)
        (kliuchnikovState u k) (hw_norm k) ls hls_w hls_n hls_M φ₀
      rw [norm_ket, mul_one] at herr
      have hsub : (P k).eval (spEmbedFourier (ket (fun _ ↦ false)) φ₀) -
          spEmbedFourier (kliuchnikovState u k) φ₀ =
          spEmbedFourier (U (ket (fun _ ↦ false)) - kliuchnikovState u k) φ₀ := by
        rw [hU]
        ext x
        simp only [spEmbedFourier_apply, WithLp.ofLp_sub, Pi.sub_apply]
        split_ifs <;> ring
      rw [hsub, norm_spEmbedFourier, norm_ket, mul_one] at herr
      exact herr
    choose U hU_act hU_err using hU_ex
    have hRk_act : ∀ (k : Fin K) (v : Qubits (n + 1)) (φ' : Qubits (b * 2 ^ l)),
        (R k).eval (spEmbedFourier v φ') =
          spEmbedFourier (householderReflect (U k (ket (fun _ ↦ false))) v) φ' := by
      intro k v φ'
      have hdag : (P k).dagger.eval (spEmbedFourier v φ') = spEmbedFourier ((U k).symm v) φ' := by
        apply (P k).eval.injective
        rw [LayeredCircuit.eval_eval_dagger, hU_act, (U k).apply_symm_apply]
      simp only [R, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
      rw [hdag, reflectZeroCircuit_eval_spEmbedFourier (by omega), hU_act,
        householderReflect_conj_unitary]
    -- Telescoping error bound across the `K` reflections on `Qubits (n + 1)`.
    have hRall_act : ∀ (v : Qubits (n + 1)) (φ' : Qubits (b * 2 ^ l)),
        Rall.eval (spEmbedFourier v φ') =
          spEmbedFourier
            ((List.finRange K).foldl
              (fun w k ↦ householderReflect (U k (ket (fun _ ↦ false))) w) v) φ' := by
      intro v φ'
      have hfold : ∀ (ks : List (Fin K)) (v0 : Qubits (n + 1)),
          (LayeredCircuit.appendList (ks.map R)).eval (spEmbedFourier v0 φ') =
            spEmbedFourier (ks.foldl
              (fun w k ↦ householderReflect (U k (ket (fun _ ↦ false))) w) v0) φ' := by
        intro ks
        induction ks with
        | nil => intro v0; simp
        | cons k rest ih =>
          intro v0
          simp only [List.map_cons, LayeredCircuit.eval_appendList, List.foldl_cons]
          rw [hRk_act, ← LayeredCircuit.eval_appendList, ih]
      exact hfold (List.finRange K) v
    have htele : ∀ (ks : List (Fin K)) (v0 : Qubits (n + 1)),
        ‖ks.foldl (fun w k ↦ householderReflect (U k (ket (fun _ ↦ false))) w) v0 -
          ks.foldl (fun w k ↦ householderReflect (kliuchnikovState u k) w) v0‖ ≤
          (ks.length : ℝ) * (4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖v0‖ := by
      intro ks
      induction ks with
      | nil => intro v0; simp
      | cons k rest ih =>
        intro v0
        simp only [List.foldl_cons, List.length_cons]
        rw [Nat.cast_add, Nat.cast_one]
        set a := householderReflect (U k (ket (fun _ ↦ false))) v0
        set b0 := householderReflect (kliuchnikovState u k) v0
        have hlin : ∀ (rs : List (Fin K)) (x y : Qubits (n + 1)),
            rs.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) x -
              rs.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) y =
            rs.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) (x - y) := by
          intro rs; induction rs with
          | nil => intro _ _; rfl
          | cons r rs ih' =>
            intro x y; simp only [List.foldl_cons]; rw [map_sub]; exact ih' _ _
        have hnorm_fold : ∀ (rs : List (Fin K)) (z : Qubits (n + 1)),
            ‖rs.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) z‖ = ‖z‖ := by
          intro rs; induction rs with
          | nil => intro _; rfl
          | cons r rs ih' =>
            intro z; simp only [List.foldl_cons]
            rw [ih', householderReflect_norm_eq (by rw [(U r).norm_map, norm_ket])]
        have hsplit : rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) a -
            rest.foldl (fun w r ↦ householderReflect (kliuchnikovState u r) w) b0 =
            rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) (a - b0) +
            (rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) b0 -
              rest.foldl (fun w r ↦ householderReflect (kliuchnikovState u r) w) b0) := by
          rw [← hlin]; abel
        rw [hsplit]
        have hstep1 : ‖a - b0‖ ≤ 4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖v0‖ := by
          have hUk_norm : ‖U k (ket (fun _ : Fin (n + 1) ↦ false))‖ = 1 := by
            rw [(U k).norm_map, norm_ket]
          have h1 := householderReflect_sub_norm_le hUk_norm (hw_norm k) v0
          have h2 := hU_err k
          calc ‖a - b0‖ ≤ 4 * ‖U k (ket (fun _ ↦ false)) - kliuchnikovState u k‖ * ‖v0‖ := h1
            _ ≤ 4 * (((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖v0‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2 (by norm_num)) (norm_nonneg _)
            _ = 4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖v0‖ := by ring
        have hnorm_b0 : ‖b0‖ = ‖v0‖ := householderReflect_norm_eq (hw_norm k) v0
        calc ‖rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) (a - b0) +
              (rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) b0 -
                rest.foldl (fun w r ↦ householderReflect (kliuchnikovState u r) w) b0)‖
            ≤ ‖rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) (a - b0)‖ +
              ‖rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) b0 -
                rest.foldl (fun w r ↦ householderReflect (kliuchnikovState u r) w) b0‖ :=
              norm_add_le _ _
          _ = ‖a - b0‖ +
              ‖rest.foldl (fun w r ↦ householderReflect (U r (ket (fun _ ↦ false))) w) b0 -
                rest.foldl (fun w r ↦ householderReflect (kliuchnikovState u r) w) b0‖ := by
              rw [hnorm_fold]
          _ ≤ 4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖v0‖ +
              (rest.length : ℝ) * (4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖v0‖ := by
              have h2 := ih b0; rw [hnorm_b0] at h2; exact add_le_add hstep1 h2
          _ = ((rest.length : ℝ) + 1) *
              (4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖v0‖ := by ring
    set vIn : Qubits (n + 1) := ctrlEmbed true (ket (spNatToBits n j.1))
    set vOut : Qubits (n + 1) := ctrlEmbed false (u j)
    have hvIn_norm : ‖vIn‖ = 1 := by rw [norm_ctrlEmbed, norm_ket]
    have hvOut_norm : ‖vOut‖ = 1 := by rw [norm_ctrlEmbed, hu_norm j]
    have hmid : ‖Rall.eval (spEmbedFourier vIn φ) - spEmbedFourier vOut φ‖ ≤
        (δ / 2) * ‖φ‖ := by
      have hprod : (List.finRange K).foldl
          (fun w k ↦ householderReflect (kliuchnikovState u k) w) vIn = vOut :=
        kliuchnikov_reflection_product hK u hu j
      rw [hRall_act, ← hprod]
      have hsub : spEmbedFourier
            ((List.finRange K).foldl
              (fun w k ↦ householderReflect (U k (ket (fun _ ↦ false))) w) vIn) φ -
          spEmbedFourier
            ((List.finRange K).foldl
              (fun w k ↦ householderReflect (kliuchnikovState u k) w) vIn) φ =
          spEmbedFourier
            ((List.finRange K).foldl
              (fun w k ↦ householderReflect (U k (ket (fun _ ↦ false))) w) vIn -
             (List.finRange K).foldl
              (fun w k ↦ householderReflect (kliuchnikovState u k) w) vIn) φ := by
        ext x; simp only [spEmbedFourier_apply, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> ring
      rw [hsub, norm_spEmbedFourier]
      have ht := htele (List.finRange K) vIn
      rw [List.length_finRange, hvIn_norm, mul_one] at ht
      have ht' : ‖(List.finRange K).foldl
            (fun w k ↦ householderReflect (U k (ket (fun _ ↦ false))) w) vIn -
          (List.finRange K).foldl
            (fun w k ↦ householderReflect (kliuchnikovState u k) w) vIn‖ ≤ δ / 2 := by
        have hring : (K : ℝ) * (4 * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) =
            4 * (K : ℝ) * ((n + 2 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) := by ring
        linarith
      exact mul_le_mul_of_nonneg_right ht' (norm_nonneg φ)
    -- Sandwich with `Fe` and `Fe.dagger`.
    simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
    have h1 := spFourierEmb_approx (n := n + 1) (lMax := l) F ph hFerr vIn φ
    rw [hvIn_norm, mul_one] at h1
    have h3 : ‖Fe.dagger.eval (ph • spEmbedFourier vOut φ) - spEmbedClean vOut φ‖ ≤
        (δ / 4) * ‖φ‖ := by
      have h3' := spFourierEmb_approx (n := n + 1) (lMax := l) F ph hFerr vOut φ
      rw [hvOut_norm, mul_one] at h3'
      have heq : Fe.eval (Fe.dagger.eval (ph • spEmbedFourier vOut φ) - spEmbedClean vOut φ) =
          ph • spEmbedFourier vOut φ - Fe.eval (spEmbedClean vOut φ) := by
        rw [map_sub, LayeredCircuit.eval_eval_dagger]
      rw [← LinearIsometryEquiv.norm_map Fe.eval, heq, norm_sub_rev]
      exact h3'
    have hsplit : Fe.dagger.eval (Rall.eval (Fe.eval (spEmbedClean vIn φ))) -
        spEmbedClean vOut φ =
        Fe.dagger.eval (Rall.eval (Fe.eval (spEmbedClean vIn φ) - ph • spEmbedFourier vIn φ)) +
        Fe.dagger.eval (ph • (Rall.eval (spEmbedFourier vIn φ) - spEmbedFourier vOut φ)) +
        (Fe.dagger.eval (ph • spEmbedFourier vOut φ) - spEmbedClean vOut φ) := by
      simp only [map_sub, map_smul]; module
    rw [hsplit]
    calc ‖Fe.dagger.eval (Rall.eval (Fe.eval (spEmbedClean vIn φ) -
            ph • spEmbedFourier vIn φ)) +
          Fe.dagger.eval (ph • (Rall.eval (spEmbedFourier vIn φ) - spEmbedFourier vOut φ)) +
          (Fe.dagger.eval (ph • spEmbedFourier vOut φ) - spEmbedClean vOut φ)‖
        ≤ ‖Fe.dagger.eval (Rall.eval (Fe.eval (spEmbedClean vIn φ) -
            ph • spEmbedFourier vIn φ))‖ +
          ‖Fe.dagger.eval (ph • (Rall.eval (spEmbedFourier vIn φ) - spEmbedFourier vOut φ))‖ +
          ‖Fe.dagger.eval (ph • spEmbedFourier vOut φ) - spEmbedClean vOut φ‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖Fe.eval (spEmbedClean vIn φ) - ph • spEmbedFourier vIn φ‖ +
          ‖Rall.eval (spEmbedFourier vIn φ) - spEmbedFourier vOut φ‖ +
          ‖Fe.dagger.eval (ph • spEmbedFourier vOut φ) - spEmbedClean vOut φ‖ := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
            LinearIsometryEquiv.norm_map, norm_smul, hph, one_mul]
      _ ≤ (δ / 4) * ‖φ‖ + (δ / 2) * ‖φ‖ + (δ / 4) * ‖φ‖ :=
          add_le_add (add_le_add h1 hmid) h3
      _ = δ * ‖φ‖ := by ring

/-- **Full `N × N` unitary synthesis corollary (`main.tex:338-350`, Table 1 row 4)**:
specializing `isometrySynth` to `K = 2^n` and the columns of any unitary matrix
`U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ` yields a Clifford+T circuit with T-count
`O(N (N / λ + λ log²(N / δ)))`. -/
theorem unitarySynth {n l : ℕ} (hl : l ≤ n) (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    let b := Nat.clog 2 (Nat.ceil (64 * ((2 ^ n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / δ)) + 1
    ∃ C : LayeredCircuit (spTotalQubits (n + 1) b l),
      C.tCount ≤
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b +
        2 ^ n * (384 * 2 ^ (n - l) + 64 * (n + 2) * (b * 2 ^ l + n + 2) + 8 * n) ∧
      ∀ (j : Fin (2 ^ n)) (φ : Qubits (b * 2 ^ l)),
        ‖C.eval (spEmbedClean (ctrlEmbed true (ket (spNatToBits n j.1))) φ) -
          spEmbedClean (ctrlEmbed false
            (WithLp.toLp 2 (U.mulVec (ket (spNatToBits n j.1)).ofLp))) φ‖ ≤
          δ * ‖φ‖ := by
  intro b
  let u : Fin (2 ^ n) → Qubits n := fun k ↦ WithLp.toLp 2 (U.mulVec (ket (spNatToBits n k.1)).ofLp)
  have hu : ∀ j k : Fin (2 ^ n), inner ℂ (u j) (u k) = if j = k then 1 else 0 := by
    intro j k
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    have hmul : ∀ a : Fin n → Bool, U.mulVec (ket a).ofLp = fun x ↦ U x a := fun a ↦ by
      funext x
      simp only [Matrix.mulVec, dotProduct, ket_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, hmul]
    have hdot : ∑ x : Fin n → Bool,
        U x (spNatToBits n k.1) * starRingEnd ℂ (U x (spNatToBits n j.1)) =
        (Uᴴ * U) (spNatToBits n j.1) (spNatToBits n k.1) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hdot, hUU, Matrix.one_apply]
    have hiff : spNatToBits n j.1 = spNatToBits n k.1 ↔ j = k := by
      constructor
      · intro h
        have := congrArg bitsToNat h
        rw [bitsToNat_spNatToBits j.2, bitsToNat_spNatToBits k.2] at this
        exact Fin.ext this
      · rintro rfl; rfl
    rw [if_congr hiff rfl rfl]
  exact isometrySynth hl le_rfl u hu hδ


end Papers.arxiv_1812_00954

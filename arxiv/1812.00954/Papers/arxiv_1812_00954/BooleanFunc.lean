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

public import Papers.arxiv_1812_00954.Indicator
public import Papers.arxiv_1812_00954.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C (Part 2): Repaired Theorem 2

This module proves Repaired Theorem 2 (`main.tex:623-650`) of Low, Kliuchnikov, and Schaeffer
(`arXiv:1812.00954`) for arbitrary Boolean functions `f : (Fin n → Bool) → (Fin b → Bool)`
(`N = 2^n`, `n ≥ 1`, `b ≥ 1`) with zero clean ancillas:

* `theorem2_part1`: depth `O(log² N + log b)`, `O(bN)` dirty ancillas, `O(min(√(bN), N))` T-gates
  (repairing the literal `O(√N)` typo when `b` grows with `N`).
* `theorem2_part2`: for any `1 ≤ λ ≤ √(bN)`, depth `O(√(bN) / λ + log² N + log b)`, `O(λ √(bN))`
  dirty ancillas, and `O(√(bN))` T-gates.
* `theorem2_part2_poly_b`: specializes to `O(√(bN) / λ + log² N)` depth when `b ≤ 2^{n²}`.

## Main results

* `theorem2_part1`, `theorem2_part2`, `theorem2_part2_poly_b`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-! ### Core `dirtyFuncBlock` builder for Repaired Theorem 2 (`main.tex:623-650`) -/

private def ComputesBoolFunc {n b dAnc : ℕ} (f : (Fin n → Bool) → (Fin b → Bool))
    (C : LayeredCircuit (n + b + dAnc)) : Prop :=
  ∀ x : Fin (n + b + dAnc) → Bool, C.eval (ket x) = ket (fun w ↦
    if h : n ≤ w.1 ∧ w.1 < n + b then
      x w ^^ f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
    else x w)

/-- Exact canonical wire-layout theorem for computing `f : (Fin n → Bool) → (Fin b → Bool)` with
`k = 0` (`n` input bits, `b` output bits) using `2^n + p * 2^n + q * b` dirty ancillas (`0` clean
ancillas), `≤ 28 * 2^n` T-gates, and `O(n² + ⌈b/p⌉ + ⌈2^n/q⌉ + log p + log q)` depth. -/
private theorem dirtyFunc_twoSided_k0 {n b p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : (Fin n → Bool) → (Fin b → Bool)) :
    let N := 2 ^ n
    let dAnc := N + p * N + q * b
    ∃ C : LayeredCircuit (n + b + dAnc),
      C.tCount ≤ 28 * N ∧
      C.depth ≤ 32 * n ^ 2 + 44 * n + 8 * Nat.clog 2 p +
        4 * max ((b + p - 1) / p) ((N + q - 1) / q) + 4 * Nat.clog 2 q + 12 ∧
      ComputesBoolFunc f C := by
  intro N dAnc
  have hNpos : 0 < N := by positivity
  set m := n + b + dAnc
  let idxW : Fin n → Fin m := fun j ↦ ⟨j.1, by omega⟩
  let outW : Fin b → Fin m := fun i ↦ ⟨n + i.1, by omega⟩
  let eW : Fin N → Fin m := fun u ↦ ⟨n + b + u.1, by omega⟩
  let uCopyW : Fin p → Fin N → Fin m := fun s u ↦ ⟨n + b + N + s.1 * N + u.1, by
    have hs : (s.1 + 1) * N ≤ p * N := Nat.mul_le_mul_right N s.2
    have hmul : s.1 * N + N = (s.1 + 1) * N := by ring
    omega⟩
  let vAccW : Fin q → Fin b → Fin m := fun t i ↦ ⟨n + b + N + p * N + t.1 * b + i.1, by
    have ht : (t.1 + 1) * b ≤ q * b := Nat.mul_le_mul_right b t.2
    have hmul : t.1 * b + b = (t.1 + 1) * b := by ring
    omega⟩
  let hSW : SwapNetworkWires m n N 1 :=
    { idx := idxW
      regs := fun u _ ↦ eW u
      injIdx := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simpa [idxW] using this)
      injRegs := fun u₁ i₁ u₂ i₂ h ↦
        ⟨Fin.ext (by have := congrArg Fin.val h; simp [eW] at this; omega),
         by rw [Fin.eq_zero i₁, Fin.eq_zero i₂]⟩
      disjIdxRegs := fun j u _ h ↦ by have := congrArg Fin.val h; simp [idxW, eW] at this; omega }
  let hLW : LinearMapWires m N b p q :=
    { u := eW
      v := outW
      uCopy := uCopyW
      vAcc := vAccW
      injU := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [eW] at this; omega)
      injV := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [outW] at this; omega)
      injUCopy := fun s₁ u₁ s₂ u₂ h ↦ by
        have hv : s₁.1 * N + u₁.1 = s₂.1 * N + u₂.1 := by
          have := congrArg Fin.val h; simp [uCopyW] at this; omega
        have hs : s₁.1 = s₂.1 := by
          have hd := congrArg (· / N) hv
          rw [Nat.add_comm (s₁.1 * N), Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt u₁.2,
            zero_add, Nat.add_comm (s₂.1 * N), Nat.add_mul_div_right _ _ hNpos,
            Nat.div_eq_of_lt u₂.2, zero_add] at hd
          exact hd
        exact ⟨Fin.ext hs, Fin.ext (by rw [hs] at hv; omega)⟩
      injVAcc := fun t₁ i₁ t₂ i₂ h ↦ by
        have hv : t₁.1 * b + i₁.1 = t₂.1 * b + i₂.1 := by
          have := congrArg Fin.val h; simp [vAccW] at this; omega
        have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.2
        have ht : t₁.1 = t₂.1 := by
          have hd := congrArg (· / b) hv
          rw [Nat.add_comm (t₁.1 * b), Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt i₁.2,
            zero_add, Nat.add_comm (t₂.1 * b), Nat.add_mul_div_right _ _ hbpos,
            Nat.div_eq_of_lt i₂.2, zero_add] at hd
          exact hd
        exact ⟨Fin.ext ht, Fin.ext (by rw [ht] at hv; omega)⟩
      disjUV := fun _ _ h ↦ by have := congrArg Fin.val h; simp [eW, outW] at this; omega
      disjUUCopy := fun _ _ _ h ↦ by have := congrArg Fin.val h; simp [eW, uCopyW] at this; omega
      disjUVAcc := fun _ _ _ h ↦ by have := congrArg Fin.val h; simp [eW, vAccW] at this; omega
      disjVUCopy := fun _ _ _ h ↦ by have := congrArg Fin.val h; simp [outW, uCopyW] at this; omega
      disjVVAcc := fun _ _ _ h ↦ by have := congrArg Fin.val h; simp [outW, vAccW] at this; omega
      disjUCopyVAcc := fun s u _ _ h ↦ by
        have hs : (s.1 + 1) * N ≤ p * N := Nat.mul_le_mul_right N s.2
        have hmul : s.1 * N + N = (s.1 + 1) * N := by ring
        have := congrArg Fin.val h; simp [uCopyW, vAccW] at this; omega }
  let A : Fin b → Fin N → Bool := fun i u ↦ f (natToBits n u.1) i
  let H := halfLinCircuit hp hq hLW A
  let Ind := indicatorCircuit hSW
  refine ⟨LayeredCircuit.appendList [H, Ind, H, Ind], ?_, ?_, ?_⟩
  · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, H, Ind, halfLinCircuit_tCount]
    have hI := indicatorCircuit_tCount_le hSW
    omega
  · simp only [LayeredCircuit.depth_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, H, Ind]
    have hH := halfLinCircuit_depth_le hp hq hLW A
    have hI := indicatorCircuit_depth_le hSW
    omega
  · intro x
    simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil, H, Ind]
    rw [halfLinCircuit_eval_ket, indicatorCircuit_eval_ket, halfLinCircuit_eval_ket,
      indicatorCircuit_eval_ket]
    congr 1; funext w
    have hne_ve : ∀ (i : Fin b) (u : Fin N), outW i ≠ eW u := fun _ _ h ↦ by
      have := congrArg Fin.val h; simp [outW, eW] at this; omega
    have hne_idx_v : ∀ (j : Fin n) (i : Fin b), idxW j ≠ outW i := fun _ _ h ↦ by
      have := congrArg Fin.val h; simp [idxW, outW] at this; omega
    have hne_idx_e : ∀ (j : Fin n) (u : Fin N), idxW j ≠ eW u := fun _ _ h ↦ by
      have := congrArg Fin.val h; simp [idxW, eW] at this; omega
    have hne_va_v : ∀ (t : Fin q) (i i' : Fin b), vAccW t i ≠ outW i' := fun _ _ _ h ↦ by
      have := congrArg Fin.val h; simp [vAccW, outW] at this; omega
    have hne_va_e : ∀ (t : Fin q) (i : Fin b) (u : Fin N), vAccW t i ≠ eW u := fun _ _ _ h ↦ by
      have := congrArg Fin.val h; simp [vAccW, eW] at this; omega
    have hne_uc_v : ∀ (s : Fin p) (u : Fin N) (i : Fin b), uCopyW s u ≠ outW i := fun _ _ _ h ↦ by
      have := congrArg Fin.val h; simp [uCopyW, outW] at this; omega
    have hne_uc_e : ∀ (s : Fin p) (u u' : Fin N), uCopyW s u ≠ eW u' := fun _ _ _ h ↦ by
      have := congrArg Fin.val h; simp [uCopyW, eW] at this; omega
    -- Simplify the 4-step composition cleanly at every wire w!
    by_cases hwv : n ≤ w.1 ∧ w.1 < n + b
    · have hexv : ∃ i : Fin b, outW i = w := ⟨⟨w.1 - n, by omega⟩, Fin.ext (by simp [outW]; omega)⟩
      have hne_e : ¬∃ u : Fin (2 ^ n), eW u = w := fun ⟨u, hu⟩ ↦ by
        have := congrArg Fin.val hu; simp [eW] at this; omega
      have hc : hexv.choose = ⟨w.1 - n, by omega⟩ := Fin.ext (by
        have hval : n + hexv.choose.1 = w.1 := congrArg Fin.val hexv.choose_spec
        dsimp only; omega)
      have he_no_v : ∀ u : Fin (2 ^ n), ¬∃ i : Fin b, outW i = eW u := fun u ⟨i, hi⟩ ↦ hne_ve i u hi
      have hidx_no_v : ∀ j : Fin n, ¬∃ i : Fin b, outW i = idxW j :=
        fun j ⟨i, hi⟩ ↦ hne_idx_v j i hi.symm
      have hidx_no_e : ∀ j : Fin n, ¬∃ u : Fin (2 ^ n), eW u = idxW j :=
        fun j ⟨u, hu⟩ ↦ hne_idx_e j u hu.symm
      have hva_no_v : ∀ t i, ¬∃ i' : Fin b, outW i' = vAccW t i :=
        fun t i ⟨i', hi'⟩ ↦ hne_va_v t i i' hi'.symm
      have hva_no_e : ∀ t i, ¬∃ u : Fin (2 ^ n), eW u = vAccW t i :=
        fun t i ⟨u, hu⟩ ↦ hne_va_e t i u hu.symm
      have huc_no_v : ∀ s u, ¬∃ i : Fin b, outW i = uCopyW s u :=
        fun s u ⟨i, hi⟩ ↦ hne_uc_v s u i hi.symm
      have huc_no_e : ∀ s u, ¬∃ u' : Fin (2 ^ n), eW u' = uCopyW s u :=
        fun s u ⟨u', hu'⟩ ↦ hne_uc_e s u u' hu'.symm
      have he_is_e : ∀ u : Fin (2 ^ n), ∃ u' : Fin (2 ^ n), eW u' = eW u := fun u ↦ ⟨u, rfl⟩
      have he_ch : ∀ u : Fin (2 ^ n), (he_is_e u).choose = u := fun u ↦ Fin.ext (by
        have hval : n + b + (he_is_e u).choose.1 = n + b + u.1 :=
          congrArg Fin.val (he_is_e u).choose_spec
        omega)
      dsimp only [hSW, hLW]
      rw [dite_eq_left hwv]
      simp only [hexv, hne_e, hc, hidx_no_v, hva_no_v, hva_no_e, huc_no_v, huc_no_e,
        he_no_v, he_is_e, he_ch, ↓reduceDIte]
      have hdist : xorFin (fun u : Fin N ↦
          A ⟨w.1 - n, by omega⟩ u && (x (eW u) ^^ indicatorVec (fun j ↦ x (idxW j)) u)) =
          (xorFin (fun u : Fin N ↦ A ⟨w.1 - n, by omega⟩ u && x (eW u)) ^^
            xorFin (fun u : Fin N ↦
              A ⟨w.1 - n, by omega⟩ u && indicatorVec (fun j ↦ x (idxW j)) u)) := by
        rw [← xorFin_xor]; congr 1; funext u; cases A ⟨w.1 - n, by omega⟩ u <;> simp
      rw [hdist, xorFin_indicator]
      simp only [A, natToBits_bitsToNat, idxW]
      set c0 := x w
      set c1 := xorFin (fun t : Fin q ↦ x (vAccW t ⟨w.1 - n, by omega⟩))
      set c2 := xorFin (fun j : Fin N ↦ A ⟨w.1 - n, by omega⟩ j &&
        x (uCopyW ⟨(w.1 - n) / ((b + p - 1) / p), _⟩ j))
      set c3 := xorFin (fun j : Fin N ↦ A ⟨w.1 - n, by omega⟩ j && x (eW j))
      set c4 := f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
      cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
    · have hnv : ¬∃ i : Fin b, outW i = w := fun ⟨i, hi⟩ ↦ hwv (by
        have := congrArg Fin.val hi; simp [outW] at this; omega)
      have hidx_no_v : ∀ j : Fin n, ¬∃ i : Fin b, outW i = idxW j :=
        fun j ⟨i, hi⟩ ↦ hne_idx_v j i hi.symm
      have hidx_no_e : ∀ j : Fin n, ¬∃ u : Fin (2 ^ n), eW u = idxW j :=
        fun j ⟨u, hu⟩ ↦ hne_idx_e j u hu.symm
      dsimp only [hSW, hLW]
      rw [dite_eq_right hwv]
      simp only [hnv, hidx_no_v, hidx_no_e, ↓reduceDIte]
      by_cases hwe : ∃ u : Fin (2 ^ n), eW u = w
      · simp only [hwe, ↓reduceDIte, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp only [hwe, ↓reduceDIte]

/-- Direct-output (`q = 1`, zero `vAcc` ancillas) canonical wire-layout theorem for `k = 0`:
uses `(p + 1) * 2^n` dirty ancillas (`0` clean ancillas), `≤ 28 * 2^n` T-gates, and
`O(n² + ⌈b/p⌉ + 2^n + log p)` depth. -/
private theorem dirtyFunc_direct_k0 {n b p : ℕ} (hp : 1 ≤ p)
    (f : (Fin n → Bool) → (Fin b → Bool)) :
    let N := 2 ^ n
    let dAnc := N + p * N
    ∃ C : LayeredCircuit (n + b + dAnc),
      C.tCount ≤ 28 * N ∧
      C.depth ≤ 32 * n ^ 2 + 44 * n + 8 * Nat.clog 2 p + 2 * max ((b + p - 1) / p) N + 6 ∧
      ComputesBoolFunc f C := by
  intro N dAnc
  have hNpos : 0 < N := by positivity
  set m := n + b + dAnc
  let idxW : Fin n → Fin m := fun j ↦ ⟨j.1, by omega⟩
  let outW : Fin b → Fin m := fun i ↦ ⟨n + i.1, by omega⟩
  let eW : Fin N → Fin m := fun u ↦ ⟨n + b + u.1, by omega⟩
  let uCopyW : Fin p → Fin N → Fin m := fun s u ↦ ⟨n + b + N + s.1 * N + u.1, by
    have hs : (s.1 + 1) * N ≤ p * N := Nat.mul_le_mul_right N s.2
    have hmul : s.1 * N + N = (s.1 + 1) * N := by ring
    omega⟩
  let hSW : SwapNetworkWires m n N 1 :=
    { idx := idxW
      regs := fun u _ ↦ eW u
      injIdx := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simpa [idxW] using this)
      injRegs := fun u₁ i₁ u₂ i₂ h ↦
        ⟨Fin.ext (by have := congrArg Fin.val h; simp [eW] at this; omega),
         by rw [Fin.eq_zero i₁, Fin.eq_zero i₂]⟩
      disjIdxRegs := fun j u _ h ↦ by have := congrArg Fin.val h; simp [idxW, eW] at this; omega }
  have injU : Function.Injective eW := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [eW] at this; omega)
  have injV : Function.Injective outW := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [outW] at this; omega)
  have injUC : ∀ s₁ u₁ s₂ u₂, uCopyW s₁ u₁ = uCopyW s₂ u₂ → s₁ = s₂ ∧ u₁ = u₂ := by
    intro s₁ u₁ s₂ u₂ h
    have hv : s₁.1 * N + u₁.1 = s₂.1 * N + u₂.1 := by
      have := congrArg Fin.val h; simp [uCopyW] at this; omega
    have hs : s₁.1 = s₂.1 := by
      have hd := congrArg (· / N) hv
      rw [Nat.add_comm (s₁.1 * N), Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt u₁.2,
        zero_add, Nat.add_comm (s₂.1 * N), Nat.add_mul_div_right _ _ hNpos,
        Nat.div_eq_of_lt u₂.2, zero_add] at hd
      exact hd
    exact ⟨Fin.ext hs, Fin.ext (by rw [hs] at hv; omega)⟩
  have disjUV : ∀ u i, eW u ≠ outW i := fun _ _ h ↦ by
    have := congrArg Fin.val h; simp [eW, outW] at this; omega
  have disjUUC : ∀ u s u', eW u ≠ uCopyW s u' := fun _ _ _ h ↦ by
    have := congrArg Fin.val h; simp [eW, uCopyW] at this; omega
  have disjVUC : ∀ i s u, outW i ≠ uCopyW s u := fun _ _ _ h ↦ by
    have := congrArg Fin.val h; simp [outW, uCopyW] at this; omega
  let A : Fin b → Fin N → Bool := fun i u ↦ f (natToBits n u.1) i
  let H := halfDirectCircuit hp eW outW uCopyW injU injV injUC disjUUC disjVUC A
  let Ind := indicatorCircuit hSW
  refine ⟨LayeredCircuit.appendList [H, Ind, H, Ind], ?_, ?_, ?_⟩
  · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, H, Ind, halfDirectCircuit_tCount]
    have hI := indicatorCircuit_tCount_le hSW
    omega
  · simp only [LayeredCircuit.depth_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, H, Ind]
    have hH := halfDirectCircuit_depth_le hp eW outW uCopyW injU injV injUC disjUUC disjVUC A
    have hI := indicatorCircuit_depth_le hSW
    omega
  · intro x
    simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil, H, Ind]
    rw [halfDirectCircuit_eval_ket hp eW outW uCopyW injU injV injUC disjUV disjUUC disjVUC A,
      indicatorCircuit_eval_ket,
      halfDirectCircuit_eval_ket hp eW outW uCopyW injU injV injUC disjUV disjUUC disjVUC A,
      indicatorCircuit_eval_ket]
    congr 1; funext w
    have hidx_no_v : ∀ j : Fin n, ¬∃ i : Fin b, outW i = idxW j := fun j ⟨i, hi⟩ ↦ by
      have := congrArg Fin.val hi; simp [outW, idxW] at this; omega
    have hidx_no_e : ∀ j : Fin n, ¬∃ u : Fin (2 ^ n), eW u = idxW j := fun j ⟨u, hu⟩ ↦ by
      have := congrArg Fin.val hu; simp [eW, idxW] at this; omega
    by_cases hwv : n ≤ w.1 ∧ w.1 < n + b
    · have hexv : ∃ i : Fin b, outW i = w := ⟨⟨w.1 - n, by omega⟩, Fin.ext (by simp [outW]; omega)⟩
      have hne_e : ¬∃ u : Fin (2 ^ n), eW u = w := fun ⟨u, hu⟩ ↦ by
        have := congrArg Fin.val hu; simp [eW] at this; omega
      have hc : hexv.choose = ⟨w.1 - n, by omega⟩ := Fin.ext (by
        have hval : n + hexv.choose.1 = w.1 := congrArg Fin.val hexv.choose_spec
        dsimp only; omega)
      have he_no_v : ∀ u : Fin (2 ^ n), ¬∃ i : Fin b, outW i = eW u :=
        fun u ⟨i, hi⟩ ↦ disjUV u i hi.symm
      have huc_no_v : ∀ s u, ¬∃ i : Fin b, outW i = uCopyW s u :=
        fun s u ⟨i, hi⟩ ↦ disjVUC i s u hi
      have huc_no_e : ∀ s u, ¬∃ u' : Fin (2 ^ n), eW u' = uCopyW s u :=
        fun s u ⟨u', hu'⟩ ↦ disjUUC u' s u hu'
      have he_is_e : ∀ u : Fin (2 ^ n), ∃ u' : Fin (2 ^ n), eW u' = eW u := fun u ↦ ⟨u, rfl⟩
      have he_ch : ∀ u : Fin (2 ^ n), (he_is_e u).choose = u := fun u ↦ injU (he_is_e u).choose_spec
      dsimp only [hSW]
      rw [dite_eq_left hwv]
      simp only [hexv, hne_e, hc, hidx_no_v, huc_no_v, huc_no_e, he_no_v, he_is_e, he_ch,
        ↓reduceDIte]
      have hdist : xorFin (fun u : Fin N ↦
          A ⟨w.1 - n, by omega⟩ u && (x (eW u) ^^ indicatorVec (fun j ↦ x (idxW j)) u)) =
          (xorFin (fun u : Fin N ↦ A ⟨w.1 - n, by omega⟩ u && x (eW u)) ^^
            xorFin (fun u : Fin N ↦
              A ⟨w.1 - n, by omega⟩ u && indicatorVec (fun j ↦ x (idxW j)) u)) := by
        rw [← xorFin_xor]; congr 1; funext u; cases A ⟨w.1 - n, by omega⟩ u <;> simp
      rw [hdist, xorFin_indicator]
      simp only [A, natToBits_bitsToNat, idxW]
      set c0 := x w
      set c2 := xorFin (fun j : Fin N ↦ A ⟨w.1 - n, by omega⟩ j &&
        x (uCopyW ⟨(w.1 - n) / ((b + p - 1) / p), _⟩ j))
      set c3 := xorFin (fun j : Fin N ↦ A ⟨w.1 - n, by omega⟩ j && x (eW j))
      set c4 := f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
      cases c0 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
    · have hnv : ¬∃ i : Fin b, outW i = w := fun ⟨i, hi⟩ ↦ hwv (by
        have := congrArg Fin.val hi; simp [outW] at this; omega)
      dsimp only [hSW]
      rw [dite_eq_right hwv]
      simp only [hnv, hidx_no_v, hidx_no_e, ↓reduceDIte]
      by_cases hwe : ∃ u : Fin (2 ^ n), eW u = w
      · simp only [hwe, ↓reduceDIte, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp only [hwe, ↓reduceDIte]

/-- General split `k ≤ n` dirty-ancilla circuit for `f : (Fin n → Bool) → (Fin b → Bool)`:
combines `dirtyFunc_twoSided_k0` for `f̂(x_hi)` (on `M = 2^{n-k}` high inputs and `K * b = 2^k * b`
dirty outputs) with Fig. 1d `S† · C · S` on `swapNetworkPhaseIncorrect` (`x_lo`, `K` registers). -/
private theorem dirtyFunc_split {n b k p q : ℕ} (hk : k ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : (Fin n → Bool) → (Fin b → Bool)) :
    let M := 2 ^ (n - k)
    let K := 2 ^ k
    let dAnc := K * b + (M + p * M + q * (K * b))
    ∃ C : LayeredCircuit (n + b + dAnc),
      C.tCount ≤ 56 * M + 16 * b * (K - 1) ∧
      C.depth ≤ 64 * (n - k) ^ 2 + 88 * (n - k) + 16 * Nat.clog 2 p +
        8 * max ((K * b + p - 1) / p) ((M + q - 1) / q) + 8 * Nat.clog 2 q +
        4 * k * (cnotOptDepth (K * b) + 24) + 26 ∧
      ComputesBoolFunc f C := by
  intro M K dAnc
  have hMpos : 0 < M := by positivity
  have hKpos : 0 < K := by positivity
  set m := n + b + dAnc
  -- Build f̂ : (Fin (n - k) → Bool) → (Fin (K * b) → Bool)
  let fHat : (Fin (n - k) → Bool) → (Fin (K * b) → Bool) := fun xHi pos ↦
    have hbpos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by have := pos.2; simp [h0] at this
    let r := pos.1 / b
    let i := pos.1 % b
    f (fun j : Fin n ↦ if hj : j.1 < k then natToBits k r ⟨j.1, hj⟩
      else xHi ⟨j.1 - k, by omega⟩) ⟨i, Nat.mod_lt _ hbpos⟩
  obtain ⟨CfHat, hCf_t, hCf_d, hCf_eval⟩ := dirtyFunc_twoSided_k0 (n := n - k) (b := K * b)
    hp hq fHat
  -- Embed CfHat into Fin m: high index bits [k..n-1], dirty bank D, rest [n+b+K*b..]
  let embF : Fin ((n - k) + K * b + (M + p * M + q * (K * b))) ↪ Fin m :=
    ⟨fun t ↦
      if h1 : t.1 < n - k then ⟨k + t.1, by omega⟩
      else ⟨n + b + (t.1 - (n - k)), by omega⟩,
     fun a b' h ↦ by
       apply Fin.ext
       by_cases ha : a.1 < n - k <;> by_cases hb : b'.1 < n - k <;>
         simp only [ha, hb, ↓reduceDIte] at h <;> have hval := congrArg Fin.val h <;>
         dsimp only at hval <;> omega⟩
  let U : LayeredCircuit m := CfHat.mapWires embF
  -- Build SelectSwapDirtyWires-style swap network S and copyOut C on low index bits [0..k-1],
  -- output [n..n+b-1], and dirty bank D [n+b..n+b+K*b-1]!
  let dirtyW : Fin K → Fin b → Fin m := fun r i ↦ ⟨n + b + r.1 * b + i.1, by
    have hr : (r.1 + 1) * b ≤ K * b := Nat.mul_le_mul_right b r.2
    have hmul : r.1 * b + b = (r.1 + 1) * b := by ring
    omega⟩
  have injDirty : ∀ r₁ i₁ r₂ i₂, dirtyW r₁ i₁ = dirtyW r₂ i₂ → r₁ = r₂ ∧ i₁ = i₂ := by
    intro r₁ i₁ r₂ i₂ h
    have hv : r₁.1 * b + i₁.1 = r₂.1 * b + i₂.1 := by
      have := congrArg Fin.val h; simp [dirtyW] at this; omega
    have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.2
    have hr : r₁.1 = r₂.1 := by
      have hd := congrArg (· / b) hv
      rw [Nat.add_comm (r₁.1 * b), Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt i₁.2,
        zero_add, Nat.add_comm (r₂.1 * b), Nat.add_mul_div_right _ _ hbpos,
        Nat.div_eq_of_lt i₂.2, zero_add] at hd
      exact hd
    exact ⟨Fin.ext hr, Fin.ext (by rw [hr] at hv; omega)⟩
  let swW : SwapNetworkWires m k K b :=
    { idx := fun j ↦ ⟨j.1, by omega⟩
      regs := dirtyW
      injIdx := fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      injRegs := injDirty
      disjIdxRegs := fun _ _ _ h ↦ by have := congrArg Fin.val h; simp [dirtyW] at this; omega }
  let S : LayeredCircuit m := swapNetworkPhaseIncorrect swW
  let outW : Fin b → Fin m := fun i ↦ ⟨n + i.1, by omega⟩
  let copyC : LayeredCircuit m :=
    LayeredCircuit.ofLayer
      ((List.finRange b).map fun i ↦
        CliffordTGate.cnot (dirtyW ⟨0, by positivity⟩ i) (outW i) (by
          intro h; have hval : n + b + 0 * b + i.1 = n + i.1 := congrArg Fin.val h
          have := i.2; omega))
      (by
        rw [List.pairwise_map]
        refine (List.nodup_finRange b).imp_of_mem fun {i₁ i₂} _ _ hi ↦ ?_
        rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · exact hi (injDirty _ _ _ _ h).2
        · have := congrArg Fin.val h; simp [dirtyW, outW] at this; omega
        · have := congrArg Fin.val h; simp [dirtyW, outW] at this; omega
        · exact hi (Fin.ext (by have := congrArg Fin.val h; simp [outW] at this; omega)))
  have hcopy_eval : ∀ z : Fin m → Bool,
      copyC.eval (ket z) = ket (fun w ↦ if h : n ≤ w.1 ∧ w.1 < n + b then
        z w ^^ z (dirtyW ⟨0, by positivity⟩ ⟨w.1 - n, by omega⟩) else z w) := by
    intro z
    simp only [copyC, LayeredCircuit.eval_ofLayer]
    have haux : ∀ (ls : List (Fin b)), ls.Nodup → ∀ y : Fin m → Bool,
        Circuit.eval ((ls.map fun i ↦
          CliffordTGate.cnot (dirtyW ⟨0, by positivity⟩ i) (outW i) (by
            intro h; have hval : n + b + 0 * b + i.1 = n + i.1 := congrArg Fin.val h
            have := i.2; omega)).map
              CliffordTGate.toPlacedGate) (ket y) =
        ket (fun w ↦ if h : ∃ i ∈ ls, outW i = w then
          y w ^^ y (dirtyW ⟨0, by positivity⟩ h.choose) else y w) := by
      intro ls hnd y
      induction ls generalizing y with
      | nil => simp
      | cons i is ih =>
        obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, Circuit.eval_cons, CliffordTGate.eval_cnot_ket]
        rw [ih his_nd]
        congr 1; funext w
        by_cases hwis : ∃ j ∈ is, outW j = w
        · obtain ⟨j, hj, rfl⟩ := hwis
          have hne : outW j ≠ outW i := fun h ↦ by
            have hji : j = i := Fin.ext (by
              have hval : n + j.1 = n + i.1 := congrArg Fin.val h; omega)
            exact hi_not (hji ▸ hj)
          have h1 : ∃ l ∈ is, outW l = outW j := ⟨j, hj, rfl⟩
          have h2 : ∃ l ∈ i :: is, outW l = outW j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
          have hc1 : h1.choose = j := Fin.ext (by
            have hval : n + h1.choose.1 = n + j.1 := congrArg Fin.val h1.choose_spec.2; omega)
          have hc2 : h2.choose = j := Fin.ext (by
            have hval : n + h2.choose.1 = n + j.1 := congrArg Fin.val h2.choose_spec.2; omega)
          have hnd : dirtyW ⟨0, by positivity⟩ j ≠ outW i := fun h ↦ by
            have hval : n + b + 0 * b + j.1 = n + i.1 := congrArg Fin.val h
            have := i.2; omega
          simp only [h1, h2, ↓reduceDIte, hc1, hc2, Function.update_of_ne hne,
            Function.update_of_ne hnd]
        · by_cases hwi : w = outW i
          · subst hwi
            have h2 : ∃ l ∈ i :: is, outW l = outW i := ⟨i, List.mem_cons_self .., rfl⟩
            have hc2 : h2.choose = i := Fin.ext (by
              have hval : n + h2.choose.1 = n + i.1 := congrArg Fin.val h2.choose_spec.2; omega)
            simp only [hwis, h2, ↓reduceDIte, hc2, Function.update_self]
          · have hn2 : ¬∃ l ∈ i :: is, outW l = w := by
              rintro ⟨l, hl, rfl⟩; rcases List.mem_cons.mp hl with rfl | hm
              · exact hwi rfl
              · exact hwis ⟨l, hm, rfl⟩
            simp only [hwis, hn2, ↓reduceDIte, Function.update_of_ne hwi]
    rw [haux (List.finRange b) (List.nodup_finRange b) z]
    congr 1; funext w
    by_cases h : n ≤ w.1 ∧ w.1 < n + b
    · have hex : ∃ i ∈ List.finRange b, outW i = w :=
        ⟨⟨w.1 - n, by omega⟩, List.mem_finRange _, Fin.ext (by simp [outW]; omega)⟩
      have hc : hex.choose = ⟨w.1 - n, by omega⟩ := Fin.ext (by
        have hval : n + hex.choose.1 = w.1 := congrArg Fin.val hex.choose_spec.2
        dsimp only; omega)
      rw [dite_eq_left h, dite_eq_left hex, hc]
    · have hn : ¬∃ i ∈ List.finRange b, outW i = w := fun ⟨i, _, hi⟩ ↦ h (by
        have := congrArg Fin.val hi; simp [outW] at this; omega)
      rw [dite_eq_right h, dite_eq_right hn]
  have hconj : ∀ z : Fin m → Bool,
      let r : Fin K := ⟨bitsToNat (fun j : Fin k ↦ z ⟨j.1, by omega⟩), bitsToNat_lt _⟩
      S.dagger.eval (copyC.eval (S.eval (ket z))) =
        ket (fun w ↦ if h : n ≤ w.1 ∧ w.1 < n + b then
          z w ^^ z (dirtyW r ⟨w.1 - n, by omega⟩) else z w) := by
    intro z r
    set z₂ : Fin m → Bool := fun w ↦ if h : n ≤ w.1 ∧ w.1 < n + b then
      z w ^^ z (dirtyW r ⟨w.1 - n, by omega⟩) else z w
    have hidx : ∀ j : Fin k, z (swW.idx j) = z₂ (swW.idx j) := fun j ↦ by
      simp [swW, z₂, show ¬(n ≤ j.1 ∧ j.1 < n + b) by omega]
    have hreg : ∀ reg i, z (swW.regs reg i) = z₂ (swW.regs reg i) := fun reg i ↦ by
      simp [swW, z₂, dirtyW, show ¬(n ≤ n + b + reg.1 * b + i.1 ∧ n + b + reg.1 * b + i.1 < n + b)
        by omega]
    obtain ⟨c, y₁, y₂, hS1, hS2, hSE, hyi, hyr, hyo⟩ :=
      swapNetworkPhaseIncorrect_same_phase swW z z₂ hidx hreg
    obtain ⟨yE, hyE_eq, _, _, hyE_reg⟩ := swapNetworkExact_eval_ket swW z
    have hy1_eq : y₁ = yE := by
      have h := hSE.symm.trans hyE_eq
      by_contra hne
      have h0 := congrArg (fun φ : Qubits m ↦ φ.ofLp y₁) h
      simp [ket_apply, hne] at h0
    subst hy1_eq
    have hcopy : copyC.eval (ket y₁) = ket y₂ := by
      rw [hcopy_eval]
      congr 1; funext w
      by_cases hw : n ≤ w.1 ∧ w.1 < n + b
      · rw [dite_eq_left hw]
        have hni : ∀ j : Fin k, swW.idx j ≠ w := fun j h ↦ by
          have := congrArg Fin.val h; simp [swW] at this; omega
        have hnr : ∀ reg i, swW.regs reg i ≠ w := fun reg i h ↦ by
          have := congrArg Fin.val h; simp [swW, dirtyW] at this; omega
        rw [(hyo w hni hnr).1, (hyo w hni hnr).2]
        have hr0 := hyE_reg r.2 ⟨w.1 - n, by omega⟩
        simpa [swW, z₂, hw, r] using congrArg (z w ^^ ·) hr0
      · rw [dite_eq_right hw]
        by_cases hwi : ∃ j : Fin k, swW.idx j = w
        · obtain ⟨j, rfl⟩ := hwi; rw [(hyi j).1, (hyi j).2, hidx j]
        · by_cases hwr : ∃ reg i, swW.regs reg i = w
          · obtain ⟨reg, i, rfl⟩ := hwr; exact hyr reg i
          · have hni : ∀ j : Fin k, swW.idx j ≠ w := fun j h ↦ hwi ⟨j, h⟩
            have hnr : ∀ reg i, swW.regs reg i ≠ w := fun reg i h ↦ hwr ⟨reg, i, h⟩
            rw [(hyo w hni hnr).1, (hyo w hni hnr).2]; simp [z₂, hw]
    rw [hS1, map_smul, hcopy, ← hS2, LayeredCircuit.eval_dagger_eval]
  have hU_eval : ∀ z : Fin m → Bool,
      U.eval (ket z) = ket (fun w ↦
        if h : n + b ≤ w.1 ∧ w.1 < n + b + K * b then
          z w ^^ fHat (fun j : Fin (n - k) ↦ z ⟨k + j.1, by omega⟩)
            ⟨w.1 - (n + b), by omega⟩
        else z w) := by
    intro z
    rw [LayeredCircuit.eval_mapWires_ket_of_classical hCf_eval z]
    congr 1; funext w
    by_cases hD : n + b ≤ w.1 ∧ w.1 < n + b + K * b
    · set pos : Fin ((n - k) + K * b + (M + p * M + q * (K * b))) :=
        ⟨(n - k) + (w.1 - (n + b)), by omega⟩
      have hemb : embF pos = w := Fin.ext (by
        have hnot : ¬(pos.1 < n - k) := by dsimp only [pos]; omega
        change (if h1 : pos.1 < n - k then (⟨k + pos.1, by omega⟩ : Fin m)
          else ⟨n + b + (pos.1 - (n - k)), by omega⟩).1 = w.1
        rw [dite_eq_right hnot]; dsimp only [pos]; omega)
      have hcomp : ∀ g, glue embF g z w = g pos := fun g ↦ by
        rw [← hemb]; exact congrFun (glue_comp embF g z) pos
      rw [hcomp]
      have hpos_in : n - k ≤ pos.1 ∧ pos.1 < n - k + K * b := by dsimp only [pos]; omega
      rw [dite_eq_left hpos_in, dite_eq_left hD]
      congr 1
      · simp only [Function.comp_apply, hemb]
      · have harg : (fun j : Fin (n - k) ↦ (z ∘ embF) ⟨j.1, by omega⟩) =
            fun j : Fin (n - k) ↦ z ⟨k + j.1, by omega⟩ := by
          funext j
          have hje : embF ⟨j.1, by omega⟩ = ⟨k + j.1, by omega⟩ := Fin.ext (by
            change (if h1 : j.1 < n - k then (⟨k + j.1, by omega⟩ : Fin m)
              else ⟨n + b + (j.1 - (n - k)), by omega⟩).1 = k + j.1
            rw [dite_eq_left j.2])
          simp only [Function.comp_apply, hje]
        have hidx : (⟨pos.1 - (n - k), by omega⟩ : Fin (K * b)) = ⟨w.1 - (n + b), by omega⟩ :=
          Fin.ext (by dsimp only [pos]; omega)
        rw [harg, hidx]
    · rw [dite_eq_right hD]
      by_cases hImg : ∃ t : Fin ((n - k) + K * b + (M + p * M + q * (K * b))), embF t = w
      · obtain ⟨t, rfl⟩ := hImg
        have hcomp : ∀ g, glue embF g z (embF t) = g t := fun g ↦ congrFun (glue_comp embF g z) t
        rw [hcomp]
        have hnot : ¬(n - k ≤ t.1 ∧ t.1 < n - k + K * b) := by
          intro ht; apply hD
          have hnt : ¬(t.1 < n - k) := by omega
          have htv : (embF t).1 = n + b + (t.1 - (n - k)) := by
            change (if h1 : t.1 < n - k then (⟨k + t.1, by omega⟩ : Fin m)
              else ⟨n + b + (t.1 - (n - k)), by omega⟩).1 = _
            rw [dite_eq_right hnt]
          omega
        rw [dite_eq_right hnot]; rfl
      · exact agreeOff_glue embF _ z w fun t ht ↦ hImg ⟨t, ht⟩
  refine ⟨LayeredCircuit.appendList [U, S, copyC, S.dagger, U.dagger, S, copyC, S.dagger], ?_, ?_,
  ?_⟩
  · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.tCount_dagger, LayeredCircuit.tCount_mapWires, U, S]
    have hcopy_t : copyC.tCount = 0 := by
      simp only [copyC, LayeredCircuit.tCount_ofLayer, List.length_eq_zero_iff,
        List.filter_eq_nil_iff]
      intro g hg; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp
    have hS_t := swapNetworkPhaseIncorrect_tCount swW (Nat.one_le_pow k 2 (by norm_num)) le_rfl
    have hCf_t' : CfHat.tCount ≤ 28 * M := hCf_t
    have hmul_t : 4 * (4 * b * (K - 1)) = 16 * b * (K - 1) := by ring
    omega
  · simp only [LayeredCircuit.depth_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.depth_dagger, LayeredCircuit.depth_mapWires, U, S, copyC,
      LayeredCircuit.depth_ofLayer]
    have hS_d := swapNetworkPhaseIncorrect_depth_le swW
    have hCf_d' : CfHat.depth ≤ 32 * (n - k) ^ 2 + 44 * (n - k) + 8 * Nat.clog 2 p +
        4 * max ((K * b + p - 1) / p) ((M + q - 1) / q) + 4 * Nat.clog 2 q + 12 := hCf_d
    have hmul_d : 4 * (k * (cnotOptDepth (K * b) + 24)) = 4 * k * (cnotOptDepth (K * b) + 24) := by
      ring
    omega
  · intro x
    simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
    set r : Fin K := ⟨bitsToNat (fun j : Fin k ↦ x ⟨j.1, by omega⟩), bitsToNat_lt _⟩
    rw [hU_eval x]
    set x₁ : Fin m → Bool := fun w ↦
      if h : n + b ≤ w.1 ∧ w.1 < n + b + K * b then
        x w ^^ fHat (fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩) ⟨w.1 - (n + b), by omega⟩
      else x w
    have hr₁ : (⟨bitsToNat (fun j : Fin k ↦ x₁ ⟨j.1, by omega⟩), bitsToNat_lt _⟩ : Fin K) = r :=
      Fin.ext (by
        simp only [r, bitsToNat_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬(n + b ≤ j.1 ∧ j.1 < n + b + K * b) := by omega
        simp [x₁, hnot])
    rw [hconj x₁, hr₁]
    set x₂ : Fin m → Bool := fun w ↦ if h : n ≤ w.1 ∧ w.1 < n + b then
      x₁ w ^^ x₁ (dirtyW r ⟨w.1 - n, by omega⟩) else x₁ w
    set x₃ : Fin m → Bool := fun w ↦ if h : n ≤ w.1 ∧ w.1 < n + b then
      x w ^^ x₁ (dirtyW r ⟨w.1 - n, by omega⟩) else x w
    have hU_x₃ : U.eval (ket x₃) = ket x₂ := by
      rw [hU_eval x₃]
      congr 1; funext w
      by_cases hD : n + b ≤ w.1 ∧ w.1 < n + b + K * b
      · have hno : ¬(n ≤ w.1 ∧ w.1 < n + b) := by omega
        have harg : (fun j : Fin (n - k) ↦ x₃ ⟨k + j.1, by omega⟩) =
            fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩ := by
          funext j
          have hnj : ¬(n ≤ k + j.1 ∧ k + j.1 < n + b) := by omega
          dsimp only [x₃]; rw [dite_eq_right hnj]
        rw [dite_eq_left hD]
        dsimp only [x₂, x₁]
        rw [dite_eq_right hno, dite_eq_left hD]
        dsimp only [x₃]
        rw [dite_eq_right hno]
        exact congrArg (x w ^^ ·) (congrArg (fun g ↦ fHat g ⟨w.1 - (n + b), by omega⟩) harg)
      · by_cases hO : n ≤ w.1 ∧ w.1 < n + b
        · rw [dite_eq_right hD]; simp [x₃, x₂, x₁, hD, hO]
        · rw [dite_eq_right hD]; simp [x₃, x₂, x₁, hD, hO]
    rw [← hU_x₃, LayeredCircuit.eval_dagger_eval]
    have hr₃ : (⟨bitsToNat (fun j : Fin k ↦ x₃ ⟨j.1, by omega⟩), bitsToNat_lt _⟩ : Fin K) = r :=
      Fin.ext (by
        simp only [r, bitsToNat_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [x₃, show ¬(n ≤ j.1 ∧ j.1 < n + b) by omega])
    rw [hconj x₃, hr₃]
    congr 1; funext w
    by_cases hO : n ≤ w.1 ∧ w.1 < n + b
    · rw [dite_eq_left hO, dite_eq_left hO]
      simp only [x₃, hO, and_self, ↓reduceDIte]
      have hnoD : ¬(n ≤ (dirtyW r ⟨w.1 - n, by omega⟩).1 ∧
          (dirtyW r ⟨w.1 - n, by omega⟩).1 < n + b) := by simp [dirtyW]; omega
      have hinD : n + b ≤ (dirtyW r ⟨w.1 - n, by omega⟩).1 ∧
          (dirtyW r ⟨w.1 - n, by omega⟩).1 < n + b + K * b := by
        simp only [dirtyW]
        have hr : (r.1 + 1) * b ≤ K * b := Nat.mul_le_mul_right b r.2
        have hmul : r.1 * b + b = (r.1 + 1) * b := by ring
        omega
      rw [dite_eq_right hnoD]
      simp only [x₁, hinD, and_self, ↓reduceDIte]
      have hfHat_eq : fHat (fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩)
          ⟨(dirtyW r ⟨w.1 - n, by omega⟩).1 - (n + b), by omega⟩ =
          f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩ := by
        have hbpos : 0 < b := by omega
        have hsub : (dirtyW r ⟨w.1 - n, by omega⟩).1 - (n + b) = r.1 * b + (w.1 - n) := by
          simp [dirtyW]; omega
        have hdiv : (r.1 * b + (w.1 - n)) / b = r.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (r.1 * b + (w.1 - n)) % b = w.1 - n := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        simp only [fHat, hsub, hdiv, hmod]
        congr 1
        · funext j
          split_ifs with hj
          · have := congrFun (natToBits_bitsToNat (fun j' : Fin k ↦ x ⟨j'.1, by omega⟩)) ⟨j.1, hj⟩
            simpa [r] using this
          · congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hfHat_eq]
      cases x w <;> cases x (dirtyW r ⟨w.1 - n, by omega⟩) <;>
        cases f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩ <;> rfl
    · rw [dite_eq_right hO, dite_eq_right hO]; simp only [x₃, hO, ↓reduceDIte]

/-! ### Repaired Theorem 2 Parts 1 & 2 (`main.tex:623-650`) -/

private theorem clog_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

private theorem ceil_div_le_of_mul_le {a p c : ℕ} (hp : 1 ≤ p) (h : a ≤ c * p) :
    (a + p - 1) / p ≤ c := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : c * p = p * c := mul_comm c p
  omega

private theorem optimal_split_bounds {n b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ 2 ^ n) :
    let N := 2 ^ n
    let k := min n (Nat.log 2 (Nat.sqrt (N / b)))
    k ≤ n ∧
    2 ^ (n - k) ≤ 2 * Nat.sqrt (b * N) + 1 ∧
    2 ^ k * b ≤ Nat.sqrt (b * N) := by
  intro N k
  refine ⟨Nat.min_le_left _ _, ?_, ?_⟩
  · by_cases hkn : n ≤ Nat.log 2 (Nat.sqrt (N / b))
    · have hk_eq : k = n := Nat.min_eq_left hkn
      rw [hk_eq, Nat.sub_self, pow_zero]; omega
    · have hk_eq : k = Nat.log 2 (Nat.sqrt (N / b)) := Nat.min_eq_right (by omega)
      have hsq_pos : 1 ≤ Nat.sqrt (N / b) := by
        rw [Nat.le_sqrt]; have : 1 ≤ N / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      have hlt : Nat.sqrt (N / b) < 2 ^ (k + 1) := by
        rw [hk_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hstrict : N < b * (2 ^ (k + 1) * 2 ^ (k + 1)) := by
        have h1 : N / b < (Nat.sqrt (N / b) + 1) * (Nat.sqrt (N / b) + 1) := Nat.lt_succ_sqrt _
        have h2 : (Nat.sqrt (N / b) + 1) * (Nat.sqrt (N / b) + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 1) :=
          Nat.mul_le_mul hlt hlt
        have hdiv := Nat.div_add_mod N b
        have hmod := Nat.mod_lt N (by omega : 0 < b)
        have h3 : b * (N / b + 1) ≤ b * (2 ^ (k + 1) * 2 ^ (k + 1)) :=
          Nat.mul_le_mul_left b (by omega)
        have h4 : b * (N / b + 1) = b * (N / b) + b := by ring
        omega
      have hM_sq : 2 ^ (n - k) * 2 ^ (n - k) ≤ 4 * (b * N) := by
        have hpow_eq : 2 ^ (n - k) * 2 ^ k = N := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.min_le_left _ _)]
        have hpow_k : 2 ^ (k + 1) * 2 ^ (k + 1) = 4 * (2 ^ k * 2 ^ k) := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          rw [this]; ring
        have hmul : (2 ^ (n - k) * 2 ^ (n - k)) * (2 ^ k * 2 ^ k) ≤
            (4 * (b * N)) * (2 ^ k * 2 ^ k) := by
          calc (2 ^ (n - k) * 2 ^ (n - k)) * (2 ^ k * 2 ^ k)
              = (2 ^ (n - k) * 2 ^ k) * (2 ^ (n - k) * 2 ^ k) := by ring
            _ = N * N := by rw [hpow_eq]
            _ ≤ (b * (2 ^ (k + 1) * 2 ^ (k + 1))) * N := Nat.mul_le_mul_right N (le_of_lt hstrict)
            _ = (4 * (b * N)) * (2 ^ k * 2 ^ k) := by rw [hpow_k]; ring
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      have hsqrt4 : Nat.sqrt (4 * (b * N)) ≤ 2 * Nat.sqrt (b * N) + 1 := by
        have hgt : 4 * (b * N) < (2 * Nat.sqrt (b * N) + 2) ^ 2 := by
          have h := Nat.lt_succ_sqrt (b * N)
          rw [Nat.succ_eq_add_one] at h
          have h1 : (2 * Nat.sqrt (b * N) + 2) ^ 2 =
              4 * ((Nat.sqrt (b * N) + 1) * (Nat.sqrt (b * N) + 1)) := by ring
          omega
        have hlt2 := Nat.sqrt_lt'.mpr hgt
        omega
      exact le_trans (Nat.le_sqrt.mpr hM_sq) hsqrt4
  · have hsq_pos : 1 ≤ Nat.sqrt (N / b) := by
      rw [Nat.le_sqrt]; have : 1 ≤ N / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have hk_le : 2 ^ k ≤ Nat.sqrt (N / b) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _))
        (Nat.pow_log_le_self 2 (by omega))
    rw [Nat.le_sqrt]
    calc (2 ^ k * b) * (2 ^ k * b)
        ≤ (Nat.sqrt (N / b) * b) * (Nat.sqrt (N / b) * b) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right b hk_le) (Nat.mul_le_mul_right b hk_le)
      _ = b * (b * (Nat.sqrt (N / b) * Nat.sqrt (N / b))) := by ring
      _ ≤ b * (b * (N / b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
      _ ≤ b * N := Nat.mul_le_mul_left _ (Nat.mul_div_le N b)

/-- **Repaired Theorem 2, Part 1 (`main.tex:623-631`)**: For any `n ≥ 1`, `b ≥ 1`, and arbitrary
Boolean function `f : (Fin n → Bool) → (Fin b → Bool)` (`N = 2^n`), there is a Clifford+T circuit
using `0` clean ancillas and `dAnc ≤ 4 * b * N` dirty ancillas that computes
`|x⟩|y⟩|φ⟩ ↦ |x⟩|y ⊕ f(x)⟩|φ⟩` exactly for every dirty state `|φ⟩`, with
`T`-count `≤ min (128 * √(bN) + 56) (56 * N)` (repairing the literal `O(√N)` typo when `b` grows
with `N`) and depth `≤ 100 * n² + 220 * n + 16 * ⌈log₂ b⌉ + 40 = O(log² N + log b)`. -/
theorem theorem2_part1 {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (f : (Fin n → Bool) → (Fin b → Bool)) :
    let N := 2 ^ n
    ∃ (dAnc : ℕ) (C : LayeredCircuit (n + b + dAnc)),
      dAnc ≤ 4 * b * N ∧
      C.tCount ≤ 128 * Nat.sqrt (b * N) + 56 ∧
      C.tCount ≤ 56 * N ∧
      C.depth ≤ 100 * n ^ 2 + 220 * n + 16 * Nat.clog 2 b + 40 ∧
      ∀ x : Fin (n + b + dAnc) → Bool, C.eval (ket x) = ket (fun w ↦
        if h : n ≤ w.1 ∧ w.1 < n + b then
          x w ^^ f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
        else x w) := by
  intro N
  by_cases hbN : b ≤ N
  · set k := min n (Nat.log 2 (Nat.sqrt (N / b)))
    obtain ⟨hk, hM_le, hKb_le⟩ := optimal_split_bounds hb hbN
    set M := 2 ^ (n - k)
    set K := 2 ^ k
    have hKb_pos : 1 ≤ K * b := Nat.mul_pos (by positivity) hb
    have hM_pos : 1 ≤ M := Nat.one_le_pow _ 2 (by norm_num)
    obtain ⟨C, hCt, hCd, hCeval⟩ := dirtyFunc_split hk hKb_pos hM_pos f
    have hM_le' : M ≤ 2 * Nat.sqrt (b * N) + 1 := hM_le
    have hKb_le' : K * b ≤ Nat.sqrt (b * N) := hKb_le
    have hCt' : C.tCount ≤ 56 * M + 16 * b * (K - 1) := hCt
    have hCd' : C.depth ≤ 64 * (n - k) ^ 2 + 88 * (n - k) + 16 * Nat.clog 2 (K * b) +
        8 * max ((K * b + K * b - 1) / (K * b)) ((M + M - 1) / M) + 8 * Nat.clog 2 M +
        4 * k * (cnotOptDepth (K * b) + 24) + 26 := hCd
    refine ⟨K * b + (M + K * b * M + M * (K * b)), C, ?_, ?_, ?_, ?_, hCeval⟩
    · have hMKb : M * (K * b) = b * N := by
        have : M * K = N := by rw [← pow_add, Nat.sub_add_cancel hk]
        calc M * (K * b) = (M * K) * b := by ring
          _ = b * N := by rw [this, mul_comm]
      have h1 : K * b ≤ b * N := by rw [← hMKb]; exact Nat.le_mul_of_pos_left _ hM_pos
      have h2 : M ≤ b * N := by rw [← hMKb]; exact Nat.le_mul_of_pos_right _ hKb_pos
      have h3 : K * b * M = b * N := by rw [mul_comm, hMKb]
      have h4 : 4 * b * N = 4 * (b * N) := by ring
      omega
    · have hKsub : 16 * b * (K - 1) ≤ 16 * (K * b) := by
        have := Nat.mul_le_mul_left (16 * b) (Nat.sub_le K 1); linarith
      omega
    · have hM_N : M ≤ N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n k)
      have hKb_N : K * b ≤ N := by
        have h1 : (K * b) * (K * b) ≤ b * N := Nat.le_sqrt.mp hKb_le'
        have h2 : b * N ≤ N * N := Nat.mul_le_mul_right N hbN
        exact (Nat.mul_self_le_mul_self_iff.mp (le_trans h1 h2))
      have h16 : 16 * b * (K - 1) ≤ 16 * N := by
        calc 16 * b * (K - 1) ≤ 16 * (K * b) := by
              have := Nat.mul_le_mul_left (16 * b) (Nat.sub_le K 1); linarith
          _ ≤ 16 * N := Nat.mul_le_mul_left 16 hKb_N
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hK1 : K = 1 := by simp [K, hk0]
        calc C.tCount ≤ 56 * M + 16 * b * (K - 1) := hCt'
          _ = 56 * M := by rw [hK1]; simp
          _ ≤ 56 * N := Nat.mul_le_mul_left 56 hM_N
      · have hM2 : 2 * M ≤ N := by
          have : 2 * M = 2 ^ (n - k + 1) := by rw [pow_succ']
          rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · have hmax1 : max ((K * b + K * b - 1) / (K * b)) ((M + M - 1) / M) = 1 := by
        have h1 : (K * b + K * b - 1) / (K * b) = 1 := by
          have hle : (K * b + K * b - 1) / (K * b) ≤ 1 := by
            rw [Nat.div_le_iff_le_mul_add_pred hKb_pos]; omega
          have hge : 1 ≤ (K * b + K * b - 1) / (K * b) :=
            (Nat.le_div_iff_mul_le hKb_pos).mpr (by omega)
          omega
        have h2 : (M + M - 1) / M = 1 := by
          have hle : (M + M - 1) / M ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hM_pos]; omega
          have hge : 1 ≤ (M + M - 1) / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
          omega
        rw [h1, h2]; rfl
      have hcl_Kb : Nat.clog 2 (K * b) ≤ k + Nat.clog 2 b := by
        have h := clog_mul_le K b
        have hK : Nat.clog 2 K = k := Nat.clog_pow 2 k (by norm_num)
        omega
      have hcl_M : Nat.clog 2 M = n - k := Nat.clog_pow 2 (n - k) (by norm_num)
      have hcl_b : Nat.clog 2 b ≤ n := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hbN
      have hcnot : cnotOptDepth (K * b) ≤ 2 * (k + Nat.clog 2 b) + 1 :=
        le_trans (cnotOptDepth_le_two_clog (K * b)) (by omega)
      have hnk_sq : (n - k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le n k) 2
      have h4k : 4 * k * (cnotOptDepth (K * b) + 24) ≤ 16 * n ^ 2 + 100 * n := by
        have h1 : cnotOptDepth (K * b) + 24 ≤ 4 * n + 25 := by omega
        calc 4 * k * (cnotOptDepth (K * b) + 24)
            ≤ 4 * n * (4 * n + 25) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) h1
          _ = 16 * n ^ 2 + 100 * n := by ring
      have hCd'' : C.depth ≤ 64 * (n - k) ^ 2 + 88 * (n - k) + 16 * Nat.clog 2 (K * b) +
          8 * 1 + 8 * (n - k) + 4 * k * (cnotOptDepth (K * b) + 24) + 26 := by
        simpa only [hmax1, hcl_M] using hCd'
      omega
  · have hNpos : 1 ≤ N := Nat.one_le_pow n 2 (by norm_num)
    obtain ⟨C, hCt, hCd, hCeval⟩ := dirtyFunc_twoSided_k0 hb hNpos f
    have hCt' : C.tCount ≤ 28 * N := hCt
    have hCd' : C.depth ≤ 32 * n ^ 2 + 44 * n + 8 * Nat.clog 2 b +
        4 * max ((b + b - 1) / b) ((N + N - 1) / N) + 4 * Nat.clog 2 N + 12 := hCd
    refine ⟨N + b * N + N * b, C, ?_, ?_, ?_, ?_, hCeval⟩
    · have h1 : N ≤ b * N := Nat.le_mul_of_pos_left N hb
      have h2 : N * b = b * N := mul_comm N b
      have h3 : 4 * b * N = 4 * (b * N) := by ring
      omega
    · have hN_sq : N ≤ Nat.sqrt (b * N) := by
        rw [Nat.le_sqrt]; exact Nat.mul_le_mul_right N (by omega)
      omega
    · omega
    · have hmax1 : max ((b + b - 1) / b) ((N + N - 1) / N) = 1 := by
        have h1 : (b + b - 1) / b = 1 := by
          have hle : (b + b - 1) / b ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hb]; omega
          have hge : 1 ≤ (b + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
          omega
        have h2 : (N + N - 1) / N = 1 := by
          have hle : (N + N - 1) / N ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hNpos]; omega
          have hge : 1 ≤ (N + N - 1) / N := (Nat.le_div_iff_mul_le hNpos).mpr (by omega)
          omega
        rw [h1, h2]; rfl
      have hcl_N : Nat.clog 2 N = n := Nat.clog_pow 2 n (by norm_num)
      have hCd'' : C.depth ≤ 32 * n ^ 2 + 44 * n + 8 * Nat.clog 2 b + 4 * 1 + 4 * n + 12 := by
        simpa only [hmax1, hcl_N] using hCd'
      have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
      omega

/-- **Repaired Theorem 2, Part 2 (`main.tex:623-650`)**: For any `n ≥ 1`, `b ≥ 1`, any trade-off
parameter `1 ≤ lam ≤ √(b * 2^n)`, and any `f : (Fin n → Bool) → (Fin b → Bool)` (`N = 2^n`),
there is a Clifford+T circuit using `0` clean ancillas and `dAnc ≤ 12 * lam * √(bN)` dirty
ancillas computing `|x⟩|y⟩|φ⟩ ↦ |x⟩|y ⊕ f(x)⟩|φ⟩` identically, with `≤ 128 * √(bN) + 56` T-gates
and depth `≤ 24 * (√(bN) / lam) + 100 * n² + 220 * n + 16 * ⌈log₂ b⌉ + 80`
(`O(√(bN) / lam + log² N + log b)`). -/
theorem theorem2_part2 {n b lam : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hlam1 : 1 ≤ lam) (hlam_le : lam ≤ Nat.sqrt (b * 2 ^ n))
    (f : (Fin n → Bool) → (Fin b → Bool)) :
    let N := 2 ^ n
    ∃ (dAnc : ℕ) (C : LayeredCircuit (n + b + dAnc)),
      dAnc ≤ 12 * lam * Nat.sqrt (b * N) ∧
      C.tCount ≤ 128 * Nat.sqrt (b * N) + 56 ∧
      C.depth ≤ 24 * (Nat.sqrt (b * N) / lam) + 100 * n ^ 2 + 220 * n + 16 * Nat.clog 2 b + 80 ∧
      ∀ x : Fin (n + b + dAnc) → Bool, C.eval (ket x) = ket (fun w ↦
        if h : n ≤ w.1 ∧ w.1 < n + b then
          x w ^^ f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
        else x w) := by
  intro N
  set S := Nat.sqrt (b * N)
  have hS1 : 1 ≤ S := le_trans hlam1 hlam_le
  have hNpos : 1 ≤ N := Nat.one_le_pow n 2 (by norm_num)
  by_cases hbN : b ≤ N
  · set k := min n (Nat.log 2 (Nat.sqrt (N / b)))
    obtain ⟨hk, hM_le, hKb_le⟩ := optimal_split_bounds hb hbN
    set M := 2 ^ (n - k)
    set K := 2 ^ k
    have hKb_pos : 1 ≤ K * b := Nat.mul_pos (by positivity) hb
    have hM_pos : 1 ≤ M := Nat.one_le_pow _ 2 (by norm_num)
    set p := min (K * b) lam
    set q := min M lam
    have hp : 1 ≤ p := le_min hKb_pos hlam1
    have hq : 1 ≤ q := le_min hM_pos hlam1
    obtain ⟨C, hCt, hCd, hCeval⟩ := dirtyFunc_split hk hp hq f
    have hM_le' : M ≤ 2 * S + 1 := hM_le
    have hKb_le' : K * b ≤ S := hKb_le
    have hCt' : C.tCount ≤ 56 * M + 16 * b * (K - 1) := hCt
    have hCd' : C.depth ≤ 64 * (n - k) ^ 2 + 88 * (n - k) + 16 * Nat.clog 2 p +
        8 * max ((K * b + p - 1) / p) ((M + q - 1) / q) + 8 * Nat.clog 2 q +
        4 * k * (cnotOptDepth (K * b) + 24) + 26 := hCd
    refine ⟨K * b + (M + p * M + q * (K * b)), C, ?_, ?_, ?_, hCeval⟩
    · have hp_lam : p ≤ lam := min_le_right _ _
      have hq_lam : q ≤ lam := min_le_right _ _
      have hM_S : M ≤ 3 * S := by omega
      have h1 : p * M ≤ lam * (3 * S) := Nat.mul_le_mul hp_lam hM_S
      have h2 : q * (K * b) ≤ lam * S := Nat.mul_le_mul hq_lam hKb_le'
      have h3 : K * b + M ≤ 4 * (lam * S) := by
        have : S ≤ lam * S := Nat.le_mul_of_pos_left S hlam1
        omega
      have h4 : lam * (3 * S) = 3 * (lam * S) := by ring
      have h5 : 12 * lam * S = 12 * (lam * S) := by ring
      omega
    · have hKsub : 16 * b * (K - 1) ≤ 16 * (K * b) := by
        have := Nat.mul_le_mul_left (16 * b) (Nat.sub_le K 1); linarith
      omega
    · have hdiv1 : (K * b + p - 1) / p ≤ S / lam + 1 := by
        by_cases h : K * b ≤ lam
        · rw [show p = K * b from min_eq_left h]
          have h1 : (K * b + K * b - 1) / (K * b) ≤ 1 := by
            rw [Nat.div_le_iff_le_mul_add_pred hKb_pos]; omega
          exact le_trans h1 (Nat.le_add_left 1 _)
        · rw [show p = lam from min_eq_right (by omega)]
          refine ceil_div_le_of_mul_le hlam1 ?_
          have := Nat.div_add_mod S lam
          have := Nat.mod_lt S (by omega : 0 < lam)
          have hmul : (S / lam + 1) * lam = lam * (S / lam) + lam := by ring
          omega
      have hdiv2 : (M + q - 1) / q ≤ 3 * (S / lam) + 3 := by
        by_cases h : M ≤ lam
        · rw [show q = M from min_eq_left h]
          have : (M + M - 1) / M ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hM_pos]; omega
          omega
        · rw [show q = lam from min_eq_right (by omega)]
          refine ceil_div_le_of_mul_le hlam1 ?_
          have := Nat.div_add_mod S lam
          have := Nat.mod_lt S (by omega : 0 < lam)
          have hmul : (3 * (S / lam) + 3) * lam = 3 * (lam * (S / lam) + lam) := by ring
          omega
      have hcl_p : Nat.clog 2 p ≤ k + Nat.clog 2 b :=
        le_trans (Nat.clog_mono_right 2 (min_le_left _ _))
          (by have := clog_mul_le K b
              have hK : Nat.clog 2 K = k := Nat.clog_pow 2 k (by norm_num); omega)
      have hcl_q : Nat.clog 2 q ≤ n - k :=
        le_trans (Nat.clog_mono_right 2 (min_le_left _ _))
          (by rw [Nat.clog_pow 2 (n - k) (by norm_num)])
      have hcl_b : Nat.clog 2 b ≤ n := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hbN
      have hcnot : cnotOptDepth (K * b) ≤ 2 * (k + Nat.clog 2 b) + 1 :=
        le_trans (cnotOptDepth_le_two_clog (K * b)) (by
          have := clog_mul_le K b
          have hK : Nat.clog 2 K = k := Nat.clog_pow 2 k (by norm_num); omega)
      have hnk_sq : (n - k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le n k) 2
      have h4k : 4 * k * (cnotOptDepth (K * b) + 24) ≤ 16 * n ^ 2 + 100 * n := by
        have h1 : cnotOptDepth (K * b) + 24 ≤ 4 * n + 25 := by omega
        calc 4 * k * (cnotOptDepth (K * b) + 24)
            ≤ 4 * n * (4 * n + 25) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) h1
          _ = 16 * n ^ 2 + 100 * n := by ring
      have hmax_le : max ((K * b + p - 1) / p) ((M + q - 1) / q) ≤ 3 * (S / lam) + 3 :=
        max_le (by omega) hdiv2
      omega
  · have hN_S : N ≤ S := by rw [Nat.le_sqrt]; exact Nat.mul_le_mul_right N (by omega)
    have hbN_le : b * N < (S + 1) * (S + 1) := Nat.lt_succ_sqrt (b * N)
    have hS2 : 2 ≤ S := by
      have hN2 : 2 ≤ N := Nat.le_self_pow (by omega) 2
      have : 4 ≤ b * N := by nlinarith
      exact Nat.le_sqrt.mpr (by omega)
    have h3S : b * N ≤ 3 * S * S := by
      have : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by ring
      have : 3 * S * S = S * S + 2 * (S * S) := by ring
      have : 2 * S ≤ S * S := Nat.mul_le_mul_right S hS2
      omega
    have hS_div : S ≤ (S / lam + 1) * lam := by
      have := Nat.div_add_mod S lam
      have := Nat.mod_lt S (by omega : 0 < lam)
      have : (S / lam + 1) * lam = lam * (S / lam) + lam := by ring
      omega
    by_cases hbig : lam * S < b
    · set p := max 1 (min b (lam * S / N))
      have hp : 1 ≤ p := le_max_left 1 _
      obtain ⟨C, hCt, hCd, hCeval⟩ := dirtyFunc_direct_k0 hp f
      have hCt' : C.tCount ≤ 28 * N := hCt
      have hCd' : C.depth ≤ 32 * n ^ 2 + 44 * n + 8 * Nat.clog 2 p +
          2 * max ((b + p - 1) / p) N + 6 := hCd
      refine ⟨N + p * N, C, ?_, ?_, ?_, hCeval⟩
      · have hpN : p * N ≤ lam * S + N := by
          rcases le_or_gt (min b (lam * S / N)) 1 with h1 | hgt
          · rw [show p = 1 from max_eq_left h1, one_mul]; omega
          · rw [show p = min b (lam * S / N) from max_eq_right (by omega)]
            calc min b (lam * S / N) * N ≤ (lam * S / N) * N :=
                  Nat.mul_le_mul_right N (min_le_right _ _)
              _ ≤ lam * S := Nat.div_mul_le_self _ _
              _ ≤ lam * S + N := by omega
        have hN_lS : N ≤ lam * S := le_trans hN_S (Nat.le_mul_of_pos_left S hlam1)
        have h12 : 12 * lam * S = 12 * (lam * S) := by ring
        omega
      · omega
      · have hN_div : N ≤ S / lam + 2 := by
          have hNS : N * (lam * S) < N * b := Nat.mul_lt_mul_of_pos_left hbig hNpos
          have h1 : N * (lam * S) < (S + 1) * (S + 1) := by
            have : N * b = b * N := mul_comm N b; omega
          have h2 : N * lam ≤ S + 2 := by
            by_contra hc; push Not at hc
            have hmul : (S + 3) * S ≤ (N * lam) * S := Nat.mul_le_mul_right S (by omega)
            have h3 : (N * lam) * S = N * (lam * S) := by ring
            have h4 : (S + 1) * (S + 1) ≤ (S + 3) * S := by
              have : (S + 3) * S = S * S + 3 * S := by ring
              have : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by ring
              omega
            omega
          by_cases hlam2 : 2 ≤ lam
          · have hle : N * lam ≤ (S / lam + 2) * lam := by
              have : (S / lam + 2) * lam = (S / lam + 1) * lam + lam := by ring
              omega
            exact Nat.le_of_mul_le_mul_right hle (by omega)
          · have hlam_eq : lam = 1 := by omega
            subst hlam_eq; simp only [Nat.div_one]; exact le_trans hN_S (by omega)
        have hbp : (b + p - 1) / p ≤ 6 * (S / lam) + 6 := by
          have hp_ge : lam * S / N ≤ p := by
            have hle : lam * S / N ≤ b := le_trans (Nat.div_le_self _ _) (le_of_lt hbig)
            exact le_trans (by rw [min_eq_right hle]) (le_max_right 1 _)
          have h2p : lam * S ≤ 2 * p * N := by
            have h1 : lam * S ≤ (lam * S / N + 1) * N := by
              have := Nat.div_add_mod (lam * S) N
              have := Nat.mod_lt (lam * S) hNpos
              have : (lam * S / N + 1) * N = N * (lam * S / N) + N := by ring
              omega
            calc lam * S ≤ (lam * S / N + 1) * N := h1
              _ ≤ (2 * p) * N := Nat.mul_le_mul_right N (by omega)
              _ = 2 * p * N := by ring
          refine ceil_div_le_of_mul_le hp ?_
          have hstep1 : b * lam * S ≤ 6 * p * S * S := by
            calc b * lam * S = b * (lam * S) := by ring
              _ ≤ b * (2 * p * N) := Nat.mul_le_mul_left b h2p
              _ = 2 * p * (b * N) := by ring
              _ ≤ 2 * p * (3 * S * S) := Nat.mul_le_mul_left (2 * p) h3S
              _ = 6 * p * S * S := by ring
          have hstep2 : b * lam ≤ 6 * p * S := Nat.le_of_mul_le_mul_right hstep1 (by omega)
          have hstep3 : b * lam ≤ ((6 * (S / lam) + 6) * p) * lam := by
            calc b * lam ≤ 6 * p * S := hstep2
              _ ≤ 6 * p * ((S / lam + 1) * lam) := Nat.mul_le_mul_left (6 * p) hS_div
              _ = ((6 * (S / lam) + 6) * p) * lam := by ring
          exact Nat.le_of_mul_le_mul_right hstep3 (by omega)
        have hcl_p : Nat.clog 2 p ≤ Nat.clog 2 b :=
          Nat.clog_mono_right 2 (max_le hb (min_le_left _ _))
        have hmax_le : max ((b + p - 1) / p) N ≤ 6 * (S / lam) + 6 := max_le hbp (by omega)
        have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        omega
    · set p := max 1 (min b (lam * S / N))
      set q := max 1 (min N (lam * S / b))
      have hp : 1 ≤ p := le_max_left 1 _
      have hq : 1 ≤ q := le_max_left 1 _
      obtain ⟨C, hCt, hCd, hCeval⟩ := dirtyFunc_twoSided_k0 hp hq f
      have hCt' : C.tCount ≤ 28 * N := hCt
      have hCd' : C.depth ≤ 32 * n ^ 2 + 44 * n + 8 * Nat.clog 2 p +
          4 * max ((b + p - 1) / p) ((N + q - 1) / q) + 4 * Nat.clog 2 q + 12 := hCd
      refine ⟨N + p * N + q * b, C, ?_, ?_, ?_, hCeval⟩
      · have hpN : p * N ≤ lam * S + N := by
          rcases le_or_gt (min b (lam * S / N)) 1 with h1 | hgt
          · rw [show p = 1 from max_eq_left h1, one_mul]; omega
          · rw [show p = min b (lam * S / N) from max_eq_right (by omega)]
            calc min b (lam * S / N) * N ≤ (lam * S / N) * N :=
                  Nat.mul_le_mul_right N (min_le_right _ _)
              _ ≤ lam * S := Nat.div_mul_le_self _ _
              _ ≤ lam * S + N := by omega
        have hqb : q * b ≤ lam * S + b := by
          rcases le_or_gt (min N (lam * S / b)) 1 with h1 | hgt
          · rw [show q = 1 from max_eq_left h1, one_mul]; omega
          · rw [show q = min N (lam * S / b) from max_eq_right (by omega)]
            calc min N (lam * S / b) * b ≤ (lam * S / b) * b :=
                  Nat.mul_le_mul_right b (min_le_right _ _)
              _ ≤ lam * S := Nat.div_mul_le_self _ _
              _ ≤ lam * S + b := by omega
        have hN_lS : N ≤ lam * S := le_trans hN_S (Nat.le_mul_of_pos_left S hlam1)
        have h12 : 12 * lam * S = 12 * (lam * S) := by ring
        omega
      · omega
      · have hbp : (b + p - 1) / p ≤ 6 * (S / lam) + 6 := by
          by_cases hb_le : b ≤ lam * S / N
          · rw [show p = b by simp only [p]; rw [min_eq_left hb_le, max_eq_right hb]]
            have : (b + b - 1) / b ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hb]; omega
            omega
          · have hp_ge : lam * S / N ≤ p := by
              simp only [p]; rw [min_eq_right (by omega)]; exact le_max_right 1 _
            have h2p : lam * S ≤ 2 * p * N := by
              have h1 : lam * S ≤ (lam * S / N + 1) * N := by
                have := Nat.div_add_mod (lam * S) N
                have := Nat.mod_lt (lam * S) hNpos
                have : (lam * S / N + 1) * N = N * (lam * S / N) + N := by ring
                omega
              calc lam * S ≤ (lam * S / N + 1) * N := h1
                _ ≤ (2 * p) * N := Nat.mul_le_mul_right N (by omega)
                _ = 2 * p * N := by ring
            refine ceil_div_le_of_mul_le hp ?_
            have hstep1 : b * lam * S ≤ 6 * p * S * S := by
              calc b * lam * S = b * (lam * S) := by ring
                _ ≤ b * (2 * p * N) := Nat.mul_le_mul_left b h2p
                _ = 2 * p * (b * N) := by ring
                _ ≤ 2 * p * (3 * S * S) := Nat.mul_le_mul_left (2 * p) h3S
                _ = 6 * p * S * S := by ring
            have hstep2 : b * lam ≤ 6 * p * S := Nat.le_of_mul_le_mul_right hstep1 (by omega)
            have hstep3 : b * lam ≤ ((6 * (S / lam) + 6) * p) * lam := by
              calc b * lam ≤ 6 * p * S := hstep2
                _ ≤ 6 * p * ((S / lam + 1) * lam) := Nat.mul_le_mul_left (6 * p) hS_div
                _ = ((6 * (S / lam) + 6) * p) * lam := by ring
            exact Nat.le_of_mul_le_mul_right hstep3 (by omega)
        have hNq : (N + q - 1) / q ≤ 6 * (S / lam) + 6 := by
          by_cases hN_le : N ≤ lam * S / b
          · rw [show q = N by simp only [q]; rw [min_eq_left hN_le, max_eq_right hNpos]]
            have : (N + N - 1) / N ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hNpos]; omega
            omega
          · have hq_ge : lam * S / b ≤ q := by
              simp only [q]; rw [min_eq_right (by omega)]; exact le_max_right 1 _
            have h2q : lam * S ≤ 2 * q * b := by
              have h1 : lam * S ≤ (lam * S / b + 1) * b := by
                have := Nat.div_add_mod (lam * S) b
                have := Nat.mod_lt (lam * S) hb
                have : (lam * S / b + 1) * b = b * (lam * S / b) + b := by ring
                omega
              calc lam * S ≤ (lam * S / b + 1) * b := h1
                _ ≤ (2 * q) * b := Nat.mul_le_mul_right b (by omega)
                _ = 2 * q * b := by ring
            refine ceil_div_le_of_mul_le hq ?_
            have hstep1 : N * lam * S ≤ 6 * q * S * S := by
              calc N * lam * S = N * (lam * S) := by ring
                _ ≤ N * (2 * q * b) := Nat.mul_le_mul_left N h2q
                _ = 2 * q * (b * N) := by ring
                _ ≤ 2 * q * (3 * S * S) := Nat.mul_le_mul_left (2 * q) h3S
                _ = 6 * q * S * S := by ring
            have hstep2 : N * lam ≤ 6 * q * S := Nat.le_of_mul_le_mul_right hstep1 (by omega)
            have hstep3 : N * lam ≤ ((6 * (S / lam) + 6) * q) * lam := by
              calc N * lam ≤ 6 * q * S := hstep2
                _ ≤ 6 * q * ((S / lam + 1) * lam) := Nat.mul_le_mul_left (6 * q) hS_div
                _ = ((6 * (S / lam) + 6) * q) * lam := by ring
            exact Nat.le_of_mul_le_mul_right hstep3 (by omega)
        have hcl_p : Nat.clog 2 p ≤ Nat.clog 2 b :=
          Nat.clog_mono_right 2 (max_le hb (min_le_left _ _))
        have hcl_q : Nat.clog 2 q ≤ n :=
          le_trans (Nat.clog_mono_right 2 (max_le hNpos (min_le_left _ _)))
            (by rw [Nat.clog_pow 2 n (by norm_num)])
        have hmax_le : max ((b + p - 1) / p) ((N + q - 1) / q) ≤ 6 * (S / lam) + 6 :=
          max_le hbp hNq
        have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        omega

/-- Specialization of Repaired Theorem 2, Part 2 when `⌈log₂ b⌉ ≤ n²` (`b ≤ 2^{n²}`): recovers
the exact `O(√(bN) / λ + log² N)` depth bound of `main.tex:630`. -/
theorem theorem2_part2_poly_b {n b lam : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hlam1 : 1 ≤ lam) (hlam_le : lam ≤ Nat.sqrt (b * 2 ^ n))
    (hblog : Nat.clog 2 b ≤ n ^ 2) (f : (Fin n → Bool) → (Fin b → Bool)) :
    let N := 2 ^ n
    ∃ (dAnc : ℕ) (C : LayeredCircuit (n + b + dAnc)),
      dAnc ≤ 12 * lam * Nat.sqrt (b * N) ∧
      C.tCount ≤ 128 * Nat.sqrt (b * N) + 56 ∧
      C.depth ≤ 24 * (Nat.sqrt (b * N) / lam) + 116 * n ^ 2 + 220 * n + 80 ∧
      ∀ x : Fin (n + b + dAnc) → Bool, C.eval (ket x) = ket (fun w ↦
        if h : n ≤ w.1 ∧ w.1 < n + b then
          x w ^^ f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
        else x w) := by
  obtain ⟨dAnc, C, hd, ht, hdp, hev⟩ := theorem2_part2 hn hb hlam1 hlam_le f
  exact ⟨dAnc, C, hd, ht, by omega, hev⟩

end Papers.arxiv_1812_00954

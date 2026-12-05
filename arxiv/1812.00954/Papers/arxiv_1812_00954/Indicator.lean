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

public import Papers.arxiv_1812_00954.SelectSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C: Indicator Function Construction and Arbitrary Boolean Functions

This module formalizes Appendix C (`main.tex:591-651`) of Low, Kliuchnikov, and Schaeffer
(`arXiv:1812.00954`):

1. **Theorem 1 (`thm:indicator`, `main.tex:600-607`)**: Ancilla-free indicator-function circuit
   `|x⟩|y⟩ ↦ |x⟩|e^{(n)}(x) ⊕ y⟩` in depth `≤ 16 n² + 22 n + 1 = O(log² N)`, T-depth `≤ 8 n`,
   and T-count `≤ 14 (2^n - 1) = O(N)`, with zero ancillary qubits.
2. **Dirty-ancilla parallel linear-map CNOT circuit (`main.tex:639-641`)**: Pure Clifford (`0` T)
   circuit computing `|u⟩|v⟩|dirty⟩ ↦ |u⟩|v ⊕ A u⟩|dirty⟩` on a `B × M` Boolean matrix `A`, with
   `(p - 1) M + (if q = 1 then 0 else q * B)` dirty ancillas and depth
   `O(⌈B / p⌉ + ⌈M / q⌉ + log p + log q)`.
3. **Repaired Theorem 2 (`main.tex:623-650`)**: For any `f : (Fin n → Bool) → (Fin b → Bool)`
   (`N = 2^n`), both Part 1 (depth `O(log² N + log b)`, `O(bN)` dirty ancillas, `O(min(√(bN), N))`
   T-gates) and Part 2 (for any `1 ≤ λ ≤ √(bN)`, depth `O(√(bN)/λ + log² N + log b)`,
   `O(λ √(bN))` dirty ancillas, `O(√(bN))` T-gates), with zero clean ancillas.
4. **Light-cone depth lower bound & disproof of literal Theorem 2 Part 2 (`main.tex:630`)**:
   Proves `b ≤ 2 ^ C.depth` for any Clifford+T circuit broadcasting one input bit to `b` outputs,
   refuting the literal `O(√(bN)/λ + log² N)` bound (missing `+ log b`) at `n = 1, λ = √(2b)`.

## Main definitions

* `indicatorCircuit`: ancilla-free `|x⟩|y⟩ ↦ |x⟩|e^{(n)}(x) ⊕ y⟩` circuit.
* `dirtyLinearMapCircuit`, `dirtyLinearMapDirectCircuit`: `0`-T dirty-ancilla `v ↦ v ⊕ A u`
  circuits (two-sided `p × q` blocking and `q = 1` direct output accumulation).
* `booleanFuncCircuit`: dirty-ancilla circuit for arbitrary `f : (Fin n → Bool) → (Fin b → Bool)`.

## Main results

* `indicatorCircuit_tCount_le`, `indicatorCircuit_tDepth_le`, `indicatorCircuit_depth_le`,
  `indicatorCircuit_eval_ket`: Theorem 1 (`thm:indicator`).
* `dirtyLinearMapCircuit_eval_ket`, `dirtyLinearMapCircuit_tCount`,
  `dirtyLinearMapCircuit_depth_le`: `0`-T parallel dirty-ancilla linear map.
* `theorem2_part1`, `theorem2_part2`: Repaired Theorem 2 Parts 1 & 2.
* `lightCone_broadcast_depth_lower_bound`, `theorem2_part2_literal_disproof`:
  light-cone depth lower bound and public disproof of literal `main.tex:630` without `+ log b`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-! ### Theorem 1 (`thm:indicator`, `main.tex:600-607`) -/

/-- The `n`-bit indicator function `e^{(n)}(x)` (`main.tex:596`): `true` at position
`bitsToNat x` and `false` elsewhere. -/
def indicatorVec {n : ℕ} (x : Fin n → Bool) (r : Fin (2 ^ n)) : Bool :=
  decide (r.1 = bitsToNat x)

/-- Ancilla-free indicator-function circuit (`thm:indicator`, `main.tex:600-607`):
`S† · X(reg 0) · S` where `S = swapNetworkExact W` at register width `b = 1`.
Uses zero ancillas, `≤ 14(N - 1)` T-gates, T-depth `≤ 8n`, and depth `≤ 16n² + 22n + 1`. -/
def indicatorCircuit {m n : ℕ} (W : SwapNetworkWires m n (2 ^ n) 1) : LayeredCircuit m :=
  LayeredCircuit.appendList
    [swapNetworkExact W,
     LayeredCircuit.single (CliffordTGate.x (W.regs ⟨0, by positivity⟩ 0)),
     (swapNetworkExact W).dagger]

theorem indicatorCircuit_tCount_le {m n : ℕ} (W : SwapNetworkWires m n (2 ^ n) 1) :
    (indicatorCircuit W).tCount ≤ 14 * (2 ^ n - 1) := by
  simp only [indicatorCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_dagger]
  have hS := swapNetworkExact_tCount_le W (Nat.one_le_pow n 2 (by norm_num)) le_rfl
  change (swapNetworkExact W).tCount + (0 + ((swapNetworkExact W).tCount + 0)) ≤ _
  omega

theorem indicatorCircuit_tDepth_le {m n : ℕ} (W : SwapNetworkWires m n (2 ^ n) 1) :
    (indicatorCircuit W).tDepth ≤ 8 * n := by
  simp only [indicatorCircuit, LayeredCircuit.tDepth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tDepth_single, LayeredCircuit.tDepth_dagger]
  have hS := swapNetworkExact_tDepth_le W
  change (swapNetworkExact W).tDepth + (0 + ((swapNetworkExact W).tDepth + 0)) ≤ _
  omega

/-- Auxiliary upper bound `cnotOptDepth (2^n) ≤ 2 * n` for `n ≥ 1`. -/
theorem cnotOptDepth_pow_le {n : ℕ} (hn : 1 ≤ n) : cnotOptDepth (2 ^ n) ≤ 2 * n := by
  refine cnotOptDepth_le_of_le ?_
  rw [cnotMaxTargets_even]
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- General bound `cnotOptDepth K ≤ 2 * Nat.clog 2 K + 1`. -/
theorem cnotOptDepth_le_two_clog (K : ℕ) : cnotOptDepth K ≤ 2 * Nat.clog 2 K + 1 := by
  refine cnotOptDepth_le_of_le ?_
  calc K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by norm_num) K
    _ ≤ cnotMaxTargets (2 * Nat.clog 2 K + 1) := by
        rw [cnotMaxTargets_odd]
        have hpos : 1 ≤ 2 ^ Nat.clog 2 K := Nat.one_le_pow _ 2 (by norm_num)
        omega

theorem indicatorCircuit_depth_le {m n : ℕ} (W : SwapNetworkWires m n (2 ^ n) 1) :
    (indicatorCircuit W).depth ≤ 16 * n ^ 2 + 22 * n + 1 := by
  simp only [indicatorCircuit, LayeredCircuit.depth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.depth_single, LayeredCircuit.depth_dagger]
  have hS := swapNetworkExact_depth_le W
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hS ⊢; omega
  · have hc : cnotOptDepth (2 ^ n * 1) ≤ 2 * n := by simpa using cnotOptDepth_pow_le hn
    have hS' : (swapNetworkExact W).depth ≤ n * (4 * (2 * n) + 11) :=
      le_trans hS (Nat.mul_le_mul_left n (by omega))
    have hsq : 2 * (n * (4 * (2 * n) + 11)) + 1 = 16 * n ^ 2 + 22 * n + 1 := by ring
    omega

/-- Single-stage `swapRegsMap` acts as a wire involution controlled only by `ctrl`. -/
private theorem swapRegsMap_perm {m k : ℕ} (W : SwapRegWires m k) (b : Bool) :
    ∃ perm : Fin m ≃ Fin m,
      perm W.ctrl = W.ctrl ∧
      ∀ z : Fin m → Bool, z W.ctrl = b →
        swapRegsMap W.ctrl W.regA W.regB z = z ∘ perm := by
  by_cases hb : b
  · subst hb
    let f : Fin m → Fin m := fun q ↦
      if hA : ∃ i : Fin k, W.regA i = q then W.regB hA.choose
      else if hB : ∃ i : Fin k, W.regB i = q then W.regA hB.choose
      else q
    have hinv : Function.Involutive f := by
      intro q
      by_cases hA : ∃ i : Fin k, W.regA i = q
      · obtain ⟨i, rfl⟩ := hA
        have h1 : ∃ j : Fin k, W.regA j = W.regA i := ⟨i, rfl⟩
        have hnA : ¬∃ j : Fin k, W.regA j = W.regB i := fun ⟨j, hj⟩ ↦ W.disjAB j i hj
        have h2 : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
        simp only [f, h1, ↓reduceDIte, W.injA h1.choose_spec, hnA, h2, W.injB h2.choose_spec]
      · by_cases hB : ∃ i : Fin k, W.regB i = q
        · obtain ⟨i, rfl⟩ := hB
          have h1 : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
          have h2 : ∃ j : Fin k, W.regA j = W.regA i := ⟨i, rfl⟩
          simp only [f, hA, h1, ↓reduceDIte, W.injB h1.choose_spec, h2, W.injA h2.choose_spec]
        · simp only [f, hA, hB, ↓reduceDIte]
    refine ⟨hinv.toPerm, ?_, fun z hz ↦ ?_⟩
    · have hnA : ¬∃ i : Fin k, W.regA i = W.ctrl := fun ⟨i, hi⟩ ↦ W.ctrlA i hi.symm
      have hnB : ¬∃ i : Fin k, W.regB i = W.ctrl := fun ⟨i, hi⟩ ↦ W.ctrlB i hi.symm
      simp [f, hnA, hnB]
    · funext q
      simp only [swapRegsMap_apply, hz, ↓reduceIte, Function.comp_apply,
        Function.Involutive.coe_toPerm, f]
      split_ifs <;> rfl
  · refine ⟨Equiv.refl _, rfl, fun z hz ↦ ?_⟩
    have hbf : b = false := Bool.eq_false_iff.mpr hb
    subst hbf; funext q; simp [swapRegsMap_apply, hz]

/-- On states sharing index bits `xIdx`, `swapNetworkExact W` acts by precomposing with a single
wire bijection `π : Fin m ≃ Fin m`. -/
private theorem swapNetworkExact_perm {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (xIdx : Fin k → Bool) :
    ∃ perm : Fin m ≃ Fin m,
      (∀ j : Fin k, perm (W.idx j) = W.idx j) ∧
      ∀ z : Fin m → Bool, (∀ j : Fin k, z (W.idx j) = xIdx j) →
        (swapNetworkExact W).eval (ket z) = ket (z ∘ perm) := by
  have hfold : ∀ (js : List (Fin k)),
      ∃ perm : Fin m ≃ Fin m,
        (∀ j : Fin k, perm (W.idx j) = W.idx j) ∧
        ∀ z : Fin m → Bool, (∀ j : Fin k, z (W.idx j) = xIdx j) →
          (js.map fun j ↦ swapRegLog (W.stageWires j)).foldl (fun φ C ↦ C.eval φ) (ket z) =
            ket (z ∘ perm) := by
    intro js
    induction js with
    | nil => exact ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    | cons j js ih =>
      obtain ⟨π₁, _, hπ₁⟩ := swapRegsMap_perm (W.stageWires j) (xIdx j)
      have hπ₁_idx : ∀ j' : Fin k, π₁ (W.idx j') = W.idx j' := by
        intro j'
        have h0 := congrFun (hπ₁ (fun q ↦ if q = W.idx j then xIdx j else decide (q = W.idx j'))
          (by simp)) (W.idx j')
        have hconst : swapRegsMap (W.stageWires j).ctrl (W.stageWires j).regA
            (W.stageWires j).regB (fun q ↦ if q = W.idx j then xIdx j else decide (q = W.idx j'))
            (W.idx j') = (fun q ↦ if q = W.idx j then xIdx j else decide (q = W.idx j'))
            (W.idx j') := by
          have hnA : ¬∃ p, (W.stageWires j).regA p = W.idx j' :=
            fun ⟨p, hp⟩ ↦ W.disjIdxRegs j' _ _ hp.symm
          have hnB : ¬∃ p, (W.stageWires j).regB p = W.idx j' :=
            fun ⟨p, hp⟩ ↦ W.disjIdxRegs j' _ _ hp.symm
          simp [swapRegsMap_apply, hnA, hnB]
        rw [hconst] at h0
        by_cases hjj' : j' = j
        · subst hjj'
          have h1 := congrFun (hπ₁ (fun q ↦ if q = W.idx j' then xIdx j' else !xIdx j')
            (by simp)) (W.idx j')
          have hconst1 : swapRegsMap (W.stageWires j').ctrl (W.stageWires j').regA
              (W.stageWires j').regB (fun q ↦ if q = W.idx j' then xIdx j' else !xIdx j')
              (W.idx j') = xIdx j' := by
            have hnA : ¬∃ p, (W.stageWires j').regA p = W.idx j' :=
              fun ⟨p, hp⟩ ↦ W.disjIdxRegs j' _ _ hp.symm
            have hnB : ¬∃ p, (W.stageWires j').regB p = W.idx j' :=
              fun ⟨p, hp⟩ ↦ W.disjIdxRegs j' _ _ hp.symm
            simp [swapRegsMap_apply, hnA, hnB]
          rw [hconst1] at h1
          by_contra hne
          simp only [Function.comp_apply, ite_eq_right_of_eq_false _ _ (eq_false hne)] at h1
          cases hx : xIdx j' <;> simp [hx] at h1
        · have hne : W.idx j' ≠ W.idx j := fun h ↦ hjj' (W.injIdx h)
          by_cases hpi : π₁ (W.idx j') = W.idx j
          · exfalso
            have h1 := congrFun (hπ₁ (fun q ↦ if q = W.idx j then xIdx j else !xIdx j)
              (by simp)) (W.idx j')
            have hconst1 : swapRegsMap (W.stageWires j).ctrl (W.stageWires j).regA
                (W.stageWires j).regB (fun q ↦ if q = W.idx j then xIdx j else !xIdx j)
                (W.idx j') = !xIdx j := by
              have hnA : ¬∃ p, (W.stageWires j).regA p = W.idx j' :=
                fun ⟨p, hp⟩ ↦ W.disjIdxRegs j' _ _ hp.symm
              have hnB : ¬∃ p, (W.stageWires j).regB p = W.idx j' :=
                fun ⟨p, hp⟩ ↦ W.disjIdxRegs j' _ _ hp.symm
              simp [swapRegsMap_apply, hnA, hnB, hne]
            rw [hconst1] at h1
            simp only [Function.comp_apply, hpi, ↓reduceIte] at h1
            cases hx : xIdx j <;> simp [hx] at h1
          · simp only [Function.comp_apply, ite_eq_right_of_eq_false _ _ (eq_false hne),
              ite_eq_right_of_eq_false _ _ (eq_false hpi), decide_true,
              Bool.true_eq, decide_eq_true_eq] at h0
            exact h0
      obtain ⟨π₂, hπ₂_idx, hπ₂⟩ := ih
      refine ⟨π₂.trans π₁, fun j' ↦ by simp [hπ₂_idx j', hπ₁_idx j'], fun z hz ↦ ?_⟩
      simp only [List.map_cons, List.foldl_cons, swapRegLog_eval_ket]
      have hctrl : z (W.stageWires j).ctrl = xIdx j := hz j
      rw [hπ₁ z hctrl]
      have hz' : ∀ j' : Fin k, (z ∘ π₁) (W.idx j') = xIdx j' := fun j' ↦ by
        simp [Function.comp_apply, hπ₁_idx j', hz j']
      rw [hπ₂ (z ∘ π₁) hz']
      rfl
  obtain ⟨perm, hidx, hev⟩ := hfold (List.finRange k)
  exact ⟨perm, hidx, fun z hz ↦ by
    simpa [swapNetworkExact_eval] using hev z hz⟩

/-- Theorem 1 (`thm:indicator`, `main.tex:600-607`): exact ancilla-free action of
`indicatorCircuit W` on every computational basis state `|x⟩|y⟩`: flips `W.regs r 0` iff
`r = bitsToNat (x ∘ W.idx)`, preserving all index qubits and all external wires untouched. -/
theorem indicatorCircuit_eval_ket {m n : ℕ} (W : SwapNetworkWires m n (2 ^ n) 1)
    (x : Fin m → Bool) :
    (indicatorCircuit W).eval (ket x) =
      ket (fun q ↦ if h : ∃ r : Fin (2 ^ n), W.regs r 0 = q then
        x q ^^ indicatorVec (fun j ↦ x (W.idx j)) h.choose else x q) := by
  set xIdx : Fin n → Bool := fun j ↦ x (W.idx j)
  set r₀ : Fin (2 ^ n) := ⟨bitsToNat xIdx, bitsToNat_lt xIdx⟩
  obtain ⟨perm, hπ_idx, hπ_eval⟩ := swapNetworkExact_perm W xIdx
  have hπ_zero : perm (W.regs ⟨0, by positivity⟩ 0) = W.regs r₀ 0 := by
    obtain ⟨y, hy_eq, _, _, hy_reg⟩ := swapNetworkExact_eval_ket W
      (fun q ↦ if h : ∃ j : Fin n, W.idx j = q then xIdx h.choose
        else decide (q = W.regs r₀ 0))
    have htest_idx : ∀ j : Fin n, (fun q ↦ if h : ∃ j : Fin n, W.idx j = q then xIdx h.choose
        else decide (q = W.regs r₀ 0)) (W.idx j) = xIdx j := fun j ↦ by
      have hex : ∃ j' : Fin n, W.idx j' = W.idx j := ⟨j, rfl⟩
      simp [hex, W.injIdx hex.choose_spec]
    have h1 := (hπ_eval _ htest_idx).symm.trans hy_eq
    have hy_fun : y = (fun q ↦ if h : ∃ j : Fin n, W.idx j = q then xIdx h.choose
        else decide (q = W.regs r₀ 0)) ∘ perm := by
      by_contra hne
      have h0 := congrArg (fun φ : Qubits m ↦ φ.ofLp y) h1
      rw [ket_apply, ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_right_of_eq_false _ _ (eq_false hne)] at h0
      norm_num at h0
    have hval := hy_reg (by
      have : bitsToNat (fun j ↦ (fun q ↦ if h : ∃ j : Fin n, W.idx j = q then xIdx h.choose
          else decide (q = W.regs r₀ 0)) (W.idx j)) = r₀.1 :=
        congrArg bitsToNat (funext htest_idx)
      rw [this]; exact r₀.2) 0
    have hidx_eq : (⟨bitsToNat (fun j ↦ (fun q ↦ if h : ∃ j : Fin n, W.idx j = q then xIdx h.choose
        else decide (q = W.regs r₀ 0)) (W.idx j)), bitsToNat_lt _⟩ : Fin (2 ^ n)) = r₀ :=
      Fin.ext (congrArg bitsToNat (funext htest_idx))
    rw [hy_fun, hidx_eq] at hval
    have hnidx1 : ¬∃ j : Fin n, W.idx j = W.regs r₀ 0 :=
      fun ⟨j, hj⟩ ↦ W.disjIdxRegs j r₀ 0 hj
    have hnidx2 : ¬∃ j : Fin n, W.idx j = perm (W.regs ⟨0, by positivity⟩ 0) := by
      rintro ⟨j, hj⟩
      have := perm.injective ((hπ_idx j).trans hj)
      exact W.disjIdxRegs j _ 0 this
    simp only [Function.comp_apply, hnidx1, hnidx2, ↓reduceDIte, decide_true,
      decide_eq_true_eq] at hval
    exact hval
  set x' : Fin m → Bool := Function.update x (W.regs r₀ 0) (!x (W.regs r₀ 0))
  have hx'_idx : ∀ j : Fin n, x' (W.idx j) = xIdx j := fun j ↦ by
    simp [x', xIdx, Function.update_of_ne (W.disjIdxRegs j r₀ 0)]
  have hX_comm : (LayeredCircuit.single (CliffordTGate.x (W.regs ⟨0, by positivity⟩ 0))).eval
      (ket (x ∘ perm)) = ket (x' ∘ perm) := by
    rw [LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
    congr 1; funext q
    by_cases hq : q = W.regs ⟨0, by positivity⟩ 0
    · subst hq
      simp only [Function.comp_apply, Function.update_self, x', hπ_zero]
    · have hne : perm q ≠ W.regs r₀ 0 := fun h ↦ hq (perm.injective (h.trans hπ_zero.symm))
      simp only [Function.comp_apply, Function.update_of_ne hq, x', Function.update_of_ne hne]
  simp only [indicatorCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  rw [hπ_eval x (fun _ ↦ rfl), hX_comm, ← hπ_eval x' hx'_idx, LayeredCircuit.eval_dagger_eval]
  congr 1; funext q
  by_cases hq : ∃ r : Fin (2 ^ n), W.regs r 0 = q
  · obtain ⟨r, rfl⟩ := hq
    have h1 : ∃ r' : Fin (2 ^ n), W.regs r' 0 = W.regs r 0 := ⟨r, rfl⟩
    have hc : h1.choose = r := (W.injRegs _ _ _ _ h1.choose_spec).1
    simp only [h1, ↓reduceDIte, hc, indicatorVec, x']
    by_cases hr : r = r₀
    · subst hr; simp [r₀]
    · have hne : W.regs r 0 ≠ W.regs r₀ 0 := fun h ↦ hr (W.injRegs _ _ _ _ h).1
      have hne_val : r.1 ≠ bitsToNat xIdx := fun h ↦ hr (Fin.ext h)
      simp [Function.update_of_ne hne, hne_val]
  · have hne : q ≠ W.regs r₀ 0 := fun h ↦ hq ⟨r₀, h.symm⟩
    simp [x', hq, Function.update_of_ne hne]

/-! ### `0`-T dirty-ancilla parallel linear-map CNOT circuit (`main.tex:639-641`) -/

/-- `0`-T logarithmic-depth parity-into-target gadget: `H_all · cnotFanoutOpt(tgt, srcs) · H_all`.
XORs the parity `⊕_{s ∈ srcs} x s` into `tgt` in depth `≤ cnotOptDepth srcs.length + 2`, leaving
all `srcs` and external wires unchanged (`main.tex:639`). -/
@[expose] def parityFaninCircuit {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) : LayeredCircuit m :=
  let hLayer : LayeredCircuit m :=
    LayeredCircuit.ofLayer ((tgt :: srcs).map CliffordTGate.h) (by
      rw [List.pairwise_map]
      refine (List.nodup_cons.mpr ⟨htgt, hnd⟩).imp_of_mem fun {a b} _ _ hab ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hq1 hq2
      exact hab (hq1.symm.trans hq2))
  LayeredCircuit.appendList [hLayer, cnotFanoutOpt tgt srcs hnd htgt, hLayer]

theorem parityFaninCircuit_eval_eq_of_fanout {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) (C : LayeredCircuit m)
    (hC : ∀ ψ : Qubits m, C.eval ψ = (cnotFanoutOpt tgt srcs hnd htgt).eval ψ) (ψ : Qubits m) :
    let hLayer : LayeredCircuit m :=
      LayeredCircuit.ofLayer ((tgt :: srcs).map CliffordTGate.h) (by
        rw [List.pairwise_map]
        refine (List.nodup_cons.mpr ⟨htgt, hnd⟩).imp_of_mem fun {a b} _ _ hab ↦ ?_
        rw [Finset.disjoint_left]; intro q hq1 hq2
        simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hq1 hq2
        exact hab (hq1.symm.trans hq2))
    (LayeredCircuit.appendList [hLayer, C, hLayer]).eval ψ =
      (parityFaninCircuit tgt srcs hnd htgt).eval ψ := by
  intro hLayer
  simp only [parityFaninCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil, hC]
  rfl

theorem parityFaninCircuit_tCount {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) :
    (parityFaninCircuit tgt srcs hnd htgt).tCount = 0 := by
  have h0 : (((tgt :: srcs).map CliffordTGate.h).filter CliffordTGate.isT).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; simp
  simp only [parityFaninCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, cnotFanoutOpt_tCount, LayeredCircuit.tCount_ofLayer]
  rw [show (CliffordTGate.h tgt :: srcs.map CliffordTGate.h) =
      (tgt :: srcs).map CliffordTGate.h from rfl, h0]
  simp

theorem parityFaninCircuit_depth_le {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) :
    (parityFaninCircuit tgt srcs hnd htgt).depth ≤ cnotOptDepth srcs.length + 2 := by
  simp only [parityFaninCircuit, LayeredCircuit.depth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.depth_ofLayer]
  have hf := cnotFanoutOpt_depth_le tgt srcs hnd htgt
  omega

/-- Exact action of `parityFaninCircuit`: XORs `srcs.foldl (fun acc s ↦ acc ^^ x s) false`
into `tgt`, leaving all other wires unchanged. -/
theorem parityFaninCircuit_eval_ket {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) (x : Fin m → Bool) :
    (parityFaninCircuit tgt srcs hnd htgt).eval (ket x) =
      ket (Function.update x tgt (srcs.foldl (fun acc s ↦ acc ^^ x s) (x tgt))) := by
  -- Proof via H · CNOT(tgt, s) · H = CNOT(s, tgt) and matrix identity of cnotFanoutOpt!
  let hLayer : LayeredCircuit m :=
    LayeredCircuit.ofLayer ((tgt :: srcs).map CliffordTGate.h) (by
      rw [List.pairwise_map]
      refine (List.nodup_cons.mpr ⟨htgt, hnd⟩).imp_of_mem fun {a b} _ _ hab ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hq1 hq2
      exact hab (hq1.symm.trans hq2))
  -- Step 1: evaluate H_S (ket z) explicitly as uniform superposition over flips on S = tgt :: srcs
  have hH_eval : ∀ (S : List (Fin m)), S.Nodup → ∀ z : Fin m → Bool,
      Circuit.eval ((S.map CliffordTGate.h).map CliffordTGate.toPlacedGate) (ket z) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ S.length) •
          ∑ y : Fin m → Bool,
            (if ∀ q, q ∉ S → y q = z q then
              (if (S.filter (fun q ↦ z q && y q)).length % 2 = 1 then (-1 : ℂ) else 1)
            else 0) • ket y := by
    intro S hS
    induction S with
    | nil =>
      intro z
      simp only [List.map_nil, Circuit.eval_nil, List.length_nil, pow_zero, one_smul,
        List.not_mem_nil, not_false_eq_true, forall_const, List.filter_nil, Nat.zero_mod,
        Nat.zero_ne_one, ↓reduceIte]
      rw [Finset.sum_eq_single z]
      · simp
      · intro y _ hy
        have hneq : ¬(∀ q, y q = z q) := fun h ↦ hy (funext h)
        simp [hneq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | cons a as ih =>
      intro z
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hS
      simp only [List.map_cons, Circuit.eval_cons, CliffordTGate.eval_h_ket, map_smul, map_add,
        ih has_nd, List.length_cons, pow_succ]
      rw [smul_comm (if z a then (-1 : ℂ) else 1) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ as.length),
        ← smul_add, smul_smul, mul_comm ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ))]
      congr 1
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [smul_smul, ← add_smul]
      congr 1
      by_cases hoff : ∀ q, q ∉ a :: as → y q = z q
      · have hoff_as0 : (∀ q, q ∉ as → y q = Function.update z a false q) ↔ y a = false := by
          constructor
          · intro h; simpa using h a ha_not
          · intro hya q hq
            by_cases hqa : q = a
            · subst hqa; simp [hya]
            · simp [Function.update_of_ne hqa, hoff q (by simp [hqa, hq])]
        have hoff_as1 : (∀ q, q ∉ as → y q = Function.update z a true q) ↔ y a = true := by
          constructor
          · intro h; simpa using h a ha_not
          · intro hya q hq
            by_cases hqa : q = a
            · subst hqa; simp [hya]
            · simp [Function.update_of_ne hqa, hoff q (by simp [hqa, hq])]
        have hfilt_eq : ∀ b : Bool,
            (as.filter fun q ↦ Function.update z a b q && y q) =
              as.filter (fun q ↦ z q && y q) := fun b ↦
          List.filter_congr fun q hq ↦ by
            have hne : q ≠ a := fun h ↦ ha_not (h ▸ hq)
            simp [Function.update_of_ne hne]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
        simp only [hoff_as0, hoff_as1, hfilt_eq, List.filter_cons]
        cases hya : y a <;> cases hza : z a
        · simp
        · simp
        · simp
        · simp only [Bool.true_eq_false, Bool.and_true, ↓reduceIte, zero_add, neg_one_mul,
            List.length_cons]
          split_ifs <;> first | (norm_num; done) | omega
      · have hnot0 : ¬∀ q, q ∉ as → y q = Function.update z a false q := by
          intro h; apply hoff; intro q hq
          have hqa : q ≠ a := fun e ↦ hq (e ▸ List.mem_cons_self ..)
          have hqas : q ∉ as := fun e ↦ hq (List.mem_cons_of_mem _ e)
          simpa [Function.update_of_ne hqa] using h q hqas
        have hnot1 : ¬∀ q, q ∉ as → y q = Function.update z a true q := by
          intro h; apply hoff; intro q hq
          have hqa : q ≠ a := fun e ↦ hq (e ▸ List.mem_cons_self ..)
          have hqas : q ∉ as := fun e ↦ hq (List.mem_cons_of_mem _ e)
          simpa [Function.update_of_ne hqa] using h q hqas
        rw [ite_eq_right_of_eq_false _ _ (eq_false hoff),
          ite_eq_right_of_eq_false _ _ (eq_false hnot0),
          ite_eq_right_of_eq_false _ _ (eq_false hnot1)]
        simp
  -- Step 2: compute ⟨y | H · Fanout · H | x⟩ directly by orthogonality!
  have hH_mat : ∀ z : Fin m → Bool, hLayer.eval (ket z) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (tgt :: srcs).length) •
        ∑ y : Fin m → Bool,
          (if ∀ q, q ∉ tgt :: srcs → y q = z q then
            (if ((tgt :: srcs).filter (fun q ↦ z q && y q)).length % 2 = 1 then (-1 : ℂ) else 1)
          else 0) • ket y := fun z ↦ by
    simpa [hLayer, LayeredCircuit.eval_ofLayer] using
      hH_eval (tgt :: srcs) (List.nodup_cons.mpr ⟨htgt, hnd⟩) z
  -- Check equality on every basis amplitude ⟨y | LHS⟩ = ⟨y | RHS⟩ using H = H†!
  set x' : Fin m → Bool := Function.update x tgt (srcs.foldl (fun acc s ↦ acc ^^ x s) (x tgt))
  have hH_fanout : (cnotFanoutOpt tgt srcs hnd htgt).eval (hLayer.eval (ket x)) =
      hLayer.eval (ket x') := by
    rw [hH_mat x, hH_mat x', map_smul, map_sum]
    congr 1
    -- Bijection on Fin m → Bool given by fanoutMap tgt srcs (involutive!)
    have hfan_inv : Function.Involutive (fanoutMap tgt srcs) := by
      intro z; funext q
      simp only [fanoutMap_apply, htgt, ↓reduceIte]
      split_ifs <;> simp
    let hfan_bij := hfan_inv.toPerm
    conv_rhs => rw [← Equiv.sum_comp hfan_bij]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, cnotFanoutOpt_eval_ket]
    have hfb : hfan_bij y = fanoutMap tgt srcs y := rfl
    rw [hfb]
    congr 1
    have hoff_iff : (∀ q, q ∉ tgt :: srcs → y q = x q) ↔
        (∀ q, q ∉ tgt :: srcs → fanoutMap tgt srcs y q = x' q) := by
      constructor <;> intro h q hq
      · have hqt : q ≠ tgt := fun e ↦ hq (e ▸ List.mem_cons_self ..)
        have hqs : q ∉ srcs := fun e ↦ hq (List.mem_cons_of_mem _ e)
        simp [fanoutMap_apply, hqs, x', Function.update_of_ne hqt, h q hq]
      · have hqt : q ≠ tgt := fun e ↦ hq (e ▸ List.mem_cons_self ..)
        have hqs : q ∉ srcs := fun e ↦ hq (List.mem_cons_of_mem _ e)
        simpa [fanoutMap_apply, hqs, x', Function.update_of_ne hqt] using h q hq
    by_cases hoff : ∀ q, q ∉ tgt :: srcs → y q = x q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff),
        ite_eq_left_of_eq_true _ _ (eq_true (hoff_iff.mp hoff))]
      -- Compare parities mod 2 of (x, y) and (x', fanoutMap tgt srcs y) on tgt :: srcs!
      have hpar : ∀ (ls : List (Fin m)) (b0 : Bool), tgt ∉ ls →
          ((ls.filter fun q ↦ x q && y q).length + (if b0 && y tgt then 1 else 0)) % 2 =
          ((ls.filter fun q ↦ x q && (y q ^^ y tgt)).length +
            (if (ls.foldl (fun acc s ↦ acc ^^ x s) b0) && y tgt then 1 else 0)) % 2 := by
        intro ls
        induction ls with
        | nil => intro b0 _; simp
        | cons s ss ih =>
          intro b0 hs_not
          have hss : tgt ∉ ss := fun h ↦ hs_not (List.mem_cons_of_mem _ h)
          have hrec := ih (b0 ^^ x s) hss
          simp only [List.filter_cons, List.foldl_cons]
          rcases Bool.eq_false_or_eq_true (x s) with hxs | hxs <;>
            rcases Bool.eq_false_or_eq_true (y s) with hys | hys <;>
            rcases Bool.eq_false_or_eq_true (y tgt) with hyt | hyt <;>
            cases b0 <;>
            simp only [hxs, hys, hyt, Bool.and_false, Bool.and_true,
              Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] at hrec ⊢ <;> omega
      have hfilt_x' : (srcs.filter fun q ↦ x' q && fanoutMap tgt srcs y q) =
          srcs.filter (fun q ↦ x q && (y q ^^ y tgt)) :=
        List.filter_congr fun q hq ↦ by
          have hqt : q ≠ tgt := fun e ↦ htgt (e ▸ hq)
          simp [x', Function.update_of_ne hqt, fanoutMap_apply, hq]
      have hpar0 := hpar srcs (x tgt) htgt
      have h1 : ((tgt :: srcs).filter fun q ↦ x q && y q).length % 2 =
          ((srcs.filter fun q ↦ x q && y q).length + if x tgt && y tgt then 1 else 0) % 2 := by
        simp only [List.filter_cons]; cases x tgt && y tgt <;> simp [add_comm]
      have h2 : ((tgt :: srcs).filter fun q ↦ x' q && fanoutMap tgt srcs y q).length % 2 =
          ((srcs.filter fun q ↦ x q && (y q ^^ y tgt)).length +
            if (srcs.foldl (fun acc s ↦ acc ^^ x s) (x tgt)) && y tgt then 1 else 0) % 2 := by
        rw [List.filter_cons, hfilt_x']
        simp only [x', Function.update_self, fanoutMap_apply, htgt, ↓reduceIte]
        cases (srcs.foldl (fun acc s ↦ acc ^^ x s) (x tgt)) && y tgt <;> simp [add_comm]
      rw [h1, h2, hpar0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hoff (hoff_iff.mpr h)))]
  have hH_sq : hLayer.eval (hLayer.eval (ket x')) = ket x' := by
    have hH1_sq : ∀ (q : Fin m) (φ : Qubits m),
        (LayeredCircuit.single (CliffordTGate.h q)).eval
          ((LayeredCircuit.single (CliffordTGate.h q)).eval φ) = φ := by
      intro q φ
      have hket : ∀ z : Fin m → Bool,
          (LayeredCircuit.single (CliffordTGate.h q)).eval
            ((LayeredCircuit.single (CliffordTGate.h q)).eval (ket z)) = ket z := by
        intro z
        have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        simp only [LayeredCircuit.eval_single, CliffordTGate.eval_h_ket, map_smul, map_add,
          Function.update_self, Function.update_idem, smul_smul]
        ext y
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
          smul_eq_mul, Bool.false_eq_true, ↓reduceIte, one_smul]
        cases hzq : z q
        · have h0 : Function.update z q false = z := Function.update_eq_self_iff.mpr hzq.symm
          rw [h0]
          by_cases hy : y = z
          · subst hy
            have hne : y ≠ Function.update y q true := fun h ↦ by
              have := congrFun h q; simp [hzq] at this
            simp only [↓reduceIte, hne, Complex.ofReal_inv, Bool.false_eq_true, mul_one, mul_zero,
              add_zero]
            linear_combination hsq
          · by_cases hy1 : y = Function.update z q true
            · subst hy1; simp [hy]
            · simp [hy, hy1]
        · have h1 : Function.update z q true = z := Function.update_eq_self_iff.mpr hzq.symm
          rw [h1]
          by_cases hy : y = z
          · subst hy
            have hne : y ≠ Function.update y q false := fun h ↦ by
              have := congrFun h q; simp [hzq] at this
            simp only [↓reduceIte, hne, Complex.ofReal_inv, mul_one, zero_add]
            linear_combination hsq
          · by_cases hy0 : y = Function.update z q false
            · subst hy0; simp [hy]
            · simp [hy, hy0]
      have hexp : φ = ∑ z : Fin m → Bool, φ.ofLp z • ket z := by ext y; simp [ket_apply]
      rw [hexp, map_sum, map_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, map_smul, hket z]
    have hH_list : ∀ (S : List (Fin m)), S.Nodup → ∀ φ : Qubits m,
        Circuit.eval ((S.map CliffordTGate.h).map CliffordTGate.toPlacedGate)
          (Circuit.eval ((S.map CliffordTGate.h).map CliffordTGate.toPlacedGate) φ) = φ := by
      intro S hS
      induction S with
      | nil => intro φ; simp
      | cons a as ih =>
        intro φ
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hS
        simp only [List.map_cons, Circuit.eval_cons]
        have hcomm : ∀ ψ : Qubits m,
            Circuit.eval ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate)
              ((CliffordTGate.h a).toPlacedGate.eval ψ) =
            (CliffordTGate.h a).toPlacedGate.eval
              (Circuit.eval ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate) ψ) := by
          intro ψ
          have hm : Circuit.matrix ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate) *
              (CliffordTGate.h a).toPlacedGate.matrix =
              (CliffordTGate.h a).toPlacedGate.matrix *
              Circuit.matrix ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate) := by
            clear ih hS has_nd φ ψ
            induction as with
            | nil => simp
            | cons b bs ihb =>
              have hba : a ≠ b := fun h ↦ ha_not (h ▸ List.mem_cons_self ..)
              have hbs : a ∉ bs := fun h ↦ ha_not (List.mem_cons_of_mem _ h)
              have hdisj : Disjoint (CliffordTGate.h b).wireSet (CliffordTGate.h a).wireSet := by
                simp [hba.symm]
              simp only [List.map_cons, Circuit.matrix_cons]
              rw [mul_assoc, cliffordTGate_commute_of_disjoint _ _ hdisj, ← mul_assoc,
                ihb hbs, mul_assoc]
          have h1 : Circuit.eval ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate)
              ((CliffordTGate.h a).toPlacedGate.eval ψ) =
              unitaryEquiv
                (Circuit.matrix ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate) *
                  (CliffordTGate.h a).toPlacedGate.matrix) ψ := by
            rw [unitaryEquiv_mul]; rfl
          have h2 : (CliffordTGate.h a).toPlacedGate.eval
              (Circuit.eval ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate) ψ) =
              unitaryEquiv ((CliffordTGate.h a).toPlacedGate.matrix *
                Circuit.matrix ((as.map CliffordTGate.h).map CliffordTGate.toPlacedGate)) ψ := by
            rw [unitaryEquiv_mul]; rfl
          rw [h1, h2, hm]
        rw [hcomm, ih has_nd]
        simpa [LayeredCircuit.eval_single] using hH1_sq a φ
    simpa [hLayer, LayeredCircuit.eval_ofLayer] using
      hH_list (tgt :: srcs) (List.nodup_cons.mpr ⟨htgt, hnd⟩) (ket x')
  simp only [parityFaninCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  rw [hH_fanout, hH_sq]

/-- Boolean XOR sum over `Fin M`. -/
@[expose] def xorFin {M : ℕ} (f : Fin M → Bool) : Bool :=
  (List.finRange M).foldl (fun acc j ↦ acc ^^ f j) false

theorem xorFin_eq_foldl {M : ℕ} (f : Fin M → Bool) :
    xorFin f = (List.finRange M).foldl (fun acc j ↦ acc ^^ f j) false := rfl

theorem foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc a ↦ acc ^^ f a) b = (b ^^ l.foldl (fun acc a ↦ acc ^^ f a) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ f a), ih (f a), Bool.xor_assoc]

private theorem foldl_xor_append {α : Type*} (l₁ l₂ : List α) (f : α → Bool) (b : Bool) :
    (l₁ ++ l₂).foldl (fun acc a ↦ acc ^^ f a) b =
      (l₁.foldl (fun acc a ↦ acc ^^ f a) b ^^ l₂.foldl (fun acc a ↦ acc ^^ f a) false) := by
  rw [List.foldl_append, foldl_xor_init]

private theorem foldl_xor_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Bool)
    (b : Bool) :
    l₁.foldl (fun acc a ↦ acc ^^ f a) b = l₂.foldl (fun acc a ↦ acc ^^ f a) b := by
  induction h generalizing b with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih _
  | swap x y l =>
    simp only [List.foldl_cons]
    have : ((b ^^ f y) ^^ f x) = ((b ^^ f x) ^^ f y) := by
      cases b <;> cases f x <;> cases f y <;> rfl
    rw [this]
  | trans _ _ ih1 ih2 => exact (ih1 b).trans (ih2 b)

theorem xorFin_xor {M : ℕ} (f g : Fin M → Bool) :
    xorFin (fun j ↦ f j ^^ g j) = (xorFin f ^^ xorFin g) := by
  simp only [xorFin]
  have hgen : ∀ l : List (Fin M),
      l.foldl (fun acc j ↦ acc ^^ (f j ^^ g j)) false =
        (l.foldl (fun acc j ↦ acc ^^ f j) false ^^ l.foldl (fun acc j ↦ acc ^^ g j) false) := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init as _ (f a ^^ g a), foldl_xor_init as f (f a), foldl_xor_init as g (g a),
        ih]
      cases f a <;> cases g a <;> cases as.foldl (fun acc j ↦ acc ^^ f j) false <;>
        cases as.foldl (fun acc j ↦ acc ^^ g j) false <;> rfl
  exact hgen _

theorem xorFin_indicator {n : ℕ} (x : Fin n → Bool) (g : Fin (2 ^ n) → Bool) :
    xorFin (fun j : Fin (2 ^ n) ↦ g j && indicatorVec x j) =
      g ⟨bitsToNat x, bitsToNat_lt x⟩ := by
  set r₀ : Fin (2 ^ n) := ⟨bitsToNat x, bitsToNat_lt x⟩
  have hmem : r₀ ∈ List.finRange (2 ^ n) := List.mem_finRange r₀
  obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
  have hnd : (l₁ ++ r₀ :: l₂).Nodup := heq ▸ List.nodup_finRange (2 ^ n)
  have hzero : ∀ l : List (Fin (2 ^ n)), r₀ ∉ l →
      l.foldl (fun acc j ↦ acc ^^ (g j && indicatorVec x j)) false = false := by
    intro l hl; induction l with
    | nil => rfl
    | cons a as ih =>
      have hne : a ≠ r₀ := fun h ↦ hl (h ▸ List.mem_cons_self ..)
      have hind : indicatorVec x a = false := by
        simp only [indicatorVec, decide_eq_false_iff_not]
        exact fun h ↦ hne (Fin.ext h)
      simp only [List.foldl_cons, hind, Bool.and_false, Bool.false_xor]
      exact ih fun h ↦ hl (List.mem_cons_of_mem _ h)
  have hr1 : r₀ ∉ l₁ := fun h ↦ by
    have := (List.nodup_append.mp hnd).2.2 r₀ h r₀ (List.mem_cons_self ..); exact this rfl
  have hr2 : r₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  simp only [xorFin, heq, foldl_xor_append, hzero l₁ hr1, List.foldl_cons,
    show indicatorVec x r₀ = true by simp [indicatorVec, r₀], Bool.and_true, Bool.false_xor,
    foldl_xor_init l₂ _ (g r₀), hzero l₂ hr2, Bool.xor_false]

/-- Wire layout for a `0`-T dirty-ancilla `p × q` blocked parallel linear map `v ↦ v ⊕ A u`
(`main.tex:639-641`) using `p * M + q * B` dirty ancillas (`0` clean ancillas). -/
structure LinearMapWires (m M B p q : ℕ) where
  /-- Input register (`M` qubits). -/
  u : Fin M → Fin m
  /-- Output register (`B` qubits). -/
  v : Fin B → Fin m
  /-- `p` dirty input-copy banks (`p * M` dirty ancillas). -/
  uCopy : Fin p → Fin M → Fin m
  /-- `q` dirty output-accumulator banks (`q * B` dirty ancillas). -/
  vAcc : Fin q → Fin B → Fin m
  /-- Distinctness and pairwise disjointness of all wire banks. -/
  injU : Function.Injective u
  injV : Function.Injective v
  injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂
  injVAcc : ∀ t₁ i₁ t₂ i₂, vAcc t₁ i₁ = vAcc t₂ i₂ → t₁ = t₂ ∧ i₁ = i₂
  disjUV : ∀ j i, u j ≠ v i
  disjUUCopy : ∀ j s j', u j ≠ uCopy s j'
  disjUVAcc : ∀ j t i, u j ≠ vAcc t i
  disjVUCopy : ∀ i s j, v i ≠ uCopy s j
  disjVVAcc : ∀ i t i', v i ≠ vAcc t i'
  disjUCopyVAcc : ∀ s j t i, uCopy s j ≠ vAcc t i

/-- Block-diagonal CNOT circuit computing
`vAcc t i ← vAcc t i ⊕ ∑_{j ∈ col(t)} A i j * uCopy (row(i)) j` in exact depth
`max ⌈B / p⌉ ⌈M / q⌉` and `0` T-gates (`main.tex:639-641`). -/
def blockMatCircuit {m M B p q : ℕ} (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (uCopy : Fin p → Fin M → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂)
    (injVAcc : ∀ t₁ i₁ t₂ i₂, vAcc t₁ i₁ = vAcc t₂ i₂ → t₁ = t₂ ∧ i₁ = i₂)
    (disjUV : ∀ s j t i, uCopy s j ≠ vAcc t i)
    (A : Fin B → Fin M → Bool) : LayeredCircuit m :=
  let bBlk := (B + p - 1) / p
  let mBlk := (M + q - 1) / q
  let K := max bBlk mBlk
  let layerOf (step : Fin K) : LayeredCircuit m :=
    let triples : List (Fin p × Fin q × Fin bBlk) :=
      ((List.finRange p).flatMap fun s ↦
        (List.finRange q).flatMap fun t ↦
          (List.finRange bBlk).map fun a ↦ (s, t, a))
    let gates : List (CliffordTGate m) :=
      triples.filterMap fun ⟨s, t, a⟩ ↦
        let b' := (a.1 + step.1) % K
        let i := s.1 * bBlk + a.1
        let j := t.1 * mBlk + b'
        if h : i < B ∧ j < M ∧ b' < mBlk then
          if A ⟨i, h.1⟩ ⟨j, h.2.1⟩ then
            some (CliffordTGate.cnot (uCopy s ⟨j, h.2.1⟩) (vAcc t ⟨i, h.1⟩) (disjUV _ _ _ _))
          else none
        else none
    LayeredCircuit.ofLayer gates (by
      have htri_nd : triples.Nodup := by
        simp only [triples]
        refine List.nodup_flatMap.mpr ⟨fun s _ ↦ ?_, ?_⟩
        · refine List.nodup_flatMap.mpr ⟨fun t _ ↦ ?_, ?_⟩
          · exact (List.nodup_finRange bBlk).map fun a₁ a₂ h ↦ by cases h; rfl
          · refine (List.nodup_finRange q).imp_of_mem fun {t₁ t₂} _ _ ht ↦ ?_
            intro x hx1 hx2
            obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hx1
            obtain ⟨a₂, _, h⟩ := List.mem_map.mp hx2
            cases h; exact ht rfl
        · refine (List.nodup_finRange p).imp_of_mem fun {s₁ s₂} _ _ hs ↦ ?_
          intro x hx1 hx2
          obtain ⟨t₁, _, hx1'⟩ := List.mem_flatMap.mp hx1
          obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hx1'
          obtain ⟨t₂, _, hx2'⟩ := List.mem_flatMap.mp hx2
          obtain ⟨a₂, _, h⟩ := List.mem_map.mp hx2'
          cases h; exact hs rfl
      have hpw_fm : ∀ {α β : Type} (l : List α) (f : α → Option β) (R : β → β → Prop),
          l.Nodup → (∀ x₁ ∈ l, ∀ x₂ ∈ l, x₁ ≠ x₂ → ∀ y₁ y₂, f x₁ = some y₁ → f x₂ = some y₂ →
            R y₁ y₂) → (l.filterMap f).Pairwise R := by
        intro α β l f R hnd hR
        induction l with
        | nil => simp
        | cons x xs ih =>
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.filterMap_cons]
          cases hfx : f x with
          | none =>
            exact ih hxs_nd fun a ha b hb hab y₁ y₂ hy₁ hy₂ ↦
              hR a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab y₁ y₂ hy₁ hy₂
          | some y =>
            refine List.pairwise_cons.mpr ⟨fun y' hy' ↦ ?_,
              ih hxs_nd fun a ha b hb hab y₁ y₂ hy₁ hy₂ ↦
                hR a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab y₁ y₂ hy₁ hy₂⟩
            obtain ⟨x', hx', hfx'⟩ := List.mem_filterMap.mp hy'
            exact hR x (List.mem_cons_self ..) x' (List.mem_cons_of_mem _ hx')
              (fun h ↦ hx_not (h ▸ hx')) y y' hfx hfx'
      refine hpw_fm (α := Fin p × Fin q × Fin bBlk) (β := CliffordTGate m) triples _ _ htri_nd
        fun ⟨s₁, t₁, a₁⟩ _ ⟨s₂, t₂, a₂⟩ _ hne g₁ g₂ hg₁ hg₂ ↦ ?_
      dsimp only at hg₁ hg₂
      split_ifs at hg₁ with h1 hA1; simp only [Option.some.injEq] at hg₁
      split_ifs at hg₂ with h2 hA2; simp only [Option.some.injEq] at hg₂
      subst hg₁; subst hg₂
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · obtain ⟨hs, hj⟩ := injUCopy _ _ _ _ h
        subst hs
        have hjv : t₁.1 * mBlk + (a₁.1 + step.1) % K = t₂.1 * mBlk + (a₂.1 + step.1) % K :=
          congrArg Fin.val hj
        have hmpos : 0 < mBlk := Nat.lt_of_le_of_lt (Nat.zero_le _) h1.2.2
        have ht_eq : t₁ = t₂ := Fin.ext (by
          have h1d := congrArg (· / mBlk) hjv
          rw [Nat.add_comm (t₁.1 * mBlk), Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt h1.2.2,
            zero_add, Nat.add_comm (t₂.1 * mBlk), Nat.add_mul_div_right _ _ hmpos,
            Nat.div_eq_of_lt h2.2.2, zero_add] at h1d
          exact h1d)
        subst ht_eq
        have hmod : (a₁.1 + step.1) % K = (a₂.1 + step.1) % K := by omega
        have hK1 : a₁.1 < K := lt_of_lt_of_le a₁.2 (le_max_left _ _)
        have hK2 : a₂.1 < K := lt_of_lt_of_le a₂.2 (le_max_left _ _)
        have ha_eq : a₁ = a₂ := Fin.ext (by
          have hst : step.1 < K := step.2
          by_cases c1 : a₁.1 + step.1 < K <;> by_cases c2 : a₂.1 + step.1 < K
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt c2] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega)
        subst ha_eq; exact hne rfl
      · exact disjUV _ _ _ _ h
      · exact disjUV _ _ _ _ h.symm
      · obtain ⟨ht, hi⟩ := injVAcc _ _ _ _ h
        subst ht
        have hiv : s₁.1 * bBlk + a₁.1 = s₂.1 * bBlk + a₂.1 := congrArg Fin.val hi
        have hbpos : 0 < bBlk := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.2
        have hs_eq : s₁ = s₂ := Fin.ext (by
          have h1d := congrArg (· / bBlk) hiv
          rw [Nat.add_comm (s₁.1 * bBlk), Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt a₁.2,
            zero_add, Nat.add_comm (s₂.1 * bBlk), Nat.add_mul_div_right _ _ hbpos,
            Nat.div_eq_of_lt a₂.2, zero_add] at h1d
          exact h1d)
        subst hs_eq
        have ha_eq : a₁ = a₂ := Fin.ext (by omega)
        subst ha_eq; exact hne rfl)
  LayeredCircuit.appendList ((List.finRange K).map layerOf)

theorem blockMatCircuit_tCount {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (uCopy : Fin p → Fin M → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injUCopy injVAcc disjUV) (A : Fin B → Fin M → Bool) :
    (blockMatCircuit hp hq uCopy vAcc injUCopy injVAcc disjUV A).tCount = 0 := by
  simp only [blockMatCircuit, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def,
    LayeredCircuit.tCount_ofLayer]
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp hn
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  obtain ⟨⟨s', t, a⟩, _, hfm⟩ := List.mem_filterMap.mp hg
  dsimp only at hfm
  split_ifs at hfm; simp only [Option.some.injEq] at hfm
  subst hfm; simp

theorem blockMatCircuit_depth {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (uCopy : Fin p → Fin M → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injUCopy injVAcc disjUV) (A : Fin B → Fin M → Bool) :
    (blockMatCircuit hp hq uCopy vAcc injUCopy injVAcc disjUV A).depth =
      max ((B + p - 1) / p) ((M + q - 1) / q) := by
  simp only [blockMatCircuit, LayeredCircuit.depth_appendList, List.map_map, Function.comp_def,
    LayeredCircuit.depth_ofLayer]
  simp

/-- Exact basis-state evaluation of `blockMatCircuit`: for each accumulator wire `vAcc t i`,
XORs `A i j && uCopy ⟨i / bBlk⟩ j` over all `j` in column block `t` (`j / mBlk = t`). -/
theorem blockMatCircuit_eval_ket {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (uCopy : Fin p → Fin M → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂)
    (injVAcc : ∀ t₁ i₁ t₂ i₂, vAcc t₁ i₁ = vAcc t₂ i₂ → t₁ = t₂ ∧ i₁ = i₂)
    (disjUV : ∀ s j t i, uCopy s j ≠ vAcc t i)
    (A : Fin B → Fin M → Bool) (x : Fin m → Bool) :
    let bBlk := (B + p - 1) / p
    let mBlk := (M + q - 1) / q
    (blockMatCircuit hp hq uCopy vAcc injUCopy injVAcc disjUV A).eval (ket x) =
      ket (fun w ↦
        if h : ∃ (t : Fin q) (i : Fin B), vAcc t i = w then
          let t := h.choose
          let i := h.choose_spec.choose
          have _hbpos : 0 < bBlk := by
            have hB : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
            simp only [bBlk]; rw [Nat.div_pos_iff]; exact ⟨by omega, by omega⟩
          have hs_lt : i.1 / bBlk < p := by
            have hmul : B ≤ p * bBlk := by
              simp only [bBlk]
              have := Nat.div_add_mod (B + p - 1) p
              have := Nat.mod_lt (B + p - 1) (by omega : 0 < p)
              omega
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by rw [mul_comm]; exact hmul))
          x w ^^ xorFin (fun j : Fin M ↦
            if j.1 / mBlk = t.1 then A i j && x (uCopy ⟨i.1 / bBlk, hs_lt⟩ j) else false)
        else x w) := by
  intro bBlk mBlk
  -- Helper: a list of CNOTs whose targets are all in vAcc and controls in uCopy commutes freely
  -- and simply XORs the control values of all gates targeting w into x w!
  have hlist_cnot : ∀ (gs : List (CliffordTGate m)),
      (∀ g ∈ gs, ∃ s j t i h, g = CliffordTGate.cnot (uCopy s j) (vAcc t i) h) →
      ∀ y : Fin m → Bool,
      Circuit.eval (gs.map CliffordTGate.toPlacedGate) (ket y) =
        ket (fun w ↦ gs.foldl (fun acc g ↦
          match g with
          | CliffordTGate.cnot c tgt _ => if tgt = w then acc ^^ y c else acc
          | _ => acc) (y w)) := by
    intro gs hgs y
    induction gs generalizing y with
    | nil => simp
    | cons g gs ih =>
      obtain ⟨s, j, t, i, hct, rfl⟩ := hgs g (List.mem_cons_self ..)
      have hgs' := fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
      simp only [List.map_cons, Circuit.eval_cons, CliffordTGate.eval_cnot_ket]
      rw [ih hgs']
      congr 1; funext w
      have hupd_c : ∀ g' ∈ gs, match g' with
          | CliffordTGate.cnot c tgt _ =>
              (if tgt = w then (fun acc ↦
                acc ^^ Function.update y (vAcc t i) (y (vAcc t i) ^^ y (uCopy s j)) c)
              else id) =
              (if tgt = w then (fun acc ↦ acc ^^ y c) else id)
          | _ => True := fun g' hg' ↦ by
        obtain ⟨s', j', t', i', _, rfl⟩ := hgs' g' hg'
        simp [Function.update_of_ne (disjUV s' j' t i)]
      have hfold_eq : ∀ (ls : List (CliffordTGate m)),
          (∀ g' ∈ ls, ∃ s' j' t' i' h', g' = CliffordTGate.cnot (uCopy s' j') (vAcc t' i') h') →
          ∀ b0 : Bool,
          ls.foldl (fun acc g' ↦ match g' with
            | CliffordTGate.cnot c tgt _ =>
                if tgt = w then acc ^^ Function.update y (vAcc t i)
                  (y (vAcc t i) ^^ y (uCopy s j)) c
                else acc
            | _ => acc) b0 =
          ls.foldl (fun acc g' ↦ match g' with
            | CliffordTGate.cnot c tgt _ => if tgt = w then acc ^^ y c else acc
            | _ => acc) b0 := by
        intro ls hls b0
        induction ls generalizing b0 with
        | nil => rfl
        | cons g' gs' ih' =>
          obtain ⟨s', j', t', i', _, rfl⟩ := hls g' (List.mem_cons_self ..)
          simp only [List.foldl_cons, Function.update_of_ne (disjUV s' j' t i)]
          exact ih' (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)) _
      rw [hfold_eq gs hgs']
      by_cases hw : vAcc t i = w
      · subst hw; simp [Function.update_self]
      · simp [Function.update_of_ne (Ne.symm hw), hw]
  -- Collapse blockMatCircuit.eval to Circuit.eval of all flattened gates!
  set K := max bBlk mBlk
  have hflat : (blockMatCircuit hp hq uCopy vAcc injUCopy injVAcc disjUV A).eval (ket x) =
      Circuit.eval (((List.finRange K).flatMap fun step ↦
        ((List.finRange p).flatMap fun s ↦
          (List.finRange q).flatMap fun t ↦
            (List.finRange bBlk).map fun a ↦ (s, t, a)).filterMap fun ⟨s, t, a⟩ ↦
          let b' := (a.1 + step.1) % K
          let i := s.1 * bBlk + a.1
          let j := t.1 * mBlk + b'
          if h : i < B ∧ j < M ∧ b' < mBlk then
            if A ⟨i, h.1⟩ ⟨j, h.2.1⟩ then
              some (CliffordTGate.cnot (uCopy s ⟨j, h.2.1⟩) (vAcc t ⟨i, h.1⟩) (disjUV _ _ _ _))
            else none
          else none).map CliffordTGate.toPlacedGate) (ket x) := by
    have happ_eval : ∀ (Cs : List (LayeredCircuit m)) (ψ : Qubits m),
        (LayeredCircuit.appendList Cs).eval ψ =
          Circuit.eval ((Cs.map fun C ↦ C.layers.flatten).flatten.map
            CliffordTGate.toPlacedGate) ψ := by
      intro Cs; induction Cs with
      | nil => intro ψ; simp
      | cons C Cs ih =>
        intro ψ
        simp only [LayeredCircuit.appendList_cons, LayeredCircuit.eval_append, ih, List.map_cons,
          List.flatten_cons, List.map_append, Circuit.eval_append]
        have hC : C.eval ψ = Circuit.eval (C.layers.flatten.map CliffordTGate.toPlacedGate) ψ := by
          rcases C with ⟨ls, hd⟩; exact LayeredCircuit.eval_mk ls hd ψ
        rw [hC]
    rw [blockMatCircuit, happ_eval]
    congr 2
    simp only [List.map_map, Function.comp_def, LayeredCircuit.layers_ofLayer, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    congr 1
  rw [hflat, hlist_cnot]
  · congr 1; funext w
    by_cases hw : ∃ (t : Fin q) (i : Fin B), vAcc t i = w
    · simp only [hw, ↓reduceDIte]
      set t₀ := hw.choose
      set i₀ := hw.choose_spec.choose
      have hw_eq : vAcc t₀ i₀ = w := hw.choose_spec.choose_spec
      have hBpos : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.2
      have hbpos : 0 < bBlk := by
        simp only [bBlk]; rw [Nat.div_pos_iff]; exact ⟨by omega, by omega⟩
      have hs_lt : i₀.1 / bBlk < p := by
        have hmul : B ≤ p * bBlk := by
          simp only [bBlk]
          have := Nat.div_add_mod (B + p - 1) p
          have := Nat.mod_lt (B + p - 1) (by omega : 0 < p)
          omega
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i₀.2 (by rw [mul_comm]; exact hmul))
      set s₀ : Fin p := ⟨i₀.1 / bBlk, hs_lt⟩
      set a₀ : Fin bBlk := ⟨i₀.1 % bBlk, Nat.mod_lt _ hbpos⟩
      -- Every gate in the list targeting w comes from unique (s₀, t₀, a₀) and step giving j!
      let gateVal (g : CliffordTGate m) : Bool :=
        match g with | CliffordTGate.cnot c tgt _ => if tgt = w then x c else false | _ => false
      let ctrlVal (g : CliffordTGate m) : Bool :=
        match g with | CliffordTGate.cnot c _ _ => x c | _ => false
      have hlam : (fun acc g ↦ match g with
          | CliffordTGate.cnot c tgt _ => if tgt = w then acc ^^ x c else acc
          | _ => acc) = (fun acc g ↦ acc ^^ gateVal g) := by
        funext acc g
        cases g with
        | cnot c tgt h => dsimp only [gateVal]; split_ifs <;> simp
        | _ => simp [gateVal]
      have hlam2 : (fun acc g ↦ match g with
          | CliffordTGate.cnot c _ _ => acc ^^ x c
          | _ => acc) = (fun acc g ↦ acc ^^ ctrlVal g) := by
        funext acc g; cases g <;> simp [ctrlVal]
      rw [hlam, foldl_xor_init, ← hlam]
      congr 1
      -- Show the fold over the flattened gate list equals xorFin over j : Fin M!
      have hfilt_target : ∀ (gs : List (CliffordTGate m)),
          (∀ g ∈ gs, ∃ s j t i h, g = CliffordTGate.cnot (uCopy s j) (vAcc t i) h) →
          gs.foldl (fun acc g ↦ match g with
            | CliffordTGate.cnot c tgt _ => if tgt = w then acc ^^ x c else acc
            | _ => acc) false =
          (gs.filter fun g ↦ match g with
            | CliffordTGate.cnot _ tgt _ => decide (tgt = w)
            | _ => false).foldl (fun acc g ↦ match g with
              | CliffordTGate.cnot c _ _ => acc ^^ x c
              | _ => acc) false := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons g gs ih =>
          obtain ⟨s, j, t, i, _, rfl⟩ := hgs g (List.mem_cons_self ..)
          have hgs' := fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
          simp only [List.foldl_cons, List.filter_cons]
          by_cases htw : vAcc t i = w
          · simp only [htw, ↓reduceIte, decide_true, List.foldl_cons, Bool.false_xor]
            rw [hlam, hlam2, foldl_xor_init gs gateVal (x (uCopy s j)),
              foldl_xor_init _ ctrlVal (x (uCopy s j)), ← hlam, ← hlam2, ih hgs']
          · simp only [htw, ↓reduceIte, decide_false, Bool.false_eq_true, ih hgs']
      rw [hfilt_target]
      · -- The filtered gate list is a permutation of the j : Fin M with j/mBlk = t₀ and A i₀ j!
        set allGs := (List.finRange K).flatMap fun step ↦
          ((List.finRange p).flatMap fun s ↦
            (List.finRange q).flatMap fun t ↦
              (List.finRange bBlk).map fun a ↦ (s, t, a)).filterMap fun ⟨s, t, a⟩ ↦
            let b' := (a.1 + step.1) % K
            let i := s.1 * bBlk + a.1
            let j := t.1 * mBlk + b'
            if h : i < B ∧ j < M ∧ b' < mBlk then
              if A ⟨i, h.1⟩ ⟨j, h.2.1⟩ then
                some (CliffordTGate.cnot (uCopy s ⟨j, h.2.1⟩) (vAcc t ⟨i, h.1⟩) (disjUV _ _ _ _))
              else none
            else none
        set targetGs := allGs.filter fun g ↦ match g with
          | CliffordTGate.cnot _ tgt _ => decide (tgt = w)
          | _ => false
        set expectedGs : List (CliffordTGate m) :=
          ((List.finRange M).filter fun j ↦ decide (j.1 / mBlk = t₀.1) && A i₀ j).map fun j ↦
            CliffordTGate.cnot (uCopy s₀ j) w (hw_eq ▸ disjUV s₀ j t₀ i₀)
        have hall_nd : allGs.Nodup := by
          have hnd_fm : ∀ {α β : Type} (l : List α) (f : α → Option β), l.Nodup →
              (∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) → (l.filterMap f).Nodup := by
            intro α β l f hnd hinj
            induction l with
            | nil => simp
            | cons a as ih =>
              obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
              simp only [List.filterMap_cons]
              cases hfa : f a with
              | none => exact ih has_nd
              | some b =>
                refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, ih has_nd⟩
                obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
                exact ha_not ((hinj a a' b hfa hfa') ▸ ha')
          -- Every gate in allGs uniquely determines (s, t, i, j) hence (step, s, t, a)!
          refine List.nodup_flatMap.mpr ⟨fun step _ ↦ ?_, ?_⟩
          · -- Direct injectivity of filterMap on distinct (s, t, a):
            refine hnd_fm _ _ ?_ fun ⟨s₁, t₁, a₁⟩ ⟨s₂, t₂, a₂⟩ g hg₁ hg₂ ↦ ?_
            · refine List.nodup_flatMap.mpr ⟨fun s _ ↦ ?_, ?_⟩
              · refine List.nodup_flatMap.mpr ⟨fun t _ ↦ ?_, ?_⟩
                · exact (List.nodup_finRange bBlk).map fun a₁ a₂ h ↦ by cases h; rfl
                · refine (List.nodup_finRange q).imp_of_mem fun {t₁ t₂} _ _ ht ↦ ?_
                  intro z hz1 hz2
                  obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hz1
                  obtain ⟨a₂, _, h⟩ := List.mem_map.mp hz2
                  cases h; exact ht rfl
              · refine (List.nodup_finRange p).imp_of_mem fun {s₁ s₂} _ _ hs ↦ ?_
                intro z hz1 hz2
                obtain ⟨t₁, _, hz1'⟩ := List.mem_flatMap.mp hz1
                obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hz1'
                obtain ⟨t₂, _, hz2'⟩ := List.mem_flatMap.mp hz2
                obtain ⟨a₂, _, h⟩ := List.mem_map.mp hz2'
                cases h; exact hs rfl
            · dsimp only at hg₁ hg₂
              split_ifs at hg₁ with h1 hA1; simp only [Option.some.injEq] at hg₁
              split_ifs at hg₂ with h2 hA2; simp only [Option.some.injEq] at hg₂
              have heq := hg₁.trans hg₂.symm
              injection heq with _ hvt
              obtain ⟨ht, hi⟩ := injVAcc _ _ _ _ hvt
              subst ht
              have hiv : s₁.1 * bBlk + a₁.1 = s₂.1 * bBlk + a₂.1 := congrArg Fin.val hi
              have hs_eq : s₁ = s₂ := Fin.ext (by
                have h1d := congrArg (· / bBlk) hiv
                rw [Nat.add_comm (s₁.1 * bBlk), Nat.add_mul_div_right _ _ hbpos,
                  Nat.div_eq_of_lt a₁.2, zero_add, Nat.add_comm (s₂.1 * bBlk),
                  Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt a₂.2, zero_add] at h1d
                exact h1d)
              subst hs_eq
              have ha_eq : a₁ = a₂ := Fin.ext (by omega)
              subst ha_eq; rfl
          · refine (List.nodup_finRange K).imp_of_mem fun {st₁ st₂} _ _ hst ↦ ?_
            intro g hg1 hg2
            obtain ⟨⟨s₁, t₁, a₁⟩, _, h1⟩ := List.mem_filterMap.mp hg1
            obtain ⟨⟨s₂, t₂, a₂⟩, _, h2⟩ := List.mem_filterMap.mp hg2
            dsimp only at h1 h2
            split_ifs at h1 with hc1 hA1; simp only [Option.some.injEq] at h1
            split_ifs at h2 with hc2 hA2; simp only [Option.some.injEq] at h2
            have heq := h1.trans h2.symm
            injection heq with hcu hvt
            obtain ⟨ht, hi⟩ := injVAcc _ _ _ _ hvt
            obtain ⟨hs, hj⟩ := injUCopy _ _ _ _ hcu
            subst ht; subst hs
            have hiv : s₁.1 * bBlk + a₁.1 = s₁.1 * bBlk + a₂.1 := congrArg Fin.val hi
            have ha_eq : a₁ = a₂ := Fin.ext (by omega)
            subst ha_eq
            have hjv : t₁.1 * mBlk + (a₁.1 + st₁.1) % K = t₁.1 * mBlk + (a₁.1 + st₂.1) % K :=
              congrArg Fin.val hj
            have hmod : (a₁.1 + st₁.1) % K = (a₁.1 + st₂.1) % K := by omega
            have hKa : a₁.1 < K := lt_of_lt_of_le a₁.2 (le_max_left _ _)
            apply hst; apply Fin.ext
            by_cases c1 : a₁.1 + st₁.1 < K <;> by_cases c2 : a₁.1 + st₂.1 < K
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt c2] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        have hexp_nd : expectedGs.Nodup := by
          refine ((List.nodup_finRange M).filter _).map fun j₁ j₂ h ↦ ?_
          injection h with hc
          exact (injUCopy _ _ _ _ hc).2
        have hperm : targetGs.Perm expectedGs := by
          refine (List.perm_ext_iff_of_nodup (hall_nd.filter _) hexp_nd).mpr fun g ↦ ?_
          constructor
          · intro hg
            obtain ⟨hmem, htgt⟩ := List.mem_filter.mp hg
            obtain ⟨step, _, hg_step⟩ := List.mem_flatMap.mp hmem
            obtain ⟨⟨s, t, a⟩, _, hfm⟩ := List.mem_filterMap.mp hg_step
            dsimp only at hfm
            split_ifs at hfm with hc hA; simp only [Option.some.injEq] at hfm
            subst hfm
            simp only [decide_eq_true_eq] at htgt
            obtain ⟨ht_eq, hi_eq⟩ := injVAcc _ _ _ _ (htgt.trans hw_eq.symm)
            subst ht_eq
            have hiv : s.1 * bBlk + a.1 = i₀.1 := congrArg Fin.val hi_eq
            have hs_eq : s = s₀ := Fin.ext (by
              simp only [s₀]; rw [← hiv, Nat.add_comm, Nat.add_mul_div_right _ _ hbpos,
                Nat.div_eq_of_lt a.2, zero_add])
            subst hs_eq
            set j : Fin M := ⟨t₀.1 * mBlk + (a.1 + step.1) % K, hc.2.1⟩
            have hmpos : 0 < mBlk := Nat.lt_of_le_of_lt (Nat.zero_le _) hc.2.2
            have hjdiv : j.1 / mBlk = t₀.1 := by
              simp only [j]
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt hc.2.2, zero_add]
            refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩, ?_⟩
            · simp only [hjdiv, decide_true, Bool.true_and]
              simpa [hi_eq] using hA
            · congr 1
              rw [hi_eq, hw_eq]
          · intro hg
            obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hg
            obtain ⟨_, hjcond⟩ := List.mem_filter.mp hjf
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hjcond
            obtain ⟨hjdiv, hAij⟩ := hjcond
            have hmpos : 0 < mBlk := by
              have hM : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
              simp only [mBlk]; rw [Nat.div_pos_iff]; exact ⟨by omega, by omega⟩
            have hKpos : 0 < K := lt_of_lt_of_le hbpos (le_max_left _ _)
            set b' := j.1 % mBlk
            have hb'_lt : b' < mBlk := Nat.mod_lt _ hmpos
            have hb'_K : b' < K := lt_of_lt_of_le hb'_lt (le_max_right _ _)
            have ha₀_K : a₀.1 < K := lt_of_lt_of_le a₀.2 (le_max_left _ _)
            set step : Fin K := ⟨(b' + K - a₀.1) % K, Nat.mod_lt _ hKpos⟩
            have hstep_mod : (a₀.1 + step.1) % K = b' := by
              simp only [step]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : a₀.1 + (b' + K - a₀.1) = b' + K := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb'_K]
            have hi_eq : s₀.1 * bBlk + a₀.1 = i₀.1 := by
              simp only [s₀, a₀]; rw [mul_comm, Nat.div_add_mod]
            have hj_eq : t₀.1 * mBlk + b' = j.1 := by
              simp only [b']; rw [← hjdiv, mul_comm, Nat.div_add_mod]
            refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨step, List.mem_finRange step,
              List.mem_filterMap.mpr ⟨(s₀, t₀, a₀), ?_, ?_⟩⟩, by simp⟩
            · refine List.mem_flatMap.mpr ⟨s₀, List.mem_finRange s₀,
                List.mem_flatMap.mpr ⟨t₀, List.mem_finRange t₀,
                  List.mem_map.mpr ⟨a₀, List.mem_finRange a₀, rfl⟩⟩⟩
            · dsimp only
              have hc : s₀.1 * bBlk + a₀.1 < B ∧ t₀.1 * mBlk + (a₀.1 + step.1) % K < M ∧
                  (a₀.1 + step.1) % K < mBlk :=
                ⟨hi_eq ▸ i₀.2, by rw [hstep_mod, hj_eq]; exact j.2, hstep_mod ▸ hb'_lt⟩
              have h1 : (⟨s₀.1 * bBlk + a₀.1, hc.1⟩ : Fin B) = i₀ := Fin.ext hi_eq
              have h2 : (⟨t₀.1 * mBlk + (a₀.1 + step.1) % K, hc.2.1⟩ : Fin M) = j :=
                Fin.ext (by dsimp only; rw [hstep_mod]; exact hj_eq)
              have hA' : A ⟨s₀.1 * bBlk + a₀.1, hc.1⟩
                  ⟨t₀.1 * mBlk + (a₀.1 + step.1) % K, hc.2.1⟩ = true := by
                rw [h1, h2]; exact hAij
              simp only [hc, and_self, ↓reduceDIte, hA', ↓reduceIte]
              congr 1; congr 1
              · rw [h2]
              · rw [h1, hw_eq]
        rw [hlam2, foldl_xor_perm hperm, ← hlam2]
        -- Convert fold over expectedGs into xorFin over Fin M!
        have hfold_map : ∀ l : List (Fin M),
            (l.map fun j ↦ CliffordTGate.cnot (uCopy s₀ j) w (hw_eq ▸ disjUV s₀ j t₀ i₀)).foldl
              (fun acc g ↦ match g with | CliffordTGate.cnot c _ _ => acc ^^ x c | _ => acc)
              false =
            l.foldl (fun acc j ↦ acc ^^ x (uCopy s₀ j)) false := by
          intro l; induction l with
          | nil => rfl
          | cons j js ih =>
            simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
            rw [hlam2, foldl_xor_init (js.map _) ctrlVal (x (uCopy s₀ j)),
              foldl_xor_init js _ (x (uCopy s₀ j)), ← hlam2, ih]
        rw [hfold_map]
        have hfold_filt : ∀ (l : List (Fin M)) (p' : Fin M → Bool),
            (l.filter p').foldl (fun acc j ↦ acc ^^ x (uCopy s₀ j)) false =
              l.foldl (fun acc j ↦ acc ^^ if p' j then x (uCopy s₀ j) else false) false := by
          intro l p'; induction l with
          | nil => rfl
          | cons j js ih =>
            simp only [List.filter_cons, List.foldl_cons]
            cases hpj : p' j
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ih]
            · simp only [↓reduceIte, List.foldl_cons, Bool.false_xor]
              rw [foldl_xor_init (js.filter p') _ (x (uCopy s₀ j)),
                foldl_xor_init js _ (x (uCopy s₀ j)), ih]
        rw [hfold_filt]
        simp only [xorFin]
        congr 1; funext acc j; congr 1
        dsimp only [t₀, i₀]
        by_cases hjd : j.1 / mBlk = hw.choose.1
        · cases hAj : A hw.choose_spec.choose j <;> simp [hjd]
        · simp [hjd]
      · intro g hg
        obtain ⟨step, _, hg_step⟩ := List.mem_flatMap.mp hg
        obtain ⟨⟨s, t, a⟩, _, hfm⟩ := List.mem_filterMap.mp hg_step
        dsimp only at hfm
        split_ifs at hfm with hc hA; simp only [Option.some.injEq] at hfm
        subst hfm; exact ⟨s, ⟨t.1 * mBlk + (a.1 + step.1) % K, hc.2.1⟩, t,
          ⟨s.1 * bBlk + a.1, hc.1⟩, disjUV _ _ _ _, rfl⟩
    · simp only [hw, ↓reduceDIte]
      have hconst : ∀ (gs : List (CliffordTGate m)),
          (∀ g ∈ gs, ∃ s j t i h, g = CliffordTGate.cnot (uCopy s j) (vAcc t i) h) →
          ∀ b0 : Bool,
          gs.foldl (fun acc g ↦ match g with
            | CliffordTGate.cnot c tgt _ => if tgt = w then acc ^^ x c else acc
            | _ => acc) b0 = b0 := by
        intro gs hgs b0; induction gs generalizing b0 with
        | nil => rfl
        | cons g gs ih =>
          obtain ⟨s, j, t, i, _, rfl⟩ := hgs g (List.mem_cons_self ..)
          have hne : vAcc t i ≠ w := fun h ↦ hw ⟨t, i, h⟩
          simp only [List.foldl_cons, hne, ↓reduceIte]
          exact ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) b0
      refine hconst _ (fun g hg ↦ ?_) (x w)
      obtain ⟨step, _, hg_step⟩ := List.mem_flatMap.mp hg
      obtain ⟨⟨s, t, a⟩, _, hfm⟩ := List.mem_filterMap.mp hg_step
      dsimp only at hfm
      split_ifs at hfm with hc hA; simp only [Option.some.injEq] at hfm
      subst hfm; exact ⟨s, ⟨t.1 * mBlk + (a.1 + step.1) % K, hc.2.1⟩, t,
        ⟨s.1 * bBlk + a.1, hc.1⟩, disjUV _ _ _ _, rfl⟩
  · intro g hg
    obtain ⟨step, _, hg_step⟩ := List.mem_flatMap.mp hg
    obtain ⟨⟨s, t, a⟩, _, hfm⟩ := List.mem_filterMap.mp hg_step
    dsimp only at hfm
    split_ifs at hfm with hc hA; simp only [Option.some.injEq] at hfm
    subst hfm; exact ⟨s, ⟨t.1 * mBlk + (a.1 + step.1) % K, hc.2.1⟩, t,
      ⟨s.1 * bBlk + a.1, hc.1⟩, disjUV _ _ _ _, rfl⟩

end Papers.arxiv_1812_00954

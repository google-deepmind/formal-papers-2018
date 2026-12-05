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

public import Papers.arxiv_1812_00954.SwapNetwork
public import Papers.arxiv_1812_00954.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clean and Dirty-Qubit `SelectSwap` Data-Lookup Oracles

This module formalizes the clean (`main.tex:264-278`, Fig. 1c, Table 2 row 3) and garbage-free
dirty-qubit (`main.tex:280-290`, Fig. 1d, Table 2 row 4) `SelectSwap` data-lookup oracles of
Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`), proving exact cancellation of the `±1`
phases from `swapNetworkPhaseIncorrect`, exact restoration of arbitrarily entangled dirty qubits,
both unitary and adaptive T-count bounds, and the optimal `O(√(bN))` T-count scaling.

## Main definitions

* `SelectSwapDirtyWires`: wire layout with `k` index bits, `k - l` clean ancillas, `b` outputs,
  and `b * 2^l` dirty qubits.
* `selectSwapClean`, `selectSwapDirty`, `selectSwapDirtyAdaptive`: Fig. 1c–d circuits.

## Main results

* `selectSwapClean_tCount_le`, `selectSwapDirty_tCount_le`, `selectSwapDirtyAdaptive_tCount_le`:
  Table 2 rows 3–4 T-count bounds.
* `selectSwapDirty_eval_ket`, `selectSwapDirty_eval_entangled_dirty`: exact garbage-free lookup
  preserving arbitrarily entangled dirty states.
* `selectSwapDirtyAdaptive_evalBranch_ket`: deterministic branch semantics for the adaptive oracle.
* `selectSwapDirty_optimal_bound`: optimal `λ = 2^l ≈ √(N/b)` yields `O(√(bN) + b + log N)` T.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-! ### Clean and dirty-qubit `SelectSwap` networks (`main.tex:264-294`, Fig. 1c–d, Table 2) -/

/-- Wire layout for a `SelectSwap` network with `k` index bits (`N ≤ 2^k`), swap width `λ = 2^l`
(`l ≤ k`), output width `b`, `k - l` clean `Select` ancillas, and `b * 2^l` dirty qubits
(`main.tex:277-290`, Fig. 1d). -/
structure SelectSwapDirtyWires (m k l b : ℕ) (hl : l ≤ k) where
  /-- Index qubits `x_0, ..., x_{k-1}` (low `l` bits drive `Swap`, high `k - l` drive `Select`). -/
  idx : Fin k → Fin m
  /-- Clean `Select` ancillas (`k - l ≤ k` qubits). -/
  anc : Fin (k - l) → Fin m
  /-- Output register (`b` qubits) receiving `y_out ⊕ a_x`. -/
  out : Fin b → Fin m
  /-- Dirty register bank (`2^l` registers of `b` qubits each, returned identically unchanged). -/
  dirty : Fin (2 ^ l) → Fin b → Fin m
  /-- Index wires are distinct. -/
  injIdx : Function.Injective idx
  /-- Clean ancilla wires are distinct. -/
  injAnc : Function.Injective anc
  /-- Output wires are distinct. -/
  injOut : Function.Injective out
  /-- Dirty wires are pairwise distinct. -/
  injDirty : ∀ r₁ i₁ r₂ i₂, dirty r₁ i₁ = dirty r₂ i₂ → r₁ = r₂ ∧ i₁ = i₂
  /-- Index and ancilla wires are disjoint. -/
  disjIdxAnc : ∀ i j, idx i ≠ anc j
  /-- Index and output wires are disjoint. -/
  disjIdxOut : ∀ i j, idx i ≠ out j
  /-- Index and dirty wires are disjoint. -/
  disjIdxDirty : ∀ i r j, idx i ≠ dirty r j
  /-- Ancilla and output wires are disjoint. -/
  disjAncOut : ∀ i j, anc i ≠ out j
  /-- Ancilla and dirty wires are disjoint. -/
  disjAncDirty : ∀ i r j, anc i ≠ dirty r j
  /-- Output and dirty wires are disjoint. -/
  disjOutDirty : ∀ i r j, out i ≠ dirty r j

namespace SelectSwapDirtyWires

variable {m k l b : ℕ} {hl : l ≤ k} (W : SelectSwapDirtyWires m k l b hl)

/-- `Select` wire bundle targeting the `2^l * b` dirty qubits controlled by the upper `k - l`
index bits. -/
def selectWires : SelectWires m (k - l) (2 ^ l * b) where
  idx := fun j ↦ W.idx ⟨l + j.1, by omega⟩
  anc := W.anc
  tgt := fun p ↦
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by have := p.2; simp [hb0] at this
    W.dirty ⟨p.1 / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (Nat.mul_comm _ _))⟩
      ⟨p.1 % b, Nat.mod_lt _ hb⟩
  injIdx := fun j₁ j₂ h ↦ Fin.ext (by
    have hval := congrArg Fin.val (W.injIdx h); dsimp only at hval; omega)
  injAnc := W.injAnc
  injTgt := fun p₁ p₂ h ↦ by
    obtain ⟨hr, hb⟩ := W.injDirty _ _ _ _ h
    have hdiv : p₁.1 / b = p₂.1 / b := congrArg Fin.val hr
    have hmod : p₁.1 % b = p₂.1 % b := congrArg Fin.val hb
    exact Fin.ext (by rw [← Nat.div_add_mod p₁.1 b, ← Nat.div_add_mod p₂.1 b, hdiv, hmod])
  disjIdxAnc := fun i j ↦ W.disjIdxAnc _ j
  disjIdxTgt := fun i p ↦ W.disjIdxDirty _ _ _
  disjAncTgt := fun i p ↦ W.disjAncDirty i _ _

/-- `Swap` network wire bundle on the `2^l` dirty registers controlled by the lower `l` index
bits. -/
def swapWires : SwapNetworkWires m l (2 ^ l) b where
  idx := fun j ↦ W.idx ⟨j.1, Nat.lt_of_lt_of_le j.2 hl⟩
  regs := W.dirty
  injIdx := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) (W.injIdx h))
  injRegs := W.injDirty
  disjIdxRegs := fun _ r i ↦ W.disjIdxDirty _ r i

/-- Parallel depth-1 CNOT layer copying dirty register `0` into `W.out` (`0` T-gates). -/
def copyOutCircuit : LayeredCircuit m :=
  LayeredCircuit.ofLayer
    ((List.finRange b).map fun i ↦
      CliffordTGate.cnot (W.dirty ⟨0, by positivity⟩ i) (W.out i) (W.disjOutDirty i _ i).symm)
    (by
      rw [List.pairwise_map]
      refine (List.nodup_finRange b).imp_of_mem fun {i j} _ _ hij ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
      · exact hij (W.injDirty _ _ _ _ h).2
      · exact (W.disjOutDirty j _ i) h.symm
      · exact (W.disjOutDirty i _ j) h
      · exact hij (W.injOut h))

theorem copyOutCircuit_tCount : W.copyOutCircuit.tCount = 0 := by
  simp only [copyOutCircuit, LayeredCircuit.tCount_ofLayer, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  intro g hg; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp

theorem copyOutCircuit_eval_ket (x : Fin m → Bool) :
    W.copyOutCircuit.eval (ket x) =
      ket (fun q ↦ if h : ∃ i : Fin b, W.out i = q then
        x q ^^ x (W.dirty ⟨0, by positivity⟩ h.choose) else x q) := by
  simp only [copyOutCircuit, LayeredCircuit.eval_ofLayer]
  have haux : ∀ (ls : List (Fin b)), ls.Nodup → ∀ y : Fin m → Bool,
      Circuit.eval ((ls.map fun i ↦
        CliffordTGate.cnot (W.dirty ⟨0, by positivity⟩ i) (W.out i)
          (W.disjOutDirty i _ i).symm).map CliffordTGate.toPlacedGate) (ket y) =
      ket (fun q ↦ if h : ∃ i ∈ ls, W.out i = q then
        y q ^^ y (W.dirty ⟨0, by positivity⟩ h.choose) else y q) := by
    intro ls hnd y
    induction ls generalizing y with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, Circuit.eval_cons, CliffordTGate.eval_cnot_ket]
      rw [ih his_nd]
      congr 1; funext q
      by_cases hqis : ∃ j ∈ is, W.out j = q
      · obtain ⟨j, hj, rfl⟩ := hqis
        have hne : W.out j ≠ W.out i := fun h ↦ hi_not (W.injOut h ▸ hj)
        have h1 : ∃ l ∈ is, W.out l = W.out j := ⟨j, hj, rfl⟩
        have h2 : ∃ l ∈ i :: is, W.out l = W.out j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
        have hc1 : h1.choose = j := W.injOut h1.choose_spec.2
        have hc2 : h2.choose = j := W.injOut h2.choose_spec.2
        simp only [h1, h2, ↓reduceDIte, hc1, hc2, Function.update_of_ne hne,
          Function.update_of_ne (W.disjOutDirty i _ j).symm]
      · by_cases hqi : q = W.out i
        · subst hqi
          have h2 : ∃ l ∈ i :: is, W.out l = W.out i := ⟨i, List.mem_cons_self .., rfl⟩
          have hc2 : h2.choose = i := W.injOut h2.choose_spec.2
          simp only [hqis, h2, ↓reduceDIte, hc2, Function.update_self]
        · have hn2 : ¬∃ l ∈ i :: is, W.out l = q := by
            rintro ⟨l, hl, rfl⟩; rcases List.mem_cons.mp hl with rfl | hm
            · exact hqi rfl
            · exact hqis ⟨l, hm, rfl⟩
          simp only [hqis, hn2, ↓reduceDIte, Function.update_of_ne hqi]
  rw [haux _ (List.nodup_finRange b) x]
  congr 1; funext q
  by_cases hq : ∃ i : Fin b, W.out i = q
  · obtain ⟨i, rfl⟩ := hq
    have h1 : ∃ j ∈ List.finRange b, W.out j = W.out i := ⟨i, List.mem_finRange i, rfl⟩
    have h2 : ∃ j : Fin b, W.out j = W.out i := ⟨i, rfl⟩
    simp only [h1, h2, ↓reduceDIte, W.injOut h1.choose_spec.2, W.injOut h2.choose_spec]
  · have hn1 : ¬∃ j ∈ List.finRange b, W.out j = q := fun ⟨j, _, hj⟩ ↦ hq ⟨j, hj⟩
    simp only [hn1, hq, ↓reduceDIte]

end SelectSwapDirtyWires

/-- Block-packed data table for `SelectSwap` with swap width `λ = 2^l`: block `q` stores
`data (q * 2^l + r) i` in register `r`, bit `i` (padded with `false` beyond `N`). -/
def blockData {b : ℕ} (l N : ℕ) (data : ℕ → Fin b → Bool) : ℕ → Fin (2 ^ l * b) → Bool :=
  fun q p ↦
    let r := p.1 / b
    let i := p.1 % b
    if h : i < b then
      if q * 2 ^ l + r < N then data (q * 2 ^ l + r) ⟨i, h⟩ else false
    else false

/-- Number of `Select` blocks `⌈N / 2^l⌉`. -/
@[expose] def selectBlocks (N l : ℕ) : ℕ :=
  (N + 2 ^ l - 1) / 2 ^ l

theorem selectBlocks_eq (N l : ℕ) : selectBlocks N l = (N + 2 ^ l - 1) / 2 ^ l := rfl

theorem selectBlocks_le_pow {N k l : ℕ} (hl : l ≤ k) (hN : N ≤ 2 ^ k) :
    selectBlocks N l ≤ 2 ^ (k - l) := by
  simp only [selectBlocks]
  have hpos : 0 < 2 ^ l := by positivity
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  have hmul : 2 ^ l * 2 ^ (k - l) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  omega

/-- Clean `SelectSwap` circuit (`main.tex:264-278`, Fig. 1c, Table 2 row 3): writes `2^l` entries
into the `2^l` registers using `selectUnitary`, then routes entry `r` to register `0` using
`swapNetworkExact`. -/
def selectSwapClean {m k l b : ℕ} {hl : l ≤ k} (W : SelectSwapDirtyWires m k l b hl)
    (N : ℕ) (data : ℕ → Fin b → Bool) : LayeredCircuit m :=
  (selectUnitary W.selectWires (selectBlocks N l) (blockData l N data)).append
    (swapNetworkExact W.swapWires)

/-- Purely unitary garbage-free dirty-qubit `SelectSwap` circuit (`main.tex:280-290`, Fig. 1d,
Table 2 row 4): `S† · C · S · U_Sel† · S† · C · S · U_Sel` using the `4b(2^l - 1)`-T
`swapNetworkPhaseIncorrect`, whose `±1` phases cancel identically! -/
def selectSwapDirty {m k l b : ℕ} {hl : l ≤ k} (W : SelectSwapDirtyWires m k l b hl)
    (N : ℕ) (data : ℕ → Fin b → Bool) : LayeredCircuit m :=
  let U := selectUnitary W.selectWires (selectBlocks N l) (blockData l N data)
  let S := swapNetworkPhaseIncorrect W.swapWires
  let C := W.copyOutCircuit
  LayeredCircuit.appendList [U, S, C, S.dagger, U.dagger, S, C, S.dagger]

/-- Measurement-assisted dirty-qubit `SelectSwap` circuit (Table 2 row 4): replaces `U_Sel` and
`U_Sel†` with `selectAdaptive` (`≤ 4⌈N/λ⌉ + 4(k - l)` T-gates each), giving total T-count
`≤ 8⌈N/λ⌉ + 16b(λ - 1) + 8(k - l)`. -/
def selectSwapDirtyAdaptive {m k l b : ℕ} {hl : l ≤ k} (W : SelectSwapDirtyWires m k l b hl)
    (N : ℕ) (data : ℕ → Fin b → Bool) : AdaptiveCircuit m :=
  let U := selectAdaptive W.selectWires (selectBlocks N l) (blockData l N data)
  let S := swapNetworkPhaseIncorrect W.swapWires
  let C := W.copyOutCircuit
  U ++ [.unitary S, .unitary C, .unitary S.dagger] ++
    U ++ [.unitary S, .unitary C, .unitary S.dagger]

/-- Table 2 row 3 T-count bound for clean `SelectSwap` (`main.tex:239`). -/
theorem selectSwapClean_tCount_le {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (N : ℕ) (data : ℕ → Fin b → Bool) :
    (selectSwapClean W N data).tCount ≤
      8 * (selectBlocks N l + (k - l)) + 7 * b * (2 ^ l - 1) := by
  simp only [selectSwapClean, LayeredCircuit.tCount_append]
  have h1 := selectUnitary_tCount_le W.selectWires (selectBlocks N l) (blockData l N data)
  have h2 := swapNetworkExact_tCount_le W.swapWires (Nat.one_le_pow l 2 (by norm_num)) le_rfl
  omega

/-- Purely unitary Fig. 1d dirty-qubit `SelectSwap` T-count bound (`main.tex:241,280-290`). -/
theorem selectSwapDirty_tCount_le {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (N : ℕ) (data : ℕ → Fin b → Bool) :
    (selectSwapDirty W N data).tCount ≤
      16 * (selectBlocks N l + (k - l)) + 16 * b * (2 ^ l - 1) := by
  simp only [selectSwapDirty, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_dagger, W.copyOutCircuit_tCount]
  have h1 := selectUnitary_tCount_le W.selectWires (selectBlocks N l) (blockData l N data)
  have h2 := swapNetworkPhaseIncorrect_tCount W.swapWires (Nat.one_le_pow l 2 (by norm_num)) le_rfl
  have h16 : 16 * b * (2 ^ l - 1) = 4 * (4 * b * (2 ^ l - 1)) := by ring
  omega

/-- Table 2 row 4 adaptive dirty-qubit `SelectSwap` T-count bound:
`≤ 8⌈N / 2^l⌉ + 16b(2^l - 1) + 8(k - l)` (improving the `32bλ` constant of Table 2 to `16bλ`). -/
theorem selectSwapDirtyAdaptive_tCount_le {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (N : ℕ) (data : ℕ → Fin b → Bool) :
    (selectSwapDirtyAdaptive W N data).tCount ≤
      8 * (selectBlocks N l + (k - l)) + 16 * b * (2 ^ l - 1) := by
  simp only [selectSwapDirtyAdaptive, AdaptiveCircuit.tCount_append]
  have h1 := selectAdaptive_tCount_le W.selectWires (selectBlocks N l) (blockData l N data)
  have h2 := swapNetworkPhaseIncorrect_tCount W.swapWires (Nat.one_le_pow l 2 (by norm_num)) le_rfl
  have hmid : AdaptiveCircuit.tCount
      [.unitary (swapNetworkPhaseIncorrect W.swapWires), .unitary W.copyOutCircuit,
       .unitary (swapNetworkPhaseIncorrect W.swapWires).dagger] = 8 * b * (2 ^ l - 1) := by
    simp only [AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
      AdaptiveStep.tCount_unitary, LayeredCircuit.tCount_dagger, W.copyOutCircuit_tCount, h2]
    ring
  rw [hmid]
  have h16 : 16 * b * (2 ^ l - 1) = 2 * (8 * b * (2 ^ l - 1)) := by ring
  omega

/-- Key phase-invariance lemma for `swapNetworkPhaseIncorrect`: if two basis states `x₁, x₂`
agree on all index and register wires of `W`, then `swapNetworkPhaseIncorrect W` produces the
EXACT SAME `±1` phase on both, identical register outputs, and leaves all external wires
untouched. -/
theorem swapNetworkPhaseIncorrect_same_phase {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (x₁ x₂ : Fin m → Bool)
    (hidx : ∀ j : Fin k, x₁ (W.idx j) = x₂ (W.idx j))
    (hregs : ∀ r i, x₁ (W.regs r i) = x₂ (W.regs r i)) :
    ∃ (c : ℂ) (y₁ y₂ : Fin m → Bool),
      (swapNetworkPhaseIncorrect W).eval (ket x₁) = c • ket y₁ ∧
      (swapNetworkPhaseIncorrect W).eval (ket x₂) = c • ket y₂ ∧
      (swapNetworkExact W).eval (ket x₁) = ket y₁ ∧
      (∀ j : Fin k, y₁ (W.idx j) = x₁ (W.idx j) ∧ y₂ (W.idx j) = x₂ (W.idx j)) ∧
      (∀ r i, y₁ (W.regs r i) = y₂ (W.regs r i)) ∧
      (∀ q : Fin m, (∀ j, W.idx j ≠ q) → (∀ r i, W.regs r i ≠ q) →
        y₁ q = x₁ q ∧ y₂ q = x₂ q) := by
  simp only [swapNetworkPhaseIncorrect_eval, swapNetworkExact_eval]
  have hfold : ∀ (js : List (Fin k)) (z₁ z₂ : Fin m → Bool),
      (∀ j : Fin k, z₁ (W.idx j) = z₂ (W.idx j)) →
      (∀ r i, z₁ (W.regs r i) = z₂ (W.regs r i)) →
      ∃ (c : ℂ) (y₁ y₂ : Fin m → Bool),
        (js.map fun j ↦ swapRegPhaseIncorrect (W.stageWires j)).foldl
          (fun φ C ↦ C.eval φ) (ket z₁) = c • ket y₁ ∧
        (js.map fun j ↦ swapRegPhaseIncorrect (W.stageWires j)).foldl
          (fun φ C ↦ C.eval φ) (ket z₂) = c • ket y₂ ∧
        (js.map fun j ↦ swapRegLog (W.stageWires j)).foldl
          (fun φ C ↦ C.eval φ) (ket z₁) = ket y₁ ∧
        (∀ j : Fin k, y₁ (W.idx j) = z₁ (W.idx j) ∧ y₂ (W.idx j) = z₂ (W.idx j)) ∧
        (∀ r i, y₁ (W.regs r i) = y₂ (W.regs r i)) ∧
        (∀ q : Fin m, (∀ j, W.idx j ≠ q) → (∀ r i, W.regs r i ≠ q) →
          y₁ q = z₁ q ∧ y₂ q = z₂ q) := by
    intro js
    induction js with
    | nil =>
      intro z₁ z₂ hi hr
      exact ⟨1, z₁, z₂, by simp, by simp, by simp, fun j ↦ ⟨rfl, rfl⟩, hr, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    | cons j js ih =>
      intro z₁ z₂ hi hr
      have hfold_smul : ∀ (Cs : List (LayeredCircuit m)) (a : ℂ) (φ : Qubits m),
          Cs.foldl (fun ψ C ↦ C.eval ψ) (a • φ) = a • Cs.foldl (fun ψ C ↦ C.eval ψ) φ := by
        intro Cs a φ; induction Cs generalizing φ with
        | nil => rfl
        | cons C Cs ihc => simp only [List.foldl_cons, map_smul, ihc]
      simp only [List.map_cons, List.foldl_cons, swapRegPhaseIncorrect_eval_ket,
        swapRegLog_eval_ket, hfold_smul]
      set w₁ := swapRegsMap (W.stageWires j).ctrl (W.stageWires j).regA (W.stageWires j).regB z₁
      set w₂ := swapRegsMap (W.stageWires j).ctrl (W.stageWires j).regA (W.stageWires j).regB z₂
      have hc_eq : (∏ p : Fin (swapStageCount N j.1 * b),
          if z₁ (W.stageWires j).ctrl && z₁ ((W.stageWires j).regA p) &&
              z₁ ((W.stageWires j).regB p) then (-1 : ℂ) else 1) =
          (∏ p : Fin (swapStageCount N j.1 * b),
          if z₂ (W.stageWires j).ctrl && z₂ ((W.stageWires j).regA p) &&
              z₂ ((W.stageWires j).regB p) then (-1 : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have h1 : z₁ (W.stageWires j).ctrl = z₂ (W.stageWires j).ctrl := hi j
        have h2 : z₁ ((W.stageWires j).regA p) = z₂ ((W.stageWires j).regA p) := hr _ _
        have h3 : z₁ ((W.stageWires j).regB p) = z₂ ((W.stageWires j).regB p) := hr _ _
        rw [h1, h2, h3]
      have hw_idx :
          ∀ j' : Fin k, w₁ (W.idx j') = z₁ (W.idx j') ∧ w₂ (W.idx j') = z₂ (W.idx j') := by
        intro j'
        have hnA : ¬∃ p, (W.stageWires j).regA p = W.idx j' := fun ⟨p, hp⟩ ↦
          W.disjIdxRegs j' _ _ hp.symm
        have hnB : ¬∃ p, (W.stageWires j).regB p = W.idx j' := fun ⟨p, hp⟩ ↦
          W.disjIdxRegs j' _ _ hp.symm
        exact ⟨by simp [w₁, swapRegsMap_apply, hnA, hnB],
          by simp [w₂, swapRegsMap_apply, hnA, hnB]⟩
      have hw_regs : ∀ r i, w₁ (W.regs r i) = w₂ (W.regs r i) := by
        intro r i
        simp only [w₁, w₂, swapRegsMap_apply]
        have hc : z₁ (W.stageWires j).ctrl = z₂ (W.stageWires j).ctrl := hi j
        rw [hc]
        split_ifs
        · exact hr _ _
        · exact hr _ _
        · exact hr r i
        · exact hr r i
      have hw_off : ∀ q : Fin m, (∀ j', W.idx j' ≠ q) → (∀ r i, W.regs r i ≠ q) →
          w₁ q = z₁ q ∧ w₂ q = z₂ q := by
        intro q _ hqR
        have hnA : ¬∃ p, (W.stageWires j).regA p = q := fun ⟨p, hp⟩ ↦ hqR _ _ hp
        have hnB : ¬∃ p, (W.stageWires j).regB p = q := fun ⟨p, hp⟩ ↦ hqR _ _ hp
        exact ⟨by simp [w₁, swapRegsMap_apply, hnA, hnB],
          by simp [w₂, swapRegsMap_apply, hnA, hnB]⟩
      obtain ⟨c₂, y₁, y₂, he1, he2, heE, hyi, hyr, hyo⟩ :=
        ih w₁ w₂ (fun j' ↦ by rw [(hw_idx j').1, (hw_idx j').2, hi j']) hw_regs
      set c₁ : ℂ := ∏ p : Fin (swapStageCount N j.1 * b),
        if z₁ (W.stageWires j).ctrl && z₁ ((W.stageWires j).regA p) &&
            z₁ ((W.stageWires j).regB p) then (-1 : ℂ) else 1
      refine ⟨c₁ * c₂, y₁, y₂, ?_, ?_, heE,
        fun j' ↦ ⟨(hyi j').1.trans (hw_idx j').1, (hyi j').2.trans (hw_idx j').2⟩,
        hyr, fun q h1 h2 ↦ ⟨(hyo q h1 h2).1.trans (hw_off q h1 h2).1,
          (hyo q h1 h2).2.trans (hw_off q h1 h2).2⟩⟩
      · rw [he1, smul_smul]
      · rw [← hc_eq, he2, smul_smul]
  exact hfold (List.finRange k) x₁ x₂ hidx hregs

/-- Exact phase-cancelling action of `S† · C · S` on any computational basis state `|x⟩`:
XORs dirty register `r := bitsToNat (x ∘ W.swapWires.idx)` into `W.out`, cancels all `±1` phases
of `swapNetworkPhaseIncorrect` identically, and restores ALL `2^l` dirty registers, index qubits,
clean ancillas, and external wires verbatim. -/
theorem selectSwapDirty_conjugate_eval_ket {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (x : Fin m → Bool) :
    let S := swapNetworkPhaseIncorrect W.swapWires
    let r : Fin (2 ^ l) := ⟨bitsToNat (fun j ↦ x (W.swapWires.idx j)), bitsToNat_lt _⟩
    S.dagger.eval (W.copyOutCircuit.eval (S.eval (ket x))) =
      ket (fun q ↦ if h : ∃ i : Fin b, W.out i = q then
        x q ^^ x (W.dirty r h.choose) else x q) := by
  intro S r
  set x₂ : Fin m → Bool := fun q ↦
    if h : ∃ i : Fin b, W.out i = q then x q ^^ x (W.dirty r h.choose) else x q
  have hx_idx : ∀ j : Fin l, x (W.swapWires.idx j) = x₂ (W.swapWires.idx j) := fun j ↦ by
    have hno : ¬∃ i : Fin b, W.out i = W.swapWires.idx j :=
      fun ⟨i, hi⟩ ↦ W.disjIdxOut _ i hi.symm
    simp [x₂, hno]
  have hx_reg : ∀ reg i, x (W.swapWires.regs reg i) = x₂ (W.swapWires.regs reg i) := fun reg i ↦ by
    have hno : ¬∃ j : Fin b, W.out j = W.swapWires.regs reg i :=
      fun ⟨j, hj⟩ ↦ W.disjOutDirty j reg i hj
    simp [x₂, hno]
  obtain ⟨c, y₁, y₂, hS1, hS2, hSE, hyi, hyr, hyo⟩ :=
    swapNetworkPhaseIncorrect_same_phase W.swapWires x x₂ hx_idx hx_reg
  obtain ⟨yE, hyE_eq, _, _, hyE_reg⟩ := swapNetworkExact_eval_ket W.swapWires x
  have hy1_eq : y₁ = yE := by
    have h := hSE.symm.trans hyE_eq
    by_contra hne
    have h0 := congrArg (fun φ : Qubits m ↦ φ.ofLp y₁) h
    simp [ket_apply, hne] at h0
  subst hy1_eq
  have hcopy : W.copyOutCircuit.eval (ket y₁) = ket y₂ := by
    rw [W.copyOutCircuit_eval_ket]
    congr 1; funext q
    by_cases hqo : ∃ i : Fin b, W.out i = q
    · obtain ⟨i, rfl⟩ := hqo
      have h1 : ∃ j : Fin b, W.out j = W.out i := ⟨i, rfl⟩
      have hc : h1.choose = i := W.injOut h1.choose_spec
      simp only [h1, ↓reduceDIte, hc]
      have hni : ∀ j : Fin l, W.swapWires.idx j ≠ W.out i := fun j ↦ W.disjIdxOut _ i
      have hnr : ∀ reg j, W.swapWires.regs reg j ≠ W.out i :=
        fun reg j ↦ (W.disjOutDirty i reg j).symm
      rw [(hyo (W.out i) hni hnr).1, (hyo (W.out i) hni hnr).2]
      have hr0 := hyE_reg r.2 i
      simpa [SelectSwapDirtyWires.swapWires, x₂, h1, hc, r] using congrArg (x (W.out i) ^^ ·) hr0
    · simp only [hqo, ↓reduceDIte]
      by_cases hqi : ∃ j : Fin l, W.swapWires.idx j = q
      · obtain ⟨j, rfl⟩ := hqi
        rw [(hyi j).1, (hyi j).2, hx_idx j]
      · by_cases hqr : ∃ reg i, W.swapWires.regs reg i = q
        · obtain ⟨reg, i, rfl⟩ := hqr
          exact hyr reg i
        · have hni : ∀ j : Fin l, W.swapWires.idx j ≠ q := fun j h ↦ hqi ⟨j, h⟩
          have hnr : ∀ reg i, W.swapWires.regs reg i ≠ q := fun reg i h ↦ hqr ⟨reg, i, h⟩
          rw [(hyo q hni hnr).1, (hyo q hni hnr).2]
          simp [x₂, hqo]
  rw [hS1, map_smul, hcopy, ← hS2, LayeredCircuit.eval_dagger_eval]

private theorem bitsToNat_split {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (x : Fin m → Bool) :
    bitsToNat (fun j : Fin k ↦ x (W.idx j)) =
      bitsToNat (fun j : Fin (k - l) ↦ x (W.selectWires.idx j)) * 2 ^ l +
        bitsToNat (fun j : Fin l ↦ x (W.swapWires.idx j)) := by
  simp only [bitsToNat_eq_sum, SelectSwapDirtyWires.selectWires, SelectSwapDirtyWires.swapWires]
  have hsplit : (∑ j : Fin k, if x (W.idx j) then 2 ^ j.1 else 0) =
      (∑ j : Fin k, if j.1 < l then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
      (∑ j : Fin k, if l ≤ j.1 then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j.1 < l
    · have h2 : ¬(l ≤ j.1) := by omega
      simp [h, h2]
    · have h2 : l ≤ j.1 := by omega
      simp [h, h2]
  rw [hsplit, add_comm]
  congr 1
  · rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - l, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨l + j.1, by omega⟩, by simp, Fin.ext (by simp)⟩)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hadd : l + (a.1 - l) = a.1 := by omega
        have hfin : (⟨l + (a.1 - l), by omega⟩ : Fin k) = a := Fin.ext hadd
        simp only [hfin]
        split_ifs
        · rw [← pow_add, Nat.sub_add_cancel ha]
        · ring)
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin l → ℕ) h))
      (fun j _ ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hl⟩, by simp [j.2], Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)

/-- Exact action of `selectSwapDirty` (`main.tex:280-290`, Fig. 1d) on ANY computational basis
state `|x⟩` with clean `Select` ancillas and arbitrary dirty-register contents: XORs `data idx`
into `W.out` with zero phase error and restores all `b * 2^l` dirty qubits, index qubits, clean
ancillas, and external wires identically unchanged. -/
theorem selectSwapDirty_eval_ket {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (N : ℕ) (hN : N ≤ 2 ^ k)
    (data : ℕ → Fin b → Bool) (x : Fin m → Bool)
    (hanc : ∀ j : Fin (k - l), x (W.anc j) = false)
    (hr : bitsToNat (fun j ↦ x (W.idx j)) < N) :
    (selectSwapDirty W N data).eval (ket x) =
      ket (fun q ↦ if h : ∃ i : Fin b, W.out i = q then
        x q ^^ data (bitsToNat (fun j ↦ x (W.idx j))) h.choose else x q) := by
  set U := selectUnitary W.selectWires (selectBlocks N l) (blockData l N data)
  set S := swapNetworkPhaseIncorrect W.swapWires
  set qIdx : ℕ := bitsToNat (fun j : Fin (k - l) ↦ x (W.selectWires.idx j))
  set rIdx : Fin (2 ^ l) := ⟨bitsToNat (fun j : Fin l ↦ x (W.swapWires.idx j)), bitsToNat_lt _⟩
  have hsplit : bitsToNat (fun j ↦ x (W.idx j)) = qIdx * 2 ^ l + rIdx.1 := bitsToNat_split W x
  have hq_lt : qIdx < selectBlocks N l := by
    simp only [selectBlocks]
    have hpos : 0 < 2 ^ l := by positivity
    rw [Nat.lt_div_iff_mul_lt hpos]
    have : (qIdx + 1) * 2 ^ l = qIdx * 2 ^ l + 2 ^ l := by ring
    omega
  have hM_le : selectBlocks N l ≤ 2 ^ (k - l) := selectBlocks_le_pow hl hN
  have hU_eval : ∀ z : Fin m → Bool,
      (∀ j : Fin (k - l), z (W.selectWires.idx j) = x (W.selectWires.idx j)) →
      (∀ j : Fin (k - l), z (W.anc j) = false) →
      U.eval (ket z) = ket (fun q ↦
        if h : ∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = q then
          z q ^^ blockData l N data qIdx h.choose else z q) := by
    intro z hz_idx hz_anc
    rw [selectUnitary_eval_ket W.selectWires (selectBlocks N l) hM_le (blockData l N data) z hz_anc]
    have hqeq : bitsToNat (fun j ↦ z (W.selectWires.idx j)) = qIdx := by
      simp only [qIdx, bitsToNat_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [hz_idx j]
    simp only [hqeq, hq_lt, ↓reduceIte]
  simp only [selectSwapDirty, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  -- Step 1: U |x⟩ = |x₁⟩
  rw [hU_eval x (fun _ ↦ rfl) hanc]
  set x₁ : Fin m → Bool := fun q ↦
    if h : ∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = q then
      x q ^^ blockData l N data qIdx h.choose else x q
  -- Steps 2-4: S† · C · S |x₁⟩ = |x₂⟩
  have hconj1 := selectSwapDirty_conjugate_eval_ket W x₁
  have hx₁_sw : ∀ j : Fin l, x₁ (W.swapWires.idx j) = x (W.swapWires.idx j) := fun j ↦ by
    have hnt : ¬∃ p, W.selectWires.tgt p = W.swapWires.idx j :=
      fun ⟨p, hp⟩ ↦ W.disjIdxDirty _ _ _ hp.symm
    simp [x₁, hnt]
  have hr1 : (⟨bitsToNat (fun j ↦ x₁ (W.swapWires.idx j)), bitsToNat_lt _⟩ : Fin (2 ^ l)) = rIdx :=
    Fin.ext (by
      simp only [rIdx, bitsToNat_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hx₁_sw j])
  rw [hconj1, hr1]
  set x₂ : Fin m → Bool := fun q ↦
    if h : ∃ i : Fin b, W.out i = q then x₁ q ^^ x₁ (W.dirty rIdx h.choose) else x₁ q
  -- Step 5: U† |x₂⟩ = |x₃⟩ (where x₃ agrees with x on all wires except W.out!)
  set x₃ : Fin m → Bool := fun q ↦
    if h : ∃ i : Fin b, W.out i = q then x q ^^ x₁ (W.dirty rIdx h.choose) else x q
  have hx₃_idx : ∀ j : Fin (k - l), x₃ (W.selectWires.idx j) = x (W.selectWires.idx j) := fun j ↦ by
    have hno : ¬∃ i : Fin b, W.out i = W.selectWires.idx j :=
      fun ⟨i, hi⟩ ↦ W.disjIdxOut _ i hi.symm
    simp [x₃, hno]
  have hx₃_anc : ∀ j : Fin (k - l), x₃ (W.anc j) = false := fun j ↦ by
    have hno : ¬∃ i : Fin b, W.out i = W.anc j := fun ⟨i, hi⟩ ↦ W.disjAncOut j i hi.symm
    simp [x₃, hno, hanc j]
  have hU_x₃ : U.eval (ket x₃) = ket x₂ := by
    rw [hU_eval x₃ hx₃_idx hx₃_anc]
    congr 1; funext q
    by_cases hqo : ∃ i : Fin b, W.out i = q
    · obtain ⟨i, rfl⟩ := hqo
      have hnt : ¬∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = W.out i :=
        fun ⟨p, hp⟩ ↦ W.disjOutDirty i _ _ hp.symm
      have h1 : ∃ j : Fin b, W.out j = W.out i := ⟨i, rfl⟩
      simp [x₃, x₂, x₁, hnt, h1]
    · simp [x₃, x₂, x₁, hqo]
  rw [← hU_x₃, LayeredCircuit.eval_dagger_eval]
  -- Steps 6-8: S† · C · S |x₃⟩ cancels φ_{rIdx}, leaving data (qIdx * 2^l + rIdx) in W.out!
  have hconj2 := selectSwapDirty_conjugate_eval_ket W x₃
  have hx₃_sw : ∀ j : Fin l, x₃ (W.swapWires.idx j) = x (W.swapWires.idx j) := fun j ↦ by
    have hno : ¬∃ i : Fin b, W.out i = W.swapWires.idx j :=
      fun ⟨i, hi⟩ ↦ W.disjIdxOut _ i hi.symm
    simp [x₃, hno]
  have hr3 : (⟨bitsToNat (fun j ↦ x₃ (W.swapWires.idx j)), bitsToNat_lt _⟩ : Fin (2 ^ l)) = rIdx :=
    Fin.ext (by
      simp only [rIdx, bitsToNat_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hx₃_sw j])
  rw [hconj2, hr3]
  congr 1; funext q
  by_cases hqo : ∃ i : Fin b, W.out i = q
  · obtain ⟨i, rfl⟩ := hqo
    have h1 : ∃ j : Fin b, W.out j = W.out i := ⟨i, rfl⟩
    have hc : h1.choose = i := W.injOut h1.choose_spec
    simp only [h1, ↓reduceDIte, hc]
    have hno_dirty : ¬∃ j : Fin b, W.out j = W.dirty rIdx i :=
      fun ⟨j, hj⟩ ↦ W.disjOutDirty j rIdx i hj
    have hx₃_dirty : x₃ (W.dirty rIdx i) = x (W.dirty rIdx i) := by simp [x₃, hno_dirty]
    have hx₃_out : x₃ (W.out i) = (x (W.out i) ^^ x₁ (W.dirty rIdx i)) := by
      simp [x₃, h1, hc]
    have hx₁_dirty : x₁ (W.dirty rIdx i) =
        (x (W.dirty rIdx i) ^^ data (bitsToNat (fun j ↦ x (W.idx j))) i) := by
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hp_lt : rIdx.1 * b + i.1 < 2 ^ l * b := by
        calc rIdx.1 * b + i.1 < rIdx.1 * b + b := Nat.add_lt_add_left i.2 _
          _ = (rIdx.1 + 1) * b := by ring
          _ ≤ 2 ^ l * b := Nat.mul_le_mul_right b rIdx.2
      let p : Fin (2 ^ l * b) := ⟨rIdx.1 * b + i.1, hp_lt⟩
      have hpdiv : p.1 / b = rIdx.1 := by
        simp only [p]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i.2, zero_add]
      have hpmod : p.1 % b = i.1 := by
        simp only [p]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      have hpt : W.selectWires.tgt p = W.dirty rIdx i := by
        simp only [SelectSwapDirtyWires.selectWires]
        congr 1
        · exact Fin.ext hpdiv
        · exact Fin.ext hpmod
      have hex : ∃ p' : Fin (2 ^ l * b), W.selectWires.tgt p' = W.dirty rIdx i := ⟨p, hpt⟩
      have hch : hex.choose = p := W.selectWires.injTgt (hex.choose_spec.trans hpt.symm)
      simp only [x₁, hex, ↓reduceDIte, hch, blockData, hpdiv, hpmod, i.2, ← hsplit, hr,
        ↓reduceIte]
    rw [hx₃_out, hx₃_dirty, hx₁_dirty]
    cases x (W.out i) <;> cases x (W.dirty rIdx i) <;>
      cases data (bitsToNat (fun j ↦ x (W.idx j))) i <;> rfl
  · simp [x₃, hqo]

/-- Linearity theorem for `selectSwapDirty` on arbitrary (possibly entangled!) dirty states
(`main.tex:290`): for any `ψ : Qubits m` whose support has fixed index `xIdx`, clean ancillas
`|0⟩`, and arbitrary entangled amplitudes across dirty qubits and external environment qubits,
`selectSwapDirty` applies `X^{data r}` to `W.out` and acts as the identity on all other qubits. -/
theorem selectSwapDirty_eval_entangled_dirty {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (N : ℕ) (hN : N ≤ 2 ^ k)
    (data : ℕ → Fin b → Bool) (xIdx : Fin k → Bool)
    (hr : bitsToNat xIdx < N) (ψ : Qubits m)
    (hsupp : ∀ z : Fin m → Bool, ψ.ofLp z ≠ 0 →
      (∀ j : Fin k, z (W.idx j) = xIdx j) ∧ (∀ j : Fin (k - l), z (W.anc j) = false)) :
    (selectSwapDirty W N data).eval ψ =
      (xBitsCircuit W.out W.injOut (data (bitsToNat xIdx))).eval ψ := by
  have hexp : ψ = ∑ z : Fin m → Bool, ψ.ofLp z • ket z := by
    ext y; simp [ket_apply]
  rw [hexp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : ψ.ofLp z = 0
  · simp [hz]
  · obtain ⟨hz_idx, hz_anc⟩ := hsupp z hz
    have hidx_eq : bitsToNat (fun j ↦ z (W.idx j)) = bitsToNat xIdx := by
      simp only [bitsToNat_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [hz_idx j]
    rw [map_smul, map_smul,
      selectSwapDirty_eval_ket W N hN data z hz_anc (hidx_eq ▸ hr),
      xBitsCircuit_eval_ket, hidx_eq]

/-- Every measurement outcome branch of `selectSwapDirtyAdaptive` deterministically computes the
exact same garbage-free data-lookup output as `selectSwapDirty`. -/
theorem selectSwapDirtyAdaptive_evalBranch_ket {m k l b : ℕ} {hl : l ≤ k}
    (W : SelectSwapDirtyWires m k l b hl) (N : ℕ) (hN : N ≤ 2 ^ k)
    (data : ℕ → Fin b → Bool) (x : Fin m → Bool)
    (hanc : ∀ j : Fin (k - l), x (W.anc j) = false)
    (hr : bitsToNat (fun j ↦ x (W.idx j)) < N) (outs : List Bool) :
    (selectSwapDirtyAdaptive W N data).evalBranch outs (ket x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (selectSwapDirtyAdaptive W N data).numMeas) •
        (selectSwapDirty W N data).eval (ket x) := by
  set Ua := selectAdaptive W.selectWires (selectBlocks N l) (blockData l N data)
  set Uu := selectUnitary W.selectWires (selectBlocks N l) (blockData l N data)
  set S := swapNetworkPhaseIncorrect W.swapWires
  set M_mid : AdaptiveCircuit m := [.unitary S, .unitary W.copyOutCircuit, .unitary S.dagger]
  have hmid_meas : M_mid.numMeas = 0 := by simp [M_mid]
  have hM_le : selectBlocks N l ≤ 2 ^ (k - l) := selectBlocks_le_pow hl hN
  -- Step 1: evaluate Ua
  rw [selectSwapDirtyAdaptive, AdaptiveCircuit.evalBranch_append,
    AdaptiveCircuit.evalBranch_append, AdaptiveCircuit.evalBranch_append]
  rw [selectAdaptive_evalBranch_ket W.selectWires (selectBlocks N l) hM_le (blockData l N data)
    x hanc outs]
  -- Evaluate M_mid on Uu |x⟩
  rw [selectUnitary_eval_ket W.selectWires (selectBlocks N l) hM_le (blockData l N data) x hanc]
  set x₁ : Fin m → Bool := fun q ↦
    if bitsToNat (fun j ↦ x (W.selectWires.idx j)) < selectBlocks N l then
      if h : ∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = q then
        x q ^^ blockData l N data (bitsToNat (fun j ↦ x (W.selectWires.idx j))) h.choose
      else x q
    else x q
  rw [AdaptiveCircuit.evalBranch_smul]
  have hM_eval : ∀ z o, M_mid.evalBranch o (ket z) =
      S.dagger.eval (W.copyOutCircuit.eval (S.eval (ket z))) := fun z o ↦ by
    simp [M_mid]
  rw [hM_eval x₁, selectSwapDirty_conjugate_eval_ket W x₁]
  set r₁ : Fin (2 ^ l) := ⟨bitsToNat (fun j ↦ x₁ (W.swapWires.idx j)), bitsToNat_lt _⟩
  set x₂ : Fin m → Bool := fun q ↦
    if h : ∃ i : Fin b, W.out i = q then x₁ q ^^ x₁ (W.dirty r₁ h.choose) else x₁ q
  -- Second Ua is self-inverse on x₂!
  have hx₂_anc : ∀ j : Fin (k - l), x₂ (W.anc j) = false := fun j ↦ by
    have hno : ¬∃ i : Fin b, W.out i = W.anc j := fun ⟨i, hi⟩ ↦ W.disjAncOut j i hi.symm
    have hnt : ¬∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = W.anc j :=
      fun ⟨p, hp⟩ ↦ W.disjAncDirty j _ _ hp.symm
    simp [x₂, x₁, hno, hnt, hanc j]
  rw [AdaptiveCircuit.evalBranch_smul,
    selectAdaptive_evalBranch_ket W.selectWires (selectBlocks N l) hM_le (blockData l N data)
      x₂ hx₂_anc,
    smul_smul, selectUnitary_eval_ket W.selectWires (selectBlocks N l) hM_le (blockData l N data)
      x₂ hx₂_anc]
  -- Show Uu |x₂⟩ = Uu† |x₂⟩ (since Uu is a classical XOR involution on clean ancillas!)
  have hx₂_sel : ∀ j : Fin (k - l), x₂ (W.selectWires.idx j) = x (W.selectWires.idx j) := fun j ↦ by
    have hno : ¬∃ i : Fin b, W.out i = W.selectWires.idx j :=
      fun ⟨i, hi⟩ ↦ W.disjIdxOut _ i hi.symm
    have hnt : ¬∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = W.selectWires.idx j :=
      fun ⟨p, hp⟩ ↦ W.disjIdxDirty _ _ _ hp.symm
    simp [x₂, x₁, hno, hnt]
  have hUu_inv : (fun q ↦
      if bitsToNat (fun j ↦ x₂ (W.selectWires.idx j)) < selectBlocks N l then
        if h : ∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = q then
          x₂ q ^^ blockData l N data (bitsToNat (fun j ↦ x₂ (W.selectWires.idx j))) h.choose
        else x₂ q
      else x₂ q) =
      (fun q ↦ if h : ∃ i : Fin b, W.out i = q then x q ^^ x₁ (W.dirty r₁ h.choose) else x q) := by
    have hqeq : bitsToNat (fun j ↦ x₂ (W.selectWires.idx j)) =
        bitsToNat (fun j ↦ x (W.selectWires.idx j)) := by
      simp only [bitsToNat_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [hx₂_sel j]
    funext q; rw [hqeq]
    by_cases hqo : ∃ i : Fin b, W.out i = q
    · obtain ⟨i, rfl⟩ := hqo
      have hnt : ¬∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = W.out i :=
        fun ⟨p, hp⟩ ↦ W.disjOutDirty i _ _ hp.symm
      have h1 : ∃ j : Fin b, W.out j = W.out i := ⟨i, rfl⟩
      simp [x₂, x₁, hnt, h1]
    · by_cases hlt : bitsToNat (fun j ↦ x (W.selectWires.idx j)) < selectBlocks N l
      · by_cases hpt : ∃ p : Fin (2 ^ l * b), W.selectWires.tgt p = q
        · simp [x₂, x₁, hqo, hlt, hpt]
        · simp [x₂, x₁, hqo, hlt, hpt]
      · simp [x₂, x₁, hqo, hlt]
  rw [hUu_inv, AdaptiveCircuit.evalBranch_smul, hM_eval, selectSwapDirty_conjugate_eval_ket W]
  -- Match the RHS `selectSwapDirty_eval_ket`
  rw [selectSwapDirty_eval_ket W N hN data x hanc hr]
  congr 1
  · have hmeas : AdaptiveCircuit.numMeas (Ua ++ M_mid ++ Ua ++ M_mid) =
        Ua.numMeas + Ua.numMeas := by
      simp only [AdaptiveCircuit.numMeas_append, hmid_meas, add_zero]
    change _ = _ ^ (AdaptiveCircuit.numMeas (Ua ++ M_mid ++ Ua ++ M_mid))
    rw [hmeas, pow_add]
  · congr 1
    set x₃ : Fin m → Bool := fun q ↦
      if h : ∃ i : Fin b, W.out i = q then x q ^^ x₁ (W.dirty r₁ h.choose) else x q
    have hx₁_sw : ∀ j : Fin l, x₁ (W.swapWires.idx j) = x (W.swapWires.idx j) := fun j ↦ by
      have hnt : ¬∃ p, W.selectWires.tgt p = W.swapWires.idx j :=
        fun ⟨p, hp⟩ ↦ W.disjIdxDirty _ _ _ hp.symm
      simp [x₁, hnt]
    have hx₃_sw : ∀ j : Fin l, x₃ (W.swapWires.idx j) = x (W.swapWires.idx j) := fun j ↦ by
      have hno : ¬∃ i : Fin b, W.out i = W.swapWires.idx j :=
        fun ⟨i, hi⟩ ↦ W.disjIdxOut _ i hi.symm
      simp [x₃, hno]
    have hr1_eq : r₁ = ⟨bitsToNat (fun j ↦ x (W.swapWires.idx j)), bitsToNat_lt _⟩ :=
      Fin.ext (by
        simp only [r₁, bitsToNat_eq_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [hx₁_sw j])
    have hr3_eq : (⟨bitsToNat (fun j ↦ x₃ (W.swapWires.idx j)), bitsToNat_lt _⟩ : Fin (2 ^ l)) =
        r₁ :=
      Fin.ext (by
        rw [hr1_eq]; simp only [bitsToNat_eq_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [hx₃_sw j])
    rw [hr3_eq]
    funext q
    by_cases hqo : ∃ i : Fin b, W.out i = q
    · obtain ⟨i, rfl⟩ := hqo
      have h1 : ∃ j : Fin b, W.out j = W.out i := ⟨i, rfl⟩
      have hc : h1.choose = i := W.injOut h1.choose_spec
      simp only [h1, ↓reduceDIte, hc]
      have hno_dirty : ¬∃ j : Fin b, W.out j = W.dirty r₁ i :=
        fun ⟨j, hj⟩ ↦ W.disjOutDirty j r₁ i hj
      have hsplit := bitsToNat_split W x
      have hq_lt : bitsToNat (fun j ↦ x (W.selectWires.idx j)) < selectBlocks N l := by
        simp only [selectBlocks]
        have hpos : 0 < 2 ^ l := by positivity
        rw [Nat.lt_div_iff_mul_lt hpos]
        have : (bitsToNat (fun j ↦ x (W.selectWires.idx j)) + 1) * 2 ^ l =
            bitsToNat (fun j ↦ x (W.selectWires.idx j)) * 2 ^ l + 2 ^ l := by ring
        have hr1lt : bitsToNat (fun j ↦ x (W.swapWires.idx j)) < 2 ^ l := bitsToNat_lt _
        omega
      have hx₁_dirty : x₁ (W.dirty r₁ i) =
          (x (W.dirty r₁ i) ^^ data (bitsToNat (fun j ↦ x (W.idx j))) i) := by
        have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        have hp_lt : r₁.1 * b + i.1 < 2 ^ l * b := by
          calc r₁.1 * b + i.1 < r₁.1 * b + b := Nat.add_lt_add_left i.2 _
            _ = (r₁.1 + 1) * b := by ring
            _ ≤ 2 ^ l * b := Nat.mul_le_mul_right b r₁.2
        let p : Fin (2 ^ l * b) := ⟨r₁.1 * b + i.1, hp_lt⟩
        have hpdiv : p.1 / b = r₁.1 := by
          simp only [p]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i.2, zero_add]
        have hpmod : p.1 % b = i.1 := by
          simp only [p]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        have hpt : W.selectWires.tgt p = W.dirty r₁ i := by
          simp only [SelectSwapDirtyWires.selectWires]
          congr 1
          · exact Fin.ext hpdiv
          · exact Fin.ext hpmod
        have hex : ∃ p' : Fin (2 ^ l * b), W.selectWires.tgt p' = W.dirty r₁ i := ⟨p, hpt⟩
        have hch : hex.choose = p := W.selectWires.injTgt (hex.choose_spec.trans hpt.symm)
        have hidx_eq : bitsToNat (fun j ↦ x (W.selectWires.idx j)) * 2 ^ l + r₁.1 =
            bitsToNat (fun j ↦ x (W.idx j)) := by
          rw [hsplit, hr1_eq]
        simp only [x₁, hq_lt, ↓reduceIte, hex, ↓reduceDIte, hch, blockData, hpdiv, hpmod, i.2,
          hidx_eq, hr, ↓reduceIte]
      simp only [hno_dirty, ↓reduceDIte, hx₁_dirty]
      cases x (W.out i) <;> cases x (W.dirty r₁ i) <;>
        cases data (bitsToNat (fun j ↦ x (W.idx j))) i <;> rfl
    · simp [hqo]

/-- Optimal `O(√(bN))` T-count theorem for `selectSwapDirty` (`main.tex:243,264`):
when `1 ≤ N ≤ 2^k` and `1 ≤ b`, choosing `l := min k (Nat.log 2 (max 1 (Nat.sqrt (N / b))))`
yields `selectSwapDirty` T-count at most `80 * Nat.sqrt (b * N) + 16 * b + 16 * k + 16`. -/
theorem selectSwapDirty_optimal_bound {k N b : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ 2 ^ k) (hb : 1 ≤ b) :
    let l := min k (Nat.log 2 (max 1 (Nat.sqrt (N / b))))
    l ≤ k ∧
    16 * (selectBlocks N l + (k - l)) + 16 * b * (2 ^ l - 1) ≤
      80 * Nat.sqrt (b * N) + 16 * b + 16 * k + 16 := by
  intro l
  refine ⟨Nat.min_le_left _ _, ?_⟩
  set s : ℕ := max 1 (Nat.sqrt (N / b))
  have hs1 : 1 ≤ s := le_max_left 1 _
  have hpow_le : 2 ^ l ≤ s :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _))
      (Nat.pow_log_le_self 2 (by omega))
  have hsq_b : b * Nat.sqrt (N / b) ≤ Nat.sqrt (b * N) := by
    rw [Nat.le_sqrt]
    calc (b * Nat.sqrt (N / b)) * (b * Nat.sqrt (N / b))
        = b * (b * (Nat.sqrt (N / b) * Nat.sqrt (N / b))) := by ring
      _ ≤ b * (b * (N / b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
      _ ≤ b * N := Nat.mul_le_mul_left _ (Nat.mul_div_le N b)
  have hb_mul : b * 2 ^ l ≤ Nat.sqrt (b * N) + b := by
    rcases le_or_gt (Nat.sqrt (N / b)) 1 with h1 | hgt
    · have hl1 : 2 ^ l ≤ 1 := (max_eq_left h1) ▸ hpow_le
      calc b * 2 ^ l ≤ b * 1 := Nat.mul_le_mul_left b hl1
        _ ≤ Nat.sqrt (b * N) + b := by omega
    · calc b * 2 ^ l ≤ b * Nat.sqrt (N / b) :=
            Nat.mul_le_mul_left b ((max_eq_right (by omega : 1 ≤ Nat.sqrt (N / b))) ▸ hpow_le)
        _ ≤ Nat.sqrt (b * N) + b := by omega
  have hblk : selectBlocks N l ≤ 4 * Nat.sqrt (b * N) + 1 := by
    by_cases hbN : b ≤ N
    · by_cases hlk : k ≤ Nat.log 2 s
      · have hsel1 : selectBlocks N l ≤ 1 := by
          rw [show l = k from Nat.min_eq_left hlk]
          simpa [Nat.sub_self] using selectBlocks_le_pow le_rfl hNk
        omega
      · have hl_eq : l = Nat.log 2 s := Nat.min_eq_right (Nat.le_of_not_ge hlk)
        have hlt_pow : s < 2 ^ (l + 1) := by
          rw [hl_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) s
        have hs1_le : Nat.sqrt (N / b) + 1 ≤ 2 * 2 ^ l := by
          have : Nat.sqrt (N / b) ≤ s := le_max_right _ _
          have : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
          omega
        have hb_le_sq : b ≤ Nat.sqrt (b * N) := by
          rw [Nat.le_sqrt]; exact Nat.mul_le_mul_left b hbN
        have hsq2 : b * (Nat.sqrt (N / b) + 1) ≤ 2 * Nat.sqrt (b * N) := by
          have : b * (Nat.sqrt (N / b) + 1) = b * Nat.sqrt (N / b) + b := by ring
          omega
        have hstrict : N ≤ b * ((Nat.sqrt (N / b) + 1) * (Nat.sqrt (N / b) + 1)) := by
          have hdiv := Nat.div_add_mod N b
          have hmod : N % b < b := Nat.mod_lt N (by omega)
          have h1 : N / b + 1 ≤ (Nat.sqrt (N / b) + 1) * (Nat.sqrt (N / b) + 1) :=
            Nat.lt_succ_sqrt (N / b)
          have h2 : b * (N / b) + b = b * (N / b + 1) := by ring
          calc N = b * (N / b) + N % b := hdiv.symm
            _ ≤ b * (N / b) + b := by omega
            _ = b * (N / b + 1) := h2
            _ ≤ b * ((Nat.sqrt (N / b) + 1) * (Nat.sqrt (N / b) + 1)) :=
                Nat.mul_le_mul_left b h1
        have hN_le : N ≤ (4 * Nat.sqrt (b * N)) * 2 ^ l := by
          calc N ≤ b * ((Nat.sqrt (N / b) + 1) * (Nat.sqrt (N / b) + 1)) := hstrict
            _ = (Nat.sqrt (N / b) + 1) * (b * (Nat.sqrt (N / b) + 1)) := by ring
            _ ≤ (2 * 2 ^ l) * (2 * Nat.sqrt (b * N)) := Nat.mul_le_mul hs1_le hsq2
            _ = (4 * Nat.sqrt (b * N)) * 2 ^ l := by ring
        simp only [selectBlocks]
        have hpos : 0 < 2 ^ l := by positivity
        rw [Nat.div_le_iff_le_mul_add_pred hpos]
        have hmul : 2 ^ l * (4 * Nat.sqrt (b * N) + 1) =
            (4 * Nat.sqrt (b * N)) * 2 ^ l + 2 ^ l := by ring
        omega
    · have hN_le_sq : N ≤ Nat.sqrt (b * N) := by
        rw [Nat.le_sqrt]; exact Nat.mul_le_mul_right N (by omega)
      simp only [selectBlocks]
      have hpos : 0 < 2 ^ l := by positivity
      have hdiv : (N + 2 ^ l - 1) / 2 ^ l ≤ N := by
        rw [Nat.div_le_iff_le_mul_add_pred hpos]
        have h1 : N ≤ 2 ^ l * N := Nat.le_mul_of_pos_left N hpos
        omega
      omega
  have hb_sub : b * (2 ^ l - 1) ≤ Nat.sqrt (b * N) + b :=
    le_trans (Nat.mul_le_mul_left b (Nat.sub_le _ _)) hb_mul
  have h16 : 16 * b * (2 ^ l - 1) = 16 * (b * (2 ^ l - 1)) := by ring
  omega

end Papers.arxiv_1812_00954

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unary-Iteration `Select` Data-Lookup Oracle

This module formalizes the unary-iteration `Select` operator (`main.tex:250-255`, Figure 1a,
Table 2 row 1) of Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`) in both purely unitary
(`≤ 8(N + k)` T-gates) and measurement-assisted adaptive (`≤ 4(N + k)` T-gates, using Gidney's
`0`-T uncomputation) forms, with logarithmic-depth Clifford fanout for controlled-`X^{a_x}`.

## Main definitions

* `xBitsCircuit`, `writeBitsCircuit`: `0`-T parallel `X^{bits}` and logarithmic-depth fanout
  controlled-`X^{bits}` circuits.
* `SelectWires`, `selectUnitary`, `selectAdaptive`: unary-iteration `Select` operator.
* `AdaptiveCircuit.evalBranch`: deterministic branch evaluation for measurement-assisted circuits.

## Main results

* `selectUnitary_tCount_le`, `selectUnitary_tDepth_le`, `selectUnitary_eval_ket`:
  exact unitary `Select` with `≤ 8(N + k)` T-gates and `0` phase error.
* `selectAdaptive_tCount_le`, `selectAdaptive_evalBranch_ket`:
  measurement-assisted `Select` with `≤ 4(N + k)` T-gates (Table 2 row 1).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-! ### Bit-string XOR gadgets (`X^{a_x}` and controlled-`X^{a_x}`) -/

/-- Full basis-state action of `margolusToffoliCircuit.dagger`: identical to
`margolusToffoliCircuit` since it is a Hermitian involution on computational basis states. -/
theorem margolusToffoliCircuit_dagger_eval_ket (z : Fin 3 → Bool) :
    margolusToffoliCircuit.dagger.eval (ket z) =
      (if z 0 && !z 1 && z 2 then (-1 : ℂ) else 1) •
        ket (Function.update z 2 (z 2 ^^ (z 0 && z 1))) := by
  let w : Fin 3 → Bool := Function.update z 2 (z 2 ^^ (z 0 && z 1))
  let c : ℂ := if z 0 && !z 1 && z 2 then (-1 : ℂ) else 1
  have hc2 : c * c = 1 := by simp only [c]; split_ifs <;> norm_num
  have hMw : margolusToffoliCircuit.eval (ket w) = c • ket z := by
    rw [margolusToffoliCircuit_eval_ket]
    have hcond : (w 0 && !w 1 && w 2) = (z 0 && !z 1 && z 2) := by
      cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz2 : z 2 <;>
        simp [w, hz0, hz1, hz2]
    have hupd : Function.update w 2 (w 2 ^^ (w 0 && w 1)) = z := by
      funext i; fin_cases i <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz2 : z 2 <;>
        simp [w, Function.update, hz0, hz1, hz2]
    rw [hcond, hupd]
  calc margolusToffoliCircuit.dagger.eval (ket z)
      = (c * c) • margolusToffoliCircuit.dagger.eval (ket z) := by rw [hc2, one_smul]
    _ = c • margolusToffoliCircuit.dagger.eval (c • ket z) := by rw [map_smul, smul_smul]
    _ = c • margolusToffoliCircuit.dagger.eval (margolusToffoliCircuit.eval (ket w)) := by
          rw [hMw]
    _ = c • ket w := by rw [LayeredCircuit.eval_dagger_eval]

/-- Exact clean inverse of `margolusToffoliCircuit`: uncomputes `|a, b, a ∧ b⟩ ↦ |a, b, 0⟩`
with zero phase error (`4` T-gates, `T`-depth `4`). -/
theorem margolusToffoliCircuit_dagger_eval_ket_clean (z : Fin 3 → Bool)
    (hz2 : z 2 = (z 0 && z 1)) :
    margolusToffoliCircuit.dagger.eval (ket z) = ket (Function.update z 2 false) := by
  rw [margolusToffoliCircuit_dagger_eval_ket]
  have hc : (z 0 && !z 1 && z 2) = false := by
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp [hz2, hz0, hz1]
  have h2 : (z 2 ^^ (z 0 && z 1)) = false := by simp [hz2]
  simp [hc, h2]

/-- Parallel single-layer `X^{bits}` circuit on target register `tgt` (`0` T-gates, depth `1`). -/
def xBitsCircuit {m B : ℕ} (tgt : Fin B → Fin m) (htgt : Function.Injective tgt)
    (bits : Fin B → Bool) : LayeredCircuit m :=
  LayeredCircuit.ofLayer
    (((List.finRange B).filter (fun i ↦ bits i)).map fun i ↦ CliffordTGate.x (tgt i))
    (by
      rw [List.pairwise_map]
      refine ((List.nodup_finRange B).filter _).imp_of_mem fun {i j} _ _ hij ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_x, Finset.mem_singleton] at hq1 hq2
      exact hij (htgt (hq1.symm.trans hq2)))

theorem xBitsCircuit_tCount {m B : ℕ} (tgt : Fin B → Fin m) (htgt : Function.Injective tgt)
    (bits : Fin B → Bool) : (xBitsCircuit tgt htgt bits).tCount = 0 := by
  simp only [xBitsCircuit, LayeredCircuit.tCount_ofLayer, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  simp

theorem xBitsCircuit_tDepth {m B : ℕ} (tgt : Fin B → Fin m) (htgt : Function.Injective tgt)
    (bits : Fin B → Bool) : (xBitsCircuit tgt htgt bits).tDepth = 0 := by
  simp only [xBitsCircuit, LayeredCircuit.tDepth_ofLayer]
  have hfalse : (((List.finRange B).filter (fun i ↦ bits i)).map fun i ↦
      CliffordTGate.x (tgt i)).any CliffordTGate.isT = false := by
    rw [List.any_eq_false]
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simp
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem xBitsCircuit_eval_ket {m B : ℕ} (tgt : Fin B → Fin m) (htgt : Function.Injective tgt)
    (bits : Fin B → Bool) (x : Fin m → Bool) :
    (xBitsCircuit tgt htgt bits).eval (ket x) =
      ket (fun q ↦ if h : ∃ i : Fin B, tgt i = q then x q ^^ bits h.choose else x q) := by
  simp only [xBitsCircuit, LayeredCircuit.eval_ofLayer]
  have haux : ∀ (l : List (Fin B)), l.Nodup → ∀ y : Fin m → Bool,
      Circuit.eval ((l.map fun i ↦ CliffordTGate.x (tgt i)).map CliffordTGate.toPlacedGate)
        (ket y) =
      ket (fun q ↦ if ∃ i ∈ l, tgt i = q then !y q else y q) := by
    intro l hl y
    induction l generalizing y with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, Circuit.eval_cons, CliffordTGate.eval_x_ket]
      rw [ih his_nd]
      congr 1; funext q
      by_cases hqis : ∃ j ∈ is, tgt j = q
      · obtain ⟨j, hj, rfl⟩ := hqis
        have hne : tgt j ≠ tgt i := fun h ↦ hi_not (htgt h ▸ hj)
        have h1 : ∃ j' ∈ is, tgt j' = tgt j := ⟨j, hj, rfl⟩
        have hex2 : ∃ j' ∈ i :: is, tgt j' = tgt j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
        simp only [h1, hex2, ↓reduceIte, Function.update_of_ne hne]
      · by_cases hqi : q = tgt i
        · subst hqi
          have hex2 : ∃ j' ∈ i :: is, tgt j' = tgt i := ⟨i, List.mem_cons_self .., rfl⟩
          simp only [hqis, hex2, ↓reduceIte, Function.update_self]
        · have hex2 : ¬∃ j' ∈ i :: is, tgt j' = q := by
            rintro ⟨j', hj', rfl⟩
            rcases List.mem_cons.mp hj' with rfl | hm
            · exact hqi rfl
            · exact hqis ⟨j', hm, rfl⟩
          simp only [hqis, hex2, ↓reduceIte, Function.update_of_ne hqi]
  rw [haux _ ((List.nodup_finRange B).filter _) x]
  congr 1; funext q
  by_cases hq : ∃ i : Fin B, tgt i = q
  · obtain ⟨i, rfl⟩ := hq
    have h1 : ∃ j : Fin B, tgt j = tgt i := ⟨i, rfl⟩
    have hc : h1.choose = i := htgt h1.choose_spec
    simp only [h1, ↓reduceDIte, hc]
    by_cases hb : bits i
    · have hmem : ∃ j ∈ (List.finRange B).filter (fun i ↦ bits i), tgt j = tgt i :=
        ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hb⟩, rfl⟩
      simp only [hmem, ↓reduceIte, hb, Bool.xor_true]
    · have hnmem : ¬∃ j ∈ (List.finRange B).filter (fun i ↦ bits i), tgt j = tgt i := by
        rintro ⟨j, hj, hij⟩
        have hji := htgt hij
        subst hji
        exact hb (List.mem_filter.mp hj).2
      simp only [hnmem, ↓reduceIte, hb, Bool.xor_false]
  · have hnmem : ¬∃ j ∈ (List.finRange B).filter (fun i ↦ bits i), tgt j = q :=
      fun ⟨j, _, hj⟩ ↦ hq ⟨j, hj⟩
    simp only [hq, hnmem, ↓reduceIte, ↓reduceDIte]

/-- Logarithmic-depth `0`-T controlled-`X^{bits}` circuit using `cnotFanoutOpt` (`main.tex:254`). -/
def writeBitsCircuit {m B : ℕ} (ctrl : Fin m) (tgt : Fin B → Fin m) (htgt : Function.Injective tgt)
    (hdisj : ∀ i : Fin B, ctrl ≠ tgt i) (bits : Fin B → Bool) : LayeredCircuit m :=
  cnotFanoutOpt ctrl
    (((List.finRange B).filter (fun i ↦ bits i)).map tgt)
    (((List.nodup_finRange B).filter _).map htgt)
    (fun h ↦ by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact hdisj i hi.symm)

theorem writeBitsCircuit_tCount {m B : ℕ} (ctrl : Fin m) (tgt : Fin B → Fin m)
    (htgt : Function.Injective tgt) (hdisj : ∀ i, ctrl ≠ tgt i) (bits : Fin B → Bool) :
    (writeBitsCircuit ctrl tgt htgt hdisj bits).tCount = 0 :=
  cnotFanoutOpt_tCount ..

theorem writeBitsCircuit_tDepth {m B : ℕ} (ctrl : Fin m) (tgt : Fin B → Fin m)
    (htgt : Function.Injective tgt) (hdisj : ∀ i, ctrl ≠ tgt i) (bits : Fin B → Bool) :
    (writeBitsCircuit ctrl tgt htgt hdisj bits).tDepth = 0 :=
  cnotFanoutOpt_tDepth ..

theorem writeBitsCircuit_depth_le {m B : ℕ} (ctrl : Fin m) (tgt : Fin B → Fin m)
    (htgt : Function.Injective tgt) (hdisj : ∀ i, ctrl ≠ tgt i) (bits : Fin B → Bool) :
    (writeBitsCircuit ctrl tgt htgt hdisj bits).depth ≤ cnotOptDepth B := by
  have h1 := cnotFanoutOpt_depth_le ctrl (((List.finRange B).filter (fun i ↦ bits i)).map tgt)
    (((List.nodup_finRange B).filter _).map htgt) (fun h ↦ by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h; exact hdisj i hi.symm)
  have hlen : (((List.finRange B).filter (fun i ↦ bits i)).map tgt).length ≤ B := by
    rw [List.length_map]
    calc ((List.finRange B).filter (fun i ↦ bits i)).length ≤ (List.finRange B).length :=
          List.length_filter_le _ _
      _ = B := List.length_finRange
  exact le_trans h1 (cnotOptDepth_le_of_le (le_trans hlen (le_cnotMaxTargets_cnotOptDepth B)))

theorem writeBitsCircuit_eval_ket {m B : ℕ} (ctrl : Fin m) (tgt : Fin B → Fin m)
    (htgt : Function.Injective tgt) (hdisj : ∀ i, ctrl ≠ tgt i) (bits : Fin B → Bool)
    (x : Fin m → Bool) :
    (writeBitsCircuit ctrl tgt htgt hdisj bits).eval (ket x) =
      ket (fun q ↦ if h : ∃ i : Fin B, tgt i = q then x q ^^ (x ctrl && bits h.choose)
        else x q) := by
  rw [writeBitsCircuit, cnotFanoutOpt_eval_ket]
  congr 1; funext q
  rw [fanoutMap_apply]
  by_cases hq : ∃ i : Fin B, tgt i = q
  · obtain ⟨i, rfl⟩ := hq
    have h1 : ∃ j : Fin B, tgt j = tgt i := ⟨i, rfl⟩
    have hc : h1.choose = i := htgt h1.choose_spec
    simp only [h1, ↓reduceDIte, hc]
    by_cases hb : bits i
    · have hmem : tgt i ∈ ((List.finRange B).filter (fun j ↦ bits j)).map tgt :=
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hb⟩, rfl⟩
      simp [hmem, hb]
    · have hnmem : tgt i ∉ ((List.finRange B).filter (fun j ↦ bits j)).map tgt := by
        intro h; obtain ⟨j, hj, hij⟩ := List.mem_map.mp h
        have hji := htgt hij; subst hji
        exact hb (List.mem_filter.mp hj).2
      simp [hnmem, hb]
  · have hnmem : q ∉ ((List.finRange B).filter (fun j ↦ bits j)).map tgt := by
      intro h; obtain ⟨j, _, hj⟩ := List.mem_map.mp h; exact hq ⟨j, hj⟩
    simp [hq, hnmem]

/-! ### Unary-iteration `Select` operator (`main.tex:250-255`, Fig. 1a, Table 2 row 1) -/

/-- Wire layout for a `k`-index-qubit, `B`-target-qubit unary-iteration `Select` circuit
using `k` clean ancillas (`B + 2k` total qubits, `main.tex:235`). -/
structure SelectWires (m k B : ℕ) where
  /-- Index qubits `x_0, ..., x_{k-1}` (LSB first). -/
  idx : Fin k → Fin m
  /-- Clean ancilla qubits initialized to `|0⟩` and restored to `|0⟩`. -/
  anc : Fin k → Fin m
  /-- Target register qubits receiving `X^{a_x}`. -/
  tgt : Fin B → Fin m
  /-- Index wires are distinct. -/
  injIdx : Function.Injective idx
  /-- Ancilla wires are distinct. -/
  injAnc : Function.Injective anc
  /-- Target wires are distinct. -/
  injTgt : Function.Injective tgt
  /-- Index and ancilla wires are disjoint. -/
  disjIdxAnc : ∀ i j, idx i ≠ anc j
  /-- Index and target wires are disjoint. -/
  disjIdxTgt : ∀ i j, idx i ≠ tgt j
  /-- Ancilla and target wires are disjoint. -/
  disjAncTgt : ∀ i j, anc i ≠ tgt j

/-- Value of the lowest `r` index bits of `W.idx` in state `x`. -/
def lowIndexNat {m k B : ℕ} (W : SelectWires m k B) (r : ℕ) (hr : r ≤ k)
    (x : Fin m → Bool) : ℕ :=
  (Finset.univ : Finset (Fin r)).sum fun j ↦
    if x (W.idx ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) then 2 ^ j.1 else 0

theorem lowIndexNat_zero {m k B : ℕ} (W : SelectWires m k B) (x : Fin m → Bool) :
    lowIndexNat W 0 (Nat.zero_le k) x = 0 := by
  simp [lowIndexNat]

theorem lowIndexNat_succ {m k B : ℕ} (W : SelectWires m k B) {r : ℕ} (hr : r + 1 ≤ k)
    (x : Fin m → Bool) :
    lowIndexNat W (r + 1) hr x =
      lowIndexNat W r (Nat.le_of_succ_le hr) x +
        if x (W.idx ⟨r, hr⟩) then 2 ^ r else 0 := by
  simp [lowIndexNat, Fin.sum_univ_castSucc]

theorem lowIndexNat_lt {m k B : ℕ} (W : SelectWires m k B) (r : ℕ) (hr : r ≤ k)
    (x : Fin m → Bool) : lowIndexNat W r hr x < 2 ^ r := by
  have h := bitsToNat_lt (fun j : Fin r ↦ x (W.idx ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩))
  simpa [lowIndexNat, bitsToNat_eq_sum] using h

theorem lowIndexNat_full {m k B : ℕ} (W : SelectWires m k B) (x : Fin m → Bool) :
    lowIndexNat W k le_rfl x = bitsToNat (fun j ↦ x (W.idx j)) := by
  simp [lowIndexNat, bitsToNat_eq_sum]

private theorem SelectWires.hbit {m k B : ℕ} (W : SelectWires m k B) {r : ℕ} (hr : r + 1 ≤ k) :
    ∀ c, some (W.idx ⟨r, hr⟩) = some c →
      (∀ j : Fin k, j.1 < r → c ≠ W.idx j) ∧
      (∀ j : Fin k, j.1 < r → c ≠ W.anc j) ∧
      (∀ i : Fin B, c ≠ W.tgt i) := by
  intro c hc; injection hc with hc; subst hc
  exact ⟨fun j hj h ↦ absurd (congrArg Fin.val (W.injIdx h)) (Nat.ne_of_gt hj),
    fun j _ ↦ W.disjIdxAnc ⟨r, hr⟩ j, fun i ↦ W.disjIdxTgt ⟨r, hr⟩ i⟩

private theorem SelectWires.hanc {m k B : ℕ} (W : SelectWires m k B) {r : ℕ} (hr : r + 1 ≤ k) :
    ∀ a, some (W.anc ⟨r, hr⟩) = some a →
      (∀ j : Fin k, j.1 < r → a ≠ W.idx j) ∧
      (∀ j : Fin k, j.1 < r → a ≠ W.anc j) ∧
      (∀ i : Fin B, a ≠ W.tgt i) := by
  intro a ha; injection ha with ha; subst ha
  exact ⟨fun j _ ↦ (W.disjIdxAnc j ⟨r, hr⟩).symm,
    fun j hj h ↦ absurd (congrArg Fin.val (W.injAnc h)) (Nat.ne_of_gt hj),
    fun i ↦ W.disjAncTgt ⟨r, hr⟩ i⟩

/-- Recursive binary-tree unary-iteration `Select` circuit (purely unitary, using `4`-T
`margolusToffoliCircuit` and its `4`-T `.dagger` for exact zero-phase compute/uncompute). -/
def selectUnitaryAux {m k B : ℕ} (W : SelectWires m k B) (data : ℕ → Fin B → Bool) :
    (r : ℕ) → (hr : r ≤ k) → (ctrl : Option (Fin m)) →
    (hctrl : ∀ c, ctrl = some c →
      (∀ j : Fin k, j.1 < r → c ≠ W.idx j) ∧
      (∀ j : Fin k, j.1 < r → c ≠ W.anc j) ∧
      (∀ i : Fin B, c ≠ W.tgt i)) →
    (off len : ℕ) → LayeredCircuit m
  | _, _, _, _, _, 0 => LayeredCircuit.empty m
  | 0, _, none, _, off, _ + 1 => xBitsCircuit W.tgt W.injTgt (data off)
  | 0, _, some c, hctrl, off, _ + 1 =>
      writeBitsCircuit c W.tgt W.injTgt (hctrl c rfl).2.2 (data off)
  | r + 1, hr, none, _, off, len@(_ + 1) =>
      let bitW : Fin m := W.idx ⟨r, hr⟩
      let half : ℕ := 2 ^ r
      let leftC :=
        LayeredCircuit.appendList
          [LayeredCircuit.single (CliffordTGate.x bitW),
           selectUnitaryAux W data r (Nat.le_of_succ_le hr) (some bitW) (W.hbit hr) off
             (min len half),
           LayeredCircuit.single (CliffordTGate.x bitW)]
      if len ≤ half then leftC
      else
        leftC.append
          (selectUnitaryAux W data r (Nat.le_of_succ_le hr) (some bitW) (W.hbit hr)
            (off + half) (len - half))
  | r + 1, hr, some c, hctrl, off, len@(_ + 1) =>
      let bitW : Fin m := W.idx ⟨r, hr⟩
      let ancW : Fin m := W.anc ⟨r, hr⟩
      let hcb : c ≠ bitW := (hctrl c rfl).1 ⟨r, hr⟩ (Nat.lt_succ_self r)
      let hca : c ≠ ancW := (hctrl c rfl).2.1 ⟨r, hr⟩ (Nat.lt_succ_self r)
      let hba : bitW ≠ ancW := W.disjIdxAnc ⟨r, hr⟩ ⟨r, hr⟩
      let e : Fin 3 ↪ Fin m := emb3 c bitW ancW hcb hca hba
      let half : ℕ := 2 ^ r
      if len ≤ half then
        LayeredCircuit.appendList
          [LayeredCircuit.single (CliffordTGate.x bitW),
           margolusToffoliCircuit.mapWires e,
           LayeredCircuit.single (CliffordTGate.x bitW),
           selectUnitaryAux W data r (Nat.le_of_succ_le hr) (some ancW) (W.hanc hr) off len,
           LayeredCircuit.single (CliffordTGate.x bitW),
           margolusToffoliCircuit.dagger.mapWires e,
           LayeredCircuit.single (CliffordTGate.x bitW)]
      else
        LayeredCircuit.appendList
          [LayeredCircuit.single (CliffordTGate.x bitW),
           margolusToffoliCircuit.mapWires e,
           LayeredCircuit.single (CliffordTGate.x bitW),
           selectUnitaryAux W data r (Nat.le_of_succ_le hr) (some ancW) (W.hanc hr) off half,
           LayeredCircuit.single (CliffordTGate.cnot c ancW hca),
           selectUnitaryAux W data r (Nat.le_of_succ_le hr) (some ancW) (W.hanc hr)
             (off + half) (len - half),
           margolusToffoliCircuit.dagger.mapWires e]

/-- Purely unitary unary-iteration `Select` circuit (`main.tex:250-255`, Fig. 1a) on `N` entries
with `B` target bits and `k` index bits (`N ≤ 2^k`). -/
def selectUnitary {m k B : ℕ} (W : SelectWires m k B) (N : ℕ) (data : ℕ → Fin B → Bool) :
    LayeredCircuit m :=
  selectUnitaryAux W data k le_rfl none (fun _ h ↦ by cases h) 0 N

private theorem selectUnitaryAux_tCount_full {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (c : Fin m) (hctrl) (off : ℕ) :
    (selectUnitaryAux W data r hr (some c) hctrl off (2 ^ r)).tCount = 8 * (2 ^ r - 1) := by
  induction r generalizing c off with
  | zero =>
    simp only [pow_zero, selectUnitaryAux, writeBitsCircuit_tCount]; rfl
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) := by positivity
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hnotle : ¬(2 ^ (r + 1) ≤ 2 ^ r) := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have : 0 < 2 ^ r := by positivity
      omega
    have hsub : 2 ^ (r + 1) - 2 ^ r = 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    rw [hn, selectUnitaryAux]
    simp only [← hn, hnotle, ↓reduceIte, LayeredCircuit.tCount_appendList, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single,
      LayeredCircuit.tCount_mapWires, LayeredCircuit.tCount_dagger,
      margolusToffoliCircuit_tCount, hsub, ih]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    change 0 + (4 + (0 + (8 * (2 ^ r - 1) + (0 + (8 * (2 ^ r - 1) + (4 + 0)))))) = _
    omega

private theorem selectUnitaryAux_tCount_some_le {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (c : Fin m) (hctrl) (off len : ℕ)
    (hlen : 1 ≤ len) :
    (selectUnitaryAux W data r hr (some c) hctrl off len).tCount ≤ 8 * (len - 1 + r) := by
  induction r generalizing c off len with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
    simp only [selectUnitaryAux, writeBitsCircuit_tCount, Nat.zero_le]
  | succ r ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
    rw [selectUnitaryAux]
    split_ifs with hle
    · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
        LayeredCircuit.tCount_dagger, margolusToffoliCircuit_tCount]
      have hrec := ih (Nat.le_of_succ_le hr) (W.anc ⟨r, hr⟩) (W.hanc hr) off n.succ (by omega)
      change 0 + (4 + (0 + (_ + (0 + (4 + (0 + 0)))))) ≤ _
      omega
    · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
        LayeredCircuit.tCount_dagger, margolusToffoliCircuit_tCount]
      have hfull := selectUnitaryAux_tCount_full W data r (Nat.le_of_succ_le hr) (W.anc ⟨r, hr⟩)
        (W.hanc hr) off
      have hrec := ih (Nat.le_of_succ_le hr) (W.anc ⟨r, hr⟩) (W.hanc hr) (off + 2 ^ r)
        (n.succ - 2 ^ r) (by omega)
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      change 0 + (4 + (0 + (_ + (0 + (_ + (4 + 0)))))) ≤ _
      omega

theorem selectUnitary_tCount_le {m k B : ℕ} (W : SelectWires m k B) (N : ℕ)
    (data : ℕ → Fin B → Bool) :
    (selectUnitary W N data).tCount ≤ 8 * (N + k) := by
  cases N with
  | zero => simp [selectUnitary, selectUnitaryAux]
  | succ n =>
    cases k with
    | zero => simp [selectUnitary, selectUnitaryAux, xBitsCircuit_tCount]
    | succ k =>
      simp only [selectUnitary, selectUnitaryAux]
      split_ifs with hle
      · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, LayeredCircuit.tCount_single, Nat.min_eq_left hle]
        have hrec := selectUnitaryAux_tCount_some_le W data k (Nat.le_succ k)
          (W.idx ⟨k, Nat.le_refl _⟩) (W.hbit (Nat.le_refl _)) 0 n.succ (by omega)
        change 0 + (_ + (0 + 0)) ≤ _
        omega
      · simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_appendList, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single,
          Nat.min_eq_right (Nat.le_of_not_ge hle), zero_add]
        have hfull := selectUnitaryAux_tCount_full W data k (Nat.le_succ k)
          (W.idx ⟨k, Nat.le_refl _⟩) (W.hbit (Nat.le_refl _)) 0
        have hrec := selectUnitaryAux_tCount_some_le W data k (Nat.le_succ k)
          (W.idx ⟨k, Nat.le_refl _⟩) (W.hbit (Nat.le_refl _)) (2 ^ k) (n.succ - 2 ^ k) (by omega)
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        change 0 + (_ + (0 + 0)) + _ ≤ _
        omega

private theorem selectUnitaryAux_tDepth_le_tCount {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (ctrl : Option (Fin m)) (hctrl)
    (off len : ℕ) :
    (selectUnitaryAux W data r hr ctrl hctrl off len).tDepth ≤
      (selectUnitaryAux W data r hr ctrl hctrl off len).tCount := by
  induction r generalizing ctrl off len with
  | zero =>
    cases len with
    | zero => simp [selectUnitaryAux]
    | succ n =>
      cases ctrl with
      | none => simp [selectUnitaryAux, xBitsCircuit_tCount, xBitsCircuit_tDepth]
      | some c => simp [selectUnitaryAux, writeBitsCircuit_tCount, writeBitsCircuit_tDepth]
  | succ r ih =>
    cases len with
    | zero => simp [selectUnitaryAux]
    | succ n =>
      cases ctrl with
      | none =>
        simp only [selectUnitaryAux]
        split_ifs
        · simp only [LayeredCircuit.tDepth_appendList, LayeredCircuit.tCount_appendList,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            LayeredCircuit.tDepth_single, LayeredCircuit.tCount_single]
          have h1 := ih (Nat.le_of_succ_le hr) (some (W.idx ⟨r, hr⟩)) (W.hbit hr) off
            (min n.succ (2 ^ r))
          change 0 + (_ + (0 + 0)) ≤ 0 + (_ + (0 + 0)); omega
        · simp only [LayeredCircuit.tDepth_append, LayeredCircuit.tCount_append,
            LayeredCircuit.tDepth_appendList, LayeredCircuit.tCount_appendList,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            LayeredCircuit.tDepth_single, LayeredCircuit.tCount_single]
          have h1 := ih (Nat.le_of_succ_le hr) (some (W.idx ⟨r, hr⟩)) (W.hbit hr) off
            (min n.succ (2 ^ r))
          have h2 := ih (Nat.le_of_succ_le hr) (some (W.idx ⟨r, hr⟩)) (W.hbit hr)
            (off + 2 ^ r) (n.succ - 2 ^ r)
          change 0 + (_ + (0 + 0)) + _ ≤ 0 + (_ + (0 + 0)) + _; omega
      | some c =>
        simp only [selectUnitaryAux]
        split_ifs
        · simp only [LayeredCircuit.tDepth_appendList, LayeredCircuit.tCount_appendList,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            LayeredCircuit.tDepth_single, LayeredCircuit.tCount_single,
            LayeredCircuit.tDepth_mapWires, LayeredCircuit.tCount_mapWires,
            LayeredCircuit.tDepth_dagger, LayeredCircuit.tCount_dagger,
            margolusToffoliCircuit_tDepth, margolusToffoliCircuit_tCount]
          have h1 := ih (Nat.le_of_succ_le hr) (some (W.anc ⟨r, hr⟩)) (W.hanc hr) off n.succ
          change 0 + (4 + (0 + (_ + (0 + (4 + (0 + 0)))))) ≤
            0 + (4 + (0 + (_ + (0 + (4 + (0 + 0)))))); omega
        · simp only [LayeredCircuit.tDepth_appendList, LayeredCircuit.tCount_appendList,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            LayeredCircuit.tDepth_single, LayeredCircuit.tCount_single,
            LayeredCircuit.tDepth_mapWires, LayeredCircuit.tCount_mapWires,
            LayeredCircuit.tDepth_dagger, LayeredCircuit.tCount_dagger,
            margolusToffoliCircuit_tDepth, margolusToffoliCircuit_tCount]
          have h1 := ih (Nat.le_of_succ_le hr) (some (W.anc ⟨r, hr⟩)) (W.hanc hr) off (2 ^ r)
          have h2 := ih (Nat.le_of_succ_le hr) (some (W.anc ⟨r, hr⟩)) (W.hanc hr)
            (off + 2 ^ r) (n.succ - 2 ^ r)
          change 0 + (4 + (0 + (_ + (0 + (_ + (4 + 0)))))) ≤
            0 + (4 + (0 + (_ + (0 + (_ + (4 + 0)))))); omega

theorem selectUnitary_tDepth_le {m k B : ℕ} (W : SelectWires m k B) (N : ℕ)
    (data : ℕ → Fin B → Bool) :
    (selectUnitary W N data).tDepth ≤ 8 * (N + k) :=
  le_trans (selectUnitaryAux_tDepth_le_tCount W data k le_rfl none _ 0 N)
    (selectUnitary_tCount_le W N data)

private theorem glue_emb3_update2 {m : ℕ} {c b a : Fin m}
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) (y : Fin m → Bool) (v : Bool) :
    let e := emb3 c b a hcb hca hba
    glue e (Function.update (y ∘ e) 2 v) y = Function.update y a v := by
  intro e; funext q
  have he0 : e 0 = c := by simp [e]
  have he1 : e 1 = b := by simp [e]
  have he2 : e 2 = a := by simp [e]
  by_cases hqa : q = a
  · subst hqa; simpa [he2] using congrFun (glue_comp e (Function.update (y ∘ e) 2 v) y) 2
  · by_cases hqc : q = c
    · subst hqc
      simpa [he0, Function.update_of_ne hqa] using
        congrFun (glue_comp e (Function.update (y ∘ e) 2 v) y) 0
    · by_cases hqb : q = b
      · subst hqb
        simpa [he1, Function.update_of_ne hqa] using
          congrFun (glue_comp e (Function.update (y ∘ e) 2 v) y) 1
      · rw [agreeOff_glue e _ y q fun t ↦ by
            fin_cases t
            · exact fun h ↦ hqc (by simpa [he0] using h.symm)
            · exact fun h ↦ hqb (by simpa [he1] using h.symm)
            · exact fun h ↦ hqa (by simpa [he2] using h.symm),
          Function.update_of_ne hqa]

private theorem margolus_prep_neg {m : ℕ} {c b a : Fin m}
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) (x : Fin m → Bool) (hxa : x a = false) :
    let e := emb3 c b a hcb hca hba
    (LayeredCircuit.single (CliffordTGate.x b)).eval
      ((margolusToffoliCircuit.mapWires e).eval
        ((LayeredCircuit.single (CliffordTGate.x b)).eval (ket x))) =
      ket (Function.update x a (x c && !x b)) := by
  intro e
  have he0 : e 0 = c := by simp [e]
  have he1 : e 1 = b := by simp [e]
  have he2 : e 2 = a := by simp [e]
  simp only [LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
  rw [LayeredCircuit.eval_mapWires_ket_of_phased margolusToffoliCircuit_eval_ket]
  simp only [Function.comp_apply, he0, he1, he2, Function.update_of_ne hcb, Function.update_self,
    Function.update_of_ne hba.symm, hxa, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_smul,
    Bool.false_xor]
  rw [glue_emb3_update2 hcb hca hba, CliffordTGate.eval_x_ket]
  congr 1; funext q
  by_cases hqb : q = b
  · subst hqb; simp [Function.update_self, Function.update_of_ne hba]
  · by_cases hqa : q = a
    · subst hqa; simp [Function.update_self, Function.update_of_ne hba.symm]
    · simp [Function.update_of_ne hqb, Function.update_of_ne hqa]

private theorem selectUnitaryAux_eval_ket {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (ctrl : Option (Fin m)) (hctrl)
    (off len : ℕ) (hlen : len ≤ 2 ^ r) (x : Fin m → Bool)
    (hanc : ∀ j : Fin k, j.1 < r → x (W.anc j) = false) :
    (selectUnitaryAux W data r hr ctrl hctrl off len).eval (ket x) =
      ket (fun q ↦
        if (match ctrl with | none => true | some c => x c) &&
            decide (lowIndexNat W r hr x < len) then
          if h : ∃ i : Fin B, W.tgt i = q then
            x q ^^ data (off + lowIndexNat W r hr x) h.choose
          else x q
        else x q) := by
  induction r generalizing ctrl off len x with
  | zero =>
    cases len with
    | zero =>
      simp only [selectUnitaryAux, LayeredCircuit.eval_empty, Nat.not_lt_zero, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    | succ n =>
      have hn0 : n = 0 := by simp at hlen; omega
      subst hn0
      have hv0 : lowIndexNat W 0 hr x = 0 := lowIndexNat_zero W x
      cases ctrl with
      | none =>
        simp only [selectUnitaryAux, xBitsCircuit_eval_ket, hv0, Nat.zero_lt_succ, decide_true,
          Bool.and_true, ↓reduceIte, add_zero]
      | some c =>
        simp only [selectUnitaryAux, writeBitsCircuit_eval_ket, hv0, Nat.zero_lt_succ, decide_true,
          Bool.and_true, add_zero]
        congr 1; funext q
        cases hxc : x c <;> simp
  | succ r ih =>
    cases len with
    | zero =>
      simp only [selectUnitaryAux, LayeredCircuit.eval_empty, Nat.not_lt_zero, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    | succ n =>
      have hr' : r ≤ k := Nat.le_of_succ_le hr
      have hanc' : ∀ j : Fin k, j.1 < r → x (W.anc j) = false :=
        fun j hj ↦ hanc j (Nat.lt_succ_of_lt hj)
      have hv_split : lowIndexNat W (r + 1) hr x =
          lowIndexNat W r hr' x + if x (W.idx ⟨r, hr⟩) then 2 ^ r else 0 :=
        lowIndexNat_succ W hr x
      have hv_lo_lt : lowIndexNat W r hr' x < 2 ^ r := lowIndexNat_lt W r hr' x
      have hlow_upd : ∀ (y : Fin m → Bool),
          (∀ j : Fin k, j.1 < r → y (W.idx j) = x (W.idx j)) →
          lowIndexNat W r hr' y = lowIndexNat W r hr' x := by
        intro y hy
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hy ⟨j.1, Nat.lt_of_lt_of_le j.2 hr'⟩ j.2]
      cases ctrl with
      | none =>
        set bitW : Fin m := W.idx ⟨r, hr⟩
        have hupd_low : lowIndexNat W r hr' (Function.update x bitW (!x bitW)) =
            lowIndexNat W r hr' x :=
          hlow_upd _ fun j hj ↦ Function.update_of_ne (fun h ↦
            absurd (congrArg Fin.val (W.injIdx h)) (Nat.ne_of_lt hj)) _ _
        have hupd_anc : ∀ j : Fin k, j.1 < r →
            Function.update x bitW (!x bitW) (W.anc j) = false := fun j hj ↦ by
          rw [Function.update_of_ne (W.disjIdxAnc ⟨r, hr⟩ j).symm]; exact hanc' j hj
        have hleft_eval : (LayeredCircuit.appendList
            [LayeredCircuit.single (CliffordTGate.x bitW),
             selectUnitaryAux W data r hr' (some bitW) (W.hbit hr) off (min (n + 1) (2 ^ r)),
             LayeredCircuit.single (CliffordTGate.x bitW)]).eval (ket x) =
            ket (fun q ↦ if !x bitW && decide (lowIndexNat W r hr' x < min (n + 1) (2 ^ r)) then
              if h : ∃ i : Fin B, W.tgt i = q then
                x q ^^ data (off + lowIndexNat W r hr' x) h.choose
              else x q else x q) := by
          simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
            LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
          rw [ih hr' (some bitW) (W.hbit hr) off (min (n + 1) (2 ^ r)) (Nat.min_le_right _ _) _
            hupd_anc, CliffordTGate.eval_x_ket, hupd_low]
          simp only [Function.update_self]
          congr 1; funext q
          by_cases hqb : q = bitW
          · subst hqb
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [Function.update_self, hntgt]
          · simp only [Function.update_of_ne hqb]
        simp only [selectUnitaryAux]
        by_cases hle : n.succ ≤ 2 ^ r
        · simp only [hle, ↓reduceIte]
          rw [hleft_eval]
          congr 1; funext q
          rw [hv_split, Nat.min_eq_left hle]
          cases hxb : x bitW <;> simp only [Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, add_zero]
          have hnot : ¬(lowIndexNat W r hr' x + 2 ^ r < n + 1) := by omega
          simp [hnot]
        · simp only [hle, ↓reduceIte]
          rw [LayeredCircuit.eval_append, hleft_eval]
          set x₁ : Fin m → Bool := fun q ↦
            if !x bitW && decide (lowIndexNat W r hr' x < min (n + 1) (2 ^ r)) then
              if h : ∃ i : Fin B, W.tgt i = q then
                x q ^^ data (off + lowIndexNat W r hr' x) h.choose
              else x q else x q
          have hx₁_idx : ∀ j : Fin k, x₁ (W.idx j) = x (W.idx j) := fun j ↦ by
            have hntgt : ¬∃ i : Fin B, W.tgt i = W.idx j :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt j i hi.symm
            simp [x₁, hntgt]
          have hx₁_anc : ∀ j : Fin k, j.1 < r → x₁ (W.anc j) = false := fun j hj ↦ by
            have hntgt : ¬∃ i : Fin B, W.tgt i = W.anc j :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt j i hi.symm
            simp [x₁, hntgt, hanc' j hj]
          have hlow₁ : lowIndexNat W r hr' x₁ = lowIndexNat W r hr' x :=
            hlow_upd x₁ fun j _ ↦ hx₁_idx j
          have hrem_le : n + 1 - 2 ^ r ≤ 2 ^ r := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega
          have hx₁_b : x₁ bitW = x bitW := hx₁_idx ⟨r, hr⟩
          rw [ih hr' (some bitW) (W.hbit hr) (off + 2 ^ r) (n + 1 - 2 ^ r) hrem_le x₁ hx₁_anc,
            hlow₁]
          simp only [hx₁_b]
          congr 1; funext q
          simp only [x₁, hv_split, Nat.min_eq_right (by omega : 2 ^ r ≤ n + 1)]
          cases hxb : x bitW
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and,
              add_zero, Bool.not_false, hv_lo_lt, decide_true,
              show lowIndexNat W r hr' x < n + 1 by omega]
          · simp only [↓reduceIte, Bool.true_and, Bool.not_true, Bool.false_and,
              Bool.false_eq_true]
            have hiff : (lowIndexNat W r hr' x < n + 1 - 2 ^ r) ↔
                (lowIndexNat W r hr' x + 2 ^ r < n + 1) := by omega
            simp only [decide_eq_decide.mpr hiff, add_assoc]
            by_cases hlt : lowIndexNat W r hr' x + 2 ^ r < n + 1
            · simp only [hlt, decide_true, ↓reduceIte]
              split_ifs with ht
              · rw [add_comm (2 ^ r)]
              · rfl
            · simp [hlt]
      | some c =>
        set bitW : Fin m := W.idx ⟨r, hr⟩
        set ancW : Fin m := W.anc ⟨r, hr⟩
        have hcb : c ≠ bitW := (hctrl c rfl).1 ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hca : c ≠ ancW := (hctrl c rfl).2.1 ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hba : bitW ≠ ancW := W.disjIdxAnc ⟨r, hr⟩ ⟨r, hr⟩
        set e : Fin 3 ↪ Fin m := emb3 c bitW ancW hcb hca hba
        have he0 : e 0 = c := by simp [e]
        have he1 : e 1 = bitW := by simp [e]
        have he2 : e 2 = ancW := by simp [e]
        have hxancW : x ancW = false := hanc ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hglue_upd := glue_emb3_update2 hcb hca hba
        have hprep := margolus_prep_neg hcb hca hba x hxancW
        have huncomp_neg : ∀ (y : Fin m → Bool),
            y c = x c → y bitW = x bitW → y ancW = (x c && !x bitW) →
            (LayeredCircuit.single (CliffordTGate.x bitW)).eval
              ((margolusToffoliCircuit.dagger.mapWires e).eval
                ((LayeredCircuit.single (CliffordTGate.x bitW)).eval (ket y))) =
              ket (Function.update y ancW false) := by
          intro y hyc hyb hya
          simp only [LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
          rw [LayeredCircuit.eval_mapWires_ket_of_phased margolusToffoliCircuit_dagger_eval_ket]
          simp only [Function.comp_apply, he0, he1, he2, Function.update_of_ne hcb,
            Function.update_self, Function.update_of_ne hba.symm, hyc, hyb, hya]
          have hph : (x c && !!x bitW && (x c && !x bitW)) = false := by
            cases x c <;> cases x bitW <;> rfl
          have hval : ((x c && !x bitW) ^^ (x c && !x bitW)) = false := Bool.xor_self _
          simp only [hph, Bool.false_eq_true, ↓reduceIte, one_smul, hval]
          rw [hglue_upd, CliffordTGate.eval_x_ket]
          congr 1; funext q
          by_cases hqb : q = bitW
          · subst hqb; simp [Function.update_self, Function.update_of_ne hba, hyb]
          · by_cases hqa : q = ancW
            · subst hqa; simp [Function.update_self, Function.update_of_ne hba.symm]
            · simp [Function.update_of_ne hqb, Function.update_of_ne hqa]
        have huncomp_pos : ∀ (y : Fin m → Bool),
            y c = x c → y bitW = x bitW → y ancW = (x c && x bitW) →
            (margolusToffoliCircuit.dagger.mapWires e).eval (ket y) =
              ket (Function.update y ancW false) := by
          intro y hyc hyb hya
          rw [LayeredCircuit.eval_mapWires_ket_of_phased margolusToffoliCircuit_dagger_eval_ket]
          simp only [Function.comp_apply, he0, he1, he2, hyc, hyb, hya]
          have hph : (x c && !x bitW && (x c && x bitW)) = false := by
            cases x c <;> cases x bitW <;> rfl
          have hval : ((x c && x bitW) ^^ (x c && x bitW)) = false := Bool.xor_self _
          simp only [hph, Bool.false_eq_true, ↓reduceIte, one_smul, hval]
          rw [hglue_upd]
        have hupd_low : lowIndexNat W r hr' (Function.update x ancW (x c && !x bitW)) =
            lowIndexNat W r hr' x :=
          hlow_upd _ fun j _ ↦ Function.update_of_ne (W.disjIdxAnc j ⟨r, hr⟩) _ _
        have hupd_anc : ∀ j : Fin k, j.1 < r →
            Function.update x ancW (x c && !x bitW) (W.anc j) = false := fun j hj ↦ by
          rw [Function.update_of_ne (fun h ↦
            absurd (congrArg Fin.val (W.injAnc h)) (Nat.ne_of_lt hj))]
          exact hanc' j hj
        simp only [selectUnitaryAux]
        by_cases hle : n.succ ≤ 2 ^ r
        · simp only [hle, ↓reduceIte, LayeredCircuit.eval_appendList, List.foldl_cons,
            List.foldl_nil]
          rw [hprep, ih hr' (some ancW) (W.hanc hr) off (n + 1) hle _ hupd_anc, hupd_low]
          simp only [Function.update_self]
          set x₁ : Fin m → Bool := fun q ↦
            if (x c && !x bitW) && decide (lowIndexNat W r hr' x < n + 1) then
              if h : ∃ i : Fin B, W.tgt i = q then
                Function.update x ancW (x c && !x bitW) q ^^ data (off + lowIndexNat W r hr' x)
                  h.choose
              else Function.update x ancW (x c && !x bitW) q
            else Function.update x ancW (x c && !x bitW) q
          have hx₁_c : x₁ c = x c := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = c := fun ⟨i, hi⟩ ↦ (hctrl c rfl).2.2 i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hca]
          have hx₁_b : x₁ bitW = x bitW := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hba]
          have hx₁_a : x₁ ancW = (x c && !x bitW) := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_self]
          rw [huncomp_neg x₁ hx₁_c hx₁_b hx₁_a]
          congr 1; funext q
          by_cases hqa : q = ancW
          · subst hqa
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [Function.update_self, hxancW, hntgt]
          · simp only [Function.update_of_ne hqa, x₁, hv_split]
            cases hxc : x c <;> cases hxb : x bitW <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, Bool.true_and, Bool.false_and, add_zero]
            have hnot : ¬(lowIndexNat W r hr' x + 2 ^ r < n + 1) := by omega
            simp [hnot]
        · simp only [hle, ↓reduceIte, LayeredCircuit.eval_appendList, List.foldl_cons,
            List.foldl_nil]
          rw [hprep, ih hr' (some ancW) (W.hanc hr) off (2 ^ r) le_rfl _ hupd_anc, hupd_low]
          simp only [Function.update_self]
          set x₁ : Fin m → Bool := fun q ↦
            if (x c && !x bitW) && decide (lowIndexNat W r hr' x < 2 ^ r) then
              if h : ∃ i : Fin B, W.tgt i = q then
                Function.update x ancW (x c && !x bitW) q ^^ data (off + lowIndexNat W r hr' x)
                  h.choose
              else Function.update x ancW (x c && !x bitW) q
            else Function.update x ancW (x c && !x bitW) q
          have hx₁_c : x₁ c = x c := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = c := fun ⟨i, hi⟩ ↦ (hctrl c rfl).2.2 i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hca]
          have hx₁_b : x₁ bitW = x bitW := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hba]
          have hx₁_a : x₁ ancW = (x c && !x bitW) := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_self]
          rw [LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket, hx₁_c, hx₁_a]
          have htoggle : ((x c && !x bitW) ^^ x c) = (x c && x bitW) := by
            cases x c <;> cases x bitW <;> rfl
          rw [htoggle]
          set x₂ : Fin m → Bool := Function.update x₁ ancW (x c && x bitW)
          have hx₂_idx : ∀ j : Fin k, j.1 < r → x₂ (W.idx j) = x (W.idx j) := fun j _ ↦ by
            have hne : W.idx j ≠ ancW := W.disjIdxAnc j ⟨r, hr⟩
            have hntgt : ¬∃ i : Fin B, W.tgt i = W.idx j :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt j i hi.symm
            simp [x₂, x₁, Function.update_of_ne hne, hntgt]
          have hx₂_anc : ∀ j : Fin k, j.1 < r → x₂ (W.anc j) = false := fun j hj ↦ by
            have hne : W.anc j ≠ ancW := fun h ↦
              absurd (congrArg Fin.val (W.injAnc h)) (Nat.ne_of_lt hj)
            have hntgt : ¬∃ i : Fin B, W.tgt i = W.anc j :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt j i hi.symm
            simp [x₂, x₁, Function.update_of_ne hne, hntgt, hanc' j hj]
          have hlow₂ : lowIndexNat W r hr' x₂ = lowIndexNat W r hr' x := hlow_upd x₂ hx₂_idx
          have hrem_le : n + 1 - 2 ^ r ≤ 2 ^ r := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega
          rw [ih hr' (some ancW) (W.hanc hr) (off + 2 ^ r) (n + 1 - 2 ^ r) hrem_le x₂ hx₂_anc,
            hlow₂]
          have hx₂_a : x₂ ancW = (x c && x bitW) := Function.update_self ..
          simp only [hx₂_a]
          set x₃ : Fin m → Bool := fun q ↦
            if (x c && x bitW) && decide (lowIndexNat W r hr' x < n + 1 - 2 ^ r) then
              if h : ∃ i : Fin B, W.tgt i = q then
                x₂ q ^^ data (off + 2 ^ r + lowIndexNat W r hr' x) h.choose
              else x₂ q
            else x₂ q
          have hx₃_c : x₃ c = x c := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = c := fun ⟨i, hi⟩ ↦ (hctrl c rfl).2.2 i hi.symm
            simp [x₃, x₂, hntgt, Function.update_of_ne hca, hx₁_c]
          have hx₃_b : x₃ bitW = x bitW := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [x₃, x₂, hntgt, Function.update_of_ne hba, hx₁_b]
          have hx₃_a : x₃ ancW = (x c && x bitW) := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [x₃, x₂, hntgt, Function.update_self]
          rw [huncomp_pos x₃ hx₃_c hx₃_b hx₃_a]
          congr 1; funext q
          by_cases hqa : q = ancW
          · subst hqa
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [Function.update_self, hxancW, hntgt]
          · simp only [Function.update_of_ne hqa, x₃, x₂, x₁, hv_split]
            cases hxc : x c <;> cases hxb : x bitW
            · simp
            · simp
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and,
                Bool.false_and, Bool.not_false, hv_lo_lt, decide_true, add_zero,
                show lowIndexNat W r hr' x < n + 1 by omega]
            · simp only [↓reduceIte, Bool.true_and, Bool.not_true, Bool.false_and,
                Bool.false_eq_true]
              have hiff : (lowIndexNat W r hr' x < n + 1 - 2 ^ r) ↔
                  (lowIndexNat W r hr' x + 2 ^ r < n + 1) := by omega
              simp only [decide_eq_decide.mpr hiff]
              by_cases hlt : lowIndexNat W r hr' x + 2 ^ r < n + 1
              · simp only [hlt, decide_true, ↓reduceIte]
                split_ifs with ht
                · rw [show off + 2 ^ r + lowIndexNat W r hr' x =
                    off + (lowIndexNat W r hr' x + 2 ^ r) by omega]
                · rfl
              · simp [hlt]

/-- Exact action of `selectUnitary` on any basis state `|x⟩` with clean ancillas (`main.tex:252`):
XORs `data (bitsToNat (x ∘ W.idx))` into `W.tgt` whenever `bitsToNat (x ∘ W.idx) < N`, with zero
phase error, restoring all `k` clean ancillas to `|0⟩` and leaving index and external wires
untouched. -/
theorem selectUnitary_eval_ket {m k B : ℕ} (W : SelectWires m k B) (N : ℕ) (hN : N ≤ 2 ^ k)
    (data : ℕ → Fin B → Bool) (x : Fin m → Bool) (hanc : ∀ j : Fin k, x (W.anc j) = false) :
    (selectUnitary W N data).eval (ket x) =
      ket (fun q ↦
        if bitsToNat (fun j ↦ x (W.idx j)) < N then
          if h : ∃ i : Fin B, W.tgt i = q then
            x q ^^ data (bitsToNat (fun j ↦ x (W.idx j))) h.choose
          else x q
        else x q) := by
  have h := selectUnitaryAux_eval_ket W data k le_rfl none (fun _ h ↦ by cases h) 0 N hN
    x (fun j _ ↦ hanc j)
  simpa [selectUnitary, lowIndexNat_full] using h

/-! ### Measurement-assisted `Select` (`≤ 4N + O(log N)` T-gates, Table 2 row 1) -/

namespace AdaptiveCircuit

/-- Number of mid-circuit measurement steps in an adaptive Clifford+T circuit. -/
@[expose] def numMeas {n : ℕ} (A : AdaptiveCircuit n) : ℕ :=
  (A.filter fun s ↦ match s with | .unitary _ => false | .measureCorrect _ _ _ => true).length

/-- Unnormalized post-measurement state branch along measurement outcomes `outs : List Bool`. -/
@[expose] noncomputable def evalBranch {n : ℕ} :
    AdaptiveCircuit n → List Bool → Qubits n → Qubits n
  | [], _, ψ => ψ
  | .unitary C :: rest, outs, ψ => evalBranch rest outs (C.eval ψ)
  | .measureCorrect q corr _ :: rest, [], ψ =>
      evalBranch rest [] ((corr false).eval (projQubit q false ψ))
  | .measureCorrect q corr _ :: rest, b :: bs, ψ =>
      evalBranch rest bs ((corr b).eval (projQubit q b ψ))

theorem evalBranch_append {n : ℕ} (A B : AdaptiveCircuit n) (outs : List Bool) (ψ : Qubits n) :
    evalBranch (A ++ B) outs ψ =
      evalBranch B (outs.drop A.numMeas) (evalBranch A outs ψ) := by
  induction A generalizing outs ψ with
  | nil => simp [evalBranch, numMeas]
  | cons s rest ih =>
    cases s with
    | unitary C =>
      simp only [List.cons_append, evalBranch, numMeas, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte]
      exact ih outs (C.eval ψ)
    | measureCorrect q corr hcorr =>
      cases outs with
      | nil =>
        simp only [List.cons_append, evalBranch, numMeas, List.filter_cons, ↓reduceIte,
          List.length_cons, List.drop_nil]
        simpa [List.drop_nil] using ih [] ((corr false).eval (projQubit q false ψ))
      | cons b bs =>
        simp only [List.cons_append, evalBranch, numMeas, List.filter_cons, ↓reduceIte,
          List.length_cons, List.drop_succ_cons]
        exact ih bs ((corr b).eval (projQubit q b ψ))

theorem evalBranch_smul {n : ℕ} (A : AdaptiveCircuit n) (outs : List Bool) (c : ℂ)
    (ψ : Qubits n) :
    evalBranch A outs (c • ψ) = c • evalBranch A outs ψ := by
  induction A generalizing outs ψ with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | unitary C => simp only [evalBranch, map_smul, ih]
    | measureCorrect q corr hcorr =>
      cases outs with
      | nil => simp only [evalBranch, projQubit_smul, map_smul, ih]
      | cons b bs => simp only [evalBranch, projQubit_smul, map_smul, ih]

@[simp] theorem numMeas_nil {n : ℕ} : numMeas ([] : AdaptiveCircuit n) = 0 := rfl
@[simp] theorem numMeas_cons_unitary {n : ℕ} (C : LayeredCircuit n) (r : AdaptiveCircuit n) :
    numMeas (.unitary C :: r) = numMeas r := rfl
@[simp] theorem evalBranch_nil {n : ℕ} (outs : List Bool) (ψ : Qubits n) :
    evalBranch ([] : AdaptiveCircuit n) outs ψ = ψ := rfl
@[simp] theorem evalBranch_cons_unitary {n : ℕ} (C : LayeredCircuit n) (r : AdaptiveCircuit n)
    (outs : List Bool) (ψ : Qubits n) :
    evalBranch (.unitary C :: r) outs ψ = evalBranch r outs (C.eval ψ) := rfl
@[simp] theorem numMeas_append {n : ℕ} (A B : AdaptiveCircuit n) :
    numMeas (A ++ B) = numMeas A + numMeas B := by simp [numMeas, List.filter_append]

end AdaptiveCircuit

/-- Measurement-assisted unary-iteration `Select` (`Babbush2018encoding`, `main.tex:235`, Table 2
row 1): computes `AND` with `margolusToffoliCircuit` (`4` T) and uncomputes with
`gidneyAndUncompute` (`0` T), achieving `≤ 4(N + k)` T-gates. -/
def selectAdaptiveAux {m k B : ℕ} (W : SelectWires m k B) (data : ℕ → Fin B → Bool) :
    (r : ℕ) → (hr : r ≤ k) → (ctrl : Option (Fin m)) →
    (hctrl : ∀ c, ctrl = some c →
      (∀ j : Fin k, j.1 < r → c ≠ W.idx j) ∧
      (∀ j : Fin k, j.1 < r → c ≠ W.anc j) ∧
      (∀ i : Fin B, c ≠ W.tgt i)) →
    (off len : ℕ) → AdaptiveCircuit m
  | _, _, _, _, _, 0 => []
  | 0, _, none, _, off, _ + 1 => [.unitary (xBitsCircuit W.tgt W.injTgt (data off))]
  | 0, _, some c, hctrl, off, _ + 1 =>
      [.unitary (writeBitsCircuit c W.tgt W.injTgt (hctrl c rfl).2.2 (data off))]
  | r + 1, hr, none, _, off, len@(_ + 1) =>
      let bitW : Fin m := W.idx ⟨r, hr⟩
      let half : ℕ := 2 ^ r
      let leftC :=
        [.unitary (LayeredCircuit.single (CliffordTGate.x bitW))] ++
        selectAdaptiveAux W data r (Nat.le_of_succ_le hr) (some bitW) (W.hbit hr) off
          (min len half) ++
        [.unitary (LayeredCircuit.single (CliffordTGate.x bitW))]
      if len ≤ half then leftC
      else
        leftC ++ selectAdaptiveAux W data r (Nat.le_of_succ_le hr) (some bitW) (W.hbit hr)
          (off + half) (len - half)
  | r + 1, hr, some c, hctrl, off, len@(_ + 1) =>
      let bitW : Fin m := W.idx ⟨r, hr⟩
      let ancW : Fin m := W.anc ⟨r, hr⟩
      let hcb : c ≠ bitW := (hctrl c rfl).1 ⟨r, hr⟩ (Nat.lt_succ_self r)
      let hca : c ≠ ancW := (hctrl c rfl).2.1 ⟨r, hr⟩ (Nat.lt_succ_self r)
      let hba : bitW ≠ ancW := W.disjIdxAnc ⟨r, hr⟩ ⟨r, hr⟩
      let e : Fin 3 ↪ Fin m := emb3 c bitW ancW hcb hca hba
      let half : ℕ := 2 ^ r
      if len ≤ half then
        [.unitary (LayeredCircuit.single (CliffordTGate.x bitW)),
         .unitary (margolusToffoliCircuit.mapWires e),
         .unitary (LayeredCircuit.single (CliffordTGate.x bitW))] ++
        selectAdaptiveAux W data r (Nat.le_of_succ_le hr) (some ancW) (W.hanc hr) off len ++
        [.unitary (LayeredCircuit.single (CliffordTGate.x bitW))] ++
        AdaptiveCircuit.mapWires e gidneyAndUncompute ++
        [.unitary (LayeredCircuit.single (CliffordTGate.x bitW))]
      else
        [.unitary (LayeredCircuit.single (CliffordTGate.x bitW)),
         .unitary (margolusToffoliCircuit.mapWires e),
         .unitary (LayeredCircuit.single (CliffordTGate.x bitW))] ++
        selectAdaptiveAux W data r (Nat.le_of_succ_le hr) (some ancW) (W.hanc hr) off half ++
        [.unitary (LayeredCircuit.single (CliffordTGate.cnot c ancW hca))] ++
        selectAdaptiveAux W data r (Nat.le_of_succ_le hr) (some ancW) (W.hanc hr)
          (off + half) (len - half) ++
        AdaptiveCircuit.mapWires e gidneyAndUncompute

/-- Measurement-assisted `Select` circuit achieving the Table 2 row 1 bound `≤ 4(N + k)` T. -/
def selectAdaptive {m k B : ℕ} (W : SelectWires m k B) (N : ℕ) (data : ℕ → Fin B → Bool) :
    AdaptiveCircuit m :=
  selectAdaptiveAux W data k le_rfl none (fun _ h ↦ by cases h) 0 N

private theorem selectAdaptiveAux_tCount_full {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (c : Fin m) (hctrl) (off : ℕ) :
    (selectAdaptiveAux W data r hr (some c) hctrl off (2 ^ r)).tCount = 4 * (2 ^ r - 1) := by
  induction r generalizing c off with
  | zero =>
    simp only [pow_zero, selectAdaptiveAux, AdaptiveCircuit.tCount_cons,
      AdaptiveCircuit.tCount_nil, AdaptiveStep.tCount_unitary, writeBitsCircuit_tCount]; rfl
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) := by positivity
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hnotle : ¬(2 ^ (r + 1) ≤ 2 ^ r) := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have : 0 < 2 ^ r := by positivity
      omega
    have hsub : 2 ^ (r + 1) - 2 ^ r = 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    rw [hn, selectAdaptiveAux]
    simp only [← hn, hnotle, ↓reduceIte, AdaptiveCircuit.tCount_append,
      AdaptiveCircuit.tCount_mapWires, gidneyAndUncompute_tCount, hsub, ih]
    simp only [AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
      AdaptiveStep.tCount_unitary, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
      margolusToffoliCircuit_tCount]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    change 0 + (4 + (0 + 0)) + 4 * (2 ^ r - 1) + (0 + 0) + 4 * (2 ^ r - 1) + 0 = _
    omega

private theorem selectAdaptiveAux_tCount_some_le {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (c : Fin m) (hctrl) (off len : ℕ)
    (hlen : 1 ≤ len) :
    (selectAdaptiveAux W data r hr (some c) hctrl off len).tCount ≤ 4 * (len - 1 + r) := by
  induction r generalizing c off len with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
    simp only [selectAdaptiveAux, AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
      AdaptiveStep.tCount_unitary, writeBitsCircuit_tCount]
    omega
  | succ r ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
    rw [selectAdaptiveAux]
    split_ifs with hle
    · simp only [AdaptiveCircuit.tCount_append, AdaptiveCircuit.tCount_mapWires,
        gidneyAndUncompute_tCount]
      have hrec := ih (Nat.le_of_succ_le hr) (W.anc ⟨r, hr⟩) (W.hanc hr) off n.succ (by omega)
      simp only [AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
        AdaptiveStep.tCount_unitary, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
        margolusToffoliCircuit_tCount] at hrec ⊢
      change 0 + (4 + (0 + 0)) + _ + (0 + 0) + 0 + (0 + 0) ≤ _
      omega
    · simp only [AdaptiveCircuit.tCount_append, AdaptiveCircuit.tCount_mapWires,
        gidneyAndUncompute_tCount]
      have hfull := selectAdaptiveAux_tCount_full W data r (Nat.le_of_succ_le hr) (W.anc ⟨r, hr⟩)
        (W.hanc hr) off
      have hrec := ih (Nat.le_of_succ_le hr) (W.anc ⟨r, hr⟩) (W.hanc hr) (off + 2 ^ r)
        (n.succ - 2 ^ r) (by omega)
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      simp only [AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
        AdaptiveStep.tCount_unitary, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
        margolusToffoliCircuit_tCount] at hfull hrec ⊢
      change 0 + (4 + (0 + 0)) + _ + (0 + 0) + _ + 0 ≤ _
      omega

/-- Table 2 row 1 T-count upper bound for measurement-assisted `Select`: `≤ 4(N + k)`. -/
theorem selectAdaptive_tCount_le {m k B : ℕ} (W : SelectWires m k B) (N : ℕ)
    (data : ℕ → Fin B → Bool) :
    (selectAdaptive W N data).tCount ≤ 4 * (N + k) := by
  cases N with
  | zero => simp [selectAdaptive, selectAdaptiveAux]
  | succ n =>
    cases k with
    | zero =>
      simp only [selectAdaptive, selectAdaptiveAux, AdaptiveCircuit.tCount_cons,
        AdaptiveCircuit.tCount_nil, AdaptiveStep.tCount_unitary, xBitsCircuit_tCount]
      exact Nat.zero_le _
    | succ k =>
      simp only [selectAdaptive, selectAdaptiveAux]
      split_ifs with hle
      · simp only [AdaptiveCircuit.tCount_append, Nat.min_eq_left hle]
        have hrec := selectAdaptiveAux_tCount_some_le W data k (Nat.le_succ k)
          (W.idx ⟨k, Nat.le_refl _⟩) (W.hbit (Nat.le_refl _)) 0 n.succ (by omega)
        simp only [AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
          AdaptiveStep.tCount_unitary, LayeredCircuit.tCount_single] at hrec ⊢
        change 0 + 0 + _ + (0 + 0) ≤ _
        omega
      · simp only [AdaptiveCircuit.tCount_append, Nat.min_eq_right (Nat.le_of_not_ge hle),
          zero_add]
        have hfull := selectAdaptiveAux_tCount_full W data k (Nat.le_succ k)
          (W.idx ⟨k, Nat.le_refl _⟩) (W.hbit (Nat.le_refl _)) 0
        have hrec := selectAdaptiveAux_tCount_some_le W data k (Nat.le_succ k)
          (W.idx ⟨k, Nat.le_refl _⟩) (W.hbit (Nat.le_refl _)) (2 ^ k) (n.succ - 2 ^ k) (by omega)
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        simp only [AdaptiveCircuit.tCount_cons, AdaptiveCircuit.tCount_nil,
          AdaptiveStep.tCount_unitary, LayeredCircuit.tCount_single] at hfull hrec ⊢
        change 0 + 0 + _ + (0 + 0) + _ ≤ _
        omega

private theorem gidneyAndUncompute_mapWires_evalBranch {m : ℕ} (e : Fin 3 ↪ Fin m)
    (y : Fin m → Bool) (hy2 : y (e 2) = (y (e 0) && y (e 1))) (outs : List Bool) :
    (AdaptiveCircuit.mapWires e gidneyAndUncompute).evalBranch outs (ket y) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update y (e 2) false) := by
  have he02 : e 0 ≠ e 2 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have he12 : e 1 ≠ e 2 := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (e.injective h)
  have hcz : ∀ z : Fin m → Bool,
      ((czCircuit.mapWires (emb2 0 1 (by decide))).mapWires e).eval (ket z) =
        (if z (e 0) && z (e 1) then (-1 : ℂ) else 1) • ket z := fun z ↦ by
    have hinner : ∀ w : Fin 3 → Bool,
        (czCircuit.mapWires (emb2 0 1 (by decide))).eval (ket w) =
          (if w 0 && w 1 then (-1 : ℂ) else 1) • ket w := fun w ↦ by
      rw [LayeredCircuit.eval_mapWires_ket_of_phased czCircuit_eval_ket w,
        glue_comp_of_agreeOff (AgreeOff.refl _ _)]
      simp [Function.comp_apply]
    rw [LayeredCircuit.eval_mapWires_ket_of_phased hinner z,
      glue_comp_of_agreeOff (AgreeOff.refl _ _)]
    simp [Function.comp_apply]
  have hstep : ∀ outcome : Bool,
      let ψ₁ := ((LayeredCircuit.single (CliffordTGate.h 2)).mapWires e).eval (ket y)
      let corr : LayeredCircuit m :=
        (if outcome then
          (LayeredCircuit.single (CliffordTGate.x 2)).append
            (czCircuit.mapWires (emb2 0 1 (by decide)))
        else LayeredCircuit.empty 3).mapWires e
      corr.eval (projQubit (e 2) outcome ψ₁) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update y (e 2) false) := by
    intro outcome ψ₁ corr
    have hψ₁ : ψ₁ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update y (e 2) false) +
          (if y (e 2) then (-1 : ℂ) else 1) • ket (Function.update y (e 2) true)) := by
      have hH : ((LayeredCircuit.single (CliffordTGate.h 2)).mapWires e) =
          LayeredCircuit.single (CliffordTGate.h (e 2)) := by
        apply LayeredCircuit.ext
        rw [LayeredCircuit.layers_mapWires, LayeredCircuit.layers_single,
          LayeredCircuit.layers_single]
        rfl
      rw [show ψ₁ = ((LayeredCircuit.single (CliffordTGate.h 2)).mapWires e).eval (ket y) from rfl,
        hH, LayeredCircuit.eval_single, CliffordTGate.eval_h_ket]
    rw [hψ₁, projQubit_smul, projQubit_add, projQubit_smul, projQubit_ket, projQubit_ket,
      Function.update_self, Function.update_self]
    cases outcome
    · have hemp : corr = LayeredCircuit.empty m := by
        apply LayeredCircuit.ext
        simp only [corr, Bool.false_eq_true, ↓reduceIte, LayeredCircuit.layers_mapWires,
          LayeredCircuit.layers_empty, List.map_nil]
      simp only [hemp, Bool.true_eq_false, ↓reduceIte, smul_zero, add_zero,
        LayeredCircuit.eval_empty]
    · have hcor : corr = (LayeredCircuit.single (CliffordTGate.x (e 2))).append
          ((czCircuit.mapWires (emb2 0 1 (by decide))).mapWires e) := by
        apply LayeredCircuit.ext
        simp only [corr, ↓reduceIte, LayeredCircuit.layers_mapWires, LayeredCircuit.layers_append,
          LayeredCircuit.layers_single, List.map_append, List.map_cons, List.map_nil,
          CliffordTGate.mapWires_x]
      simp only [hcor, Bool.false_eq_true, ↓reduceIte, zero_add, LayeredCircuit.eval_append,
        map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_x_ket, Function.update_idem,
        Function.update_self, Bool.not_true]
      rw [hcz, smul_smul, smul_smul]
      congr 1
      simp only [Function.update_of_ne he02, Function.update_of_ne he12]
      cases h0 : y (e 0) <;> cases h1 : y (e 1) <;> simp [hy2, h0, h1]
  cases outs with
  | nil => simp only [gidneyAndUncompute_mapWires, AdaptiveCircuit.evalBranch]; exact hstep false
  | cons b bs => simp only [gidneyAndUncompute_mapWires, AdaptiveCircuit.evalBranch]; exact hstep b

private theorem selectAdaptiveAux_evalBranch_ket {m k B : ℕ} (W : SelectWires m k B)
    (data : ℕ → Fin B → Bool) (r : ℕ) (hr : r ≤ k) (ctrl : Option (Fin m)) (hctrl)
    (off len : ℕ) (hlen : len ≤ 2 ^ r) (x : Fin m → Bool)
    (hanc : ∀ j : Fin k, j.1 < r → x (W.anc j) = false) (outs : List Bool) :
    (selectAdaptiveAux W data r hr ctrl hctrl off len).evalBranch outs (ket x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^
        (selectAdaptiveAux W data r hr ctrl hctrl off len).numMeas) •
      (selectUnitaryAux W data r hr ctrl hctrl off len).eval (ket x) := by
  induction r generalizing ctrl off len x outs with
  | zero =>
    cases len with
    | zero => simp [selectAdaptiveAux, selectUnitaryAux, AdaptiveCircuit.numMeas]
    | succ n =>
      cases ctrl <;>
        simp [selectAdaptiveAux, selectUnitaryAux, AdaptiveCircuit.evalBranch,
          AdaptiveCircuit.numMeas]
  | succ r ih =>
    cases len with
    | zero => simp [selectAdaptiveAux, selectUnitaryAux, AdaptiveCircuit.numMeas]
    | succ n =>
      have hr' : r ≤ k := Nat.le_of_succ_le hr
      have hanc' : ∀ j : Fin k, j.1 < r → x (W.anc j) = false :=
        fun j hj ↦ hanc j (Nat.lt_succ_of_lt hj)
      cases ctrl with
      | none =>
        set bitW : Fin m := W.idx ⟨r, hr⟩
        have hupd_anc : ∀ j : Fin k, j.1 < r →
            Function.update x bitW (!x bitW) (W.anc j) = false := fun j hj ↦ by
          rw [Function.update_of_ne (W.disjIdxAnc ⟨r, hr⟩ j).symm]; exact hanc' j hj
        have hXmeas : AdaptiveCircuit.numMeas
            [.unitary (LayeredCircuit.single (CliffordTGate.x bitW))] = 0 := by
          simp [AdaptiveCircuit.numMeas]
        have hleft_eq : ∀ o,
            AdaptiveCircuit.evalBranch
              ([AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x bitW))] ++
               selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) off (min (n + 1) (2 ^ r)) ++
               [AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x bitW))]) o
              (ket x) =
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^
              (selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) off
                (min (n + 1) (2 ^ r))).numMeas) •
            (LayeredCircuit.appendList
              [LayeredCircuit.single (CliffordTGate.x bitW),
               selectUnitaryAux W data r hr' (some bitW) (W.hbit hr) off (min (n + 1) (2 ^ r)),
               LayeredCircuit.single (CliffordTGate.x bitW)]).eval (ket x) := fun o ↦ by
          rw [AdaptiveCircuit.evalBranch_append, AdaptiveCircuit.evalBranch_append]
          simp only [AdaptiveCircuit.evalBranch, hXmeas, List.drop_zero,
            LayeredCircuit.eval_single, CliffordTGate.eval_x_ket, LayeredCircuit.eval_appendList,
            List.foldl_cons, List.foldl_nil]
          rw [ih hr' (some bitW) (W.hbit hr) off (min (n + 1) (2 ^ r)) (Nat.min_le_right _ _) _
            hupd_anc, map_smul]
        simp only [selectAdaptiveAux, selectUnitaryAux]
        by_cases hle : n.succ ≤ 2 ^ r
        · simp only [hle, ↓reduceIte]
          have hnum :
              AdaptiveCircuit.numMeas
                ([AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))] ++
                 selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) off (min n.succ (2 ^ r)) ++
                 [AdaptiveStep.unitary
                   (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))]) =
              (selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) off
                (min (n + 1) (2 ^ r))).numMeas := by
            simp only [AdaptiveCircuit.numMeas_append, Nat.succ_eq_add_one]
            simp [AdaptiveCircuit.numMeas]
          rw [hnum]
          exact hleft_eq outs
        · simp only [hle, ↓reduceIte]
          rw [AdaptiveCircuit.evalBranch_append, hleft_eq outs, AdaptiveCircuit.evalBranch_smul,
            LayeredCircuit.eval_append]
          have hsel := selectUnitaryAux_eval_ket W data r hr' (some bitW) (W.hbit hr) off
            (min (n + 1) (2 ^ r)) (Nat.min_le_right _ _) (Function.update x bitW (!x bitW))
            hupd_anc
          simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
            LayeredCircuit.eval_single, CliffordTGate.eval_x_ket, hsel]
          have hrem_le : n + 1 - 2 ^ r ≤ 2 ^ r := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega
          have hanc1 : ∀ j : Fin k, j.1 < r →
              Function.update (fun q ↦
                if Function.update x bitW (!x bitW) bitW &&
                    decide (lowIndexNat W r hr' (Function.update x bitW (!x bitW)) <
                      min (n + 1) (2 ^ r)) then
                  if h : ∃ i : Fin B, W.tgt i = q then
                    Function.update x bitW (!x bitW) q ^^
                      data (off + lowIndexNat W r hr' (Function.update x bitW (!x bitW))) h.choose
                  else Function.update x bitW (!x bitW) q
                else Function.update x bitW (!x bitW) q) bitW
                (!(if Function.update x bitW (!x bitW) bitW &&
                    decide (lowIndexNat W r hr' (Function.update x bitW (!x bitW)) <
                      min (n + 1) (2 ^ r)) then
                  if h : ∃ i : Fin B, W.tgt i = bitW then
                    Function.update x bitW (!x bitW) bitW ^^
                      data (off + lowIndexNat W r hr' (Function.update x bitW (!x bitW))) h.choose
                  else Function.update x bitW (!x bitW) bitW
                else Function.update x bitW (!x bitW) bitW)) (W.anc j) = false := fun j hj ↦ by
            have hne : W.anc j ≠ bitW := (W.disjIdxAnc ⟨r, hr⟩ j).symm
            have hntgt : ¬∃ i : Fin B, W.tgt i = W.anc j :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt j i hi.symm
            simp [Function.update_of_ne hne, hntgt, hanc' j hj]
          rw [ih hr' (some bitW) (W.hbit hr) (off + 2 ^ r) (n + 1 - 2 ^ r) hrem_le _ hanc1,
            smul_smul, ← pow_add]
          have hnum :
              AdaptiveCircuit.numMeas
                ([AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))] ++
                 selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) off (min n.succ (2 ^ r)) ++
                 [AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))] ++
                 selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) (off + 2 ^ r)
                   (n.succ - 2 ^ r)) =
              (selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) off
                (min (n + 1) (2 ^ r))).numMeas +
              (selectAdaptiveAux W data r hr' (some bitW) (W.hbit hr) (off + 2 ^ r)
                (n + 1 - 2 ^ r)).numMeas := by
            simp only [AdaptiveCircuit.numMeas_append, Nat.succ_eq_add_one]
            simp [AdaptiveCircuit.numMeas]
          rw [hnum, Nat.add_comm]
          simp only [Nat.succ_eq_add_one]
          change _ = _ • (selectUnitaryAux W data r hr' (some bitW) (W.hbit hr) (off + 2 ^ r)
            (n + 1 - 2 ^ r)).eval ((CliffordTGate.x bitW).toPlacedGate.eval
              ((selectUnitaryAux W data r hr' (some bitW) (W.hbit hr) off
                (min (n + 1) (2 ^ r))).eval (ket (Function.update x bitW !x bitW))))
          rw [hsel, CliffordTGate.eval_x_ket]
      | some c =>
        set bitW : Fin m := W.idx ⟨r, hr⟩
        set ancW : Fin m := W.anc ⟨r, hr⟩
        have hcb : c ≠ bitW := (hctrl c rfl).1 ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hca : c ≠ ancW := (hctrl c rfl).2.1 ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hba : bitW ≠ ancW := W.disjIdxAnc ⟨r, hr⟩ ⟨r, hr⟩
        set e : Fin 3 ↪ Fin m := emb3 c bitW ancW hcb hca hba
        have he0 : e 0 = c := by simp [e]
        have he1 : e 1 = bitW := by simp [e]
        have he2 : e 2 = ancW := by simp [e]
        have hxancW : x ancW = false := hanc ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hglue_upd := glue_emb3_update2 hcb hca hba
        have hprep := margolus_prep_neg hcb hca hba x hxancW
        have hupd_anc : ∀ j : Fin k, j.1 < r →
            Function.update x ancW (x c && !x bitW) (W.anc j) = false := fun j hj ↦ by
          rw [Function.update_of_ne (fun h ↦
            absurd (congrArg Fin.val (W.injAnc h)) (Nat.ne_of_lt hj))]
          exact hanc' j hj
        have hgid_meas : (AdaptiveCircuit.mapWires e gidneyAndUncompute).numMeas = 1 := by
          simp [gidneyAndUncompute_mapWires, AdaptiveCircuit.numMeas]
        simp only [selectAdaptiveAux, selectUnitaryAux]
        by_cases hle : n.succ ≤ 2 ^ r
        · simp only [hle, ↓reduceIte]
          rw [AdaptiveCircuit.evalBranch_append, AdaptiveCircuit.evalBranch_append,
            AdaptiveCircuit.evalBranch_append, AdaptiveCircuit.evalBranch_append]
          simp only [AdaptiveCircuit.evalBranch, LayeredCircuit.eval_appendList,
            List.foldl_cons, List.foldl_nil]
          rw [hprep, ih hr' (some ancW) (W.hanc hr) off (n + 1) hle _ hupd_anc,
            selectUnitaryAux_eval_ket W data r hr' (some ancW) (W.hanc hr) off (n + 1) hle _
              hupd_anc]
          dsimp only
          set x₁ : Fin m → Bool := fun q ↦
            if Function.update x ancW (x c && !x bitW) ancW &&
                decide (lowIndexNat W r hr' (Function.update x ancW (x c && !x bitW)) < n + 1) then
              if h : ∃ i : Fin B, W.tgt i = q then
                Function.update x ancW (x c && !x bitW) q ^^
                  data (off + lowIndexNat W r hr' (Function.update x ancW (x c && !x bitW)))
                    h.choose
              else Function.update x ancW (x c && !x bitW) q
            else Function.update x ancW (x c && !x bitW) q
          have hx₁_c : x₁ c = x c := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = c := fun ⟨i, hi⟩ ↦ (hctrl c rfl).2.2 i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hca]
          have hx₁_b : x₁ bitW = x bitW := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hba]
          have hx₁_a : x₁ ancW = (x c && !x bitW) := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_self]
          have hy2 : Function.update x₁ bitW (!x₁ bitW) (e 2) =
              (Function.update x₁ bitW (!x₁ bitW) (e 0) &&
                Function.update x₁ bitW (!x₁ bitW) (e 1)) := by
            simp [he0, he1, he2, Function.update_of_ne hcb, Function.update_self,
              Function.update_of_ne hba.symm, hx₁_c, hx₁_b, hx₁_a]
          rw [map_smul, AdaptiveCircuit.evalBranch_smul, map_smul]
          have hstepX : (LayeredCircuit.single (CliffordTGate.x bitW)).eval (ket x₁) =
              ket (Function.update x₁ bitW (!x₁ bitW)) := by
            rw [LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
          rw [hstepX, gidneyAndUncompute_mapWires_evalBranch e _ hy2, map_smul, smul_smul,
            show emb3 c (W.idx ⟨r, hr⟩) (W.anc ⟨r, hr⟩) hcb hca hba = e from rfl,
            LayeredCircuit.eval_mapWires_ket_of_phased margolusToffoliCircuit_dagger_eval_ket]
          simp only [Function.comp_apply, he0, he1, he2,
            Function.update_of_ne hcb, Function.update_self, Function.update_of_ne hba.symm,
            hx₁_c, hx₁_b, hx₁_a]
          have hph : (x c && !!x bitW && (x c && !x bitW)) = false := by
            cases x c <;> cases x bitW <;> rfl
          have hval : ((x c && !x bitW) ^^ (x c && !x bitW)) = false := Bool.xor_self _
          simp only [hph, Bool.false_eq_true, ↓reduceIte, one_smul, hval]
          change _ = _ • (LayeredCircuit.single (CliffordTGate.x bitW)).eval
            (ket (glue e _ _))
          rw [hglue_upd, LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
          have hnum :
              AdaptiveCircuit.numMeas
                ([AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩))),
                  AdaptiveStep.unitary (LayeredCircuit.mapWires e margolusToffoliCircuit),
                  AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))] ++
                 selectAdaptiveAux W data r hr' (some ancW) (W.hanc hr) off n.succ ++
                 [AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))] ++
                 AdaptiveCircuit.mapWires e gidneyAndUncompute ++
                 [AdaptiveStep.unitary
                   (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))]) =
              (selectAdaptiveAux W data r hr' (some ancW) (W.hanc hr) off (n + 1)).numMeas + 1 := by
            simp only [AdaptiveCircuit.numMeas_append, hgid_meas, Nat.succ_eq_add_one]
            simp [AdaptiveCircuit.numMeas]
          rw [hnum, pow_succ, mul_comm]
        · simp only [hle, ↓reduceIte]
          rw [AdaptiveCircuit.evalBranch_append, AdaptiveCircuit.evalBranch_append,
            AdaptiveCircuit.evalBranch_append, AdaptiveCircuit.evalBranch_append]
          simp only [AdaptiveCircuit.evalBranch, LayeredCircuit.eval_appendList,
            List.foldl_cons, List.foldl_nil]
          rw [hprep, ih hr' (some ancW) (W.hanc hr) off (2 ^ r) le_rfl _ hupd_anc,
            selectUnitaryAux_eval_ket W data r hr' (some ancW) (W.hanc hr) off (2 ^ r) le_rfl _
              hupd_anc]
          dsimp only
          set x₁ : Fin m → Bool := fun q ↦
            if Function.update x ancW (x c && !x bitW) ancW &&
                decide (lowIndexNat W r hr' (Function.update x ancW (x c && !x bitW)) < 2 ^ r) then
              if h : ∃ i : Fin B, W.tgt i = q then
                Function.update x ancW (x c && !x bitW) q ^^
                  data (off + lowIndexNat W r hr' (Function.update x ancW (x c && !x bitW)))
                    h.choose
              else Function.update x ancW (x c && !x bitW) q
            else Function.update x ancW (x c && !x bitW) q
          have hx₁_c : x₁ c = x c := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = c := fun ⟨i, hi⟩ ↦ (hctrl c rfl).2.2 i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hca]
          have hx₁_b : x₁ bitW = x bitW := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_of_ne hba]
          have hx₁_a : x₁ ancW = (x c && !x bitW) := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [x₁, hntgt, Function.update_self]
          rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket, hx₁_c, hx₁_a]
          have htoggle : ((x c && !x bitW) ^^ x c) = (x c && x bitW) := by
            cases x c <;> cases x bitW <;> rfl
          rw [htoggle]
          set x₂ : Fin m → Bool := Function.update x₁ ancW (x c && x bitW)
          have hx₂_anc : ∀ j : Fin k, j.1 < r → x₂ (W.anc j) = false := fun j hj ↦ by
            have hne : W.anc j ≠ ancW := fun h ↦
              absurd (congrArg Fin.val (W.injAnc h)) (Nat.ne_of_lt hj)
            have hntgt : ¬∃ i : Fin B, W.tgt i = W.anc j :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt j i hi.symm
            simp [x₂, x₁, Function.update_of_ne hne, hntgt, hanc' j hj]
          have hrem_le : n + 1 - 2 ^ r ≤ 2 ^ r := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega
          rw [AdaptiveCircuit.evalBranch_smul,
            ih hr' (some ancW) (W.hanc hr) (off + 2 ^ r) (n + 1 - 2 ^ r) hrem_le x₂ hx₂_anc,
            selectUnitaryAux_eval_ket W data r hr' (some ancW) (W.hanc hr) (off + 2 ^ r)
              (n + 1 - 2 ^ r) hrem_le x₂ hx₂_anc]
          dsimp only
          set x₃ : Fin m → Bool := fun q ↦
            if x₂ ancW && decide (lowIndexNat W r hr' x₂ < n + 1 - 2 ^ r) then
              if h : ∃ i : Fin B, W.tgt i = q then
                x₂ q ^^ data (off + 2 ^ r + lowIndexNat W r hr' x₂) h.choose
              else x₂ q
            else x₂ q
          have hx₃_c : x₃ c = x c := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = c := fun ⟨i, hi⟩ ↦ (hctrl c rfl).2.2 i hi.symm
            simp [x₃, x₂, hntgt, Function.update_of_ne hca, hx₁_c]
          have hx₃_b : x₃ bitW = x bitW := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = bitW :=
              fun ⟨i, hi⟩ ↦ W.disjIdxTgt ⟨r, hr⟩ i hi.symm
            simp [x₃, x₂, hntgt, Function.update_of_ne hba, hx₁_b]
          have hx₃_a : x₃ ancW = (x c && x bitW) := by
            have hntgt : ¬∃ i : Fin B, W.tgt i = ancW :=
              fun ⟨i, hi⟩ ↦ W.disjAncTgt ⟨r, hr⟩ i hi.symm
            simp [x₃, x₂, hntgt, Function.update_self]
          have hy2 : x₃ (e 2) = (x₃ (e 0) && x₃ (e 1)) := by
            simp [he0, he1, he2, hx₃_c, hx₃_b, hx₃_a]
          rw [smul_smul, AdaptiveCircuit.evalBranch_smul,
            gidneyAndUncompute_mapWires_evalBranch e x₃ hy2, smul_smul,
            show emb3 c (W.idx ⟨r, hr⟩) (W.anc ⟨r, hr⟩) hcb hca hba = e from rfl,
            LayeredCircuit.eval_mapWires_ket_of_phased margolusToffoliCircuit_dagger_eval_ket]
          simp only [Function.comp_apply, he0, he1, he2, hx₃_c, hx₃_b, hx₃_a]
          have hph : (x c && !x bitW && (x c && x bitW)) = false := by
            cases x c <;> cases x bitW <;> rfl
          have hval : ((x c && x bitW) ^^ (x c && x bitW)) = false := Bool.xor_self _
          simp only [hph, Bool.false_eq_true, ↓reduceIte, one_smul, hval]
          change _ = _ • ket (glue e _ _)
          rw [hglue_upd]
          have hnum :
              AdaptiveCircuit.numMeas
                ([AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩))),
                  AdaptiveStep.unitary (LayeredCircuit.mapWires e margolusToffoliCircuit),
                  AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.x (W.idx ⟨r, hr⟩)))] ++
                 selectAdaptiveAux W data r hr' (some ancW) (W.hanc hr) off (2 ^ r) ++
                 [AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.cnot c ancW hca))] ++
                 selectAdaptiveAux W data r hr' (some ancW) (W.hanc hr) (off + 2 ^ r)
                   (n.succ - 2 ^ r) ++
                 AdaptiveCircuit.mapWires e gidneyAndUncompute) =
              (selectAdaptiveAux W data r hr' (some ancW) (W.hanc hr) off (2 ^ r)).numMeas +
                (selectAdaptiveAux W data r hr' (some ancW) (W.hanc hr) (off + 2 ^ r)
                  (n + 1 - 2 ^ r)).numMeas + 1 := by
            simp only [AdaptiveCircuit.numMeas_append, hgid_meas, Nat.succ_eq_add_one]
            simp [AdaptiveCircuit.numMeas]
          rw [hnum, pow_succ, pow_add]

/-- Every measurement outcome branch of `selectAdaptive` deterministically computes the exact same
data-lookup state as `selectUnitary` (up to the branch amplitude `(1/√2)^{numMeas}`). -/
theorem selectAdaptive_evalBranch_ket {m k B : ℕ} (W : SelectWires m k B) (N : ℕ)
    (hN : N ≤ 2 ^ k) (data : ℕ → Fin B → Bool) (x : Fin m → Bool)
    (hanc : ∀ j : Fin k, x (W.anc j) = false) (outs : List Bool) :
    (selectAdaptive W N data).evalBranch outs (ket x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (selectAdaptive W N data).numMeas) •
        (selectUnitary W N data).eval (ket x) :=
  selectAdaptiveAux_evalBranch_ket W data k le_rfl none (fun _ h ↦ by cases h) 0 N hN
    x (fun j _ ↦ hanc j) outs


end Papers.arxiv_1812_00954

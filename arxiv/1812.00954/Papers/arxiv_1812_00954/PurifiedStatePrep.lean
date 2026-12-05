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


public import Papers.arxiv_1812_00954.AliasComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Purified Density Matrix Preparation with Garbage (`SelectSwap` + Walker's Alias Method)

This module formalizes Appendix A of Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`,
`main.tex:409-439`, Table 1 row 6): preparing a purification of a diagonal density matrix
`ρ = ∑_{x=0}^{N-1} (a_x / ‖a‖₁) |x⟩⟨x|` to trace distance `≤ 2^{-b} ≤ ε` using `O(log(N / ε))`
clean ancillas, `O(λ log(N / ε))` dirty qubits (restored identically), and
`O(N / λ + λ log(N / ε))` T-gates via Walker's alias table, a `SelectSwap` data-lookup oracle,
`comparatorCircuit` (`eq:comparator`), and a controlled register swap (`swapRegLog`).

## Main definitions

* `pspTotalQubits`, `pspCleanAnc`, `pspGarbageQubits`, `pspEmbedClean`, `pspSplitVec`: register
  layout and bipartite system/garbage factorization for purified density-matrix preparation.

## Main results

* `purifiedStatePrep`: full Appendix A theorem (`main.tex:409-439`, Table 1 row 6) with exact
  dirty-qubit restoration, `Cslib.Quantum.traceDistance ρ' ρ ≤ ε`, and T-count
  `O(N / λ + λ log(N / ε))`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Register layout and helper layers -/

/-- Total qubits for Appendix A purified state preparation:
- `0 .. n - 1`: `n` system qubits (`xReg`)
- `n .. 2n - 1`: `n` clean copy qubits (`xCopy`, keeping garbage orthogonal)
- `2n .. 2n + b`: `b + 1` clean qubits (`aReg`, holding `keep x ∈ [0, 2^b]`)
- `2n + b + 1 .. 3n + b`: `n` clean qubits (`aliasReg`, holding `alias x ∈ [2^n]`)
- `3n + b + 1 .. 3n + 2b`: `b` clean qubits (`jReg`, uniform superposition over `[2^b]`)
- `3n + 2b + 1 .. 3n + 2b + 4`: `aTop`, `jTop0`, `jTop1`, `flag` (4 clean qubits)
- `3n + 2b + 5 .. 3n + 3b + 6`: `b + 2` clean carry ancillas
- `3n + 3b + 7 .. 4n + 3b + 6`: `n` clean `SelectSwap` ancillas
- `4n + 3b + 7 .. 4n + 3b + 7 + (b + 1 + n) * 2^l - 1`: `(b + 1 + n) * 2^l` dirty qubits. -/
@[expose] def pspTotalQubits (n b l : ℕ) : ℕ :=
  n + (3 * n + 3 * b + 7) + (b + 1 + n) * 2 ^ l

/-- Clean ancilla count `3n + 3b + 7 = O(log(N / ε))`. -/
@[expose] def pspCleanAnc (n b : ℕ) : ℕ := 3 * n + 3 * b + 7

/-- Garbage + dirty register width `(3n + 3b + 7) + (b + 1 + n) * 2^l`. -/
@[expose] def pspGarbageQubits (n b l : ℕ) : ℕ :=
  (3 * n + 3 * b + 7) + (b + 1 + n) * 2 ^ l

/-- `i`-th output system wire (`0..n-1`) in the purified state-preparation layout. -/
@[expose] def pspSysWire {n b l : ℕ} (i : Fin n) : Fin (pspTotalQubits n b l) :=
  ⟨i.1, by simp only [pspTotalQubits]; omega⟩

/-- `i`-th uniform-index copy wire (`n..2n-1`) in the purified state-preparation layout. -/
@[expose] def pspCopyWire {n b l : ℕ} (i : Fin n) : Fin (pspTotalQubits n b l) :=
  ⟨n + i.1, by simp only [pspTotalQubits]; omega⟩

/-- `i`-th `keep`-register wire (`2n..2n+b`) in the purified state-preparation layout. -/
@[expose] def pspARegWire {n b l : ℕ} (i : Fin (b + 1)) : Fin (pspTotalQubits n b l) :=
  ⟨2 * n + i.1, by simp only [pspTotalQubits]; omega⟩

/-- `i`-th `alias`-register wire (`2n+b+1..3n+b`) in the purified state-preparation layout. -/
@[expose] def pspAliasWire {n b l : ℕ} (i : Fin n) : Fin (pspTotalQubits n b l) :=
  ⟨2 * n + b + 1 + i.1, by simp only [pspTotalQubits]; omega⟩

/-- `i`-th uniform comparison register wire (`3n+b+1..3n+2b`) in the purified layout. -/
@[expose] def pspJRegWire {n b l : ℕ} (i : Fin b) : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + b + 1 + i.1, by simp only [pspTotalQubits]; omega⟩

/-- Top overflow wire for `aReg` in the purified state-preparation comparator. -/
@[expose] def pspATopWire {n b l : ℕ} : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + 2 * b + 1, by simp only [pspTotalQubits]; omega⟩

/-- First top padding wire for `jReg` in the purified state-preparation comparator. -/
@[expose] def pspJTop0Wire {n b l : ℕ} : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + 2 * b + 2, by simp only [pspTotalQubits]; omega⟩

/-- Second top padding wire for `jReg` in the purified state-preparation comparator. -/
@[expose] def pspJTop1Wire {n b l : ℕ} : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + 2 * b + 3, by simp only [pspTotalQubits]; omega⟩

/-- Comparator output flag wire controlling the conditional alias swap. -/
@[expose] def pspFlagWire {n b l : ℕ} : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + 2 * b + 4, by simp only [pspTotalQubits]; omega⟩

/-- `i`-th carry ancilla wire for the `b`-bit comparator in the purified layout. -/
@[expose] def pspCarryWire {n b l : ℕ} (i : Fin (b + 2)) : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + 2 * b + 5 + i.1, by simp only [pspTotalQubits]; omega⟩

/-- `i`-th clean `SelectSwap` ancilla wire in the purified state-preparation layout. -/
@[expose] def pspSelAncWire {n b l : ℕ} (i : Fin n) : Fin (pspTotalQubits n b l) :=
  ⟨3 * n + 3 * b + 7 + i.1, by simp only [pspTotalQubits]; omega⟩

/-- `(r, i)`-th dirty ancilla wire in bank `r < 2^l`, bit `i < b + 1 + n`. -/
@[expose] def pspDirtyWire {n b l : ℕ} (r : Fin (2 ^ l)) (i : Fin (b + 1 + n)) :
    Fin (pspTotalQubits n b l) :=
  ⟨4 * n + 3 * b + 7 + (r.1 * (b + 1 + n) + i.1), by
    simp only [pspTotalQubits]
    have hmul : r.1 * (b + 1 + n) + i.1 < (b + 1 + n) * 2 ^ l := by
      calc r.1 * (b + 1 + n) + i.1 < r.1 * (b + 1 + n) + (b + 1 + n) :=
            Nat.add_lt_add_left i.2 _
        _ = (r.1 + 1) * (b + 1 + n) := by ring
        _ ≤ 2 ^ l * (b + 1 + n) := Nat.mul_le_mul_right _ r.2
        _ = (b + 1 + n) * 2 ^ l := mul_comm _ _
    omega⟩

private theorem pspDirtyWire_inj {n b l : ℕ} (r₁ : Fin (2 ^ l)) (i₁ : Fin (b + 1 + n))
    (r₂ : Fin (2 ^ l)) (i₂ : Fin (b + 1 + n))
    (h : pspDirtyWire (n := n) (b := b) (l := l) r₁ i₁ = pspDirtyWire r₂ i₂) :
    r₁ = r₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  simp only [pspDirtyWire] at hv
  have hB : 0 < b + 1 + n := by omega
  have heq : r₁.1 * (b + 1 + n) + i₁.1 = r₂.1 * (b + 1 + n) + i₂.1 := by omega
  have hr : r₁ = r₂ := Fin.ext (by
    have hd := congrArg (· / (b + 1 + n)) heq
    rw [Nat.add_comm (r₁.1 * (b + 1 + n)), Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt i₁.2, zero_add,
      Nat.add_comm (r₂.1 * (b + 1 + n)), Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt i₂.2, zero_add] at hd
    exact hd)
  subst hr
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Initial basis state `|0^n⟩|0^{clean}⟩|xd⟩` in `pspTotalQubits n b l`. -/
@[expose] def pspInitBasis {n b l : ℕ} (xd : Fin ((b + 1 + n) * 2 ^ l) → Bool) :
    Fin (pspTotalQubits n b l) → Bool :=
  fun q ↦
    if h : 4 * n + 3 * b + 7 ≤ q.1 then
      xd ⟨q.1 - (4 * n + 3 * b + 7), by have := q.2; simp only [pspTotalQubits] at this; omega⟩
    else false

/-- Embedding `|0^n⟩|0^{clean}⟩|φ_dirty⟩` into `Qubits (pspTotalQubits n b l)`. -/
@[expose] noncomputable def pspEmbedClean {n b l : ℕ}
    (φ : Qubits ((b + 1 + n) * 2 ^ l)) : Qubits (pspTotalQubits n b l) :=
  ∑ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool, φ.ofLp xd • ket (pspInitBasis xd)

/-- Reindexes `Qubits (pspTotalQubits n b l)` into the bipartite product space
`(Fin n → Bool) × (Fin (pspGarbageQubits n b l) → Bool)` separating the `n`-qubit system
register (`0..n-1`) from the garbage and dirty registers (`n..`). -/
@[expose] noncomputable def pspSplitVec {n b l : ℕ}
    (ψ : Qubits (pspTotalQubits n b l)) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin (pspGarbageQubits n b l) → Bool)) :=
  WithLp.toLp 2 fun p ↦
    ψ.ofLp (fun q ↦
      if h : q.1 < n then p.1 ⟨q.1, h⟩
      else p.2 ⟨q.1 - n, by
        have := q.2; simp only [pspTotalQubits, pspGarbageQubits] at this ⊢; omega⟩)

private def pspSelectWires {n b l : ℕ} (hl : l ≤ n) :
    SelectSwapDirtyWires (pspTotalQubits n b l) n l (b + 1 + n) hl where
  idx := pspSysWire
  out := fun i ↦
    if h : i.1 < b + 1 then pspARegWire ⟨i.1, h⟩ else pspAliasWire ⟨i.1 - (b + 1), by omega⟩
  anc := fun j ↦ pspSelAncWire ⟨j.1, by omega⟩
  dirty := pspDirtyWire
  injIdx := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspSysWire] at this; omega)
  injOut := fun i₁ i₂ h ↦ by
    dsimp only at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by have := congrArg Fin.val h; simp [pspARegWire] at this; omega)
    · have := congrArg Fin.val h; simp [pspARegWire, pspAliasWire] at this; omega
    · have := congrArg Fin.val h; simp [pspARegWire, pspAliasWire] at this; omega
    · exact Fin.ext (by have := congrArg Fin.val h; simp [pspAliasWire] at this; omega)
  injAnc := fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val h; simp [pspSelAncWire] at this; omega)
  injDirty := pspDirtyWire_inj
  disjIdxOut := fun a c h ↦ by
    split_ifs at h
    · have := congrArg Fin.val h; simp [pspSysWire, pspARegWire] at this; omega
    · have := congrArg Fin.val h; simp [pspSysWire, pspAliasWire] at this; omega
  disjIdxAnc := fun a c h ↦ by
    have := congrArg Fin.val h; simp [pspSysWire, pspSelAncWire] at this; omega
  disjIdxDirty := fun a r i h ↦ by
    have := congrArg Fin.val h; simp [pspSysWire, pspDirtyWire] at this; omega
  disjAncOut := fun a c h ↦ by
    split_ifs at h
    · have := congrArg Fin.val h; simp [pspSelAncWire, pspARegWire] at this; omega
    · have := congrArg Fin.val h; simp [pspSelAncWire, pspAliasWire] at this; omega
  disjOutDirty := fun a r i h ↦ by
    split_ifs at h
    · have := congrArg Fin.val h; simp [pspARegWire, pspDirtyWire] at this; omega
    · have := congrArg Fin.val h; simp [pspAliasWire, pspDirtyWire] at this; omega
  disjAncDirty := fun a r i h ↦ by
    have := congrArg Fin.val h; simp [pspSelAncWire, pspDirtyWire] at this; omega

private def pspCompWires {n b l : ℕ} : CompWires (pspTotalQubits n b l) b where
  aReg := pspARegWire
  aTop := pspATopWire
  jReg := pspJRegWire
  jTop0 := pspJTop0Wire
  jTop1 := pspJTop1Wire
  carry := pspCarryWire
  flag := pspFlagWire
  injA := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspARegWire] at this; omega)
  injJ := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspJRegWire] at this; omega)
  injC := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspCarryWire] at this; omega)
  aTopNeA := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspATopWire, pspARegWire] at this; omega
  aTopNeJ := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspATopWire, pspJRegWire] at this; omega
  aTopNeJ0 := fun h ↦ by
    have := congrArg Fin.val h; simp [pspATopWire, pspJTop0Wire] at this
  aTopNeJ1 := fun h ↦ by
    have := congrArg Fin.val h; simp [pspATopWire, pspJTop1Wire] at this
  aTopNeC := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspATopWire, pspCarryWire] at this; omega
  aTopNeF := fun h ↦ by
    have := congrArg Fin.val h; simp [pspATopWire, pspFlagWire] at this
  disjAJ := fun i j h ↦ by
    have := congrArg Fin.val h; simp [pspARegWire, pspJRegWire] at this; omega
  jTop0NeA := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspJTop0Wire, pspARegWire] at this; omega
  jTop0NeJ := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspJTop0Wire, pspJRegWire] at this; omega
  jTop0NeJ1 := fun h ↦ by
    have := congrArg Fin.val h; simp [pspJTop0Wire, pspJTop1Wire] at this
  jTop0NeC := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspJTop0Wire, pspCarryWire] at this; omega
  jTop0NeF := fun h ↦ by
    have := congrArg Fin.val h; simp [pspJTop0Wire, pspFlagWire] at this
  jTop1NeA := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspJTop1Wire, pspARegWire] at this; omega
  jTop1NeJ := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspJTop1Wire, pspJRegWire] at this; omega
  jTop1NeC := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspJTop1Wire, pspCarryWire] at this; omega
  jTop1NeF := fun h ↦ by
    have := congrArg Fin.val h; simp [pspJTop1Wire, pspFlagWire] at this
  disjAC := fun i j h ↦ by
    have := congrArg Fin.val h; simp [pspARegWire, pspCarryWire] at this; omega
  disjJC := fun i j h ↦ by
    have := congrArg Fin.val h; simp [pspJRegWire, pspCarryWire] at this; omega
  flagNeA := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspFlagWire, pspARegWire] at this; omega
  flagNeJ := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspFlagWire, pspJRegWire] at this; omega
  flagNeC := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspFlagWire, pspCarryWire] at this; omega

private def pspSwapWires {n b l : ℕ} : SwapRegWires (pspTotalQubits n b l) n where
  ctrl := pspFlagWire
  regA := pspSysWire
  regB := pspAliasWire
  injA := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspSysWire] at this; omega)
  injB := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspAliasWire] at this; omega)
  ctrlA := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspFlagWire, pspSysWire] at this; omega
  ctrlB := fun i h ↦ by
    have := congrArg Fin.val h; simp [pspFlagWire, pspAliasWire] at this; omega
  disjAB := fun i j h ↦ by
    have := congrArg Fin.val h; simp [pspSysWire, pspAliasWire] at this; omega

/-- Hadamard layer on a register of `k` distinct wires `reg : Fin k → Fin m`. -/
private def hadamardReg {m k : ℕ} (reg : Fin k → Fin m) : LayeredCircuit m :=
  LayeredCircuit.appendList ((List.finRange k).map fun i ↦
    LayeredCircuit.single (CliffordTGate.h (reg i)))

private theorem hadamardReg_tCount {m k : ℕ} (reg : Fin k → Fin m) :
    (hadamardReg reg).tCount = 0 := by
  simp [hadamardReg, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def,
    LayeredCircuit.tCount_single]

private theorem hadamardReg_eval_ket {m k : ℕ} (reg : Fin k → Fin m)
    (hinj : Function.Injective reg) (x : Fin m → Bool) (h0 : ∀ i : Fin k, x (reg i) = false) :
    (hadamardReg reg).eval (ket x) =
      (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u : Fin k → Bool,
          ket (fun q ↦ if h : ∃ i : Fin k, reg i = q then u h.choose else x q) := by
  have hpref : ∀ (r : ℕ) (hr : r ≤ k),
      (LayeredCircuit.appendList ((List.finRange r).map fun i ↦
        LayeredCircuit.single (CliffordTGate.h (reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)))).eval
          (ket x) =
        (((Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ u : Fin r → Bool,
            ket (fun q ↦
              if h : ∃ i : Fin r, reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = q then u h.choose
              else x q) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [List.finRange_zero, List.map_nil, LayeredCircuit.eval_appendList, List.foldl_nil,
        pow_zero, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
      rw [Finset.sum_eq_single (fun i : Fin 0 ↦ Fin.elim0 i)]
      · simp
      · intro u _ hu; exact absurd (funext fun i ↦ Fin.elim0 i) hu
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ r ih =>
      intro hr
      rw [List.finRange_succ_last, List.map_append, LayeredCircuit.eval_appendList,
        List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmap : ((List.finRange r).map Fin.castSucc).map (fun i : Fin (r + 1) ↦
          LayeredCircuit.single (CliffordTGate.h (reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩))) =
          (List.finRange r).map fun i : Fin r ↦
            LayeredCircuit.single (CliffordTGate.h
              (reg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩)) := by
        rw [List.map_map]; rfl
      rw [hmap, ← LayeredCircuit.eval_appendList, ih (Nat.le_of_succ_le hr), map_smul, map_sum]
      have hsqrt_mul : (((Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt ((2 ^ (r + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 ^ r : ℕ))]
        congr 2; push_cast; ring
      have hupd_bit : ∀ (u : Fin r → Bool) (bit : Bool),
          Function.update (fun q ↦
            if h : ∃ i : Fin r, reg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩ = q then
              u h.choose else x q) (reg ⟨r, hr⟩) bit =
          (fun q ↦
            if h : ∃ i : Fin (r + 1), reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = q then
              snocBit u bit h.choose else x q) := fun u bit ↦ by
        funext q
        by_cases hqr : q = reg ⟨r, hr⟩
        · subst hqr; rw [Function.update_self]
          have hex : ∃ i : Fin (r + 1), reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = reg ⟨r, hr⟩ :=
            ⟨⟨r, Nat.lt_succ_self r⟩, rfl⟩
          have hch : hex.choose = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by
            have := congrArg Fin.val (hinj hex.choose_spec); dsimp only at this; exact this)
          simp [hex, hch, snocBit_apply]
        · rw [Function.update_of_ne hqr]
          by_cases hprev : ∃ i : Fin r,
              reg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩ = q
          · have hnew : ∃ i : Fin (r + 1), reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = q :=
              ⟨hprev.choose.castSucc, hprev.choose_spec⟩
            have hch : hnew.choose = hprev.choose.castSucc := Fin.ext (by
              have := congrArg Fin.val (hinj (hnew.choose_spec.trans hprev.choose_spec.symm))
              dsimp only at this; exact this)
            simp [hprev, hnew, hch, snocBit_apply, hprev.choose.2]
          · have hn_new : ¬∃ i : Fin (r + 1), reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = q := by
              rintro ⟨i, hi⟩
              by_cases hir : i.1 < r
              · exact hprev ⟨⟨i.1, hir⟩, hi⟩
              · have hieq : i.1 = r := by omega
                exact hqr (hi.symm.trans (congrArg reg (Fin.ext hieq)))
            simp [hprev, hn_new]
      have hterm : ∀ u : Fin r → Bool,
          (LayeredCircuit.single (CliffordTGate.h (reg ⟨r, hr⟩))).eval
            (ket fun q ↦
              if h : ∃ i : Fin r, reg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩ = q then
                u h.choose
              else x q) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (fun q ↦
                if h : ∃ i : Fin (r + 1), reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = q then
                  snocBit u false h.choose else x q) +
             ket (fun q ↦
                if h : ∃ i : Fin (r + 1), reg ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = q then
                  snocBit u true h.choose else x q)) := fun u ↦ by
        rw [LayeredCircuit.eval_single, CliffordTGate.eval_h_ket]
        have hnr : ¬∃ i : Fin r,
            reg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩ = reg ⟨r, hr⟩ := by
          rintro ⟨i, hi⟩
          have := congrArg Fin.val (hinj hi); dsimp only at this; omega
        simp only [hnr, ↓reduceDIte, h0 ⟨r, hr⟩, Bool.false_eq_true, ↓reduceIte, one_smul,
          hupd_bit]
      simp_rw [Fin.val_last, hterm]
      rw [← Finset.smul_sum, smul_smul, hsqrt_mul]
      congr 1
      rw [Finset.sum_add_distrib]
      have hpart : (Finset.univ : Finset (Fin (r + 1) → Bool)) =
          (Finset.univ.filter fun v : Fin (r + 1) → Bool ↦ v (Fin.last r) = false) ∪
          (Finset.univ.filter fun v : Fin (r + 1) → Bool ↦ v (Fin.last r) = true) := by
        ext v; simp
      have hdisj : Disjoint
          (Finset.univ.filter fun v : Fin (r + 1) → Bool ↦ v (Fin.last r) = false)
          (Finset.univ.filter fun v : Fin (r + 1) → Bool ↦ v (Fin.last r) = true) := by
        rw [Finset.disjoint_filter]; intro v _ h1 h2; rw [h1] at h2; cases h2
      rw [hpart, Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_bij (fun u _ ↦ snocBit u false) (by intro u _; simp [snocBit_apply])
          (fun u₁ _ u₂ _ h ↦ funext fun i ↦ by
            have := congrFun h i.castSucc; simpa [snocBit_apply, i.2] using this)
          (fun v hv ↦ ⟨fun i ↦ v i.castSucc, Finset.mem_univ _, funext fun i ↦ by
            simp only [snocBit_apply]; split_ifs with hi
            · rfl
            · have : i = Fin.last r := Fin.ext (by rw [Fin.val_last]; omega)
              rw [this, (Finset.mem_filter.mp hv).2]⟩)
          (fun _ _ ↦ rfl)
      · refine Finset.sum_bij (fun u _ ↦ snocBit u true) (by intro u _; simp [snocBit_apply])
          (fun u₁ _ u₂ _ h ↦ funext fun i ↦ by
            have := congrFun h i.castSucc; simpa [snocBit_apply, i.2] using this)
          (fun v hv ↦ ⟨fun i ↦ v i.castSucc, Finset.mem_univ _, funext fun i ↦ by
            simp only [snocBit_apply]; split_ifs with hi
            · rfl
            · have : i = Fin.last r := Fin.ext (by rw [Fin.val_last]; omega)
              rw [this, (Finset.mem_filter.mp hv).2]⟩)
          (fun _ _ ↦ rfl)
  simpa [hadamardReg] using hpref k le_rfl

/-- Copy `pspSysWire i` into `pspCopyWire i` via `n` CNOTs (`0` T-gates). -/
private def pspCopyCircuit {n b l : ℕ} : LayeredCircuit (pspTotalQubits n b l) :=
  LayeredCircuit.appendList ((List.finRange n).map fun i ↦
    LayeredCircuit.single (CliffordTGate.cnot (pspSysWire i) (pspCopyWire i)
      (by intro h; have hv := congrArg Fin.val h; have hi := i.2
          dsimp only [pspSysWire, pspCopyWire] at hv; omega)))

private theorem pspCopyCircuit_tCount {n b l : ℕ} :
    (pspCopyCircuit (n := n) (b := b) (l := l)).tCount = 0 := by
  simp [pspCopyCircuit, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def,
    LayeredCircuit.tCount_single]

private theorem pspCopyCircuit_eval_ket {n b l : ℕ} (x : Fin (pspTotalQubits n b l) → Bool)
    (hcopy0 : ∀ i : Fin n, x (pspCopyWire i) = false) :
    (pspCopyCircuit (n := n) (b := b) (l := l)).eval (ket x) =
      ket (fun q ↦
        if h : ∃ i : Fin n, pspCopyWire i = q then x (pspSysWire h.choose) else x q) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
        LayeredCircuit.single (CliffordTGate.cnot
          (pspSysWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
          (pspCopyWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
          (by intro h; have hv := congrArg Fin.val h; have hi := i.2
              dsimp only [pspSysWire, pspCopyWire] at hv; omega)))).eval (ket x) =
        ket (fun q ↦
          if h : ∃ i : Fin n, i.1 < k ∧ pspCopyWire i = q then x (pspSysWire h.choose)
          else x q) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.map_append, LayeredCircuit.eval_appendList,
        List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmap : ((List.finRange k).map Fin.castSucc).map (fun i : Fin (k + 1) ↦
          LayeredCircuit.single (CliffordTGate.cnot
            (pspSysWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
            (pspCopyWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
            (by intro h; have hv := congrArg Fin.val h; have hi := i.2
                dsimp only [pspSysWire, pspCopyWire] at hv; omega))) =
          (List.finRange k).map fun i : Fin k ↦
            LayeredCircuit.single (CliffordTGate.cnot
              (pspSysWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)
              (pspCopyWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)
              (by intro h; have hv := congrArg Fin.val h; have hi := i.2
                  dsimp only [pspSysWire, pspCopyWire] at hv; omega)) := by
        rw [List.map_map]; rfl
      rw [hmap, ← LayeredCircuit.eval_appendList, ih (Nat.le_of_succ_le hk),
        LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket]
      congr 1; funext q
      simp only [Fin.val_last]
      by_cases hqk : q = pspCopyWire ⟨k, hk⟩
      · subst hqk
        rw [Function.update_self]
        have hn1 : ¬∃ i : Fin n, i.1 < k ∧
            pspCopyWire (b := b) (l := l) i = pspCopyWire ⟨k, hk⟩ := by
          rintro ⟨i, hik, heq⟩; have hv := congrArg Fin.val heq
          dsimp only [pspCopyWire] at hv; omega
        have hn2 : ¬∃ i : Fin n, i.1 < k ∧
            pspCopyWire (b := b) (l := l) i = pspSysWire ⟨k, hk⟩ := by
          rintro ⟨i, _, heq⟩
          have hv := congrArg Fin.val heq; dsimp only [pspCopyWire, pspSysWire] at hv; omega
        have hex : ∃ i : Fin n, i.1 < k + 1 ∧
            pspCopyWire (b := b) (l := l) i = pspCopyWire ⟨k, hk⟩ :=
          ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
        have hch : hex.choose = ⟨k, hk⟩ := Fin.ext (by
          have hv : n + hex.choose.1 = n + k := congrArg Fin.val hex.choose_spec.2
          exact Nat.add_left_cancel hv)
        simp only [hn1, hn2, hex, ↓reduceDIte, hch, hcopy0, Bool.false_xor]
      · rw [Function.update_of_ne hqk]
        by_cases hprev : ∃ i : Fin n, i.1 < k ∧ pspCopyWire (b := b) (l := l) i = q
        · have hnew : ∃ i : Fin n, i.1 < k + 1 ∧ pspCopyWire (b := b) (l := l) i = q :=
            ⟨hprev.choose, Nat.lt_succ_of_lt hprev.choose_spec.1, hprev.choose_spec.2⟩
          have hch : hnew.choose = hprev.choose := Fin.ext (by
            have hv : n + hnew.choose.1 = n + hprev.choose.1 :=
              congrArg Fin.val (hnew.choose_spec.2.trans hprev.choose_spec.2.symm)
            exact Nat.add_left_cancel hv)
          simp only [hprev, hnew, ↓reduceDIte, hch]
        · have hn_new : ¬∃ i : Fin n, i.1 < k + 1 ∧ pspCopyWire (b := b) (l := l) i = q := by
            rintro ⟨i, hik, rfl⟩
            by_cases hlt : i.1 < k
            · exact hprev ⟨i, hlt, rfl⟩
            · exact hqk (congrArg pspCopyWire (Fin.ext (by dsimp only; omega)))
          simp only [hprev, hn_new, ↓reduceDIte]
  have hfull := hpref n le_rfl
  have hcirc : pspCopyCircuit (n := n) (b := b) (l := l) =
      LayeredCircuit.appendList ((List.finRange n).map fun i ↦
        LayeredCircuit.single (CliffordTGate.cnot
          (pspSysWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩)
          (pspCopyWire (b := b) (l := l) ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩)
          (by intro h; have hv := congrArg Fin.val h; have hi := i.2
              dsimp only [pspSysWire, pspCopyWire] at hv; omega))) := rfl
  rw [hcirc, hfull]
  congr 1
  funext q
  by_cases hq : ∃ i : Fin n, pspCopyWire (b := b) (l := l) i = q
  · have hq' : ∃ i : Fin n, i.1 < n ∧ pspCopyWire (b := b) (l := l) i = q :=
      ⟨hq.choose, hq.choose.2, hq.choose_spec⟩
    have hch : hq.choose = hq'.choose := Fin.ext (by
      have hv : n + hq.choose.1 = n + hq'.choose.1 :=
        congrArg Fin.val (hq.choose_spec.trans hq'.choose_spec.2.symm)
      exact Nat.add_left_cancel hv)
    simp only [hq, hq', ↓reduceDIte, hch]
  · have hq' : ¬∃ i : Fin n, i.1 < n ∧ pspCopyWire (b := b) (l := l) i = q :=
      fun ⟨i, _, h⟩ ↦ hq ⟨i, h⟩
    simp only [hq, hq', ↓reduceDIte]

/-! ### Headline Appendix A purified state-preparation theorem (`main.tex:409-439`) -/

/-- **Appendix A: Purified density matrix preparation with garbage (`main.tex:409-439`, Table 1
row 6)**: for any `n`, any `l ≤ n` (`λ = 2^l`), any nonnegative weights `a : Fin (2^n) → ℝ` with
positive sum `∑ a > 0`, and any target trace-distance error `ε > 0`, setting
`b = ⌈log₂⌈1 / ε⌉⌉ + 1 = O(log(1 / ε))`, there is a Clifford+T circuit `C` using
`3n + 3b + 7 = O(log(N / ε))` clean ancillas and `(b + 1 + n) * 2^l = O(λ log(N / ε))` dirty
qubits with T-count
`≤ 16 * 2^(n - l) + 16 * (b + 1 + n) * 2^l + 16 * (b + 2) + 23 * n` (`O(N / λ + λ log(N / ε))`)
such that, for every unit dirty state `φ : Qubits ((b + 1 + n) * 2^l)`, the output state
`ψ_out = C.eval (pspEmbedClean φ)` restores all dirty qubits identically and its reduced density
matrix `ρ' = partialTraceRight (pureState (pspSplitVec ψ_out))` satisfies
`Cslib.Quantum.traceDistance ρ' ρ_target ≤ ε`. -/
theorem purifiedStatePrep {n l : ℕ} (hl : l ≤ n) (a : Fin (2 ^ n) → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hsum : 0 < ∑ x : Fin (2 ^ n), a x)
    {ε : ℝ} (hε : 0 < ε) :
    let b := Nat.clog 2 (Nat.ceil (1 / ε)) + 1
    let ρ_target : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.diagonal fun u ↦ ((a ⟨bitsToNat u, bitsToNat_lt u⟩ / ∑ y, a y : ℝ) : ℂ)
    ∃ C : LayeredCircuit (pspTotalQubits n b l),
      C.tCount ≤ 16 * 2 ^ (n - l) + 16 * (b + 1 + n) * 2 ^ l + 16 * (b + 2) + 23 * n ∧
      ∀ φ : Qubits ((b + 1 + n) * 2 ^ l), ‖φ‖ = 1 →
        Cslib.Quantum.traceDistance
          (Cslib.Quantum.partialTraceRight
            (Cslib.Quantum.pureState (pspSplitVec (C.eval (pspEmbedClean φ)))))
          ρ_target ≤ ε := by
  intro b ρ_target
  have hNpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  obtain ⟨ha'_sum, ha'_err⟩ := roundWeights_spec hNpos b a ha hsum
  set a' : Fin (2 ^ n) → ℕ := roundWeights b a
  obtain ⟨keep, alt, hkeep_le, halias_spec⟩ := exists_alias_table (2 ^ b) a' ha'_sum
  let data : ℕ → Fin (b + 1 + n) → Bool := fun x i ↦
    if hx : x < 2 ^ n then
      if h : i.1 < b + 1 then spNatToBits (b + 1) (keep ⟨x, hx⟩) ⟨i.1, h⟩
      else spNatToBits n (alt ⟨x, hx⟩).1 ⟨i.1 - (b + 1), by omega⟩
    else false
  set C : LayeredCircuit (pspTotalQubits n b l) :=
    LayeredCircuit.appendList
      [hadamardReg (pspSysWire (n := n) (b := b) (l := l)),
       hadamardReg (pspJRegWire (n := n) (b := b) (l := l)),
       pspCopyCircuit,
       selectSwapDirty (pspSelectWires hl) (2 ^ n) data,
       comparatorCircuit pspCompWires,
       swapRegLog pspSwapWires]
  refine ⟨C, ?_, ?_⟩
  · -- T-count bound.
    simp only [C, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hadamardReg_tCount, pspCopyCircuit_tCount, zero_add, add_zero]
    have hsel := selectSwapDirty_tCount_le (pspSelectWires hl) (2 ^ n) data
    rw [selectBlocks_pow hl] at hsel
    have hcmp := comparatorCircuit_tCount_le (pspCompWires (n := n) (b := b) (l := l))
    have hswp := swapRegLog_tCount_le (pspSwapWires (n := n) (b := b) (l := l))
    have hmul_le : (b + 1 + n) * (2 ^ l - 1) ≤ (b + 1 + n) * 2 ^ l :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h16m : 16 * (b + 1 + n) * (2 ^ l - 1) ≤ 16 * (b + 1 + n) * 2 ^ l := by
      have hA : 16 * (b + 1 + n) * (2 ^ l - 1) = 16 * ((b + 1 + n) * (2 ^ l - 1)) := by ring
      have hB : 16 * (b + 1 + n) * 2 ^ l = 16 * ((b + 1 + n) * 2 ^ l) := by ring
      omega
    omega
  · -- Exact reduced density matrix and trace distance `≤ 2^{-b} ≤ ε`.
    intro φ hφ
    let outSys (xs : Fin n → Bool) (js : Fin b → Bool) : Fin n → Bool :=
      let xIdx : Fin (2 ^ n) := ⟨bitsToNat xs, bitsToNat_lt xs⟩
      if keep xIdx ≤ bitsToNat js then spNatToBits n (alt xIdx).1 else xs
    let finalBasis (xs : Fin n → Bool) (js : Fin b → Bool)
        (xd : Fin ((b + 1 + n) * 2 ^ l) → Bool) : Fin (pspTotalQubits n b l) → Bool :=
      let xIdx : Fin (2 ^ n) := ⟨bitsToNat xs, bitsToNat_lt xs⟩
      let fl : Bool := decide (keep xIdx ≤ bitsToNat js)
      fun q ↦
        if h0 : q.1 < n then outSys xs js ⟨q.1, h0⟩
        else if h1 : q.1 < 2 * n then xs ⟨q.1 - n, by omega⟩
        else if h2 : q.1 < 2 * n + b + 1 then
          spNatToBits (b + 1) (keep xIdx) ⟨q.1 - 2 * n, by omega⟩
        else if h3 : q.1 < 3 * n + b + 1 then
          if fl then xs ⟨q.1 - (2 * n + b + 1), by omega⟩
          else spNatToBits n (alt xIdx).1 ⟨q.1 - (2 * n + b + 1), by omega⟩
        else if h4 : q.1 < 3 * n + 2 * b + 1 then js ⟨q.1 - (3 * n + b + 1), by omega⟩
        else if q.1 = 3 * n + 2 * b + 4 then fl
        else if h5 : 4 * n + 3 * b + 7 ≤ q.1 then
          xd ⟨q.1 - (4 * n + 3 * b + 7), by have := q.2; simp only [pspTotalQubits] at this; omega⟩
        else false
    -- Exact action on each dirty basis state `ket (pspInitBasis xd)`.
    have hC_basis : ∀ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool,
        C.eval (ket (pspInitBasis xd)) =
          (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
            ∑ xs : Fin n → Bool, ∑ js : Fin b → Bool, ket (finalBasis xs js xd) := by
      intro xd
      have hSys0 : ∀ i : Fin n,
          pspInitBasis (b := b) (l := l) xd (pspSysWire i) = false := fun i ↦ by
        simp only [pspInitBasis]
        rw [dite_eq_right (by dsimp only [pspSysWire]; have := i.2; omega)]
      have hH_sys := hadamardReg_eval_ket (pspSysWire (n := n) (b := b) (l := l))
        (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspSysWire] at this; omega))
        (pspInitBasis xd) hSys0
      have hH_j : ∀ xs : Fin n → Bool,
          (hadamardReg (pspJRegWire (n := n) (b := b) (l := l))).eval
            (ket fun q ↦ if h : ∃ i : Fin n, pspSysWire i = q then xs h.choose
              else pspInitBasis xd q) =
          (((Real.sqrt ((2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
            ∑ js : Fin b → Bool,
              ket (fun q ↦
                if h1 : ∃ i : Fin b, pspJRegWire i = q then js h1.choose
                else if h2 : ∃ i : Fin n, pspSysWire i = q then xs h2.choose
                else pspInitBasis xd q) := fun xs ↦ by
        refine hadamardReg_eval_ket (pspJRegWire (n := n) (b := b) (l := l))
          (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pspJRegWire] at this; omega))
          _ (fun j ↦ ?_)
        have hn : ¬∃ i : Fin n, pspSysWire (b := b) (l := l) i = pspJRegWire j := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [pspSysWire, pspJRegWire] at this; omega
        simp only [hn, ↓reduceDIte, pspInitBasis]
        rw [dite_eq_right (by dsimp only [pspJRegWire]; have := j.2; omega)]
      have htail : ∀ (xs : Fin n → Bool) (js : Fin b → Bool),
          (swapRegLog pspSwapWires).eval
            ((comparatorCircuit pspCompWires).eval
              ((selectSwapDirty (pspSelectWires hl) (2 ^ n) data).eval
                (pspCopyCircuit.eval
                  (ket fun q ↦
                    if h1 : ∃ i : Fin b, pspJRegWire i = q then js h1.choose
                    else if h2 : ∃ i : Fin n, pspSysWire i = q then xs h2.choose
                    else pspInitBasis xd q)))) =
            ket (finalBasis xs js xd) := by
        intro xs js
        set s0 : Fin (pspTotalQubits n b l) → Bool := fun q ↦
          if h1 : ∃ i : Fin b, pspJRegWire i = q then js h1.choose
          else if h2 : ∃ i : Fin n, pspSysWire i = q then xs h2.choose
          else pspInitBasis xd q
        have hs0_copy : ∀ i : Fin n, s0 (pspCopyWire i) = false := fun i ↦ by
          have h1 : ¬∃ j : Fin b, pspJRegWire (n := n) (l := l) j = pspCopyWire i := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj
            simp [pspJRegWire, pspCopyWire] at this; omega
          have h2 : ¬∃ j : Fin n, pspSysWire (b := b) (l := l) j = pspCopyWire i := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj
            simp [pspSysWire, pspCopyWire] at this; omega
          simp only [s0, h1, h2, ↓reduceDIte, pspInitBasis]
          rw [dite_eq_right (by dsimp only [pspCopyWire]; have := i.2; omega)]
        rw [pspCopyCircuit_eval_ket s0 hs0_copy]
        set s1 : Fin (pspTotalQubits n b l) → Bool :=
          fun q ↦ if h : ∃ i : Fin n, pspCopyWire i = q then s0 (pspSysWire h.choose) else s0 q
        have hs1_anc : ∀ j : Fin (n - l), s1 ((pspSelectWires hl).anc j) = false := fun j ↦ by
          have h0 : ¬∃ i : Fin n,
              pspCopyWire (b := b) (l := l) i = pspSelAncWire ⟨j.1, by omega⟩ := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi
            simp [pspCopyWire, pspSelAncWire] at this; omega
          have h1 : ¬∃ i : Fin b,
              pspJRegWire (n := n) (l := l) i = pspSelAncWire ⟨j.1, by omega⟩ := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi
            simp [pspJRegWire, pspSelAncWire] at this; omega
          have h2 : ¬∃ i : Fin n,
              pspSysWire (b := b) (l := l) i = pspSelAncWire ⟨j.1, by omega⟩ := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi
            simp [pspSysWire, pspSelAncWire] at this; omega
          simp only [s1, pspSelectWires, h0, s0, h1, h2, ↓reduceDIte, pspInitBasis]
          rw [dite_eq_right (by dsimp only [pspSelAncWire]; have := j.2; omega)]
        have hs1_idx : (fun j : Fin n ↦ s1 ((pspSelectWires hl).idx j)) = xs := by
          funext j
          have h0 : ¬∃ i : Fin n, pspCopyWire (b := b) (l := l) i = pspSysWire j := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi
            simp [pspCopyWire, pspSysWire] at this; omega
          have h1 : ¬∃ i : Fin b, pspJRegWire (n := n) (l := l) i = pspSysWire j := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi
            simp [pspJRegWire, pspSysWire] at this; omega
          have h2 : ∃ i : Fin n, pspSysWire (b := b) (l := l) i = pspSysWire j := ⟨j, rfl⟩
          have hch : h2.choose = j := Fin.ext (by
            have := congrArg Fin.val h2.choose_spec
            dsimp only [pspSysWire] at this; exact this)
          simp [s1, pspSelectWires, h0, s0, h1, h2, hch]
        have hlt_x : bitsToNat (fun j : Fin n ↦ s1 ((pspSelectWires hl).idx j)) < 2 ^ n :=
          bitsToNat_lt _
        rw [selectSwapDirty_eval_ket (pspSelectWires hl) (2 ^ n) le_rfl data s1 hs1_anc hlt_x]
        set s2 : Fin (pspTotalQubits n b l) → Bool := fun q ↦
          if h : ∃ i : Fin (b + 1 + n), (pspSelectWires hl).out i = q then
            s1 q ^^ data (bitsToNat (fun j ↦ s1 ((pspSelectWires hl).idx j))) h.choose
          else s1 q
        have hs2_clean : ∀ q : Fin (pspTotalQubits n b l),
            (3 * n + 2 * b + 1 ≤ q.1 ∧ q.1 < 4 * n + 3 * b + 7) → s2 q = false := by
          intro q hq
          have hout : ¬∃ i : Fin (b + 1 + n), (pspSelectWires hl).out i = q := by
            rintro ⟨i, hi⟩; dsimp only [pspSelectWires] at hi; split_ifs at hi
            · have := congrArg Fin.val hi; simp [pspARegWire] at this; omega
            · have := congrArg Fin.val hi; simp [pspAliasWire] at this; omega
          have hcp : ¬∃ i : Fin n, pspCopyWire (b := b) (l := l) i = q := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [pspCopyWire] at this; omega
          have hjr : ¬∃ i : Fin b, pspJRegWire (n := n) (l := l) i = q := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [pspJRegWire] at this; omega
          have hsy : ¬∃ i : Fin n, pspSysWire (b := b) (l := l) i = q := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [pspSysWire] at this; omega
          simp only [s2, hout, ↓reduceDIte, s1, hcp, s0, hjr, hsy, pspInitBasis]
          rw [dite_eq_right (by omega)]
        have hs2_aReg : (fun i : Fin (b + 1) ↦ s2 (pspCompWires.aReg i)) =
            spNatToBits (b + 1) (keep ⟨bitsToNat xs, bitsToNat_lt xs⟩) := by
          funext i
          have hex : ∃ t : Fin (b + 1 + n),
              (pspSelectWires hl).out t = pspARegWire i :=
            ⟨⟨i.1, by omega⟩, by dsimp only [pspSelectWires]; simp [i.2]⟩
          have hch : hex.choose = ⟨i.1, by omega⟩ :=
            (pspSelectWires hl).injOut
              (hex.choose_spec.trans (by dsimp only [pspSelectWires]; simp [i.2]))
          have hs1_a : s1 (pspARegWire i) = false := by
            have hcp : ¬∃ j : Fin n, pspCopyWire (b := b) (l := l) j = pspARegWire i := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj
              simp [pspCopyWire, pspARegWire] at this; omega
            have hjr : ¬∃ j : Fin b, pspJRegWire (n := n) (l := l) j = pspARegWire i := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj
              simp [pspJRegWire, pspARegWire] at this; omega
            have hsy : ¬∃ j : Fin n, pspSysWire (b := b) (l := l) j = pspARegWire i := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj
              simp [pspSysWire, pspARegWire] at this; omega
            simp only [s1, hcp, s0, hjr, hsy, ↓reduceDIte, pspInitBasis]
            rw [dite_eq_right (by dsimp only [pspARegWire]; have := i.2; omega)]
          simp only [pspCompWires, s2, hex, ↓reduceDIte, hch, hs1_a, Bool.false_xor, data,
            hs1_idx, bitsToNat_lt xs, i.2]
        have hs2_jReg : (fun i : Fin b ↦ s2 (pspCompWires.jReg i)) = js := by
          funext i
          have hout : ¬∃ t : Fin (b + 1 + n), (pspSelectWires hl).out t = pspJRegWire i := by
            rintro ⟨t, ht⟩; dsimp only [pspSelectWires] at ht; split_ifs at ht
            · have := congrArg Fin.val ht; simp [pspARegWire, pspJRegWire] at this; omega
            · have := congrArg Fin.val ht; simp [pspAliasWire, pspJRegWire] at this; omega
          have hcp : ¬∃ j : Fin n, pspCopyWire (b := b) (l := l) j = pspJRegWire i := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj
            simp [pspCopyWire, pspJRegWire] at this; omega
          have hex : ∃ j : Fin b, pspJRegWire (n := n) (l := l) j = pspJRegWire i := ⟨i, rfl⟩
          have hch : hex.choose = i := Fin.ext (by
            have hv : 3 * n + b + 1 + hex.choose.1 = 3 * n + b + 1 + i.1 :=
              congrArg Fin.val hex.choose_spec
            exact Nat.add_left_cancel hv)
          simp [pspCompWires, s2, hout, s1, hcp, s0, hex, hch]
        have hs2_aLe : bitsToNat (fun i : Fin (b + 1) ↦ s2 (pspCompWires.aReg i)) ≤ 2 ^ b := by
          rw [hs2_aReg, bitsToNat_spNatToBits (by
            have := hkeep_le ⟨bitsToNat xs, bitsToNat_lt xs⟩
            have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
            have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
            omega)]
          exact hkeep_le _
        rw [comparatorCircuit_eval_ket pspCompWires s2
          (hs2_clean _ (by simp [pspCompWires, pspATopWire]; omega))
          (hs2_clean _ (by simp [pspCompWires, pspJTop0Wire]; omega))
          (hs2_clean _ (by simp [pspCompWires, pspJTop1Wire]; omega))
          (fun i ↦ hs2_clean _ (by simp [pspCompWires, pspCarryWire]; omega))
          (hs2_clean _ (by simp [pspCompWires, pspFlagWire]; omega))
          hs2_aLe,
          swapRegLog_eval_ket pspSwapWires]
        congr 1; funext q
        have hfl_val : decide (bitsToNat (fun i : Fin (b + 1) ↦ s2 (pspCompWires.aReg i)) ≤
            bitsToNat (fun i : Fin b ↦ s2 (pspCompWires.jReg i))) =
            decide (keep ⟨bitsToNat xs, bitsToNat_lt xs⟩ ≤ bitsToNat js) := by
          rw [hs2_aReg, hs2_jReg, bitsToNat_spNatToBits (by
            have := hkeep_le ⟨bitsToNat xs, bitsToNat_lt xs⟩
            have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
            have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
            omega)]
        have hs2_sys : ∀ i : Fin n, s2 (pspSysWire i) = xs i := fun i ↦ by
          have hout : ¬∃ t : Fin (b + 1 + n), (pspSelectWires hl).out t = pspSysWire i :=
            fun ⟨t, ht⟩ ↦ (pspSelectWires hl).disjIdxOut i t ht.symm
          simp only [s2, hout, ↓reduceDIte]
          exact congrFun hs1_idx i
        have hs2_alias : ∀ i : Fin n, s2 (pspAliasWire i) =
            spNatToBits n (alt ⟨bitsToNat xs, bitsToNat_lt xs⟩).1 i := fun i ↦ by
          have hex : ∃ t : Fin (b + 1 + n), (pspSelectWires hl).out t = pspAliasWire i :=
            ⟨⟨b + 1 + i.1, by omega⟩, by
              dsimp only [pspSelectWires]; simp [show ¬(b + 1 + i.1 < b + 1) by omega]⟩
          have hch : hex.choose = ⟨b + 1 + i.1, by omega⟩ :=
            (pspSelectWires hl).injOut (hex.choose_spec.trans (by
              dsimp only [pspSelectWires]; simp [show ¬(b + 1 + i.1 < b + 1) by omega]))
          have hs1_al : s1 (pspAliasWire i) = false := by
            have hcp : ¬∃ j : Fin n, pspCopyWire (b := b) (l := l) j = pspAliasWire i := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj
              simp [pspCopyWire, pspAliasWire] at this; omega
            have hjr : ¬∃ j : Fin b, pspJRegWire (n := n) (l := l) j = pspAliasWire i := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj
              simp [pspJRegWire, pspAliasWire] at this; omega
            have hsy : ¬∃ j : Fin n, pspSysWire (b := b) (l := l) j = pspAliasWire i := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj
              simp [pspSysWire, pspAliasWire] at this; omega
            simp only [s1, hcp, s0, hjr, hsy, ↓reduceDIte, pspInitBasis]
            rw [dite_eq_right (by dsimp only [pspAliasWire]; have := i.2; omega)]
          simp only [s2, hex, ↓reduceDIte, hch, hs1_al, Bool.false_xor, data, hs1_idx,
            bitsToNat_lt xs, show ¬(b + 1 + i.1 < b + 1) by omega, Nat.add_sub_cancel_left]
        rw [swapRegsMap_apply, hfl_val]
        simp only [pspSwapWires, pspCompWires, Function.update_self, finalBasis, outSys]
        by_cases h0 : q.1 < n
        · have hq_eq : pspSysWire (b := b) (l := l) ⟨q.1, h0⟩ = q := Fin.ext rfl
          have hA : ∃ i : Fin n, pspSysWire (b := b) (l := l) i = q := ⟨⟨q.1, h0⟩, hq_eq⟩
          have hch : hA.choose = ⟨q.1, h0⟩ := Fin.ext (by
            have := congrArg Fin.val hA.choose_spec; dsimp only [pspSysWire] at this; exact this)
          have hnf_s : q ≠ pspFlagWire := fun h ↦ by
            have := congrArg Fin.val h; simp [pspFlagWire] at this; omega
          have hnf_a : pspAliasWire (b := b) (l := l) ⟨q.1, h0⟩ ≠ pspFlagWire := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [pspAliasWire, pspFlagWire] at hv; omega
          have hs2_q : s2 q = xs ⟨q.1, h0⟩ := (congrArg s2 hq_eq.symm).trans (hs2_sys ⟨q.1, h0⟩)
          simp only [h0, ↓reduceDIte, hA, hch, Function.update_of_ne hnf_s,
            Function.update_of_ne hnf_a, hs2_q, hs2_alias, decide_eq_true_eq]
          split_ifs <;> rfl
        · have hnA : ¬∃ i : Fin n, pspSysWire (b := b) (l := l) i = q := fun ⟨i, hi⟩ ↦ by
            have := congrArg Fin.val hi; simp [pspSysWire] at this; omega
          by_cases h1 : q.1 < 2 * n
          · have hnB : ¬∃ i : Fin n, pspAliasWire (b := b) (l := l) i = q := fun ⟨i, hi⟩ ↦ by
              have := congrArg Fin.val hi; simp [pspAliasWire] at this; omega
            have hnf : q ≠ pspFlagWire := fun h ↦ by
              have := congrArg Fin.val h; simp [pspFlagWire] at this; omega
            have hout : ¬∃ t : Fin (b + 1 + n), (pspSelectWires hl).out t = q := by
              rintro ⟨t, ht⟩; dsimp only [pspSelectWires] at ht; split_ifs at ht
              · have := congrArg Fin.val ht; simp [pspARegWire] at this; omega
              · have := congrArg Fin.val ht; simp [pspAliasWire] at this; omega
            have hcp : ∃ i : Fin n, pspCopyWire (b := b) (l := l) i = q :=
              ⟨⟨q.1 - n, by omega⟩, Fin.ext (by dsimp only [pspCopyWire]; omega)⟩
            have hch : hcp.choose = ⟨q.1 - n, by omega⟩ := Fin.ext (by
              have hv : n + hcp.choose.1 = q.1 := congrArg Fin.val hcp.choose_spec
              dsimp only; omega)
            have hs0_sys : s0 (pspSysWire hcp.choose) = xs hcp.choose := by
              have hjr : ¬∃ j : Fin b, pspJRegWire (n := n) (l := l) j = pspSysWire hcp.choose := by
                rintro ⟨j, hj⟩; have := congrArg Fin.val hj
                simp [pspJRegWire, pspSysWire] at this; omega
              have hsy : ∃ j : Fin n, pspSysWire (b := b) (l := l) j = pspSysWire hcp.choose :=
                ⟨hcp.choose, rfl⟩
              have hch2 : hsy.choose = hcp.choose := Fin.ext (by
                have := congrArg Fin.val hsy.choose_spec
                dsimp only [pspSysWire] at this; exact this)
              simp [s0, hjr, hsy, hch2]
            rw [hch] at hs0_sys
            simp only [h0, h1, ↓reduceDIte, hnA, hnB, Function.update_of_ne hnf, s2, hout, s1,
              hcp, hch, hs0_sys, ite_self]
          · by_cases h2 : q.1 < 2 * n + b + 1
            · have hnB : ¬∃ i : Fin n, pspAliasWire (b := b) (l := l) i = q := fun ⟨i, hi⟩ ↦ by
                have := congrArg Fin.val hi; simp [pspAliasWire] at this; omega
              have hnf : q ≠ pspFlagWire := fun h ↦ by
                have := congrArg Fin.val h; simp [pspFlagWire] at this; omega
              have hq_eq : pspARegWire (n := n) (b := b) (l := l) ⟨q.1 - 2 * n, by omega⟩ = q :=
                Fin.ext (by dsimp only [pspARegWire]; omega)
              have ha_q : s2 q = spNatToBits (b + 1) (keep ⟨bitsToNat xs, bitsToNat_lt xs⟩)
                  ⟨q.1 - 2 * n, by omega⟩ := by
                have h := congrFun hs2_aReg ⟨q.1 - 2 * n, by omega⟩
                dsimp only [pspCompWires] at h
                rwa [hq_eq] at h
              simp only [h0, h1, h2, ↓reduceDIte, hnA, hnB, Function.update_of_ne hnf, ha_q,
                ite_self]
            · by_cases h3 : q.1 < 3 * n + b + 1
              · have hq_eq : pspAliasWire (b := b) (l := l) ⟨q.1 - (2 * n + b + 1), by omega⟩ = q :=
                  Fin.ext (by dsimp only [pspAliasWire]; omega)
                have hB : ∃ i : Fin n, pspAliasWire (b := b) (l := l) i = q :=
                  ⟨⟨q.1 - (2 * n + b + 1), by omega⟩, hq_eq⟩
                have hch : hB.choose = ⟨q.1 - (2 * n + b + 1), by omega⟩ := Fin.ext (by
                  have hv : 2 * n + b + 1 + hB.choose.1 = q.1 := congrArg Fin.val hB.choose_spec
                  dsimp only; omega)
                have hnf_q : q ≠ pspFlagWire := fun h ↦ by
                  have := congrArg Fin.val h; simp [pspFlagWire] at this; omega
                have hnf_s : pspSysWire (n := n) (b := b) (l := l)
                    ⟨q.1 - (2 * n + b + 1), by omega⟩ ≠ pspFlagWire := fun h ↦ by
                  have := congrArg Fin.val h; simp [pspSysWire, pspFlagWire] at this; omega
                have hs2_q : s2 q = spNatToBits n (alt ⟨bitsToNat xs, bitsToNat_lt xs⟩)
                    ⟨q.1 - (2 * n + b + 1), by omega⟩ :=
                  (congrArg s2 hq_eq.symm).trans (hs2_alias ⟨q.1 - (2 * n + b + 1), by omega⟩)
                simp only [h0, h1, h2, h3, ↓reduceDIte, hnA, hB, hch, Function.update_of_ne hnf_q,
                  Function.update_of_ne hnf_s, hs2_sys, hs2_q]
              · have hnB : ¬∃ i : Fin n, pspAliasWire (b := b) (l := l) i = q := fun ⟨i, hi⟩ ↦ by
                  have := congrArg Fin.val hi; simp [pspAliasWire] at this; omega
                by_cases h4 : q.1 < 3 * n + 2 * b + 1
                · have hnf : q ≠ pspFlagWire := fun h ↦ by
                    have := congrArg Fin.val h; simp [pspFlagWire] at this; omega
                  have hq_eq : pspJRegWire (n := n) (b := b) (l := l)
                      ⟨q.1 - (3 * n + b + 1), by omega⟩ = q :=
                    Fin.ext (by dsimp only [pspJRegWire]; omega)
                  have hj_q : s2 q = js ⟨q.1 - (3 * n + b + 1), by omega⟩ := by
                    have h := congrFun hs2_jReg ⟨q.1 - (3 * n + b + 1), by omega⟩
                    dsimp only [pspCompWires] at h
                    rwa [hq_eq] at h
                  simp only [h0, h1, h2, h3, h4, ↓reduceDIte, hnA, hnB, Function.update_of_ne hnf,
                    hj_q, ite_self]
                · by_cases hflq : q.1 = 3 * n + 2 * b + 4
                  · have hq_eq : q = pspFlagWire := Fin.ext hflq
                    simp only [h0, h1, h2, h3, h4, ↓reduceDIte, hnA, hnB]
                    simp only [hflq, ↓reduceIte]
                    simp only [hq_eq, Function.update_self, ite_self]
                  · have hnf : q ≠ pspFlagWire := fun h ↦
                      hflq (by simpa [pspFlagWire] using congrArg Fin.val h)
                    by_cases h5 : 4 * n + 3 * b + 7 ≤ q.1
                    · have hout : ¬∃ t : Fin (b + 1 + n), (pspSelectWires hl).out t = q := by
                        rintro ⟨t, ht⟩; dsimp only [pspSelectWires] at ht; split_ifs at ht
                        · have := congrArg Fin.val ht; simp [pspARegWire] at this; omega
                        · have := congrArg Fin.val ht; simp [pspAliasWire] at this; omega
                      have hcp : ¬∃ i : Fin n, pspCopyWire (b := b) (l := l) i = q := by
                        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
                        simp [pspCopyWire] at this; omega
                      have hjr : ¬∃ i : Fin b, pspJRegWire (n := n) (l := l) i = q := by
                        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
                        simp [pspJRegWire] at this; omega
                      simp only [h0, h1, h2, h3, h4, hflq, h5, ↓reduceDIte, ↓reduceIte, hnA, hnB,
                        Function.update_of_ne hnf, s2, hout, s1, hcp, s0, hjr, pspInitBasis,
                        ite_self]
                    · have hcl := hs2_clean q (by omega)
                      simp only [h0, h1, h2, h3, h4, hflq, h5, ↓reduceDIte, ↓reduceIte, hnA, hnB,
                        Function.update_of_ne hnf, hcl, ite_self]
      simp only [C, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
      rw [hH_sys, map_smul, map_sum]
      simp_rw [hH_j, ← Finset.smul_sum, map_smul, map_sum, htail]
      rw [smul_smul]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 ^ n : ℕ))]
      congr 2; push_cast; ring
    -- Reduced density matrix `ρ'` on the `n`-qubit system register.
    set ψ_out : Qubits (pspTotalQubits n b l) := C.eval (pspEmbedClean φ)
    have hψ_out : ψ_out =
        (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool,
            ∑ xs : Fin n → Bool, ∑ js : Fin b → Bool,
              φ.ofLp xd • ket (finalBasis xs js xd) := by
      simp only [ψ_out, pspEmbedClean, map_sum, map_smul, hC_basis, smul_comm (φ.ofLp _),
        Finset.smul_sum]
    -- The garbage slice uniquely determines `(xs, js, xd)`.
    let garbOf (xs : Fin n → Bool) (js : Fin b → Bool)
        (xd : Fin ((b + 1 + n) * 2 ^ l) → Bool) : Fin (pspGarbageQubits n b l) → Bool :=
      fun k ↦ finalBasis xs js xd ⟨n + k.1, by
        have := k.2; simp only [pspTotalQubits, pspGarbageQubits] at this ⊢; omega⟩
    have hgarb_inj : ∀ xs₁ js₁ xd₁ xs₂ js₂ xd₂,
        garbOf xs₁ js₁ xd₁ = garbOf xs₂ js₂ xd₂ → xs₁ = xs₂ ∧ js₁ = js₂ ∧ xd₁ = xd₂ := by
      intro xs₁ js₁ xd₁ xs₂ js₂ xd₂ h
      refine ⟨?_, ?_, ?_⟩
      · funext i
        have hi := congrFun h ⟨i.1, by simp only [pspGarbageQubits]; omega⟩
        simp only [garbOf, finalBasis] at hi
        have h0 : ¬(n + i.1 < n) := by omega
        have h1 : n + i.1 < 2 * n := by omega
        simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left] at hi
        exact hi
      · funext i
        have hi := congrFun h ⟨2 * n + b + 1 + i.1, by simp only [pspGarbageQubits]; omega⟩
        simp only [garbOf, finalBasis] at hi
        have h0 : ¬(n + (2 * n + b + 1 + i.1) < n) := by omega
        have h1 : ¬(n + (2 * n + b + 1 + i.1) < 2 * n) := by omega
        have h2 : ¬(n + (2 * n + b + 1 + i.1) < 2 * n + b + 1) := by omega
        have h3 : ¬(n + (2 * n + b + 1 + i.1) < 3 * n + b + 1) := by omega
        have h4 : n + (2 * n + b + 1 + i.1) < 3 * n + 2 * b + 1 := by omega
        simp only [h0, h1, h2, h3, h4, ↓reduceDIte] at hi
        have hsub : (⟨n + (2 * n + b + 1 + i.1) - (3 * n + b + 1), by omega⟩ : Fin b) = i :=
          Fin.ext (by dsimp only; omega)
        rwa [hsub] at hi
      · funext k
        have hk := congrFun h ⟨3 * n + 3 * b + 7 + k.1, by
          have := k.2; simp only [pspGarbageQubits]; omega⟩
        simp only [garbOf, finalBasis] at hk
        have h0 : ¬(n + (3 * n + 3 * b + 7 + k.1) < n) := by omega
        have h1 : ¬(n + (3 * n + 3 * b + 7 + k.1) < 2 * n) := by omega
        have h2 : ¬(n + (3 * n + 3 * b + 7 + k.1) < 2 * n + b + 1) := by omega
        have h3 : ¬(n + (3 * n + 3 * b + 7 + k.1) < 3 * n + b + 1) := by omega
        have h4 : ¬(n + (3 * n + 3 * b + 7 + k.1) < 3 * n + 2 * b + 1) := by omega
        have hfl : ¬(n + (3 * n + 3 * b + 7 + k.1) = 3 * n + 2 * b + 4) := by omega
        have h5 : 4 * n + 3 * b + 7 ≤ n + (3 * n + 3 * b + 7 + k.1) := by omega
        simp only [h0, h1, h2, h3, h4, hfl, h5, ↓reduceDIte, ↓reduceIte] at hk
        have hsub : (⟨n + (3 * n + 3 * b + 7 + k.1) - (4 * n + 3 * b + 7), by omega⟩ :
            Fin ((b + 1 + n) * 2 ^ l)) = k := Fin.ext (by dsimp only; omega)
        rwa [hsub] at hk
    have hsplit_eq : ∀ u g,
        (pspSplitVec ψ_out).ofLp (u, g) =
          (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool,
              ∑ xs : Fin n → Bool, ∑ js : Fin b → Bool,
                if outSys xs js = u ∧ garbOf xs js xd = g then φ.ofLp xd else 0 := by
      intro u g
      simp only [pspSplitVec, hψ_out, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, ket_apply]
      congr 1
      refine Finset.sum_congr rfl fun xd _ ↦ Finset.sum_congr rfl fun xs _ ↦
        Finset.sum_congr rfl fun js _ ↦ ?_
      have hiff : (fun q : Fin (pspTotalQubits n b l) ↦
          if h : q.1 < n then u ⟨q.1, h⟩
          else g ⟨q.1 - n, by
            have := q.2; simp only [pspTotalQubits, pspGarbageQubits] at this ⊢; omega⟩) =
          finalBasis xs js xd ↔ outSys xs js = u ∧ garbOf xs js xd = g := by
        constructor
        · intro heq
          refine ⟨funext fun i ↦ ?_, funext fun k ↦ ?_⟩
          · have := congrFun heq ⟨i.1, by simp only [pspTotalQubits]; omega⟩
            simpa [finalBasis, i.2] using this.symm
          · have := congrFun heq ⟨n + k.1, by
              have := k.2; simp only [pspTotalQubits, pspGarbageQubits] at this ⊢; omega⟩
            simp only [garbOf, show ¬(n + k.1 < n) by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left] at this ⊢
            exact this.symm
        · rintro ⟨rfl, rfl⟩
          funext q
          by_cases hq : q.1 < n
          · simp [finalBasis, hq]
          · simp only [hq, ↓reduceDIte, garbOf]
            congr 1; exact Fin.ext (by dsimp only; omega)
      rw [if_congr hiff rfl rfl]; split_ifs <;> ring
    have hρ'_eq : Cslib.Quantum.partialTraceRight
        (Cslib.Quantum.pureState (pspSplitVec ψ_out)) =
        Matrix.diagonal fun u : Fin n → Bool ↦
          (((a' ⟨bitsToNat u, bitsToNat_lt u⟩ : ℝ) / ((2 ^ n * 2 ^ b : ℕ) : ℝ) : ℝ) : ℂ) := by
      ext u v
      rw [Cslib.Quantum.partialTraceRight_apply]
      simp only [Cslib.Quantum.pureState_apply, hsplit_eq, Matrix.diagonal_apply]
      have hnorm_fac : (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          star (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
          ((((2 ^ n * 2 ^ b : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hterm_g : ∀ g : Fin (pspGarbageQubits n b l) → Bool,
          (∑ xd, ∑ xs, ∑ js, if outSys xs js = u ∧ garbOf xs js xd = g then φ.ofLp xd else 0) *
          star (∑ xd, ∑ xs, ∑ js,
            if outSys xs js = v ∧ garbOf xs js xd = g then φ.ofLp xd else 0) =
          ∑ xd, ∑ xs, ∑ js,
            if outSys xs js = u ∧ outSys xs js = v ∧ garbOf xs js xd = g then
              ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ)
            else 0 := by
        intro g
        by_cases hex : ∃ t : (Fin ((b + 1 + n) * 2 ^ l) → Bool) × (Fin n → Bool) × (Fin b → Bool),
            garbOf t.2.1 t.2.2 t.1 = g
        · obtain ⟨⟨xd₀, xs₀, js₀⟩, hg₀⟩ := hex
          have huniq : ∀ xd xs js, garbOf xs js xd = g → xd = xd₀ ∧ xs = xs₀ ∧ js = js₀ :=
            fun xd xs js hg ↦ by
              obtain ⟨h1, h2, h3⟩ := hgarb_inj xs js xd xs₀ js₀ xd₀ (hg.trans hg₀.symm)
              exact ⟨h3, h1, h2⟩
          have hsum_single : ∀ (f : (Fin ((b + 1 + n) * 2 ^ l) → Bool) → (Fin n → Bool) →
              (Fin b → Bool) → ℂ) (P : (Fin n → Bool) → Prop) [DecidablePred P],
              (∑ xd, ∑ xs, ∑ js,
                if P (outSys xs js) ∧ garbOf xs js xd = g then f xd xs js else 0) =
              if P (outSys xs₀ js₀) then f xd₀ xs₀ js₀ else 0 := by
            intro f P _
            rw [Finset.sum_eq_single xd₀]
            · rw [Finset.sum_eq_single xs₀]
              · rw [Finset.sum_eq_single js₀]
                · simp [hg₀]
                · intro js _ hne
                  have hg : garbOf xs₀ js xd₀ ≠ g := fun h ↦ hne (huniq xd₀ xs₀ js h).2.2
                  simp [hg]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro xs _ hne
                refine Finset.sum_eq_zero fun js _ ↦ ?_
                have hg : garbOf xs js xd₀ ≠ g := fun h ↦ hne (huniq xd₀ xs js h).2.1
                simp [hg]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro xd _ hne
              refine Finset.sum_eq_zero fun xs _ ↦ Finset.sum_eq_zero fun js _ ↦ ?_
              have hg : garbOf xs js xd ≠ g := fun h ↦ hne (huniq xd xs js h).1
              simp [hg]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum_single (fun xd _ _ ↦ φ.ofLp xd) (· = u),
            hsum_single (fun xd _ _ ↦ φ.ofLp xd) (· = v)]
          have h3 := hsum_single (fun xd _ _ ↦ ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ))
            (fun w ↦ w = u ∧ w = v)
          have h3' : (∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u ∧ outSys xs js = v ∧ garbOf xs js xd = g then
                ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ) else 0) =
              if outSys xs₀ js₀ = u ∧ outSys xs₀ js₀ = v then
                ((‖φ.ofLp xd₀‖ ^ 2 : ℝ) : ℂ) else 0 := by
            convert h3 using 2
            refine Finset.sum_congr rfl fun xs _ ↦ Finset.sum_congr rfl fun js _ ↦ ?_
            exact if_congr (by tauto) rfl rfl
          rw [h3']
          by_cases h1 : outSys xs₀ js₀ = u
          · by_cases h2 : outSys xs₀ js₀ = v
            · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte]
              rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · simp only [eq_true h1, eq_false h2, and_false, ↓reduceIte, star_zero, mul_zero]
          · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul]
        · push Not at hex
          have hno : ∀ xd xs js, garbOf xs js xd ≠ g := fun xd xs js ↦ hex (xd, xs, js)
          simp [hno]
      have hfactor : ∀ g : Fin (pspGarbageQubits n b l) → Bool,
          ((((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u ∧ garbOf xs js xd = g then φ.ofLp xd else 0) *
          star ((((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ xd, ∑ xs, ∑ js,
              if outSys xs js = v ∧ garbOf xs js xd = g then φ.ofLp xd else 0) =
          ((((2 ^ n * 2 ^ b : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u ∧ outSys xs js = v ∧ garbOf xs js xd = g then
                ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ)
              else 0 := fun g ↦ by
        rw [star_mul, ← hterm_g g]
        have hrearr : ((((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u ∧ garbOf xs js xd = g then φ.ofLp xd else 0) *
          (star (∑ xd, ∑ xs, ∑ js,
              if outSys xs js = v ∧ garbOf xs js xd = g then φ.ofLp xd else 0) *
            star (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) =
          ((((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            star (((Real.sqrt ((2 ^ n * 2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u ∧ garbOf xs js xd = g then φ.ofLp xd else 0) *
            star (∑ xd, ∑ xs, ∑ js,
              if outSys xs js = v ∧ garbOf xs js xd = g then φ.ofLp xd else 0)) := by ring
        rw [hrearr, hnorm_fac]
      simp_rw [hfactor, ← Finset.mul_sum]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, and_self_left]
        have hswap : (∑ g : Fin (pspGarbageQubits n b l) → Bool,
            ∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u ∧ garbOf xs js xd = g then
                ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ) else 0) =
            ∑ xd, ∑ xs, ∑ js,
              if outSys xs js = u then ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xd _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xs _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun js _ ↦ ?_
          rw [Finset.sum_eq_single (garbOf xs js xd)]
          · simp
          · intro g _ hg; simp [Ne.symm hg]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hswap]
        have hcount : (∑ xs : Fin n → Bool, ∑ js : Fin b → Bool,
            if outSys xs js = u then (1 : ℕ) else 0) = a' ⟨bitsToNat u, bitsToNat_lt u⟩ := by
          set uIdx : Fin (2 ^ n) := ⟨bitsToNat u, bitsToNat_lt u⟩
          have hu_bits : spNatToBits n uIdx.1 = u := spNatToBits_bitsToNat u
          have hcard_lt : ∀ K : ℕ, K ≤ 2 ^ b →
              (∑ js : Fin b → Bool, if bitsToNat js < K then (1 : ℕ) else 0) = K := by
            intro K hK
            have hbij : (Finset.univ.filter fun js : Fin b → Bool ↦ bitsToNat js < K).card =
                (Finset.univ : Finset (Fin K)).card := by
              refine Finset.card_bij (fun js hjs ↦ ⟨bitsToNat js, (Finset.mem_filter.mp hjs).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun a _ c _ heq ↦ by
                  have hnat : bitsToNat a = bitsToNat c := congrArg Fin.val heq
                  rw [← spNatToBits_bitsToNat a, ← spNatToBits_bitsToNat c, hnat])
                (fun i _ ↦ ⟨spNatToBits b i.1, by
                  simp [bitsToNat_spNatToBits (lt_of_lt_of_le i.2 hK), i.2],
                  Fin.ext (bitsToNat_spNatToBits (lt_of_lt_of_le i.2 hK))⟩)
            simpa using hbij
          have hcard_ge : ∀ K : ℕ, K ≤ 2 ^ b →
              (∑ js : Fin b → Bool, if K ≤ bitsToNat js then (1 : ℕ) else 0) = 2 ^ b - K := by
            intro K hK
            have htot : (∑ js : Fin b → Bool, if bitsToNat js < K then (1 : ℕ) else 0) +
                (∑ js : Fin b → Bool, if K ≤ bitsToNat js then (1 : ℕ) else 0) = 2 ^ b := by
              rw [← Finset.sum_add_distrib]
              have h1 : ∀ js : Fin b → Bool,
                  (if bitsToNat js < K then (1 : ℕ) else 0) +
                    (if K ≤ bitsToNat js then 1 else 0) = 1 := fun js ↦ by
                by_cases h : bitsToNat js < K
                · simp [h, show ¬(K ≤ bitsToNat js) by omega]
                · simp [h, show K ≤ bitsToNat js by omega]
              simp [h1]
            have hlt := hcard_lt K hK
            omega
          have hper_xs : ∀ xs : Fin n → Bool,
              (∑ js : Fin b → Bool, if outSys xs js = u then (1 : ℕ) else 0) =
              (if xs = u then keep ⟨bitsToNat xs, bitsToNat_lt xs⟩ else 0) +
              (if alt ⟨bitsToNat xs, bitsToNat_lt xs⟩ = uIdx then
                2 ^ b - keep ⟨bitsToNat xs, bitsToNat_lt xs⟩ else 0) := by
            intro xs
            set xIdx : Fin (2 ^ n) := ⟨bitsToNat xs, bitsToNat_lt xs⟩
            have hal_iff : spNatToBits n (alt xIdx).1 = u ↔ alt xIdx = uIdx := by
              constructor
              · intro h
                have := congrArg bitsToNat h
                rw [bitsToNat_spNatToBits (alt xIdx).2] at this
                exact Fin.ext this
              · intro h; rw [h, hu_bits]
            have hsplit : ∀ js : Fin b → Bool,
                (if outSys xs js = u then (1 : ℕ) else 0) =
                (if bitsToNat js < keep xIdx ∧ xs = u then 1 else 0) +
                (if keep xIdx ≤ bitsToNat js ∧ alt xIdx = uIdx then 1 else 0) := fun js ↦ by
              dsimp only [outSys]
              by_cases hc : keep xIdx ≤ bitsToNat js
              · simp [xIdx, hc, show ¬(bitsToNat js < keep xIdx) by omega, hal_iff]
              · simp [xIdx, hc, show bitsToNat js < keep xIdx by omega]
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) ?_ ?_
            · by_cases hxu : xs = u
              · simp [hxu, hcard_lt _ (hkeep_le _)]
              · simp [hxu]
            · by_cases hau : alt xIdx = uIdx
              · simp [hau, hcard_ge _ (hkeep_le _)]
              · simp [hau]
          simp_rw [hper_xs]
          rw [Finset.sum_add_distrib]
          have h1 : (∑ xs : Fin n → Bool,
              if xs = u then keep ⟨bitsToNat xs, bitsToNat_lt xs⟩ else 0) = keep uIdx := by
            simp [uIdx]
          have h2 : (∑ xs : Fin n → Bool,
              if alt ⟨bitsToNat xs, bitsToNat_lt xs⟩ = uIdx then
                2 ^ b - keep ⟨bitsToNat xs, bitsToNat_lt xs⟩ else 0) =
              ∑ y : Fin (2 ^ n), if alt y = uIdx then 2 ^ b - keep y else 0 := by
            refine Finset.sum_bij (fun xs _ ↦ ⟨bitsToNat xs, bitsToNat_lt xs⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ c _ heq ↦ by
                have hnat : bitsToNat a = bitsToNat c := congrArg Fin.val heq
                rw [← spNatToBits_bitsToNat a, ← spNatToBits_bitsToNat c, hnat])
              (fun y _ ↦ ⟨spNatToBits n y.1, Finset.mem_univ _,
                Fin.ext (bitsToNat_spNatToBits y.2)⟩)
              (fun _ _ ↦ rfl)
          rw [h1, h2, ← halias_spec uIdx]
        have hsum_val : (∑ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool,
            ∑ xs : Fin n → Bool, ∑ js : Fin b → Bool,
              if outSys xs js = u then ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ) else 0) =
            ((a' ⟨bitsToNat u, bitsToNat_lt u⟩ : ℕ) : ℂ) := by
          have hpull : ∀ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool,
              (∑ xs : Fin n → Bool, ∑ js : Fin b → Bool,
                if outSys xs js = u then ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ) else 0) =
              ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ) *
                ((a' ⟨bitsToNat u, bitsToNat_lt u⟩ : ℕ) : ℂ) := fun xd ↦ by
            have hc : (∑ xs : Fin n → Bool, ∑ js : Fin b → Bool,
                if outSys xs js = u then (1 : ℂ) else 0) =
                ((a' ⟨bitsToNat u, bitsToNat_lt u⟩ : ℕ) : ℂ) := by
              exact_mod_cast hcount
            rw [← hc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xs _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun js _ ↦ by split_ifs <;> ring
          simp_rw [hpull]
          rw [← Finset.sum_mul]
          have hφ1 : (∑ xd : Fin ((b + 1 + n) * 2 ^ l) → Bool,
              ((‖φ.ofLp xd‖ ^ 2 : ℝ) : ℂ)) = 1 := by
            rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hφ, one_pow, Complex.ofReal_one]
          rw [hφ1, one_mul]
        rw [hsum_val]
        push_cast; ring
      · simp only [huv, ↓reduceIte]
        have hzero : ∀ g xd xs js,
            ¬(outSys xs js = u ∧ outSys xs js = v ∧ garbOf xs js xd = g) :=
          fun _ _ _ _ ⟨h1, h2, _⟩ ↦ huv (h1.symm.trans h2)
        simp [hzero]
    rw [hρ'_eq, traceDistance_diagonal]
    have hbij : ∑ u : Fin n → Bool,
        |((a' ⟨bitsToNat u, bitsToNat_lt u⟩ : ℝ) / ((2 ^ n * 2 ^ b : ℕ) : ℝ)) -
          a ⟨bitsToNat u, bitsToNat_lt u⟩ / ∑ y, a y| =
        ∑ x : Fin (2 ^ n),
          |((a' x : ℝ) / ((2 ^ n * 2 ^ b : ℕ) : ℝ)) - a x / ∑ y, a y| := by
      refine Finset.sum_bij (fun u _ ↦ ⟨bitsToNat u, bitsToNat_lt u⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ _ u₂ _ heq ↦ by
          have hnat : bitsToNat u₁ = bitsToNat u₂ := congrArg Fin.val heq
          rw [← spNatToBits_bitsToNat u₁, ← spNatToBits_bitsToNat u₂, hnat])
        (fun x _ ↦ ⟨spNatToBits n x.1, Finset.mem_univ _, Fin.ext (bitsToNat_spNatToBits x.2)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have h2b : 1 / (2 : ℝ) ^ b ≤ ε := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hpow : (Nat.ceil (1 / ε) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / ε))) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
      have hle : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / ε))) ≤ (2 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : 1 / ε ≤ (2 : ℝ) ^ b := by linarith
      rw [div_le_iff₀ hpos]
      have h2 : 1 ≤ (2 : ℝ) ^ b * ε := by rwa [div_le_iff₀ hε] at h1
      linarith
    have h2b_nn : 0 ≤ 1 / (2 : ℝ) ^ b := by positivity
    linarith [ha'_err]


end Papers.arxiv_1812_00954

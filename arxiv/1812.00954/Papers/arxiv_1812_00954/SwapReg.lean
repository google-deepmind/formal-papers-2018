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

public import Papers.arxiv_1812_00954.FanoutOpt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B.2 (Part 1): Self-Inverse Toggling and Exact Controlled Register Swaps `Swap_n`

This module formalizes Appendix B.2 (`main.tex:506-590`) of Low, Kliuchnikov, and Schaeffer
(`arXiv:1812.00954`): self-inverse dirty-qubit toggling (`eq:multi-target-V`), controlled
register swaps `Swap_n` (linear-depth, ancilla-free logarithmic-depth with `≤ 7n` T-gates and
T-depth 4, and `4n`-T phase-incorrect), and the multi-register `Swap` network moving register
`x` to register `0` (`main.tex:508-523`).

## Main definitions

* `SwapRegWires`, `swapRegsMap`: controlled `k`-qubit register swap specification.
* `swapRegOfFanout`, `swapRegLinear`, `swapRegLog`, `swapRegPhaseIncorrect`: exact and
  relative-phase `Swap_k` implementations (`tab:cost_comparison_swap`).
* `swapStageCount`, `SwapNetworkWires`, `bitsToNat`: multi-register `Swap` network layout.
* `swapNetworkExact`, `swapNetworkPhaseIncorrect`: exact (`≤ 7b(N - 1)` T) and phase-incorrect
  (`4b(N - 1)` T) `Swap` networks.

## Main results

* `selfInverseToggle_eval`: dirty-qubit self-inverse toggle identity (`main.tex:563`).
* `swapRegLinear_eval_ket`, `swapRegLog_eval_ket`, `swapRegPhaseIncorrect_eval_ket`: exact
  and relative-phase `Swap_k` correctness and Table 4 bounds.
* `sum_swapStageCount`: exact pair sum `∑ c(N, j) = N - 1` (`main.tex:522`).
* `swapNetworkExact_eval_ket`, `swapNetworkPhaseIncorrect_eval_ket`: full `Swap` network
  routing correctness and T-count/depth bounds.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Finset Real

/-! ### Self-inverse dirty-qubit toggling (`eq:multi-target-V`, `main.tex:557-573`) -/

/-- Dirty-qubit self-inverse toggle identity (`main.tex:563`): if `cV` implements controlled-`V`
with `V^2 = I` controlled on dirty qubit `d ≠ z`, where `V` preserves `(z, d)` and commutes with
`CNOT(z, d)`, then `cV · CNOT(z, d) · cV · CNOT(z, d)` implements controlled-`V` controlled on `z`,
leaving the dirty qubit `d` untouched in its arbitrary (possibly entangled) input state. -/
theorem selfInverseToggle_eval {m : ℕ} (z d : Fin m) (hzd : z ≠ d)
    (cV : LayeredCircuit m) (V : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (hV_sq : ∀ ψ, V (V ψ) = ψ)
    (hV_pres_zd : ∀ x y : Fin m → Bool, (V (ket x)).ofLp y ≠ 0 → y z = x z ∧ y d = x d)
    (hV_comm_cnot : ∀ ψ,
      V ((LayeredCircuit.single (CliffordTGate.cnot z d hzd)).eval ψ) =
        (LayeredCircuit.single (CliffordTGate.cnot z d hzd)).eval (V ψ))
    (hcV : ∀ x : Fin m → Bool, cV.eval (ket x) = if x d then V (ket x) else ket x)
    (ψ : Qubits m) :
    let toggle := LayeredCircuit.appendList
      [cV, LayeredCircuit.single (CliffordTGate.cnot z d hzd),
       cV, LayeredCircuit.single (CliffordTGate.cnot z d hzd)]
    toggle.eval ψ =
      ∑ x : Fin m → Bool, ψ.ofLp x • (if x z then V (ket x) else ket x) := by
  let CN : Qubits m ≃ₗᵢ[ℂ] Qubits m := (LayeredCircuit.single (CliffordTGate.cnot z d hzd)).eval
  have hCN_sq : ∀ φ, CN (CN φ) = φ := fun φ ↦ by
    have hbasis : φ = ∑ y : Fin m → Bool, φ.ofLp y • ket y := by ext r; simp [ket_apply]
    conv_lhs => rw [hbasis]
    rw [map_sum, map_sum]
    conv_rhs => rw [hbasis]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [CN, CliffordTGate.eval_cnot_ket, Function.update_of_ne hzd]
  have hCN_ket : ∀ w : Fin m → Bool,
      CN (ket w) = ket (Function.update w d (w d ^^ w z)) := fun w ↦ by
    simp [CN, CliffordTGate.eval_cnot_ket]
  have hcV_on_V : ∀ w : Fin m → Bool,
      cV.eval (V (ket w)) = if w d then ket w else V (ket w) := fun w ↦ by
    have hbasis : V (ket w) = ∑ y : Fin m → Bool, (V (ket w)).ofLp y • ket y := by
      ext r; simp [ket_apply]
    conv_lhs => rw [hbasis]
    rw [map_sum]
    split_ifs with hwd
    · have : (∑ y : Fin m → Bool, cV.eval ((V (ket w)).ofLp y • ket y)) =
          ∑ y : Fin m → Bool, (V (ket w)).ofLp y • V (ket y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h0 : (V (ket w)).ofLp y = 0
        · simp [h0]
        · have hyd : y d = true := (hV_pres_zd w y h0).2.trans hwd
          simp [map_smul, hcV y, hyd]
      rw [this]
      have : (∑ y : Fin m → Bool, (V (ket w)).ofLp y • V (ket y)) = V (V (ket w)) := by
        conv_rhs => rw [hbasis]
        rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ by rw [map_smul]
      rw [this, hV_sq]
    · conv_rhs => rw [hbasis]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h0 : (V (ket w)).ofLp y = 0
      · simp [h0]
      · have hyd : y d = false := by
          have hpres := (hV_pres_zd w y h0).2
          rw [hpres]; cases hw : w d
          · rfl
          · exact absurd hw hwd
        simp [map_smul, hcV y, hyd]
  have hket : ∀ x : Fin m → Bool,
      (LayeredCircuit.appendList
        [cV, LayeredCircuit.single (CliffordTGate.cnot z d hzd),
         cV, LayeredCircuit.single (CliffordTGate.cnot z d hzd)]).eval (ket x) =
        if x z then V (ket x) else ket x := by
    intro x
    simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
    change CN (cV.eval (CN (cV.eval (ket x)))) = _
    rw [hcV x]
    cases hxz : x z <;> cases hxd : x d
    · have hfx : Function.update x d false = x := by rw [← hxd, Function.update_eq_self]
      simp only [Bool.false_eq_true, ↓reduceIte, hCN_ket, hxz, hxd, Bool.xor_false, hfx, hcV]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hV_comm_cnot, hCN_ket, hxz, Bool.xor_false, Function.update_eq_self, hcV_on_V, hxd]
      simp only [↓reduceIte, hCN_ket, hxz, Bool.xor_false, Function.update_eq_self]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hCN_ket, hxz, hxd, Bool.false_xor, hcV]
      simp only [Function.update_self, ↓reduceIte]
      rw [← show CN (ket x) = ket (Function.update x d true) by
          simp [hCN_ket, hxz, hxd], hV_comm_cnot, hCN_sq]
    · simp only [↓reduceIte]
      rw [← hV_comm_cnot, hCN_ket, hxz, hxd, Bool.true_xor, Bool.not_true, hcV_on_V]
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
      rw [← show CN (ket x) = ket (Function.update x d false) by
          simp [hCN_ket, hxz, hxd], hV_comm_cnot, hCN_sq]
  dsimp only
  have hbasis : ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by ext r; simp [ket_apply]
  conv_lhs => rw [hbasis]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hket x]

/-! ### Exact `Swap_n` (linear & logarithmic depth, T-depth 4) -/

/-- Boolean register-swap map swapping `regA i` and `regB i` for all `i : Fin k` iff
`x ctrl = true`. -/
noncomputable def swapRegsMap {m k : ℕ} (ctrl : Fin m) (regA regB : Fin k → Fin m)
    (x : Fin m → Bool) : Fin m → Bool :=
  fun q ↦
    if x ctrl then
      if hA : ∃ i : Fin k, regA i = q then x (regB hA.choose)
      else if hB : ∃ i : Fin k, regB i = q then x (regA hB.choose)
      else x q
    else x q

@[simp] theorem swapRegsMap_apply {m k : ℕ} (ctrl : Fin m) (regA regB : Fin k → Fin m)
    (x : Fin m → Bool) (q : Fin m) :
    swapRegsMap ctrl regA regB x q =
      if x ctrl then
        if hA : ∃ i : Fin k, regA i = q then x (regB hA.choose)
        else if hB : ∃ i : Fin k, regB i = q then x (regA hB.choose)
        else x q
      else x q := by rfl

/-- Disjointness bundle for two `k`-qubit registers `(regA, regB)` and a control qubit `ctrl`. -/
structure SwapRegWires (m k : ℕ) where
  /-- Control qubit. -/
  ctrl : Fin m
  /-- First `k`-qubit register. -/
  regA : Fin k → Fin m
  /-- Second `k`-qubit register. -/
  regB : Fin k → Fin m
  /-- `regA` wires are distinct. -/
  injA : Function.Injective regA
  /-- `regB` wires are distinct. -/
  injB : Function.Injective regB
  /-- `regA` and `regB` are disjoint. -/
  disjAB : ∀ i j : Fin k, regA i ≠ regB j
  /-- `ctrl` is disjoint from `regA`. -/
  ctrlA : ∀ i : Fin k, ctrl ≠ regA i
  /-- `ctrl` is disjoint from `regB`. -/
  ctrlB : ∀ i : Fin k, ctrl ≠ regB i

namespace SwapRegWires

variable {m k : ℕ} (W : SwapRegWires m k)

theorem regA_list_nodup : (List.ofFn W.regA).Nodup :=
  List.nodup_ofFn.mpr W.injA

theorem regB_list_nodup : (List.ofFn W.regB).Nodup :=
  List.nodup_ofFn.mpr W.injB

theorem ctrl_not_mem_regA : W.ctrl ∉ List.ofFn W.regA := by
  rw [List.mem_ofFn]; rintro ⟨i, hi⟩; exact W.ctrlA i hi.symm

theorem ctrl_not_mem_regB : W.ctrl ∉ List.ofFn W.regB := by
  rw [List.mem_ofFn]; rintro ⟨i, hi⟩; exact W.ctrlB i hi.symm

/-- 3-qubit wire embedding `(ctrl, regA i, regB i)`. -/
def emb3_triple (i : Fin k) : Fin 3 ↪ Fin m :=
  emb3 W.ctrl (W.regA i) (W.regB i) (W.ctrlA i) (W.ctrlB i) (W.disjAB i i)

@[simp] theorem emb3_triple_zero (i : Fin k) : W.emb3_triple i 0 = W.ctrl := by
  simp [emb3_triple]

@[simp] theorem emb3_triple_one (i : Fin k) : W.emb3_triple i 1 = W.regA i := by
  simp [emb3_triple]

@[simp] theorem emb3_triple_two (i : Fin k) : W.emb3_triple i 2 = W.regB i := by
  simp [emb3_triple]

end SwapRegWires

/-- Single-qubit Clifford layer for `T^k` (`S`, `Z`, `S†`, or empty according to `k % 8`). -/
def tPowCliffordGate {m : ℕ} (q : Fin m) (k : ℕ) : List (CliffordTGate m) :=
  match k % 8 with
  | 2 | 3 => [CliffordTGate.s q]
  | 4 | 5 => [CliffordTGate.z q]
  | 6 => [CliffordTGate.sdg q]
  | _ => []

/-- Single-qubit T layer for `T^k` (`T`, `T†`, or empty according to `k % 8`, `≤ 1` T-gate). -/
def tPowTGate {m : ℕ} (q : Fin m) (k : ℕ) : List (CliffordTGate m) :=
  match k % 8 with
  | 1 | 3 | 5 => [CliffordTGate.t q]
  | 7 => [CliffordTGate.tdg q]
  | _ => []

private theorem tPow_eval_ket {m : ℕ} (q : Fin m) (k : ℕ) (x : Fin m → Bool) :
    Circuit.eval ((tPowCliffordGate q k ++ tPowTGate q k).map CliffordTGate.toPlacedGate) (ket x) =
      (if x q then Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ k else 1) • ket x := by
  set ω : ℂ := Complex.exp (Complex.I * ((π : ℂ) / 4)) with hω
  have h8 : ω ^ 8 = 1 := by
    rw [hω, ← Complex.exp_nat_mul]
    have h : ((8 : ℕ) : ℂ) * (Complex.I * ((π : ℂ) / 4)) = 2 * π * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_two_pi_mul_I]
  have hpow_mod : ω ^ k = ω ^ (k % 8) := by
    conv_lhs => rw [← Nat.div_add_mod k 8]
    rw [pow_add, pow_mul, h8, one_pow, one_mul]
  have h2 : ω ^ 2 = Complex.I := by
    rw [hω, ← Complex.exp_nat_mul]
    have h : ((2 : ℕ) : ℂ) * (Complex.I * ((π : ℂ) / 4)) = (π / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have h4 : ω ^ 4 = -1 := by
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [h2]
      _ = -1 := Complex.I_sq
  have h6 : ω ^ 6 = -Complex.I := by
    calc ω ^ 6 = ω ^ 4 * ω ^ 2 := by ring
      _ = -Complex.I := by rw [h4, h2]; ring
  have h7 : ω ^ 7 = Complex.exp (-(Complex.I * ((π : ℂ) / 4))) := by
    have hinv : ω * Complex.exp (-(Complex.I * ((π : ℂ) / 4))) = 1 := by
      rw [hω, ← Complex.exp_add]; simp
    have hmul : ω ^ 7 * ω = 1 := by simpa [pow_succ] using h8
    calc ω ^ 7 = ω ^ 7 * (ω * Complex.exp (-(Complex.I * ((π : ℂ) / 4)))) := by
          rw [hinv, mul_one]
      _ = (ω ^ 7 * ω) * Complex.exp (-(Complex.I * ((π : ℂ) / 4))) := by ring
      _ = Complex.exp (-(Complex.I * ((π : ℂ) / 4))) := by rw [hmul, one_mul]
  have h3 : ω ^ 3 = Complex.I * ω := by
    calc ω ^ 3 = ω ^ 2 * ω := by ring
      _ = Complex.I * ω := by rw [h2]
  have h5 : ω ^ 5 = (-1 : ℂ) * ω := by
    calc ω ^ 5 = ω ^ 4 * ω := by ring
      _ = (-1 : ℂ) * ω := by rw [h4]
  rw [hpow_mod]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by norm_num)
  interval_cases hm : k % 8 <;>
    simp only [tPowCliffordGate, tPowTGate, hm, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, Circuit.eval_cons, Circuit.eval_nil, CliffordTGate.eval_s_ket,
      CliffordTGate.eval_sdg_ket, CliffordTGate.eval_z_ket, CliffordTGate.eval_t_ket,
      CliffordTGate.eval_tdg_ket, map_smul, smul_smul, ← hω] <;>
    cases x q <;>
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one, mul_one, one_smul,
      h2, h3, h4, h5, h6, h7]

private theorem eval_parallel_cnot_layer {m k : ℕ} (f g : Fin k → Fin m)
    (hg : Function.Injective g)
    (hdisj : ∀ i j : Fin k, f i ≠ g j) (x : Fin m → Bool) :
    Circuit.eval (((List.finRange k).map fun i ↦
        CliffordTGate.cnot (f i) (g i) (hdisj i i)).map CliffordTGate.toPlacedGate) (ket x) =
      ket (fun q ↦ if h : ∃ i : Fin k, g i = q then x q ^^ x (f h.choose) else x q) := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      ∀ y : Fin m → Bool,
      Circuit.eval ((l.map fun i ↦
          CliffordTGate.cnot (f i) (g i) (hdisj i i)).map CliffordTGate.toPlacedGate) (ket y) =
        ket (fun q ↦ if h : ∃ i ∈ l, g i = q then y q ^^ y (f h.choose) else y q) := by
    intro l hl y
    induction l generalizing y with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, Circuit.eval_cons, CliffordTGate.eval_cnot_ket]
      rw [ih his_nd]
      congr 1; funext q
      by_cases hqis : ∃ j ∈ is, g j = q
      · obtain ⟨j, hj_is, hjq⟩ := hqis
        have hji : j ≠ i := fun h ↦ hi_not (h ▸ hj_is)
        have hqgi : q ≠ g i := fun h ↦ hji (hg (hjq.trans h))
        have hex1 : ∃ j ∈ is, g j = q := ⟨j, hj_is, hjq⟩
        have hex2 : ∃ j ∈ i :: is, g j = q := ⟨j, List.mem_cons_of_mem _ hj_is, hjq⟩
        have hc1 : hex1.choose = j := hg (hex1.choose_spec.2.trans hjq.symm)
        have hc2 : hex2.choose = j := hg (hex2.choose_spec.2.trans hjq.symm)
        simp only [hex1, hex2, ↓reduceDIte, hc1, hc2, Function.update_of_ne hqgi,
          Function.update_of_ne (hdisj j i)]
      · by_cases hqgi : q = g i
        · subst hqgi
          have hex2 : ∃ j ∈ i :: is, g j = g i := ⟨i, List.mem_cons_self .., rfl⟩
          have hc2 : hex2.choose = i := hg hex2.choose_spec.2
          simp only [hqis, hex2, ↓reduceDIte, hc2, Function.update_self]
        · have hex2 : ¬∃ j ∈ i :: is, g j = q := by
            rintro ⟨j, hj, hjq⟩
            rcases List.mem_cons.mp hj with rfl | hmem
            · exact hqgi hjq.symm
            · exact hqis ⟨j, hmem, hjq⟩
          simp only [hqis, hex2, ↓reduceDIte, Function.update_of_ne hqgi]
  rw [haux (List.finRange k) (List.nodup_finRange k) x]
  congr 1; funext q
  by_cases hq : ∃ i : Fin k, g i = q
  · obtain ⟨i, rfl⟩ := hq
    have h1 : ∃ j ∈ List.finRange k, g j = g i := ⟨i, List.mem_finRange i, rfl⟩
    have h2 : ∃ j : Fin k, g j = g i := ⟨i, rfl⟩
    have hc1 : h1.choose = i := hg h1.choose_spec.2
    have hc2 : h2.choose = i := hg h2.choose_spec
    simp only [h1, h2, ↓reduceDIte, hc1, hc2]
  · have h1 : ¬∃ j ∈ List.finRange k, g j = q := fun ⟨j, _, hj⟩ ↦ hq ⟨j, hj⟩
    simp only [h1, hq, ↓reduceDIte]

private theorem eval_parallel_diag_layer {m : ℕ} (gs : List (CliffordTGate m))
    (ph : CliffordTGate m → (Fin m → Bool) → ℂ)
    (hgs : ∀ g ∈ gs, ∀ x, g.toPlacedGate.eval (ket x) = ph g x • ket x) (x : Fin m → Bool) :
    Circuit.eval (gs.map CliffordTGate.toPlacedGate) (ket x) =
      ((gs.map fun g ↦ ph g x).prod) • ket x := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.prod_cons, hgs g (List.mem_cons_self ..),
      map_smul, ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')), smul_smul]

/-- Parametric exact `Swap_k` built from any two `CNOT_k` fanout circuits `fanA`, `fanB` on
`(W.ctrl, W.regA)` and `(W.ctrl, W.regB)` (`main.tex:540-579`): T-count `≤ 7k`, T-depth `≤ 4`,
`0` ancillas, 100% exact (zero phase error). -/
def swapRegOfFanout {m k : ℕ} (W : SwapRegWires m k)
    (fanA fanB : LayeredCircuit m) : LayeredCircuit m :=
  if k = 0 then LayeredCircuit.empty m
  else
    let layerCNOT_BA : LayeredCircuit m :=
      LayeredCircuit.ofLayer
        ((List.finRange k).map fun i ↦ CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm)
        (by
          rw [List.pairwise_map]
          refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
          rw [Finset.disjoint_left]; intro q hq1 hq2
          simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
          · exact hij (W.injB h)
          · exact W.disjAB j i h.symm
          · exact W.disjAB i j h
          · exact hij (W.injA h))
    let layerH_B : LayeredCircuit m :=
      LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦ CliffordTGate.h (W.regB i)) (by
        rw [List.pairwise_map]
        refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
        simp only [CliffordTGate.wireSet_h, Finset.disjoint_singleton]
        exact fun h ↦ hij (W.injB h))
    let layerCliff_ctrl : LayeredCircuit m :=
      LayeredCircuit.ofLayer (tPowCliffordGate W.ctrl k) (by
        unfold tPowCliffordGate; split <;> simp)
    let layerT1 : LayeredCircuit m :=
      LayeredCircuit.ofLayer
        (tPowTGate W.ctrl k ++
          ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regA i)) ++
          ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)))
        (by
          have hpw0 : (tPowTGate W.ctrl k).Pairwise
              (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
            unfold tPowTGate; split <;> simp
          have hpwA : ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regA i)).Pairwise
              (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
            rw [List.pairwise_map]
            refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
            simp only [CliffordTGate.wireSet_t, Finset.disjoint_singleton]
            exact fun h ↦ hij (W.injA h)
          have hpwB : ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)).Pairwise
              (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
            rw [List.pairwise_map]
            refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
            simp only [CliffordTGate.wireSet_t, Finset.disjoint_singleton]
            exact fun h ↦ hij (W.injB h)
          have hctrl_w : ∀ g ∈ tPowTGate W.ctrl k, g.wireSet = {W.ctrl} := by
            intro g hg; unfold tPowTGate at hg; split at hg <;> simp_all
          rw [List.pairwise_append, List.pairwise_append]
          refine ⟨⟨hpw0, hpwA, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩, hpwB, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₂
            rw [hctrl_w g₁ hg₁]; simp [W.ctrlA i]
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg₂
            rcases List.mem_append.mp hg₁ with h0 | hA
            · rw [hctrl_w g₁ h0]; simp [W.ctrlB j]
            · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
              simp [W.disjAB i j])
    let layerCNOT_AB : LayeredCircuit m :=
      LayeredCircuit.ofLayer
        ((List.finRange k).map fun i ↦ CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
        (by
          rw [List.pairwise_map]
          refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
          rw [Finset.disjoint_left]; intro q hq1 hq2
          simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
          · exact hij (W.injA h)
          · exact W.disjAB i j h
          · exact W.disjAB j i h.symm
          · exact hij (W.injB h))
    let layerTdg_B : LayeredCircuit m :=
      LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i)) (by
        rw [List.pairwise_map]
        refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
        simp only [CliffordTGate.wireSet_tdg, Finset.disjoint_singleton]
        exact fun h ↦ hij (W.injB h))
    let layerT_B : LayeredCircuit m :=
      LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)) (by
        rw [List.pairwise_map]
        refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
        simp only [CliffordTGate.wireSet_t, Finset.disjoint_singleton]
        exact fun h ↦ hij (W.injB h))
    let layerTdg_AB : LayeredCircuit m :=
      LayeredCircuit.ofLayer
        (((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regA i)) ++
          ((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i)))
        (by
          rw [List.pairwise_append]
          refine ⟨?_, ?_, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
          · rw [List.pairwise_map]
            refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
            simp only [CliffordTGate.wireSet_tdg, Finset.disjoint_singleton]
            exact fun h ↦ hij (W.injA h)
          · rw [List.pairwise_map]
            refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
            simp only [CliffordTGate.wireSet_tdg, Finset.disjoint_singleton]
            exact fun h ↦ hij (W.injB h)
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₁
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg₂
            simp [W.disjAB i j])
    LayeredCircuit.appendList
      [layerCNOT_BA, layerH_B, layerCliff_ctrl, layerT1, layerCNOT_AB, layerTdg_B,
       fanB, layerT_B, layerCNOT_AB, fanA, layerTdg_AB, fanB, fanA, layerH_B, layerCNOT_BA]

theorem swapRegOfFanout_tCount_le {m k : ℕ} (W : SwapRegWires m k)
    (fanA fanB : LayeredCircuit m) (hA : fanA.tCount = 0) (hB : fanB.tCount = 0) :
    (swapRegOfFanout W fanA fanB).tCount ≤ 7 * k := by
  unfold swapRegOfFanout
  split_ifs with hk
  · simp [hk]
  · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.tCount_ofLayer, hA, hB, List.filter_append, List.length_append]
    have h0 : ∀ l : List (CliffordTGate m), (∀ g ∈ l, g.isT = false) →
        (l.filter CliffordTGate.isT).length = 0 := fun l hl ↦ by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro g hg; simp [hl g hg]
    have h1 : ∀ l : List (CliffordTGate m), (∀ g ∈ l, g.isT = true) →
        (l.filter CliffordTGate.isT).length = l.length := fun l hl ↦ by
      rw [List.filter_eq_self.mpr hl]
    have hcl : ((tPowCliffordGate W.ctrl k).filter CliffordTGate.isT).length = 0 := by
      refine h0 _ fun g hg ↦ ?_
      unfold tPowCliffordGate at hg; split at hg <;> simp_all
    have htp : ((tPowTGate W.ctrl k).filter CliffordTGate.isT).length ≤ 1 := by
      calc ((tPowTGate W.ctrl k).filter CliffordTGate.isT).length
          ≤ (tPowTGate W.ctrl k).length := List.length_filter_le _ _
        _ ≤ 1 := by unfold tPowTGate; split <;> simp
    have hcBA : (((List.finRange k).map fun i ↦
        CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm).filter
          CliffordTGate.isT).length = 0 :=
      h0 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl
    have hcAB : (((List.finRange k).map fun i ↦
        CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)).filter
          CliffordTGate.isT).length = 0 :=
      h0 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl
    have hhB : (((List.finRange k).map fun i ↦ CliffordTGate.h (W.regB i)).filter
        CliffordTGate.isT).length = 0 :=
      h0 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl
    have htA : (((List.finRange k).map fun i ↦ CliffordTGate.t (W.regA i)).filter
        CliffordTGate.isT).length = k := by
      rw [h1 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl]
      simp
    have htB : (((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)).filter
        CliffordTGate.isT).length = k := by
      rw [h1 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl]
      simp
    have htdA : (((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regA i)).filter
        CliffordTGate.isT).length = k := by
      rw [h1 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl]
      simp
    have htdB : (((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i)).filter
        CliffordTGate.isT).length = k := by
      rw [h1 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl]
      simp
    rw [hcl, hcBA, hcAB, hhB, htA, htB, htdA, htdB]
    omega

theorem swapRegOfFanout_tDepth_le {m k : ℕ} (W : SwapRegWires m k)
    (fanA fanB : LayeredCircuit m) (hA : fanA.tDepth = 0) (hB : fanB.tDepth = 0) :
    (swapRegOfFanout W fanA fanB).tDepth ≤ 4 := by
  unfold swapRegOfFanout
  split_ifs with hk
  · simp
  · simp only [LayeredCircuit.tDepth_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.tDepth_ofLayer, hA, hB]
    have h0 : ∀ l : List (CliffordTGate m), (∀ g ∈ l, g.isT = false) →
        (if l.any CliffordTGate.isT then 1 else 0) = 0 := fun l hl ↦ by
      have : l.any CliffordTGate.isT = false := by
        rw [List.any_eq_false]; intro g hg; simp [hl g hg]
      simp [this]
    have hle1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b ↦ by cases b <;> simp
    have hcl : (if (tPowCliffordGate W.ctrl k).any CliffordTGate.isT then 1 else 0) = 0 := by
      refine h0 _ fun g hg ↦ ?_
      unfold tPowCliffordGate at hg; split at hg <;> simp_all
    have hcBA : (if ((List.finRange k).map fun i ↦
        CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm).any
          CliffordTGate.isT then 1 else 0) = 0 :=
      h0 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl
    have hcAB : (if ((List.finRange k).map fun i ↦
        CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)).any
          CliffordTGate.isT then 1 else 0) = 0 :=
      h0 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl
    have hhB : (if ((List.finRange k).map fun i ↦ CliffordTGate.h (W.regB i)).any
        CliffordTGate.isT then 1 else 0) = 0 :=
      h0 _ fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl
    rw [hcl, hcBA, hcAB, hhB]
    have := hle1 ((tPowTGate W.ctrl k ++
      ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regA i)) ++
      ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i))).any CliffordTGate.isT)
    have := hle1 (((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i)).any
      CliffordTGate.isT)
    have := hle1 (((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)).any CliffordTGate.isT)
    have := hle1 ((((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regA i)) ++
      ((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i))).any CliffordTGate.isT)
    omega

theorem swapRegOfFanout_depth_le {m k : ℕ} (W : SwapRegWires m k)
    (fanA fanB : LayeredCircuit m) :
    (swapRegOfFanout W fanA fanB).depth ≤ 2 * fanA.depth + 2 * fanB.depth + 11 := by
  unfold swapRegOfFanout
  split_ifs with hk
  · simp
  · simp only [LayeredCircuit.depth_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.depth_ofLayer]
    omega

theorem swapRegOfFanout_wireSet {m k : ℕ} (W : SwapRegWires m k)
    (fanA fanB : LayeredCircuit m)
    (hWA : ∀ q ∈ fanA.wireSet, q = W.ctrl ∨ ∃ i, W.regA i = q)
    (hWB : ∀ q ∈ fanB.wireSet, q = W.ctrl ∨ ∃ i, W.regB i = q) {q : Fin m}
    (hq : q ∈ (swapRegOfFanout W fanA fanB).wireSet) :
    q = W.ctrl ∨ (∃ i, W.regA i = q) ∨ (∃ i, W.regB i = q) := by
  unfold swapRegOfFanout at hq
  split_ifs at hq with hk
  · simp at hq
  · rw [LayeredCircuit.mem_wireSet_appendList] at hq
    obtain ⟨C, hC, hqC⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hqg
      rcases hqg with rfl | rfl
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hqg
      exact Or.inr (Or.inr ⟨i, hqg.symm⟩)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      unfold tPowCliffordGate at hg
      split at hg <;> simp_all
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      rcases List.mem_append.mp hg with h1 | hB
      · rcases List.mem_append.mp h1 with h0 | hA
        · unfold tPowTGate at h0; split at h0 <;> simp_all
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
          simp only [CliffordTGate.wireSet_t, Finset.mem_singleton] at hqg
          exact Or.inr (Or.inl ⟨i, hqg.symm⟩)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
        simp only [CliffordTGate.wireSet_t, Finset.mem_singleton] at hqg
        exact Or.inr (Or.inr ⟨i, hqg.symm⟩)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hqg
      rcases hqg with rfl | rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_tdg, Finset.mem_singleton] at hqg
      exact Or.inr (Or.inr ⟨i, hqg.symm⟩)
    · rcases hWB q hqC with rfl | hB
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hB)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_t, Finset.mem_singleton] at hqg
      exact Or.inr (Or.inr ⟨i, hqg.symm⟩)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hqg
      rcases hqg with rfl | rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · rcases hWA q hqC with rfl | hA
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hA)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      rcases List.mem_append.mp hg with hA | hB
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
        simp only [CliffordTGate.wireSet_tdg, Finset.mem_singleton] at hqg
        exact Or.inr (Or.inl ⟨i, hqg.symm⟩)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
        simp only [CliffordTGate.wireSet_tdg, Finset.mem_singleton] at hqg
        exact Or.inr (Or.inr ⟨i, hqg.symm⟩)
    · rcases hWB q hqC with rfl | hB
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hB)
    · rcases hWA q hqC with rfl | hA
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hA)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hqg
      exact Or.inr (Or.inr ⟨i, hqg.symm⟩)
    · obtain ⟨g, hg, hqg⟩ := (LayeredCircuit.mem_wireSet_ofLayer ..).mp hqC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hqg
      rcases hqg with rfl | rfl
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, rfl⟩)

/-- Exact basis-state correctness of `swapRegOfFanout` (`eq:swap_controlled`): zero phase error,
zero ancillas. -/
theorem swapRegOfFanout_eval_ket {m k : ℕ} (W : SwapRegWires m k)
    (fanA fanB : LayeredCircuit m)
    (hfanA : ∀ x, fanA.eval (ket x) = ket (fanoutMap W.ctrl (List.ofFn W.regA) x))
    (hfanB : ∀ x, fanB.eval (ket x) = ket (fanoutMap W.ctrl (List.ofFn W.regB) x))
    (x : Fin m → Bool) :
    (swapRegOfFanout W fanA fanB).eval (ket x) = ket (swapRegsMap W.ctrl W.regA W.regB x) := by
  by_cases hk : k = 0
  · subst hk
    simp only [swapRegOfFanout, ↓reduceIte, LayeredCircuit.eval_empty]
    congr 1; funext q; simp [swapRegsMap]
  have hpi4 : Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]
    have h : ((4 : ℕ) : ℂ) * (Complex.I * ((π : ℂ) / 4)) = (π : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_mul_I]
  have hinv : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (-(Complex.I * ((π : ℂ) / 4))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hccz_single : ∀ a b c : Bool,
      (if a then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1) *
      (if b then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1) *
      (if c then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1) *
      (if c ^^ b then Complex.exp (-(Complex.I * ((π : ℂ) / 4))) else 1) *
      (if (c ^^ b) ^^ a then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1) *
      (if b ^^ a then Complex.exp (-(Complex.I * ((π : ℂ) / 4))) else 1) *
      (if ((c ^^ b) ^^ a) ^^ b then Complex.exp (-(Complex.I * ((π : ℂ) / 4))) else 1) =
      if a && b && c then (-1 : ℂ) else 1 := by
    intro a b c
    cases a <;> cases b <;> cases c <;>
      simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, ↓reduceIte, mul_one, one_mul] <;>
      first
      | linear_combination hinv
      | linear_combination (Complex.exp (Complex.I * ((π : ℂ) / 4)) *
          Complex.exp (-(Complex.I * ((π : ℂ) / 4))) + 1) * hinv
      | linear_combination hpi4
  set midCirc : LayeredCircuit m :=
    LayeredCircuit.appendList
      [LayeredCircuit.ofLayer (tPowCliffordGate W.ctrl k)
        (by unfold tPowCliffordGate; split <;> simp),
       LayeredCircuit.ofLayer
         (tPowTGate W.ctrl k ++
           ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regA i)) ++
           ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)))
         (by
           have hpw0 : (tPowTGate W.ctrl k).Pairwise
               (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
             unfold tPowTGate; split <;> simp
           have hpwA : ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regA i)).Pairwise
               (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
             rw [List.pairwise_map]
             refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
             simp only [CliffordTGate.wireSet_t, Finset.disjoint_singleton]
             exact fun h ↦ hij (W.injA h)
           have hpwB : ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)).Pairwise
               (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
             rw [List.pairwise_map]
             refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
             simp only [CliffordTGate.wireSet_t, Finset.disjoint_singleton]
             exact fun h ↦ hij (W.injB h)
           have hctrl_w : ∀ g ∈ tPowTGate W.ctrl k, g.wireSet = {W.ctrl} := by
             intro g hg; unfold tPowTGate at hg
             split at hg <;> simp only [List.mem_singleton, List.not_mem_nil] at hg <;>
               (subst hg; rfl)
           rw [List.pairwise_append, List.pairwise_append]
           refine ⟨⟨hpw0, hpwA, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩, hpwB, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
           · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₂
             rw [hctrl_w g₁ hg₁]; simp [W.ctrlA i]
           · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg₂
             rcases List.mem_append.mp hg₁ with h0 | hA
             · rw [hctrl_w g₁ h0]; simp [W.ctrlB j]
             · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
               simp [W.disjAB i j]),
       LayeredCircuit.ofLayer
         ((List.finRange k).map fun i ↦ CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
         (by
           rw [List.pairwise_map]
           refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
           rw [Finset.disjoint_left]; intro q hq1 hq2
           simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert,
             Finset.mem_singleton] at hq1 hq2
           rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
           · exact hij (W.injA h)
           · exact W.disjAB i j h
           · exact W.disjAB j i h.symm
           · exact hij (W.injB h)),
       LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i)) (by
         rw [List.pairwise_map]
         refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
         simp only [CliffordTGate.wireSet_tdg, Finset.disjoint_singleton]
         exact fun h ↦ hij (W.injB h)),
       fanB,
       LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦ CliffordTGate.t (W.regB i)) (by
         rw [List.pairwise_map]
         refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
         simp only [CliffordTGate.wireSet_t, Finset.disjoint_singleton]
         exact fun h ↦ hij (W.injB h)),
       LayeredCircuit.ofLayer
         ((List.finRange k).map fun i ↦ CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
         (by
           rw [List.pairwise_map]
           refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
           rw [Finset.disjoint_left]; intro q hq1 hq2
           simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert,
             Finset.mem_singleton] at hq1 hq2
           rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
           · exact hij (W.injA h)
           · exact W.disjAB i j h
           · exact W.disjAB j i h.symm
           · exact hij (W.injB h)),
       fanA,
       LayeredCircuit.ofLayer
         (((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regA i)) ++
           ((List.finRange k).map fun i ↦ CliffordTGate.tdg (W.regB i)))
         (by
           rw [List.pairwise_append]
           refine ⟨?_, ?_, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
           · rw [List.pairwise_map]
             refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
             simp only [CliffordTGate.wireSet_tdg, Finset.disjoint_singleton]
             exact fun h ↦ hij (W.injA h)
           · rw [List.pairwise_map]
             refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
             simp only [CliffordTGate.wireSet_tdg, Finset.disjoint_singleton]
             exact fun h ↦ hij (W.injB h)
           · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₁
             obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg₂
             simp [W.disjAB i j]),
       fanB, fanA]
  have hmid (z : Fin m → Bool) :
      midCirc.eval (ket z) =
        (∏ i : Fin k, if z W.ctrl && z (W.regA i) && z (W.regB i) then (-1 : ℂ) else 1) •
          ket z := by
    simp only [midCirc, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
      LayeredCircuit.eval_ofLayer, List.map_append, Circuit.eval_append]
    rw [← Circuit.eval_append ((tPowCliffordGate W.ctrl k).map CliffordTGate.toPlacedGate)
      ((tPowTGate W.ctrl k).map CliffordTGate.toPlacedGate), ← List.map_append, tPow_eval_ket]
    simp only [map_smul]
    rw [eval_parallel_diag_layer _ (fun g y ↦ if y (match g with | .t q => q | _ => W.ctrl)
        then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1)
      (fun g hg y ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact CliffordTGate.eval_t_ket _ y)]
    simp only [map_smul]
    rw [eval_parallel_diag_layer _ (fun g y ↦ if y (match g with | .t q => q | _ => W.ctrl)
        then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1)
      (fun g hg y ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact CliffordTGate.eval_t_ket _ y)]
    simp only [map_smul]
    rw [eval_parallel_cnot_layer W.regA W.regB W.injB W.disjAB]
    rw [eval_parallel_diag_layer _ (fun g y ↦ if y (match g with | .tdg q => q | _ => W.ctrl)
        then Complex.exp (-(Complex.I * ((π : ℂ) / 4))) else 1)
      (fun g hg y ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact CliffordTGate.eval_tdg_ket _ y)]
    simp only [map_smul, hfanB]
    rw [eval_parallel_diag_layer _ (fun g y ↦ if y (match g with | .t q => q | _ => W.ctrl)
        then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1)
      (fun g hg y ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact CliffordTGate.eval_t_ket _ y)]
    simp only [map_smul]
    rw [eval_parallel_cnot_layer W.regA W.regB W.injB W.disjAB]
    simp only [hfanA]
    rw [eval_parallel_diag_layer _ (fun g y ↦ if y (match g with | .tdg q => q | _ => W.ctrl)
        then Complex.exp (-(Complex.I * ((π : ℂ) / 4))) else 1)
      (fun g hg y ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact CliffordTGate.eval_tdg_ket _ y)]
    simp only [map_smul]
    rw [eval_parallel_diag_layer _ (fun g y ↦ if y (match g with | .tdg q => q | _ => W.ctrl)
        then Complex.exp (-(Complex.I * ((π : ℂ) / 4))) else 1)
      (fun g hg y ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact CliffordTGate.eval_tdg_ket _ y)]
    simp only [map_smul, hfanB, hfanA, smul_smul]
    set z1 := fun q ↦ if h : ∃ i : Fin k, W.regB i = q then z q ^^ z (W.regA h.choose) else z q
    set z2 := fanoutMap W.ctrl (List.ofFn W.regB) z1
    set z3 := fun q ↦ if h : ∃ i : Fin k, W.regB i = q then z2 q ^^ z2 (W.regA h.choose) else z2 q
    set z4 := fanoutMap W.ctrl (List.ofFn W.regA) z3
    have hz1_c : z1 W.ctrl = z W.ctrl := by
      have hne : ¬∃ i : Fin k, W.regB i = W.ctrl := fun ⟨i, hi⟩ ↦ W.ctrlB i hi.symm
      simp [z1, hne]
    have hz1_A : ∀ i, z1 (W.regA i) = z (W.regA i) := fun i ↦ by
      have hne : ¬∃ j : Fin k, W.regB j = W.regA i := fun ⟨j, hj⟩ ↦ W.disjAB i j hj.symm
      simp [z1, hne]
    have hz1_B : ∀ i, z1 (W.regB i) = (z (W.regB i) ^^ z (W.regA i)) := fun i ↦ by
      have hex : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
      have hc : hex.choose = i := W.injB hex.choose_spec
      simp [z1, hex, hc]
    have hz2_c : z2 W.ctrl = z W.ctrl := by
      simp [z2, fanoutMap_apply, W.ctrl_not_mem_regB, hz1_c]
    have hz2_A : ∀ i, z2 (W.regA i) = z (W.regA i) := fun i ↦ by
      have hne : W.regA i ∉ List.ofFn W.regB := by
        rw [List.mem_ofFn]; rintro ⟨j, hj⟩; exact W.disjAB i j hj.symm
      simp [z2, fanoutMap_apply, hne, hz1_A]
    have hz2_B : ∀ i, z2 (W.regB i) = ((z (W.regB i) ^^ z (W.regA i)) ^^ z W.ctrl) := fun i ↦ by
      have hmem : W.regB i ∈ List.ofFn W.regB := List.mem_ofFn.mpr ⟨i, rfl⟩
      simp [z2, fanoutMap_apply, hmem, hz1_B, hz1_c]
    have hz3_c : z3 W.ctrl = z W.ctrl := by
      have hne : ¬∃ i : Fin k, W.regB i = W.ctrl := fun ⟨i, hi⟩ ↦ W.ctrlB i hi.symm
      simp [z3, hne, hz2_c]
    have hz3_A : ∀ i, z3 (W.regA i) = z (W.regA i) := fun i ↦ by
      have hne : ¬∃ j : Fin k, W.regB j = W.regA i := fun ⟨j, hj⟩ ↦ W.disjAB i j hj.symm
      simp [z3, hne, hz2_A]
    have hz3_B : ∀ i, z3 (W.regB i) =
        (((z (W.regB i) ^^ z (W.regA i)) ^^ z W.ctrl) ^^ z (W.regA i)) := fun i ↦ by
      have hex : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
      have hc : hex.choose = i := W.injB hex.choose_spec
      simp [z3, hex, hc, hz2_B, hz2_A]
    have hz4_c : z4 W.ctrl = z W.ctrl := by
      simp [z4, fanoutMap_apply, W.ctrl_not_mem_regA, hz3_c]
    have hz4_A : ∀ i, z4 (W.regA i) = (z (W.regA i) ^^ z W.ctrl) := fun i ↦ by
      have hmem : W.regA i ∈ List.ofFn W.regA := List.mem_ofFn.mpr ⟨i, rfl⟩
      simp [z4, fanoutMap_apply, hmem, hz3_A, hz3_c]
    have hz4_B : ∀ i, z4 (W.regB i) =
        (((z (W.regB i) ^^ z (W.regA i)) ^^ z W.ctrl) ^^ z (W.regA i)) := fun i ↦ by
      have hne : W.regB i ∉ List.ofFn W.regA := by
        rw [List.mem_ofFn]; rintro ⟨j, hj⟩; exact W.disjAB j i hj
      simp [z4, fanoutMap_apply, hne, hz3_B]
    have hket_eq : fanoutMap W.ctrl (List.ofFn W.regA)
        (fanoutMap W.ctrl (List.ofFn W.regB) z4) = z := by
      funext q
      by_cases hqA : ∃ i, W.regA i = q
      · obtain ⟨i, rfl⟩ := hqA
        have hmA : W.regA i ∈ List.ofFn W.regA := List.mem_ofFn.mpr ⟨i, rfl⟩
        have hnB : W.regA i ∉ List.ofFn W.regB := by
          rw [List.mem_ofFn]; rintro ⟨j, hj⟩; exact W.disjAB i j hj.symm
        simp only [fanoutMap_apply, hmA, hnB, W.ctrl_not_mem_regB, ↓reduceIte, hz4_A, hz4_c]
        cases z (W.regA i) <;> cases z W.ctrl <;> rfl
      · by_cases hqB : ∃ i, W.regB i = q
        · obtain ⟨i, rfl⟩ := hqB
          have hnA : W.regB i ∉ List.ofFn W.regA := by
            rw [List.mem_ofFn]; rintro ⟨j, hj⟩; exact W.disjAB j i hj
          have hmB : W.regB i ∈ List.ofFn W.regB := List.mem_ofFn.mpr ⟨i, rfl⟩
          simp only [fanoutMap_apply, hnA, hmB, ↓reduceIte, hz4_B, hz4_c]
          cases z (W.regB i) <;> cases z (W.regA i) <;> cases z W.ctrl <;> rfl
        · have hnA : q ∉ List.ofFn W.regA := by rwa [List.mem_ofFn]
          have hnB : q ∉ List.ofFn W.regB := by rwa [List.mem_ofFn]
          simp [fanoutMap_apply, hnA, hnB, z4, z3, z2, z1, hqB]
    rw [hket_eq]
    congr 1
    have hlist_prod : ∀ f : Fin k → ℂ, ((List.finRange k).map f).prod = ∏ i : Fin k, f i :=
      fun _ ↦ rfl
    have hpow_prod : (if z W.ctrl then Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ k else 1) =
        ∏ _ : Fin k, (if z W.ctrl then Complex.exp (Complex.I * ((π : ℂ) / 4)) else 1) := by
      cases z W.ctrl <;> simp
    simp only [List.map_map, Function.comp_def, hz2_B, hz4_A, hz4_B]
    rw [hlist_prod, hlist_prod, hlist_prod, hlist_prod, hlist_prod, hlist_prod, hpow_prod]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hccz_single (z W.ctrl) (z (W.regA i)) (z (W.regB i))]
    have hex : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
    have hc : hex.choose = i := W.injB hex.choose_spec
    simp only [hex, hc, ↓reduceDIte]
    ring
  have hH_conj : ∀ (idxs : List (Fin k)), idxs.Nodup →
      ∀ (D : Qubits m ≃ₗᵢ[ℂ] Qubits m) (phase : (Fin m → Bool) → ℂ),
      (∀ z, D (ket z) = (phase z *
        (idxs.map fun i ↦ if z W.ctrl && z (W.regA i) && z (W.regB i) then (-1 : ℂ) else 1).prod) •
          ket z) →
      (∀ z (i : Fin k), i ∈ idxs →
        phase (Function.update z (W.regB i) (!z (W.regB i))) = phase z) →
      ∀ z : Fin m → Bool,
        Circuit.eval ((idxs.map fun i ↦ (CliffordTGate.h (W.regB i)).toPlacedGate))
          (D (Circuit.eval ((idxs.map fun i ↦ (CliffordTGate.h (W.regB i)).toPlacedGate))
            (ket z))) =
          phase z • ket (fun q ↦ if h : ∃ i ∈ idxs, W.regB i = q
            then z q ^^ (z W.ctrl && z (W.regA h.choose)) else z q) := by
    intro idxs hnd D phase hD hph z
    induction idxs generalizing D phase z with
    | nil =>
      simp only [List.map_nil, Circuit.eval_nil, List.prod_nil, mul_one, hD]
      congr 2; funext q; simp
    | cons i is ih =>
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hstep : ∀ w : Fin m → Bool,
          (CliffordTGate.h (W.regB i)).toPlacedGate.eval
            (Circuit.eval (is.map fun j ↦ (CliffordTGate.h (W.regB j)).toPlacedGate)
              (D (Circuit.eval (is.map fun j ↦ (CliffordTGate.h (W.regB j)).toPlacedGate)
                ((CliffordTGate.h (W.regB i)).toPlacedGate.eval (ket w))))) =
            phase w • ket (fun q ↦ if h : ∃ j ∈ i :: is, W.regB j = q
              then w q ^^ (w W.ctrl && w (W.regA h.choose)) else w q) := by
        intro w
        let phase' (u : Fin m → Bool) : ℂ :=
          phase u * (if u W.ctrl && u (W.regA i) && u (W.regB i) then (-1 : ℂ) else 1)
        have hD' : ∀ u, D (ket u) = (phase' u *
            (is.map fun j ↦
              if u W.ctrl && u (W.regA j) && u (W.regB j) then (-1 : ℂ) else 1).prod) •
            ket u := fun u ↦ by
          rw [hD u]; simp [phase']
        have hph' : ∀ u (j : Fin k), j ∈ is →
            phase' (Function.update u (W.regB j) (!u (W.regB j))) = phase' u := by
          intro u j hj
          have hji : j ≠ i := fun h ↦ hi_not (h ▸ hj)
          have hne_c : W.ctrl ≠ W.regB j := W.ctrlB j
          have hne_A : W.regA i ≠ W.regB j := W.disjAB i j
          have hne_B : W.regB i ≠ W.regB j := fun h ↦ hji (W.injB h.symm)
          simp [phase', hph u j (List.mem_cons_of_mem _ hj), Function.update_of_ne hne_c,
            Function.update_of_ne hne_A, Function.update_of_ne hne_B]
        rw [CliffordTGate.eval_h_ket]
        simp only [map_smul, map_add, ih his_nd D phase' hD' hph']
        have hupd_eq : ∀ b : Bool,
            (fun q ↦ if h : ∃ j ∈ is, W.regB j = q
              then Function.update w (W.regB i) b q ^^
                (Function.update w (W.regB i) b W.ctrl &&
                  Function.update w (W.regB i) b (W.regA h.choose))
              else Function.update w (W.regB i) b q) =
            Function.update (fun q ↦ if h : ∃ j ∈ is, W.regB j = q
              then w q ^^ (w W.ctrl && w (W.regA h.choose)) else w q) (W.regB i) b := by
          intro b; funext q
          by_cases hqi : q = W.regB i
          · subst hqi
            have hnis : ¬∃ j ∈ is, W.regB j = W.regB i := by
              rintro ⟨j, hj, hjeq⟩; exact hi_not (W.injB hjeq ▸ hj)
            simp [hnis]
          · simp only [Function.update_of_ne hqi, Function.update_of_ne (W.ctrlB i),
              Function.update_of_ne (W.disjAB _ i)]
        rw [hupd_eq false, hupd_eq true]
        set u := fun q ↦ if h : ∃ j ∈ is, W.regB j = q
          then w q ^^ (w W.ctrl && w (W.regA h.choose)) else w q
        simp only [CliffordTGate.eval_h_ket, Function.update_self,
          Function.update_idem, smul_add, smul_smul]
        have hph_f : phase (Function.update w (W.regB i) false) = phase w := by
          cases hb : w (W.regB i)
          · have : Function.update w (W.regB i) false = w := by
              rw [← hb, Function.update_eq_self]
            rw [this]
          · have : Function.update w (W.regB i) false =
                Function.update w (W.regB i) (!w (W.regB i)) := by simp [hb]
            rw [this, hph w i (List.mem_cons_self ..)]
        have hph_t : phase (Function.update w (W.regB i) true) = phase w := by
          cases hb : w (W.regB i)
          · have : Function.update w (W.regB i) true =
                Function.update w (W.regB i) (!w (W.regB i)) := by simp [hb]
            rw [this, hph w i (List.mem_cons_self ..)]
          · have : Function.update w (W.regB i) true = w := by
              rw [← hb, Function.update_eq_self]
            rw [this]
        have hgoal_ket : (fun q ↦ if h : ∃ j ∈ i :: is, W.regB j = q
            then w q ^^ (w W.ctrl && w (W.regA h.choose)) else w q) =
            Function.update u (W.regB i) (w (W.regB i) ^^ (w W.ctrl && w (W.regA i))) := by
          funext q
          by_cases hqi : q = W.regB i
          · subst hqi
            have hex : ∃ j ∈ i :: is, W.regB j = W.regB i := ⟨i, List.mem_cons_self .., rfl⟩
            have hc : hex.choose = i := W.injB hex.choose_spec.2
            simp only [hex, ↓reduceDIte, hc, Function.update_self]
          · rw [Function.update_of_ne hqi]
            by_cases hqis : ∃ j ∈ is, W.regB j = q
            · obtain ⟨j, hj, rfl⟩ := hqis
              have h1 : ∃ l ∈ i :: is, W.regB l = W.regB j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
              have h2 : ∃ l ∈ is, W.regB l = W.regB j := ⟨j, hj, rfl⟩
              have hc1 : h1.choose = j := W.injB h1.choose_spec.2
              have hc2 : h2.choose = j := W.injB h2.choose_spec.2
              simp only [u, h1, h2, ↓reduceDIte, hc1, hc2]
            · have h1 : ¬∃ l ∈ i :: is, W.regB l = q := by
                rintro ⟨l, hl, rfl⟩
                rcases List.mem_cons.mp hl with rfl | hmem
                · exact hqi rfl
                · exact hqis ⟨l, hmem, rfl⟩
              simp only [u, h1, hqis, ↓reduceDIte]
        rw [hgoal_ket]
        simp only [phase', hph_f, hph_t, Function.update_of_ne (W.ctrlB i),
          Function.update_of_ne (W.disjAB i i), Function.update_self, Complex.ofReal_inv]
        set k0 := ket (Function.update u (W.regB i) false)
        set k1 := ket (Function.update u (W.regB i) true)
        have hlin : ∀ a b c d : ℂ,
            (a • k0 + b • k1) + (c • k0 + d • k1) = (a + c) • k0 + (b + d) • k1 := fun _ _ _ _ ↦ by
          module
        rw [hlin]
        have hplus : ((Real.sqrt 2 : ℂ)⁻¹ * (phase w * (Real.sqrt 2 : ℂ)⁻¹) +
            (Real.sqrt 2 : ℂ)⁻¹ * (phase w * (Real.sqrt 2 : ℂ)⁻¹)) = phase w := by
          linear_combination phase w * hsq
        cases w W.ctrl <;> cases w (W.regA i) <;> cases w (W.regB i) <;>
          simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.false_xor,
            Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte, mul_one, one_mul,
            neg_mul, mul_neg, neg_neg, hplus, add_neg_cancel, zero_smul, add_zero, zero_add] <;>
          rfl
      have hcomm_H : Circuit.eval ((CliffordTGate.h (W.regB i)).toPlacedGate ::
            is.map fun j ↦ (CliffordTGate.h (W.regB j)).toPlacedGate) =
          Circuit.eval ((is.map fun j ↦ (CliffordTGate.h (W.regB j)).toPlacedGate) ++
            [(CliffordTGate.h (W.regB i)).toPlacedGate]) := by
        ext1 φ; simp only [Circuit.eval]
        congr 2; apply Subtype.ext; simp only [Circuit.matrix_cons, Circuit.matrix_append,
          Circuit.matrix_nil, one_mul]
        have hc : Circuit.matrix (is.map fun j ↦ (CliffordTGate.h (W.regB j)).toPlacedGate) *
            (CliffordTGate.h (W.regB i)).toPlacedGate.matrix =
          (CliffordTGate.h (W.regB i)).toPlacedGate.matrix *
            Circuit.matrix (is.map fun j ↦ (CliffordTGate.h (W.regB j)).toPlacedGate) := by
          clear hstep ih his_nd hnd hD hph
          induction is with
          | nil => simp
          | cons j js ihj =>
            have hji : j ≠ i := fun h ↦ hi_not (h ▸ List.mem_cons_self ..)
            have hdisj_ji : Disjoint (CliffordTGate.h (W.regB j)).wireSet
                (CliffordTGate.h (W.regB i)).wireSet := by
              simp only [CliffordTGate.wireSet_h, Finset.disjoint_singleton]
              exact fun h ↦ hji (W.injB h)
            simp only [List.map_cons, Circuit.matrix_cons]
            rw [mul_assoc,
              cliffordTGate_commute_of_disjoint (CliffordTGate.h (W.regB j))
                (CliffordTGate.h (W.regB i)) hdisj_ji,
              ← mul_assoc, ihj (fun h ↦ hi_not (List.mem_cons_of_mem _ h)), mul_assoc]
        exact congrArg Subtype.val hc
      have hstep' := hstep z
      conv_lhs =>
        arg 1
        rw [List.map_cons, hcomm_H]
      simp only [List.map_cons, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      exact hstep'
  unfold swapRegOfFanout
  simp only [hk, ↓reduceIte, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
    LayeredCircuit.eval_ofLayer]
  have hmid_fold (φ : Qubits m) :
      fanA.eval (fanB.eval (Circuit.eval (List.map CliffordTGate.toPlacedGate
        (List.map (fun i ↦ CliffordTGate.tdg (W.regA i)) (List.finRange k) ++
          List.map (fun i ↦ CliffordTGate.tdg (W.regB i)) (List.finRange k)))
        (fanA.eval (Circuit.eval (List.map CliffordTGate.toPlacedGate
          (List.map (fun i ↦ CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
            (List.finRange k)))
          (Circuit.eval (List.map CliffordTGate.toPlacedGate
            (List.map (fun i ↦ CliffordTGate.t (W.regB i)) (List.finRange k)))
            (fanB.eval (Circuit.eval (List.map CliffordTGate.toPlacedGate
              (List.map (fun i ↦ CliffordTGate.tdg (W.regB i)) (List.finRange k)))
              (Circuit.eval (List.map CliffordTGate.toPlacedGate
                (List.map (fun i ↦ CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
                  (List.finRange k)))
                (Circuit.eval (List.map CliffordTGate.toPlacedGate
                  (tPowTGate W.ctrl k ++
                    List.map (fun i ↦ CliffordTGate.t (W.regA i)) (List.finRange k) ++
                    List.map (fun i ↦ CliffordTGate.t (W.regB i)) (List.finRange k)))
                  (Circuit.eval (List.map CliffordTGate.toPlacedGate (tPowCliffordGate W.ctrl k))
                    φ)))))))))) = midCirc.eval φ := by
    simp [midCirc, LayeredCircuit.eval_ofLayer]
  rw [hmid_fold]
  rw [eval_parallel_cnot_layer W.regB W.regA W.injA (fun i j ↦ (W.disjAB j i).symm)]
  have hmid_list : ∀ z, midCirc.eval (ket z) = (1 *
      ((List.finRange k).map fun i ↦
        if z W.ctrl && z (W.regA i) && z (W.regB i) then (-1 : ℂ) else 1).prod) • ket z := by
    intro z
    rw [hmid z, one_mul]
    congr 1
  have hmap_h : List.map CliffordTGate.toPlacedGate
      (List.map (fun i ↦ CliffordTGate.h (W.regB i)) (List.finRange k)) =
      (List.finRange k).map fun i ↦ (CliffordTGate.h (W.regB i)).toPlacedGate := by
    rw [List.map_map]; rfl
  rw [hmap_h, hH_conj (List.finRange k) (List.nodup_finRange k) midCirc.eval (fun _ ↦ 1)
    hmid_list (fun _ _ _ ↦ rfl), one_smul]
  rw [eval_parallel_cnot_layer W.regB W.regA W.injA (fun i j ↦ (W.disjAB j i).symm)]
  congr 1; funext q
  by_cases hqA : ∃ i : Fin k, W.regA i = q
  · obtain ⟨i, rfl⟩ := hqA
    have hA1 : ∃ j : Fin k, W.regA j = W.regA i := ⟨i, rfl⟩
    have hcA1 : hA1.choose = i := W.injA hA1.choose_spec
    have hnB1 : ¬∃ j ∈ List.finRange k, W.regB j = W.regA i :=
      fun ⟨j, _, hj⟩ ↦ W.disjAB i j hj.symm
    have hB2 : ∃ j ∈ List.finRange k, W.regB j = W.regB i := ⟨i, List.mem_finRange i, rfl⟩
    have hcB2 : hB2.choose = i := W.injB hB2.choose_spec.2
    have hnAc : ¬∃ j : Fin k, W.regA j = W.ctrl := fun ⟨j, hj⟩ ↦ W.ctrlA j hj.symm
    have hnA_B : ¬∃ j : Fin k, W.regA j = W.regB i := fun ⟨j, hj⟩ ↦ W.disjAB j i hj
    simp only [swapRegsMap, hA1, hnB1, hB2, hnAc, hnA_B, hcA1, hcB2, ↓reduceDIte]
    cases x W.ctrl <;> cases x (W.regA i) <;> cases x (W.regB i) <;> rfl
  · by_cases hqB : ∃ i : Fin k, W.regB i = q
    · obtain ⟨i, rfl⟩ := hqB
      have hB1 : ∃ j ∈ List.finRange k, W.regB j = W.regB i := ⟨i, List.mem_finRange i, rfl⟩
      have hcB1 : hB1.choose = i := W.injB hB1.choose_spec.2
      have hB2 : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
      have hcB2 : hB2.choose = i := W.injB hB2.choose_spec
      have hA_i : ∃ j : Fin k, W.regA j = W.regA i := ⟨i, rfl⟩
      have hcA_i : hA_i.choose = i := W.injA hA_i.choose_spec
      have hnAc : ¬∃ j : Fin k, W.regA j = W.ctrl := fun ⟨j, hj⟩ ↦ W.ctrlA j hj.symm
      simp only [swapRegsMap, hqA, hB1, hB2, hA_i, hnAc, hcB1, hcB2, hcA_i, ↓reduceDIte]
      cases x W.ctrl <;> cases x (W.regA i) <;> cases x (W.regB i) <;> rfl
    · simp [swapRegsMap, hqA, hqB]

/-- Exact linear-depth `Swap_k` (`main.tex:540-553`, Table 4 row 1): T-count `≤ 7k`, T-depth `≤ 4`,
depth `≤ 4k + 11`, `0` ancillas. -/
def swapRegLinear {m k : ℕ} (W : SwapRegWires m k) : LayeredCircuit m :=
  swapRegOfFanout W
    (cnotFanoutLinear W.ctrl (List.ofFn W.regA) W.ctrl_not_mem_regA)
    (cnotFanoutLinear W.ctrl (List.ofFn W.regB) W.ctrl_not_mem_regB)

/-- Exact ancilla-free logarithmic-depth `Swap_k` (`main.tex:555-579`, Table 4 row 2): T-count
`≤ 7k`, T-depth `≤ 4`, depth `≤ 4 D[CNOT_k] + 11`, `0` ancillas, zero phase error. -/
def swapRegLog {m k : ℕ} (W : SwapRegWires m k) : LayeredCircuit m :=
  swapRegOfFanout W
    (cnotFanoutOpt W.ctrl (List.ofFn W.regA) W.regA_list_nodup W.ctrl_not_mem_regA)
    (cnotFanoutOpt W.ctrl (List.ofFn W.regB) W.regB_list_nodup W.ctrl_not_mem_regB)

theorem swapRegLinear_tCount_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegLinear W).tCount ≤ 7 * k :=
  swapRegOfFanout_tCount_le W _ _ (cnotFanoutLinear_tCount ..) (cnotFanoutLinear_tCount ..)

theorem swapRegLinear_tDepth_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegLinear W).tDepth ≤ 4 :=
  swapRegOfFanout_tDepth_le W _ _ (cnotFanoutLinear_tDepth ..) (cnotFanoutLinear_tDepth ..)

theorem swapRegLinear_depth_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegLinear W).depth ≤ 4 * k + 11 := by
  unfold swapRegLinear
  have h := swapRegOfFanout_depth_le W
    (cnotFanoutLinear W.ctrl (List.ofFn W.regA) W.ctrl_not_mem_regA)
    (cnotFanoutLinear W.ctrl (List.ofFn W.regB) W.ctrl_not_mem_regB)
  rw [cnotFanoutLinear_depth, cnotFanoutLinear_depth, List.length_ofFn, List.length_ofFn] at h
  omega

theorem swapRegLinear_eval_ket {m k : ℕ} (W : SwapRegWires m k) (x : Fin m → Bool) :
    (swapRegLinear W).eval (ket x) = ket (swapRegsMap W.ctrl W.regA W.regB x) :=
  swapRegOfFanout_eval_ket W _ _
    (cnotFanoutLinear_eval_ket W.ctrl _ W.regA_list_nodup W.ctrl_not_mem_regA)
    (cnotFanoutLinear_eval_ket W.ctrl _ W.regB_list_nodup W.ctrl_not_mem_regB) x

theorem swapRegLog_tCount_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegLog W).tCount ≤ 7 * k :=
  swapRegOfFanout_tCount_le W _ _ (cnotFanoutOpt_tCount ..) (cnotFanoutOpt_tCount ..)

theorem swapRegLog_tDepth_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegLog W).tDepth ≤ 4 :=
  swapRegOfFanout_tDepth_le W _ _ (cnotFanoutOpt_tDepth ..) (cnotFanoutOpt_tDepth ..)

theorem swapRegLog_depth_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegLog W).depth ≤ 4 * cnotOptDepth k + 11 := by
  unfold swapRegLog
  have h := swapRegOfFanout_depth_le W
    (cnotFanoutOpt W.ctrl (List.ofFn W.regA) W.regA_list_nodup W.ctrl_not_mem_regA)
    (cnotFanoutOpt W.ctrl (List.ofFn W.regB) W.regB_list_nodup W.ctrl_not_mem_regB)
  have hA := cnotFanoutOpt_depth_le W.ctrl (List.ofFn W.regA) W.regA_list_nodup W.ctrl_not_mem_regA
  have hB := cnotFanoutOpt_depth_le W.ctrl (List.ofFn W.regB) W.regB_list_nodup W.ctrl_not_mem_regB
  rw [List.length_ofFn] at hA hB
  omega

theorem swapRegLog_wireSet {m k : ℕ} (W : SwapRegWires m k) {q : Fin m}
    (hq : q ∈ (swapRegLog W).wireSet) :
    q = W.ctrl ∨ (∃ i, W.regA i = q) ∨ (∃ i, W.regB i = q) :=
  swapRegOfFanout_wireSet W _ _
    (fun r hr ↦ by
      rcases cnotFanoutOpt_wireSet W.ctrl _ W.regA_list_nodup W.ctrl_not_mem_regA hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_ofFn.mp h2))
    (fun r hr ↦ by
      rcases cnotFanoutOpt_wireSet W.ctrl _ W.regB_list_nodup W.ctrl_not_mem_regB hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_ofFn.mp h2)) hq

theorem swapRegLog_eval_ket {m k : ℕ} (W : SwapRegWires m k) (x : Fin m → Bool) :
    (swapRegLog W).eval (ket x) = ket (swapRegsMap W.ctrl W.regA W.regB x) :=
  swapRegOfFanout_eval_ket W _ _
    (cnotFanoutOpt_eval_ket W.ctrl _ W.regA_list_nodup W.ctrl_not_mem_regA)
    (cnotFanoutOpt_eval_ket W.ctrl _ W.regB_list_nodup W.ctrl_not_mem_regB) x


end Papers.arxiv_1812_00954

end

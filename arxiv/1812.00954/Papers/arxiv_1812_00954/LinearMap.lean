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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C (Helper): `0`-T Dirty-Ancilla Parallel Linear-Map Gadgets

This module provides the `0`-T dirty-ancilla parallel linear-map CNOT gadgets (`main.tex:639-641`)
supporting Repaired Theorem 2 of Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`):
`natToBits`, `parityFaninTree`, `parallelFanoutU`, `parallelParityV`, `halfLinCircuit`, and
`halfDirectCircuit`.

## Main definitions

* `natToBits`: `n`-bit binary representation inverse to `bitsToNat`.
* `parityFaninTree`, `parallelFanoutU`, `parallelParityV`: `0`-T logarithmic-depth fanout/parity.
* `halfLinCircuit`, `halfDirectCircuit`: `0`-T dirty-ancilla linear-map half-steps.

## Main results

* `halfLinCircuit_eval_ket`, `halfLinCircuit_depth_le`, `halfLinCircuit_tCount`.
* `halfDirectCircuit_eval_ket`, `halfDirectCircuit_depth_le`, `halfDirectCircuit_tCount`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-! ### Binary encoding helper `natToBits` -/

/-- `n`-bit little-endian binary encoding of `v : ℕ`. -/
def natToBits (n v : ℕ) : Fin n → Bool :=
  fun j ↦ decide ((v / 2 ^ j.1) % 2 = 1)

theorem bitsToNat_natToBits (n v : ℕ) (hv : v < 2 ^ n) :
    bitsToNat (natToBits n v) = v := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this; simp [bitsToNat_eq_sum]
  | succ n ih =>
    rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
    have hlow : (if natToBits (n + 1) v 0 then 2 ^ (0 : Fin (n + 1)).1 else 0) = v % 2 := by
      simp only [natToBits, Fin.val_zero, pow_zero, Nat.div_one]
      have hlt : v % 2 < 2 := Nat.mod_lt v (by norm_num)
      by_cases h : v % 2 = 1 <;> simp [h]; omega
    have hhi : (∑ j : Fin n, if natToBits (n + 1) v j.succ then 2 ^ (j.succ : ℕ) else 0) =
        2 * bitsToNat (natToBits n (v / 2)) := by
      rw [bitsToNat_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiv : v / 2 ^ (j.1 + 1) = (v / 2) / 2 ^ j.1 := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hbit : natToBits (n + 1) v j.succ = natToBits n (v / 2) j := by
        simp [natToBits, hdiv]
      rw [hbit]; simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
    have hv2 : v / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    rw [hlow, hhi, ih (v / 2) hv2]
    omega

theorem natToBits_bitsToNat {n : ℕ} (bits : Fin n → Bool) :
    natToBits n (bitsToNat bits) = bits := by
  induction n with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    have hval : bitsToNat bits =
        (if bits 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin n ↦ bits j.succ) := by
      rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
      have h0 : (if bits 0 then 2 ^ (0 : Fin (n + 1)).1 else 0) = (if bits 0 then 1 else 0) := by
        simp
      rw [h0]; congr 1
      rw [bitsToNat_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
    funext j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [natToBits, Fin.val_zero, pow_zero, Nat.div_one, hval]
      cases bits 0 <;> simp
    · have hdiv : bitsToNat bits / 2 = bitsToNat (fun j : Fin n ↦ bits j.succ) := by
        rw [hval]; cases bits 0 <;> simp; omega
      have hdivj : bitsToNat bits / 2 ^ (j'.1 + 1) =
          (bitsToNat (fun j : Fin n ↦ bits j.succ)) / 2 ^ j'.1 := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      have hrec := congrFun (ih (fun j : Fin n ↦ bits j.succ)) j'
      simpa [natToBits, hdivj] using hrec

/-! ### Parallel `0`-T dirty-ancilla linear-map gadgets -/

/-- `0`-T logarithmic-depth parity-into-target gadget using `cnotFanoutTree`, with explicit
`wireSet` containment for parallelization. -/
def parityFaninTree {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) : LayeredCircuit m :=
  let hLayer : LayeredCircuit m :=
    LayeredCircuit.ofLayer ((tgt :: srcs).map CliffordTGate.h) (by
      rw [List.pairwise_map]
      refine (List.nodup_cons.mpr ⟨htgt, hnd⟩).imp_of_mem fun {a b} _ _ hab ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hq1 hq2
      exact hab (hq1.symm.trans hq2))
  LayeredCircuit.appendList [hLayer, cnotFanoutTree tgt srcs hnd htgt, hLayer]

theorem parityFaninTree_tCount {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) :
    (parityFaninTree tgt srcs hnd htgt).tCount = 0 := by
  have h0 : (((tgt :: srcs).map CliffordTGate.h).filter CliffordTGate.isT).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; simp
  simp only [parityFaninTree, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, cnotFanoutTree_tCount, LayeredCircuit.tCount_ofLayer]
  rw [show (CliffordTGate.h tgt :: srcs.map CliffordTGate.h) =
      (tgt :: srcs).map CliffordTGate.h from rfl, h0]
  simp

theorem parityFaninTree_depth_le {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) :
    (parityFaninTree tgt srcs hnd htgt).depth ≤ 2 * Nat.clog 2 srcs.length + 3 := by
  simp only [parityFaninTree, LayeredCircuit.depth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.depth_ofLayer]
  have hf := cnotFanoutTree_depth_le tgt srcs hnd htgt
  split_ifs at hf <;> omega

theorem parityFaninTree_wireSet {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) {q : Fin m}
    (hq : q ∈ (parityFaninTree tgt srcs hnd htgt).wireSet) : q = tgt ∨ q ∈ srcs := by
  simp only [parityFaninTree, LayeredCircuit.mem_wireSet_appendList, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with ⟨_, rfl | rfl | rfl, hmem⟩
  · rw [LayeredCircuit.mem_wireSet_ofLayer] at hmem
    obtain ⟨g, hg, hqg⟩ := hmem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hqg
    subst hqg; exact List.mem_cons.mp hw
  · exact cnotFanoutTree_wireSet tgt srcs hnd htgt hmem
  · rw [LayeredCircuit.mem_wireSet_ofLayer] at hmem
    obtain ⟨g, hg, hqg⟩ := hmem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simp only [CliffordTGate.wireSet_h, Finset.mem_singleton] at hqg
    subst hqg; exact List.mem_cons.mp hw

theorem parityFaninTree_eval_ket {m : ℕ} (tgt : Fin m) (srcs : List (Fin m))
    (hnd : srcs.Nodup) (htgt : tgt ∉ srcs) (x : Fin m → Bool) :
    (parityFaninTree tgt srcs hnd htgt).eval (ket x) =
      ket (Function.update x tgt (srcs.foldl (fun acc s ↦ acc ^^ x s) (x tgt))) := by
  have heq_fan : ∀ ψ : Qubits m,
      (cnotFanoutTree tgt srcs hnd htgt).eval ψ = (cnotFanoutOpt tgt srcs hnd htgt).eval ψ := by
    intro ψ
    have hexp : ψ = ∑ z : Fin m → Bool, ψ.ofLp z • ket z := by ext y; simp [ket_apply]
    rw [hexp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, map_smul, cnotFanoutTree_eval_ket, cnotFanoutOpt_eval_ket]
  have hsame : (parityFaninTree tgt srcs hnd htgt).eval (ket x) =
      (parityFaninCircuit tgt srcs hnd htgt).eval (ket x) :=
    parityFaninCircuit_eval_eq_of_fanout tgt srcs hnd htgt _ heq_fan (ket x)
  rw [hsame, parityFaninCircuit_eval_ket]

/-- Parallel fanout of `M` wires `u j` into `p` dirty copy banks `uCopy s j` (`0` T, depth
`≤ 2 ⌈log₂ p⌉ + 1`). -/
def parallelFanoutU {m M p : ℕ} (u : Fin M → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU : Function.Injective u)
    (injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂)
    (disjUUCopy : ∀ j s j', u j ≠ uCopy s j') : LayeredCircuit m :=
  LayeredCircuit.parallelList
    ((List.finRange M).map fun j ↦
      cnotFanoutTree (u j) ((List.finRange p).map fun s ↦ uCopy s j)
        ((List.nodup_finRange p).map fun s₁ s₂ h ↦ (injUCopy s₁ j s₂ j h).1)
        (fun h ↦ by obtain ⟨s, _, hs⟩ := List.mem_map.mp h; exact disjUUCopy j s j hs.symm))
    (by
      rw [List.pairwise_map]
      refine (List.nodup_finRange M).imp_of_mem fun {j₁ j₂} _ _ hj ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      rcases cnotFanoutTree_wireSet _ _ _ _ hq1 with rfl | h1 <;>
        rcases cnotFanoutTree_wireSet _ _ _ _ hq2 with h2 | h2
      · exact hj (injU h2)
      · obtain ⟨s, _, hs⟩ := List.mem_map.mp h2; exact disjUUCopy j₁ s j₂ hs.symm
      · obtain ⟨s, _, hs⟩ := List.mem_map.mp h1; exact disjUUCopy j₂ s j₁ (h2.symm.trans hs.symm)
      · obtain ⟨s₁, _, hs₁⟩ := List.mem_map.mp h1
        obtain ⟨s₂, _, hs₂⟩ := List.mem_map.mp h2
        exact hj (injUCopy s₁ j₁ s₂ j₂ (hs₁.trans hs₂.symm)).2)

theorem parallelFanoutU_tCount {m M p : ℕ} (u : Fin M → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU injUCopy disjUUCopy) :
    (parallelFanoutU u uCopy injU injUCopy disjUUCopy).tCount = 0 := by
  simp only [parallelFanoutU, LayeredCircuit.tCount_parallelList, List.map_map, Function.comp_def,
    cnotFanoutTree_tCount]
  simp

theorem parallelFanoutU_depth_le {m M p : ℕ} (u : Fin M → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU injUCopy disjUUCopy) :
    (parallelFanoutU u uCopy injU injUCopy disjUUCopy).depth ≤ 2 * Nat.clog 2 p + 1 := by
  refine LayeredCircuit.depth_parallelList _ _ _ fun C hC ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
  have hd := cnotFanoutTree_depth_le (u j) ((List.finRange p).map fun s ↦ uCopy s j)
    ((List.nodup_finRange p).map fun s₁ s₂ h ↦ (injUCopy s₁ j s₂ j h).1)
    (fun h ↦ by obtain ⟨s, _, hs⟩ := List.mem_map.mp h; exact disjUUCopy j s j hs.symm)
  simp only [List.length_map, List.length_finRange] at hd
  split_ifs at hd <;> omega

theorem parallelFanoutU_eval_ket {m M p : ℕ} (u : Fin M → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU : Function.Injective u)
    (injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂)
    (disjUUCopy : ∀ j s j', u j ≠ uCopy s j') (x : Fin m → Bool) :
    (parallelFanoutU u uCopy injU injUCopy disjUUCopy).eval (ket x) =
      ket (fun w ↦ if h : ∃ (s : Fin p) (j : Fin M), uCopy s j = w then
        x w ^^ x (u h.choose_spec.choose) else x w) := by
  rw [parallelFanoutU, LayeredCircuit.eval_parallelList]
  have hfold : ∀ (js : List (Fin M)), js.Nodup → ∀ y : Fin m → Bool,
      (js.map fun j ↦ cnotFanoutTree (u j) ((List.finRange p).map fun s ↦ uCopy s j)
        ((List.nodup_finRange p).map fun s₁ s₂ h ↦ (injUCopy s₁ j s₂ j h).1)
        (fun h ↦ by obtain ⟨s, _, hs⟩ := List.mem_map.mp h; exact disjUUCopy j s j hs.symm)).foldl
        (fun φ C ↦ C.eval φ) (ket y) =
      ket (fun w ↦ if h : ∃ (s : Fin p) (j : Fin M), j ∈ js ∧ uCopy s j = w then
        y w ^^ y (u h.choose_spec.choose) else y w) := by
    intro js hnd y
    induction js generalizing y with
    | nil => simp
    | cons j js ih =>
      obtain ⟨hj_not, hjs_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldl_cons, cnotFanoutTree_eval_ket]
      rw [ih hjs_nd]
      congr 1; funext w
      by_cases hjs_ex : ∃ (s : Fin p) (j' : Fin M), j' ∈ js ∧ uCopy s j' = w
      · obtain ⟨s, j', hj', rfl⟩ := hjs_ex
        have h1 : ∃ (s' : Fin p) (j'' : Fin M), j'' ∈ js ∧ uCopy s' j'' = uCopy s j' :=
          ⟨s, j', hj', rfl⟩
        have h2 : ∃ (s' : Fin p) (j'' : Fin M), j'' ∈ j :: js ∧ uCopy s' j'' = uCopy s j' :=
          ⟨s, j', List.mem_cons_of_mem _ hj', rfl⟩
        have hc1 : h1.choose_spec.choose = j' := (injUCopy _ _ _ _ h1.choose_spec.choose_spec.2).2
        have hc2 : h2.choose_spec.choose = j' := (injUCopy _ _ _ _ h2.choose_spec.choose_spec.2).2
        have hnmem1 : uCopy s j' ∉ (List.finRange p).map fun s' ↦ uCopy s' j := by
          intro hm; obtain ⟨s', _, hs'⟩ := List.mem_map.mp hm
          exact hj_not ((injUCopy _ _ _ _ hs').2 ▸ hj')
        have hnmem2 : u j' ∉ (List.finRange p).map fun s' ↦ uCopy s' j := by
          intro hm; obtain ⟨s', _, hs'⟩ := List.mem_map.mp hm
          exact disjUUCopy j' s' j hs'.symm
        simp only [h1, h2, ↓reduceDIte, hc1, hc2, fanoutMap_apply, hnmem1, hnmem2, ↓reduceIte]
      · by_cases hj_ex : ∃ s : Fin p, uCopy s j = w
        · obtain ⟨s, rfl⟩ := hj_ex
          have h2 : ∃ (s' : Fin p) (j'' : Fin M), j'' ∈ j :: js ∧ uCopy s' j'' = uCopy s j :=
            ⟨s, j, List.mem_cons_self .., rfl⟩
          have hc2 : h2.choose_spec.choose = j := (injUCopy _ _ _ _ h2.choose_spec.choose_spec.2).2
          have hmem : uCopy s j ∈ (List.finRange p).map fun s' ↦ uCopy s' j :=
            List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
          simp only [hjs_ex, h2, ↓reduceDIte, hc2, fanoutMap_apply, hmem, ↓reduceIte]
        · have hn2 : ¬∃ (s' : Fin p) (j'' : Fin M), j'' ∈ j :: js ∧ uCopy s' j'' = w := by
            rintro ⟨s', j'', hj'', rfl⟩
            rcases List.mem_cons.mp hj'' with rfl | hm
            · exact hj_ex ⟨s', rfl⟩
            · exact hjs_ex ⟨s', j'', hm, rfl⟩
          have hnmem : w ∉ (List.finRange p).map fun s' ↦ uCopy s' j := by
            intro hm; obtain ⟨s', _, hs'⟩ := List.mem_map.mp hm; exact hj_ex ⟨s', hs'⟩
          simp only [hjs_ex, hn2, ↓reduceDIte, fanoutMap_apply, hnmem, ↓reduceIte]
  rw [hfold (List.finRange M) (List.nodup_finRange M) x]
  congr 1; funext w
  by_cases hw : ∃ (s : Fin p) (j : Fin M), uCopy s j = w
  · obtain ⟨s, j, rfl⟩ := hw
    have h1 : ∃ (s' : Fin p) (j' : Fin M), j' ∈ List.finRange M ∧ uCopy s' j' = uCopy s j :=
      ⟨s, j, List.mem_finRange j, rfl⟩
    have h2 : ∃ (s' : Fin p) (j' : Fin M), uCopy s' j' = uCopy s j := ⟨s, j, rfl⟩
    have hc1 : h1.choose_spec.choose = j := (injUCopy _ _ _ _ h1.choose_spec.choose_spec.2).2
    have hc2 : h2.choose_spec.choose = j := (injUCopy _ _ _ _ h2.choose_spec.choose_spec).2
    simp only [h1, h2, ↓reduceDIte, hc1, hc2]
  · have hn1 : ¬∃ (s' : Fin p) (j' : Fin M), j' ∈ List.finRange M ∧ uCopy s' j' = w :=
      fun ⟨s', j', _, h⟩ ↦ hw ⟨s', j', h⟩
    simp only [hn1, hw, ↓reduceDIte]

/-- Parallel parity fanin from `q` accumulator banks `vAcc t i` into `v i` (`0` T, depth
`≤ 2 ⌈log₂ q⌉ + 3`). -/
def parallelParityV {m B q : ℕ} (v : Fin B → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injV : Function.Injective v)
    (injVAcc : ∀ t₁ i₁ t₂ i₂, vAcc t₁ i₁ = vAcc t₂ i₂ → t₁ = t₂ ∧ i₁ = i₂)
    (disjVVAcc : ∀ i t i', v i ≠ vAcc t i') : LayeredCircuit m :=
  LayeredCircuit.parallelList
    ((List.finRange B).map fun i ↦
      parityFaninTree (v i) ((List.finRange q).map fun t ↦ vAcc t i)
        ((List.nodup_finRange q).map fun t₁ t₂ h ↦ (injVAcc t₁ i t₂ i h).1)
        (fun h ↦ by obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact disjVVAcc i t i ht.symm))
    (by
      rw [List.pairwise_map]
      refine (List.nodup_finRange B).imp_of_mem fun {i₁ i₂} _ _ hi ↦ ?_
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases parityFaninTree_wireSet _ _ _ _ hw1 with rfl | h1 <;>
        rcases parityFaninTree_wireSet _ _ _ _ hw2 with h2 | h2
      · exact hi (injV h2)
      · obtain ⟨t, _, ht⟩ := List.mem_map.mp h2; exact disjVVAcc i₁ t i₂ ht.symm
      · obtain ⟨t, _, ht⟩ := List.mem_map.mp h1; exact disjVVAcc i₂ t i₁ (h2.symm.trans ht.symm)
      · obtain ⟨t₁, _, ht₁⟩ := List.mem_map.mp h1
        obtain ⟨t₂, _, ht₂⟩ := List.mem_map.mp h2
        exact hi (injVAcc t₁ i₁ t₂ i₂ (ht₁.trans ht₂.symm)).2)

theorem parallelParityV_tCount {m B q : ℕ} (v : Fin B → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injV injVAcc disjVVAcc) :
    (parallelParityV v vAcc injV injVAcc disjVVAcc).tCount = 0 := by
  simp only [parallelParityV, LayeredCircuit.tCount_parallelList, List.map_map, Function.comp_def,
    parityFaninTree_tCount]
  simp

theorem parallelParityV_depth_le {m B q : ℕ} (v : Fin B → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injV injVAcc disjVVAcc) :
    (parallelParityV v vAcc injV injVAcc disjVVAcc).depth ≤ 2 * Nat.clog 2 q + 3 := by
  refine LayeredCircuit.depth_parallelList _ _ _ fun C hC ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
  have hd := parityFaninTree_depth_le (v i) ((List.finRange q).map fun t ↦ vAcc t i)
    ((List.nodup_finRange q).map fun t₁ t₂ h ↦ (injVAcc t₁ i t₂ i h).1)
    (fun h ↦ by obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact disjVVAcc i t i ht.symm)
  simpa only [List.length_map, List.length_finRange] using hd

theorem parallelParityV_eval_ket {m B q : ℕ} (v : Fin B → Fin m) (vAcc : Fin q → Fin B → Fin m)
    (injV : Function.Injective v)
    (injVAcc : ∀ t₁ i₁ t₂ i₂, vAcc t₁ i₁ = vAcc t₂ i₂ → t₁ = t₂ ∧ i₁ = i₂)
    (disjVVAcc : ∀ i t i', v i ≠ vAcc t i') (x : Fin m → Bool) :
    (parallelParityV v vAcc injV injVAcc disjVVAcc).eval (ket x) =
      ket (fun w ↦ if h : ∃ i : Fin B, v i = w then
        x w ^^ xorFin (fun t : Fin q ↦ x (vAcc t h.choose)) else x w) := by
  rw [parallelParityV, LayeredCircuit.eval_parallelList]
  have hfold : ∀ (is : List (Fin B)), is.Nodup → ∀ y : Fin m → Bool,
      (is.map fun i ↦ parityFaninTree (v i) ((List.finRange q).map fun t ↦ vAcc t i)
        ((List.nodup_finRange q).map fun t₁ t₂ h ↦ (injVAcc t₁ i t₂ i h).1)
        (fun h ↦ by obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact disjVVAcc i t i ht.symm)).foldl
        (fun φ C ↦ C.eval φ) (ket y) =
      ket (fun w ↦ if h : ∃ i ∈ is, v i = w then
        y w ^^ xorFin (fun t : Fin q ↦ y (vAcc t h.choose)) else y w) := by
    intro is hnd y
    induction is generalizing y with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldl_cons, parityFaninTree_eval_ket]
      rw [ih his_nd]
      congr 1; funext w
      have hfold_map : ((List.finRange q).map fun t ↦ vAcc t i).foldl
          (fun acc s ↦ acc ^^ y s) (y (v i)) =
          (y (v i) ^^ xorFin (fun t : Fin q ↦ y (vAcc t i))) := by
        rw [List.foldl_map, foldl_xor_init]; rfl
      by_cases his_ex : ∃ j ∈ is, v j = w
      · obtain ⟨j, hj, rfl⟩ := his_ex
        have hne : v j ≠ v i := fun h ↦ hi_not (injV h ▸ hj)
        have h1 : ∃ l ∈ is, v l = v j := ⟨j, hj, rfl⟩
        have h2 : ∃ l ∈ i :: is, v l = v j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
        have hc1 : h1.choose = j := injV h1.choose_spec.2
        have hc2 : h2.choose = j := injV h2.choose_spec.2
        simp only [h1, h2, ↓reduceDIte, hc1, hc2, Function.update_of_ne hne]
        congr 1; simp only [xorFin_eq_foldl]; congr 1; funext acc t
        rw [Function.update_of_ne (disjVVAcc i t j).symm]
      · by_cases hwi : w = v i
        · subst hwi
          have h2 : ∃ l ∈ i :: is, v l = v i := ⟨i, List.mem_cons_self .., rfl⟩
          have hc2 : h2.choose = i := injV h2.choose_spec.2
          simp only [his_ex, h2, ↓reduceDIte, hc2, Function.update_self, hfold_map]
        · have hn2 : ¬∃ l ∈ i :: is, v l = w := by
            rintro ⟨l, hl, rfl⟩; rcases List.mem_cons.mp hl with rfl | hm
            · exact hwi rfl
            · exact his_ex ⟨l, hm, rfl⟩
          simp only [his_ex, hn2, ↓reduceDIte, Function.update_of_ne hwi]
  rw [hfold (List.finRange B) (List.nodup_finRange B) x]
  congr 1; funext w
  by_cases hw : ∃ i : Fin B, v i = w
  · obtain ⟨i, rfl⟩ := hw
    have h1 : ∃ j ∈ List.finRange B, v j = v i := ⟨i, List.mem_finRange i, rfl⟩
    have h2 : ∃ j : Fin B, v j = v i := ⟨i, rfl⟩
    simp only [h1, h2, ↓reduceDIte, injV h1.choose_spec.2, injV h2.choose_spec]
  · have hn1 : ¬∃ j ∈ List.finRange B, v j = w := fun ⟨j, _, hj⟩ ↦ hw ⟨j, hj⟩
    simp only [hn1, hw, ↓reduceDIte]

/-- Key XOR partitioning identity: summing over column blocks `t : Fin q` of size `mBlk = ⌈M/q⌉`
recovers the full `xorFin` over `Fin M`. -/
private theorem xorFin_partition {M q : ℕ} (hq : 1 ≤ q) (g : Fin M → Bool) :
    let mBlk := (M + q - 1) / q
    xorFin (fun t : Fin q ↦ xorFin (fun j : Fin M ↦ if j.1 / mBlk = t.1 then g j else false)) =
      xorFin g := by
  intro mBlk
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [xorFin_eq_foldl, List.finRange_zero, List.foldl_nil]
    have : ∀ l : List (Fin q), l.foldl (fun acc _ ↦ acc ^^ false) false = false := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.foldl_cons, Bool.false_xor, ih]
    exact this _
  · have hmpos : 0 < mBlk := by
      simp only [mBlk]; rw [Nat.div_pos_iff]; exact ⟨by omega, by omega⟩
    have hmul : M ≤ q * mBlk := by
      simp only [mBlk]
      have := Nat.div_add_mod (M + q - 1) q
      have := Nat.mod_lt (M + q - 1) (by omega : 0 < q)
      omega
    have hswap : ∀ (ls : List (Fin q)) (js : List (Fin M)),
        ls.foldl (fun acc t ↦ acc ^^ js.foldl (fun a j ↦
          a ^^ if j.1 / mBlk = t.1 then g j else false) false) false =
        js.foldl (fun acc j ↦ acc ^^ ls.foldl (fun a t ↦
          a ^^ if j.1 / mBlk = t.1 then g j else false) false) false := by
      intro ls js
      induction ls with
      | nil =>
        simp only [List.foldl_nil]
        have : ∀ l : List (Fin M), l.foldl (fun acc _ ↦ acc ^^ false) false = false := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ih => simp only [List.foldl_cons, Bool.false_xor, ih]
        exact (this js).symm
      | cons t ts ih =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init ts _ _, ih]
        have hstep : ∀ l : List (Fin M),
            (l.foldl (fun a j ↦ a ^^ if j.1 / mBlk = t.1 then g j else false) false ^^
             l.foldl (fun acc j ↦ acc ^^ ts.foldl (fun a t' ↦
               a ^^ if j.1 / mBlk = t'.1 then g j else false) false) false) =
            l.foldl (fun acc j ↦ acc ^^ ts.foldl (fun a t' ↦
              a ^^ if j.1 / mBlk = t'.1 then g j else false)
              (if j.1 / mBlk = t.1 then g j else false)) false := by
          intro l; induction l with
          | nil => rfl
          | cons j js' ihj =>
            simp only [List.foldl_cons, Bool.false_xor]
            rw [foldl_xor_init js' _ (if j.1 / mBlk = t.1 then g j else false),
              foldl_xor_init js' _ (ts.foldl _ false),
              foldl_xor_init js' _ (ts.foldl _ (if j.1 / mBlk = t.1 then g j else false)),
              foldl_xor_init ts _ (if j.1 / mBlk = t.1 then g j else false), ← ihj]
            cases (if j.1 / mBlk = t.1 then g j else false) <;>
              cases ts.foldl (fun a t' ↦ a ^^ if j.1 / mBlk = t'.1 then g j else false) false <;>
              cases js'.foldl (fun a j ↦ a ^^ if j.1 / mBlk = t.1 then g j else false) false <;>
              cases js'.foldl (fun acc j ↦ acc ^^ ts.foldl (fun a t' ↦
                a ^^ if j.1 / mBlk = t'.1 then g j else false) false) false <;> rfl
        exact hstep js
    simp only [xorFin_eq_foldl]
    rw [hswap]
    have hinner : ∀ j : Fin M,
        (List.finRange q).foldl (fun a t ↦ a ^^ if j.1 / mBlk = t.1 then g j else false) false =
          g j := by
      intro j
      have ht_lt : j.1 / mBlk < q :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.2 (by rw [mul_comm]; exact hmul))
      set t₀ : Fin q := ⟨j.1 / mBlk, ht_lt⟩
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem (List.mem_finRange t₀)
      have hnd : (l₁ ++ t₀ :: l₂).Nodup := heq ▸ List.nodup_finRange q
      have hzero : ∀ l : List (Fin q), t₀ ∉ l →
          l.foldl (fun a t ↦ a ^^ if j.1 / mBlk = t.1 then g j else false) false = false := by
        intro l hl; induction l with
        | nil => rfl
        | cons t ts ih =>
          have hne : j.1 / mBlk ≠ t.1 := fun h ↦
            hl (by have : t = t₀ := Fin.ext h.symm; subst this; exact List.mem_cons_self ..)
          simp only [List.foldl_cons, hne, ↓reduceIte, Bool.false_xor]
          exact ih fun h ↦ hl (List.mem_cons_of_mem _ h)
      have ht1 : t₀ ∉ l₁ := fun h ↦
        (List.nodup_append.mp hnd).2.2 t₀ h t₀ (List.mem_cons_self ..) rfl
      have ht2 : t₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      rw [heq, List.foldl_append, foldl_xor_init, hzero l₁ ht1, List.foldl_cons]
      simp only [t₀, ↓reduceIte, Bool.false_xor]
      rw [foldl_xor_init l₂ _ (g j), hzero l₂ ht2, Bool.xor_false]
    congr 1; funext acc j; rw [hinner j]

/-- Two-sided `0`-T dirty-ancilla linear-map half-step (`FanoutU · BlockMat · ParityV · BlockMat ·
FanoutU`): leaves `u`, `uCopy`, and `vAcc` restored identically, and maps
`v i ↦ v i ⊕ (⊕_t vAcc_t i) ⊕ (A (uCopy ⊕ u))_i` (`main.tex:639-641`). -/
def halfLinCircuit {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (W : LinearMapWires m M B p q) (A : Fin B → Fin M → Bool) : LayeredCircuit m :=
  let F := parallelFanoutU W.u W.uCopy W.injU W.injUCopy W.disjUUCopy
  let BM := blockMatCircuit hp hq W.uCopy W.vAcc W.injUCopy W.injVAcc W.disjUCopyVAcc A
  let P := parallelParityV W.v W.vAcc W.injV W.injVAcc W.disjVVAcc
  LayeredCircuit.appendList [F, BM, P, BM, F]

theorem halfLinCircuit_tCount {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (W : LinearMapWires m M B p q) (A : Fin B → Fin M → Bool) :
    (halfLinCircuit hp hq W A).tCount = 0 := by
  simp only [halfLinCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, parallelFanoutU_tCount, blockMatCircuit_tCount,
    parallelParityV_tCount]
  simp

theorem halfLinCircuit_depth_le {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (W : LinearMapWires m M B p q) (A : Fin B → Fin M → Bool) :
    (halfLinCircuit hp hq W A).depth ≤
      4 * Nat.clog 2 p + 2 * max ((B + p - 1) / p) ((M + q - 1) / q) +
        2 * Nat.clog 2 q + 5 := by
  simp only [halfLinCircuit, LayeredCircuit.depth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, blockMatCircuit_depth]
  have hF := parallelFanoutU_depth_le W.u W.uCopy W.injU W.injUCopy W.disjUUCopy
  have hP := parallelParityV_depth_le W.v W.vAcc W.injV W.injVAcc W.disjVVAcc
  omega

/-- Exact action of `halfLinCircuit`: restores `u`, `uCopy`, `vAcc`, and all external wires
identically, and updates `v i` by XORing `dirtyTerm(i) ⊕ (A u)_i` where `dirtyTerm(i)` depends
ONLY on `uCopy` and `vAcc` (NOT on `u`!). -/
theorem halfLinCircuit_eval_ket {m M B p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (W : LinearMapWires m M B p q) (A : Fin B → Fin M → Bool) (x : Fin m → Bool) :
    let bBlk := (B + p - 1) / p
    (halfLinCircuit hp hq W A).eval (ket x) =
      ket (fun w ↦
        if h : ∃ i : Fin B, W.v i = w then
          let i := h.choose
          have hs_lt : i.1 / bBlk < p := by
            have hmul : B ≤ p * bBlk := by
              simp only [bBlk]
              have := Nat.div_add_mod (B + p - 1) p
              have := Nat.mod_lt (B + p - 1) (by omega : 0 < p)
              omega
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by rw [mul_comm]; exact hmul))
          x w ^^ xorFin (fun t : Fin q ↦ x (W.vAcc t i)) ^^
            xorFin (fun j : Fin M ↦ A i j && x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j)) ^^
            xorFin (fun j : Fin M ↦ A i j && x (W.u j))
        else x w) := by
  intro bBlk
  simp only [halfLinCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  rw [parallelFanoutU_eval_ket]
  set x₁ : Fin m → Bool := fun w ↦
    if h : ∃ (s : Fin p) (j : Fin M), W.uCopy s j = w then x w ^^ x (W.u h.choose_spec.choose)
    else x w
  have hx₁_uCopy : ∀ s j, x₁ (W.uCopy s j) = (x (W.uCopy s j) ^^ x (W.u j)) := fun s j ↦ by
    have h : ∃ (s' : Fin p) (j' : Fin M), W.uCopy s' j' = W.uCopy s j := ⟨s, j, rfl⟩
    have hc : h.choose_spec.choose = j := (W.injUCopy _ _ _ _ h.choose_spec.choose_spec).2
    simp [x₁, h, hc]
  have hx₁_vAcc : ∀ t i, x₁ (W.vAcc t i) = x (W.vAcc t i) := fun t i ↦ by
    have hn : ¬∃ (s : Fin p) (j : Fin M), W.uCopy s j = W.vAcc t i :=
      fun ⟨s, j, h⟩ ↦ W.disjUCopyVAcc s j t i h
    simp [x₁, hn]
  have hx₁_v : ∀ i, x₁ (W.v i) = x (W.v i) := fun i ↦ by
    have hn : ¬∃ (s : Fin p) (j : Fin M), W.uCopy s j = W.v i :=
      fun ⟨s, j, h⟩ ↦ W.disjVUCopy i s j h.symm
    simp [x₁, hn]
  have hx₁_u : ∀ j, x₁ (W.u j) = x (W.u j) := fun j ↦ by
    have hn : ¬∃ (s : Fin p) (j' : Fin M), W.uCopy s j' = W.u j :=
      fun ⟨s, j', h⟩ ↦ W.disjUUCopy j s j' h.symm
    simp [x₁, hn]
  rw [blockMatCircuit_eval_ket]
  set x₂ : Fin m → Bool := fun w ↦
    if h : ∃ (t : Fin q) (i : Fin B), W.vAcc t i = w then
      x₁ w ^^ xorFin (fun j : Fin M ↦
        if j.1 / ((M + q - 1) / q) = h.choose.1 then
          A h.choose_spec.choose j && x₁ (W.uCopy ⟨h.choose_spec.choose.1 / bBlk, by
            have hB : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) h.choose_spec.choose.2
            have hmul : B ≤ p * bBlk := by
              simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
              have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le h.choose_spec.choose.2
              (by rw [mul_comm]; exact hmul))⟩ j)
        else false)
    else x₁ w
  rw [parallelParityV_eval_ket]
  set x₃ : Fin m → Bool := fun w ↦
    if h : ∃ i : Fin B, W.v i = w then x₂ w ^^ xorFin (fun t : Fin q ↦ x₂ (W.vAcc t h.choose))
    else x₂ w
  rw [blockMatCircuit_eval_ket]
  -- After second blockMat, every wire off W.v matches x₁!
  have hx₄_eq : (fun w ↦
      if h : ∃ (t : Fin q) (i : Fin B), W.vAcc t i = w then
        x₃ w ^^ xorFin (fun j : Fin M ↦
          if j.1 / ((M + q - 1) / q) = h.choose.1 then
            A h.choose_spec.choose j && x₃ (W.uCopy ⟨h.choose_spec.choose.1 / bBlk, by
              have hB : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) h.choose_spec.choose.2
              have hmul : B ≤ p * bBlk := by
                simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
                have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
              exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le h.choose_spec.choose.2
                (by rw [mul_comm]; exact hmul))⟩ j)
          else false)
      else x₃ w) =
      (fun w ↦ if h : ∃ i : Fin B, W.v i = w then
        x w ^^ xorFin (fun t : Fin q ↦ x₂ (W.vAcc t h.choose)) else x₁ w) := by
    funext w
    by_cases hwv : ∃ i : Fin B, W.v i = w
    · obtain ⟨i, rfl⟩ := hwv
      have hn : ¬∃ (t : Fin q) (i' : Fin B), W.vAcc t i' = W.v i :=
        fun ⟨t, i', h⟩ ↦ W.disjVVAcc i t i' h.symm
      have h1 : ∃ i' : Fin B, W.v i' = W.v i := ⟨i, rfl⟩
      simp only [hn, h1, ↓reduceDIte, x₃, x₂, hx₁_v]
    · by_cases hwva : ∃ (t : Fin q) (i : Fin B), W.vAcc t i = w
      · obtain ⟨t, i, rfl⟩ := hwva
        have h1 : ∃ (t' : Fin q) (i' : Fin B), W.vAcc t' i' = W.vAcc t i := ⟨t, i, rfl⟩
        have ht1 : h1.choose = t := (W.injVAcc _ _ _ _ h1.choose_spec.choose_spec).1
        have hi1 : h1.choose_spec.choose = i := (W.injVAcc _ _ _ _ h1.choose_spec.choose_spec).2
        have hnv : ∀ s j, ¬∃ i' : Fin B, W.v i' = W.uCopy s j :=
          fun s j ⟨i', hi'⟩ ↦ W.disjVUCopy i' s j hi'
        have hnva : ∀ s j, ¬∃ (t' : Fin q) (i' : Fin B), W.vAcc t' i' = W.uCopy s j :=
          fun s j ⟨t', i', h⟩ ↦ W.disjUCopyVAcc s j t' i' h.symm
        have hx₃_uc : ∀ s j, x₃ (W.uCopy s j) = x₁ (W.uCopy s j) := fun s j ↦ by
          simp [x₃, x₂, hnv s j, hnva s j]
        simp only [hwv, h1, ↓reduceDIte, x₃, x₂, hx₃_uc, Bool.xor_assoc, Bool.xor_self,
          Bool.xor_false]
      · simp only [hwv, hwva, ↓reduceDIte, x₃, x₂]
  rw [hx₄_eq, parallelFanoutU_eval_ket]
  congr 1; funext w
  by_cases hwv : ∃ i : Fin B, W.v i = w
  · obtain ⟨i, rfl⟩ := hwv
    have hnu : ¬∃ (s : Fin p) (j : Fin M), W.uCopy s j = W.v i :=
      fun ⟨s, j, h⟩ ↦ W.disjVUCopy i s j h.symm
    have h1 : ∃ i' : Fin B, W.v i' = W.v i := ⟨i, rfl⟩
    have hc : h1.choose = i := W.injV h1.choose_spec
    simp only [hnu, h1, ↓reduceDIte, hc]
    have hB : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hmul : B ≤ p * bBlk := by
      simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
      have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
    have hs_lt : i.1 / bBlk < p :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by rw [mul_comm]; exact hmul))
    have hx₂_va : ∀ t : Fin q, x₂ (W.vAcc t i) =
        (x (W.vAcc t i) ^^ xorFin (fun j : Fin M ↦
          if j.1 / ((M + q - 1) / q) = t.1 then
            A i j && (x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j) ^^ x (W.u j))
          else false)) := fun t ↦ by
      have hex : ∃ (t' : Fin q) (i' : Fin B), W.vAcc t' i' = W.vAcc t i := ⟨t, i, rfl⟩
      have ht' : hex.choose = t := (W.injVAcc _ _ _ _ hex.choose_spec.choose_spec).1
      have hi' : hex.choose_spec.choose = i := (W.injVAcc _ _ _ _ hex.choose_spec.choose_spec).2
      have harg : (fun j : Fin M ↦
          if j.1 / ((M + q - 1) / q) = hex.choose.1 then
            A hex.choose_spec.choose j && x₁ (W.uCopy ⟨hex.choose_spec.choose.1 / bBlk, by
              have hB' : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) hex.choose_spec.choose.2
              have hmul' : B ≤ p * bBlk := by
                simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
                have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
              exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hex.choose_spec.choose.2
                (by rw [mul_comm]; exact hmul'))⟩ j)
          else false) = fun j : Fin M ↦
          if j.1 / ((M + q - 1) / q) = t.1 then
            A i j && (x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j) ^^ x (W.u j))
          else false := by
        funext j
        have hfi : (⟨hex.choose_spec.choose.1 / bBlk, by
            have hB' : 1 ≤ B := Nat.lt_of_le_of_lt (Nat.zero_le _) hex.choose_spec.choose.2
            have hmul' : B ≤ p * bBlk := by
              simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
              have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hex.choose_spec.choose.2
              (by rw [mul_comm]; exact hmul'))⟩ : Fin p) = ⟨i.1 / bBlk, hs_lt⟩ :=
          Fin.ext (by simp [hi'])
        rw [hx₁_uCopy, hfi, hi', ht']
      simp only [x₂, hex, ↓reduceDIte, hx₁_vAcc]
      exact congrArg (x (W.vAcc t i) ^^ xorFin ·) harg
    have hsum_va : xorFin (fun t : Fin q ↦ x₂ (W.vAcc t i)) =
        (xorFin (fun t : Fin q ↦ x (W.vAcc t i)) ^^
          xorFin (fun j : Fin M ↦ A i j && x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j)) ^^
          xorFin (fun j : Fin M ↦ A i j && x (W.u j))) := by
      have h1' : (fun t : Fin q ↦ x₂ (W.vAcc t i)) = fun t : Fin q ↦
          x (W.vAcc t i) ^^ xorFin (fun j : Fin M ↦
            if j.1 / ((M + q - 1) / q) = t.1 then
              A i j && (x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j) ^^ x (W.u j))
            else false) := funext hx₂_va
      rw [h1', xorFin_xor, xorFin_partition hq]
      have hdist : (fun j : Fin M ↦ A i j && (x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j) ^^ x (W.u j))) =
          fun j : Fin M ↦ (A i j && x (W.uCopy ⟨i.1 / bBlk, hs_lt⟩ j)) ^^ (A i j && x (W.u j)) := by
        funext j; cases A i j <;> simp
      rw [hdist, xorFin_xor, Bool.xor_assoc]
    rw [hsum_va, ← Bool.xor_assoc, ← Bool.xor_assoc]
  · simp only [hwv, ↓reduceDIte]
    by_cases hwu : ∃ (s : Fin p) (j : Fin M), W.uCopy s j = w
    · obtain ⟨s, j, rfl⟩ := hwu
      have hnv2 : ¬∃ i : Fin B, W.v i = W.u j := fun ⟨i, hi⟩ ↦ W.disjUV j i hi.symm
      have h1 : ∃ (s' : Fin p) (j' : Fin M), W.uCopy s' j' = W.uCopy s j := ⟨s, j, rfl⟩
      have hc : h1.choose_spec.choose = j := (W.injUCopy _ _ _ _ h1.choose_spec.choose_spec).2
      simp only [h1, ↓reduceDIte, hc, hnv2, hx₁_uCopy, hx₁_u, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
    · simp only [hwu, ↓reduceDIte, x₁]

/-- Direct-output (`q = 1`, zero `vAcc` ancillas) `0`-T dirty-ancilla linear-map half-step
(`FanoutU · BlockMatDirect · FanoutU`), using ONLY `p * M` dirty ancillas. -/
def halfDirectCircuit {m M B p : ℕ} (hp : 1 ≤ p)
    (u : Fin M → Fin m) (v : Fin B → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU : Function.Injective u) (injV : Function.Injective v)
    (injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂)
    (disjUUCopy : ∀ j s j', u j ≠ uCopy s j')
    (disjVUCopy : ∀ i s j, v i ≠ uCopy s j)
    (A : Fin B → Fin M → Bool) : LayeredCircuit m :=
  let F := parallelFanoutU u uCopy injU injUCopy disjUUCopy
  let vAcc1 : Fin 1 → Fin B → Fin m := fun _ i ↦ v i
  let BM := blockMatCircuit hp le_rfl uCopy vAcc1 injUCopy
    (fun t₁ i₁ t₂ i₂ h ↦ ⟨by rw [Fin.eq_zero t₁, Fin.eq_zero t₂], injV h⟩)
    (fun s j _ i ↦ (disjVUCopy i s j).symm) A
  LayeredCircuit.appendList [F, BM, F]

theorem halfDirectCircuit_tCount {m M B p : ℕ} (hp : 1 ≤ p)
    (u : Fin M → Fin m) (v : Fin B → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU injV injUCopy disjUUCopy disjVUCopy) (A : Fin B → Fin M → Bool) :
    (halfDirectCircuit hp u v uCopy injU injV injUCopy disjUUCopy disjVUCopy A).tCount = 0 := by
  simp only [halfDirectCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, parallelFanoutU_tCount, blockMatCircuit_tCount]
  simp

theorem halfDirectCircuit_depth_le {m M B p : ℕ} (hp : 1 ≤ p)
    (u : Fin M → Fin m) (v : Fin B → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU injV injUCopy disjUUCopy disjVUCopy) (A : Fin B → Fin M → Bool) :
    (halfDirectCircuit hp u v uCopy injU injV injUCopy disjUUCopy disjVUCopy A).depth ≤
      4 * Nat.clog 2 p + max ((B + p - 1) / p) M + 2 := by
  simp only [halfDirectCircuit, LayeredCircuit.depth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, blockMatCircuit_depth]
  have hF := parallelFanoutU_depth_le u uCopy injU injUCopy disjUUCopy
  have hM : (M + 1 - 1) / 1 = M := by simp
  rw [hM]; omega

theorem halfDirectCircuit_eval_ket {m M B p : ℕ} (hp : 1 ≤ p)
    (u : Fin M → Fin m) (v : Fin B → Fin m) (uCopy : Fin p → Fin M → Fin m)
    (injU : Function.Injective u) (injV : Function.Injective v)
    (injUCopy : ∀ s₁ j₁ s₂ j₂, uCopy s₁ j₁ = uCopy s₂ j₂ → s₁ = s₂ ∧ j₁ = j₂)
    (disjUV : ∀ j i, u j ≠ v i)
    (disjUUCopy : ∀ j s j', u j ≠ uCopy s j')
    (disjVUCopy : ∀ i s j, v i ≠ uCopy s j)
    (A : Fin B → Fin M → Bool) (x : Fin m → Bool) :
    let bBlk := (B + p - 1) / p
    (halfDirectCircuit hp u v uCopy injU injV injUCopy disjUUCopy disjVUCopy A).eval (ket x) =
      ket (fun w ↦
        if h : ∃ i : Fin B, v i = w then
          let i := h.choose
          have hmul : B ≤ p * bBlk := by
            simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
            have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
          have hs_lt : i.1 / bBlk < p :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by rw [mul_comm]; exact hmul))
          x w ^^ xorFin (fun j : Fin M ↦ A i j && x (uCopy ⟨i.1 / bBlk, hs_lt⟩ j)) ^^
            xorFin (fun j : Fin M ↦ A i j && x (u j))
        else x w) := by
  intro bBlk
  simp only [halfDirectCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  rw [parallelFanoutU_eval_ket]
  set x₁ : Fin m → Bool := fun w ↦
    if h : ∃ (s : Fin p) (j : Fin M), uCopy s j = w then x w ^^ x (u h.choose_spec.choose)
    else x w
  have hx₁_uCopy : ∀ s j, x₁ (uCopy s j) = (x (uCopy s j) ^^ x (u j)) := fun s j ↦ by
    have h : ∃ (s' : Fin p) (j' : Fin M), uCopy s' j' = uCopy s j := ⟨s, j, rfl⟩
    have hc : h.choose_spec.choose = j := (injUCopy _ _ _ _ h.choose_spec.choose_spec).2
    simp [x₁, h, hc]
  have hx₁_v : ∀ i, x₁ (v i) = x (v i) := fun i ↦ by
    have hn : ¬∃ (s : Fin p) (j : Fin M), uCopy s j = v i :=
      fun ⟨s, j, h⟩ ↦ disjVUCopy i s j h.symm
    simp [x₁, hn]
  have hx₁_u : ∀ j, x₁ (u j) = x (u j) := fun j ↦ by
    have hn : ¬∃ (s : Fin p) (j' : Fin M), uCopy s j' = u j :=
      fun ⟨s, j', h⟩ ↦ disjUUCopy j s j' h.symm
    simp [x₁, hn]
  rw [blockMatCircuit_eval_ket, parallelFanoutU_eval_ket]
  congr 1; funext w
  dsimp only
  by_cases hwv : ∃ i : Fin B, v i = w
  · obtain ⟨i, rfl⟩ := hwv
    have hnu : ¬∃ (s : Fin p) (j : Fin M), uCopy s j = v i :=
      fun ⟨s, j, h⟩ ↦ disjVUCopy i s j h.symm
    have h1 : ∃ (_ : Fin 1) (i' : Fin B), v i' = v i := ⟨0, i, rfl⟩
    have h2 : ∃ i' : Fin B, v i' = v i := ⟨i, rfl⟩
    have hc1 : h1.choose_spec.choose = i := injV h1.choose_spec.choose_spec
    have hc2 : h2.choose = i := injV h2.choose_spec
    have hM1 : (M + 1 - 1) / 1 = M := by simp
    have hmul : B ≤ p * bBlk := by
      simp only [bBlk]; have := Nat.div_add_mod (B + p - 1) p
      have := Nat.mod_lt (B + p - 1) (by omega : 0 < p); omega
    have hs_lt : i.1 / bBlk < p :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by rw [mul_comm]; exact hmul))
    rw [dite_eq_right hnu, dite_eq_left h1, dite_eq_left h2, hx₁_v]
    have hfi : (⟨h1.choose_spec.choose.1 / bBlk, by
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le h1.choose_spec.choose.2
          (by rw [mul_comm]; exact hmul))⟩ : Fin p) = ⟨i.1 / bBlk, hs_lt⟩ :=
      Fin.ext (by simp [hc1])
    have hfun : (fun j : Fin M ↦
        if j.1 / ((M + 1 - 1) / 1) = h1.choose.1 then
          A h1.choose_spec.choose j && x₁ (uCopy ⟨h1.choose_spec.choose.1 / bBlk, by
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le h1.choose_spec.choose.2
              (by rw [mul_comm]; exact hmul))⟩ j)
        else false) =
        fun j : Fin M ↦
          (A i j && x (uCopy ⟨i.1 / bBlk, hs_lt⟩ j)) ^^ (A i j && x (u j)) := by
      funext j
      rw [hM1, Fin.eq_zero h1.choose, Fin.val_zero, Nat.div_eq_of_lt j.2, ite_eq_left rfl,
        hx₁_uCopy, hfi, hc1]
      cases A i j <;> simp
    have hfi2 : (⟨h2.choose.1 / bBlk, by
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le h2.choose.2
          (by rw [mul_comm]; exact hmul))⟩ : Fin p) = ⟨i.1 / bBlk, hs_lt⟩ :=
      Fin.ext (by simp [hc2])
    rw [hfun, xorFin_xor, hfi2, hc2, Bool.xor_assoc]
  · have hnv1 : ¬∃ (_ : Fin 1) (i : Fin B), v i = w := fun ⟨_, i, hi⟩ ↦ hwv ⟨i, hi⟩
    rw [dite_eq_right hwv]
    by_cases hwu : ∃ (s : Fin p) (j : Fin M), uCopy s j = w
    · obtain ⟨s, j, rfl⟩ := hwu
      have hnv2 : ¬∃ (_ : Fin 1) (i : Fin B), v i = u j := fun ⟨_, i, hi⟩ ↦ disjUV j i hi.symm
      have h1 : ∃ (s' : Fin p) (j' : Fin M), uCopy s' j' = uCopy s j := ⟨s, j, rfl⟩
      have hc : h1.choose_spec.choose = j := (injUCopy _ _ _ _ h1.choose_spec.choose_spec).2
      rw [dite_eq_left h1, dite_eq_right hnv1, hc, dite_eq_right hnv2, hx₁_uCopy, hx₁_u,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [dite_eq_right hwu, dite_eq_right hnv1]
      simp only [x₁, hwu, ↓reduceDIte]


end Papers.arxiv_1812_00954

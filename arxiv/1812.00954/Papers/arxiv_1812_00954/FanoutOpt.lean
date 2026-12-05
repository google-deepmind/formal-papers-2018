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

public import Papers.arxiv_1812_00954.Fanout
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B.1 (Part 2): Optimal-Depth Quantum Fanout `CNOT_n`

This module formalizes the optimal-depth ancilla-free `CNOT_n` construction
(`eq:CNOT_best_depth`, `eq:depth_cnot_n`, `main.tex:472-503`) of Low, Kliuchnikov, and
Schaeffer (`arXiv:1812.00954`), achieving depth `D[CNOT_n] ≤ ⌈2 log₂((n + 2) / 2)⌉` and
`≤ 2n` CNOTs with `0` T-gates and `0` ancillas.

## Main definitions

* `cnotMaxTargets`, `cnotOptDepth`: exact recurrence `n(d)` and optimal depth `D[CNOT_n]`.
* `cnotFanoutOpt`: time-sliced optimal-depth ancilla-free `CNOT_n` circuit.

## Main results

* `cnotMaxTargets_even`, `cnotMaxTargets_odd`, `cnotMaxTargets_ge_real` (`eq:CNOT_best_depth`).
* `cnotOptDepth_le_ceil_log`, `cnotFanoutOpt_depth_le_ceil_log` (`eq:depth_cnot_n`).
* `cnotFanoutOpt_eval_ket`, `cnotFanoutOpt_tCount`, `cnotFanoutOpt_cnotCount_le`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Finset Real

/-- Maximum number of targets `n(d)` achievable in depth `d` (`eq:CNOT_best_depth`,
`main.tex:474-484`): `n(0) = 0`, `n(d + 1) = n(d) + 2^(d / 2)`. -/
def cnotMaxTargets : ℕ → ℕ
  | 0 => 0
  | d + 1 => cnotMaxTargets d + 2 ^ (d / 2)

theorem cnotMaxTargets_even (k : ℕ) : cnotMaxTargets (2 * k) = 2 * (2 ^ k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, cnotMaxTargets, cnotMaxTargets, ih]
    have hd1 : (2 * k + 1) / 2 = k := by omega
    have hd2 : (2 * k) / 2 = k := by omega
    rw [hd1, hd2]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem cnotMaxTargets_odd (k : ℕ) : cnotMaxTargets (2 * k + 1) = 3 * 2 ^ k - 2 := by
  rw [cnotMaxTargets, cnotMaxTargets_even]
  have hd : (2 * k) / 2 = k := by omega
  rw [hd]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

theorem cnotMaxTargets_mono : Monotone cnotMaxTargets := by
  refine monotone_nat_of_le_succ fun d ↦ ?_
  rw [cnotMaxTargets]
  have hpow : 1 ≤ 2 ^ (d / 2) := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem cnotMaxTargets_ge_real (d : ℕ) :
    2 * ((2 : ℝ) ^ ((d : ℝ) / 2) - 1) ≤ (cnotMaxTargets d : ℝ) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [cnotMaxTargets_even]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hexp : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    push_cast [hpow]
    linarith
  · rw [cnotMaxTargets_odd]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hexp : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + (1 / 2 : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have h3 : (2 : ℝ) ^ k * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt2 h2k
    have hcast : ((3 * 2 ^ k - 2 : ℕ) : ℝ) = 3 * (2 : ℝ) ^ k - 2 := by
      have : 2 ≤ 3 * 2 ^ k := by omega
      push_cast [this]; ring
    rw [hcast]
    linarith

/-- Optimal depth `D[CNOT_n]` (`eq:depth_cnot_n`, `main.tex:485-489`): least `d` with
`n ≤ cnotMaxTargets d`. -/
def cnotOptDepth (n : ℕ) : ℕ :=
  Nat.find (show ∃ d, n ≤ cnotMaxTargets d from ⟨2 * n, by
    rw [cnotMaxTargets_even]
    have h := Nat.lt_two_pow_self (n := n)
    omega⟩)

theorem le_cnotMaxTargets_cnotOptDepth (n : ℕ) : n ≤ cnotMaxTargets (cnotOptDepth n) := by
  unfold cnotOptDepth
  exact Nat.find_spec (p := fun d ↦ n ≤ cnotMaxTargets d) _

theorem cnotOptDepth_le_of_le {n d : ℕ} (h : n ≤ cnotMaxTargets d) : cnotOptDepth n ≤ d := by
  unfold cnotOptDepth
  exact Nat.find_min' (p := fun d ↦ n ≤ cnotMaxTargets d) _ h

/-- Exact analytical depth bound `eq:depth_cnot_n` (`main.tex:488`):
`D[CNOT_n] ≤ ⌈2 log₂((n + 2) / 2)⌉`. -/
theorem cnotOptDepth_le_ceil_log (n : ℕ) :
    cnotOptDepth n ≤ Nat.ceil (2 * Real.logb 2 (((n : ℝ) + 2) / 2)) := by
  set d := Nat.ceil (2 * Real.logb 2 (((n : ℝ) + 2) / 2))
  apply cnotOptDepth_le_of_le
  by_contra hlt
  push Not at hlt
  have hreal : (cnotMaxTargets d : ℝ) < (n : ℝ) := by exact_mod_cast hlt
  have hge := cnotMaxTargets_ge_real d
  have hd_ge : 2 * Real.logb 2 (((n : ℝ) + 2) / 2) ≤ (d : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have hpow_ge : ((n : ℝ) + 2) / 2 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    calc ((n : ℝ) + 2) / 2
        = (2 : ℝ) ^ (Real.logb 2 (((n : ℝ) + 2) / 2)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- Capacity of slice `s` in a `d`-layer time-sliced fanout: `2 ^ min s (d - 1 - s)`. -/
def fanoutSliceCap (d s : ℕ) : ℕ :=
  2 ^ min s (d - 1 - s)

theorem sum_fanoutSliceCap (d : ℕ) :
    (Finset.range d).sum (fanoutSliceCap d) = cnotMaxTargets d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [cnotMaxTargets]
    | 1 => simp [fanoutSliceCap, cnotMaxTargets]
    | d + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : fanoutSliceCap (d + 2) 0 = 1 := by simp [fanoutSliceCap]
      have hlast : fanoutSliceCap (d + 2) (d + 1) = 1 := by simp [fanoutSliceCap]
      have hmid : (Finset.range d).sum (fun i ↦ fanoutSliceCap (d + 2) (i + 1)) =
          2 * (Finset.range d).sum (fanoutSliceCap d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_range] at hi
        simp only [fanoutSliceCap]
        have hmin : min (i + 1) (d + 2 - 1 - (i + 1)) = min i (d - 1 - i) + 1 := by omega
        rw [hmin, pow_succ']
      rw [h0, hlast, hmid, ih d (by omega)]
      rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
      · have h1 : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [h1, cnotMaxTargets_even, cnotMaxTargets_even]
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      · have h1 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [h1, cnotMaxTargets_odd, cnotMaxTargets_odd]
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega

/-- Split a list into chunks whose lengths are bounded by `caps`. -/
def takeChunks {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | c :: cs, l => l.take c :: takeChunks cs (l.drop c)

private theorem takeChunks_length {α : Type*} (caps : List ℕ) (l : List α) :
    (takeChunks caps l).length = caps.length := by
  induction caps generalizing l with
  | nil => rfl
  | cons c cs ih => simp [takeChunks, ih]

private theorem takeChunks_flatten {α : Type*} (caps : List ℕ) (l : List α)
    (hsum : l.length ≤ caps.sum) : (takeChunks caps l).flatten = l := by
  induction caps generalizing l with
  | nil =>
    simp only [List.sum_nil, Nat.le_zero, List.length_eq_zero_iff] at hsum
    subst hsum; rfl
  | cons c cs ih =>
    simp only [takeChunks, List.flatten_cons]
    have hrem : (l.drop c).length ≤ cs.sum := by
      simp only [List.length_drop, List.sum_cons] at hsum ⊢; omega
    rw [ih (l.drop c) hrem, List.take_append_drop]

private theorem takeChunks_getElem_length_le {α : Type*} (caps : List ℕ) (l : List α) (i : ℕ)
    (hi : i < caps.length) : ((takeChunks caps l)[i]'(by rw [takeChunks_length]; exact hi)).length ≤
      caps[i] := by
  induction caps generalizing l i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => simp [takeChunks]
    | succ i' => exact ih (l.drop c) i' (by simpa using hi)

/-- For a block `B` assigned to time slice `s < d` with `|B| ≤ 2^(min s (d - 1 - s))`, return the
gates that block `B` executes in global layer `t < d`. -/
def sliceBlockLayer {m : ℕ} (ctrl : Fin m) (s : ℕ) (B : List (Fin m)) (hnd : B.Nodup)
    (hctrl : ctrl ∉ B) (t : ℕ) : List (CliffordTGate m) :=
  match B, hnd, hctrl with
  | [], _, _ => []
  | b :: bs, hnd', hctrl' =>
    let T := broadcastTree (b :: bs) hnd'
    let r := T.depth
    if t < s then
      if s - r ≤ t then T.dagger.layers.getD (t - (s - r)) [] else []
    else if t = s then
      [CliffordTGate.cnot ctrl b (fun h ↦ hctrl' (h ▸ List.mem_cons_self ..))]
    else
      T.layers.getD (t - (s + 1)) []

private theorem mem_sliceBlockLayer_wireSet {m : ℕ} (ctrl : Fin m) (s : ℕ) (B : List (Fin m))
    (hnd : B.Nodup) (hctrl : ctrl ∉ B) (t : ℕ) {g : CliffordTGate m}
    (hg : g ∈ sliceBlockLayer ctrl s B hnd hctrl t) {q : Fin m} (hq : q ∈ g.wireSet) :
    (t = s ∧ q = ctrl) ∨ q ∈ B := by
  cases B with
  | nil => simp [sliceBlockLayer] at hg
  | cons b bs =>
    simp only [sliceBlockLayer] at hg
    split_ifs at hg with h1 h2 h3
    · have hg_mem : g ∈ (broadcastTree (b :: bs) hnd).dagger.layers.flatten := by
        have hL : (broadcastTree (b :: bs) hnd).dagger.layers.getD
            (t - (s - (broadcastTree (b :: bs) hnd).depth)) [] ∈
            (broadcastTree (b :: bs) hnd).dagger.layers := by
          rw [List.getD_eq_getElem?_getD]
          cases hopt : (broadcastTree (b :: bs) hnd).dagger.layers[t - (s - _)]? with
          | none => simp [hopt] at hg
          | some L => exact List.mem_of_getElem? hopt
        exact List.mem_flatten.mpr ⟨_, hL, hg⟩
      have hqW : q ∈ (broadcastTree (b :: bs) hnd).wireSet := by
        rw [← LayeredCircuit.wireSet_dagger]
        exact LayeredCircuit.mem_wireSet_iff.mpr ⟨g, hg_mem, hq⟩
      exact Or.inr (broadcastTree_wireSet _ _ hqW)
    · simp at hg
    · simp only [List.mem_singleton] at hg
      subst hg
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Or.inl ⟨h3, rfl⟩
      · exact Or.inr (List.mem_cons_self ..)
    · have hg_mem : g ∈ (broadcastTree (b :: bs) hnd).layers.flatten := by
        have hL : (broadcastTree (b :: bs) hnd).layers.getD (t - (s + 1)) [] ∈
            (broadcastTree (b :: bs) hnd).layers := by
          rw [List.getD_eq_getElem?_getD]
          cases hopt : (broadcastTree (b :: bs) hnd).layers[t - (s + 1)]? with
          | none => simp [hopt] at hg
          | some L => exact List.mem_of_getElem? hopt
        exact List.mem_flatten.mpr ⟨_, hL, hg⟩
      exact Or.inr (broadcastTree_wireSet _ _ (LayeredCircuit.mem_wireSet_iff.mpr ⟨g, hg_mem, hq⟩))

private theorem sliceBlockLayer_pairwise {m : ℕ} (ctrl : Fin m) (s : ℕ) (B : List (Fin m))
    (hnd : B.Nodup) (hctrl : ctrl ∉ B) (t : ℕ) :
    (sliceBlockLayer ctrl s B hnd hctrl t).Pairwise
      (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
  cases B with
  | nil => simp [sliceBlockLayer]
  | cons b bs =>
    simp only [sliceBlockLayer]
    split_ifs with h1 h2 h3
    · rw [List.getD_eq_getElem?_getD]
      cases hopt : (broadcastTree (b :: bs) hnd).dagger.layers[t - (s - _)]? with
      | none => simp
      | some L => exact (broadcastTree (b :: bs) hnd).dagger.disjoint L (List.mem_of_getElem? hopt)
    · simp
    · exact List.pairwise_singleton _ _
    · rw [List.getD_eq_getElem?_getD]
      cases hopt : (broadcastTree (b :: bs) hnd).layers[t - (s + 1)]? with
      | none => simp
      | some L => exact (broadcastTree (b :: bs) hnd).disjoint L (List.mem_of_getElem? hopt)

private theorem list_map_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = (Finset.range n).sum f := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sliceBlockLayer_flatten_eq {m : ℕ} (ctrl : Fin m) (d s : ℕ) (hs : s < d)
    (B : List (Fin m)) (hnd : B.Nodup) (hctrl : ctrl ∉ B)
    (hcap : B.length ≤ fanoutSliceCap d s) :
    ((List.range d).map (sliceBlockLayer ctrl s B hnd hctrl)).flatten =
      (cnotFanoutTree ctrl B hnd hctrl).layers.flatten := by
  cases B with
  | nil =>
    have hempty : ∀ l : List ℕ, (l.map (fun _ ↦ ([] : List (CliffordTGate m)))).flatten = [] := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp
    have hnil : sliceBlockLayer ctrl s [] hnd hctrl = fun _ ↦ [] := rfl
    rw [cnotFanoutTree_layers_nil, hnil, hempty]; rfl
  | cons b bs =>
    set T := broadcastTree (b :: bs) hnd with hT_def
    have hr_le : T.depth ≤ min s (d - 1 - s) := by
      calc T.depth ≤ Nat.clog 2 (b :: bs).length := broadcastTree_depth_le (b :: bs) hnd
        _ ≤ Nat.clog 2 (2 ^ min s (d - 1 - s)) := Nat.clog_mono_right 2 hcap
        _ = min s (d - 1 - s) := Nat.clog_pow 2 _ (by norm_num)
    have hrs : T.depth ≤ s := le_trans hr_le (min_le_left _ _)
    have hrd : s + 1 + T.depth ≤ d := by have := le_trans hr_le (min_le_right _ _); omega
    have hsplit : List.range d =
        List.range (s - T.depth) ++
        (List.range T.depth).map (· + (s - T.depth)) ++
        [s] ++
        (List.range T.depth).map (· + (s + 1)) ++
        (List.range (d - (s + 1 + T.depth))).map (· + (s + 1 + T.depth)) := by
      apply List.ext_getElem
      · simp only [List.length_append, List.length_range, List.length_map, List.length_singleton]
        omega
      · intro i h1 h2
        simp only [List.getElem_range, List.getElem_append, List.length_append, List.length_range,
          List.length_map, List.length_singleton]
        split_ifs <;> simp <;> omega
    have hflat_nil : ∀ (l : List ℕ) (f : ℕ → List (CliffordTGate m)),
        (∀ t ∈ l, f t = []) → (l.map f).flatten = [] := by
      intro l f hf
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp [hf a (List.mem_cons_self ..), ih (fun t ht ↦ hf t (List.mem_cons_of_mem _ ht))]
    have hgetD_range : ∀ (ls : List (List (CliffordTGate m))),
        ((List.range ls.length).map (fun i ↦ ls.getD i [])).flatten = ls.flatten := by
      intro ls
      have hmap : (List.range ls.length).map (fun i ↦ ls.getD i []) = ls := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h2, Option.getD_some]
      rw [hmap]
    rw [hsplit]
    simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    have hpart1 : ((List.range (s - T.depth)).map
        (sliceBlockLayer ctrl s (b :: bs) hnd hctrl)).flatten = [] := by
      refine hflat_nil _ _ fun t ht ↦ ?_
      simp only [List.mem_range] at ht
      simp only [sliceBlockLayer, ← hT_def]
      split_ifs <;> first | rfl | omega
    have hpart2 : (((List.range T.depth).map (· + (s - T.depth))).map
        (sliceBlockLayer ctrl s (b :: bs) hnd hctrl)).flatten = T.dagger.layers.flatten := by
      rw [List.map_map]
      have heq : (List.range T.depth).map
            (sliceBlockLayer ctrl s (b :: bs) hnd hctrl ∘ (· + (s - T.depth))) =
          (List.range T.dagger.layers.length).map (fun i ↦ T.dagger.layers.getD i []) := by
        have hlen : T.dagger.layers.length = T.depth := by
          rw [LayeredCircuit.layers_length, LayeredCircuit.depth_dagger]
        rw [hlen]
        refine List.map_congr_left fun i hi ↦ ?_
        simp only [List.mem_range] at hi
        simp only [Function.comp_apply, sliceBlockLayer, ← hT_def]
        have hlt : i + (s - T.depth) < s := by omega
        have hge : s - T.depth ≤ i + (s - T.depth) := by omega
        have hsub : i + (s - T.depth) - (s - T.depth) = i := by omega
        simp [hlt, hge, hsub]
      rw [heq, hgetD_range]
    have hpart3 : sliceBlockLayer ctrl s (b :: bs) hnd hctrl s =
        [CliffordTGate.cnot ctrl b (fun h ↦ hctrl (h ▸ List.mem_cons_self ..))] := by
      simp [sliceBlockLayer]
    have hpart4 : (((List.range T.depth).map (· + (s + 1))).map
        (sliceBlockLayer ctrl s (b :: bs) hnd hctrl)).flatten = T.layers.flatten := by
      rw [List.map_map]
      have heq : (List.range T.depth).map
            (sliceBlockLayer ctrl s (b :: bs) hnd hctrl ∘ (· + (s + 1))) =
          (List.range T.layers.length).map (fun i ↦ T.layers.getD i []) := by
        have hlen : T.layers.length = T.depth := LayeredCircuit.layers_length T
        rw [hlen]
        refine List.map_congr_left fun i hi ↦ ?_
        simp only [List.mem_range] at hi
        simp only [Function.comp_apply, sliceBlockLayer, ← hT_def]
        have hlt : ¬(i + (s + 1) < s) := by omega
        have hne : i + (s + 1) ≠ s := by omega
        have hsub : i + (s + 1) - (s + 1) = i := by omega
        simp [hlt, hne, hsub]
      rw [heq, hgetD_range]
    have hpart5 : (((List.range (d - (s + 1 + T.depth))).map (· + (s + 1 + T.depth))).map
        (sliceBlockLayer ctrl s (b :: bs) hnd hctrl)).flatten = [] := by
      refine hflat_nil _ _ fun t ht ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      simp only [sliceBlockLayer, ← hT_def]
      have hlt : ¬(i + (s + 1 + T.depth) < s) := by omega
      have hne : i + (s + 1 + T.depth) ≠ s := by omega
      simp only [hlt, hne, ↓reduceIte, List.getD_eq_getElem?_getD]
      have hge : T.layers.length ≤ i + (s + 1 + T.depth) - (s + 1) := by
        rw [LayeredCircuit.layers_length]; omega
      rw [List.getElem?_eq_none hge]; rfl
    rw [hpart1, hpart2, hpart3, hpart4, hpart5]
    simp only [List.nil_append, List.append_nil]
    rw [cnotFanoutTree_layers_flatten_cons, ← hT_def]

private theorem cnot_gates_commute_same_ctrl {m : ℕ} (c t₁ t₂ : Fin m) (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (ht : t₁ ≠ t₂) :
    (CliffordTGate.cnot c t₁ h₁).toPlacedGate.matrix *
      (CliffordTGate.cnot c t₂ h₂).toPlacedGate.matrix =
    (CliffordTGate.cnot c t₂ h₂).toPlacedGate.matrix *
      (CliffordTGate.cnot c t₁ h₁).toPlacedGate.matrix := by
  have heq : ∀ x : Fin m → Bool,
      (CliffordTGate.cnot c t₁ h₁).toPlacedGate.eval
        ((CliffordTGate.cnot c t₂ h₂).toPlacedGate.eval (ket x)) =
      (CliffordTGate.cnot c t₂ h₂).toPlacedGate.eval
        ((CliffordTGate.cnot c t₁ h₁).toPlacedGate.eval (ket x)) := fun x ↦ by
    simp only [CliffordTGate.eval_cnot_ket, Function.update_of_ne h₁, Function.update_of_ne h₂]
    congr 1; funext q
    by_cases h1 : q = t₁
    · subst h1; simp [Function.update_self, Function.update_of_ne ht]
    · by_cases h2 : q = t₂
      · subst h2; simp [Function.update_self, Function.update_of_ne ht.symm]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  apply Subtype.ext; ext y x
  have hL := Circuit.eval_ket_apply
    [(CliffordTGate.cnot c t₂ h₂).toPlacedGate, (CliffordTGate.cnot c t₁ h₁).toPlacedGate] x y
  have hR := Circuit.eval_ket_apply
    [(CliffordTGate.cnot c t₁ h₁).toPlacedGate, (CliffordTGate.cnot c t₂ h₂).toPlacedGate] x y
  simp only [Circuit.eval_cons, Circuit.eval_nil, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul] at hL hR
  rw [← hL, ← hR, heq x]

theorem gate_commute_if_wireSet_sub {m : ℕ} (ctrl : Fin m) {B₁ B₂ : List (Fin m)}
    (hdisj : ∀ q ∈ B₁, q ∉ B₂) (hc1 : ctrl ∉ B₁) (hc2 : ctrl ∉ B₂)
    {g₁ g₂ : CliffordTGate m}
    (hg1 : (∀ q ∈ g₁.wireSet, q ∈ B₁) ∨ (∃ t ∈ B₁, ∃ h, g₁ = CliffordTGate.cnot ctrl t h))
    (hg2 : (∀ q ∈ g₂.wireSet, q ∈ B₂) ∨ (∃ t ∈ B₂, ∃ h, g₂ = CliffordTGate.cnot ctrl t h)) :
    g₁.toPlacedGate.matrix * g₂.toPlacedGate.matrix =
      g₂.toPlacedGate.matrix * g₁.toPlacedGate.matrix := by
  rcases hg1 with h1 | ⟨t₁, ht₁, hc1', rfl⟩
  · rcases hg2 with h2 | ⟨t₂, ht₂, hc2', rfl⟩
    · refine cliffordTGate_commute_of_disjoint g₁ g₂ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2; exact hdisj q (h1 q hq1) (h2 q hq2)
    · refine cliffordTGate_commute_of_disjoint g₁ _ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq2
      rcases hq2 with rfl | rfl
      · exact hc1 (h1 q hq1)
      · exact hdisj q (h1 q hq1) ht₂
  · rcases hg2 with h2 | ⟨t₂, ht₂, hc2', rfl⟩
    · refine cliffordTGate_commute_of_disjoint _ g₂ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq1
      rcases hq1 with rfl | rfl
      · exact hc2 (h2 q hq2)
      · exact hdisj q ht₁ (h2 q hq2)
    · exact cnot_gates_commute_same_ctrl ctrl t₁ t₂ hc1' hc2' (fun h ↦ hdisj t₁ ht₁ (h ▸ ht₂))

/-- Optimal-depth ancilla-free `CNOT_n` circuit (`eq:CNOT_best_depth`, `main.tex:472-503`):
achieves depth `≤ D[CNOT_n] ≤ ⌈2 log₂((n + 2) / 2)⌉`, CNOT count `≤ 2n - 1`, `0` T-gates. -/
def cnotFanoutOpt {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m)) (hnd : tgts.Nodup)
    (hctrl : ctrl ∉ tgts) : LayeredCircuit m :=
  let d := cnotOptDepth tgts.length
  let caps := (List.range d).map (fanoutSliceCap d)
  let chunks := takeChunks caps tgts
  have hsum : tgts.length ≤ caps.sum := by
    have h1 := le_cnotMaxTargets_cnotOptDepth tgts.length
    rw [show caps.sum = (Finset.range d).sum (fanoutSliceCap d) from list_map_range_sum _ d,
      sum_fanoutSliceCap]
    exact h1
  have hflat : chunks.flatten = tgts := takeChunks_flatten caps tgts hsum
  have hnd_chunks : ∀ i (hi : i < chunks.length), chunks[i].Nodup := fun i hi ↦
    (List.nodup_flatten.mp (hflat ▸ hnd)).1 chunks[i] (List.getElem_mem hi)
  have hctrl_chunks : ∀ i (hi : i < chunks.length), ctrl ∉ chunks[i] := fun i hi hmem ↦
    hctrl (hflat ▸ List.mem_flatten.mpr ⟨chunks[i], List.getElem_mem hi, hmem⟩)
  have hdisj_chunks : ∀ i j (hi : i < chunks.length) (hj : j < chunks.length),
      i ≠ j → ∀ q ∈ chunks[i], q ∉ chunks[j] := by
    intro i j hi hj hne q hqi hqj
    have hpw := (List.nodup_flatten.mp (hflat ▸ hnd)).2
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpw i j hi hj hlt hqi hqj
    · exact hpw j i hj hi hgt hqj hqi
  let layerAt (t : ℕ) : List (CliffordTGate m) :=
    ((List.finRange chunks.length).map fun s ↦
      sliceBlockLayer ctrl s.1 chunks[s.1] (hnd_chunks s.1 s.2) (hctrl_chunks s.1 s.2) t).flatten
  { layers := (List.range d).map layerAt
    disjoint := by
      intro L hL
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hL
      rw [List.pairwise_flatten]
      refine ⟨?_, ?_⟩
      · intro sub hsub
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hsub
        exact sliceBlockLayer_pairwise ctrl s.1 _ _ _ t
      · rw [List.pairwise_map]
        refine (List.nodup_finRange chunks.length).imp_of_mem fun {s₁ s₂} _ _ hne ↦ ?_
        intro g₁ hg₁ g₂ hg₂
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 := mem_sliceBlockLayer_wireSet ctrl s₁.1 _ _ _ t hg₁ hq1
        have h2 := mem_sliceBlockLayer_wireSet ctrl s₂.1 _ _ _ t hg₂ hq2
        rcases h1 with ⟨ht1, rfl⟩ | hqB1
        · rcases h2 with ⟨ht2, _⟩ | hqB2
          · exact hne (Fin.ext (ht1.symm.trans ht2))
          · exact hctrl_chunks s₂.1 s₂.2 hqB2
        · rcases h2 with ⟨_, rfl⟩ | hqB2
          · exact hctrl_chunks s₁.1 s₁.2 hqB1
          · exact hdisj_chunks s₁.1 s₂.1 s₁.2 s₂.2 (fun h ↦ hne (Fin.ext h)) q hqB1 hqB2 }

theorem cnotFanoutOpt_depth_le {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutOpt ctrl tgts hnd hctrl).depth ≤ cnotOptDepth tgts.length := by
  rw [cnotFanoutOpt, LayeredCircuit.depth_mk]
  simp

theorem cnotFanoutOpt_depth_le_ceil_log {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutOpt ctrl tgts hnd hctrl).depth ≤
      Nat.ceil (2 * Real.logb 2 (((tgts.length : ℝ) + 2) / 2)) :=
  le_trans (cnotFanoutOpt_depth_le ctrl tgts hnd hctrl) (cnotOptDepth_le_ceil_log tgts.length)

theorem cnotFanoutOpt_tCount {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutOpt ctrl tgts hnd hctrl).tCount = 0 := by
  set d := cnotOptDepth tgts.length
  set caps := (List.range d).map (fanoutSliceCap d)
  set chunks := takeChunks caps tgts
  rw [cnotFanoutOpt, LayeredCircuit.tCount_mk, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  rw [List.mem_flatten] at hg
  obtain ⟨L, hL, hgL⟩ := hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL
  rw [List.mem_flatten] at hgL
  obtain ⟨sub, hsub, hgs⟩ := hgL
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hsub
  have hsum : tgts.length ≤ caps.sum := by
    rw [show caps.sum = (Finset.range d).sum (fanoutSliceCap d) from list_map_range_sum _ d,
      sum_fanoutSliceCap]
    exact le_cnotMaxTargets_cnotOptDepth tgts.length
  have hflat : chunks.flatten = tgts := takeChunks_flatten caps tgts hsum
  have hnd_flat : chunks.flatten.Nodup := by rw [hflat]; exact hnd
  have hnd_s : chunks[s.1].Nodup :=
    (List.nodup_flatten.mp hnd_flat).1 chunks[s.1] (List.getElem_mem s.2)
  have hctrl_s : ctrl ∉ chunks[s.1] := fun hmem ↦ by
    have : ctrl ∈ chunks.flatten := List.mem_flatten.mpr ⟨chunks[s.1], List.getElem_mem s.2, hmem⟩
    rw [hflat] at this; exact hctrl this
  have hcap : chunks[s.1].length ≤ fanoutSliceCap d s.1 := by
    have hs' : s.1 < caps.length := by simpa [chunks, caps, takeChunks_length] using s.2
    have := takeChunks_getElem_length_le caps tgts s.1 hs'
    simpa [caps] using this
  have hmem : g ∈ (cnotFanoutTree ctrl chunks[s.1] hnd_s hctrl_s).layers.flatten := by
    rw [← sliceBlockLayer_flatten_eq ctrl d s.1
      (by simpa [chunks, caps, takeChunks_length] using s.2) chunks[s.1] hnd_s hctrl_s hcap]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ht, hgs⟩
  have h0 := cnotFanoutTree_tCount ctrl chunks[s.1] hnd_s hctrl_s
  rw [LayeredCircuit.tCount_eq] at h0
  have hnil : ((cnotFanoutTree ctrl chunks[s.1] hnd_s hctrl_s).layers.flatten.filter
      CliffordTGate.isT) = [] := List.length_eq_zero_iff.mp h0
  have hnot := List.filter_eq_nil_iff.mp hnil g hmem
  simpa using hnot

theorem cnotFanoutOpt_tDepth {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutOpt ctrl tgts hnd hctrl).tDepth = 0 := by
  have h0 := cnotFanoutOpt_tCount ctrl tgts hnd hctrl
  rw [LayeredCircuit.tCount_eq] at h0
  have hnil : ((cnotFanoutOpt ctrl tgts hnd hctrl).layers.flatten.filter CliffordTGate.isT) = [] :=
    List.length_eq_zero_iff.mp h0
  rw [cnotFanoutOpt, LayeredCircuit.tDepth_mk, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro L hL
  simp only [List.any_eq_true, not_exists, not_and]
  intro g hg
  have hmem : g ∈ (cnotFanoutOpt ctrl tgts hnd hctrl).layers.flatten :=
    List.mem_flatten.mpr ⟨L, hL, hg⟩
  simpa using List.filter_eq_nil_iff.mp hnil g hmem

theorem cnotFanoutOpt_wireSet {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) {q : Fin m}
    (hq : q ∈ (cnotFanoutOpt ctrl tgts hnd hctrl).wireSet) : q = ctrl ∨ q ∈ tgts := by
  obtain ⟨g, hg, hqg⟩ := LayeredCircuit.mem_wireSet_iff.mp hq
  rw [cnotFanoutOpt] at hg
  dsimp only at hg
  rw [List.mem_flatten] at hg
  obtain ⟨L, hL, hgL⟩ := hg
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hL
  rw [List.mem_flatten] at hgL
  obtain ⟨sub, hsub, hgs⟩ := hgL
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hsub
  rcases mem_sliceBlockLayer_wireSet ctrl s.1 _ _ _ t hgs hqg with ⟨_, rfl⟩ | hqB
  · exact Or.inl rfl
  · right
    have hsum : tgts.length ≤ ((List.range (cnotOptDepth tgts.length)).map
        (fanoutSliceCap (cnotOptDepth tgts.length))).sum := by
      have h1 := le_cnotMaxTargets_cnotOptDepth tgts.length
      rw [list_map_range_sum, sum_fanoutSliceCap]; exact h1
    rw [← takeChunks_flatten _ tgts hsum]
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem s.2, hqB⟩

theorem circuit_matrix_transpose_commute {m : ℕ}
    (rows : List (List (List (CliffordTGate m)))) (k : ℕ)
    (hlen : ∀ r ∈ rows, r.length = k)
    (hcomm : ∀ i j (hi : i < k) (hj : j < k), i ≠ j →
      ∀ r₁ (hr₁ : r₁ ∈ rows), ∀ r₂ (hr₂ : r₂ ∈ rows),
        ∀ g₁ ∈ r₁[i]'(hlen r₁ hr₁ ▸ hi), ∀ g₂ ∈ r₂[j]'(hlen r₂ hr₂ ▸ hj),
          g₁.toPlacedGate.matrix * g₂.toPlacedGate.matrix =
            g₂.toPlacedGate.matrix * g₁.toPlacedGate.matrix) :
    Circuit.matrix ((rows.map List.flatten).flatten.map CliffordTGate.toPlacedGate) =
      Circuit.matrix (((List.finRange k).map fun j ↦
        (rows.map fun r ↦ r.getD j.1 []).flatten).flatten.map CliffordTGate.toPlacedGate) := by
  have hcomm_lists : ∀ (gs₁ gs₂ : List (CliffordTGate m)),
      (∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂,
        g₁.toPlacedGate.matrix * g₂.toPlacedGate.matrix =
          g₂.toPlacedGate.matrix * g₁.toPlacedGate.matrix) →
      Circuit.matrix (gs₁.map CliffordTGate.toPlacedGate) *
        Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) =
      Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) *
        Circuit.matrix (gs₁.map CliffordTGate.toPlacedGate) := by
    intro gs₁ gs₂ hc
    induction gs₁ with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, Circuit.matrix_cons]
      have ha : a.toPlacedGate.matrix * Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) =
          Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) * a.toPlacedGate.matrix := by
        clear ih
        induction gs₂ with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, Circuit.matrix_cons]
          rw [← mul_assoc, ihb (fun x hx y hy ↦ hc x hx y (List.mem_cons_of_mem _ hy)),
            mul_assoc, hc a (List.mem_cons_self ..) b (List.mem_cons_self ..), ← mul_assoc]
      rw [mul_assoc, ha, ← mul_assoc,
        ih (fun x hx y hy ↦ hc x (List.mem_cons_of_mem _ hx) y hy), mul_assoc]
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have hrlen : r.length = k := hlen r (List.mem_cons_self ..)
    have hrec := ih (fun r' hr' ↦ hlen r' (List.mem_cons_of_mem _ hr'))
      (fun i j hi hj hne r₁ hr₁ r₂ hr₂ ↦
        hcomm i j hi hj hne r₁ (List.mem_cons_of_mem _ hr₁) r₂ (List.mem_cons_of_mem _ hr₂))
    simp only [List.map_cons, List.flatten_cons, List.map_append, Circuit.matrix_append]
    rw [hrec]
    have hrow_eq : r.flatten =
        ((List.finRange k).map fun j ↦ r.getD j.1 []).flatten := by
      congr 1; apply List.ext_getElem
      · simp [hrlen]
      · intro i hi1 hi2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
    rw [hrow_eq]
    have hmerge : ∀ (js : List (Fin k)), js.Nodup →
        Circuit.matrix ((js.map fun j ↦
            (rs.map fun r' ↦ r'.getD j.1 []).flatten).flatten.map CliffordTGate.toPlacedGate) *
          Circuit.matrix ((js.map fun j ↦ r.getD j.1 []).flatten.map CliffordTGate.toPlacedGate) =
        Circuit.matrix ((js.map fun j ↦
            r.getD j.1 [] ++ (rs.map fun r' ↦ r'.getD j.1 []).flatten).flatten.map
              CliffordTGate.toPlacedGate) := by
      intro js hjs
      induction js with
      | nil => simp
      | cons j js ihj =>
        obtain ⟨hj_not, hjs_nd⟩ := List.nodup_cons.mp hjs
        simp only [List.map_cons, List.flatten_cons, List.map_append, Circuit.matrix_append]
        have hstep := ihj hjs_nd
        calc Circuit.matrix ((js.map fun j' ↦
                (rs.map fun r' ↦ r'.getD j'.1 []).flatten).flatten.map CliffordTGate.toPlacedGate) *
              Circuit.matrix (((rs.map fun r' ↦ r'.getD j.1 []).flatten).map
                CliffordTGate.toPlacedGate) *
              (Circuit.matrix ((js.map fun j' ↦ r.getD j'.1 []).flatten.map
                CliffordTGate.toPlacedGate) *
                Circuit.matrix ((r.getD j.1 []).map CliffordTGate.toPlacedGate))
            = (Circuit.matrix ((js.map fun j' ↦
                (rs.map fun r' ↦ r'.getD j'.1 []).flatten).flatten.map CliffordTGate.toPlacedGate) *
                Circuit.matrix ((js.map fun j' ↦ r.getD j'.1 []).flatten.map
                  CliffordTGate.toPlacedGate)) *
              (Circuit.matrix (((rs.map fun r' ↦ r'.getD j.1 []).flatten).map
                CliffordTGate.toPlacedGate) *
                Circuit.matrix ((r.getD j.1 []).map CliffordTGate.toPlacedGate)) := by
              have hcm2 : Circuit.matrix (((rs.map fun r' ↦ r'.getD j.1 []).flatten).map
                    CliffordTGate.toPlacedGate) *
                  Circuit.matrix ((js.map fun j' ↦ r.getD j'.1 []).flatten.map
                    CliffordTGate.toPlacedGate) =
                  Circuit.matrix ((js.map fun j' ↦ r.getD j'.1 []).flatten.map
                    CliffordTGate.toPlacedGate) *
                  Circuit.matrix (((rs.map fun r' ↦ r'.getD j.1 []).flatten).map
                    CliffordTGate.toPlacedGate) := by
                refine hcomm_lists _ _ fun g₁ hg₁ g₂ hg₂ ↦ ?_
                simp only [List.mem_flatten, List.mem_map] at hg₁ hg₂
                obtain ⟨_, ⟨r', hr', rfl⟩, hg₁'⟩ := hg₁
                obtain ⟨_, ⟨j', hj', rfl⟩, hg₂'⟩ := hg₂
                have hne : j.1 ≠ j'.1 := fun h ↦ hj_not (Fin.ext h ▸ hj')
                have hi1 : j.1 < r'.length := hlen r' (List.mem_cons_of_mem _ hr') ▸ j.2
                have hi2 : j'.1 < r.length := hrlen ▸ j'.2
                have hg1'' : g₁ ∈ r'[j.1]'hi1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
                    Option.getD_some] at hg₁'
                  exact hg₁'
                have hg2'' : g₂ ∈ r[j'.1]'hi2 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
                    Option.getD_some] at hg₂'
                  exact hg₂'
                exact hcomm j.1 j'.1 j.2 j'.2 hne r' (List.mem_cons_of_mem _ hr') r
                  (List.mem_cons_self ..) g₁ hg1'' g₂ hg2''
              rw [mul_assoc, ← mul_assoc (Circuit.matrix (((rs.map _).flatten).map _)), hcm2,
                mul_assoc, ← mul_assoc]
          _ = _ := by rw [hstep]
    exact hmerge (List.finRange k) (List.nodup_finRange k)

private theorem sliceBlockLayer_eq_at_s {m : ℕ} (ctrl : Fin m) (s : ℕ) (B : List (Fin m))
    (hnd : B.Nodup) (hctrl : ctrl ∉ B) {g : CliffordTGate m}
    (hg : g ∈ sliceBlockLayer ctrl s B hnd hctrl s) :
    ∃ b ∈ B, ∃ h : ctrl ≠ b, g = CliffordTGate.cnot ctrl b h := by
  cases B with
  | nil => simp [sliceBlockLayer] at hg
  | cons b bs =>
    simp only [sliceBlockLayer, lt_self_iff_false, ↓reduceIte, List.mem_singleton] at hg
    exact ⟨b, List.mem_cons_self .., fun h ↦ hctrl (h ▸ List.mem_cons_self ..), hg⟩

theorem cnotFanoutOpt_eval_ket {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) (x : Fin m → Bool) :
    (cnotFanoutOpt ctrl tgts hnd hctrl).eval (ket x) = ket (fanoutMap ctrl tgts x) := by
  set d := cnotOptDepth tgts.length
  set caps := (List.range d).map (fanoutSliceCap d)
  set chunks := takeChunks caps tgts
  have hsum : tgts.length ≤ caps.sum := by
    have h1 := le_cnotMaxTargets_cnotOptDepth tgts.length
    rw [show caps.sum = (Finset.range d).sum (fanoutSliceCap d) from list_map_range_sum _ d,
      sum_fanoutSliceCap]
    exact h1
  have hflat : chunks.flatten = tgts := takeChunks_flatten caps tgts hsum
  have hch_len : chunks.length = d := by simp [chunks, caps, takeChunks_length]
  have hnd_chunks : ∀ i (hi : i < chunks.length), chunks[i].Nodup := fun i hi ↦
    (List.nodup_flatten.mp (hflat ▸ hnd)).1 chunks[i] (List.getElem_mem hi)
  have hctrl_chunks : ∀ i (hi : i < chunks.length), ctrl ∉ chunks[i] := fun i hi hmem ↦
    hctrl (hflat ▸ List.mem_flatten.mpr ⟨chunks[i], List.getElem_mem hi, hmem⟩)
  have hdisj_chunks : ∀ i j (hi : i < chunks.length) (hj : j < chunks.length),
      i ≠ j → ∀ q ∈ chunks[i], q ∉ chunks[j] := by
    intro i j hi hj hne q hqi hqj
    have hpw := (List.nodup_flatten.mp (hflat ▸ hnd)).2
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpw i j hi hj hlt hqi hqj
    · exact hpw j i hj hi hgt hqj hqi
  let rows : List (List (List (CliffordTGate m))) :=
    (List.range d).map fun t ↦
      (List.finRange chunks.length).map fun s ↦
        sliceBlockLayer ctrl s.1 chunks[s.1] (hnd_chunks s.1 s.2) (hctrl_chunks s.1 s.2) t
  have hrows_len : ∀ r ∈ rows, r.length = chunks.length := by
    intro r hr; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; simp
  have htrans := circuit_matrix_transpose_commute rows chunks.length hrows_len (by
    intro i j hi hj hne r₁ hr₁ r₂ hr₂ g₁ hg₁ g₂ hg₂
    obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hr₁
    obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hr₂
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at hg₁ hg₂
    refine gate_commute_if_wireSet_sub ctrl (hdisj_chunks i j hi hj hne)
      (hctrl_chunks i hi) (hctrl_chunks j hj) ?_ ?_
    · by_cases ht : t₁ = i
      · subst ht; exact Or.inr (sliceBlockLayer_eq_at_s ctrl t₁ _ _ _ hg₁)
      · left; intro q hq
        rcases mem_sliceBlockLayer_wireSet ctrl i _ _ _ t₁ hg₁ hq with ⟨h1, _⟩ | h2
        · exact absurd h1 ht
        · exact h2
    · by_cases ht : t₂ = j
      · subst ht; exact Or.inr (sliceBlockLayer_eq_at_s ctrl t₂ _ _ _ hg₂)
      · left; intro q hq
        rcases mem_sliceBlockLayer_wireSet ctrl j _ _ _ t₂ hg₂ hq with ⟨h1, _⟩ | h2
        · exact absurd h1 ht
        · exact h2)
  have hopt_eval : (cnotFanoutOpt ctrl tgts hnd hctrl).eval (ket x) =
      (LayeredCircuit.appendList ((List.finRange chunks.length).map fun s ↦
        cnotFanoutTree ctrl chunks[s.1] (hnd_chunks s.1 s.2)
          (hctrl_chunks s.1 s.2))).eval (ket x) := by
    have hL : (cnotFanoutOpt ctrl tgts hnd hctrl).eval (ket x) =
        Circuit.eval ((rows.map List.flatten).flatten.map CliffordTGate.toPlacedGate) (ket x) := by
      rw [cnotFanoutOpt, LayeredCircuit.eval_mk]
      congr 2; simp only [rows, List.map_map]; rfl
    rw [hL, Circuit.eval, htrans]
    have hR : ((List.finRange chunks.length).map fun j ↦
          (rows.map fun r ↦ r.getD j.1 []).flatten).flatten =
        ((List.finRange chunks.length).map fun s ↦
          (cnotFanoutTree ctrl chunks[s.1] (hnd_chunks s.1 s.2)
            (hctrl_chunks s.1 s.2)).layers.flatten).flatten := by
      congr 1; refine List.map_congr_left fun s _ ↦ ?_
      have hcap : chunks[s.1].length ≤ fanoutSliceCap d s.1 := by
        have hs' : s.1 < caps.length := by simpa [chunks, takeChunks_length] using s.2
        have := takeChunks_getElem_length_le caps tgts s.1 hs'
        simpa [caps] using this
      rw [← sliceBlockLayer_flatten_eq ctrl d s.1 (hch_len ▸ s.2) chunks[s.1]
        (hnd_chunks s.1 s.2) (hctrl_chunks s.1 s.2) hcap]
      congr 1; simp only [rows, List.map_map]
      refine List.map_congr_left fun t _ ↦ ?_
      simp [Function.comp_apply, List.getD_eq_getElem?_getD, s.2]
    rw [hR]
    have happ_flat : ∀ (Cs : List (LayeredCircuit m)) (ψ : Qubits m),
        (LayeredCircuit.appendList Cs).eval ψ =
          Circuit.eval ((Cs.map fun C ↦ C.layers.flatten).flatten.map
            CliffordTGate.toPlacedGate) ψ := by
      intro Cs
      induction Cs with
      | nil => intro ψ; simp
      | cons C Cs ih =>
        intro ψ
        rw [LayeredCircuit.eval_appendList, List.foldl_cons, ← LayeredCircuit.eval_appendList,
          ih (C.eval ψ)]
        simp only [List.map_cons, List.flatten_cons, List.map_append, Circuit.eval_append]
        have hC : C.eval ψ = Circuit.eval (C.layers.flatten.map CliffordTGate.toPlacedGate) ψ := by
          rcases C with ⟨ls, hd⟩; exact LayeredCircuit.eval_mk ls hd ψ
        rw [hC]
    rw [happ_flat]
    simp only [List.map_map, Function.comp_def, Circuit.eval]
  rw [hopt_eval, LayeredCircuit.eval_appendList]
  have hfold : ∀ (idxs : List (Fin chunks.length)) (y : Fin m → Bool),
      idxs.Nodup → y ctrl = x ctrl →
      (idxs.map fun s ↦ cnotFanoutTree ctrl chunks[s.1] (hnd_chunks s.1 s.2)
          (hctrl_chunks s.1 s.2)).foldl (fun φ C ↦ C.eval φ) (ket y) =
        ket (fun q ↦ if ∃ s ∈ idxs, q ∈ chunks[s.1] then y q ^^ x ctrl else y q) := by
    intro idxs y hind hyc
    induction idxs generalizing y with
    | nil => simp
    | cons s ss ih =>
      obtain ⟨hs_not, hss_nd⟩ := List.nodup_cons.mp hind
      simp only [List.map_cons, List.foldl_cons, cnotFanoutTree_eval_ket]
      have hyc' : fanoutMap ctrl chunks[s.1] y ctrl = x ctrl := by
        simp [fanoutMap_apply, hctrl_chunks s.1 s.2, hyc]
      rw [ih _ hss_nd hyc']
      congr 1; funext q
      by_cases hqs : q ∈ chunks[s.1]
      · have hqss : ¬∃ s' ∈ ss, q ∈ chunks[s'.1] := by
          rintro ⟨s', hs', hqs'⟩
          have hne : s.1 ≠ s'.1 := fun h ↦ hs_not (Fin.ext h ▸ hs')
          exact hdisj_chunks s.1 s'.1 s.2 s'.2 hne q hqs hqs'
        have hex : ∃ s' ∈ s :: ss, q ∈ chunks[s'.1] := ⟨s, List.mem_cons_self .., hqs⟩
        simp only [hqss, hex, ↓reduceIte, fanoutMap_apply, hqs, hyc]
      · have hex : (∃ s' ∈ s :: ss, q ∈ chunks[s'.1]) ↔ ∃ s' ∈ ss, q ∈ chunks[s'.1] := by
          constructor
          · rintro ⟨s', hs', hq'⟩
            rcases List.mem_cons.mp hs' with rfl | hm
            · exact absurd hq' hqs
            · exact ⟨s', hm, hq'⟩
          · rintro ⟨s', hm, hq'⟩; exact ⟨s', List.mem_cons_of_mem _ hm, hq'⟩
        simp only [hex, fanoutMap_apply, hqs, ↓reduceIte]
  rw [hfold (List.finRange chunks.length) x (List.nodup_finRange _) rfl]
  congr 1; funext q
  have hmem : (∃ s ∈ List.finRange chunks.length, q ∈ chunks[s.1]) ↔ q ∈ tgts := by
    conv_rhs => rw [← hflat, List.mem_flatten]
    constructor
    · rintro ⟨s, _, hq⟩; exact ⟨chunks[s.1], List.getElem_mem s.2, hq⟩
    · rintro ⟨B, hB, hq⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      exact ⟨⟨i, hi⟩, List.mem_finRange _, hq⟩
  simp only [fanoutMap_apply, hmem]

theorem cnotFanoutOpt_cnotCount_le {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutOpt ctrl tgts hnd hctrl).cnotCount ≤ 2 * tgts.length := by
  set d := cnotOptDepth tgts.length
  set caps := (List.range d).map (fanoutSliceCap d)
  set chunks := takeChunks caps tgts
  have hsum : tgts.length ≤ caps.sum := by
    have h1 := le_cnotMaxTargets_cnotOptDepth tgts.length
    rw [show caps.sum = (Finset.range d).sum (fanoutSliceCap d) from list_map_range_sum _ d,
      sum_fanoutSliceCap]
    exact h1
  have hflat : chunks.flatten = tgts := takeChunks_flatten caps tgts hsum
  have hch_len : chunks.length = d := by simp [chunks, caps, takeChunks_length]
  have hnd_chunks : ∀ i (hi : i < chunks.length), chunks[i].Nodup := fun i hi ↦
    (List.nodup_flatten.mp (hflat ▸ hnd)).1 chunks[i] (List.getElem_mem hi)
  have hctrl_chunks : ∀ i (hi : i < chunks.length), ctrl ∉ chunks[i] := fun i hi hmem ↦
    hctrl (hflat ▸ List.mem_flatten.mpr ⟨chunks[i], List.getElem_mem hi, hmem⟩)
  have hcount : (cnotFanoutOpt ctrl tgts hnd hctrl).cnotCount =
      ((List.finRange chunks.length).map fun s ↦
        (cnotFanoutTree ctrl chunks[s.1] (hnd_chunks s.1 s.2)
          (hctrl_chunks s.1 s.2)).cnotCount).sum := by
    have htrans_len : ∀ (f : ℕ → Fin chunks.length → List (CliffordTGate m)),
        (((List.range d).map fun t ↦
            ((List.finRange chunks.length).map fun s ↦ f t s).flatten).flatten.filter
              CliffordTGate.isTwoQubit).length =
          ((List.finRange chunks.length).map fun s ↦
            (((List.range d).map fun t ↦ f t s).flatten.filter
              CliffordTGate.isTwoQubit).length).sum := by
      intro f
      have hfilt_flat : ∀ ls : List (List (CliffordTGate m)),
          (ls.flatten.filter CliffordTGate.isTwoQubit).length =
            (ls.map fun l ↦ (l.filter CliffordTGate.isTwoQubit).length).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons l ls ih =>
          simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
            List.sum_cons, ih]
      rw [hfilt_flat, List.map_map]
      have hinner : ((List.range d).map fun t ↦
            (((List.finRange chunks.length).map fun s ↦ f t s).flatten.filter
              CliffordTGate.isTwoQubit).length).sum =
          ((List.range d).map fun t ↦
            ((List.finRange chunks.length).map fun s ↦
              ((f t s).filter CliffordTGate.isTwoQubit).length).sum).sum := by
        congr 1; refine List.map_congr_left fun t _ ↦ ?_
        rw [hfilt_flat, List.map_map]; rfl
      change ((List.range d).map fun t ↦
            (((List.finRange chunks.length).map fun s ↦ f t s).flatten.filter
              CliffordTGate.isTwoQubit).length).sum = _
      rw [hinner]
      have hswap : ∀ (a : List ℕ) (b : List (Fin chunks.length)) (g : ℕ → Fin chunks.length → ℕ),
          (a.map fun t ↦ (b.map fun s ↦ g t s).sum).sum =
            (b.map fun s ↦ (a.map fun t ↦ g t s).sum).sum := by
        intro a b g
        induction a with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, List.sum_cons, iht]
          clear iht
          induction b with
          | nil => simp
          | cons s ss ihs => simp only [List.map_cons, List.sum_cons]; omega
      rw [hswap]
      congr 1; refine List.map_congr_left fun s _ ↦ ?_
      rw [hfilt_flat, List.map_map]; rfl
    rw [LayeredCircuit.cnotCount_eq, cnotFanoutOpt]
    dsimp only
    rw [htrans_len]
    congr 1; refine List.map_congr_left fun s _ ↦ ?_
    have hcap : chunks[s.1].length ≤ fanoutSliceCap d s.1 := by
      have hs' : s.1 < caps.length := by simpa [chunks, takeChunks_length] using s.2
      have := takeChunks_getElem_length_le caps tgts s.1 hs'
      simpa [caps] using this
    rw [sliceBlockLayer_flatten_eq ctrl d s.1 (hch_len ▸ s.2) chunks[s.1]
      (hnd_chunks s.1 s.2) (hctrl_chunks s.1 s.2) hcap, ← LayeredCircuit.cnotCount_eq]
  rw [hcount]
  have hsum_le : ∀ (l : List (Fin chunks.length)) (f g : Fin chunks.length → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hfg
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hfg a (List.mem_cons_self ..)
      have h2 := ih fun x hx ↦ hfg x (List.mem_cons_of_mem _ hx)
      omega
  have hle : ((List.finRange chunks.length).map fun s ↦
        (cnotFanoutTree ctrl chunks[s.1] (hnd_chunks s.1 s.2)
          (hctrl_chunks s.1 s.2)).cnotCount).sum ≤
      ((List.finRange chunks.length).map fun s ↦ 2 * chunks[s.1].length).sum := by
    refine hsum_le _ _ _ fun s _ ↦ ?_
    rw [cnotFanoutTree_cnotCount]
    split_ifs <;> omega
  have hsum_ch : ((List.finRange chunks.length).map fun s ↦ 2 * chunks[s.1].length).sum =
      2 * tgts.length := by
    conv_rhs => rw [← hflat, List.length_flatten]
    have hmap : (List.finRange chunks.length).map (fun s ↦ chunks[s.1].length) =
        chunks.map List.length := by
      apply List.ext_getElem <;> simp
    rw [← hmap]
    have hmul : ∀ l : List (Fin chunks.length),
        (l.map fun s ↦ 2 * chunks[s.1].length).sum =
          2 * (l.map fun s ↦ chunks[s.1].length).sum := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    exact hmul _
  omega

end Papers.arxiv_1812_00954

end

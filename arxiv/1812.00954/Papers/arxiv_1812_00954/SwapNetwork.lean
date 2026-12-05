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

public import Papers.arxiv_1812_00954.SwapReg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B.2 (Part 2): Phase-Incorrect `Swap_n` and Multi-Register `Swap` Networks

This module completes Appendix B.2 (`main.tex:506-590`) of Low, Kliuchnikov, and Schaeffer
(`arXiv:1812.00954`): the `4n`-T phase-incorrect logarithmic-depth `Swap_n` gadget
(`tab:cost_comparison_swap`) and the multi-register `Swap` network routing register `x` to
register `0` (`main.tex:508-523`), in both exact (`≤ 7b(N - 1)` T) and phase-incorrect
(`4b(N - 1)` T) variants.

## Main definitions

* `swapRegPhaseIncorrect`: `4k`-T phase-incorrect `Swap_k` (`tab:cost_comparison_swap`).
* `swapStageCount`, `SwapNetworkWires`, `bitsToNat`: multi-register `Swap` network layout.
* `swapNetworkExact`, `swapNetworkPhaseIncorrect`: exact and phase-incorrect `Swap` networks.

## Main results

* `swapRegPhaseIncorrect_tCount`, `swapRegPhaseIncorrect_depth_le`,
  `swapRegPhaseIncorrect_eval_ket`: `4k` T-gates, depth `≤ D[CNOT_k] + 24`, exact swap up to `±1`.
* `sum_swapStageCount`: `∑_{j=0}^{k-1} c(N, j) = N - 1`.
* `swapNetworkExact_eval_ket`, `swapNetworkPhaseIncorrect_eval_ket`: register `x` routed to `0`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-- Phase-incorrect `4k`-T logarithmic-depth `Swap_k` (`main.tex:581-590`, Table 4 row 3):
replaces the middle `CNOT(ctrl, regB i)` in `k` parallel Margolus Fredkin gates by a single
`cnotFanoutOpt(ctrl, regB)`. Exact T-count `4k`, depth `≤ D[CNOT_k] + 24`. -/
def swapRegPhaseIncorrect {m k : ℕ} (W : SwapRegWires m k) : LayeredCircuit m :=
  let parG (C1 : LayeredCircuit 1) : LayeredCircuit m :=
    LayeredCircuit.parallelList ((List.finRange k).map fun i ↦ C1.mapWires (emb1 (W.regB i))) (by
      rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hq1 hq2
      obtain ⟨a, _, rfl⟩ := hq1
      obtain ⟨b, _, hb⟩ := hq2
      simp only [emb1_apply] at hb
      exact hij (W.injB hb.symm))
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
  LayeredCircuit.appendList
    [layerCNOT_BA, parG gateGInvCircuit, layerCNOT_AB, parG gateGInvCircuit,
     cnotFanoutOpt W.ctrl (List.ofFn W.regB) W.regB_list_nodup W.ctrl_not_mem_regB,
     parG gateGCircuit, layerCNOT_AB, parG gateGCircuit, layerCNOT_BA]

theorem swapRegPhaseIncorrect_tCount {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegPhaseIncorrect W).tCount = 4 * k := by
  simp only [swapRegPhaseIncorrect, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_ofLayer, LayeredCircuit.tCount_parallelList,
    List.map_map, Function.comp_def, LayeredCircuit.tCount_mapWires, gateGCircuit_tCount,
    gateGInvCircuit_tCount, cnotFanoutOpt_tCount]
  have h0 : ∀ l : List (CliffordTGate m), (∀ g ∈ l, g.isT = false) →
      (l.filter CliffordTGate.isT).length = 0 := fun l hl ↦ by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg; simp [hl g hg]
  have hsum : ((List.finRange k).map fun _ ↦ (1 : ℕ)).sum = k := by simp
  rw [h0 _ (fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl),
    h0 _ (fun g hg ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl), hsum]
  omega

theorem swapRegPhaseIncorrect_depth_le {m k : ℕ} (W : SwapRegWires m k) :
    (swapRegPhaseIncorrect W).depth ≤ cnotOptDepth k + 24 := by
  simp only [swapRegPhaseIncorrect, LayeredCircuit.depth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.depth_ofLayer]
  have hp1 : ∀ h, (LayeredCircuit.parallelList
      ((List.finRange k).map fun i ↦ gateGInvCircuit.mapWires (emb1 (W.regB i))) h).depth ≤ 5 :=
    fun h ↦ LayeredCircuit.depth_parallelList _ h 5 fun C hC ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC; simp [gateGInvCircuit_depth]
  have hp2 : ∀ h, (LayeredCircuit.parallelList
      ((List.finRange k).map fun i ↦ gateGCircuit.mapWires (emb1 (W.regB i))) h).depth ≤ 5 :=
    fun h ↦ LayeredCircuit.depth_parallelList _ h 5 fun C hC ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC; simp [gateGCircuit_depth]
  have hf := cnotFanoutOpt_depth_le W.ctrl (List.ofFn W.regB) W.regB_list_nodup W.ctrl_not_mem_regB
  rw [List.length_ofFn] at hf
  have h1 := hp1 (by
    rw [List.pairwise_map]
    refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
    rw [Finset.disjoint_left]; intro q hq1 hq2
    rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hq1 hq2
    obtain ⟨a, _, rfl⟩ := hq1; obtain ⟨b, _, hb⟩ := hq2
    simp only [emb1_apply] at hb; exact hij (W.injB hb.symm))
  have h2 := hp2 (by
    rw [List.pairwise_map]
    refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
    rw [Finset.disjoint_left]; intro q hq1 hq2
    rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hq1 hq2
    obtain ⟨a, _, rfl⟩ := hq1; obtain ⟨b, _, hb⟩ := hq2
    simp only [emb1_apply] at hb; exact hij (W.injB hb.symm))
  omega

theorem swapRegPhaseIncorrect_eval_ket {m k : ℕ} (W : SwapRegWires m k) (x : Fin m → Bool) :
    (swapRegPhaseIncorrect W).eval (ket x) =
      (∏ i : Fin k, if x W.ctrl && x (W.regA i) && x (W.regB i) then (-1 : ℂ) else 1) •
        ket (swapRegsMap W.ctrl W.regA W.regB x) := by
  have hmat : (swapRegPhaseIncorrect W).matrix =
      (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
        phaseIncorrectFredkinCircuit.mapWires (W.emb3_triple i))).matrix := by
    have hpwBA : ((List.finRange k).map fun i ↦
        CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm).Pairwise
        (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
      · exact hij (W.injB h)
      · exact W.disjAB j i h.symm
      · exact W.disjAB i j h
      · exact hij (W.injA h)
    have hpwAB : ((List.finRange k).map fun i ↦
        CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)).Pairwise
        (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
      · exact hij (W.injA h)
      · exact W.disjAB i j h
      · exact W.disjAB j i h.symm
      · exact hij (W.injB h)
    have hstage_eq : (swapRegPhaseIncorrect W).matrix =
        (LayeredCircuit.appendList
          [LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm) hpwBA,
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGInvCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)) hpwAB,
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGInvCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              LayeredCircuit.single (CliffordTGate.cnot W.ctrl (W.regB i) (W.ctrlB i))),
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)) hpwAB,
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm) hpwBA]).matrix := by
      have hpar_eq_app : ∀ (Cs : List (LayeredCircuit m))
          (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)),
          (LayeredCircuit.parallelList Cs hCs).matrix = (LayeredCircuit.appendList Cs).matrix := by
        intro Cs hCs
        induction Cs with
        | nil => simp [LayeredCircuit.matrix_parallelList]
        | cons C Cs ih =>
          rw [LayeredCircuit.matrix_parallelList, List.foldr_cons, LayeredCircuit.appendList_cons,
            LayeredCircuit.matrix_append, ← ih (List.pairwise_cons.mp hCs).2,
            LayeredCircuit.matrix_parallelList]
      have hfan_eq : (cnotFanoutOpt W.ctrl (List.ofFn W.regB) W.regB_list_nodup
            W.ctrl_not_mem_regB).matrix =
          (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
            LayeredCircuit.single (CliffordTGate.cnot W.ctrl (W.regB i) (W.ctrlB i)))).matrix := by
        apply Subtype.ext; ext y z
        rw [← LayeredCircuit.eval_ket_apply, ← LayeredCircuit.eval_ket_apply,
          cnotFanoutOpt_eval_ket]
        have happ_fan : (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
            LayeredCircuit.single (CliffordTGate.cnot W.ctrl (W.regB i) (W.ctrlB i)))).eval
            (ket z) = ket (fanoutMap W.ctrl (List.ofFn W.regB) z) := by
          have hgen : ∀ (l : List (Fin k)), l.Nodup → ∀ w : Fin m → Bool,
              (LayeredCircuit.appendList (l.map fun i ↦
                LayeredCircuit.single (CliffordTGate.cnot W.ctrl (W.regB i) (W.ctrlB i)))).eval
                (ket w) = ket (fanoutMap W.ctrl (l.map W.regB) w) := by
            intro l hnd w
            induction l generalizing w with
            | nil =>
              simp only [List.map_nil, LayeredCircuit.appendList_nil, LayeredCircuit.eval_empty]
              congr 1; funext q; simp
            | cons i is ih =>
              obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, LayeredCircuit.appendList_cons, LayeredCircuit.eval_append,
                LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket]
              rw [ih his_nd]
              congr 1; funext q
              simp only [fanoutMap_apply, List.mem_cons,
                Function.update_of_ne (W.ctrlB i)]
              by_cases hqi : q = W.regB i
              · subst hqi
                have hn : W.regB i ∉ is.map W.regB := by
                  intro hm; obtain ⟨j, hj, hji⟩ := List.mem_map.mp hm
                  exact hi_not (W.injB hji ▸ hj)
                simp [hn]
              · simp [hqi]
          have hofFn : List.ofFn W.regB = (List.finRange k).map W.regB := by
            apply List.ext_getElem <;> simp
          rw [hofFn]
          exact hgen (List.finRange k) (List.nodup_finRange k) z
        rw [happ_fan]
      simp only [swapRegPhaseIncorrect, LayeredCircuit.appendList_nil,
        LayeredCircuit.appendList_cons, LayeredCircuit.matrix_append, hpar_eq_app, hfan_eq]
    rw [hstage_eq]
    let stepCirc (s : Fin 9) (i : Fin k) : LayeredCircuit m :=
      match s with
      | ⟨0, _⟩ =>
          LayeredCircuit.single (CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm)
      | ⟨1, _⟩ => gateGInvCircuit.mapWires (emb1 (W.regB i))
      | ⟨2, _⟩ => LayeredCircuit.single (CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
      | ⟨3, _⟩ => gateGInvCircuit.mapWires (emb1 (W.regB i))
      | ⟨4, _⟩ => LayeredCircuit.single (CliffordTGate.cnot W.ctrl (W.regB i) (W.ctrlB i))
      | ⟨5, _⟩ => gateGCircuit.mapWires (emb1 (W.regB i))
      | ⟨6, _⟩ => LayeredCircuit.single (CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i))
      | ⟨7, _⟩ => gateGCircuit.mapWires (emb1 (W.regB i))
      | ⟨8, _⟩ =>
          LayeredCircuit.single (CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm)
    let rows : List (List (List (CliffordTGate m))) :=
      (List.finRange 9).map fun s ↦ (List.finRange k).map fun i ↦ (stepCirc s i).layers.flatten
    have hrows_len : ∀ r ∈ rows, r.length = k := by
      intro r hr; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr; simp
    have htrans := circuit_matrix_transpose_commute rows k hrows_len (by
      intro i j hi hj hne r₁ hr₁ r₂ hr₂ g₁ hg₁ g₂ hg₂
      obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨s₂, _, rfl⟩ := List.mem_map.mp hr₂
      simp only [List.getElem_map, List.getElem_finRange] at hg₁ hg₂
      have hdisj_B : ∀ q ∈ [W.regA ⟨i, hi⟩, W.regB ⟨i, hi⟩],
          q ∉ [W.regA ⟨j, hj⟩, W.regB ⟨j, hj⟩] := by
        intro q hq1 hq2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1 hq2
        rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
        · exact hne (congrArg Fin.val (W.injA h))
        · exact W.disjAB ⟨i, hi⟩ ⟨j, hj⟩ h
        · exact W.disjAB ⟨j, hj⟩ ⟨i, hi⟩ h.symm
        · exact hne (congrArg Fin.val (W.injB h))
      have hsub : ∀ (s : Fin 9) (idx : Fin k) (g : CliffordTGate m),
          g ∈ (stepCirc s idx).layers.flatten →
          (∀ q ∈ g.wireSet, q ∈ [W.regA idx, W.regB idx]) ∨
            ∃ t ∈ [W.regA idx, W.regB idx], ∃ h, g = CliffordTGate.cnot W.ctrl t h := by
        intro s idx g hg
        fin_cases s
        · left
          have : g = CliffordTGate.cnot (W.regB idx) (W.regA idx) (W.disjAB idx idx).symm := by
            simpa [stepCirc, LayeredCircuit.layers_single] using hg
          subst this; intro q hq; simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert,
            Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> simp
        · left; intro q hq
          have hqW : q ∈ (gateGInvCircuit.mapWires (emb1 (W.regB idx))).wireSet :=
            LayeredCircuit.mem_wireSet_iff.mpr ⟨g, hg, hq⟩
          rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hqW
          obtain ⟨_, _, rfl⟩ := hqW; simp
        · left; have : g = CliffordTGate.cnot (W.regA idx) (W.regB idx) (W.disjAB idx idx) := by
            simpa [stepCirc, LayeredCircuit.layers_single] using hg
          subst this; intro q hq; simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert,
            Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> simp
        · left; intro q hq
          have hqW : q ∈ (gateGInvCircuit.mapWires (emb1 (W.regB idx))).wireSet :=
            LayeredCircuit.mem_wireSet_iff.mpr ⟨g, hg, hq⟩
          rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hqW
          obtain ⟨_, _, rfl⟩ := hqW; simp
        · right; have : g = CliffordTGate.cnot W.ctrl (W.regB idx) (W.ctrlB idx) := by
            simpa [stepCirc, LayeredCircuit.layers_single] using hg
          exact ⟨W.regB idx, by simp, W.ctrlB idx, this⟩
        · left; intro q hq
          have hqW : q ∈ (gateGCircuit.mapWires (emb1 (W.regB idx))).wireSet :=
            LayeredCircuit.mem_wireSet_iff.mpr ⟨g, hg, hq⟩
          rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hqW
          obtain ⟨_, _, rfl⟩ := hqW; simp
        · left; have : g = CliffordTGate.cnot (W.regA idx) (W.regB idx) (W.disjAB idx idx) := by
            simpa [stepCirc, LayeredCircuit.layers_single] using hg
          subst this; intro q hq; simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert,
            Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> simp
        · left; intro q hq
          have hqW : q ∈ (gateGCircuit.mapWires (emb1 (W.regB idx))).wireSet :=
            LayeredCircuit.mem_wireSet_iff.mpr ⟨g, hg, hq⟩
          rw [LayeredCircuit.wireSet_mapWires, Finset.mem_map] at hqW
          obtain ⟨_, _, rfl⟩ := hqW; simp
        · left
          have : g = CliffordTGate.cnot (W.regB idx) (W.regA idx) (W.disjAB idx idx).symm := by
            simpa [stepCirc, LayeredCircuit.layers_single] using hg
          subst this; intro q hq; simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert,
            Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> simp
      exact gate_commute_if_wireSet_sub W.ctrl hdisj_B
        (by simp [W.ctrlA, W.ctrlB]) (by simp [W.ctrlA, W.ctrlB])
        (hsub s₁ ⟨i, hi⟩ g₁ hg₁) (hsub s₂ ⟨j, hj⟩ g₂ hg₂))
    have happ_mat : ∀ Cs : List (LayeredCircuit m),
        (LayeredCircuit.appendList Cs).matrix =
          Circuit.matrix ((Cs.map fun C ↦ C.layers.flatten).flatten.map
            CliffordTGate.toPlacedGate) := by
      intro Cs; induction Cs with
      | nil => simp
      | cons C Cs ih =>
        rw [LayeredCircuit.appendList_cons, LayeredCircuit.matrix_append, ih,
          LayeredCircuit.matrix_eq]
        simp [Circuit.matrix_append]
    have hL_eq : (LayeredCircuit.appendList
          [LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm) hpwBA,
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGInvCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)) hpwAB,
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGInvCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              LayeredCircuit.single (CliffordTGate.cnot W.ctrl (W.regB i) (W.ctrlB i))),
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regA i) (W.regB i) (W.disjAB i i)) hpwAB,
           LayeredCircuit.appendList ((List.finRange k).map fun i ↦
              gateGCircuit.mapWires (emb1 (W.regB i))),
           LayeredCircuit.ofLayer ((List.finRange k).map fun i ↦
              CliffordTGate.cnot (W.regB i) (W.regA i) (W.disjAB i i).symm) hpwBA]).matrix =
        Circuit.matrix ((rows.map List.flatten).flatten.map CliffordTGate.toPlacedGate) := by
      rw [happ_mat]
      congr 2
      have hfin9 : List.finRange 9 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
           ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
      have hflat_single : ∀ (f : Fin k → CliffordTGate m),
          ((List.finRange k).map fun i ↦ (LayeredCircuit.single (f i)).layers.flatten).flatten =
            (List.finRange k).map f := fun f ↦ by
        simp only [LayeredCircuit.layers_single, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        have : ∀ l : List (Fin k), (l.map fun i ↦ [f i]).flatten = l.map f := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
        exact this _
      have hflat_app : ∀ (f : Fin k → LayeredCircuit m),
          (LayeredCircuit.appendList ((List.finRange k).map f)).layers.flatten =
            ((List.finRange k).map fun i ↦ (f i).layers.flatten).flatten := by
        intro f
        have : ∀ l : List (Fin k),
            (LayeredCircuit.appendList (l.map f)).layers.flatten =
              (l.map fun i ↦ (f i).layers.flatten).flatten := by
          intro l; induction l with
          | nil => simp [LayeredCircuit.layers_empty]
          | cons a as ih =>
            simp only [List.map_cons, LayeredCircuit.appendList_cons, LayeredCircuit.layers_append,
              List.flatten_append, List.flatten_cons, ih]
        exact this _
      simp only [rows, hfin9, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, stepCirc, hflat_single, hflat_app, LayeredCircuit.layers_ofLayer]
    have hR_eq : Circuit.matrix (((List.finRange k).map fun j ↦
          (rows.map fun r ↦ r.getD j.1 []).flatten).flatten.map CliffordTGate.toPlacedGate) =
        (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
          phaseIncorrectFredkinCircuit.mapWires (W.emb3_triple i))).matrix := by
      rw [happ_mat]
      congr 2; simp only [List.map_map]; congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      have hfin9 : List.finRange 9 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
           ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
      have hflat_map : ∀ {a b : ℕ} (e : Fin a ↪ Fin b) (C : LayeredCircuit a),
          (C.mapWires e).layers.flatten = C.layers.flatten.map (CliffordTGate.mapWires e) := by
        intro a b e C
        rw [LayeredCircuit.layers_mapWires]
        induction C.layers with
        | nil => rfl
        | cons L ls ih =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
      have hmap_comp : ∀ (C1 : LayeredCircuit 1),
          (C1.mapWires (emb1 (2 : Fin 3))).layers.flatten.map
            (CliffordTGate.mapWires (W.emb3_triple i)) =
          (C1.mapWires (emb1 (W.regB i))).layers.flatten := fun C1 ↦ by
        rw [hflat_map, hflat_map, List.map_map]
        refine List.map_congr_left fun g _ ↦ ?_
        cases g with
        | cnot a b hab => exfalso; exact hab (by rw [Fin.eq_zero a, Fin.eq_zero b])
        | _ => simp
      simp only [rows, hfin9, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem (show i.1 < (List.finRange k).length by simp),
        Option.map_some, Option.getD_some, List.getElem_finRange, List.flatten_cons,
        List.flatten_nil, List.append_nil, stepCirc, Function.comp_apply,
        LayeredCircuit.layers_single]
      rw [hflat_map (W.emb3_triple i) phaseIncorrectFredkinCircuit,
        phaseIncorrectFredkinCircuit_layers_flatten]
      simp only [List.map_append, List.map_cons, List.map_nil, hmap_comp,
        CliffordTGate.mapWires_cnot, SwapRegWires.emb3_triple_zero, SwapRegWires.emb3_triple_one,
        SwapRegWires.emb3_triple_two, List.append_assoc, Fin.cast_mk, Fin.eta]
    rw [hL_eq, htrans, hR_eq]
  have heval_eq : (swapRegPhaseIncorrect W).eval (ket x) =
      (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
        phaseIncorrectFredkinCircuit.mapWires (W.emb3_triple i))).eval (ket x) := by
    ext y; rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.eval_ket_apply, hmat]
  rw [heval_eq, LayeredCircuit.eval_appendList]
  have hfold : ∀ (idxs : List (Fin k)), idxs.Nodup → ∀ y : Fin m → Bool,
      (idxs.map fun i ↦ phaseIncorrectFredkinCircuit.mapWires (W.emb3_triple i)).foldl
        (fun φ C ↦ C.eval φ) (ket y) =
      (idxs.map fun i ↦ if y W.ctrl && y (W.regA i) && y (W.regB i) then (-1 : ℂ) else 1).prod •
        ket (fun q ↦ if y W.ctrl then
          if hA : ∃ i ∈ idxs, W.regA i = q then y (W.regB hA.choose)
          else if hB : ∃ i ∈ idxs, W.regB i = q then y (W.regA hB.choose)
          else y q else y q) := by
    intro idxs hnd y
    induction idxs generalizing y with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldl_cons, List.prod_cons]
      rw [LayeredCircuit.eval_mapWires_ket_of_phased phaseIncorrectFredkinCircuit_eval_ket y]
      have hfold_smul : ∀ (Cs : List (LayeredCircuit m)) (c : ℂ) (φ : Qubits m),
          Cs.foldl (fun ψ C ↦ C.eval ψ) (c • φ) = c • Cs.foldl (fun ψ C ↦ C.eval ψ) φ := by
        intro Cs c φ; induction Cs generalizing φ with
        | nil => rfl
        | cons C Cs ihc => simp only [List.foldl_cons, map_smul, ihc]
      rw [hfold_smul, ih his_nd, smul_smul]
      set yLoc : Fin 3 → Bool :=
        if (y ∘ W.emb3_triple i) 0 then
          Function.update (Function.update (y ∘ W.emb3_triple i) 1 ((y ∘ W.emb3_triple i) 2)) 2
            ((y ∘ W.emb3_triple i) 1)
        else y ∘ W.emb3_triple i
      set y' := glue (W.emb3_triple i) yLoc y
      have hy'_c : y' W.ctrl = y W.ctrl := by
        have h0 := congrFun (glue_comp (W.emb3_triple i) yLoc y) 0
        simp only [Function.comp_apply, SwapRegWires.emb3_triple_zero] at h0
        change glue (W.emb3_triple i) yLoc y W.ctrl = y W.ctrl
        rw [h0]; simp only [yLoc]; split_ifs <;> simp [Function.update]
      have hy'_off : ∀ j ∈ is, y' (W.regA j) = y (W.regA j) ∧ y' (W.regB j) = y (W.regB j) := by
        intro j hj
        have hji : j ≠ i := fun h ↦ hi_not (h ▸ hj)
        have hA_off : ∀ t : Fin 3, W.emb3_triple i t ≠ W.regA j := fun t ↦ by
          fin_cases t
          · simpa using W.ctrlA j
          · simp only [Fin.mk_one, SwapRegWires.emb3_triple_one]
            exact fun h ↦ hji (W.injA h.symm)
          · simp only [Fin.reduceFinMk, SwapRegWires.emb3_triple_two]
            exact (W.disjAB j i).symm
        have hB_off : ∀ t : Fin 3, W.emb3_triple i t ≠ W.regB j := fun t ↦ by
          fin_cases t
          · simpa using W.ctrlB j
          · simp only [Fin.mk_one, SwapRegWires.emb3_triple_one]
            exact W.disjAB i j
          · simp only [Fin.reduceFinMk, SwapRegWires.emb3_triple_two]
            exact fun h ↦ hji (W.injB h.symm)
        exact ⟨agreeOff_glue (W.emb3_triple i) _ y (W.regA j) hA_off,
          agreeOff_glue (W.emb3_triple i) _ y (W.regB j) hB_off⟩
      have hsc : (if (y ∘ W.emb3_triple i) 0 && (y ∘ W.emb3_triple i) 1 && (y ∘ W.emb3_triple i) 2
            then (-1 : ℂ) else 1) *
          (is.map fun j ↦
            if y' W.ctrl && y' (W.regA j) && y' (W.regB j) then (-1 : ℂ) else 1).prod =
          (if y W.ctrl && y (W.regA i) && y (W.regB i) then (-1 : ℂ) else 1) *
          (is.map fun j ↦
            if y W.ctrl && y (W.regA j) && y (W.regB j) then (-1 : ℂ) else 1).prod := by
        congr 1
        · simp [Function.comp_apply]
        · congr 1; refine List.map_congr_left fun j hj ↦ ?_
          rw [hy'_c, (hy'_off j hj).1, (hy'_off j hj).2]
      rw [hsc]; congr 2; funext q
      rw [hy'_c]
      by_cases hyc : y W.ctrl
      · simp only [hyc, ↓reduceIte]
        by_cases hqAi : q = W.regA i
        · subst hqAi
          have hnAis : ¬∃ j ∈ is, W.regA j = W.regA i := fun ⟨j, hj, h⟩ ↦ hi_not (W.injA h ▸ hj)
          have hnBis : ¬∃ j ∈ is, W.regB j = W.regA i := fun ⟨j, _, h⟩ ↦ W.disjAB i j h.symm
          have hA1 : ∃ j ∈ i :: is, W.regA j = W.regA i := ⟨i, List.mem_cons_self .., rfl⟩
          have hc1 : hA1.choose = i := W.injA hA1.choose_spec.2
          simp only [hnAis, hnBis, hA1, hc1, ↓reduceDIte]
          have h1 := congrFun (glue_comp (W.emb3_triple i) yLoc y) 1
          simp only [Function.comp_apply, SwapRegWires.emb3_triple_one] at h1
          change glue (W.emb3_triple i) yLoc y (W.regA i) = y (W.regB i)
          rw [h1]; simp [yLoc, hyc, Function.update]
        · by_cases hqBi : q = W.regB i
          · subst hqBi
            have hnAis : ¬∃ j ∈ is, W.regA j = W.regB i := fun ⟨j, _, h⟩ ↦ W.disjAB j i h
            have hnBis : ¬∃ j ∈ is, W.regB j = W.regB i := fun ⟨j, hj, h⟩ ↦ hi_not (W.injB h ▸ hj)
            have hnA1 : ¬∃ j ∈ i :: is, W.regA j = W.regB i := fun ⟨j, _, h⟩ ↦ W.disjAB j i h
            have hB1 : ∃ j ∈ i :: is, W.regB j = W.regB i := ⟨i, List.mem_cons_self .., rfl⟩
            have hc1 : hB1.choose = i := W.injB hB1.choose_spec.2
            simp only [hnAis, hnBis, hnA1, hB1, hc1, ↓reduceDIte]
            have h2 := congrFun (glue_comp (W.emb3_triple i) yLoc y) 2
            simp only [Function.comp_apply, SwapRegWires.emb3_triple_two] at h2
            change glue (W.emb3_triple i) yLoc y (W.regB i) = y (W.regA i)
            rw [h2]; simp [yLoc, hyc]
          · by_cases hqAis : ∃ j ∈ is, W.regA j = q
            · obtain ⟨j, hj, rfl⟩ := hqAis
              have h1 : ∃ l ∈ is, W.regA l = W.regA j := ⟨j, hj, rfl⟩
              have h2 : ∃ l ∈ i :: is, W.regA l = W.regA j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
              have hc1 : h1.choose = j := W.injA h1.choose_spec.2
              have hc2 : h2.choose = j := W.injA h2.choose_spec.2
              simp only [h1, h2, hc1, hc2, ↓reduceDIte, (hy'_off j hj).2]
            · by_cases hqBis : ∃ j ∈ is, W.regB j = q
              · obtain ⟨j, hj, rfl⟩ := hqBis
                have hnA2 : ¬∃ l ∈ i :: is, W.regA l = W.regB j :=
                  fun ⟨l, _, h⟩ ↦ W.disjAB l j h
                have h1 : ∃ l ∈ is, W.regB l = W.regB j := ⟨j, hj, rfl⟩
                have h2 : ∃ l ∈ i :: is, W.regB l = W.regB j := ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
                have hc1 : h1.choose = j := W.injB h1.choose_spec.2
                have hc2 : h2.choose = j := W.injB h2.choose_spec.2
                simp only [hqAis, hnA2, h1, h2, hc1, hc2, ↓reduceDIte, (hy'_off j hj).1]
              · have hnA2 : ¬∃ l ∈ i :: is, W.regA l = q := by
                  rintro ⟨l, hl, rfl⟩; rcases List.mem_cons.mp hl with rfl | hm
                  · exact hqAi rfl
                  · exact hqAis ⟨l, hm, rfl⟩
                have hnB2 : ¬∃ l ∈ i :: is, W.regB l = q := by
                  rintro ⟨l, hl, rfl⟩; rcases List.mem_cons.mp hl with rfl | hm
                  · exact hqBi rfl
                  · exact hqBis ⟨l, hm, rfl⟩
                simp only [hqAis, hqBis, hnA2, hnB2, ↓reduceDIte]
                by_cases hqc : q = W.ctrl
                · subst hqc; exact hy'_c
                · exact agreeOff_glue (W.emb3_triple i) _ y q fun t ↦ by
                    fin_cases t
                    · simpa using fun h ↦ hqc h.symm
                    · simp only [Fin.mk_one, SwapRegWires.emb3_triple_one]
                      exact fun h ↦ hqAi h.symm
                    · simp only [Fin.reduceFinMk, SwapRegWires.emb3_triple_two]
                      exact fun h ↦ hqBi h.symm
      · simp only [hyc, Bool.false_eq_true, ↓reduceIte]
        have heq : y' = y := by
          have h0 : (y ∘ W.emb3_triple i) 0 = false := by simp [hyc]
          simp only [y', yLoc, h0, Bool.false_eq_true, ↓reduceIte]
          exact glue_comp_of_agreeOff (AgreeOff.refl _ _)
        rw [heq]
  rw [hfold (List.finRange k) (List.nodup_finRange k) x]
  congr 1
  congr 1; funext q
  by_cases hxc : x W.ctrl
  · simp only [swapRegsMap_apply, hxc, ↓reduceIte]
    by_cases hqA : ∃ i : Fin k, W.regA i = q
    · obtain ⟨i, rfl⟩ := hqA
      have h1 : ∃ j ∈ List.finRange k, W.regA j = W.regA i := ⟨i, List.mem_finRange i, rfl⟩
      have h2 : ∃ j : Fin k, W.regA j = W.regA i := ⟨i, rfl⟩
      simp only [h1, h2, ↓reduceDIte, W.injA h1.choose_spec.2, W.injA h2.choose_spec]
    · by_cases hqB : ∃ i : Fin k, W.regB i = q
      · obtain ⟨i, rfl⟩ := hqB
        have hnA : ¬∃ j ∈ List.finRange k, W.regA j = W.regB i := fun ⟨j, _, h⟩ ↦ hqA ⟨j, h⟩
        have h1 : ∃ j ∈ List.finRange k, W.regB j = W.regB i := ⟨i, List.mem_finRange i, rfl⟩
        have h2 : ∃ j : Fin k, W.regB j = W.regB i := ⟨i, rfl⟩
        simp only [hnA, hqA, h1, h2, ↓reduceDIte, W.injB h1.choose_spec.2, W.injB h2.choose_spec]
      · have hnA : ¬∃ j ∈ List.finRange k, W.regA j = q := fun ⟨j, _, h⟩ ↦ hqA ⟨j, h⟩
        have hnB : ¬∃ j ∈ List.finRange k, W.regB j = q := fun ⟨j, _, h⟩ ↦ hqB ⟨j, h⟩
        simp only [hnA, hqA, hnB, hqB, ↓reduceDIte]
  · simp [swapRegsMap_apply, hxc]

/-! ### Multi-register `Swap` network (`main.tex:508-523`) -/

/-- Number of register pairs swapped at stage `j` of the `N`-register `Swap` network
(`main.tex:522`): `c(N, j) = ⌊(N - 1)/2^{j+1} + 1/2⌋ = (N - 1 + 2^j) / 2^{j+1}`. -/
@[expose] def swapStageCount (N j : ℕ) : ℕ :=
  (N - 1 + 2 ^ j) / 2 ^ (j + 1)

/-- Exact total pair count across all `k` stages (`main.tex:522`):
`∑_{j=0}^{k-1} c(N, j) = N - 1` whenever `1 ≤ N ≤ 2^k`. -/
theorem sum_swapStageCount {k N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ 2 ^ k) :
    (Finset.range k).sum (swapStageCount N) = N - 1 := by
  induction k generalizing N with
  | zero =>
    simp only [pow_zero] at hNk
    have : N = 1 := by omega
    subst this; simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have h0 : swapStageCount N 0 = N / 2 := by
      simp only [swapStageCount, pow_zero, zero_add, pow_one]; omega
    have hstep : ∀ j, swapStageCount N (j + 1) = swapStageCount ((N + 1) / 2) j := fun j ↦ by
      simp only [swapStageCount]
      have hpow : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      have hpow' : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      rw [hpow, hpow', ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have hN0_ge : 1 ≤ (N + 1) / 2 := by omega
    have hN0_le : (N + 1) / 2 ≤ 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hsum : (Finset.range k).sum (fun j ↦ swapStageCount N (j + 1)) =
        (Finset.range k).sum (swapStageCount ((N + 1) / 2)) :=
      Finset.sum_congr rfl fun j _ ↦ hstep j
    rw [h0, hsum, ih hN0_ge hN0_le]
    omega

/-- Wire layout for an `N`-register, `b`-qubit-wide `Swap` network controlled by `k` index
qubits. -/
structure SwapNetworkWires (m k N b : ℕ) where
  /-- Index qubits `x_0, ..., x_{k-1}` (LSB first). -/
  idx : Fin k → Fin m
  /-- Data registers `regs r i` for register `r : Fin N` and bit `i : Fin b`. -/
  regs : Fin N → Fin b → Fin m
  /-- Index wires are distinct. -/
  injIdx : Function.Injective idx
  /-- Data register wires are pairwise distinct. -/
  injRegs : ∀ r₁ i₁ r₂ i₂, regs r₁ i₁ = regs r₂ i₂ → r₁ = r₂ ∧ i₁ = i₂
  /-- Index wires are disjoint from data register wires. -/
  disjIdxRegs : ∀ j r i, idx j ≠ regs r i

namespace SwapNetworkWires

variable {m k N b : ℕ} (W : SwapNetworkWires m k N b)

/-- Stage-`j` pairwise register swap wire bundle on `b * c(N, j)` qubit pairs. -/
@[expose] def stageWires (j : Fin k) : SwapRegWires m (swapStageCount N j.1 * b) where
  ctrl := W.idx j
  regA := fun p ↦
    let t := p.1 / b
    let bit := p.1 % b
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
      have := p.2; simp [hb0] at this
    have ht : t < swapStageCount N j.1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (mul_comm _ _))
    have hlt : t * 2 ^ (j.1 + 1) < N := by
      have hmul : (t + 1) * 2 ^ (j.1 + 1) ≤ N - 1 + 2 ^ j.1 := by
        calc (t + 1) * 2 ^ (j.1 + 1) ≤ swapStageCount N j.1 * 2 ^ (j.1 + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
          _ ≤ N - 1 + 2 ^ j.1 := Nat.div_mul_le_self _ _
      have hpow : 2 ^ (j.1 + 1) = 2 * 2 ^ j.1 := by ring
      have hNpos : 1 ≤ N := by
        by_contra h0; push Not at h0
        have : N = 0 := by omega
        subst this; simp only [swapStageCount, Nat.zero_sub, zero_add] at ht
        have : 2 ^ j.1 < 2 ^ (j.1 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [Nat.div_eq_of_lt this] at ht
        exact Nat.not_lt_zero _ ht
      have hmul' : t * 2 ^ (j.1 + 1) + 2 ^ (j.1 + 1) = (t + 1) * 2 ^ (j.1 + 1) := by ring
      omega
    W.regs ⟨t * 2 ^ (j.1 + 1), hlt⟩ ⟨bit, Nat.mod_lt _ hb⟩
  regB := fun p ↦
    let t := p.1 / b
    let bit := p.1 % b
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
      have := p.2; simp [hb0] at this
    have ht : t < swapStageCount N j.1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (mul_comm _ _))
    have hlt : t * 2 ^ (j.1 + 1) + 2 ^ j.1 < N := by
      have hmul : (t + 1) * 2 ^ (j.1 + 1) ≤ N - 1 + 2 ^ j.1 := by
        calc (t + 1) * 2 ^ (j.1 + 1) ≤ swapStageCount N j.1 * 2 ^ (j.1 + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
          _ ≤ N - 1 + 2 ^ j.1 := Nat.div_mul_le_self _ _
      have hpow : 2 ^ (j.1 + 1) = 2 * 2 ^ j.1 := by ring
      have hNpos : 1 ≤ N := by
        by_contra h0; push Not at h0
        have : N = 0 := by omega
        subst this; simp only [swapStageCount, Nat.zero_sub, zero_add] at ht
        have : 2 ^ j.1 < 2 ^ (j.1 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [Nat.div_eq_of_lt this] at ht
        exact Nat.not_lt_zero _ ht
      have hmul' : t * 2 ^ (j.1 + 1) + 2 ^ (j.1 + 1) = (t + 1) * 2 ^ (j.1 + 1) := by ring
      omega
    W.regs ⟨t * 2 ^ (j.1 + 1) + 2 ^ j.1, hlt⟩ ⟨bit, Nat.mod_lt _ hb⟩
  injA := fun p₁ p₂ h ↦ by
    obtain ⟨hr, hb⟩ := W.injRegs _ _ _ _ h
    have hr' : p₁.1 / b * 2 ^ (j.1 + 1) = p₂.1 / b * 2 ^ (j.1 + 1) := congrArg Fin.val hr
    have hb' : p₁.1 % b = p₂.1 % b := congrArg Fin.val hb
    have hdiv : p₁.1 / b = p₂.1 / b := Nat.eq_of_mul_eq_mul_right (by positivity) hr'
    exact Fin.ext (by rw [← Nat.div_add_mod p₁.1 b, ← Nat.div_add_mod p₂.1 b, hdiv, hb'])
  injB := fun p₁ p₂ h ↦ by
    obtain ⟨hr, hb⟩ := W.injRegs _ _ _ _ h
    have hr' : p₁.1 / b * 2 ^ (j.1 + 1) + 2 ^ j.1 = p₂.1 / b * 2 ^ (j.1 + 1) + 2 ^ j.1 :=
      congrArg Fin.val hr
    have hb' : p₁.1 % b = p₂.1 % b := congrArg Fin.val hb
    have hpos : 0 < 2 ^ (j.1 + 1) := by positivity
    have hdiv : p₁.1 / b = p₂.1 / b := Nat.eq_of_mul_eq_mul_right hpos (by omega)
    exact Fin.ext (by rw [← Nat.div_add_mod p₁.1 b, ← Nat.div_add_mod p₂.1 b, hdiv, hb'])
  disjAB := fun p₁ p₂ h ↦ by
    obtain ⟨hr, _⟩ := W.injRegs _ _ _ _ h
    have hr' : p₁.1 / b * 2 ^ (j.1 + 1) = p₂.1 / b * 2 ^ (j.1 + 1) + 2 ^ j.1 := congrArg Fin.val hr
    have hpow : 2 ^ (j.1 + 1) = 2 * 2 ^ j.1 := by ring
    have hmod := congrArg (· % 2 ^ (j.1 + 1)) hr'
    have hpos : 0 < 2 ^ j.1 := by positivity
    simp only [Nat.mul_mod_left, Nat.mul_add_mod_self_right] at hmod
    have hlt : 2 ^ j.1 < 2 ^ (j.1 + 1) := by omega
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  ctrlA := fun _ ↦ W.disjIdxRegs j _ _
  ctrlB := fun _ ↦ W.disjIdxRegs j _ _

@[simp] theorem stageWires_ctrl (j : Fin k) : (W.stageWires j).ctrl = W.idx j := rfl

end SwapNetworkWires

/-- Exact ancilla-free logarithmic-depth multi-register `Swap` network (`main.tex:508-523`):
runs stages `j = 0, ..., k - 1` using `swapRegLog`, moving register `x` into register `0`. -/
@[expose] def swapNetworkExact {m k N b : ℕ} (W : SwapNetworkWires m k N b) : LayeredCircuit m :=
  LayeredCircuit.appendList ((List.finRange k).map fun j ↦ swapRegLog (W.stageWires j))

/-- Phase-incorrect `4b(N - 1)`-T multi-register `Swap` network (`main.tex:508-523,589`). -/
@[expose] def swapNetworkPhaseIncorrect {m k N b : ℕ} (W : SwapNetworkWires m k N b) :
    LayeredCircuit m :=
  LayeredCircuit.appendList ((List.finRange k).map fun j ↦ swapRegPhaseIncorrect (W.stageWires j))

theorem swapNetworkExact_eval {m k N b : ℕ} (W : SwapNetworkWires m k N b) (ψ : Qubits m) :
    (swapNetworkExact W).eval ψ =
      ((List.finRange k).map fun j ↦ swapRegLog (W.stageWires j)).foldl
        (fun φ C ↦ C.eval φ) ψ := by
  rw [swapNetworkExact, LayeredCircuit.eval_appendList]

theorem swapNetworkPhaseIncorrect_eval {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (ψ : Qubits m) :
    (swapNetworkPhaseIncorrect W).eval ψ =
      ((List.finRange k).map fun j ↦ swapRegPhaseIncorrect (W.stageWires j)).foldl
        (fun φ C ↦ C.eval φ) ψ := by
  rw [swapNetworkPhaseIncorrect, LayeredCircuit.eval_appendList]

private theorem swapStageCount_le (N j : ℕ) : swapStageCount N j ≤ N := by
  simp only [swapStageCount]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hlt : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simp [Nat.div_eq_of_lt hlt]
  · refine Nat.div_le_of_le_mul ?_
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hmul : 2 ^ j + 2 ^ j ≤ N * 2 ^ (j + 1) := by
      calc 2 ^ j + 2 ^ j = 1 * 2 ^ (j + 1) := by rw [hpow]; ring
        _ ≤ N * 2 ^ (j + 1) := Nat.mul_le_mul_right _ hN
    have hmul' : N + 2 ^ j ≤ 2 ^ (j + 1) * N := by
      calc N + 2 ^ j ≤ N * 2 ^ j + N * 2 ^ j := by
            have h1 : N ≤ N * 2 ^ j := Nat.le_mul_of_pos_right N (by positivity)
            have h2 : 2 ^ j ≤ N * 2 ^ j := Nat.le_mul_of_pos_left _ hN
            omega
        _ = 2 ^ (j + 1) * N := by rw [hpow]; ring
    omega

theorem swapNetworkExact_tCount_le {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (hN1 : 1 ≤ N) (hNk : N ≤ 2 ^ k) :
    (swapNetworkExact W).tCount ≤ 7 * b * (N - 1) := by
  simp only [swapNetworkExact, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def]
  change (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegLog (W.stageWires j)).tCount) ≤ _
  calc (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegLog (W.stageWires j)).tCount)
      ≤ (Finset.univ : Finset (Fin k)).sum (fun j ↦ 7 * (swapStageCount N j.1 * b)) :=
        Finset.sum_le_sum fun j _ ↦ swapRegLog_tCount_le (W.stageWires j)
    _ = 7 * b * (Finset.range k).sum (swapStageCount N) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 7 * b * (N - 1) := by rw [sum_swapStageCount hN1 hNk]

theorem swapNetworkExact_tDepth_le {m k N b : ℕ} (W : SwapNetworkWires m k N b) :
    (swapNetworkExact W).tDepth ≤ 4 * k := by
  simp only [swapNetworkExact, LayeredCircuit.tDepth_appendList, List.map_map, Function.comp_def]
  change (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegLog (W.stageWires j)).tDepth) ≤ _
  calc (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegLog (W.stageWires j)).tDepth)
      ≤ (Finset.univ : Finset (Fin k)).sum (fun _ ↦ 4) :=
        Finset.sum_le_sum fun j _ ↦ swapRegLog_tDepth_le (W.stageWires j)
    _ = 4 * k := by simp [mul_comm]

theorem swapNetworkExact_depth_le {m k N b : ℕ} (W : SwapNetworkWires m k N b) :
    (swapNetworkExact W).depth ≤ k * (4 * cnotOptDepth (N * b) + 11) := by
  simp only [swapNetworkExact, LayeredCircuit.depth_appendList, List.map_map, Function.comp_def]
  change (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegLog (W.stageWires j)).depth) ≤ _
  calc (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegLog (W.stageWires j)).depth)
      ≤ (Finset.univ : Finset (Fin k)).sum (fun _ ↦ 4 * cnotOptDepth (N * b) + 11) := by
        refine Finset.sum_le_sum fun j _ ↦ le_trans (swapRegLog_depth_le (W.stageWires j)) ?_
        have hdle : cnotOptDepth (swapStageCount N j.1 * b) ≤ cnotOptDepth (N * b) :=
          cnotOptDepth_le_of_le (le_trans (Nat.mul_le_mul_right b (swapStageCount_le N j.1))
            (le_cnotMaxTargets_cnotOptDepth (N * b)))
        omega
    _ = k * (4 * cnotOptDepth (N * b) + 11) := by simp

theorem swapNetworkPhaseIncorrect_tCount {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (hN1 : 1 ≤ N) (hNk : N ≤ 2 ^ k) :
    (swapNetworkPhaseIncorrect W).tCount = 4 * b * (N - 1) := by
  simp only [swapNetworkPhaseIncorrect, LayeredCircuit.tCount_appendList, List.map_map,
    Function.comp_def, swapRegPhaseIncorrect_tCount]
  change (Finset.univ : Finset (Fin k)).sum (fun j ↦ 4 * (swapStageCount N j.1 * b)) = _
  rw [← sum_swapStageCount hN1 hNk, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem swapNetworkPhaseIncorrect_depth_le {m k N b : ℕ} (W : SwapNetworkWires m k N b) :
    (swapNetworkPhaseIncorrect W).depth ≤ k * (cnotOptDepth (N * b) + 24) := by
  simp only [swapNetworkPhaseIncorrect, LayeredCircuit.depth_appendList, List.map_map,
    Function.comp_def]
  change (Finset.univ : Finset (Fin k)).sum
      (fun j ↦ (swapRegPhaseIncorrect (W.stageWires j)).depth) ≤ _
  calc (Finset.univ : Finset (Fin k)).sum (fun j ↦ (swapRegPhaseIncorrect (W.stageWires j)).depth)
      ≤ (Finset.univ : Finset (Fin k)).sum (fun _ ↦ cnotOptDepth (N * b) + 24) := by
        refine Finset.sum_le_sum fun j _ ↦
          le_trans (swapRegPhaseIncorrect_depth_le (W.stageWires j)) ?_
        have hdle : cnotOptDepth (swapStageCount N j.1 * b) ≤ cnotOptDepth (N * b) :=
          cnotOptDepth_le_of_le (le_trans (Nat.mul_le_mul_right b (swapStageCount_le N j.1))
            (le_cnotMaxTargets_cnotOptDepth (N * b)))
        omega
    _ = k * (cnotOptDepth (N * b) + 24) := by simp

/-- Binary integer value of `k` index bits `x (idx 0), ..., x (idx (k - 1))` (LSB first). -/
@[expose] def bitsToNat {k : ℕ} (bits : Fin k → Bool) : ℕ :=
  (Finset.univ : Finset (Fin k)).sum fun j ↦ if bits j then 2 ^ j.1 else 0

theorem bitsToNat_eq_sum {k : ℕ} (bits : Fin k → Bool) :
    bitsToNat bits = ∑ j : Fin k, if bits j then 2 ^ j.1 else 0 := rfl

@[simp] theorem bitsToNat_false {k : ℕ} : bitsToNat (fun _ : Fin k ↦ false) = 0 := by
  simp [bitsToNat]

theorem bitsToNat_lt {k : ℕ} (bits : Fin k → Bool) : bitsToNat bits < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have hrest : (∑ j : Fin k, if bits j.succ then 2 ^ (j.succ : ℕ) else 0) =
        2 * bitsToNat (fun j : Fin k ↦ bits j.succ) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      split_ifs <;> ring
    have hlt := ih (fun j ↦ bits j.succ)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hrest]
    split_ifs
    · simp only [Fin.val_zero, pow_zero] at *; omega
    · omega

/-- Exact classical state-routing theorem for `swapNetworkExact` (`main.tex:508-512`):
on any computational basis state `|x⟩`, if `r := bitsToNat (x ∘ W.idx) < N`, then
`swapNetworkExact` routes every bit of register `r` into register `0` while preserving all index
qubits `W.idx` and all external wires untouched. -/
theorem swapNetworkExact_eval_ket {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (x : Fin m → Bool) :
    ∃ y : Fin m → Bool,
      (swapNetworkExact W).eval (ket x) = ket y ∧
      (∀ j : Fin k, y (W.idx j) = x (W.idx j)) ∧
      (∀ q : Fin m, (∀ j, W.idx j ≠ q) → (∀ r i, W.regs r i ≠ q) → y q = x q) ∧
      (∀ (hr : bitsToNat (fun j ↦ x (W.idx j)) < N) (i : Fin b),
        y (W.regs ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hr⟩ i) =
          x (W.regs ⟨bitsToNat (fun j ↦ x (W.idx j)), hr⟩ i)) := by
  have hstage (j : Fin k) (z : Fin m → Bool) :
      let z' := swapRegsMap (W.stageWires j).ctrl (W.stageWires j).regA (W.stageWires j).regB z
      (∀ j' : Fin k, z' (W.idx j') = z (W.idx j')) ∧
      (∀ q : Fin m, (∀ j', W.idx j' ≠ q) → (∀ r i, W.regs r i ≠ q) → z' q = z q) ∧
      (∀ (t : ℕ) (ht0 : t * 2 ^ (j.1 + 1) < N)
         (ht1 : t * 2 ^ (j.1 + 1) + (if z (W.idx j) then 2 ^ j.1 else 0) < N) (i : Fin b),
        z' (W.regs ⟨t * 2 ^ (j.1 + 1), ht0⟩ i) =
          z (W.regs ⟨t * 2 ^ (j.1 + 1) + (if z (W.idx j) then 2 ^ j.1 else 0), ht1⟩ i)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j'
      have hnA : ¬∃ p, (W.stageWires j).regA p = W.idx j' := fun ⟨p, hp⟩ ↦
        W.disjIdxRegs j' _ _ hp.symm
      have hnB : ¬∃ p, (W.stageWires j).regB p = W.idx j' := fun ⟨p, hp⟩ ↦
        W.disjIdxRegs j' _ _ hp.symm
      simp [swapRegsMap_apply, hnA, hnB]
    · intro q _ hqR
      have hnA : ¬∃ p, (W.stageWires j).regA p = q := fun ⟨p, hp⟩ ↦ hqR _ _ hp
      have hnB : ¬∃ p, (W.stageWires j).regB p = q := fun ⟨p, hp⟩ ↦ hqR _ _ hp
      simp [swapRegsMap_apply, hnA, hnB]
    · intro t ht0 ht1 i
      revert ht1; cases hbit : z (W.idx j) <;> intro ht1
      · simp [swapRegsMap_apply, SwapNetworkWires.stageWires, hbit]
      · have ht1' : t * 2 ^ (j.1 + 1) + 2 ^ j.1 < N := by simpa using ht1
        have ht_lt : t < swapStageCount N j.1 := by
          change t + 1 ≤ (N - 1 + 2 ^ j.1) / 2 ^ (j.1 + 1)
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hpow : 2 ^ (j.1 + 1) = 2 * 2 ^ j.1 := by ring
          have hmul : (t + 1) * 2 ^ (j.1 + 1) = t * 2 ^ (j.1 + 1) + 2 * 2 ^ j.1 := by
            rw [hpow]; ring
          omega
        have hp_lt : t * b + i.1 < swapStageCount N j.1 * b := by
          have := i.2
          calc t * b + i.1 < t * b + b := Nat.add_lt_add_left this _
            _ = (t + 1) * b := by ring
            _ ≤ swapStageCount N j.1 * b := Nat.mul_le_mul_right b ht_lt
        let p : Fin (swapStageCount N j.1 * b) := ⟨t * b + i.1, hp_lt⟩
        have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        have hpdiv : p.1 / b = t := by
          simp only [p]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt i.2, zero_add]
        have hpmod : p.1 % b = i.1 := by
          simp only [p]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        have hpA : (W.stageWires j).regA p = W.regs ⟨t * 2 ^ (j.1 + 1), ht0⟩ i := by
          simp only [SwapNetworkWires.stageWires]
          congr 1
          · exact Fin.ext (by simp [hpdiv])
          · exact Fin.ext (by simp [hpmod])
        have hpB : (W.stageWires j).regB p =
            W.regs ⟨t * 2 ^ (j.1 + 1) + (if true = true then 2 ^ j.1 else 0), ht1⟩ i := by
          simp only [SwapNetworkWires.stageWires]
          congr 1
          · exact Fin.ext (by simp [hpdiv])
          · exact Fin.ext (by simp [hpmod])
        have hex : ∃ p', (W.stageWires j).regA p' = W.regs ⟨t * 2 ^ (j.1 + 1), ht0⟩ i := ⟨p, hpA⟩
        have hch : hex.choose = p := (W.stageWires j).injA (hex.choose_spec.trans hpA.symm)
        have hctrl : z (W.stageWires j).ctrl = true := hbit
        simp only [swapRegsMap_apply, hctrl, ↓reduceIte, hex, ↓reduceDIte, hch]
        exact congrArg z hpB
  let stepFn (j : Fin k) (z : Fin m → Bool) : Fin m → Bool :=
    swapRegsMap (W.stageWires j).ctrl (W.stageWires j).regA (W.stageWires j).regB z
  let finalY : Fin m → Bool := (List.finRange k).foldl (fun z j ↦ stepFn j z) x
  have heval_final : (swapNetworkExact W).eval (ket x) = ket finalY := by
    simp only [swapNetworkExact, LayeredCircuit.eval_appendList, finalY]
    have hfold : ∀ (js : List (Fin k)) (z : Fin m → Bool),
        (js.map fun j ↦ swapRegLog (W.stageWires j)).foldl (fun φ C ↦ C.eval φ) (ket z) =
          ket (js.foldl (fun w j ↦ stepFn j w) z) := by
      intro js z; induction js generalizing z with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, List.foldl_cons, swapRegLog_eval_ket]
        exact ih (stepFn j z)
    exact hfold (List.finRange k) x
  have hinv : ∀ s (hs : s ≤ k),
      let ys := ((List.finRange k).take s).foldl (fun z j ↦ stepFn j z) x
      (∀ j : Fin k, ys (W.idx j) = x (W.idx j)) ∧
      (∀ q : Fin m, (∀ j, W.idx j ≠ q) → (∀ r i, W.regs r i ≠ q) → ys q = x q) ∧
      (∀ (hr : bitsToNat (fun j ↦ x (W.idx j)) < N) (i : Fin b),
        have hmul : (bitsToNat (fun j ↦ x (W.idx j)) / 2 ^ s) * 2 ^ s < N :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hr
        ys (W.regs ⟨(bitsToNat (fun j ↦ x (W.idx j)) / 2 ^ s) * 2 ^ s, hmul⟩ i) =
          x (W.regs ⟨bitsToNat (fun j ↦ x (W.idx j)), hr⟩ i)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun hr i ↦ ?_⟩
      simp
    | succ s ih =>
      have hsk : s < k := Nat.lt_of_succ_le hs
      obtain ⟨hidx, hoff, hreg⟩ := ih (Nat.le_of_succ_le hs)
      have htake : (List.finRange k).take (s + 1) =
          (List.finRange k).take s ++ [⟨s, hsk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hsk])]
        simp
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set ys := ((List.finRange k).take s).foldl (fun z j ↦ stepFn j z) x
      obtain ⟨hs_idx, hs_off, hs_reg⟩ := hstage ⟨s, hsk⟩ ys
      refine ⟨fun j ↦ (hs_idx j).trans (hidx j),
        fun q h1 h2 ↦ (hs_off q h1 h2).trans (hoff q h1 h2), fun hr i ↦ ?_⟩
      set r := bitsToNat (fun j ↦ x (W.idx j))
      have hbit_eq : ys (W.idx ⟨s, hsk⟩) = x (W.idx ⟨s, hsk⟩) := hidx ⟨s, hsk⟩
      have hr_div_mod : r / 2 ^ s =
          (r / 2 ^ (s + 1)) * 2 + (if x (W.idx ⟨s, hsk⟩) then 1 else 0) := by
        have hbit_val : (r / 2 ^ s) % 2 = if x (W.idx ⟨s, hsk⟩) then 1 else 0 := by
          have hsplit : r =
              (∑ j : Fin k, if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
              (if x (W.idx ⟨s, hsk⟩) then 2 ^ s else 0) +
              (∑ j : Fin k, if s < j.1 then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) := by
            have htot : r = ∑ j : Fin k,
                ((if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
                 (if j.1 = s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
                 (if s < j.1 then (if x (W.idx j) then 2 ^ j.1 else 0) else 0)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rcases lt_trichotomy j.1 s with h1 | h2 | h3
              · have hne : j.1 ≠ s := ne_of_lt h1
                have hng : ¬s < j.1 := not_lt.mpr (le_of_lt h1)
                simp [h1, hne, hng]
              · simp [h2]
              · have hnl : ¬j.1 < s := not_lt.mpr (le_of_lt h3)
                have hne : j.1 ≠ s := ne_of_gt h3
                simp [hnl, hne, h3]
            rw [htot, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hmid : (∑ j : Fin k,
                if j.1 = s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) =
                if x (W.idx ⟨s, hsk⟩) then 2 ^ s else 0 := by
              rw [Finset.sum_eq_single ⟨s, hsk⟩]
              · simp
              · intro j _ hj; have : j.1 ≠ s := fun h ↦ hj (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hmid]
          have hlow_lt :
              (∑ j : Fin k, if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) <
              2 ^ s := by
            calc (∑ j : Fin k, if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0)
                ≤ ∑ j : Fin k, if j.1 < s then 2 ^ j.1 else 0 :=
                  Finset.sum_le_sum fun j _ ↦ by
                    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
              _ = (Finset.range s).sum (fun j ↦ 2 ^ j) := by
                  rw [← Finset.sum_filter]
                  refine Finset.sum_bij (fun j _ ↦ j.1)
                    (fun j hj ↦ by
                      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2)
                    (fun a _ b _ h ↦ Fin.ext h)
                    (fun j hj ↦ ⟨⟨j, Nat.lt_trans (Finset.mem_range.mp hj) hsk⟩,
                      by simp [Finset.mem_range.mp hj], rfl⟩)
                    (fun _ _ ↦ rfl)
              _ = 2 ^ s - 1 := by
                  have hgeom : ∀ t : ℕ, (Finset.range t).sum (fun j ↦ 2 ^ j) = 2 ^ t - 1 := by
                    intro t; induction t with
                    | zero => simp
                    | succ r ih =>
                      rw [Finset.sum_range_succ, ih]
                      have hr : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
                      have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
                      omega
                  exact hgeom s
              _ < 2 ^ s := Nat.sub_lt (by positivity) (by norm_num)
          have hhi_dvd : 2 ^ (s + 1) ∣
              (∑ j : Fin k, if s < j.1 then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) := by
            refine Finset.dvd_sum fun j _ ↦ ?_
            split_ifs with h1 h2
            · exact Nat.pow_dvd_pow 2 h1
            · exact dvd_zero _
            · exact dvd_zero _
          obtain ⟨qhi, hqhi⟩ := hhi_dvd
          rw [hsplit, hqhi]
          have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
          have hpos : 0 < 2 ^ s := by positivity
          cases hxbit : x (W.idx ⟨s, hsk⟩)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have hadd : (∑ j : Fin k,
                if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
                2 ^ (s + 1) * qhi =
                (∑ j : Fin k, if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
                (2 * qhi) * 2 ^ s := by rw [hpow]; ring
            rw [hadd, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
            omega
          · simp only [↓reduceIte]
            have hadd : (∑ j : Fin k,
                if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
                2 ^ s + 2 ^ (s + 1) * qhi =
                (∑ j : Fin k, if j.1 < s then (if x (W.idx j) then 2 ^ j.1 else 0) else 0) +
                (2 * qhi + 1) * 2 ^ s := by rw [hpow]; ring
            rw [hadd, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
            omega
        have hdiv : r / 2 ^ (s + 1) = (r / 2 ^ s) / 2 := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [hdiv, ← hbit_val]
        omega
      have heq_idx : (r / 2 ^ (s + 1)) * 2 ^ (s + 1) +
          (if ys (W.idx ⟨s, hsk⟩) then 2 ^ s else 0) = (r / 2 ^ s) * 2 ^ s := by
        rw [hbit_eq, hr_div_mod]
        have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        cases x (W.idx ⟨s, hsk⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; rw [hpow]; ring
        · simp only [↓reduceIte]; rw [hpow]; ring
      have ht0 : (r / 2 ^ (s + 1)) * 2 ^ (s + 1) < N :=
        Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hr
      have ht1 : (r / 2 ^ (s + 1)) * 2 ^ (s + 1) +
          (if ys (W.idx ⟨s, hsk⟩) then 2 ^ s else 0) < N := by
        rw [heq_idx]; exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hr
      change swapRegsMap (W.stageWires ⟨s, hsk⟩).ctrl (W.stageWires ⟨s, hsk⟩).regA
        (W.stageWires ⟨s, hsk⟩).regB ys _ = _
      rw [hs_reg (r / 2 ^ (s + 1)) ht0 ht1 i]
      have hfin_eq : (⟨(r / 2 ^ (s + 1)) * 2 ^ (s + 1) +
          (if ys (W.idx ⟨s, hsk⟩) then 2 ^ s else 0), ht1⟩ : Fin N) =
          ⟨(r / 2 ^ s) * 2 ^ s, Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hr⟩ :=
        Fin.ext heq_idx
      rw [hfin_eq]
      exact hreg hr i
  obtain ⟨hidx, hoff, hreg⟩ := hinv k le_rfl
  have htake_all : (List.finRange k).take k = List.finRange k := by
    rw [List.take_of_length_le (by simp)]
  refine ⟨finalY, heval_final, by simpa [finalY, htake_all] using hidx,
    by simpa [finalY, htake_all] using hoff, fun hr i ↦ ?_⟩
  have hdiv0 : bitsToNat (fun j ↦ x (W.idx j)) / 2 ^ k = 0 :=
    Nat.div_eq_of_lt (bitsToNat_lt _)
  have h := hreg hr i
  simp only [htake_all, hdiv0, zero_mul] at h
  exact h

/-- Phase-incorrect multi-register `Swap` network routing theorem (`main.tex:508-523,589`):
produces the exact same computational basis state `y` as `swapNetworkExact`, multiplied by a `±1`
phase factor `c` with `c ^ 2 = 1`. -/
theorem swapNetworkPhaseIncorrect_eval_ket {m k N b : ℕ} (W : SwapNetworkWires m k N b)
    (x : Fin m → Bool) :
    ∃ (c : ℂ) (y : Fin m → Bool),
      c ^ 2 = 1 ∧
      (swapNetworkPhaseIncorrect W).eval (ket x) = c • ket y ∧
      (swapNetworkExact W).eval (ket x) = ket y := by
  simp only [swapNetworkPhaseIncorrect, swapNetworkExact, LayeredCircuit.eval_appendList]
  have hfold : ∀ (js : List (Fin k)) (z : Fin m → Bool),
      ∃ (c : ℂ) (y : Fin m → Bool),
        c ^ 2 = 1 ∧
        (js.map fun j ↦ swapRegPhaseIncorrect (W.stageWires j)).foldl
          (fun φ C ↦ C.eval φ) (ket z) = c • ket y ∧
        (js.map fun j ↦ swapRegLog (W.stageWires j)).foldl
          (fun φ C ↦ C.eval φ) (ket z) = ket y := by
    intro js z
    induction js generalizing z with
    | nil => exact ⟨1, z, by norm_num, by simp, by simp⟩
    | cons j js ih =>
      simp only [List.map_cons, List.foldl_cons, swapRegPhaseIncorrect_eval_ket,
        swapRegLog_eval_ket]
      have hfold_smul : ∀ (Cs : List (LayeredCircuit m)) (a : ℂ) (φ : Qubits m),
          Cs.foldl (fun ψ C ↦ C.eval ψ) (a • φ) = a • Cs.foldl (fun ψ C ↦ C.eval ψ) φ := by
        intro Cs a φ; induction Cs generalizing φ with
        | nil => rfl
        | cons C Cs ihc => simp only [List.foldl_cons, map_smul, ihc]
      rw [hfold_smul]
      obtain ⟨c₂, y, hc₂, hev1, hev2⟩ := ih _
      set c₁ : ℂ := ∏ i : Fin (swapStageCount N j.1 * b),
        if z (W.stageWires j).ctrl && z ((W.stageWires j).regA i) &&
            z ((W.stageWires j).regB i) then (-1 : ℂ) else 1
      have hc₁ : c₁ ^ 2 = 1 := by
        simp only [c₁, ← Finset.prod_pow]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        split_ifs <;> norm_num
      refine ⟨c₁ * c₂, y, by rw [mul_pow, hc₁, hc₂, mul_one], ?_, hev2⟩
      rw [hev1, smul_smul]
  exact hfold (List.finRange k) x

end Papers.arxiv_1812_00954

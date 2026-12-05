module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1811_00483.CoBuchiDBP

import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.GetD

/-!
# NP-Hardness and NP-Completeness of CoBüchi DBP (Section 7.5)

This module proves **Lemma `lem:NPh`** (`ncaDBP_npHard`) and **Theorem `thm:npc`**
(`ncaDBP_npComplete`) from Section 7.5 of `arXiv:1811.00483` (`main.tex:1558–1689`) via the cloud
NCA reduction `cloudNCA` from `Cslib.Complexity.DirHamCycle`.

## Main definitions

* `isGraphStronglyConnected`: polynomial-time strong-connectivity checker on `G.distinctVertices`.
* `cloudNCA`: cloud NCA reduction from directed Hamiltonian cycle.

## Main results

* `cloudNCA_mem_ncaDBPProblem_iff`: `cloudNCA G ∈ NCADBPProblem ↔ G ∈ DirHamCycle`.
* `ncaDBP_npHard`: **Lemma `lem:NPh`** (`main.tex:1562`).
* `ncaDBP_npComplete`: **Theorem `thm:npc`** (`main.tex:1558`).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Part 3: Cloud NCA Reduction and Lemma `lem:NPh` (`main.tex:1562–1689`) -/

private def graphReachStep (p : (Graph × List ℕ) × ℕ) (M : List ℕ) (v : ℕ) : Bool :=
  decide (v = p.2) ||
    M.any fun u => decide ((p.1.2.getD u 0, p.1.2.getD v 0) ∈ p.1.1.edges)

/-- Executable strong-connectivity check on `G.distinctVertices`. -/
def isGraphStronglyConnected (G : Graph) : Bool :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).all fun s =>
    let R := filterFixpoint graphReachStep ((G, vs), s) (List.range n) []
    (List.range n).all fun t => decide (t ∈ R)

theorem computableInPolyTime_isGraphStronglyConnected :
    ComputableInPolyTime isGraphStronglyConnected encGraph encBool := by
  unfold isGraphStronglyConnected
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
  let encGS := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encGS encGraph := .fst _ _
  have hs : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encGS encUnary := .snd _ _
  have hvs' := hvs.comp hG
  have hU := ComputableInPolyTime.range.comp (hn.comp hG)
  have hR : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        filterFixpoint graphReachStep ((p.1, p.1.distinctVertices), p.2)
          (List.range p.1.distinctVertices.length) []) encGS (encList encUnary) := by
    refine computableInPolyTime_filterFixpoint ((hG.prod hvs').prod hs) hU (.const [])
      (fun _ => List.nil_sublist _) ?_
    unfold graphReachStep
    let encPar := encPair (encPair encGraph (encList encNat)) encUnary
    let encQ := encPair (encPair encPar (encList encUnary)) encUnary
    have hPar : ComputableInPolyTime (fun q : _ => q.1.1) encQ encPar :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hGq : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encGraph :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hPar)
    have hvsq : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hPar)
    have hsq : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp hPar
    have hM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hv : ComputableInPolyTime (fun q : _ => q.2) encQ encUnary := .snd _ _
    have h1 := ComputableInPolyTime.decide_eq' hv hsq
    have h2 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × ℕ) × List ℕ) × ℕ =>
          q.1.2.any fun u => decide ((q.1.1.1.2.getD u 0, q.1.1.1.2.getD q.2 0) ∈ q.1.1.1.1.edges))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hM ?_
      have hq := ComputableInPolyTime.fst encQ encUnary
      have hu := ComputableInPolyTime.snd encQ encUnary
      have hgu := ComputableInPolyTime.listGetDWithInput (hvsq.comp hq) hu 0
      have hgv := ComputableInPolyTime.listGetDWithInput (hvsq.comp hq) (hv.comp hq) 0
      have hed := encGraph_edges_polyTime (hGq.comp hq)
      exact ComputableInPolyTime.decide_mem hed (hgu.prod hgv)
    exact ComputableInPolyTime.bool_or' h1 h2
  refine ComputableInPolyTime.allWithInput hU ?_
  exact ComputableInPolyTime.decide_mem (hR.comp (.fst _ _)) (.snd _ _)

/-- Mathematical characterization of `isGraphStronglyConnected`. -/
theorem isGraphStronglyConnected_eq_true_iff (G : Graph) :
    isGraphStronglyConnected G = true ↔
      ∀ s t : Fin G.distinctVertices.length,
        ∃ (k : ℕ) (p : Fin (k + 1) → Fin G.distinctVertices.length),
          p 0 = s ∧ p (Fin.last k) = t ∧
          ∀ j : Fin k,
            (G.distinctVertices.getD (p j.castSucc).val 0,
             G.distinctVertices.getD (p j.succ).val 0) ∈ G.edges := by
  let vs := G.distinctVertices
  let n := vs.length
  have hmono : ∀ (s : ℕ) M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) →
      graphReachStep ((G, vs), s) M₁ x = true → graphReachStep ((G, vs), s) M₂ x = true := by
    intro s M₁ M₂ x hM h
    simp only [graphReachStep, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h1 | ⟨y, hy, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hM y hy, he⟩
  have hreach : ∀ (s t : Fin n),
      t.val ∈ filterFixpoint graphReachStep ((G, vs), s.val) (List.range n) [] ↔
        ∃ (k : ℕ) (p : Fin (k + 1) → Fin n), p 0 = s ∧ p (Fin.last k) = t ∧
          ∀ j : Fin k, (vs.getD (p j.castSucc).val 0, vs.getD (p j.succ).val 0) ∈ G.edges := by
    intro s t
    have hfp := filterFixpoint_lfp_mem_iff (p := ((G, vs), s.val)) (U := List.range n) (hmono s.val)
    constructor
    · intro ht
      have hP := filterFixpoint_lfp_le (good := graphReachStep) (p := ((G, vs), s.val))
        (U := List.range n)
        (P := fun x => ∃ hx : x < n, ∃ (k : ℕ) (p : Fin (k + 1) → Fin n),
          p 0 = s ∧ p (Fin.last k) = ⟨x, hx⟩ ∧
          ∀ j : Fin k, (vs.getD (p j.castSucc).val 0, vs.getD (p j.succ).val 0) ∈ G.edges)
        (fun M x hM hxU hgood => ?_) t.val ht
      · exact hP.2
      · have hx : x < n := List.mem_range.1 hxU
        simp only [graphReachStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hgood
        rcases hgood with rfl | ⟨u, huM, hed⟩
        · exact ⟨hx, 0, fun _ => s, rfl, rfl, fun j => j.elim0⟩
        · obtain ⟨hu_lt, k, p, hp0, hplast, hpstep⟩ := hM u huM
          refine ⟨hx, k + 1, Fin.snoc p ⟨x, hx⟩, by simp [hp0], by simp, fun j => ?_⟩
          refine Fin.lastCases ?_ (fun i => ?_) j
          · have hls : (Fin.last k).succ = Fin.last (k + 1) := rfl
            rw [hls, Fin.snoc_castSucc, Fin.snoc_last (α := fun _ => Fin n), hplast]
            exact hed
          · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hpstep i
    · rintro ⟨k, p, hp0, hplast, hpstep⟩
      have hrec : ∀ m (hm : m ≤ k),
          (p ⟨m, Nat.lt_succ_of_le hm⟩).val ∈
            filterFixpoint graphReachStep ((G, vs), s.val) (List.range n) [] := by
        intro m
        induction m with
        | zero =>
          intro _
          refine (hfp _).2 ⟨List.mem_range.2 (p 0).isLt, ?_⟩
          simp [graphReachStep, hp0]
        | succ m ih =>
          intro hm
          refine (hfp _).2 ⟨List.mem_range.2 (p _).isLt, ?_⟩
          simp only [graphReachStep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨(p ⟨m, by omega⟩).val, ih (by omega), hpstep ⟨m, by omega⟩⟩
      have hlast' : p ⟨k, Nat.lt_succ_self k⟩ = t := hplast
      simpa [hlast'] using hrec k le_rfl
  simp only [isGraphStronglyConnected, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall s t; exact (hreach s t).1 (hall s.val s.isLt t.val t.isLt)
  · intro hall s hs t ht; exact (hreach ⟨s, hs⟩ ⟨t, ht⟩).2 (hall ⟨s, hs⟩ ⟨t, ht⟩)

/-- Every functional digraph `f : Fin n → Fin n` (`2 ≤ n`) in which every vertex reaches every
vertex in `≥ 1` step is a single Hamiltonian cycle `[0, f 0, ..., f^[n-1] 0]`. -/
theorem functional_stronglyConnected_hamCycle {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n)
    (hreach : ∀ i j : Fin n, ∃ k ≥ 1, f^[k] i = j) :
    let cyc : List (Fin n) := (List.range n).map fun k => f^[k] ⟨0, by omega⟩
    cyc.Nodup ∧ (∀ v : Fin n, v ∈ cyc) ∧ f^[n] ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  let z : Fin n := ⟨0, by omega⟩
  have hex0 : ∃ m, 1 ≤ m ∧ f^[m] z = z := hreach z z
  let m := Nat.find hex0
  have hm1 : 1 ≤ m := (Nat.find_spec hex0).1
  have hmf : f^[m] z = z := (Nat.find_spec hex0).2
  have hper : ∀ k, f^[k] z = f^[k % m] z := by
    intro k
    have hdiv : ∀ q r, f^[q * m + r] z = f^[r] z := fun q r => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * m + r = (q * m + r) + m by ring, Function.iterate_add_apply, hmf, ih]
    conv_lhs => rw [← Nat.div_add_mod k m, Nat.mul_comm]
    exact hdiv (k / m) (k % m)
  have hinj : ∀ a b, a < m → b < m → f^[a] z = f^[b] z → a = b := by
    intro a b ha hb hEq
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hEq.symm (Ne.symm hne) (by omega)
    have hsmall : b - a < m := by omega
    -- `z` is reachable from `f^[a] z`, which is periodic with period `b - a`.
    have hper2 : ∀ q, f^[a + q * (b - a)] z = f^[a] z := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep : a + (q + 1) * (b - a) = (b - a) + (a + q * (b - a)) := by ring
        rw [hstep, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show b - a + a = b by omega]
        exact hEq.symm
    obtain ⟨d, hd1, hdz⟩ := hreach (f^[a] z) z
    have hda : f^[a + d] z = z := by rwa [Nat.add_comm, Function.iterate_add_apply]
    have hmod : f^[a + d % (b - a)] z = z := by
      have h1 : ∀ q r, f^[a + (q * (b - a) + r)] z = f^[a + r] z := fun q r => by
        rw [show a + (q * (b - a) + r) = r + (a + q * (b - a)) by ring,
          Function.iterate_add_apply, hper2 q, ← Function.iterate_add_apply, Nat.add_comm]
      have := h1 (d / (b - a)) (d % (b - a))
      rw [Nat.mul_comm, Nat.div_add_mod] at this
      exact this.symm.trans hda
    have hlt2 : a + d % (b - a) < b := by have := Nat.mod_lt d (show 0 < b - a by omega); omega
    by_cases h0 : a + d % (b - a) = 0
    · have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.find_min hex0 hb ⟨by omega, hEq.symm⟩
    · exact Nat.find_min hex0 (lt_trans hlt2 hb) ⟨by omega, hmod⟩
  have hsurj : ∀ v : Fin n, ∃ r < m, f^[r] z = v := fun v => by
    obtain ⟨k, _, hk⟩ := hreach z v
    exact ⟨k % m, Nat.mod_lt k (by omega), (hper k).symm.trans hk⟩
  let e : Fin m ≃ Fin n :=
    Equiv.ofBijective (fun i => f^[i.val] z)
      ⟨fun i j h => Fin.ext (hinj i.val j.val i.isLt j.isLt h),
       fun v => let ⟨r, hr, hrv⟩ := hsurj v; ⟨⟨r, hr⟩, hrv⟩⟩
  have hmn : m = n := by simpa using Fintype.card_congr e
  have hmf' : f^[n] ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    (congrArg (fun k => f^[k] z) hmn.symm).trans hmf
  refine ⟨?_, ?_, hmf'⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hEq
    exact hinj a b (hmn.symm ▸ List.mem_range.1 ha) (hmn.symm ▸ List.mem_range.1 hb) hEq
  · intro v
    obtain ⟨r, hr, rfl⟩ := hsurj v
    exact List.mem_map.2 ⟨r, List.mem_range.2 (hmn ▸ hr), rfl⟩

/-- Construct the cloud NCA transitions (`main.tex:1578–1583`) for a graph `G` with `n` distinct
vertices `vs`. -/
private def cloudNCATrans (G : Graph) (vs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let n := vs.length
  (List.range n).flatMap fun i =>
    [(3 * i, i, 3 * i + 1), (3 * i + 1, n, 3 * i)] ++
    (((List.range n).filter fun j => decide (j ≠ i)).map fun j => (3 * i, j, 3 * i + 2)) ++
    (((List.range n).filter fun k => decide ((vs.getD i 0, vs.getD k 0) ∈ G.edges)).map
      fun k => (3 * i + 2, n, 3 * k))

/-- **Cloud NCA construction (`arXiv:1811.00483`, Lemma `lem:NPh`, `main.tex:1573–1583`)**:
maps a directed graph `G` to an NCA `A` that is DBP iff `G ∈ DirHamCycle`. -/
def cloudNCA (G : Graph) : EncNFA :=
  let vs := G.distinctVertices
  let n := vs.length
  if decide (n = 0) then nonDBPNCA
  else if decide (n = 1) then
    if decide ((vs.getD 0 0, vs.getD 0 0) ∈ G.edges) then trivDBPNCA else nonDBPNCA
  else if !isGraphStronglyConnected G then nonDBPNCA
  else
    { numStates := 3 * n
      numAlpha := n + 1
      start := 0
      accept := (List.range n).flatMap fun i => [3 * i, 3 * i + 1]
      trans := cloudNCATrans G vs }

theorem cloudNCA_wellFormed (G : Graph) : (cloudNCA G).WellFormed := by
  unfold cloudNCA
  dsimp only
  split_ifs with h0 h1 _ hsc
  · exact nonDBPNCA_wellFormed
  · exact trivDBPNCA_wellFormed
  · exact nonDBPNCA_wellFormed
  · exact nonDBPNCA_wellFormed
  · have hn2 : 2 ≤ G.distinctVertices.length := by
      simp only [decide_eq_true_eq] at h0 h1; omega
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, fun t ht => ?_, fun q hq => ?_⟩
    · simp only [cloudNCATrans, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map, List.mem_filter, List.mem_range] at ht
      obtain ⟨i, hi, hcase⟩ := ht
      rcases hcase with ((rfl | rfl) | ⟨j, ⟨hj, _⟩, rfl⟩) | ⟨k, ⟨hk, _⟩, rfl⟩ <;>
        exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      obtain ⟨i, hi, rfl | rfl⟩ := hq <;> (dsimp; omega)

theorem cloudNCA_eq_nonDBPNCA_of_zero {G : Graph} (h0 : G.distinctVertices.length = 0) :
    cloudNCA G = nonDBPNCA := by simp [cloudNCA, h0]

theorem cloudNCA_eq_of_one {G : Graph} (h1 : G.distinctVertices.length = 1) :
    cloudNCA G =
      if (G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∈ G.edges then trivDBPNCA
      else nonDBPNCA := by simp [cloudNCA, h1]

theorem cloudNCA_eq_nonDBPNCA_of_not_sc {G : Graph} (h0 : G.distinctVertices.length ≠ 0)
    (h1 : G.distinctVertices.length ≠ 1) (hsc : isGraphStronglyConnected G = false) :
    cloudNCA G = nonDBPNCA := by simp [cloudNCA, h0, h1, hsc]

theorem cloudNCA_accept_step_of_sc {G : Graph} (h0 : G.distinctVertices.length ≠ 0)
    (h1 : G.distinctVertices.length ≠ 1) (hsc : isGraphStronglyConnected G = true) :
    (cloudNCA G).numStates = 3 * G.distinctVertices.length ∧
    (∀ q, q ∈ (cloudNCA G).accept ↔ q < 3 * G.distinctVertices.length ∧ q % 3 ≠ 2) ∧
    (∀ s a t, (s, a, t) ∈ (cloudNCA G).trans →
      (s % 3 = 0 → t = s + 1 ∨ t = s + 2) ∧ (s % 3 = 1 → t = s - 1)) := by
  set n := G.distinctVertices.length
  have hA : cloudNCA G =
      { numStates := 3 * n, numAlpha := n + 1, start := 0,
        accept := (List.range n).flatMap fun i => [3 * i, 3 * i + 1],
        trans := cloudNCATrans G G.distinctVertices } := by simp [cloudNCA, n, h0, h1, hsc]
  refine ⟨by rw [hA], fun q => ?_, fun s a t htr => ?_⟩
  · rw [hA]; simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨i, hi, hq⟩ => by rcases hq with rfl | rfl <;> omega,
      fun ⟨hlt, hne⟩ => ⟨q / 3, by omega, by omega⟩⟩
  · rw [hA] at htr
    simp only [cloudNCATrans, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at htr
    obtain ⟨i, _, ((⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩) | ⟨_, _, rfl, _, rfl⟩) | ⟨_, _, rfl, _, rfl⟩⟩ :=
      htr <;> exact ⟨fun h => by omega, fun h => by omega⟩

theorem computableInPolyTime_listPair {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => [f x, g x]) encA (encList encB) :=
  (ComputableInPolyTime.mapWithInput (f := fun x (b : Bool) => if b then f x else g x)
    (ComputableInPolyTime.const (encIn := encA) (encOut := encList encBool) [true, false])
    (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encA encBool)
      (hf.comp (.fst _ _)) (hg.comp (.fst _ _)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_cloudNCATrans :
    ComputableInPolyTime (fun p : Graph × List ℕ => cloudNCATrans p.1 p.2)
      (encPair encGraph (encList encNat))
      (encList (encPair encNat (encPair encNat encNat))) := by
  unfold cloudNCATrans
  let encTr := encPair encNat (encPair encNat encNat)
  let encG := encPair encGraph (encList encNat)
  let encGI := encPair encG encUnary
  have hn : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length) encG encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (.snd _ _)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hG : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => z.1.1) encGI encGraph :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hvs : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => z.1.2) encGI (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hi : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => z.2) encGI encUnary := .snd _ _
  have hn' : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => z.1.2.length) encGI encUnary :=
    hn.comp (.fst _ _)
  have h3c : ComputableInPolyTime (fun _ : (Graph × List ℕ) × ℕ => 3) encGI encUnary := .const 3
  have h3iu := ComputableInPolyTime.unary_mul.comp (h3c.prod hi)
  have h3i : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => 3 * z.2) encGI encNat :=
    ComputableInPolyTime.unary_to_binary.comp h3iu
  have h3i1 : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => 3 * z.2 + 1) encGI encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (h3iu.prod (.const 1)))
  have h3i2 : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => 3 * z.2 + 2) encGI encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (h3iu.prod (.const 2)))
  have hiB := ComputableInPolyTime.unary_to_binary.comp hi
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn'
  have hpair := computableInPolyTime_listPair
    (h3i.prod (hiB.prod h3i1)) (h3i1.prod (hnB.prod h3i))
  have hfiltJ : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ => (List.range z.1.2.length).filter fun j => decide (j ≠ z.2))
      encGI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn') ?_
    exact ComputableInPolyTime.decide_ne (.snd _ _) (hi.comp (.fst _ _))
  have hmapJ : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ =>
        ((List.range z.1.2.length).filter fun j => decide (j ≠ z.2)).map fun j =>
          (3 * z.2, j, 3 * z.2 + 2)) encGI (encList encTr) := by
    refine ComputableInPolyTime.mapWithInput hfiltJ ?_
    exact (h3i.comp (.fst _ _)).prod
      ((ComputableInPolyTime.unary_to_binary.comp (.snd _ _)).prod (h3i2.comp (.fst _ _)))
  have hfiltK : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ =>
        (List.range z.1.2.length).filter fun k =>
          decide ((z.1.2.getD z.2 0, z.1.2.getD k 0) ∈ z.1.1.edges)) encGI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn') ?_
    have hz := ComputableInPolyTime.fst encGI encUnary
    have hk := ComputableInPolyTime.snd encGI encUnary
    have hvi := ComputableInPolyTime.listGetDWithInput (hvs.comp hz) (hi.comp hz) 0
    have hvk := ComputableInPolyTime.listGetDWithInput (hvs.comp hz) hk 0
    exact ComputableInPolyTime.decide_mem (encGraph_edges_polyTime (hG.comp hz)) (hvi.prod hvk)
  have hmapK : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ =>
        ((List.range z.1.2.length).filter fun k =>
          decide ((z.1.2.getD z.2 0, z.1.2.getD k 0) ∈ z.1.1.edges)).map fun k =>
            (3 * z.2 + 2, z.1.2.length, 3 * k)) encGI (encList encTr) := by
    refine ComputableInPolyTime.mapWithInput hfiltK ?_
    have hz := ComputableInPolyTime.fst encGI encUnary
    have hk := ComputableInPolyTime.snd encGI encUnary
    have h3c' : ComputableInPolyTime (fun _ : ((Graph × List ℕ) × ℕ) × ℕ => 3)
        (encPair encGI encUnary) encUnary := .const 3
    have h3k := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul.comp (h3c'.prod hk))
    exact (h3i2.comp hz).prod ((hnB.comp hz).prod h3k)
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hpair hmapJ) hmapK

theorem computableInPolyTime_cloudNCA :
    ComputableInPolyTime cloudNCA encGraph encNFA := by
  unfold cloudNCA
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have h0 := ComputableInPolyTime.decide_eq' hn (.const 0)
  have h1 := ComputableInPolyTime.decide_eq' hn (.const 1)
  have hv0 := ComputableInPolyTime.listGetDWithInput hvs (.const 0) 0
  have hloop := ComputableInPolyTime.decide_mem
    (encGraph_edges_polyTime ComputableInPolyTime.id') (hv0.prod hv0)
  have hsc := ComputableInPolyTime.bool_not.comp computableInPolyTime_isGraphStronglyConnected
  have h3g : ComputableInPolyTime (fun _ : Graph => 3) encGraph encUnary := .const 3
  have h3n : ComputableInPolyTime (fun G : Graph => 3 * G.distinctVertices.length)
      encGraph encUnary := ComputableInPolyTime.unary_mul.comp (h3g.prod hn)
  have hn1 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 1)
      encGraph encUnary := ComputableInPolyTime.unary_add.comp (hn.prod (.const 1))
  have hacc : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).flatMap fun i => [3 * i, 3 * i + 1])
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hi : ComputableInPolyTime (fun z : Graph × ℕ => z.2)
      (encPair encGraph encUnary) encUnary :=
      .snd _ _
    have h3c' : ComputableInPolyTime (fun _ : Graph × ℕ => 3)
        (encPair encGraph encUnary) encUnary := .const 3
    have h3iu := ComputableInPolyTime.unary_mul.comp (h3c'.prod hi)
    have h3i := ComputableInPolyTime.unary_to_binary.comp h3iu
    have h3i1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (h3iu.prod (.const 1)))
    exact computableInPolyTime_listPair h3i h3i1
  have htr := computableInPolyTime_cloudNCATrans.comp (ComputableInPolyTime.id'.prod hvs)
  have hmain := computableInPolyTime_encNFAMk h3n hn1 (.const 0) htr hacc
  exact ComputableInPolyTime.ite' h0 (.const nonDBPNCA)
    (ComputableInPolyTime.ite' h1
      (ComputableInPolyTime.ite' hloop (.const trivDBPNCA) (.const nonDBPNCA))
      (ComputableInPolyTime.ite' hsc (.const nonDBPNCA) hmain))

/-- Core equivalence for **Lemma `lem:NPh`** (`arXiv:1811.00483`, `main.tex:1562–1686`):
`cloudNCA G ∈ NCADBPProblem ↔ G ∈ DirHamCycle`. -/
theorem cloudNCA_mem_ncaDBPProblem_iff (G : Graph) :
    cloudNCA G ∈ NCADBPProblem ↔ G ∈ DirHamCycle := by
  let vs := G.distinctVertices
  let n := vs.length
  by_cases hn0 : n = 0
  · rw [cloudNCA_eq_nonDBPNCA_of_zero hn0]
    refine ⟨fun h => absurd h nonDBPNCA_not_mem_ncaDBPProblem, fun ⟨p, _, hmem, hne, _⟩ => ?_⟩
    exfalso
    cases p with
    | nil => exact hne rfl
    | cons v _ =>
      have hv : v ∈ vs := Graph.mem_distinctVertices.2 ((hmem v).1 List.mem_cons_self)
      have := List.length_pos_of_mem hv; omega
  · by_cases hn1 : n = 1
    · rw [cloudNCA_eq_of_one hn1]
      by_cases hloop : (vs.getD 0 0, vs.getD 0 0) ∈ G.edges
      · simp only [show (G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∈ G.edges from
          hloop, ↓reduceIte]
        refine ⟨fun _ => ?_, fun _ => trivDBPNCA_mem_ncaDBPProblem⟩
        cases hvs : vs with
        | nil => simp [n, hvs] at hn1
        | cons v0 tl =>
          have htl : tl = [] := List.eq_nil_of_length_eq_zero (by
            have : tl.length + 1 = 1 := by simpa [n, hvs] using hn1
            omega)
          subst htl
          refine ⟨[v0], List.nodup_singleton v0, fun v => ?_, by simp, ?_⟩
          · rw [← Graph.mem_distinctVertices]; simp [vs, hvs]
          · rw [Cycle.chain_coe_iff_isChain_append_take_one]; simpa [hvs] using hloop
      · simp only [show (G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∉ G.edges from
          hloop, ↓reduceIte]
        refine ⟨fun h => absurd h nonDBPNCA_not_mem_ncaDBPProblem, fun ⟨p, hnd, hmem, hne,
          hch⟩ => ?_⟩
        exfalso
        cases hvs : vs with
        | nil => simp [n, hvs] at hn1
        | cons v0 tl =>
          have htl : tl = [] := List.eq_nil_of_length_eq_zero (by
            have : tl.length + 1 = 1 := by simpa [n, hvs] using hn1
            omega)
          subst htl
          have hp_eq : p = [v0] := by
            cases p with
            | nil => exact absurd rfl hne
            | cons x xs =>
              have hx : x = v0 := by
                simpa [vs, hvs] using Graph.mem_distinctVertices.2 ((hmem x).1 List.mem_cons_self)
              subst hx
              cases xs with
              | nil => rfl
              | cons y ys =>
                have hy : y = x := by
                  simpa [vs, hvs] using Graph.mem_distinctVertices.2
                    ((hmem y).1 (List.mem_cons_of_mem _ List.mem_cons_self))
                subst hy; exact absurd List.mem_cons_self (List.nodup_cons.1 hnd).1
          subst hp_eq
          rw [Cycle.chain_coe_iff_isChain_append_take_one] at hch
          exact hloop (by simpa [hvs] using hch)
    · have hn2 : 2 ≤ n := by omega
      by_cases hsc : isGraphStronglyConnected G = true
      · -- Main case: `n ≥ 2` and `G` is strongly connected!
        have hA_eq : cloudNCA G =
            { numStates := 3 * n, numAlpha := n + 1, start := 0,
              accept := (List.range n).flatMap fun i => [3 * i, 3 * i + 1],
              trans := cloudNCATrans G vs } := by
          simp [cloudNCA, n, vs, hn0, hn1, hsc]
        have hwf : (cloudNCA G).WellFormed := cloudNCA_wellFormed G
        let A := (cloudNCA G).toFinAutomaton hwf
        have hnumS : (cloudNCA G).numStates = 3 * n := by rw [hA_eq]
        have hnumA : (cloudNCA G).numAlpha = n + 1 := by rw [hA_eq]
        have hacc_eq : (cloudNCA G).accept =
            (List.range n).flatMap fun i => [3 * i, 3 * i + 1] := congrArg EncNFA.accept hA_eq
        have htr_eq : (cloudNCA G).trans = cloudNCATrans G vs := congrArg EncNFA.trans hA_eq
        have hstart_eq : (cloudNCA G).start = 0 := congrArg EncNFA.start hA_eq
        -- Helper state constructors `pSt i, qSt i, rSt i` and letter constructors `aLet i,
        -- hashLet`.
        let pSt (i : Fin n) : Fin (cloudNCA G).numStates := ⟨3 * i.val, by omega⟩
        let qSt (i : Fin n) : Fin (cloudNCA G).numStates := ⟨3 * i.val + 1, by omega⟩
        let rSt (i : Fin n) : Fin (cloudNCA G).numStates := ⟨3 * i.val + 2, by omega⟩
        let aLet (i : Fin n) : Fin (cloudNCA G).numAlpha := ⟨i.val, by omega⟩
        let hashLet : Fin (cloudNCA G).numAlpha := ⟨n, by omega⟩
        have haLet_inj : ∀ {x y : Fin n}, aLet x = aLet y → x = y := fun h =>
          Fin.ext (congrArg (Fin.val : Fin (cloudNCA G).numAlpha → ℕ) h)
        have hAstart : A.start = pSt ⟨0, by omega⟩ :=
          Fin.ext (by rw [EncNFA.toFinAutomaton_start]; exact hstart_eq)
        have hp_acc : ∀ i : Fin n, pSt i ∈ A.accept := fun i => by
          rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
          exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [pSt]⟩
        have hq_acc : ∀ i : Fin n, qSt i ∈ A.accept := fun i => by
          rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
          exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [qSt]⟩
        have hr_nacc : ∀ i : Fin n, rSt i ∉ A.accept := fun i h => by
          rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq] at h
          obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
          simp only [List.mem_cons, List.not_mem_nil, or_false, rSt] at hj
          omega
        have hstep_pq : ∀ i : Fin n, qSt i ∈ A.step (pSt i) (aLet i) := fun i => by
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq]
          dsimp only [cloudNCATrans]
          exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [pSt, qSt, aLet]⟩
        have hstep_pr : ∀ i j : Fin n, j ≠ i → rSt i ∈ A.step (pSt i) (aLet j) := fun i j hji => by
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq]
          dsimp only [cloudNCATrans]
          refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq, pSt, rSt, aLet]
          exact Or.inl (Or.inr ⟨j.val, ⟨j.isLt, fun h => hji (Fin.ext h)⟩, rfl⟩)
        have hstep_qp : ∀ i : Fin n, pSt i ∈ A.step (qSt i) hashLet := fun i => by
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq]
          dsimp only [cloudNCATrans]
          exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt,
            by simp [pSt, qSt, hashLet, n]⟩
        have hstep_rp : ∀ i k : Fin n,
            (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges → pSt k ∈ A.step (rSt i) hashLet := by
          intro i k hed
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq]
          dsimp only [cloudNCATrans]
          refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq, pSt, rSt, hashLet, n]
          exact Or.inr ⟨k.val, ⟨k.isLt, hed⟩, rfl⟩
        -- Exact characterization of transitions out of `pSt i`, `qSt i`, `rSt i`.
        have hstep_from_p : ∀ (i : Fin n) (a : Fin (cloudNCA G).numAlpha)
            (s : Fin (cloudNCA G).numStates), s ∈ A.step (pSt i) a →
              (a = aLet i ∧ s = qSt i) ∨ (∃ j : Fin n, j ≠ i ∧ a = aLet j ∧ s = rSt i) := by
          intro i a s hs
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq] at hs
          simp only [cloudNCATrans, List.mem_flatMap, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Prod.mk.injEq, pSt] at hs
          obtain ⟨i', hi', hcase⟩ := hs
          rcases hcase with ((⟨h1, h2, h3⟩ | ⟨h1, _, _⟩) | ⟨j, ⟨hj, hji⟩, h1, h2, h3⟩) |
            ⟨k, _, h1, _, _⟩
          · have hiEq : i' = i.val := by omega
            subst hiEq
            exact Or.inl ⟨Fin.ext h2, Fin.ext h3⟩
          · omega
          · have hiEq : i' = i.val := by omega
            subst hiEq
            exact Or.inr ⟨⟨j, hj⟩, fun h => hji (congrArg Fin.val h), Fin.ext h2.symm,
              Fin.ext h3.symm⟩
          · omega
        have hstep_from_q : ∀ (i : Fin n) (a : Fin (cloudNCA G).numAlpha)
            (s : Fin (cloudNCA G).numStates), s ∈ A.step (qSt i) a →
              a = hashLet ∧ s = pSt i := by
          intro i a s hs
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq] at hs
          simp only [cloudNCATrans, List.mem_flatMap, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Prod.mk.injEq, qSt] at hs
          obtain ⟨i', hi', hcase⟩ := hs
          rcases hcase with ((⟨h1, _, _⟩ | ⟨h1, h2, h3⟩) | ⟨_, _, h1, _, _⟩) | ⟨_, _, h1, _, _⟩
          · omega
          · have hiEq : i' = i.val := by omega
            subst hiEq
            exact ⟨Fin.ext h2, Fin.ext h3⟩
          · omega
          · omega
        have hstep_from_r : ∀ (i : Fin n) (a : Fin (cloudNCA G).numAlpha)
            (s : Fin (cloudNCA G).numStates), s ∈ A.step (rSt i) a →
              a = hashLet ∧ ∃ k : Fin n, (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges ∧
                s = pSt k := by
          intro i a s hs
          rw [EncNFA.mem_toFinAutomaton_step, htr_eq] at hs
          simp only [cloudNCATrans, List.mem_flatMap, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Prod.mk.injEq, rSt] at hs
          obtain ⟨i', hi', hcase⟩ := hs
          rcases hcase with ((⟨h1, _, _⟩ | ⟨h1, _, _⟩) | ⟨_, _, h1, _, _⟩) | ⟨k, ⟨hk, hed⟩, h1, h2,
            h3⟩
          · omega
          · omega
          · omega
          · have hiEq : i' = i.val := by omega
            subst hiEq
            exact ⟨Fin.ext h2.symm, ⟨k, hk⟩, hed, Fin.ext h3.symm⟩
        -- Every word `u (a_i #)^ω` with `u ∈ (Σ'#)^*` belongs to `L(A)` by strong connectivity.
        have hword_mem_A : ∀ (u : List (Fin n)) (target : Fin n),
            let pref : List (Fin (cloudNCA G).numAlpha) := u.flatMap fun c => [aLet c, hashLet]
            let w : ωSequence (Fin (cloudNCA G).numAlpha) := ⟨fun t =>
              if h : t < pref.length then pref[t]'h
              else if (t - pref.length) % 2 = 0 then aLet target else hashLet⟩
            w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept) := by
          intro u target pref w
          have hsc' := (isGraphStronglyConnected_eq_true_iff G).1 hsc
          -- From any `j : Fin n`, there is an out-neighbor `outOf j` (since `n ≥ 2` and strongly
          -- connected).
          have hout : ∀ j : Fin n, ∃ k : Fin n, (vs.getD j.val 0, vs.getD k.val 0) ∈ G.edges := by
            intro j
            let other : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hne : other ≠ j := by
              intro h; have hv := congrArg Fin.val h; dsimp only [other] at hv
              split_ifs at hv with hj0 <;> simp at hv <;> omega
            obtain ⟨k, p, hp0, hplast, hpstep⟩ := hsc' j other
            have hkpos : 0 < k := by
              by_contra h0; have hk0 : k = 0 := by omega
              subst hk0
              have : p 0 = p (Fin.last 0) := rfl
              exact hne (hplast.symm.trans (this.symm.trans hp0))
            have hp0' : p (⟨0, hkpos⟩ : Fin k).castSucc = j := hp0
            exact ⟨p (⟨0, hkpos⟩ : Fin k).succ, by rw [← hp0']; exact hpstep ⟨0, hkpos⟩⟩
          -- Walk `u` from `pSt 0` to some `pSt mid`.
          have hwalk_u : ∀ (v : List (Fin n)),
              ∃ (mid : Fin n) (r : ℕ → Fin (cloudNCA G).numStates),
                r 0 = pSt ⟨0, by omega⟩ ∧ r (2 * v.length) = pSt mid ∧
                ∀ t (ht : t < (v.flatMap fun c => [aLet c, hashLet]).length),
                  r (t + 1) ∈ A.step (r t) ((v.flatMap fun c => [aLet c, hashLet])[t]'ht) := by
            intro v
            induction v using List.reverseRecOn with
            | nil => exact ⟨⟨0, by omega⟩, fun _ => pSt ⟨0, by omega⟩, rfl, rfl,
              fun _ h => by simp at h⟩
            | append_singleton v c ih =>
              obtain ⟨mid, r, hr0, hrend, hrstep⟩ := ih
              have hlen_v : (v.flatMap fun c => [aLet c, hashLet]).length = 2 * v.length := by
                induction v with | nil => rfl | cons _ _ _ => simp; omega
              by_cases hcm : c = mid
              · refine ⟨mid, fun t => if t ≤ 2 * v.length then r t
                  else if t = 2 * v.length + 1 then qSt mid else pSt mid,
                  by simp [hr0], by simp; omega, fun t ht => ?_⟩
                revert ht
                rw [List.flatMap_append]
                intro ht
                by_cases ht1 : t < 2 * v.length
                · have htl : t < (v.flatMap fun c => [aLet c, hashLet]).length := by omega
                  simp only [List.getElem_append_left htl, show t ≤ 2 * v.length by omega,
                    show t + 1 ≤ 2 * v.length by omega, ↓reduceIte]
                  exact hrstep t htl
                · simp only [List.flatMap_singleton] at ht ⊢
                  have hlen_tot : (v.flatMap fun c => [aLet c, hashLet]).length = 2 * v.length :=
                    hlen_v
                  by_cases ht2 : t = 2 * v.length
                  · subst ht2
                    rw [List.getElem_append_right (by omega)]
                    simp only [hlen_tot, Nat.sub_self, List.getElem_cons_zero, le_refl, ↓reduceIte,
                      show ¬(2 * v.length + 1 ≤ 2 * v.length) by omega, hrend, hcm]
                    exact hstep_pq mid
                  · have ht3 : t = 2 * v.length + 1 := by
                      rw [List.length_append, hlen_tot] at ht; simp at ht; omega
                    subst ht3
                    rw [List.getElem_append_right (by omega)]
                    simp only [hlen_tot, show 2 * v.length + 1 - 2 * v.length = 1 by omega,
                      List.getElem_cons_succ, List.getElem_cons_zero,
                      show ¬(2 * v.length + 1 ≤ 2 * v.length) by omega,
                      show ¬(2 * v.length + 2 ≤ 2 * v.length) by omega,
                      show 2 * v.length + 2 ≠ 2 * v.length + 1 by omega, ↓reduceIte]
                    exact hstep_qp mid
              · obtain ⟨nxt, hed⟩ := hout mid
                refine ⟨nxt, fun t => if t ≤ 2 * v.length then r t
                  else if t = 2 * v.length + 1 then rSt mid else pSt nxt,
                  by simp [hr0], by simp; omega, fun t ht => ?_⟩
                revert ht
                rw [List.flatMap_append]
                intro ht
                by_cases ht1 : t < 2 * v.length
                · have htl : t < (v.flatMap fun c => [aLet c, hashLet]).length := by omega
                  simp only [List.getElem_append_left htl, show t ≤ 2 * v.length by omega,
                    show t + 1 ≤ 2 * v.length by omega, ↓reduceIte]
                  exact hrstep t htl
                · simp only [List.flatMap_singleton] at ht ⊢
                  have hlen_tot : (v.flatMap fun c => [aLet c, hashLet]).length = 2 * v.length :=
                    hlen_v
                  by_cases ht2 : t = 2 * v.length
                  · subst ht2
                    rw [List.getElem_append_right (by omega)]
                    simp only [hlen_tot, Nat.sub_self, List.getElem_cons_zero, le_refl, ↓reduceIte,
                      show ¬(2 * v.length + 1 ≤ 2 * v.length) by omega, hrend]
                    exact hstep_pr mid c hcm
                  · have ht3 : t = 2 * v.length + 1 := by
                      rw [List.length_append, hlen_tot] at ht; simp at ht; omega
                    subst ht3
                    rw [List.getElem_append_right (by omega)]
                    simp only [hlen_tot, show 2 * v.length + 1 - 2 * v.length = 1 by omega,
                      List.getElem_cons_succ, List.getElem_cons_zero,
                      show ¬(2 * v.length + 1 ≤ 2 * v.length) by omega,
                      show ¬(2 * v.length + 2 ≤ 2 * v.length) by omega,
                      show 2 * v.length + 2 ≠ 2 * v.length + 1 by omega, ↓reduceIte]
                    exact hstep_rp mid nxt hed
          obtain ⟨mid, rPref, hrPref0, hrPrefEnd, hrPrefStep⟩ := hwalk_u u
          have hprefLen : pref.length = 2 * u.length := by
            dsimp only [pref]
            induction u with | nil => rfl | cons _ _ _ => simp; omega
          -- From `mid`, follow a shortest path `path` to `target` in `G` while reading `(a_target
          -- #)^*`.
          have hexPath : ∃ k : ℕ, ∃ path : Fin (k + 1) → Fin n,
              path 0 = mid ∧ path (Fin.last k) = target ∧
              (∀ j : Fin k, (vs.getD (path j.castSucc).val 0,
                vs.getD (path j.succ).val 0) ∈ G.edges) :=
            hsc' mid target
          let d := Nat.find hexPath
          obtain ⟨path, hpath0, hpathEnd, hpathStep⟩ := Nat.find_spec hexPath
          have hpath_ne : ∀ j : Fin d, path j.castSucc ≠ target := fun j hEq =>
            Nat.find_min hexPath j.isLt
              ⟨fun i => path ⟨i.val, by omega⟩, hpath0, hEq,
                fun i => by have h := hpathStep ⟨i.val, by omega⟩; simpa using h⟩
          -- Splice `rPref` (length `2*|u|`), `path` (length `2*d`), and `(pSt target, qSt
          -- target)^ω`!
          let ρfn : ℕ → Fin (cloudNCA G).numStates := fun t =>
            if t ≤ pref.length then rPref t
            else
              let m := t - pref.length
              if hm : m < 2 * d then
                if m % 2 = 0 then pSt (path ⟨m / 2, by omega⟩)
                else rSt (path ⟨m / 2, by omega⟩)
              else
                if m % 2 = 0 then pSt target else qSt target
          let ρ : ωSequence (Fin (cloudNCA G).numStates) := ⟨ρfn⟩
          refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρ, PointedNA.isRunInf_iff.2 ⟨?_, fun t => ?_⟩,
            coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨pref.length + 2 * d, fun t ht => ?_⟩)⟩
          · change ρfn 0 = A.start
            dsimp only [ρfn]
            simp only [Nat.zero_le, ↓reduceIte, hrPref0, hAstart]
          · change ρfn (t + 1) ∈ A.step (ρfn t) (w.get t)
            dsimp only [ρfn, w]
            by_cases ht1 : t < pref.length
            · simp only [ht1, show t ≤ pref.length by omega, show t + 1 ≤ pref.length by omega,
                ↓reduceIte, ↓reduceDIte]
              exact hrPrefStep t ht1
            · simp only [ht1, ↓reduceDIte]
              by_cases hteq : t = pref.length
              · subst hteq
                simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_mod,
                  Nat.add_sub_cancel_left, hprefLen, hrPrefEnd, ← hpath0]
                have hnot1 : ¬(2 * u.length + 1 ≤ 2 * u.length) := by omega
                simp only [hnot1, ↓reduceIte]
                by_cases hd0 : d = 0
                · have htarg : path 0 = target := by
                    have h0l : (0 : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hd0])
                    exact (congrArg path h0l).trans hpathEnd
                  simp only [hd0, Nat.mul_zero, Nat.not_lt_zero, ↓reduceDIte, htarg]
                  exact hstep_pq target
                · have h1lt : 1 < 2 * d := by omega
                  simp only [h1lt, ↓reduceDIte, show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte,
                    show (1 : ℕ) / 2 = 0 by decide]
                  exact hstep_pr (path 0) target (Ne.symm (hpath_ne ⟨0, by omega⟩))
              · have hnot0 : ¬(t ≤ pref.length) := by omega
                have hnot1 : ¬(t + 1 ≤ pref.length) := by omega
                simp only [hnot0, hnot1, ↓reduceIte]
                have hm1 : t + 1 - pref.length = t - pref.length + 1 := by omega
                simp only [hm1]
                by_cases hmlt : t - pref.length < 2 * d
                · simp only [hmlt, ↓reduceDIte]
                  by_cases hmpar : (t - pref.length) % 2 = 0
                  · have hm1lt : t - pref.length + 1 < 2 * d := by omega
                    have hm1par : ¬((t - pref.length + 1) % 2 = 0) := by omega
                    have hdiv : (t - pref.length + 1) / 2 = (t - pref.length) / 2 := by omega
                    simp only [hmpar, hm1lt, hm1par, ↓reduceDIte, ↓reduceIte]
                    have hpeq : (⟨(t - pref.length + 1) / 2, by omega⟩ : Fin (d + 1)) =
                        (⟨(t - pref.length) / 2, by omega⟩ : Fin d).castSucc :=
                      Fin.ext (by simp [hdiv])
                    have hpeq2 : (⟨(t - pref.length) / 2, by omega⟩ : Fin (d + 1)) =
                        (⟨(t - pref.length) / 2, by omega⟩ : Fin d).castSucc := Fin.ext rfl
                    rw [hpeq, hpeq2]
                    exact hstep_pr _ target (Ne.symm (hpath_ne ⟨(t - pref.length) / 2, by omega⟩))
                  · have hm1par : (t - pref.length + 1) % 2 = 0 := by omega
                    have hdiv : (t - pref.length + 1) / 2 = (t - pref.length) / 2 + 1 := by omega
                    simp only [hmpar, hm1par, ↓reduceIte]
                    by_cases hm1lt : t - pref.length + 1 < 2 * d
                    · simp only [hm1lt, ↓reduceDIte]
                      have hpeq1 : (⟨(t - pref.length) / 2, by omega⟩ : Fin (d + 1)) =
                          (⟨(t - pref.length) / 2, by omega⟩ : Fin d).castSucc := Fin.ext rfl
                      have hpeq2 : (⟨(t - pref.length + 1) / 2, by omega⟩ : Fin (d + 1)) =
                          (⟨(t - pref.length) / 2, by omega⟩ : Fin d).succ :=
                        Fin.ext (by simp [hdiv])
                      rw [hpeq1, hpeq2]
                      exact hstep_rp _ _ (hpathStep ⟨(t - pref.length) / 2, by omega⟩)
                    · simp only [hm1lt, ↓reduceDIte]
                      have hlast : (t - pref.length) / 2 + 1 = d := by omega
                      have hpeq1 : (⟨(t - pref.length) / 2, by omega⟩ : Fin (d + 1)) =
                          (⟨(t - pref.length) / 2, by omega⟩ : Fin d).castSucc := Fin.ext rfl
                      have hpeq2 : (⟨(t - pref.length) / 2, by omega⟩ : Fin d).succ = Fin.last d :=
                        Fin.ext (by simp [hlast])
                      have hstep := hstep_rp _ _ (hpathStep ⟨(t - pref.length) / 2, by omega⟩)
                      rw [hpeq2, hpathEnd] at hstep
                      rwa [hpeq1]
                · have hm1nlt : ¬(t - pref.length + 1 < 2 * d) := by omega
                  simp only [hmlt, hm1nlt, ↓reduceDIte]
                  by_cases hmpar : (t - pref.length) % 2 = 0
                  · simp only [hmpar, show ¬((t - pref.length + 1) % 2 = 0) by omega, ↓reduceIte]
                    exact hstep_pq target
                  · simp only [hmpar, show (t - pref.length + 1) % 2 = 0 by omega, ↓reduceIte]
                    exact hstep_qp target
          · change ρfn t ∈ A.accept
            dsimp only [ρfn]
            by_cases htle : t ≤ pref.length
            · have hteq : t = pref.length := by omega
              simp only [hteq, le_refl, ↓reduceIte, hprefLen, hrPrefEnd]
              exact hp_acc mid
            · simp only [htle, ↓reduceIte, show ¬(t - pref.length < 2 * d) by omega, ↓reduceDIte]
              split_ifs
              · exact hp_acc target
              · exact hq_acc target
        -- Now prove `cloudNCA G ∈ NCADBPProblem ↔ G ∈ DirHamCycle`!
        rw [mem_ncaDBPProblem_iff]
        constructor
        · rintro ⟨_, hDBP⟩
          obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
          have hpr' := PointedNA.isPruning_iff.1 hpr
          have hdet' := PointedNA.isDeterministic_iff.1 hdet
          have hDstart : D.start = pSt ⟨0, by omega⟩ := hpr'.1.trans hAstart
          -- Helper: any accepting run of `D` on `u (a_target #)^ω` must eventually hit `pSt
          -- target`.
          have hhits_target : ∀ (u : List (Fin n)) (target : Fin n),
              let pref : List (Fin (cloudNCA G).numAlpha) := u.flatMap fun c => [aLet c, hashLet]
              let w : ωSequence (Fin (cloudNCA G).numAlpha) := ⟨fun t =>
                if h : t < pref.length then pref[t]'h
                else if (t - pref.length) % 2 = 0 then aLet target else hashLet⟩
              ∃ ρ : ωSequence (Fin (cloudNCA G).numStates),
                D.IsRunInf w ρ ∧ ∃ M, pref.length ≤ M ∧ M % 2 = 0 ∧ ρ M = pSt target := by
            intro u target pref w
            have hwD : w ∈ D.omegaLanguage (coBuchiCond A.accept) := by
              rw [hlang]; exact hword_mem_A u target
            obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hwD
            have hρ' := PointedNA.isRunInf_iff.1 hρ
            rw [coBuchiCond_iff, Filter.eventually_atTop] at hAcc
            obtain ⟨N, hN⟩ := hAcc
            have hprefLen : pref.length = 2 * u.length := by
              dsimp only [pref]
              induction u with | nil => rfl | cons _ _ _ => simp; omega
            -- By induction, at every even step `2*m`, `ρ (2*m)` is some `pSt i`!
            have heven : ∀ m, ∃ i : Fin n, ρ (2 * m) = pSt i := by
              intro m
              induction m with
              | zero => exact ⟨⟨0, by omega⟩, hρ'.1.trans hDstart⟩
              | succ m ih =>
                obtain ⟨i, hi⟩ := ih
                have h1A : ρ (2 * m + 1) ∈ A.step (pSt i) (w (2 * m)) :=
                  hi ▸ hpr'.2 _ _ (hρ'.2 (2 * m))
                have h2A : ρ (2 * m + 2) ∈ A.step (ρ (2 * m + 1)) (w (2 * m + 1)) :=
                  hpr'.2 _ _ (hρ'.2 (2 * m + 1))
                rcases hstep_from_p i (w (2 * m)) (ρ (2 * m + 1)) h1A with ⟨_, hq⟩ | ⟨_, _, _, hr⟩
                · rw [hq] at h2A
                  exact ⟨i, (hstep_from_q i _ _ h2A).2⟩
                · rw [hr] at h2A
                  obtain ⟨_, k, _, hk⟩ := hstep_from_r i _ _ h2A
                  exact ⟨k, hk⟩
            let M := 2 * (max u.length N)
            obtain ⟨i, hi⟩ := heven (max u.length N)
            have hMge : pref.length ≤ M := by omega
            have hMnot : ¬(M < pref.length) := by omega
            have hMpar : (M - pref.length) % 2 = 0 := by omega
            have hwM : w M = aLet target := by simp [w, hMnot, hMpar]
            have hst : ρ (M + 1) ∈ A.step (pSt i) (aLet target) := by
              rw [← hi, ← hwM]; exact hpr'.2 _ _ (hρ'.2 M)
            rcases hstep_from_p i (aLet target) (ρ (M + 1)) hst with ⟨ha, _⟩ | ⟨_, _, _, hr⟩
            · have hit : i = target := Fin.ext (congrArg Fin.val ha).symm
              exact ⟨ρ, hρ, M, hMge, by omega, by rwa [← hit]⟩
            · exact absurd (hr ▸ hN (M + 1) (by omega)) (hr_nacc i)
          -- Every `j : Fin n` is reachable from `pSt 0` in `D` via some even-length word `u_j`.
          have hreach_p : ∀ j : Fin n,
            ∃ (u : List (Fin n)) (ρ : ωSequence (Fin (cloudNCA G).numStates)),
              let pref := u.flatMap fun c => [aLet c, hashLet]
              (∀ t (ht : t < pref.length), ρ (t + 1) ∈ D.step (ρ t) (pref[t]'ht)) ∧
              ρ 0 = pSt ⟨0, by omega⟩ ∧ ρ pref.length = pSt j := by
            intro j
            obtain ⟨ρ, hρ, M, _, hMeven, hρM⟩ := hhits_target [] j
            have hρ' := PointedNA.isRunInf_iff.1 hρ
            refine ⟨List.replicate (M / 2) j, ρ, fun t ht => ?_, hρ'.1.trans hDstart, ?_⟩
            · have hlen : ((List.replicate (M / 2) j).flatMap fun c => [aLet c, hashLet]).length =
              M := by
                have : ∀ m, ((List.replicate m j).flatMap fun c => [aLet c, hashLet]).length =
                    2 * m := fun m => by
                  induction m with
                  | zero => rfl
                  | succ m ihm => simp [List.replicate_succ, ihm]; omega
                rw [this]; omega
              have hget : ((List.replicate (M / 2) j).flatMap fun c => [aLet c, hashLet])[t]'ht =
                  if t % 2 = 0 then aLet j else hashLet := by
                have hgen : ∀ m t (ht' : t < ((List.replicate m j).flatMap fun c => [aLet c,
                  hashLet]).length),
                    ((List.replicate m j).flatMap fun c => [aLet c, hashLet])[t]'ht' =
                      if t % 2 = 0 then aLet j else hashLet := fun m => by
                  induction m with
                  | zero => intro _ h; simp at h
                  | succ m ihm =>
                    intro t ht'
                    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append,
                      List.nil_append] at ht' ⊢
                    match t with
                    | 0 => simp
                    | 1 => simp
                    | t + 2 =>
                      simp only [List.getElem_cons_succ]
                      rw [ihm t (by simpa using ht')]
                      simp
                exact hgen (M / 2) t ht
              rw [hget]
              simpa using hρ'.2 t
            · have hlen : ((List.replicate (M / 2) j).flatMap fun c => [aLet c, hashLet]).length =
                M := by
                have : ∀ m, ((List.replicate m j).flatMap fun c => [aLet c, hashLet]).length =
                    2 * m := fun m => by
                  induction m with
                  | zero => rfl
                  | succ m ihm => simp [List.replicate_succ, ihm]; omega
                rw [this]; omega
              rwa [hlen]
          -- Extract the unique deterministic transition `f : Fin n → Fin n` from each `rSt j` in
          -- `D`, and prove `f` is strongly connected!
          have hf_ex : ∀ j : Fin n, ∃ k : Fin n,
              (vs.getD j.val 0, vs.getD k.val 0) ∈ G.edges ∧ pSt k ∈ D.step (rSt j) hashLet := by
            intro j
            obtain ⟨u, ρu, hρuStep, hρu0, hρuEnd⟩ := hreach_p j
            let target : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hne : target ≠ j := by
              intro h; have hv := congrArg Fin.val h; dsimp only [target] at hv
              split_ifs at hv with hj0 <;> simp at hv <;> omega
            obtain ⟨ρ, hρ, _, _, _, _⟩ := hhits_target u target
            have hρ' := PointedNA.isRunInf_iff.1 hρ
            let pref := u.flatMap fun c => [aLet c, hashLet]
            have hagree : ∀ t ≤ pref.length, ρ t = ρu t := by
              intro t
              induction t with
              | zero => intro _; rw [hρ'.1, hDstart, hρu0]
              | succ t ih =>
                intro ht
                have ht' : t < pref.length := by omega
                have h1 := hρ'.2 t
                have h2 := hρuStep t ht'
                rw [ih (by omega)] at h1
                have h1' : ρ (t + 1) ∈ D.step (ρu t) (pref[t]'ht') := by
                  change ρ (t + 1) ∈ D.step (ρu t)
                    (if h : t < pref.length then pref[t]'h
                     else if (t - pref.length) % 2 = 0 then aLet target else hashLet) at h1
                  simpa only [ht', ↓reduceDIte] using h1
                exact hdet' _ _ h1' h2
            have hρend : ρ pref.length = pSt j := (hagree pref.length le_rfl).trans hρuEnd
            have hst1 : ρ (pref.length + 1) ∈ D.step (pSt j) (aLet target) := by
              have h := hρ'.2 pref.length
              rw [hρend] at h
              simpa [pref] using h
            have h1A := hpr'.2 _ _ hst1
            rcases hstep_from_p j (aLet target) (ρ (pref.length +
              1)) h1A with ⟨ha, _⟩ | ⟨_, _, _, hr⟩
            · exact absurd (haLet_inj ha) hne
            · have hst2 : ρ (pref.length + 2) ∈ D.step (rSt j) hashLet := by
                have h := hρ'.2 (pref.length + 1)
                rw [hr] at h
                simpa [pref, show ¬(pref.length + 1 < pref.length) by omega,
                  show (pref.length + 1 - pref.length) % 2 ≠ 0 by omega] using h
              obtain ⟨_, k, hed, hk⟩ := hstep_from_r j hashLet _ (hpr'.2 _ _ hst2)
              exact ⟨k, hed, hk ▸ hst2⟩
          let f (j : Fin n) : Fin n := (hf_ex j).choose
          have hf_edge : ∀ j : Fin n, (vs.getD j.val 0, vs.getD (f j).val 0) ∈ G.edges :=
            fun j => (hf_ex j).choose_spec.1
          have hf_step : ∀ j : Fin n, pSt (f j) ∈ D.step (rSt j) hashLet :=
            fun j => (hf_ex j).choose_spec.2
          have hf_reach_ne : ∀ j target : Fin n, target ≠ j → ∃ m ≥ 1, f^[m] j = target := by
            intro j target hne
            obtain ⟨u, ρu, hρuStep, hρu0, hρuEnd⟩ := hreach_p j
            obtain ⟨ρ, hρ, M, hMge, hMeven, hρM⟩ := hhits_target u target
            have hρ' := PointedNA.isRunInf_iff.1 hρ
            let pref := u.flatMap fun c => [aLet c, hashLet]
            have hprefLen : pref.length = 2 * u.length := by
              dsimp only [pref]
              induction u with | nil => rfl | cons _ _ _ => simp; omega
            have hagree : ∀ t ≤ pref.length, ρ t = ρu t := by
              intro t
              induction t with
              | zero => intro _; rw [hρ'.1, hDstart, hρu0]
              | succ t ih =>
                intro ht
                have ht' : t < pref.length := by omega
                have h1 := hρ'.2 t
                have h2 := hρuStep t ht'
                rw [ih (by omega)] at h1
                have h1' : ρ (t + 1) ∈ D.step (ρu t) (pref[t]'ht') := by
                  change ρ (t + 1) ∈ D.step (ρu t)
                    (if h : t < pref.length then pref[t]'h
                     else if (t - pref.length) % 2 = 0 then aLet target else hashLet) at h1
                  simpa only [ht', ↓reduceDIte] using h1
                exact hdet' _ _ h1' h2
            -- As long as `f^[s] j ≠ target`, `D` steps `pSt (f^[s] j) → rSt (f^[s] j) → pSt
            -- (f^[s+1] j)`!
            have hnot_all : ¬ ∀ s ≤ (M - pref.length) / 2, f^[s] j ≠ target := by
              intro hall
              have htrack : ∀ s ≤ (M - pref.length) / 2, ρ (pref.length + 2 * s) =
                pSt (f^[s] j) := by
                intro s
                induction s with
                | zero => intro _; simpa using (hagree pref.length le_rfl).trans hρuEnd
                | succ s ih =>
                  intro hs
                  have hcur := ih (by omega)
                  have hne_s : f^[s] j ≠ target := hall s (by omega)
                  have hst1 : ρ (pref.length + 2 * s +
                    1) ∈ D.step (pSt (f^[s] j)) (aLet target) := by
                    have h := hρ'.2 (pref.length + 2 * s)
                    rw [hcur] at h
                    have hw1 : (if h : pref.length + 2 * s < pref.length then pref[pref.length +
                      2 * s]'h
                      else if (pref.length + 2 * s - pref.length) % 2 = 0 then aLet target
                      else hashLet) = aLet target := by
                      rw [dite_eq_right fun hlt => by omega]
                      simp
                    exact hw1 ▸ h
                  rcases hstep_from_p (f^[s] j) (aLet target) _ (hpr'.2 _ _ hst1) with
                    ⟨ha, _⟩ | ⟨_, _, _, hr⟩
                  · exact absurd (haLet_inj ha.symm) hne_s
                  · have hst2 : ρ (pref.length + 2 * (s + 1)) ∈ D.step (rSt (f^[s] j)) hashLet := by
                      have h := hρ'.2 (pref.length + 2 * s + 1)
                      rw [hr] at h
                      have hw2 : (if h : pref.length + 2 * s + 1 < pref.length then
                        pref[pref.length + 2 * s + 1]'h
                        else if (pref.length + 2 * s + 1 - pref.length) % 2 = 0 then aLet target
                        else hashLet) = hashLet := by
                        rw [dite_eq_right fun hlt => by omega]
                        simp [show (pref.length + 2 * s + 1 - pref.length) % 2 ≠ 0 by omega]
                      have hidx2 : pref.length + 2 * s + 1 + 1 = pref.length + 2 * (s + 1) := by
                        omega
                      exact hidx2 ▸ hw2 ▸ h
                    have hEq := hdet' _ _ hst2 (hf_step (f^[s] j))
                    rwa [Function.iterate_succ_apply']
              have hMtr := htrack ((M - pref.length) / 2) le_rfl
              have hidx : pref.length + 2 * ((M - pref.length) / 2) = M := by
                have hpe : pref.length % 2 = 0 := by rw [hprefLen]; omega
                have hge : pref.length ≤ M := hMge
                omega
              rw [hidx, hρM] at hMtr
              have : f^[(M - pref.length) / 2] j = target :=
                Fin.ext (by have := congrArg Fin.val hMtr; dsimp only [pSt] at this; omega)
              exact hall ((M - pref.length) / 2) le_rfl this
            push Not at hnot_all
            obtain ⟨s, _, hs⟩ := hnot_all
            have hs1 : 1 ≤ s := by
              by_contra h0; have hs0 : s = 0 := by omega
              subst hs0; exact hne hs.symm
            exact ⟨s, hs1, hs⟩
          have hf_reach : ∀ i j : Fin n, ∃ m ≥ 1, f^[m] i = j := by
            intro i j
            by_cases hij : i = j
            · subst hij
              let other : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
              have hne : other ≠ i := by
                intro h; have hv := congrArg Fin.val h; dsimp only [other] at hv
                split_ifs at hv with hi0 <;> simp at hv <;> omega
              obtain ⟨m₁, hm₁, h1⟩ := hf_reach_ne i other hne
              obtain ⟨m₂, hm₂, h2⟩ := hf_reach_ne other i (Ne.symm hne)
              refine ⟨m₂ + m₁, by omega, ?_⟩
              rw [Function.iterate_add_apply, h1, h2]
            · exact hf_reach_ne i j (Ne.symm hij)
          obtain ⟨hnd, hcov, hloopn⟩ := functional_stronglyConnected_hamCycle hn2 f hf_reach
          let p : List ℕ := ((List.range n).map fun k => f^[k] ⟨0, by omega⟩).map
            fun i => vs.getD i.val 0
          refine ⟨p, ?_, fun v => ?_, by simp [p]; omega, ?_⟩
          · rw [List.nodup_map_iff_inj_on hnd]
            intro a _ b _ hEq
            have ha := Graph.vertexEquiv_apply G a
            have hb := Graph.vertexEquiv_apply G b
            have heq' : (G.vertexEquiv a : ℕ) = (G.vertexEquiv b : ℕ) := by
              rw [ha, hb]; exact hEq
            exact G.vertexEquiv.injective (Subtype.ext heq')
          · simp only [p, List.mem_map]
            constructor
            · rintro ⟨i, _, rfl⟩
              rw [← Graph.vertexEquiv_apply G i]
              exact (G.vertexEquiv i).2
            · intro hv
              let i := G.vertexEquiv.symm ⟨v, hv⟩
              obtain ⟨r, hr, hri⟩ := List.mem_map.1 (hcov i)
              refine ⟨i, ⟨r, hr, hri⟩, ?_⟩
              rw [← Graph.vertexEquiv_apply G i, Equiv.apply_symm_apply]
          · rw [Cycle.chain_coe_iff_isChain_append_take_one]
            have hp_len : p.length = n := by simp [p]
            have hp_get : ∀ k (hk : k < n), p[k]'(by omega) =
                vs.getD (f^[k] ⟨0, by omega⟩).val 0 := fun k _ => by
              simp [p]
            have hptake : p.take 1 = [vs.getD 0 0] := by
              cases h : p with
              | nil => simp [h] at hp_len; omega
              | cons x xs =>
                have hx : x = p[0]'(by omega) := by simp [h]
                rw [List.take_succ_cons, List.take_zero, hx, hp_get 0 (by omega)]
                rfl
            rw [List.isChain_iff_getElem]
            intro k hk
            simp only [List.length_append, hp_len, hptake, List.length_singleton] at hk
            by_cases hk1 : k + 1 < n
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
                hp_get k (by omega), hp_get (k + 1) hk1, Function.iterate_succ_apply']
              exact hf_edge (f^[k] ⟨0, by omega⟩)
            · have hkeq : k + 1 = n := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                hp_get k (by omega)]
              simp only [hptake, hp_len, show k + 1 - n = 0 by omega, List.getElem_cons_zero]
              have hstep := hf_edge (f^[k] ⟨0, by omega⟩)
              rw [← Function.iterate_succ_apply' f, show k.succ = n by omega, hloopn] at hstep
              exact hstep
        · -- Reverse direction: a Hamiltonian cycle `p` of `G` yields a deterministic pruning `D`!
          rintro ⟨p, hnd, hmem, hne, hch⟩
          have hplen : p.length = n := by
            have hfin : p.toFinset = vs.toFinset := by
              ext v; simp [vs, Graph.mem_distinctVertices, hmem v]
            rw [← List.toFinset_card_of_nodup hnd, hfin,
              List.toFinset_card_of_nodup G.nodup_distinctVertices]
          rw [Cycle.chain_coe_iff_isChain_append_take_one, List.isChain_iff_getElem] at hch
          -- Index `idxOf` maps each `i : Fin n` to its position in `p`, and `f i` to its cycle
          -- successor!
          have hmem_p : ∀ i : Fin n, vs.getD i.val 0 ∈ p := fun i =>
            (hmem _).2 (by rw [← Graph.vertexEquiv_apply G i]; exact (G.vertexEquiv i).2)
          have hget_in : ∀ t (ht : t < n), p[t]'(by omega) ∈ G.vertices := fun t ht =>
            (hmem _).1 (List.getElem_mem _)
          let posOf (i : Fin n) : ℕ := p.idxOf (vs.getD i.val 0)
          have hpos_lt : ∀ i : Fin n, posOf i < n := fun i =>
            hplen ▸ List.idxOf_lt_length_iff.2 (hmem_p i)
          have hpos_get : ∀ i : Fin n, p[posOf i]'(by rw [hplen]; exact hpos_lt i) =
              vs.getD i.val 0 := fun i => List.getElem_idxOf _
          let succVert (i : Fin n) : Fin n :=
            G.vertexEquiv.symm ⟨p[(posOf i + 1) % n]'(by rw [hplen]; exact Nat.mod_lt _ (by omega)),
              hget_in _ (Nat.mod_lt _ (by omega))⟩
          have hf_edge : ∀ i : Fin n, (vs.getD i.val 0, vs.getD (succVert i).val 0) ∈ G.edges := by
            intro i
            have hsucc_eq : vs.getD (succVert i).val 0 =
                p[(posOf i + 1) % n]'(by rw [hplen]; exact Nat.mod_lt _ (by omega)) := by
              rw [← Graph.vertexEquiv_apply G (succVert i), Equiv.apply_symm_apply]
            rw [hsucc_eq, ← hpos_get i]
            have hlt := hpos_lt i
            have h1 := hch (posOf i) (by
              simp [List.length_append, List.length_take, hplen]; omega)
            by_cases hlast : posOf i + 1 = n
            · simp only [hlast, Nat.mod_self]
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
              simpa [hplen, hlast] using h1
            · simp only [Nat.mod_eq_of_lt (show posOf i + 1 < n by omega)]
              rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h1
              exact h1
          have hf_pos : ∀ i : Fin n, posOf (succVert i) = (posOf i + 1) % n := by
            intro i
            have hsucc_eq : vs.getD (succVert i).val 0 =
                p[(posOf i + 1) % n]'(by rw [hplen]; exact Nat.mod_lt _ (by omega)) := by
              rw [← Graph.vertexEquiv_apply G (succVert i), Equiv.apply_symm_apply]
            dsimp only [posOf]
            rw [hsucc_eq, List.Nodup.idxOf_getElem hnd]
          have hf_iter_pos : ∀ (i : Fin n) (k : ℕ), posOf (succVert^[k] i) = (posOf i + k) % n := by
            intro i k
            induction k with
            | zero => simp [Nat.mod_eq_of_lt (hpos_lt i)]
            | succ k ih =>
              rw [Function.iterate_succ_apply', hf_pos, ih]
              simp [Nat.add_assoc, Nat.mod_add_mod]
          have hpos_inj : ∀ i j : Fin n, posOf i = posOf j → i = j := by
            intro i j hEq
            have h1 := hpos_get i
            have h2 := hpos_get j
            rw [← Graph.vertexEquiv_apply G i] at h1
            rw [← Graph.vertexEquiv_apply G j] at h2
            have heq' : (G.vertexEquiv i : ℕ) = (G.vertexEquiv j : ℕ) := by
              rw [← h1, ← h2]; congr 1
            exact G.vertexEquiv.injective (Subtype.ext heq')
          -- Define the deterministic pruning `D` keeping `rSt i --#--> pSt (succVert i)`.
          let D : PointedNA (Fin (cloudNCA G).numStates) (Fin (cloudNCA G).numAlpha) :=
            { start := A.start
              step := fun s a =>
                {t | t ∈ A.step s a ∧
                  ∀ i : Fin n, s = rSt i → a = hashLet → t = pSt (succVert i)} }
          refine ⟨hwf, PointedNA.isDBPOmega_iff.2 ⟨D,
            PointedNA.isPruning_iff.2 ⟨rfl, fun _ _ _ h => h.1⟩,
            PointedNA.isDeterministic_iff.2 fun s a t₁ ht₁ t₂ ht₂ => ?_, ?_⟩⟩
          · -- Determinism of `D`: split `s.val` mod 3!
            let idx : Fin n := ⟨s.val / 3, by omega⟩
            have hmod : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
            rcases hmod with h0 | h1 | h2
            · have hs : s = pSt idx := Fin.ext (by dsimp [pSt, idx]; omega)
              rw [hs] at ht₁ ht₂
              rcases hstep_from_p idx a t₁ ht₁.1 with ⟨ha1, rfl⟩ | ⟨j₁, hne1, ha1, rfl⟩ <;>
                rcases hstep_from_p idx a t₂ ht₂.1 with ⟨ha2, rfl⟩ | ⟨j₂, hne2, ha2, rfl⟩
              · rfl
              · exact absurd (haLet_inj (ha2.symm.trans ha1)) hne2
              · exact absurd (haLet_inj (ha1.symm.trans ha2)) hne1
              · rfl
            · have hs : s = qSt idx := Fin.ext (by dsimp [qSt, idx]; omega)
              rw [hs] at ht₁ ht₂
              rw [(hstep_from_q idx a t₁ ht₁.1).2, (hstep_from_q idx a t₂ ht₂.1).2]
            · have hs : s = rSt idx := Fin.ext (by dsimp [rSt, idx]; omega)
              rw [hs] at ht₁ ht₂
              have ha := (hstep_from_r idx a t₁ ht₁.1).1
              rw [ht₁.2 idx rfl ha, ht₂.2 idx rfl ha]
          · -- Language equality `L(D) = L(A)`: since `D` is a pruning, only `L(A) ⊆ L(D)` needed!
            ext w
            change w ∈ D.omegaLanguage (coBuchiCond A.accept) ↔
              w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept)
            constructor
            · intro hw
              obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
              rw [PointedNA.isRunInf_iff] at hρ
              exact PointedNA.mem_omegaLanguage_iff.2
                ⟨ρ, PointedNA.isRunInf_iff.2 ⟨hρ.1, fun i => (hρ.2 i).1⟩, hAcc⟩
            · intro hw
              obtain ⟨ρA, hρA, hAccA⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
              rw [PointedNA.isRunInf_iff] at hρA
              rw [coBuchiCond_iff, Filter.eventually_atTop] at hAccA
              obtain ⟨N, hN⟩ := hAccA
              -- In `A`, `ρA` forces `w` to have `w (2*m) = aLet (c m)` and `w (2*m + 1) = hashLet`,
              -- and eventually `w (2*m) = aLet target` for a fixed `target`!
              have hA_struct : ∀ m, (∃ i : Fin n, ρA (2 * m) = pSt i) ∧
                  (∃ c : Fin n, w (2 * m) = aLet c) ∧ w (2 * m + 1) = hashLet := by
                intro m
                induction m with
                | zero =>
                  have h0 : ρA 0 = pSt ⟨0, by omega⟩ := hρA.1.trans hAstart
                  have h1 := hρA.2 0; rw [h0] at h1
                  have h2 := hρA.2 1
                  rcases hstep_from_p ⟨0, by omega⟩ (w 0) (ρA 1) h1 with
                    ⟨ha, hq⟩ | ⟨j, _, ha, hr⟩
                  · rw [hq] at h2; exact ⟨⟨_, h0⟩, ⟨_, ha⟩, (hstep_from_q _ _ _ h2).1⟩
                  · rw [hr] at h2; exact ⟨⟨_, h0⟩, ⟨j, ha⟩, (hstep_from_r _ _ _ h2).1⟩
                | succ m ih =>
                  obtain ⟨⟨i, hi⟩, _, _⟩ := ih
                  have h1 := hρA.2 (2 * m); rw [hi] at h1
                  have h2 := hρA.2 (2 * m + 1)
                  have hp2 : ∃ k : Fin n, ρA (2 * (m + 1)) = pSt k := by
                    rcases hstep_from_p i (w (2 * m)) (ρA (2 * m + 1)) h1 with
                      ⟨_, hq⟩ | ⟨_, _, _, hr⟩
                    · rw [hq] at h2; exact ⟨i, (hstep_from_q i _ _ h2).2⟩
                    · rw [hr] at h2; obtain ⟨_, k, _, hk⟩ := hstep_from_r i _ _ h2; exact ⟨k, hk⟩
                  obtain ⟨k, hk⟩ := hp2
                  have h3 := hρA.2 (2 * (m + 1)); rw [hk] at h3
                  have h4 := hρA.2 (2 * (m + 1) + 1)
                  rcases hstep_from_p k (w (2 * (m + 1))) (ρA (2 * (m + 1) + 1)) h3 with
                    ⟨ha, hq⟩ | ⟨j, _, ha, hr⟩
                  · rw [hq] at h4; exact ⟨⟨k, hk⟩, ⟨k, ha⟩, (hstep_from_q k _ _ h4).1⟩
                  · rw [hr] at h4; exact ⟨⟨k, hk⟩, ⟨j, ha⟩, (hstep_from_r k _ _ h4).1⟩
              -- Find the fixed tail letter `target` for `m ≥ N`.
              obtain ⟨target, htarget⟩ := (hA_struct N).1
              have htail_eq : ∀ m ≥ N, ρA (2 * m) = pSt target ∧ w (2 * m) = aLet target := by
                intro m hm
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
                induction d with
                | zero =>
                  have h1 := hρA.2 (2 * N); rw [htarget] at h1
                  rcases hstep_from_p target (w (2 * N)) (ρA (2 * N + 1)) h1 with
                    ⟨ha, _⟩ | ⟨_, _, _, hr⟩
                  · exact ⟨htarget, ha⟩
                  · exact absurd (hr ▸ hN (2 * N + 1) (by omega)) (hr_nacc target)
                | succ d ih =>
                  obtain ⟨hcur, hwa⟩ := ih (by omega)
                  have h1 := hρA.2 (2 * (N + d)); rw [hcur, hwa] at h1
                  rcases hstep_from_p target (aLet target) (ρA (2 * (N + d) + 1)) h1 with
                    ⟨_, hq⟩ | ⟨j, hne, ha, _⟩
                  · have h2 := hρA.2 (2 * (N + d) + 1); rw [hq] at h2
                    have hnext : ρA (2 * (N + (d + 1))) = pSt target :=
                      (hstep_from_q target _ _ h2).2
                    have h3 := hρA.2 (2 * (N + (d + 1))); rw [hnext] at h3
                    rcases hstep_from_p target (w (2 * (N + (d + 1)))) _ h3 with
                      ⟨ha', _⟩ | ⟨_, _, _, hr⟩
                    · exact ⟨hnext, ha'⟩
                    · exact absurd (hr ▸ hN (2 * (N + (d + 1)) + 1) (by omega)) (hr_nacc target)
                  · exact absurd (haLet_inj ha.symm) hne
              -- Now run `D` deterministically on `w`!
              let chosen (m : ℕ) : Fin n := (hA_struct m).2.1.choose
              let stepCloud (i : Fin n) (c : Fin n) : Fin n := if c = i then i else succVert i
              let cloudAt : ℕ → Fin n :=
                Nat.rec (motive := fun _ => Fin n) ⟨0, by omega⟩ fun m cur =>
                  stepCloud cur (chosen m)
              let ρDfn : ℕ → Fin (cloudNCA G).numStates := fun t =>
                if t % 2 = 0 then pSt (cloudAt (t / 2))
                else if (chosen (t / 2)).val = (cloudAt (t / 2)).val then qSt (cloudAt (t / 2))
                else rSt (cloudAt (t / 2))
              let ρD : ωSequence (Fin (cloudNCA G).numStates) := ⟨ρDfn⟩
              have hρDrun : D.IsRunInf w ρD := by
                refine PointedNA.isRunInf_iff.2 ⟨?_, fun t => ?_⟩
                · change ρDfn 0 = A.start
                  dsimp only [ρDfn, cloudAt]
                  exact hAstart.symm
                · change ρDfn (t + 1) ∈ D.step (ρDfn t) (w t)
                  dsimp only [ρDfn]
                  by_cases ht : t % 2 = 0
                  · have ht1 : ¬((t + 1) % 2 = 0) := by omega
                    have hdiv : (t + 1) / 2 = t / 2 := by omega
                    have hw_t : w t = aLet (chosen (t / 2)) := by
                      have h := (hA_struct (t / 2)).2.1.choose_spec
                      have h2 : 2 * (t / 2) = t := by omega
                      conv_lhs => rw [← h2]
                      exact h
                    simp only [ht, ht1, ↓reduceIte, hdiv, hw_t]
                    rcases Classical.em (chosen (t / 2) = cloudAt (t / 2)) with heq | heq
                    · have hval : (chosen (t / 2)).val = (cloudAt (t / 2)).val :=
                        congrArg Fin.val heq
                      simp only [hval, ↓reduceIte]
                      refine ⟨heq ▸ hstep_pq (cloudAt (t / 2)), fun i hi _ => ?_⟩
                      have := congrArg Fin.val hi; dsimp only [pSt, rSt] at this; omega
                    · have hval : (chosen (t / 2)).val ≠ (cloudAt (t / 2)).val :=
                        fun h => heq (Fin.ext h)
                      simp only [hval, ↓reduceIte]
                      refine ⟨hstep_pr (cloudAt (t / 2)) _ heq, fun i hi _ => ?_⟩
                      have := congrArg Fin.val hi; dsimp only [pSt, rSt] at this; omega
                  · have ht1 : (t + 1) % 2 = 0 := by omega
                    have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
                    have hw_t : w t = hashLet := by
                      have h := (hA_struct (t / 2)).2.2
                      have h2 : 2 * (t / 2) + 1 = t := by omega
                      conv_lhs => rw [← h2]
                      exact h
                    simp only [ht, ht1, ↓reduceIte, hdiv, hw_t]
                    rcases Classical.em (chosen (t / 2) = cloudAt (t / 2)) with heq | heq
                    · have hval : (chosen (t / 2)).val = (cloudAt (t / 2)).val :=
                        congrArg Fin.val heq
                      have hnext : cloudAt (t / 2 + 1) = cloudAt (t / 2) := by
                        simp [cloudAt, stepCloud, heq]
                      simp only [hval, ↓reduceIte, hnext]
                      refine ⟨hstep_qp (cloudAt (t / 2)), fun i hi _ => ?_⟩
                      have := congrArg Fin.val hi; dsimp only [qSt, rSt] at this; omega
                    · have hval : (chosen (t / 2)).val ≠ (cloudAt (t / 2)).val :=
                        fun h => heq (Fin.ext h)
                      have hnext : cloudAt (t / 2 + 1) = succVert (cloudAt (t / 2)) := by
                        simp [cloudAt, stepCloud, heq]
                      simp only [hval, ↓reduceIte, hnext]
                      refine ⟨hstep_rp (cloudAt (t / 2)) (succVert (cloudAt (t / 2))) (hf_edge _),
                        fun i hi _ => ?_⟩
                      have hiEq : i = cloudAt (t / 2) :=
                        Fin.ext (by have := congrArg Fin.val hi; dsimp only [rSt] at this; omega)
                      subst hiEq; rfl
              -- After step `N`, `cloudAt` walks along `succVert` until hitting `target`, then
              -- stays!
              have hch_target : ∀ m ≥ N, chosen m = target := fun m hm => by
                have h1 := (hA_struct m).2.1.choose_spec
                have h2 := (htail_eq m hm).2
                exact haLet_inj (h1.symm.trans h2)
              have hstay : ∀ m ≥ N, cloudAt m = target → ∀ d, cloudAt (m + d) = target := by
                intro m hm hEq d
                induction d with
                | zero => exact hEq
                | succ d ih =>
                  rw [show m + (d + 1) = m + d + 1 by omega]
                  change stepCloud (cloudAt (m + d)) (chosen (m + d)) = target
                  rw [ih, hch_target (m + d) (by omega)]
                  simp [stepCloud]
              have hhit : ∃ M ≥ N, cloudAt M = target := by
                apply Classical.byContradiction
                intro hno
                push Not at hno
                have hwalk : ∀ d, cloudAt (N + d) = succVert^[d] (cloudAt N) := by
                  intro d
                  induction d with
                  | zero => rfl
                  | succ d ih =>
                    rw [show N + (d + 1) = N + d + 1 by omega, Function.iterate_succ_apply']
                    change stepCloud (cloudAt (N + d)) (chosen (N + d)) = _
                    have hne : target ≠ cloudAt (N + d) := Ne.symm (hno (N + d) (by omega))
                    rw [hch_target (N + d) (by omega)]
                    dsimp only [stepCloud]
                    simp only [hne, ↓reduceIte]
                    rw [ih]
                let d := (posOf target + n - posOf (cloudAt N)) % n
                have hposEq : posOf (cloudAt (N + d)) = posOf target := by
                  rw [hwalk d, hf_iter_pos]
                  have hlt1 := hpos_lt target
                  have hlt2 := hpos_lt (cloudAt N)
                  have hsum : (posOf (cloudAt N) + d) % n = posOf target % n := by
                    dsimp only [d]
                    rw [Nat.add_mod_mod, show posOf (cloudAt N) + (posOf target +
                      n - posOf (cloudAt N)) =
                      posOf target + n by omega, Nat.add_mod_right]
                  rwa [Nat.mod_eq_of_lt hlt1] at hsum
                exact hno (N + d) (by omega) (hpos_inj _ _ hposEq)
              obtain ⟨M, hMN, hMeq⟩ := hhit
              refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, hρDrun,
                coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨2 * M, fun t ht => ?_⟩)⟩
              change ρDfn t ∈ A.accept
              dsimp only [ρDfn]
              have hcl : cloudAt (t / 2) = target := by
                have := hstay M hMN hMeq (t / 2 - M)
                rwa [Nat.add_sub_cancel' (by omega)] at this
              by_cases hpar : t % 2 = 0
              · simp only [hpar, ↓reduceIte]; exact hp_acc _
              · simp only [hpar, ↓reduceIte, hch_target (t / 2) (by omega), hcl]
                exact hq_acc _
      · -- `n ≥ 2` and `G` not strongly connected: `cloudNCA G = nonDBPNCA` and `G ∉ DirHamCycle`.
        have hscF : isGraphStronglyConnected G = false := by
          cases h : isGraphStronglyConnected G with | false => rfl | true => exact absurd h hsc
        have hA : cloudNCA G = nonDBPNCA := by simp [cloudNCA, n, vs, hn0, hn1, hscF]
        rw [hA]
        refine ⟨fun h => absurd h nonDBPNCA_not_mem_ncaDBPProblem, fun ⟨p, hnd, hmem, hne,
          hch⟩ => ?_⟩
        -- A Hamiltonian cycle makes `G` strongly connected, contradicting `hsc`!
        exfalso
        apply hsc
        rw [isGraphStronglyConnected_eq_true_iff]
        have hplen : p.length = n := by
          have hfin : p.toFinset = vs.toFinset := by
            ext v; simp [vs, Graph.mem_distinctVertices, hmem v]
          rw [← List.toFinset_card_of_nodup hnd, hfin,
            List.toFinset_card_of_nodup G.nodup_distinctVertices]
        rw [Cycle.chain_coe_iff_isChain_append_take_one, List.isChain_iff_getElem] at hch
        have hmem_p : ∀ i : Fin n, vs.getD i.val 0 ∈ p := fun i =>
          (hmem _).2 (by rw [← Graph.vertexEquiv_apply G i]; exact (G.vertexEquiv i).2)
        have hget_in : ∀ t (ht : t < n), p[t]'(by omega) ∈ G.vertices := fun t ht =>
          (hmem _).1 (List.getElem_mem _)
        intro s t
        let ps := p.idxOf (vs.getD s.val 0)
        let pt := p.idxOf (vs.getD t.val 0)
        have hps_lt : ps < n := hplen ▸ List.idxOf_lt_length_iff.2 (hmem_p s)
        have hpt_lt : pt < n := hplen ▸ List.idxOf_lt_length_iff.2 (hmem_p t)
        let dist := (pt + n - ps) % n
        let path : Fin (dist + 1) → Fin n := fun j =>
          G.vertexEquiv.symm ⟨p[(ps + j.val) % n]'(by rw [hplen]; exact Nat.mod_lt _ (by omega)),
            hget_in _ (Nat.mod_lt _ (by omega))⟩
        refine ⟨dist, path, ?_, ?_, fun j => ?_⟩
        · apply G.vertexEquiv.injective; apply Subtype.ext
          dsimp only [path]
          rw [Equiv.apply_symm_apply]
          simp only [Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt hps_lt, Graph.vertexEquiv_apply]
          exact List.getElem_idxOf _
        · apply G.vertexEquiv.injective; apply Subtype.ext
          dsimp only [path]
          rw [Equiv.apply_symm_apply]
          have hmod : (ps + dist) % n = pt := by
            dsimp only [dist]
            rw [Nat.add_mod_mod, show ps + (pt + n - ps) = pt + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hpt_lt]
          simp only [Fin.val_last, hmod, Graph.vertexEquiv_apply]
          exact List.getElem_idxOf _
        · rw [← Graph.vertexEquiv_apply G (path j.castSucc),
            ← Graph.vertexEquiv_apply G (path j.succ)]
          dsimp only [path]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          set idx := (ps + j.val) % n
          have hidx_lt : idx < n := Nat.mod_lt _ (by omega)
          have hstep_mod : (ps + (j.val + 1)) % n = (idx + 1) % n := by
            simp [idx, Nat.add_assoc, Nat.mod_add_mod]
          simp only [Fin.val_castSucc, Fin.val_succ, hstep_mod]
          have h1 := hch idx (by simp [List.length_append, List.length_take, hplen]; omega)
          by_cases hlast : idx + 1 = n
          · simp only [hlast, Nat.mod_self]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
            simpa [hplen, hlast] using h1
          · simp only [Nat.mod_eq_of_lt (show idx + 1 < n by omega)]
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h1
            exact h1

/-- **Lemma `lem:NPh` (`arXiv:1811.00483`, Section 7.5, `main.tex:1562`)**:
checking whether an NCA is determinisable by pruning is `NP`-hard. -/
theorem ncaDBP_npHard : NPHard encNFA NCADBPProblem :=
  Cslib.Complexity.DirHamCycle_npHard.trans
    ⟨cloudNCA, computableInPolyTime_cloudNCA, fun G => (cloudNCA_mem_ncaDBPProblem_iff G).symm⟩

/-- **Theorem `thm:npc` (`arXiv:1811.00483`, Section 7.5, `main.tex:1558`)**:
checking whether an NCA is determinisable by pruning is `NP`-complete. -/
theorem ncaDBP_npComplete : NPComplete encNFA NCADBPProblem :=
  ⟨ncaDBP_mem_NP, ncaDBP_npHard⟩


end Papers.arxiv_1811_00483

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
public import Papers.arxiv_1811_00483.CoBuchiDBPHard

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Binary-Alphabet Cloud NCA Construction and Structural Lemmas (Section 7.5)

This module defines the binary-alphabet cloud NCA `cloudNCABinary` (`main.tex:1688`), proves its
well-formedness and polynomial-time computability, and establishes its transition/acceptance
characterization in the strongly connected branch (`n ≥ 2`).

## Main definitions

* `cloudNCABinary`: binary-alphabet cloud NCA reduction from directed Hamiltonian cycle.

## Main results

* `cloudNCABinary_numAlpha`, `cloudNCABinary_wellFormed`: structural invariants.
* `computableInPolyTime_cloudNCABinary`: polynomial-time computability of `cloudNCABinary`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

private def cloudNCABinaryTrans (G : Graph) (vs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let n := vs.length
  let B := n + 3
  (List.range n).flatMap fun i =>
    [(i * B, 0, i * B + 3), (i * B + 1, 1, i * B), (i * B + 3 + i, 1, i * B + 1)] ++
    (((List.range n).filter fun t => decide (t + 1 < n)).map fun t =>
      (i * B + 3 + t, 0, i * B + 3 + t + 1)) ++
    (((List.range n).filter fun j => decide (j ≠ i)).map fun j =>
      (i * B + 3 + j, 1, i * B + 2)) ++
    (((List.range n).filter fun k => decide ((vs.getD i 0, vs.getD k 0) ∈ G.edges)).map
      fun k => (i * B + 2, 1, k * B))

/-- Binary-alphabet re-encoding of `cloudNCA` (`arXiv:1811.00483`, `main.tex:1688`):
encodes letter `a_j` (`0 ≤ j < n`) as `0^{j+1} 1` and `#` as `1` over `{0, 1}`. -/
def cloudNCABinary (G : Graph) : EncNFA :=
  let vs := G.distinctVertices
  let n := vs.length
  let B := n + 3
  if decide (n = 0) then nonDBPNCA
  else if decide (n = 1) then
    if decide ((vs.getD 0 0, vs.getD 0 0) ∈ G.edges) then trivDBPNCA else nonDBPNCA
  else if !isGraphStronglyConnected G then nonDBPNCA
  else
    { numStates := n * B
      numAlpha := 2
      start := 0
      accept := (List.range n).flatMap fun i =>
        [i * B, i * B + 1] ++ (List.range n).map fun t => i * B + 3 + t
      trans := cloudNCABinaryTrans G vs }

theorem cloudNCABinary_numAlpha (G : Graph) : (cloudNCABinary G).numAlpha = 2 := by
  unfold cloudNCABinary; dsimp only
  split_ifs
  · exact nonDBPNCA_numAlpha
  · exact trivDBPNCA_numAlpha
  · exact nonDBPNCA_numAlpha
  · exact nonDBPNCA_numAlpha
  · rfl

theorem cloudNCABinary_wellFormed (G : Graph) : (cloudNCABinary G).WellFormed := by
  unfold cloudNCABinary
  dsimp only
  split_ifs with h0 h1 _ hsc
  · exact nonDBPNCA_wellFormed
  · exact trivDBPNCA_wellFormed
  · exact nonDBPNCA_wellFormed
  · exact nonDBPNCA_wellFormed
  · have hn2 : 2 ≤ G.distinctVertices.length := by
      simp only [decide_eq_true_eq] at h0 h1; omega
    refine ⟨by dsimp; nlinarith, by dsimp; decide, by dsimp; nlinarith,
      fun t ht => ?_, fun q hq => ?_⟩
    · simp only [cloudNCABinaryTrans, List.mem_flatMap, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at ht
      obtain ⟨i, hi, hcase⟩ := ht
      have hBi : i * (G.distinctVertices.length + 3) + (G.distinctVertices.length + 3) ≤
          G.distinctVertices.length * (G.distinctVertices.length + 3) := by
        have : (i + 1) * (G.distinctVertices.length + 3) ≤
            G.distinctVertices.length * (G.distinctVertices.length + 3) :=
          Nat.mul_le_mul_right _ hi
        linarith
      rcases hcase with (((rfl | rfl | rfl) | ⟨t', ⟨ht', ht1⟩, rfl⟩) | ⟨j, ⟨hj, _⟩, rfl⟩) |
        ⟨k, ⟨hk, _⟩, rfl⟩
      · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      · have hBk : k * (G.distinctVertices.length + 3) <
            G.distinctVertices.length * (G.distinctVertices.length + 3) :=
          Nat.mul_lt_mul_of_pos_right hk (by omega)
        exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; exact hBk⟩
    · simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hq
      obtain ⟨i, hi, (rfl | rfl) | ⟨t', ht', rfl⟩⟩ := hq <;>
        have hBi : i * (G.distinctVertices.length + 3) + (G.distinctVertices.length + 3) ≤
            G.distinctVertices.length * (G.distinctVertices.length + 3) := by
          have : (i + 1) * (G.distinctVertices.length + 3) ≤
              G.distinctVertices.length * (G.distinctVertices.length + 3) :=
            Nat.mul_le_mul_right _ hi
          linarith
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega

theorem cloudNCABinary_eq_nonDBPNCA_of_zero {G : Graph}
    (h0 : G.distinctVertices.length = 0) : cloudNCABinary G = nonDBPNCA := by
  simp [cloudNCABinary, h0]

theorem cloudNCABinary_eq_of_one {G : Graph}
    (h1 : G.distinctVertices.length = 1) :
    cloudNCABinary G =
      if decide ((G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∈ G.edges) then
        trivDBPNCA
      else nonDBPNCA := by
  simp [cloudNCABinary, h1]

theorem cloudNCABinary_eq_nonDBPNCA_of_not_sc {G : Graph}
    (h0 : G.distinctVertices.length ≠ 0) (h1 : G.distinctVertices.length ≠ 1)
    (hsc : isGraphStronglyConnected G = false) :
    cloudNCABinary G = nonDBPNCA := by
  simp [cloudNCABinary, h0, h1, hsc]

theorem cloudNCABinary_numStates_main {G : Graph}
    (hn2 : 2 ≤ G.distinctVertices.length) (hsc : isGraphStronglyConnected G = true) :
    (cloudNCABinary G).numStates =
      G.distinctVertices.length * (G.distinctVertices.length + 3) := by
  have h0 : G.distinctVertices.length ≠ 0 := by omega
  have h1 : G.distinctVertices.length ≠ 1 := by omega
  simp [cloudNCABinary, h0, h1, hsc]

theorem cloudNCABinary_start_main {G : Graph}
    (hn2 : 2 ≤ G.distinctVertices.length) (hsc : isGraphStronglyConnected G = true) :
    (cloudNCABinary G).start = 0 := by
  have h0 : G.distinctVertices.length ≠ 0 := by omega
  have h1 : G.distinctVertices.length ≠ 1 := by omega
  simp [cloudNCABinary, h0, h1, hsc]

theorem cloudNCABinary_accept_main {G : Graph}
    (hn2 : 2 ≤ G.distinctVertices.length) (hsc : isGraphStronglyConnected G = true) :
    (cloudNCABinary G).accept =
      (List.range G.distinctVertices.length).flatMap fun i =>
        [i * (G.distinctVertices.length + 3), i * (G.distinctVertices.length + 3) + 1] ++
          (List.range G.distinctVertices.length).map fun t =>
            i * (G.distinctVertices.length + 3) + 3 + t := by
  have h0 : G.distinctVertices.length ≠ 0 := by omega
  have h1 : G.distinctVertices.length ≠ 1 := by omega
  simp [cloudNCABinary, h0, h1, hsc]

theorem cloudNCABinary_mem_trans_main_iff {G : Graph}
    (hn2 : 2 ≤ G.distinctVertices.length) (hsc : isGraphStronglyConnected G = true)
    (s a t : ℕ) :
    (s, a, t) ∈ (cloudNCABinary G).trans ↔
      let vs := G.distinctVertices
      let n := vs.length
      let B := n + 3
      (∃ i < n, s = i * B ∧ a = 0 ∧ t = i * B + 3) ∨
      (∃ i < n, s = i * B + 1 ∧ a = 1 ∧ t = i * B) ∨
      (∃ i < n, s = i * B + 3 + i ∧ a = 1 ∧ t = i * B + 1) ∨
      (∃ i < n, ∃ x, x + 1 < n ∧ s = i * B + 3 + x ∧ a = 0 ∧ t = i * B + 3 + x + 1) ∨
      (∃ i < n, ∃ j < n, j ≠ i ∧ s = i * B + 3 + j ∧ a = 1 ∧ t = i * B + 2) ∨
      (∃ i < n, ∃ k < n, (vs.getD i 0, vs.getD k 0) ∈ G.edges ∧
        s = i * B + 2 ∧ a = 1 ∧ t = k * B) := by
  have h0 : G.distinctVertices.length ≠ 0 := by omega
  have h1 : G.distinctVertices.length ≠ 1 := by omega
  have htr : (cloudNCABinary G).trans = cloudNCABinaryTrans G G.distinctVertices := by
    simp [cloudNCABinary, h0, h1, hsc]
  rw [htr]
  dsimp only [cloudNCABinaryTrans]
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, hcase⟩
    rcases hcase with (((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
      ⟨x, ⟨hx, hx1⟩, h1, h2, h3⟩) | ⟨j, ⟨hj, hne⟩, h1, h2, h3⟩) | ⟨k, ⟨hk, hed⟩, h1, h2, h3⟩
    · exact Or.inl ⟨i, hi, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨i, hi, h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, x, hx1, h1.symm, h2.symm, h3.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, hi, j, hj, hne, h1.symm, h2.symm, h3.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, k, hk, hed, h1.symm, h2.symm, h3.symm⟩))))
  · rintro (⟨i, hi, rfl, rfl, rfl⟩ | ⟨i, hi, rfl, rfl, rfl⟩ | ⟨i, hi, rfl, rfl, rfl⟩ |
      ⟨i, hi, x, hx1, rfl, rfl, rfl⟩ | ⟨i, hi, j, hj, hne, rfl, rfl, rfl⟩ |
      ⟨i, hi, k, hk, hed, rfl, rfl, rfl⟩)
    · exact ⟨i, hi, Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
    · exact ⟨i, hi, Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
    · exact ⟨i, hi, Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
    · exact ⟨i, hi, Or.inl (Or.inl (Or.inr ⟨x, ⟨by omega, hx1⟩, rfl, rfl, rfl⟩))⟩
    · exact ⟨i, hi, Or.inl (Or.inr ⟨j, ⟨hj, hne⟩, rfl, rfl, rfl⟩)⟩
    · exact ⟨i, hi, Or.inr ⟨k, ⟨hk, hed⟩, rfl, rfl, rfl⟩⟩

private theorem computableInPolyTime_listTriple {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g h : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB)
    (hh : ComputableInPolyTime h encA encB) :
    ComputableInPolyTime (fun x => [f x, g x, h x]) encA (encList encB) :=
  ComputableInPolyTime.listAppend' (computableInPolyTime_listPair hf hg)
    ((ComputableInPolyTime.mapWithInput (f := fun x (_ : Bool) => h x)
      (ComputableInPolyTime.const (encIn := encA) (encOut := encList encBool) [true])
      (hh.comp (.fst _ _))).of_enc_eq fun _ => rfl)

private theorem computableInPolyTime_cloudNCABinaryTrans :
    ComputableInPolyTime (fun p : Graph × List ℕ => cloudNCABinaryTrans p.1 p.2)
      (encPair encGraph (encList encNat))
      (encList (encPair encNat (encPair encNat encNat))) := by
  unfold cloudNCABinaryTrans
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
  have hB : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => z.1.2.length + 3)
      encGI encUnary := ComputableInPolyTime.unary_add.comp (hn'.prod (.const 3))
  have hiBu : ComputableInPolyTime (fun z : (Graph × List ℕ) × ℕ => z.2 * (z.1.2.length + 3))
      encGI encUnary := ComputableInPolyTime.unary_mul.comp (hi.prod hB)
  have hiB := ComputableInPolyTime.unary_to_binary.comp hiBu
  have hiB1 := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add.comp (hiBu.prod (.const 1)))
  have hiB2 := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add.comp (hiBu.prod (.const 2)))
  have hiB3u := ComputableInPolyTime.unary_add.comp (hiBu.prod (.const 3))
  have hiB3 := ComputableInPolyTime.unary_to_binary.comp hiB3u
  have hiB3i := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add.comp (hiB3u.prod hi))
  have htri := computableInPolyTime_listTriple
    (hiB.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod hiB3))
    (hiB1.prod ((ComputableInPolyTime.const (encOut := encNat) 1).prod hiB))
    (hiB3i.prod ((ComputableInPolyTime.const (encOut := encNat) 1).prod hiB1))
  have hfiltT : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ =>
        (List.range z.1.2.length).filter fun t => decide (t + 1 < z.1.2.length))
      encGI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn') ?_
    exact ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.snd encGI encUnary).prod (.const 1)))
      (hn'.comp (.fst _ _))
  have hmapT : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ =>
        ((List.range z.1.2.length).filter fun t => decide (t + 1 < z.1.2.length)).map fun t =>
          (z.2 * (z.1.2.length + 3) + 3 + t, 0, z.2 * (z.1.2.length + 3) + 3 + t + 1))
      encGI (encList encTr) := by
    refine ComputableInPolyTime.mapWithInput hfiltT ?_
    have hz := ComputableInPolyTime.fst encGI encUnary
    have ht := ComputableInPolyTime.snd encGI encUnary
    have hs := ComputableInPolyTime.unary_add.comp ((hiB3u.comp hz).prod ht)
    have hd := ComputableInPolyTime.unary_add.comp (hs.prod (.const 1))
    exact (ComputableInPolyTime.unary_to_binary.comp hs).prod
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        (ComputableInPolyTime.unary_to_binary.comp hd))
  have hfiltJ : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ => (List.range z.1.2.length).filter fun j => decide (j ≠ z.2))
      encGI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn') ?_
    exact ComputableInPolyTime.decide_ne (.snd _ _) (hi.comp (.fst _ _))
  have hmapJ : ComputableInPolyTime
      (fun z : (Graph × List ℕ) × ℕ =>
        ((List.range z.1.2.length).filter fun j => decide (j ≠ z.2)).map fun j =>
          (z.2 * (z.1.2.length + 3) + 3 + j, 1, z.2 * (z.1.2.length + 3) + 2))
      encGI (encList encTr) := by
    refine ComputableInPolyTime.mapWithInput hfiltJ ?_
    have hz := ComputableInPolyTime.fst encGI encUnary
    have hj := ComputableInPolyTime.snd encGI encUnary
    have hs := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp ((hiB3u.comp hz).prod hj))
    exact hs.prod ((ComputableInPolyTime.const (encOut := encNat) 1).prod (hiB2.comp hz))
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
            (z.2 * (z.1.2.length + 3) + 2, 1, k * (z.1.2.length + 3)))
      encGI (encList encTr) := by
    refine ComputableInPolyTime.mapWithInput hfiltK ?_
    have hz := ComputableInPolyTime.fst encGI encUnary
    have hk := ComputableInPolyTime.snd encGI encUnary
    have hkB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul.comp (hk.prod (hB.comp hz)))
    exact (hiB2.comp hz).prod ((ComputableInPolyTime.const (encOut := encNat) 1).prod hkB)
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' htri hmapT) hmapJ) hmapK

theorem computableInPolyTime_cloudNCABinary :
    ComputableInPolyTime cloudNCABinary encGraph encNFA := by
  unfold cloudNCABinary
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have hB : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 3)
      encGraph encUnary := ComputableInPolyTime.unary_add.comp (hn.prod (.const 3))
  have h0 := ComputableInPolyTime.decide_eq' hn (.const 0)
  have h1 := ComputableInPolyTime.decide_eq' hn (.const 1)
  have hv0 := ComputableInPolyTime.listGetDWithInput hvs (.const 0) 0
  have hloop := ComputableInPolyTime.decide_mem
    (encGraph_edges_polyTime ComputableInPolyTime.id') (hv0.prod hv0)
  have hsc := ComputableInPolyTime.bool_not.comp computableInPolyTime_isGraphStronglyConnected
  have hnB := ComputableInPolyTime.unary_mul.comp (hn.prod hB)
  have hacc : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          [i * (G.distinctVertices.length + 3), i * (G.distinctVertices.length + 3) + 1] ++
            (List.range G.distinctVertices.length).map fun t =>
              i * (G.distinctVertices.length + 3) + 3 + t)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    let encGI := encPair encGraph encUnary
    have hG : ComputableInPolyTime (fun z : Graph × ℕ => z.1) encGI encGraph := .fst _ _
    have hi : ComputableInPolyTime (fun z : Graph × ℕ => z.2) encGI encUnary := .snd _ _
    have hiBu := ComputableInPolyTime.unary_mul.comp (hi.prod (hB.comp hG))
    have hiB := ComputableInPolyTime.unary_to_binary.comp hiBu
    have hiB1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (hiBu.prod (.const 1)))
    have hiB3u := ComputableInPolyTime.unary_add.comp (hiBu.prod (.const 3))
    have hmap : ComputableInPolyTime
        (fun z : Graph × ℕ =>
          (List.range z.1.distinctVertices.length).map fun t =>
            z.2 * (z.1.distinctVertices.length + 3) + 3 + t) encGI (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hn.comp hG)) ?_
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp ((hiB3u.comp (.fst _ _)).prod (.snd _ _)))
    exact ComputableInPolyTime.listAppend' (computableInPolyTime_listPair hiB hiB1) hmap
  have htr := computableInPolyTime_cloudNCABinaryTrans.comp (ComputableInPolyTime.id'.prod hvs)
  have hmain := computableInPolyTime_encNFAMk hnB (.const 2) (.const 0) htr hacc
  exact ComputableInPolyTime.ite' h0 (.const nonDBPNCA)
    (ComputableInPolyTime.ite' h1
      (ComputableInPolyTime.ite' hloop (.const trivDBPNCA) (.const nonDBPNCA))
      (ComputableInPolyTime.ite' hsc (.const nonDBPNCA) hmain))

end Papers.arxiv_1811_00483

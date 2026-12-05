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
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1811_00483.CoBuchiDBPBinaryDefs

import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.GetD

/-!
# Binary-Alphabet NP-Completeness of CoBüchi DBP (Section 7.5)

This module proves the binary-alphabet refinement of Theorem `thm:npc` (`main.tex:1688`):
checking whether an NCA over `{0, 1}` is determinisable by pruning is `NP`-complete.

## Main results

* `cloudNCABinary_mem_ncaDBPBinaryProblem_iff`:
  `cloudNCABinary G ∈ NCADBPBinaryProblem ↔ G ∈ DirHamCycle`.
* `ncaDBPBinary_npHard`, `ncaDBPBinary_npComplete`: binary-alphabet `NP`-completeness.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity

private lemma cloudBin_modB {n B : ℕ} (hB : 0 < B) (i₁ i₂ : Fin n) (o₁ o₂ : ℕ)
    (h1 : o₁ < B) (h2 : o₂ < B) (h : i₁.val * B + o₁ = i₂.val * B + o₂) :
    i₁ = i₂ ∧ o₁ = o₂ := by
  rw [Nat.mul_comm i₁.val B, Nat.mul_comm i₂.val B] at h
  have hdiv := congrArg (· / B) h
  have hrem := congrArg (· % B) h
  simp only [Nat.mul_add_div hB, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hdiv hrem
  exact ⟨Fin.ext hdiv, hrem⟩

private lemma cloudBin_no {n B : ℕ} (hB : 0 < B) (i₁ i₂ : Fin n) (o₁ o₂ : ℕ)
    (h1 : o₁ < B) (h2 : o₂ < B) (hne : o₁ ≠ o₂) :
    i₁.val * B + o₁ ≠ i₂.val * B + o₂ :=
  fun h => hne (cloudBin_modB hB i₁ i₂ o₁ o₂ h1 h2 h).2

private lemma cloudBin_mod_o {B : ℕ} (k o : ℕ) (ho : o < B) : (k * B + o) % B = o := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]

private lemma cloudBin_div_o {B : ℕ} (k o : ℕ) (hB : 0 < B) (ho : o < B) :
    (k * B + o) / B = k := by
  rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt ho, Nat.add_zero]

private theorem cloudNCABinary_main_fwd (G : Graph)
    (hn2 : 2 ≤ G.distinctVertices.length) (hsc : isGraphStronglyConnected G = true)
    (hmem : cloudNCABinary G ∈ NCADBPProblem) : G ∈ DirHamCycle := by
  set vs := G.distinctVertices
  set n := vs.length
  set B := n + 3
  have hBpos : 0 < B := by omega
  have hwf : (cloudNCABinary G).WellFormed := cloudNCABinary_wellFormed G
  let A := (cloudNCABinary G).toFinAutomaton hwf
  have hnumS : (cloudNCABinary G).numStates = n * B := cloudNCABinary_numStates_main hn2 hsc
  have hnumA : (cloudNCABinary G).numAlpha = 2 := cloudNCABinary_numAlpha G
  have hacc_eq : (cloudNCABinary G).accept =
      (List.range n).flatMap fun i =>
        [i * B, i * B + 1] ++ (List.range n).map fun t => i * B + 3 + t :=
    cloudNCABinary_accept_main hn2 hsc
  have hstart_eq := cloudNCABinary_start_main hn2 hsc
  let b0 : Fin (cloudNCABinary G).numAlpha := ⟨0, by omega⟩
  let b1 : Fin (cloudNCABinary G).numAlpha := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := fun h => by
    have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
  have hBi : ∀ i : Fin n, i.val * B + B ≤ n * B := fun i => by
    have : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right _ i.isLt
    linarith
  let pSt (i : Fin n) : Fin (cloudNCABinary G).numStates := ⟨i.val * B, by have := hBi i; omega⟩
  let qSt (i : Fin n) : Fin (cloudNCABinary G).numStates := ⟨i.val * B + 1, by have := hBi i; omega⟩
  let rSt (i : Fin n) : Fin (cloudNCABinary G).numStates := ⟨i.val * B + 2, by have := hBi i; omega⟩
  let cSt (i t : Fin n) : Fin (cloudNCABinary G).numStates :=
    ⟨i.val * B + 3 + t.val, by have := hBi i; omega⟩
  have hAstart : A.start = pSt ⟨0, by omega⟩ :=
    Fin.ext (by rw [EncNFA.toFinAutomaton_start]; simp [pSt, hstart_eq])
  have hp_acc : ∀ i, pSt i ∈ A.accept := fun i => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
    exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [pSt]⟩
  have hq_acc : ∀ i, qSt i ∈ A.accept := fun i => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
    exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [qSt]⟩
  have hc_acc : ∀ i t, cSt i t ∈ A.accept := fun i t => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
    refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, cSt]
    exact Or.inr ⟨t.val, t.isLt, rfl⟩
  have hr_nacc : ∀ i, rSt i ∉ A.accept := fun i h => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq] at h
    obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.1 h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range, rSt] at hmem
    have hj' : j < n := List.mem_range.1 hj
    rcases hmem with (hEq | hEq) | ⟨t, ht, hEq⟩
    · have := (cloudBin_modB hBpos i ⟨j, hj'⟩ 2 0 (by omega) (by omega) hEq).2; omega
    · have := (cloudBin_modB hBpos i ⟨j, hj'⟩ 2 1 (by omega) (by omega) hEq).2; omega
    · have := (cloudBin_modB hBpos i ⟨j, hj'⟩ 2 (3 + t) (by omega) (by omega)
        (by rw [← Nat.add_assoc]; exact hEq.symm)).2; omega
  have hstep_pc : ∀ i, cSt i ⟨0, by omega⟩ ∈ A.step (pSt i) b0 := fun i => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inl ⟨i.val, i.isLt, rfl, rfl, rfl⟩
  have hstep_cc : ∀ (i : Fin n) (t : ℕ) (ht : t + 1 < n),
      cSt i ⟨t + 1, ht⟩ ∈ A.step (cSt i ⟨t, by omega⟩) b0 := fun i t ht => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, t, ht, rfl, rfl,
      by dsimp [cSt, B, n, vs]; omega⟩)))
  have hstep_cq : ∀ i, qSt i ∈ A.step (cSt i i) b1 := fun i => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, rfl, rfl, rfl⟩))
  have hstep_cr : ∀ i j : Fin n, j ≠ i → rSt i ∈ A.step (cSt i j) b1 := fun i j hne => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i.val, i.isLt, j.val, j.isLt, fun h => hne (Fin.ext h), rfl, rfl, rfl⟩))))
  have hstep_qp : ∀ i, pSt i ∈ A.step (qSt i) b1 := fun i => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inl ⟨i.val, i.isLt, rfl, rfl, rfl⟩)
  have hstep_rp : ∀ i k : Fin n,
      (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges → pSt k ∈ A.step (rSt i) b1 := fun i k hed => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i.val, i.isLt, k.val, k.isLt, hed, rfl, rfl, rfl⟩))))
  have hinv : ∀ (s t : Fin (cloudNCABinary G).numStates) (a : Fin (cloudNCABinary G).numAlpha),
      t ∈ A.step s a →
        (∃ i, s = pSt i ∧ a = b0 ∧ t = cSt i ⟨0, by omega⟩) ∨
        (∃ i, s = qSt i ∧ a = b1 ∧ t = pSt i) ∨
        (∃ i, s = cSt i i ∧ a = b1 ∧ t = qSt i) ∨
        (∃ (i : Fin n) (x : ℕ) (hx : x + 1 < n),
          s = cSt i ⟨x, by omega⟩ ∧ a = b0 ∧ t = cSt i ⟨x + 1, hx⟩) ∨
        (∃ i j, j ≠ i ∧ s = cSt i j ∧ a = b1 ∧ t = rSt i) ∨
        (∃ i k, (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges ∧ s = rSt i ∧ a = b1 ∧
          t = pSt k) := by
    intro s t a hst
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc] at hst
    rcases hst with ⟨i, hi, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ |
      ⟨i, hi, x, hx1, h1, h2, h3⟩ | ⟨i, hi, j, hj, hne, h1, h2, h3⟩ |
      ⟨i, hi, k, hk, hed, h1, h2, h3⟩
    · exact Or.inl ⟨⟨i, hi⟩, Fin.ext h1, Fin.ext h2, Fin.ext (by simpa [cSt, B, n] using h3)⟩
    · exact Or.inr (Or.inl ⟨⟨i, hi⟩, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, x, hx1, Fin.ext h1, Fin.ext h2,
        Fin.ext (by simpa [cSt, B, n, Nat.add_assoc] using h3)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩,
        fun h => hne (congrArg Fin.val h), Fin.ext h1, Fin.ext h2, Fin.ext h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨k, hk⟩, hed,
        Fin.ext h1, Fin.ext h2, Fin.ext h3⟩))))
  let block (j : Fin n) : List (Fin (cloudNCABinary G).numAlpha) :=
    List.replicate (j.val + 1) b0 ++ [b1, b1]
  have hblock_len : ∀ j, (block j).length = j.val + 3 := fun j => by simp [block]
  let mkR (i j : Fin n) (s2 s3 : Fin (cloudNCABinary G).numStates) :
      ℕ → Fin (cloudNCABinary G).numStates := fun t =>
    if t = 0 then pSt i else if h : t ≤ j.val + 1 then cSt i ⟨t - 1, by omega⟩
    else if t = j.val + 2 then s2 else s3
  have hblock_run_core : ∀ (i j : Fin n) (s2 s3 : Fin (cloudNCABinary G).numStates),
      s2 ∈ A.step (cSt i j) b1 → s3 ∈ A.step s2 b1 →
      mkR i j s2 s3 0 = pSt i ∧ mkR i j s2 s3 (j.val + 3) = s3 ∧
      ∀ t (ht : t < (block j).length),
        mkR i j s2 s3 (t + 1) ∈ A.step (mkR i j s2 s3 t) ((block j)[t]'ht) := by
    intro i j s2 s3 hs2 hs3
    refine ⟨rfl, by dsimp [mkR]; split_ifs <;> omega, fun t ht => ?_⟩
    rw [hblock_len] at ht; dsimp only [mkR, block]
    by_cases h0 : t = 0
    · subst h0
      simp only [↓reduceIte, show 1 ≤ j.val + 1 by omega, ↓reduceDIte, Nat.sub_self,
        List.getElem_append_left (show 0 < (List.replicate (j.val + 1) b0).length by simp),
        List.getElem_replicate]
      exact hstep_pc i
    · by_cases h1 : t < j.val + 1
      · simp only [h0, show t ≤ j.val + 1 by omega, show t + 1 ≤ j.val + 1 by omega,
          show t + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte,
          List.getElem_append_left
            (show t < (List.replicate (j.val + 1) b0).length by simp; omega),
          List.getElem_replicate]
        have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
        simpa [hsub] using hstep_cc i (t - 1) (by omega)
      · by_cases h2 : t = j.val + 1
        · subst h2
          simp only [show j.val + 1 ≠ 0 by omega, le_refl,
            show ¬(j.val + 1 + 1 ≤ j.val + 1) by omega, ↓reduceIte, ↓reduceDIte,
            List.getElem_append_right
              (show (List.replicate (j.val + 1) b0).length ≤ j.val + 1 by simp),
            List.length_replicate, Nat.sub_self, List.getElem_cons_zero, Nat.add_sub_cancel]
          exact hs2
        · have h3 : t = j.val + 2 := by omega
          subst h3
          simp only [show j.val + 2 ≠ 0 by omega, show j.val + 2 + 1 ≠ 0 by omega,
            show ¬(j.val + 2 ≤ j.val + 1) by omega,
            show ¬(j.val + 2 + 1 ≤ j.val + 1) by omega,
            show j.val + 2 + 1 ≠ j.val + 2 by omega, ↓reduceIte, ↓reduceDIte,
            List.getElem_append_right
              (show (List.replicate (j.val + 1) b0).length ≤ j.val + 2 by simp),
            List.length_replicate, show j.val + 2 - (j.val + 1) = 1 by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
          exact hs3
  have hblock_run_eq : ∀ i : Fin n,
      ∃ r : ℕ → Fin (cloudNCABinary G).numStates,
        r 0 = pSt i ∧ r (i.val + 3) = pSt i ∧ (∀ t ≤ i.val + 3, r t ∈ A.accept) ∧
        ∀ t (ht : t < (block i).length), r (t + 1) ∈ A.step (r t) ((block i)[t]'ht) := by
    intro i
    have hc := hblock_run_core i i (qSt i) (pSt i) (hstep_cq i) (hstep_qp i)
    refine ⟨mkR i i (qSt i) (pSt i), hc.1, hc.2.1, fun t _ => ?_, hc.2.2⟩
    dsimp only [mkR]; split_ifs
    · exact hp_acc i
    · exact hc_acc i _
    · exact hq_acc i
    · exact hp_acc i
  have hblock_run_ne : ∀ (i j k : Fin n), j ≠ i →
      (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges →
      ∃ r : ℕ → Fin (cloudNCABinary G).numStates,
        r 0 = pSt i ∧ r (j.val + 3) = pSt k ∧
        ∀ t (ht : t < (block j).length), r (t + 1) ∈ A.step (r t) ((block j)[t]'ht) :=
    fun i j k hne hed =>
      ⟨mkR i j (rSt i) (pSt k),
        hblock_run_core i j (rSt i) (pSt k) (hstep_cr i j hne) (hstep_rp i k hed)⟩
  have hblock_det : ∀ (i j : Fin n) (r : ℕ → Fin (cloudNCABinary G).numStates),
      r 0 = pSt i →
      (∀ t (ht : t < (block j).length), r (t + 1) ∈ A.step (r t) ((block j)[t]'ht)) →
      (j = i → r (j.val + 3) = pSt i) ∧
      (j ≠ i → r (j.val + 2) = rSt i ∧
        ∃ k : Fin n, (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges ∧
          r (j.val + 3) = pSt k) := by
    intro i j r hr0 hrstep
    have hc : ∀ t (ht : t ≤ j.val), r (t + 1) = cSt i ⟨t, lt_of_le_of_lt ht j.isLt⟩ := by
      intro t ht
      induction t with
      | zero =>
        have h0 := hrstep 0 (by rw [hblock_len]; omega)
        rw [hr0, show (block j)[0]'(by rw [hblock_len]; omega) = b0 by
          simp [block, List.getElem_append_left]] at h0
        rcases hinv _ _ _ h0 with ⟨i', hi', _, hEq⟩ | ⟨i', hi', _, _⟩ | ⟨i', hi', _, _⟩ |
          ⟨i', x, _, hi', _, _⟩ | ⟨i', j', _, hi', _, _⟩ | ⟨i', _, _, hi', _, _⟩
        · have := (cloudBin_modB hBpos i i' 0 0 (by omega) (by omega) (congrArg Fin.val hi')).1
          subst this; exact hEq
        · have hv := congrArg Fin.val hi'; dsimp [pSt, qSt] at hv
          exact absurd (by omega) (cloudBin_no hBpos i i' 0 1 (by omega) (by omega) (by omega))
        · have hv := congrArg Fin.val hi'; dsimp [pSt, cSt] at hv
          exact absurd (by omega)
            (cloudBin_no hBpos i i' 0 (3 + i'.val) (by omega) (by omega) (by omega))
        · have hv := congrArg Fin.val hi'; dsimp [pSt, cSt] at hv
          exact absurd (by omega)
            (cloudBin_no hBpos i i' 0 (3 + x) (by omega) (by omega) (by omega))
        · have hv := congrArg Fin.val hi'; dsimp [pSt, cSt] at hv
          exact absurd (by omega)
            (cloudBin_no hBpos i i' 0 (3 + j'.val) (by omega) (by omega) (by omega))
        · have hv := congrArg Fin.val hi'; dsimp [pSt, rSt] at hv
          exact absurd (by omega) (cloudBin_no hBpos i i' 0 2 (by omega) (by omega) (by omega))
      | succ t ih =>
        have hst := hrstep (t + 1) (by rw [hblock_len]; omega)
        rw [ih (by omega), show (block j)[t + 1]'(by rw [hblock_len]; omega) = b0 by
          simp only [block, List.getElem_append_left
            (show t + 1 < (List.replicate (j.val + 1) b0).length by simp; omega),
            List.getElem_replicate]] at hst
        rcases hinv _ _ _ hst with ⟨i', hi', _, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩ |
          ⟨i', x, _, hi', _, hEq⟩ | ⟨_, _, _, _, ha, _⟩ | ⟨_, _, _, _, ha, _⟩
        · have hv := congrArg Fin.val hi'; dsimp [cSt, pSt] at hv
          exact absurd (by omega)
            (cloudBin_no hBpos i i' (3 + t) 0 (by omega) (by omega) (by omega))
        · exact absurd ha hb01
        · exact absurd ha hb01
        · have hpair := cloudBin_modB hBpos i i' (3 + t) (3 + x) (by omega) (by omega) (by
            have := congrArg Fin.val hi'; dsimp [cSt] at this; omega)
          have hiEq : i = i' := hpair.1; have hxEq : t = x := by omega
          subst hiEq; subst hxEq; exact hEq
        · exact absurd ha hb01
        · exact absurd ha hb01
    have hst1 := hrstep (j.val + 1) (by rw [hblock_len]; omega)
    rw [hc j.val le_rfl, show (block j)[j.val + 1]'(by rw [hblock_len]; omega) = b1 by
      simp only [block, List.getElem_append_right
        (show (List.replicate (j.val + 1) b0).length ≤ j.val + 1 by simp),
        List.length_replicate, Nat.sub_self, List.getElem_cons_zero]] at hst1
    have hst2 := hrstep (j.val + 2) (by rw [hblock_len]; omega)
    rw [show (block j)[j.val + 2]'(by rw [hblock_len]; omega) = b1 by
      simp only [block, List.getElem_append_right
        (show (List.replicate (j.val + 1) b0).length ≤ j.val + 2 by simp),
        List.length_replicate, show j.val + 2 - (j.val + 1) = 1 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]] at hst2
    rcases hinv _ _ _ hst1 with ⟨_, _, ha, _⟩ | ⟨i', hi', _, _⟩ | ⟨i', hi', _, hq⟩ |
      ⟨_, _, _, _, ha, _⟩ | ⟨i', j', hj', hi', _, hr⟩ | ⟨i', _, _, hi', _, _⟩
    · exact absurd ha.symm hb01
    · have hv := congrArg Fin.val hi'; dsimp [cSt, qSt] at hv
      exact absurd (by omega)
        (cloudBin_no hBpos i i' (3 + j.val) 1 (by omega) (by omega) (by omega))
    · have hpair := cloudBin_modB hBpos i i' (3 + j.val) (3 + i'.val) (by omega) (by omega) (by
        have := congrArg Fin.val hi'; dsimp [cSt] at this; omega)
      have hiEq : i = i' := hpair.1; have hjEq : j = i := Fin.ext (by omega)
      subst hiEq
      refine ⟨fun _ => ?_, fun hne => absurd hjEq hne⟩
      rw [hq] at hst2
      rcases hinv _ _ _ hst2 with ⟨_, _, ha, _⟩ | ⟨i'', hi'', _, hp⟩ | ⟨i'', hi'', _, _⟩ |
        ⟨_, _, _, _, ha, _⟩ | ⟨i'', j'', _, hi'', _, _⟩ | ⟨i'', _, _, hi'', _, _⟩
      · exact absurd ha.symm hb01
      · have := (cloudBin_modB hBpos i i'' 1 1 (by omega) (by omega) (congrArg Fin.val hi'')).1
        subst this; exact hp
      · have hv := congrArg Fin.val hi''; dsimp [qSt, cSt] at hv
        exact absurd (by omega)
          (cloudBin_no hBpos i i'' 1 (3 + i''.val) (by omega) (by omega) (by omega))
      · exact absurd ha.symm hb01
      · have hv := congrArg Fin.val hi''; dsimp [qSt, cSt] at hv
        exact absurd (by omega)
          (cloudBin_no hBpos i i'' 1 (3 + j''.val) (by omega) (by omega) (by omega))
      · have hv := congrArg Fin.val hi''; dsimp [qSt, rSt] at hv
        exact absurd (by omega) (cloudBin_no hBpos i i'' 1 2 (by omega) (by omega) (by omega))
    · exact absurd ha.symm hb01
    · have hpair := cloudBin_modB hBpos i i' (3 + j.val) (3 + j'.val) (by omega) (by omega) (by
        have := congrArg Fin.val hi'; dsimp [cSt] at this; omega)
      have hiEq : i = i' := hpair.1; have hjEq : j = j' := Fin.ext (by omega)
      subst hiEq; subst hjEq
      refine ⟨fun h => absurd h hj', fun _ => ⟨hr, ?_⟩⟩
      rw [hr] at hst2
      rcases hinv _ _ _ hst2 with ⟨_, _, ha, _⟩ | ⟨i'', hi'', _, _⟩ | ⟨i'', hi'', _, _⟩ |
        ⟨_, _, _, _, ha, _⟩ | ⟨i'', j'', _, hi'', _, _⟩ | ⟨i'', k, hed, hi'', _, hp⟩
      · exact absurd ha.symm hb01
      · have hv := congrArg Fin.val hi''; dsimp [rSt, qSt] at hv
        exact absurd (by omega) (cloudBin_no hBpos i i'' 2 1 (by omega) (by omega) (by omega))
      · have hv := congrArg Fin.val hi''; dsimp [rSt, cSt] at hv
        exact absurd (by omega)
          (cloudBin_no hBpos i i'' 2 (3 + i''.val) (by omega) (by omega) (by omega))
      · exact absurd ha.symm hb01
      · have hv := congrArg Fin.val hi''; dsimp [rSt, cSt] at hv
        exact absurd (by omega)
          (cloudBin_no hBpos i i'' 2 (3 + j''.val) (by omega) (by omega) (by omega))
      · have := (cloudBin_modB hBpos i i'' 2 2 (by omega) (by omega) (congrArg Fin.val hi'')).1
        subst this; exact ⟨k, hed, hp⟩
    · have hv := congrArg Fin.val hi'; dsimp [cSt, rSt] at hv
      exact absurd (by omega)
        (cloudBin_no hBpos i i' (3 + j.val) 2 (by omega) (by omega) (by omega))
  rw [mem_ncaDBPProblem_iff] at hmem
  obtain ⟨_, hDBP⟩ := hmem
  obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
  have hpr' := PointedNA.isPruning_iff.1 hpr
  have hdet' := PointedNA.isDeterministic_iff.1 hdet
  have hDstart : D.start = pSt ⟨0, by omega⟩ := hpr'.1.trans hAstart
  have hsc' := (isGraphStronglyConnected_eq_true_iff G).1 hsc
  have hhit_from : ∀ (pref : List (Fin (cloudNCABinary G).numAlpha)) (j target : Fin n)
      (rPref : ℕ → Fin (cloudNCABinary G).numStates),
      rPref 0 = pSt ⟨0, by omega⟩ → rPref pref.length = pSt j →
      (∀ t (ht : t < pref.length), rPref (t + 1) ∈ D.step (rPref t) (pref[t]'ht)) →
      let w : ωSequence (Fin (cloudNCABinary G).numAlpha) := ⟨fun t =>
        if h : t < pref.length then pref[t]'h
        else (block target)[(t - pref.length) % (target.val + 3)]'(by
          rw [hblock_len]; exact Nat.mod_lt _ (by omega))⟩
      ∃ ρ : ωSequence (Fin (cloudNCABinary G).numStates),
        D.IsRunInf w ρ ∧ (∀ t ≤ pref.length, ρ t = rPref t) ∧
        ∃ m : ℕ, ρ (pref.length + m * (target.val + 3)) = pSt target := by
    intro pref j target rPref hr0 hrend hrstep w
    have hexPath : ∃ k : ℕ, ∃ path : Fin (k + 1) → Fin n,
        path 0 = j ∧ path (Fin.last k) = target ∧
        (∀ e : Fin k, (vs.getD (path e.castSucc).val 0,
          vs.getD (path e.succ).val 0) ∈ G.edges) := hsc' j target
    let d := Nat.find hexPath
    obtain ⟨path, hpath0, hpathEnd, hpathStep⟩ := Nat.find_spec hexPath
    have hpath_ne : ∀ e : Fin d, path e.castSucc ≠ target := fun e hEq =>
      Nat.find_min hexPath e.isLt
        ⟨fun i => path ⟨i.val, by omega⟩, hpath0, hEq,
          fun i => by have h := hpathStep ⟨i.val, by omega⟩; simpa using h⟩
    let L := target.val + 3
    have hLpos : 0 < L := by omega
    let blkRun (m : ℕ) : ℕ → Fin (cloudNCABinary G).numStates :=
      if hm : m < d then
        (hblock_run_ne (path ⟨m, by omega⟩) target (path ⟨m + 1, by omega⟩)
          (Ne.symm (hpath_ne ⟨m, hm⟩)) (hpathStep ⟨m, hm⟩)).choose
      else (hblock_run_eq target).choose
    have hblk0 : ∀ m, blkRun m 0 =
        if hm : m < d then pSt (path ⟨m, by omega⟩) else pSt target := fun m => by
      dsimp only [blkRun]; split_ifs with hm
      · exact (hblock_run_ne (path ⟨m, by omega⟩) target (path ⟨m + 1, by omega⟩)
          (Ne.symm (hpath_ne ⟨m, hm⟩)) (hpathStep ⟨m, hm⟩)).choose_spec.1
      · exact (hblock_run_eq target).choose_spec.1
    have hblkEnd : ∀ m, blkRun m L =
        if hm : m + 1 < d then pSt (path ⟨m + 1, by omega⟩) else pSt target := fun m => by
      dsimp only [blkRun]
      by_cases hm : m < d
      · simp only [hm, ↓reduceDIte]
        have h := (hblock_run_ne (path ⟨m, by omega⟩) target (path ⟨m + 1, by omega⟩)
          (Ne.symm (hpath_ne ⟨m, hm⟩)) (hpathStep ⟨m, hm⟩)).choose_spec.2.1
        split_ifs with hm1
        · exact h
        · have hlast : m + 1 = d := by omega
          have hfi : (⟨m + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hlast])
          have hpe : path ⟨m + 1, by omega⟩ = target := (congrArg path hfi).trans hpathEnd
          exact h.trans (congrArg pSt hpe)
      · have hm1 : ¬(m + 1 < d) := by omega
        simp only [hm, hm1, ↓reduceDIte]
        exact (hblock_run_eq target).choose_spec.2.1
    have hblkStep : ∀ m r (hr : r < (block target).length),
        blkRun m (r + 1) ∈ A.step (blkRun m r) ((block target)[r]'hr) := fun m r hr => by
      dsimp only [blkRun]; split_ifs with hm
      · exact (hblock_run_ne (path ⟨m, by omega⟩) target (path ⟨m + 1, by omega⟩)
          (Ne.symm (hpath_ne ⟨m, hm⟩)) (hpathStep ⟨m, hm⟩)).choose_spec.2.2 r hr
      · exact (hblock_run_eq target).choose_spec.2.2.2 r hr
    let ρAfn : ℕ → Fin (cloudNCABinary G).numStates := fun t =>
      if t < pref.length then rPref t
      else blkRun ((t - pref.length) / L) ((t - pref.length) % L)
    let ρA : ωSequence (Fin (cloudNCABinary G).numStates) := ⟨ρAfn⟩
    have hwA : w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept) := by
      refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, PointedNA.isRunInf_iff.2 ⟨?_, fun t => ?_⟩,
        coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨pref.length + d * L, fun t ht => ?_⟩)⟩
      · change ρAfn 0 = A.start
        dsimp only [ρAfn]
        by_cases hp0 : 0 < pref.length
        · simp only [hp0, ↓reduceIte, hr0, hAstart]
        · have hpz : pref.length = 0 := by omega
          simp only [hp0, ↓reduceIte, Nat.zero_sub, Nat.zero_div, Nat.zero_mod, hblk0]
          have hj0 : j = ⟨0, by omega⟩ := by
            have h := hr0.symm.trans (hpz ▸ hrend)
            exact (cloudBin_modB hBpos ⟨0, by omega⟩ j 0 0 (by omega) (by omega)
              (congrArg Fin.val h)).1.symm
          by_cases hd0 : 0 < d
          · simp only [hd0, ↓reduceDIte]
            rw [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl, hpath0, hj0, hAstart]
          · have hdz : d = 0 := by omega
            have htarg : target = j := by
              have h0l : (0 : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hdz])
              exact hpathEnd.symm.trans ((congrArg path h0l).symm.trans hpath0)
            simp only [hd0, ↓reduceDIte, htarg, hj0, hAstart]
      · change ρAfn (t + 1) ∈ A.step (ρAfn t) (w.get t)
        dsimp only [ρAfn, w]
        by_cases ht1 : t + 1 < pref.length
        · have ht0 : t < pref.length := by omega
          simp only [ht1, ht0, ↓reduceIte, ↓reduceDIte]
          exact hpr'.2 _ _ (hrstep t ht0)
        · by_cases ht0 : t < pref.length
          · have hteq : t + 1 = pref.length := by omega
            simp only [ht0, ↓reduceIte, ↓reduceDIte, hteq, Nat.sub_self, Nat.zero_div,
              Nat.zero_mod, hblk0]
            have hst := hpr'.2 _ _ (hrstep t ht0)
            rw [hteq, hrend] at hst
            by_cases hd0 : 0 < d
            · simpa [hd0, hpath0] using hst
            · have hdz : d = 0 := by omega
              have htarg : target = j := by
                have h0l : (0 : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hdz])
                exact hpathEnd.symm.trans ((congrArg path h0l).symm.trans hpath0)
              simpa [hd0, htarg] using hst
          · simp only [ht1, ht0, ↓reduceIte, ↓reduceDIte]
            set s := t - pref.length
            have hs1 : t + 1 - pref.length = s + 1 := by omega
            simp only [hs1]
            have hrem := Nat.mod_lt s hLpos
            have hst := hblkStep (s / L) (s % L) (by rw [hblock_len]; exact hrem)
            by_cases hlast : s % L + 1 = L
            · have hEq : s + 1 = (s / L + 1) * L := by
                have := Nat.div_add_mod s L; linarith
              have hdiv1 : (s + 1) / L = s / L + 1 := by
                rw [hEq, Nat.mul_div_cancel _ hLpos]
              have hmod1 : (s + 1) % L = 0 := by rw [hEq, Nat.mul_mod_left]
              rw [hdiv1, hmod1, hblk0]
              rw [hlast, hblkEnd] at hst
              exact hst
            · have h1 : s + 1 = L * (s / L) + (s % L + 1) := by
                have := Nat.div_add_mod s L; linarith
              have hdiv1 : (s + 1) / L = s / L := by
                rw [h1, Nat.mul_add_div hLpos,
                  Nat.div_eq_of_lt (show s % L + 1 < L by omega), Nat.add_zero]
              have hmod1 : (s + 1) % L = s % L + 1 := by
                rw [h1, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (show s % L + 1 < L by omega)]
              rw [hdiv1, hmod1]; exact hst
      · change ρAfn t ∈ A.accept
        dsimp only [ρAfn]
        have hnot : ¬(t < pref.length) := by omega
        have hge : d ≤ (t - pref.length) / L := by
          rw [Nat.le_div_iff_mul_le hLpos]; omega
        simp only [hnot, ↓reduceIte, blkRun, show ¬((t - pref.length) / L < d) by omega,
          ↓reduceDIte]
        exact (hblock_run_eq target).choose_spec.2.2.1 _ (Nat.mod_lt _ hLpos).le
    rw [← hlang] at hwA
    obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
    have hρ' := PointedNA.isRunInf_iff.1 hρ
    rw [coBuchiCond_iff, Filter.eventually_atTop] at hAcc
    obtain ⟨N, hN⟩ := hAcc
    have hagree : ∀ t ≤ pref.length, ρ t = rPref t := by
      intro t
      induction t with
      | zero => intro _; rw [hρ'.1, hDstart, hr0]
      | succ t ih =>
        intro ht
        have ht' : t < pref.length := by omega
        have h1 := hρ'.2 t
        rw [ih (by omega)] at h1
        have h1' : ρ (t + 1) ∈ D.step (rPref t) (pref[t]'ht') := by
          change ρ (t + 1) ∈ D.step (rPref t) (w.get t) at h1
          dsimp only [w] at h1
          simpa only [ht', ↓reduceDIte] using h1
        exact hdet' _ _ h1' (hrstep t ht')
    have hsub_at : ∀ m r (hr : r < (block target).length),
        ρ (pref.length + m * L + (r + 1)) ∈
          A.step (ρ (pref.length + m * L + r)) ((block target)[r]'hr) := fun m r hr => by
      have h := hpr'.2 _ _ (hρ'.2 (pref.length + m * L + r))
      have hnot : ¬(pref.length + m * L + r < pref.length) := by omega
      have hmod : (pref.length + m * L + r - pref.length) % (target.val + 3) = r := by
        rw [show pref.length + m * L + r - pref.length = (target.val + 3) * m + r by
          dsimp [L]; ring_nf; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hblock_len] at hr; exact hr)]
      have hw_eq : w (pref.length + m * L + r) = (block target)[r]'hr := by
        change w.get _ = _; dsimp only [w]; simp only [hnot, ↓reduceDIte, hmod]
      rw [hw_eq] at h
      simpa [Nat.add_assoc] using h
    have hbd : ∀ m, ∃ v : Fin n, ρ (pref.length + m * L) = pSt v := by
      intro m
      induction m with
      | zero => exact ⟨j, by simpa using (hagree pref.length le_rfl).trans hrend⟩
      | succ m ih =>
        obtain ⟨v, hv⟩ := ih
        have hdetB := hblock_det v target (fun r => ρ (pref.length + m * L + r)) hv (hsub_at m)
        have hidx : pref.length + (m + 1) * L = pref.length + m * L + L := by ring
        rw [hidx]
        by_cases htv : target = v
        · exact ⟨v, hdetB.1 htv⟩
        · obtain ⟨_, k, _, hk⟩ := hdetB.2 htv
          exact ⟨k, hk⟩
    obtain ⟨v, hv⟩ := hbd N
    have hdetB := hblock_det v target (fun r => ρ (pref.length + N * L + r)) hv (hsub_at N)
    by_cases htv : target = v
    · exact ⟨ρ, hρ, hagree, N, by rw [← htv] at hv; exact hv⟩
    · have hrSt := (hdetB.2 htv).1
      have hacc := hN (pref.length + N * L + (target.val + 2)) (by nlinarith)
      rw [hrSt] at hacc
      exact absurd hacc (hr_nacc v)
  have hreach_D : ∀ j : Fin n, ∃ (pref : List (Fin (cloudNCABinary G).numAlpha))
      (rPref : ℕ → Fin (cloudNCABinary G).numStates),
      rPref 0 = pSt ⟨0, by omega⟩ ∧ rPref pref.length = pSt j ∧
      ∀ t (ht : t < pref.length), rPref (t + 1) ∈ D.step (rPref t) (pref[t]'ht) := by
    intro j
    obtain ⟨ρ, hρ, _, m, hm⟩ := hhit_from [] ⟨0, by omega⟩ j (fun _ => pSt ⟨0, by omega⟩)
      rfl rfl (fun _ h => by simp at h)
    have hρ' := PointedNA.isRunInf_iff.1 hρ
    let L := j.val + 3
    refine ⟨List.ofFn (fun t : Fin (m * L) =>
      (block j)[t.val % L]'(by rw [hblock_len]; exact Nat.mod_lt _ (by omega))),
      ρ, hρ'.1.trans hDstart, by simpa using hm, fun t ht => ?_⟩
    simp only [List.length_ofFn] at ht
    rw [List.getElem_ofFn]
    simpa using hρ'.2 t
  have hf_ex : ∀ j : Fin n, ∃ k : Fin n,
      (vs.getD j.val 0, vs.getD k.val 0) ∈ G.edges ∧ pSt k ∈ D.step (rSt j) b1 := by
    intro j
    obtain ⟨pref, rPref, hr0, hrend, hrstep⟩ := hreach_D j
    let target : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : target ≠ j := by
      intro h; have hv := congrArg Fin.val h; dsimp only [target] at hv
      split_ifs at hv with hj0 <;> simp at hv <;> omega
    obtain ⟨ρ, hρ, hagree, _, _⟩ := hhit_from pref j target rPref hr0 hrend hrstep
    have hρ' := PointedNA.isRunInf_iff.1 hρ
    have hsub : ∀ r (hr : r < (block target).length),
        ρ (pref.length + (r + 1)) ∈ A.step (ρ (pref.length + r)) ((block target)[r]'hr) := by
      intro r hr
      have h := hpr'.2 _ _ (hρ'.2 (pref.length + r))
      have hnot : ¬(pref.length + r < pref.length) := by omega
      have hmod : (pref.length + r - pref.length) % (target.val + 3) = r := by
        rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by rw [hblock_len] at hr; exact hr)]
      have hw_eq : (if hlt : pref.length + r < pref.length then pref[pref.length + r]'hlt
          else (block target)[(pref.length + r - pref.length) % (target.val + 3)]'(by
            rw [hblock_len]; exact Nat.mod_lt _ (by omega))) = (block target)[r]'hr := by
        simp only [hnot, ↓reduceDIte, hmod]
      change _ ∈ A.step _ (if hlt : pref.length + r < pref.length then
        pref[pref.length + r]'hlt else (block target)[(pref.length + r - pref.length) %
        (target.val + 3)]'(by rw [hblock_len]; exact Nat.mod_lt _ (by omega))) at h
      rw [hw_eq] at h
      simpa only [Nat.add_assoc] using h
    have hdetB := (hblock_det j target (fun r => ρ (pref.length + r))
      ((hagree pref.length le_rfl).trans hrend) hsub).2 hne
    obtain ⟨hrSt, k, hed, hk⟩ := hdetB
    have hstD := hρ'.2 (pref.length + (target.val + 2))
    have hnot : ¬(pref.length + (target.val + 2) < pref.length) := by omega
    have hmod : (pref.length + (target.val + 2) - pref.length) % (target.val + 3) =
        target.val + 2 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]
    have hb1 : (block target)[target.val + 2]'(by rw [hblock_len]; omega) = b1 := by
      simp only [block, List.getElem_append_right (show (List.replicate (target.val +
        1) b0).length ≤ target.val + 2 by simp),
        List.length_replicate, show target.val + 2 - (target.val + 1) = 1 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]
    have hstD' : ρ (pref.length + (target.val + 3)) ∈ D.step (rSt j) b1 := by
      have h := hstD
      have hw_eq : (if hlt : pref.length + (target.val + 2) < pref.length then
          pref[pref.length + (target.val + 2)]'hlt
          else (block target)[(pref.length + (target.val + 2) - pref.length) %
            (target.val + 3)]'(by rw [hblock_len]; exact Nat.mod_lt _ (by omega))) = b1 := by
        simp only [hnot, ↓reduceDIte, hmod, hb1]
      change _ ∈ D.step _ (if hlt : pref.length + (target.val + 2) < pref.length then
        pref[pref.length + (target.val + 2)]'hlt else (block target)[(pref.length +
        (target.val + 2) - pref.length) % (target.val + 3)]'(by
          rw [hblock_len]; exact Nat.mod_lt _ (by omega))) at h
      rw [hw_eq] at h
      rwa [hrSt, show pref.length + (target.val + 2) + 1 = pref.length + (target.val + 3) by omega]
        at h
    exact ⟨k, hed, hk ▸ hstD'⟩
  let f (j : Fin n) : Fin n := (hf_ex j).choose
  have hf_edge : ∀ j, (vs.getD j.val 0, vs.getD (f j).val 0) ∈ G.edges :=
    fun j => (hf_ex j).choose_spec.1
  have hf_step : ∀ j, pSt (f j) ∈ D.step (rSt j) b1 := fun j => (hf_ex j).choose_spec.2
  have hf_reach_ne : ∀ j target : Fin n, target ≠ j → ∃ m ≥ 1, f^[m] j = target := by
    intro j target hne
    obtain ⟨pref, rPref, hr0, hrend, hrstep⟩ := hreach_D j
    obtain ⟨ρ, hρ, hagree, M, hM⟩ := hhit_from pref j target rPref hr0 hrend hrstep
    have hρ' := PointedNA.isRunInf_iff.1 hρ
    let L := target.val + 3
    have hnot_all : ¬ ∀ s ≤ M, f^[s] j ≠ target := by
      intro hall
      have htrack : ∀ s ≤ M, ρ (pref.length + s * L) = pSt (f^[s] j) := by
        intro s
        induction s with
        | zero => intro _; simpa using (hagree pref.length le_rfl).trans hrend
        | succ s ih =>
          intro hs
          have hcur := ih (by omega)
          have hne_s : f^[s] j ≠ target := hall s (by omega)
          have hsub : ∀ r (hr : r < (block target).length),
              ρ (pref.length + s * L + (r + 1)) ∈
                A.step (ρ (pref.length + s * L + r)) ((block target)[r]'hr) := fun r hr => by
            have h := hpr'.2 _ _ (hρ'.2 (pref.length + s * L + r))
            have hnot : ¬(pref.length + s * L + r < pref.length) := by omega
            have hmod : (pref.length + s * L + r - pref.length) % (target.val + 3) = r := by
              rw [show pref.length + s * L + r - pref.length =
                (target.val + 3) * s + r by dsimp [L]; ring_nf; omega,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hblock_len] at hr; exact hr)]
            have hw_eq : (if hlt : pref.length + s * L + r < pref.length then
                pref[pref.length + s * L + r]'hlt
                else (block target)[(pref.length + s * L + r - pref.length) %
                  (target.val + 3)]'(by rw [hblock_len]; exact Nat.mod_lt _ (by omega))) =
                (block target)[r]'hr := by simp only [hnot, ↓reduceDIte, hmod]
            change _ ∈ A.step _ (if hlt : pref.length + s * L + r < pref.length then
              pref[pref.length + s * L + r]'hlt else (block target)[(pref.length + s * L +
              r - pref.length) % (target.val + 3)]'(by
                rw [hblock_len]; exact Nat.mod_lt _ (by omega))) at h
            rw [hw_eq] at h
            simpa only [Nat.add_assoc] using h
          have hrSt := ((hblock_det (f^[s] j) target
            (fun r => ρ (pref.length + s * L + r)) hcur hsub).2 (Ne.symm hne_s)).1
          have hstD := hρ'.2 (pref.length + s * L + (target.val + 2))
          have hnot : ¬(pref.length + s * L + (target.val + 2) < pref.length) := by omega
          have hmod : (pref.length + s * L + (target.val + 2) - pref.length) %
              (target.val + 3) = target.val + 2 := by
            rw [show pref.length + s * L + (target.val + 2) - pref.length =
              (target.val + 3) * s + (target.val + 2) by dsimp [L]; ring_nf; omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hb1 : (block target)[target.val + 2]'(by rw [hblock_len]; omega) = b1 := by
            simp only [block, List.getElem_append_right (show (List.replicate (target.val +
              1) b0).length ≤ target.val + 2 by simp),
              List.length_replicate, show target.val + 2 - (target.val + 1) = 1 by omega,
              List.getElem_cons_succ, List.getElem_cons_zero]
          have hstD' : ρ (pref.length + (s + 1) * L) ∈ D.step (rSt (f^[s] j)) b1 := by
            have h := hstD
            have hw_eq : (if hlt : pref.length + s * L + (target.val + 2) < pref.length then
                pref[pref.length + s * L + (target.val + 2)]'hlt
                else (block target)[(pref.length + s * L + (target.val + 2) - pref.length) %
                  (target.val + 3)]'(by rw [hblock_len]; exact Nat.mod_lt _ (by omega))) =
                b1 := by simp only [hnot, ↓reduceDIte, hmod, hb1]
            change _ ∈ D.step _ (if hlt : pref.length + s * L + (target.val + 2) <
              pref.length then pref[pref.length + s * L + (target.val + 2)]'hlt
              else (block target)[(pref.length + s * L + (target.val + 2) - pref.length) %
                (target.val + 3)]'(by rw [hblock_len]; exact Nat.mod_lt _ (by omega))) at h
            rw [hw_eq] at h
            rwa [hrSt, show pref.length + s * L + (target.val + 2) + 1 =
              pref.length + (s + 1) * L by ring] at h
          rw [Function.iterate_succ_apply']
          exact hdet' _ _ hstD' (hf_step (f^[s] j))
      have hMtr := htrack M le_rfl
      rw [hM] at hMtr
      have hEq := (cloudBin_modB hBpos target (f^[M] j) 0 0 (by omega) (by omega)
        (congrArg Fin.val hMtr)).1
      exact hall M le_rfl hEq.symm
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
      exact ⟨m₂ + m₁, by omega, by rw [Function.iterate_add_apply, h1, h2]⟩
    · exact hf_reach_ne i j (Ne.symm hij)
  obtain ⟨hnd, hcov, hloopn⟩ := functional_stronglyConnected_hamCycle hn2 f hf_reach
  let p : List ℕ := ((List.range n).map fun k => f^[k] ⟨0, by omega⟩).map
    fun i => vs.getD i.val 0
  refine ⟨p, ?_, fun v => ?_, by simp [p]; omega, ?_⟩
  · rw [List.nodup_map_iff_inj_on hnd]
    intro a _ b _ hEq
    have ha := Graph.vertexEquiv_apply G a
    have hb := Graph.vertexEquiv_apply G b
    exact G.vertexEquiv.injective (Subtype.ext (by rw [ha, hb]; exact hEq))
  · simp only [p, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩; rw [← Graph.vertexEquiv_apply G i]; exact (G.vertexEquiv i).2
    · intro hv
      let i := G.vertexEquiv.symm ⟨v, hv⟩
      obtain ⟨r, hr, hri⟩ := List.mem_map.1 (hcov i)
      exact ⟨i, ⟨r, hr, hri⟩, by rw [← Graph.vertexEquiv_apply G i, Equiv.apply_symm_apply]⟩
  · rw [Cycle.chain_coe_iff_isChain_append_take_one]
    have hp_len : p.length = n := by simp [p]
    have hp_get : ∀ k (hk : k < n), p[k]'(by omega) =
        vs.getD (f^[k] ⟨0, by omega⟩).val 0 := fun k _ => by simp [p]
    have hptake : p.take 1 = [vs.getD 0 0] := by
      cases h : p with
      | nil => simp [h] at hp_len; omega
      | cons x xs =>
        have hx : x = p[0]'(by omega) := by simp [h]
        rw [List.take_succ_cons, List.take_zero, hx, hp_get 0 (by omega)]; rfl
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

private theorem cloudNCABinary_main_bwd (G : Graph)
    (hn2 : 2 ≤ G.distinctVertices.length) (hsc : isGraphStronglyConnected G = true)
    (hham : G ∈ DirHamCycle) : cloudNCABinary G ∈ NCADBPProblem := by
  set vs := G.distinctVertices
  set n := vs.length
  set B := n + 3
  have hBpos : 0 < B := by omega
  have hdm : ∀ x : ℕ, (x / B) * B + x % B = x := fun x => by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x B
  have hwf : (cloudNCABinary G).WellFormed := cloudNCABinary_wellFormed G
  let A := (cloudNCABinary G).toFinAutomaton hwf
  have hnumS : (cloudNCABinary G).numStates = n * B := cloudNCABinary_numStates_main hn2 hsc
  have hnumA : (cloudNCABinary G).numAlpha = 2 := cloudNCABinary_numAlpha G
  have hacc_eq : (cloudNCABinary G).accept =
      (List.range n).flatMap fun i =>
        [i * B, i * B + 1] ++ (List.range n).map fun t => i * B + 3 + t :=
    cloudNCABinary_accept_main hn2 hsc
  let b0 : Fin (cloudNCABinary G).numAlpha := ⟨0, by omega⟩
  let b1 : Fin (cloudNCABinary G).numAlpha := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := fun h => by
    have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
  have hdiv_lt : ∀ s : Fin (cloudNCABinary G).numStates, s.val / B < n := fun s =>
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [← hnumS]; exact s.isLt)
  have hBi : ∀ i : Fin n, i.val * B + B ≤ n * B := fun i => by
    have : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right _ i.isLt
    linarith
  let pSt (i : Fin n) : Fin (cloudNCABinary G).numStates := ⟨i.val * B, by have := hBi i; omega⟩
  let qSt (i : Fin n) : Fin (cloudNCABinary G).numStates := ⟨i.val * B + 1, by have := hBi i; omega⟩
  let rSt (i : Fin n) : Fin (cloudNCABinary G).numStates := ⟨i.val * B + 2, by have := hBi i; omega⟩
  let cSt (i t : Fin n) : Fin (cloudNCABinary G).numStates :=
    ⟨i.val * B + 3 + t.val, by have := hBi i; omega⟩
  have hp_acc : ∀ i, pSt i ∈ A.accept := fun i => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
    exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [pSt]⟩
  have hq_acc : ∀ i, qSt i ∈ A.accept := fun i => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
    exact List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, by simp [qSt]⟩
  have hc_acc : ∀ i t, cSt i t ∈ A.accept := fun i t => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq]
    refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, cSt]
    exact Or.inr ⟨t.val, t.isLt, rfl⟩
  have hr_nacc : ∀ i, rSt i ∉ A.accept := fun i h => by
    rw [EncNFA.mem_toFinAutomaton_accept, hacc_eq] at h
    obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.1 h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range, rSt] at hmem
    have hj' : j < n := List.mem_range.1 hj
    rcases hmem with (hEq | hEq) | ⟨t, ht, hEq⟩
    · have := (cloudBin_modB hBpos i ⟨j, hj'⟩ 2 0 (by omega) (by omega) hEq).2; omega
    · have := (cloudBin_modB hBpos i ⟨j, hj'⟩ 2 1 (by omega) (by omega) hEq).2; omega
    · have := (cloudBin_modB hBpos i ⟨j, hj'⟩ 2 (3 + t) (by omega) (by omega)
        (by rw [← Nat.add_assoc]; exact hEq.symm)).2; omega
  have hstep_pc : ∀ i, cSt i ⟨0, by omega⟩ ∈ A.step (pSt i) b0 := fun i => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inl ⟨i.val, i.isLt, rfl, rfl, rfl⟩
  have hstep_cc : ∀ (i : Fin n) (t : ℕ) (ht : t + 1 < n),
      cSt i ⟨t + 1, ht⟩ ∈ A.step (cSt i ⟨t, by omega⟩) b0 := fun i t ht => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, t, ht, rfl, rfl,
      by dsimp [cSt, B, n, vs]; omega⟩)))
  have hstep_cq : ∀ i, qSt i ∈ A.step (cSt i i) b1 := fun i => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, rfl, rfl, rfl⟩))
  have hstep_cr : ∀ i j : Fin n, j ≠ i → rSt i ∈ A.step (cSt i j) b1 := fun i j hne => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i.val, i.isLt, j.val, j.isLt, fun h => hne (Fin.ext h), rfl, rfl, rfl⟩))))
  have hstep_qp : ∀ i, pSt i ∈ A.step (qSt i) b1 := fun i => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inl ⟨i.val, i.isLt, rfl, rfl, rfl⟩)
  have hstep_rp : ∀ i k : Fin n,
      (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges → pSt k ∈ A.step (rSt i) b1 := fun i k hed => by
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i.val, i.isLt, k.val, k.isLt, hed, rfl, rfl, rfl⟩))))
  have hinv : ∀ (s t : Fin (cloudNCABinary G).numStates) (a : Fin (cloudNCABinary G).numAlpha),
      t ∈ A.step s a →
        (∃ i, s = pSt i ∧ a = b0 ∧ t = cSt i ⟨0, by omega⟩) ∨
        (∃ i, s = qSt i ∧ a = b1 ∧ t = pSt i) ∨
        (∃ i, s = cSt i i ∧ a = b1 ∧ t = qSt i) ∨
        (∃ (i : Fin n) (x : ℕ) (hx : x + 1 < n),
          s = cSt i ⟨x, by omega⟩ ∧ a = b0 ∧ t = cSt i ⟨x + 1, hx⟩) ∨
        (∃ i j, j ≠ i ∧ s = cSt i j ∧ a = b1 ∧ t = rSt i) ∨
        (∃ i k, (vs.getD i.val 0, vs.getD k.val 0) ∈ G.edges ∧ s = rSt i ∧ a = b1 ∧
          t = pSt k) := by
    intro s t a hst
    rw [EncNFA.mem_toFinAutomaton_step, cloudNCABinary_mem_trans_main_iff hn2 hsc] at hst
    rcases hst with ⟨i, hi, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ |
      ⟨i, hi, x, hx1, h1, h2, h3⟩ | ⟨i, hi, j, hj, hne, h1, h2, h3⟩ |
      ⟨i, hi, k, hk, hed, h1, h2, h3⟩
    · exact Or.inl ⟨⟨i, hi⟩, Fin.ext h1, Fin.ext h2, Fin.ext (by simpa [cSt, B, n] using h3)⟩
    · exact Or.inr (Or.inl ⟨⟨i, hi⟩, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, x, hx1, Fin.ext h1, Fin.ext h2,
        Fin.ext (by simpa [cSt, B, n, Nat.add_assoc] using h3)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩,
        fun h => hne (congrArg Fin.val h), Fin.ext h1, Fin.ext h2, Fin.ext h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨k, hk⟩, hed,
        Fin.ext h1, Fin.ext h2, Fin.ext h3⟩))))
  obtain ⟨p, hnd, hmem, _, hch⟩ := hham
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
    have h1 := hch (posOf i) (by simp [List.length_append, List.length_take, hplen]; omega)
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
    dsimp only [posOf]; rw [hsucc_eq, List.Nodup.idxOf_getElem hnd]
  have hpos_inj : ∀ i j : Fin n, posOf i = posOf j → i = j := by
    intro i j hEq
    have h1 := hpos_get i; have h2 := hpos_get j
    rw [← Graph.vertexEquiv_apply G i] at h1; rw [← Graph.vertexEquiv_apply G j] at h2
    exact G.vertexEquiv.injective (Subtype.ext (by rw [← h1, ← h2]; congr 1))
  let stepD (s : Fin (cloudNCABinary G).numStates)
      (a : Fin (cloudNCABinary G).numAlpha) : Fin (cloudNCABinary G).numStates :=
    let i : Fin n := ⟨s.val / B, hdiv_lt s⟩
    let o := s.val % B
    if o = 0 then cSt i ⟨0, by omega⟩
    else if o = 1 then pSt i
    else if o = 2 then pSt (succVert i)
    else if a = b0 then
      if h : o - 3 + 1 < n then cSt i ⟨o - 3 + 1, h⟩ else s
    else if o - 3 = i.val then qSt i else rSt i
  let D : PointedNA (Fin (cloudNCABinary G).numStates) (Fin (cloudNCABinary G).numAlpha) :=
    { start := A.start
      step := fun s a =>
        {t | t ∈ A.step s a ∧
          ∀ i : Fin n, s = rSt i → a = b1 → t = pSt (succVert i)} }
  have hstep_eq : ∀ s a t, t ∈ D.step s a → t = stepD s a := by
    intro s a t ht
    rcases hinv s t a ht.1 with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, x, hx, rfl, rfl, rfl⟩ | ⟨i, j, hj, rfl, rfl, rfl⟩ |
      ⟨i, k, _, rfl, rfl, rfl⟩
    · have hm : (pSt i).val % B = 0 := Nat.mul_mod_left i.val B
      have hd : (pSt i).val / B = i.val := Nat.mul_div_cancel i.val (by omega)
      apply Fin.ext; dsimp only [stepD]; simp only [hm, ↓reduceIte, cSt, hd]
    · have hm : (qSt i).val % B = 1 := cloudBin_mod_o i.val 1 (by omega)
      have hd : (qSt i).val / B = i.val := cloudBin_div_o i.val 1 (by omega) (by omega)
      apply Fin.ext; dsimp only [stepD]
      simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, pSt, hd]
    · have hm : (cSt i i).val % B = 3 + i.val := by
        dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o i.val _ (by omega)
      have hd : (cSt i i).val / B = i.val := by
        dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_div_o i.val _ (by omega) (by omega)
      apply Fin.ext; dsimp only [stepD]
      simp only [hm, hd, show 3 + i.val ≠ 0 by omega, show 3 + i.val ≠ 1 by omega,
        show 3 + i.val ≠ 2 by omega, hb01.symm, ↓reduceIte,
        show 3 + i.val - 3 = i.val by omega, qSt]
    · have hm : (cSt i ⟨x, by omega⟩).val % B = 3 + x := by
        dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o i.val _ (by omega)
      have hd : (cSt i ⟨x, by omega⟩).val / B = i.val := by
        dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_div_o i.val _ (by omega) (by omega)
      apply Fin.ext; dsimp only [stepD]
      simp only [hm, hd, show 3 + x ≠ 0 by omega, show 3 + x ≠ 1 by omega,
        show 3 + x ≠ 2 by omega, ↓reduceIte, Nat.add_sub_cancel_left, hx, ↓reduceDIte, cSt]
    · have hm : (cSt i j).val % B = 3 + j.val := by
        dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o i.val _ (by omega)
      have hd : (cSt i j).val / B = i.val := by
        dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_div_o i.val _ (by omega) (by omega)
      have hne : 3 + j.val - 3 ≠ i.val := fun h => hj (Fin.ext (by omega))
      apply Fin.ext; dsimp only [stepD]
      simp only [hm, hd, show 3 + j.val ≠ 0 by omega, show 3 + j.val ≠ 1 by omega,
        show 3 + j.val ≠ 2 by omega, hb01.symm, hne, ↓reduceIte, rSt]
    · rw [ht.2 i rfl rfl]
      have hm : (rSt i).val % B = 2 := cloudBin_mod_o i.val 2 (by omega)
      have hd : (rSt i).val / B = i.val := cloudBin_div_o i.val 2 (by omega) (by omega)
      apply Fin.ext; dsimp only [stepD]
      simp only [hm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have hiEq : (⟨(rSt i).val / B, hdiv_lt (rSt i)⟩ : Fin n) = i := Fin.ext hd
      rw [hiEq]
  rw [mem_ncaDBPProblem_iff]
  refine ⟨hwf, PointedNA.isDBPOmega_iff.2 ⟨D,
    PointedNA.isPruning_iff.2 ⟨rfl, fun _ _ _ h => h.1⟩,
    PointedNA.isDeterministic_iff.2 fun s a t₁ ht₁ t₂ ht₂ =>
      (hstep_eq s a t₁ ht₁).trans (hstep_eq s a t₂ ht₂).symm, ?_⟩⟩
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
    let ρDfn : ℕ → Fin (cloudNCABinary G).numStates :=
      Nat.rec (motive := fun _ => Fin (cloudNCABinary G).numStates) A.start
        fun t s => stepD s (w t)
    let ρD : ωSequence (Fin (cloudNCABinary G).numStates) := ⟨ρDfn⟩
    have hcouple : ∀ t,
        (ρD t).val % B = (ρA t).val % B ∨
          ((ρD t).val % B = 1 ∧ (ρA t).val % B = 2) ∨
          ((ρD t).val % B = 2 ∧ (ρA t).val % B = 1) := by
      intro t
      induction t with
      | zero => exact Or.inl (by rw [hρA.1]; rfl)
      | succ t ih =>
        have hcurD : ρD (t + 1) = stepD (ρD t) (w t) := rfl
        rw [hcurD]
        rcases hinv (ρA t) (ρA (t + 1)) (w t) (hρA.2 t) with
          ⟨iA, hsA, ha, htA⟩ | ⟨iA, hsA, ha, htA⟩ | ⟨iA, hsA, ha, htA⟩ |
          ⟨iA, x, _, hsA, ha, htA⟩ | ⟨iA, j, _, hsA, ha, htA⟩ | ⟨iA, _, _, hsA, ha, htA⟩
        · have hoA : (ρA t).val % B = 0 := by rw [hsA]; simp [pSt, Nat.mul_mod_left]
          have hoD : (ρD t).val % B = 0 := by rcases ih with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          exact Or.inl (by
            rw [htA]; simp only [stepD, hoD, ↓reduceIte, cSt, Nat.add_zero]
            rw [cloudBin_mod_o _ 3 (by omega), cloudBin_mod_o _ 3 (by omega)])
        · have hoA : (ρA t).val % B = 1 := by rw [hsA]; exact cloudBin_mod_o iA.val 1 (by omega)
          have hoD : (ρD t).val % B = 1 ∨ (ρD t).val % B = 2 := by
            rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have h2 : (ρA (t + 1)).val % B = 0 := by rw [htA]; simp [pSt, Nat.mul_mod_left]
          rcases hoD with h1 | h1 <;>
            exact Or.inl (by simp [stepD, h1, pSt, Nat.mul_mod_left, h2])
        · have hoA : (ρA t).val % B = 3 + iA.val := by
            rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          have hoD : (ρD t).val % B = 3 + iA.val := by
            rcases ih with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have h2 : (ρA (t + 1)).val % B = 1 := by
            rw [htA]; exact cloudBin_mod_o iA.val 1 (by omega)
          have ha_ne : w t ≠ b0 := by rw [ha]; exact hb01.symm
          dsimp only [stepD]
          simp only [show (ρD t).val % B ≠ 0 by omega, show (ρD t).val % B ≠ 1 by omega,
            show (ρD t).val % B ≠ 2 by omega, ha_ne, ↓reduceIte]
          split_ifs
          · exact Or.inl (by rw [h2]; exact cloudBin_mod_o _ 1 (by omega))
          · exact Or.inr (Or.inr ⟨cloudBin_mod_o _ 2 (by omega), h2⟩)
        · have hoA : (ρA t).val % B = 3 + x := by
            rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          have hoD : (ρD t).val % B = 3 + x := by
            rcases ih with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have h2 : (ρA (t + 1)).val % B = 3 + (x + 1) := by
            rw [htA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          dsimp only [stepD]
          simp only [show (ρD t).val % B ≠ 0 by omega, show (ρD t).val % B ≠ 1 by omega,
            show (ρD t).val % B ≠ 2 by omega, ha, ↓reduceIte,
            show (ρD t).val % B - 3 + 1 < n by omega, ↓reduceDIte]
          exact Or.inl (by
            dsimp [cSt]; rw [Nat.add_assoc, cloudBin_mod_o _ _ (by omega), h2]; omega)
        · have hoA : (ρA t).val % B = 3 + j.val := by
            rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          have hoD : (ρD t).val % B = 3 + j.val := by
            rcases ih with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have h2 : (ρA (t + 1)).val % B = 2 := by
            rw [htA]; exact cloudBin_mod_o iA.val 2 (by omega)
          have ha_ne : w t ≠ b0 := by rw [ha]; exact hb01.symm
          dsimp only [stepD]
          simp only [show (ρD t).val % B ≠ 0 by omega, show (ρD t).val % B ≠ 1 by omega,
            show (ρD t).val % B ≠ 2 by omega, ha_ne, ↓reduceIte]
          split_ifs
          · exact Or.inr (Or.inl ⟨cloudBin_mod_o _ 1 (by omega), h2⟩)
          · exact Or.inl (by rw [h2]; exact cloudBin_mod_o _ 2 (by omega))
        · have hoA : (ρA t).val % B = 2 := by rw [hsA]; exact cloudBin_mod_o iA.val 2 (by omega)
          have hoD : (ρD t).val % B = 1 ∨ (ρD t).val % B = 2 := by
            rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have h2 : (ρA (t + 1)).val % B = 0 := by rw [htA]; simp [pSt, Nat.mul_mod_left]
          rcases hoD with h1 | h1 <;>
            exact Or.inl (by simp [stepD, h1, pSt, Nat.mul_mod_left, h2])
    have hρDrun : D.IsRunInf w ρD := by
      refine PointedNA.isRunInf_iff.2 ⟨rfl, fun t => ?_⟩
      change stepD (ρD t) (w t) ∈ D.step (ρD t) (w t)
      let iD : Fin n := ⟨(ρD t).val / B, hdiv_lt (ρD t)⟩
      have hdiv_mod : (ρD t).val = iD.val * B + (ρD t).val % B := (hdm (ρD t).val).symm
      have hphase : ((ρD t).val % B = 0 ∧ w t = b0) ∨
          ((ρD t).val % B = 1 ∧ w t = b1) ∨
          ((ρD t).val % B = 2 ∧ w t = b1) ∨
          (∃ x : Fin n, (ρD t).val % B = 3 + x.val ∧
            ((x.val + 1 < n ∧ w t = b0) ∨ w t = b1)) := by
        have hc := hcouple t
        rcases hinv (ρA t) (ρA (t + 1)) (w t) (hρA.2 t) with
          ⟨iA, hsA, ha, _⟩ | ⟨iA, hsA, ha, _⟩ | ⟨iA, hsA, ha, _⟩ |
          ⟨iA, x, hx1, hsA, ha, _⟩ | ⟨iA, j, _, hsA, ha, _⟩ | ⟨iA, _, _, hsA, ha, _⟩
        · have : (ρA t).val % B = 0 := by rw [hsA]; simp [pSt, Nat.mul_mod_left]
          exact Or.inl ⟨by rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega, ha⟩
        · have : (ρA t).val % B = 1 := by rw [hsA]; exact cloudBin_mod_o iA.val 1 (by omega)
          rcases hc with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inl ⟨by omega, ha⟩)
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨h, ha⟩))
        · have : (ρA t).val % B = 3 + iA.val := by
            rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          exact Or.inr (Or.inr (Or.inr ⟨iA, by rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
            Or.inr ha⟩))
        · have : (ρA t).val % B = 3 + x := by
            rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          exact Or.inr (Or.inr (Or.inr ⟨⟨x, by omega⟩,
            by dsimp only; rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega, Or.inl ⟨hx1, ha⟩⟩))
        · have : (ρA t).val % B = 3 + j.val := by
            rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o iA.val _ (by omega)
          exact Or.inr (Or.inr (Or.inr ⟨j, by rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
            Or.inr ha⟩))
        · have : (ρA t).val % B = 2 := by rw [hsA]; exact cloudBin_mod_o iA.val 2 (by omega)
          rcases hc with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, ha⟩))
          · exact Or.inr (Or.inl ⟨h, ha⟩)
          · omega
      rcases hphase with ⟨ho, ha⟩ | ⟨ho, ha⟩ | ⟨ho, ha⟩ | ⟨x, ho, ⟨hx1, ha⟩ | ha⟩
      · have hsD : ρD t = pSt iD := Fin.ext (by dsimp [pSt]; omega)
        have hst : stepD (ρD t) (w t) = cSt iD ⟨0, by omega⟩ := by
          dsimp only [stepD]; simp only [ho, ↓reduceIte]; rfl
        rw [hst, hsD, ha]
        exact ⟨hstep_pc iD, fun i hi _ => by
          have := (cloudBin_modB hBpos iD i 0 2 (by omega) (by omega) (congrArg Fin.val hi)).2
          omega⟩
      · have hsD : ρD t = qSt iD := Fin.ext (by dsimp [qSt]; omega)
        have hst : stepD (ρD t) (w t) = pSt iD := by
          dsimp only [stepD]; simp only [ho, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rfl
        rw [hst, hsD, ha]
        exact ⟨hstep_qp iD, fun i hi _ => by
          have := (cloudBin_modB hBpos iD i 1 2 (by omega) (by omega) (congrArg Fin.val hi)).2
          omega⟩
      · have hsD : ρD t = rSt iD := Fin.ext (by dsimp [rSt]; omega)
        have hst : stepD (ρD t) (w t) = pSt (succVert iD) := by
          dsimp only [stepD]
          simp only [ho, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl
        rw [hst, hsD, ha]
        exact ⟨hstep_rp iD (succVert iD) (hf_edge iD), fun i hi _ => by
          have := (cloudBin_modB hBpos iD i 2 2 (by omega) (by omega) (congrArg Fin.val hi)).1
          subst this; rfl⟩
      · have hsD : ρD t = cSt iD x := Fin.ext (by dsimp [cSt]; omega)
        have hst : stepD (ρD t) (w t) = cSt iD ⟨x.val + 1, hx1⟩ := by
          dsimp only [stepD]
          simp only [show (ρD t).val % B ≠ 0 by omega, show (ρD t).val % B ≠ 1 by omega,
            show (ρD t).val % B ≠ 2 by omega, ha, ↓reduceIte,
            show (ρD t).val % B - 3 + 1 < n by omega, ↓reduceDIte]
          apply Fin.ext; dsimp [cSt, iD]; omega
        rw [hst, hsD, ha]
        exact ⟨hstep_cc iD x.val hx1, fun i hi _ => by
          have := (cloudBin_modB hBpos iD i (3 + x.val) 2 (by omega) (by omega) (by
            have := congrArg Fin.val hi; dsimp [cSt, rSt] at this; omega)).2; omega⟩
      · have hsD : ρD t = cSt iD x := Fin.ext (by dsimp [cSt]; omega)
        by_cases hxi : x = iD
        · have hxval : x.val = (ρD t).val / B := congrArg Fin.val hxi
          have hst : stepD (ρD t) (w t) = qSt iD := by
            dsimp only [stepD]
            simp only [show (ρD t).val % B ≠ 0 by omega, show (ρD t).val % B ≠ 1 by omega,
              show (ρD t).val % B ≠ 2 by omega, ha, hb01.symm, ↓reduceIte,
              show (ρD t).val % B - 3 = (ρD t).val / B by omega]
            rfl
          rw [hst, hsD, hxi, ha]
          exact ⟨hstep_cq iD, fun i hi _ => by
            have := (cloudBin_modB hBpos iD i (3 + iD.val) 2 (by omega) (by omega) (by
              have := congrArg Fin.val hi; dsimp [cSt, rSt] at this; omega)).2; omega⟩
        · have hst : stepD (ρD t) (w t) = rSt iD := by
            dsimp only [stepD]
            have hne : (ρD t).val % B - 3 ≠ (ρD t).val / B := fun h =>
              hxi (Fin.ext (by dsimp [iD]; omega))
            simp only [show (ρD t).val % B ≠ 0 by omega, show (ρD t).val % B ≠ 1 by omega,
              show (ρD t).val % B ≠ 2 by omega, ha, hb01.symm, hne, ↓reduceIte]
            rfl
          rw [hst, hsD, ha]
          exact ⟨hstep_cr iD x hxi, fun i hi _ => by
            have := (cloudBin_modB hBpos iD i (3 + x.val) 2 (by omega) (by omega) (by
              have := congrArg Fin.val hi; dsimp [cSt, rSt] at this; omega)).2; omega⟩
    have hA_no_r : ∀ t ≥ N, (ρA t).val % B ≠ 2 := fun t ht h2 => by
      let iA : Fin n := ⟨(ρA t).val / B, hdiv_lt (ρA t)⟩
      have hs : ρA t = rSt iA := Fin.ext (by
        have := hdm (ρA t).val; dsimp [iA, rSt]; omega)
      exact hr_nacc iA (hs ▸ hN t ht)
    let target : Fin n := ⟨(ρA N).val / B, hdiv_lt (ρA N)⟩
    have hA_cloud : ∀ t ≥ N, (ρA t).val / B = target.val := by
      intro t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction d with
      | zero => rfl
      | succ d ih =>
        have hcur := ih (by omega)
        rcases hinv (ρA (N + d)) (ρA (N + (d + 1))) (w (N + d)) (hρA.2 (N + d)) with
          ⟨iA, hs, _, ht'⟩ | ⟨iA, hs, _, ht'⟩ | ⟨iA, hs, _, ht'⟩ |
          ⟨iA, x, _, hs, _, ht'⟩ | ⟨iA, _, _, hs, _, ht'⟩ | ⟨iA, _, _, hs, _, _⟩
        · rw [hs] at hcur; rw [ht']; simp only [pSt, cSt, Nat.add_assoc] at hcur ⊢
          rw [Nat.mul_div_cancel _ hBpos] at hcur
          rw [cloudBin_div_o iA.val 3 hBpos (by omega), ← hcur]
        · rw [hs] at hcur; rw [ht']; simp only [qSt, pSt] at hcur ⊢
          rw [cloudBin_div_o iA.val 1 hBpos (by omega)] at hcur
          rw [Nat.mul_div_cancel _ hBpos, ← hcur]
        · rw [hs] at hcur; rw [ht']; simp only [cSt, qSt, Nat.add_assoc] at hcur ⊢
          rw [cloudBin_div_o iA.val (3 + iA.val) hBpos (by omega)] at hcur
          rw [cloudBin_div_o iA.val 1 hBpos (by omega), ← hcur]
        · rw [hs] at hcur; rw [ht']; simp only [cSt, Nat.add_assoc] at hcur ⊢
          rw [cloudBin_div_o iA.val (3 + x) hBpos (by omega)] at hcur
          rw [cloudBin_div_o iA.val (3 + (x + 1)) hBpos (by omega), ← hcur]
        · exact absurd (by rw [ht']; exact cloudBin_mod_o iA.val 2 (by omega))
            (hA_no_r (N + (d + 1)) (by omega))
        · exact absurd (by rw [hs]; exact cloudBin_mod_o iA.val 2 (by omega))
            (hA_no_r (N + d) (by omega))
    let cloudD (t : ℕ) : Fin n := ⟨(ρD t).val / B, hdiv_lt (ρD t)⟩
    let pot (t : ℕ) : ℕ := (posOf target + n - posOf (cloudD t)) % n
    have hpot_step : ∀ t ≥ N,
        ((ρD t).val % B ≠ 2 → cloudD (t + 1) = cloudD t) ∧
        ((ρD t).val % B = 2 → cloudD (t + 1) = succVert (cloudD t)) := by
      intro t _
      have hcur : ρD (t + 1) = stepD (ρD t) (w t) := rfl
      refine ⟨fun hne2 => ?_, fun heq2 => ?_⟩
      · apply Fin.ext; dsimp only [cloudD]; rw [hcur]; dsimp only [stepD]
        simp only [hne2, ↓reduceIte]
        split_ifs with h0 h1 ha hx hq
        · exact cloudBin_div_o _ 3 hBpos (by omega)
        · exact cloudBin_div_o _ 0 hBpos hBpos
        · dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_div_o _ _ hBpos (by omega)
        · rfl
        · exact cloudBin_div_o _ 1 hBpos (by omega)
        · exact cloudBin_div_o _ 2 hBpos (by omega)
      · apply Fin.ext; dsimp only [cloudD]; rw [hcur]; dsimp only [stepD]
        simp only [heq2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        exact cloudBin_div_o _ 0 hBpos hBpos
    have hnot_r_at_target : ∀ t ≥ N + 1, (ρD t).val % B = 2 → cloudD t ≠ target := by
      intro t ht heq2 hEq
      have ht1 : t - 1 ≥ N := by omega
      have hprev : ρD t = stepD (ρD (t - 1)) (w (t - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]; rfl
      have hA2 : (ρA t).val % B = 1 := by
        rcases hcouple t with h | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (h.symm.trans heq2) (hA_no_r t (by omega))
        · omega
        · exact h
      have hAt : ρA t = qSt target := Fin.ext (by
        have hcl := hA_cloud t (by omega)
        have := hdm (ρA t).val; dsimp [qSt]; rw [← hcl]; omega)
      have hstA := hρA.2 (t - 1)
      rw [show t - 1 + 1 = t by omega, hAt] at hstA
      rcases hinv (ρA (t - 1)) (qSt target) (w (t - 1)) hstA with
        ⟨i', _, _, hq⟩ | ⟨i', _, _, hq⟩ | ⟨i', hsA, ha, hq⟩ |
        ⟨i', x, _, _, _, hq⟩ | ⟨i', _, _, _, _, hq⟩ | ⟨i', _, _, _, _, hq⟩
      · have := (cloudBin_modB hBpos target i' 1 3 (by omega) (by omega) (by
          have := congrArg Fin.val hq; dsimp [qSt, cSt] at this; omega)).2; omega
      · have := (cloudBin_modB hBpos target i' 1 0 (by omega) (by omega) (congrArg Fin.val hq)).2
        omega
      · have hi' : target = i' :=
          (cloudBin_modB hBpos target i' 1 1 (by omega) (by omega) (congrArg Fin.val hq)).1
        subst hi'
        have hoA1 : (ρA (t - 1)).val % B = 3 + target.val := by
          rw [hsA]; dsimp [cSt]; rw [Nat.add_assoc]; exact cloudBin_mod_o target.val _ (by omega)
        have hoD1 : (ρD (t - 1)).val % B = 3 + target.val := by
          rcases hcouple (t - 1) with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have hcl_eq : cloudD (t - 1) = target := by
          have hne2 : (ρD (t - 1)).val % B ≠ 2 := by omega
          have := (hpot_step (t - 1) ht1).1 hne2
          rw [show t - 1 + 1 = t by omega] at this
          exact this.symm.trans hEq
        have hcl_val : (ρD (t - 1)).val / B = target.val := congrArg Fin.val hcl_eq
        have ha_ne : w (t - 1) ≠ b0 := by rw [ha]; exact hb01.symm
        have hstep_val : (ρD t).val % B = 1 := by
          rw [hprev]; dsimp only [stepD]
          simp only [show (ρD (t - 1)).val % B ≠ 0 by omega,
            show (ρD (t - 1)).val % B ≠ 1 by omega,
            show (ρD (t - 1)).val % B ≠ 2 by omega, ha_ne, ↓reduceIte,
            show (ρD (t - 1)).val % B - 3 = (ρD (t - 1)).val / B by omega]
          exact cloudBin_mod_o _ 1 (by omega)
        omega
      · have := (cloudBin_modB hBpos target i' 1 (3 + (x + 1)) (by omega) (by omega) (by
          have := congrArg Fin.val hq; dsimp [qSt, cSt] at this; omega)).2; omega
      · have := (cloudBin_modB hBpos target i' 1 2 (by omega) (by omega) (congrArg Fin.val hq)).2
        omega
      · have := (cloudBin_modB hBpos target _ 1 0 (by omega) (by omega) (congrArg Fin.val hq)).2
        omega
    have hpot_dec : ∀ t ≥ N + 1, pot (t + 1) ≤ pot t ∧ ((ρD t).val % B = 2 →
      pot (t + 1) < pot t) := by
      intro t ht
      by_cases h2 : (ρD t).val % B = 2
      · have hne : cloudD t ≠ target := hnot_r_at_target t ht h2
        have hpos_ne : posOf (cloudD t) ≠ posOf target := fun h => hne (hpos_inj _ _ h)
        have hcl1 : cloudD (t + 1) = succVert (cloudD t) := (hpot_step t (by omega)).2 h2
        have hpt1 := hpos_lt target; have hpt2 := hpos_lt (cloudD t)
        have hpot_pos : 0 < pot t := by
          dsimp only [pot]
          by_contra h0; have hz : (posOf target + n - posOf (cloudD t)) % n = 0 := by omega
          by_cases hlt : posOf (cloudD t) ≤ posOf target
          · rw [show posOf target + n - posOf (cloudD t) =
              (posOf target - posOf (cloudD t)) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hz; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
        have hpot1 : pot (t + 1) = pot t - 1 := by
          dsimp only [pot]; rw [hcl1, hf_pos]
          by_cases hlast : posOf (cloudD t) + 1 = n
          · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
              Nat.mod_eq_of_lt hpt1]
            rw [show posOf target + n - posOf (cloudD t) = posOf target + 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
            omega
          · have hmod1 : (posOf (cloudD t) + 1) % n = posOf (cloudD t) + 1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod1]
            by_cases hlt : posOf (cloudD t) < posOf target
            · rw [show posOf target + n - (posOf (cloudD t) + 1) =
                (posOf target - posOf (cloudD t) - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega),
                show posOf target + n - posOf (cloudD t) =
                (posOf target - posOf (cloudD t)) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨by omega, fun _ => by omega⟩
      · have hcl1 : cloudD (t + 1) = cloudD t := (hpot_step t (by omega)).1 h2
        exact ⟨by simp [pot, hcl1], fun h => absurd h h2⟩
    refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, hρDrun, coBuchiCond_iff.2 ?_⟩
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    have hmono : ∀ a b, N + 1 ≤ a → a ≤ b → pot b ≤ pot a := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact (hpot_dec (a + d) (by omega)).1.trans (ih (by omega))
    have hdrop : ∀ m, ∃ t ≥ N + 1, pot t + m ≤ pot (N + 1) := by
      intro m
      induction m with
      | zero => exact ⟨N + 1, le_rfl, by omega⟩
      | succ m ih =>
        obtain ⟨t, ht, hle⟩ := ih
        obtain ⟨t', ht', hbad⟩ := hnot t
        have h2 : (ρD t').val % B = 2 := by
          by_contra hne2
          let iD : Fin n := ⟨(ρD t').val / B, hdiv_lt (ρD t')⟩
          have hdiv_mod := hdm (ρD t').val
          have ho_lt : (ρD t').val % B < B := Nat.mod_lt _ hBpos
          apply hbad
          by_cases h0 : (ρD t').val % B = 0
          · exact (show ρD t' =
              pSt iD from Fin.ext (by dsimp [pSt, iD]; omega)) ▸ hp_acc iD
          · by_cases h1 : (ρD t').val % B = 1
            · exact (show ρD t' =
                qSt iD from Fin.ext (by dsimp [qSt, iD]; omega)) ▸ hq_acc iD
            · have hge3 : 3 ≤ (ρD t').val % B := by omega
              exact (show ρD t' = cSt iD ⟨(ρD t').val % B - 3, by omega⟩ from
                Fin.ext (by dsimp [cSt, iD]; omega)) ▸ hc_acc iD _
        have := hmono t t' ht ht'
        have := (hpot_dec t' (by omega)).2 h2
        exact ⟨t' + 1, by omega, by omega⟩
    obtain ⟨t, _, hle⟩ := hdrop (pot (N + 1) + 1)
    omega

/-- Correctness of the binary-alphabet reduction (`arXiv:1811.00483`, `main.tex:1688`):
`cloudNCABinary G ∈ NCADBPBinaryProblem ↔ G ∈ DirHamCycle`. -/
theorem cloudNCABinary_mem_ncaDBPBinaryProblem_iff (G : Graph) :
    cloudNCABinary G ∈ NCADBPBinaryProblem ↔ G ∈ DirHamCycle := by
  rw [mem_ncaDBPBinaryProblem_iff, and_iff_right (cloudNCABinary_numAlpha G)]
  by_cases hn0 : G.distinctVertices.length = 0
  · rw [← cloudNCA_mem_ncaDBPProblem_iff G, cloudNCA_eq_nonDBPNCA_of_zero hn0,
      cloudNCABinary_eq_nonDBPNCA_of_zero hn0]
  · by_cases hn1 : G.distinctVertices.length = 1
    · rw [← cloudNCA_mem_ncaDBPProblem_iff G, cloudNCA_eq_of_one hn1,
        cloudNCABinary_eq_of_one hn1]
      by_cases hloop : (G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∈ G.edges <;>
        simp
    · by_cases hsc : isGraphStronglyConnected G = true
      · exact ⟨cloudNCABinary_main_fwd G (by omega) hsc, cloudNCABinary_main_bwd G (by omega) hsc⟩
      · have hscF : isGraphStronglyConnected G = false := by
          cases h : isGraphStronglyConnected G with | false => rfl | true => exact absurd h hsc
        rw [← cloudNCA_mem_ncaDBPProblem_iff G, cloudNCA_eq_nonDBPNCA_of_not_sc hn0 hn1 hscF,
          cloudNCABinary_eq_nonDBPNCA_of_not_sc hn0 hn1 hscF]

/-- **Section 7.5 (`main.tex:1688`)**: checking whether a binary-alphabet NCA is DBP is `NP`-hard.
-/
theorem ncaDBPBinary_npHard : NPHard encNFA NCADBPBinaryProblem :=
  Cslib.Complexity.DirHamCycle_npHard.trans
    ⟨cloudNCABinary, computableInPolyTime_cloudNCABinary,
      fun G => (cloudNCABinary_mem_ncaDBPBinaryProblem_iff G).symm⟩

/-- **Section 7.5 (`main.tex:1688`)**: checking whether a binary-alphabet NCA is DBP is
`NP`-complete. -/
theorem ncaDBPBinary_npComplete : NPComplete encNFA NCADBPBinaryProblem :=
  ⟨ncaDBPBinary_mem_NP, ncaDBPBinary_npHard⟩

end Papers.arxiv_1811_00483

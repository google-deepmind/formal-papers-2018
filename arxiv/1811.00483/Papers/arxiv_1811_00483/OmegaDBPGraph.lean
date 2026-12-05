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

public import Papers.arxiv_1811_00483.CoBuchiDBPHard

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Product-Graph SCC and Emerson–Lei Infrastructure for $\omega$-Automaton DBP (Section 8.3)

This module provides the shared polynomial-time product-graph reachability, nontrivial SCC
extraction, and Emerson–Lei iterative pruning algorithms used to prove `NP`-membership of DBP
checking for Rabin, Streett, and Muller automata (`arXiv:1811.00483`, Section 8.3,
`main.tex:1936–1948`).

## Main definitions

* `prodStepEdge`, `reachIn`, `inSameSCC`: polynomial-time nonempty reachability and nontrivial
  SCC equivalence inside any vertex subset `S` of `A × D_tot`.
* `emersonLeiSurvivors`, `emersonLeiNonEmpty`: polynomial-time Emerson–Lei greatest fixed-point
  checker for a Rabin pair `(G, B)` combined with an arbitrary list of Streett pairs `(Eⱼ, Fⱼ)`.

## Main results

* `mem_reachIn_iff`, `inSameSCC_eq_true_iff`: exact path characterizations of `reachIn` and
  `inSameSCC`.
* `exists_lasso_of_scc`, `exists_infOcc_scc_of_run`: exact correspondence between reachable
  nontrivial SCCs in `A × D_tot` and infinite-occurrence sets `infOcc` of runs of `A × D_tot`.
* `emersonLeiNonEmpty_eq_true_iff`, `computableInPolyTime_emersonLeiNonEmpty`: polynomial-time
  soundness and completeness of the generalized Rabin–Streett emptiness test.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Part 1: Restricted Product-Graph Reachability and Nontrivial SCCs -/

/-- One-step directed edge in the product graph `A × D_tot` (where sink `A.numStates` absorbs
missing `D`-transitions). -/
def prodStepEdge (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (u v : ProdV) : Bool :=
  (List.range A.numAlpha).any fun a =>
    decide ((u.1, a, v.1) ∈ A.trans) && decide (dTotStep A D u.2 a = v.2)

theorem prodStepEdge_eq_true_iff {A : EncNFA} {D : List (ℕ × ℕ × ℕ)} {u v : ProdV} :
    prodStepEdge A D u v = true ↔
      ∃ a < A.numAlpha, (u.1, a, v.1) ∈ A.trans ∧ dTotStep A D u.2 a = v.2 := by
  simp [prodStepEdge]

theorem computableInPolyTime_prodStepEdge :
    ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × ProdV) × ProdV =>
        prodStepEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        encProdV) encProdV) encBool := by
  unfold prodStepEdge
  let encTr := encPair encNat (encPair encNat encNat)
  let encP := encPair (encPair (encPair encNFA (encList encTr)) encProdV) encProdV
  have hAD : ComputableInPolyTime (fun p : _ => p.1.1) encP (encPair encNFA (encList encTr)) :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp hAD
  have hu1 : ComputableInPolyTime (fun p : _ => p.1.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hu2 : ComputableInPolyTime (fun p : _ => p.1.2.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hv1 : ComputableInPolyTime (fun p : _ => p.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hv2 : ComputableInPolyTime (fun p : _ => p.2.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hA)) ?_
  have hp := ComputableInPolyTime.fst encP encUnary
  have ha := ComputableInPolyTime.snd encP encUnary
  have htr := (ComputableInPolyTime.unary_to_binary.comp (hu1.comp hp)).prod
    ((ComputableInPolyTime.unary_to_binary.comp ha).prod
      (ComputableInPolyTime.unary_to_binary.comp (hv1.comp hp)))
  have hm := ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFATrans.comp (hA.comp hp)) htr
  have hdt := computableInPolyTime_dTotStep.comp (((hAD.comp hp).prod (hu2.comp hp)).prod ha)
  have heq := ComputableInPolyTime.decide_eq' hdt (hv2.comp hp)
  exact ComputableInPolyTime.bool_and.comp (hm.prod heq)

private def reachInStep (p : ((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × ProdV)
    (M : List ProdV) (v : ProdV) : Bool :=
  let A := p.1.1.1; let D := p.1.1.2; let S := p.1.2; let s := p.2
  decide (s ∈ S) && decide (v ∈ S) &&
    (prodStepEdge A D s v || M.any fun u => prodStepEdge A D u v)

/-- All product vertices reachable from `s` via a nonempty path staying inside `S`. -/
def reachIn (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (S : List ProdV) (s : ProdV) : List ProdV :=
  filterFixpoint reachInStep (((A, D), S), s) (allProdV A.numStates) []

theorem computableInPolyTime_reachIn :
    ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × ProdV =>
        reachIn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        (encList encProdV)) encProdV)
      (encList encProdV) := by
  unfold reachIn
  let encTr := encPair encNat (encPair encNat encNat)
  let encAD := encPair encNFA (encList encTr)
  let encP := encPair (encPair encAD (encList encProdV)) encProdV
  have hU : ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × ProdV => allProdV p.1.1.1.numStates)
      encP (encList encProdV) :=
    computableInPolyTime_allProdV.comp
      (computableInPolyTime_encNFANumStates.comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
  refine computableInPolyTime_filterFixpoint ComputableInPolyTime.id' hU (.const [])
    (fun _ => List.nil_sublist _) ?_
  unfold reachInStep
  let encQ := encPair (encPair encP (encList encProdV)) encProdV
  have hP : ComputableInPolyTime (fun q : _ => q.1.1) encQ encP :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hAD : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encAD :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hP)
  have hS : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ (encList encProdV) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hP)
  have hs : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encProdV :=
    (ComputableInPolyTime.snd _ _).comp hP
  have hM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encProdV) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hv : ComputableInPolyTime (fun q : _ => q.2) encQ encProdV := .snd _ _
  have hsS := ComputableInPolyTime.decide_mem hS hs
  have hvS := ComputableInPolyTime.decide_mem hS hv
  have h1 := computableInPolyTime_prodStepEdge.comp ((hAD.prod hs).prod hv)
  have h2 : ComputableInPolyTime
      (fun q : ((((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × ProdV) × List ProdV) × ProdV =>
        q.1.2.any fun u => prodStepEdge q.1.1.1.1.1 q.1.1.1.1.2 u q.2) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hM ?_
    exact computableInPolyTime_prodStepEdge.comp
      (((hAD.comp (.fst _ _)).prod (.snd _ _)).prod (hv.comp (.fst _ _)))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hsS.prod hvS)).prod
      (ComputableInPolyTime.bool_or' h1 h2))

/-- Exact characterization of `reachIn A D S s` via nonempty paths inside `S`. -/
theorem mem_reachIn_iff {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    {S : List ProdV} (s v : ProdV) :
    v ∈ reachIn A D S s ↔
      ∃ (u : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        0 < u.length ∧ r 0 = s ∧ r u.length = v ∧
        (∀ i ≤ u.length, r i ∈ S) ∧
        (∀ i (hi : i < u.length),
          ((r i).1, (u[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (u[i]'hi).val) := by
  have hmono : ∀ M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) →
      reachInStep (((A, D), S), s) M₁ x = true → reachInStep (((A, D), S), s) M₂ x = true := by
    intro M₁ M₂ x hM h
    simp only [reachInStep, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with h1 | ⟨y, hy, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hM y hy, he⟩
  have hfp := filterFixpoint_lfp_mem_iff (p := (((A, D), S), s)) (U := allProdV A.numStates) hmono
  constructor
  · intro hv
    refine filterFixpoint_lfp_le (good := reachInStep) (p := (((A, D), S), s))
      (U := allProdV A.numStates)
      (P := fun x => ∃ (u : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        0 < u.length ∧ r 0 = s ∧ r u.length = x ∧
        (∀ i ≤ u.length, r i ∈ S) ∧
        (∀ i (hi : i < u.length),
          ((r i).1, (u[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (u[i]'hi).val))
      (fun M x hM _ hgood => ?_) v hv
    simp only [reachInStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, prodStepEdge_eq_true_iff] at hgood
    obtain ⟨⟨hsS, hxS⟩, ⟨a, ha, htr, hdt⟩ | ⟨u, huM, a, ha, htr, hdt⟩⟩ := hgood
    · refine ⟨[⟨a, ha⟩], fun i => if i = 0 then s else x, by simp, rfl, rfl, fun i _ => ?_,
        fun i hi => ?_⟩
      · cases i with
        | zero => simpa using hsS
        | succ i => simpa using hxS
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using ⟨htr, hdt.symm⟩
    · obtain ⟨w, r, hpos, hr0, hrlen, hrS, hrstep⟩ := hM u huM
      refine ⟨w ++ [⟨a, ha⟩], fun i => if i ≤ w.length then r i else x, by simp,
        by simp [hr0], by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hil : i ≤ w.length
        · simpa [hil] using hrS i hil
        · simpa [hil] using hxS
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < w.length
        · have hi1 : i + 1 ≤ w.length := by omega
          have hi0 : i ≤ w.length := by omega
          simp only [hi0, hi1, ↓reduceIte, List.getElem_append_left hil]
          exact hrstep i hil
        · have hieq : i = w.length := by omega
          subst hieq
          simp only [le_refl, ↓reduceIte, show ¬(w.length + 1 ≤ w.length) by omega,
            List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hrlen]
          exact ⟨htr, hdt.symm⟩
  · rintro ⟨u, r, hpos, hr0, hrlen, hrS, hrstep⟩
    have hrec : ∀ k, 1 ≤ k → k ≤ u.length → r k ∈ reachIn A D S s := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        obtain ⟨htr, hdt⟩ := hrstep k (by omega)
        have hlt1 : (r (k + 1)).1 < A.numStates := (hwf.trans_lt _ htr).2.2
        have hlt2 : (r (k + 1)).2 < A.numStates + 1 := by
          rw [hdt]; exact Nat.lt_succ_of_le (dTotStep_le A D _ _)
        refine (hfp _).2 ⟨mem_allProdV_iff.2 ⟨hlt1, hlt2⟩, ?_⟩
        simp only [reachInStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.any_eq_true, prodStepEdge_eq_true_iff]
        refine ⟨⟨hr0 ▸ hrS 0 (by omega), hrS (k + 1) hk⟩, ?_⟩
        by_cases hk0 : k = 0
        · subst hk0; rw [← hr0]
          exact Or.inl ⟨(u[0]'(by omega)).val, (u[0]'(by omega)).isLt, htr, hdt.symm⟩
        · exact Or.inr ⟨r k, ih (by omega) (by omega),
            (u[k]'(by omega)).val, (u[k]'(by omega)).isLt, htr, hdt.symm⟩
    rw [← hrlen]
    exact hrec u.length hpos le_rfl

theorem reachIn_mono {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    {S₁ S₂ : List ProdV} (hsub : ∀ x ∈ S₁, x ∈ S₂) {s v : ProdV}
    (hv : v ∈ reachIn A D S₁ s) : v ∈ reachIn A D S₂ s := by
  rw [mem_reachIn_iff hwf] at hv ⊢
  obtain ⟨u, r, hpos, hr0, hrlen, hrS, hrstep⟩ := hv
  exact ⟨u, r, hpos, hr0, hrlen, fun i hi => hsub _ (hrS i hi), hrstep⟩

theorem reachIn_trans {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    {S : List ProdV} {s m v : ProdV}
    (h1 : m ∈ reachIn A D S s) (h2 : v ∈ reachIn A D S m) : v ∈ reachIn A D S s := by
  rw [mem_reachIn_iff hwf] at h1 h2 ⊢
  obtain ⟨u₁, r₁, hp₁, hr₁0, hr₁len, hr₁S, hr₁step⟩ := h1
  obtain ⟨u₂, r₂, hp₂, hr₂0, hr₂len, hr₂S, hr₂step⟩ := h2
  refine ⟨u₁ ++ u₂, fun i => if i ≤ u₁.length then r₁ i else r₂ (i - u₁.length),
    by simp; omega, by simp [hr₁0],
    by simp [show ¬(u₁.length + u₂.length ≤ u₁.length) by omega, hr₂len], fun i hi => ?_,
    fun i hi => ?_⟩
  · simp only [List.length_append] at hi
    by_cases hil : i ≤ u₁.length
    · simp only [hil, ↓reduceIte]; exact hr₁S i hil
    · simp only [hil, ↓reduceIte]; exact hr₂S (i - u₁.length) (by omega)
  · simp only [List.length_append] at hi
    by_cases hil : i < u₁.length
    · have hi1 : i + 1 ≤ u₁.length := by omega
      have hi0 : i ≤ u₁.length := by omega
      simp only [hi0, hi1, ↓reduceIte, List.getElem_append_left hil]
      exact hr₁step i hil
    · by_cases hi0 : i = u₁.length
      · subst hi0
        simp only [le_refl, show ¬(u₁.length + 1 ≤ u₁.length) by omega, ↓reduceIte,
          List.getElem_append_right le_rfl, Nat.sub_self,
          show u₁.length + 1 - u₁.length = 1 by omega, hr₁len, ← hr₂0]
        exact hr₂step 0 hp₂
      · have hnot0 : ¬(i ≤ u₁.length) := by omega
        have hnot1 : ¬(i + 1 ≤ u₁.length) := by omega
        simp only [hnot0, hnot1, ↓reduceIte, List.getElem_append_right (show u₁.length ≤
          i by omega),
          show i + 1 - u₁.length = i - u₁.length + 1 by omega]
        exact hr₂step (i - u₁.length) (by omega)

/-- Two vertices lie in the same nontrivial SCC of `S` in `A × D_tot`. -/
def inSameSCC (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (S : List ProdV) (u v : ProdV) : Bool :=
  decide (u ∈ reachIn A D S v) && decide (v ∈ reachIn A D S u)

theorem inSameSCC_eq_true_iff {A : EncNFA} {D : List (ℕ × ℕ × ℕ)} {S : List ProdV}
    {u v : ProdV} :
    inSameSCC A D S u v = true ↔ u ∈ reachIn A D S v ∧ v ∈ reachIn A D S u := by
  simp [inSameSCC]

theorem computableInPolyTime_inSameSCC :
    ComputableInPolyTime
      (fun p : (((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × ProdV) × ProdV =>
        inSameSCC p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        (encList encProdV)) encProdV) encProdV) encBool := by
  unfold inSameSCC
  let encTr := encPair encNat (encPair encNat encNat)
  let encADS := encPair (encPair encNFA (encList encTr)) (encList encProdV)
  let encP := encPair (encPair encADS encProdV) encProdV
  have hADS : ComputableInPolyTime (fun p : _ => p.1.1) encP encADS :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hu : ComputableInPolyTime (fun p : _ => p.1.2) encP encProdV :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hv : ComputableInPolyTime (fun p : _ => p.2) encP encProdV := .snd _ _
  have h1 := ComputableInPolyTime.decide_mem
    (computableInPolyTime_reachIn.comp (hADS.prod hv)) hu
  have h2 := ComputableInPolyTime.decide_mem
    (computableInPolyTime_reachIn.comp (hADS.prod hu)) hv
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-! ### Part 2: Exact Correspondence Between Nontrivial SCCs and Infinite Runs -/

/-- **SCC-to-Lasso Construction**: given any reachable vertex `v₀` on a nontrivial cycle inside
`S`, let `K := S.filter (inSameSCC A D S v₀ ·)`. There exists an infinite word `w` and a run `ρA`
of `A` on `w` (tracked deterministically by `rD` in `D_tot`) whose exact infinite-occurrence set in
`A × D_tot` is `K`. -/
theorem exists_lasso_of_scc {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hdet : isDetTrans D = true) {S : List ProdV} {v₀ : ProdV}
    (hreach : v₀ ∈ prodReachable A D) (hcyc : v₀ ∈ reachIn A D S v₀) :
    let K := S.filter fun u => inSameSCC A D S v₀ u
    ∃ (w : ωSequence (Fin A.numAlpha)) (ρA : ωSequence (Fin A.numStates)),
      let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
      (A.toFinAutomaton hwf).toPointedNA.IsRunInf w ρA ∧
      (∀ᶠ i in atTop, ((ρA i).val, rD i) ∈ K) ∧
      (∀ v, (∃ᶠ i in atTop, ((ρA i).val, rD i) = v) ↔ v ∈ K) ∧
      (∀ ρD : ωSequence (Fin A.numStates),
        (PointedNA.mk (A.toFinAutomaton hwf).start fun p a =>
          {q | (p.val, a.val, q.val) ∈ D}).IsRunInf w ρD → ∀ i, (ρD i).val = rD i) := by
  intro K
  have hv0K : v₀ ∈ K := List.mem_filter.2
    ⟨by
      obtain ⟨_, r, _, hr0, _, hrS, _⟩ := (mem_reachIn_iff hwf v₀ v₀).1 hcyc
      exact hr0 ▸ hrS 0 (Nat.zero_le _),
     inSameSCC_eq_true_iff.2 ⟨hcyc, hcyc⟩⟩
  -- Every pair `u, v ∈ K` is joined by a nonempty path staying ENTIRELY inside `K`!
  have hpathK : ∀ u ∈ K, ∀ v ∈ K,
      ∃ (w : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        0 < w.length ∧ r 0 = u ∧ r w.length = v ∧
        (∀ i ≤ w.length, r i ∈ K) ∧
        (∀ i (hi : i < w.length),
          ((r i).1, (w[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (w[i]'hi).val) := by
    intro u hu v hv
    have hu' := inSameSCC_eq_true_iff.1 (List.mem_filter.1 hu).2
    have hv' := inSameSCC_eq_true_iff.1 (List.mem_filter.1 hv).2
    have huv : v ∈ reachIn A D S u := reachIn_trans hwf hu'.1 hv'.2
    obtain ⟨w, r, hpos, hr0, hrlen, hrS, hrstep⟩ := (mem_reachIn_iff hwf u v).1 huv
    refine ⟨w, r, hpos, hr0, hrlen, fun i hi => List.mem_filter.2 ⟨hrS i hi, ?_⟩, hrstep⟩
    rw [inSameSCC_eq_true_iff]
    constructor
    · -- `v₀ ∈ reachIn A D S (r i)`: if `i = w.length`, `r i = v`; else `r i →+ v →+ v₀`.
      by_cases hil : i = w.length
      · rw [hil, hrlen]; exact hv'.1
      · have hrv : v ∈ reachIn A D S (r i) := by
          rw [mem_reachIn_iff hwf]
          refine ⟨List.ofFn (fun t : Fin (w.length - i) => w[i + t.val]'(by omega)),
            fun t => r (i + t), by simp; omega, by simp,
            by simp [show i + (w.length - i) = w.length by omega, hrlen],
            fun t ht => hrS (i + t) (by simp at ht; omega), fun t ht => ?_⟩
          simp only [List.length_ofFn] at ht
          rw [List.getElem_ofFn]
          simpa [Nat.add_assoc] using hrstep (i + t) (by omega)
        exact reachIn_trans hwf hrv hv'.1
    · -- `r i ∈ reachIn A D S v₀`: if `i = 0`, `r 0 = u`; else `v₀ →+ u →+ r i`.
      by_cases hi0 : i = 0
      · rw [hi0, hr0]; exact hu'.2
      · have hur : r i ∈ reachIn A D S u := by
          rw [mem_reachIn_iff hwf]
          refine ⟨List.ofFn (fun t : Fin i => w[t.val]'(by omega)), r,
            by simp; omega, hr0, by simp, fun t ht => hrS t (by simp at ht; omega), fun t ht => ?_⟩
          simp only [List.length_ofFn] at ht
          rw [List.getElem_ofFn]
          exact hrstep t (by omega)
        exact reachIn_trans hwf hu'.2 hur
  -- Build a single nonempty cycle `(c, r₂)` from `v₀` to `v₀` inside `K` visiting every `x ∈ K`.
  have hcover : ∀ (L : List ProdV), (∀ x ∈ L, x ∈ K) → ∀ cur ∈ K,
      ∃ (c : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        0 < c.length ∧ r 0 = cur ∧ r c.length = v₀ ∧
        (∀ i ≤ c.length, r i ∈ K) ∧
        (∀ x ∈ L, ∃ i < c.length, r i = x) ∧
        (∀ i (hi : i < c.length),
          ((r i).1, (c[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (c[i]'hi).val) := by
    intro L
    induction L with
    | nil =>
      intro _ cur hcur
      obtain ⟨c, r, hpos, hr0, hrlen, hrK, hrstep⟩ := hpathK cur hcur v₀ hv0K
      exact ⟨c, r, hpos, hr0, hrlen, hrK, (fun _ h => by cases h), hrstep⟩
    | cons x xs ih =>
      intro hL cur hcur
      have hxK : x ∈ K := hL x List.mem_cons_self
      obtain ⟨c₁, r₁, hp₁, hr₁0, hr₁len, hr₁K, hr₁step⟩ := hpathK cur hcur x hxK
      obtain ⟨c₂, r₂, hp₂, hr₂0, hr₂len, hr₂K, hr₂vis, hr₂step⟩ :=
        ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) x hxK
      refine ⟨c₁ ++ c₂, fun i => if i ≤ c₁.length then r₁ i else r₂ (i - c₁.length),
        by simp; omega, by simp [hr₁0],
        by simp [show ¬(c₁.length + c₂.length ≤ c₁.length) by omega, hr₂len], fun i hi => ?_,
        fun y hy => ?_, fun i hi => ?_⟩
      · simp only [List.length_append] at hi
        by_cases hil : i ≤ c₁.length
        · simp only [hil, ↓reduceIte]; exact hr₁K i hil
        · simp only [hil, ↓reduceIte]; exact hr₂K (i - c₁.length) (by omega)
      · rcases List.mem_cons.1 hy with rfl | hys
        · refine ⟨c₁.length, by simp; omega, by simp [hr₁len]⟩
        · obtain ⟨j, hj, hrj⟩ := hr₂vis y hys
          by_cases hj0 : j = 0
          · subst hj0; rw [hr₂0] at hrj
            exact ⟨c₁.length, by simp; omega, by simp [hr₁len, hrj]⟩
          · refine ⟨c₁.length + j, by simp; omega, ?_⟩
            simp only [show ¬(c₁.length + j ≤ c₁.length) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, hrj]
      · simp only [List.length_append] at hi
        by_cases hil : i < c₁.length
        · have hi1 : i + 1 ≤ c₁.length := by omega
          have hi0 : i ≤ c₁.length := by omega
          simp only [hi0, hi1, ↓reduceIte, List.getElem_append_left hil]
          exact hr₁step i hil
        · by_cases hi0 : i = c₁.length
          · subst hi0
            simp only [le_refl, show ¬(c₁.length + 1 ≤ c₁.length) by omega, ↓reduceIte,
              List.getElem_append_right le_rfl, Nat.sub_self,
              show c₁.length + 1 - c₁.length = 1 by omega, hr₁len, ← hr₂0]
            exact hr₂step 0 hp₂
          · have hnot0 : ¬(i ≤ c₁.length) := by omega
            have hnot1 : ¬(i + 1 ≤ c₁.length) := by omega
            simp only [hnot0, hnot1, ↓reduceIte,
              List.getElem_append_right (show c₁.length ≤ i by omega),
              show i + 1 - c₁.length = i - c₁.length + 1 by omega]
            exact hr₂step (i - c₁.length) (by omega)
  obtain ⟨u, r₁, hr₁0, hr₁len, hr₁step⟩ := (mem_prodReachable_iff hwf v₀).1 hreach
  obtain ⟨c, r₂, hcpos, hr₂0, hr₂len, hr₂K, hr₂vis, hr₂step⟩ := hcover K (fun _ h => h) v₀ hv0K
  -- Build infinite lasso word `w = u c^ω` and run `ρA`.
  let wfn : ℕ → Fin A.numAlpha := fun i =>
    if h : i < u.length then u[i]'h else c[(i - u.length) % c.length]'(Nat.mod_lt _ hcpos)
  let w : ωSequence (Fin A.numAlpha) := ⟨wfn⟩
  have hr1_lt : ∀ i ≤ u.length, (r₁ i).1 < A.numStates := by
    intro i hi
    cases i with
    | zero => rw [hr₁0]; exact hwf.start_lt
    | succ i => exact (hwf.trans_lt _ (hr₁step i (by omega)).1).2.2
  have hr2_lt : ∀ i ≤ c.length, (r₂ i).1 < A.numStates := by
    intro i hi
    cases i with
    | zero => rw [hr₂0, ← hr₁len]; exact hr1_lt u.length le_rfl
    | succ i => exact (hwf.trans_lt _ (hr₂step i (by omega)).1).2.2
  let ρAfn : ℕ → Fin A.numStates := fun i =>
    if h : i < u.length then ⟨(r₁ i).1, hr1_lt i h.le⟩
    else ⟨(r₂ ((i - u.length) % c.length)).1, hr2_lt _ (Nat.mod_lt _ hcpos).le⟩
  let ρA : ωSequence (Fin A.numStates) := ⟨ρAfn⟩
  let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
  have hρA_run : (A.toFinAutomaton hwf).toPointedNA.IsRunInf w ρA := by
    refine PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩
    · change ρAfn 0 = (A.toFinAutomaton hwf).start
      dsimp only [ρAfn]
      by_cases hu : 0 < u.length
      · simp only [hu, ↓reduceDIte]
        exact Fin.ext (by
          have h0 : (r₁ 0).1 = A.start := congrArg Prod.fst hr₁0
          dsimp only; rw [h0, EncNFA.toFinAutomaton_start])
      · have hu0 : u.length = 0 := by omega
        simp only [hu, ↓reduceDIte, Nat.zero_sub, Nat.zero_mod]
        exact Fin.ext (by
          have h0 : (r₂ 0).1 = A.start := by rw [hr₂0, ← hr₁len, hu0, hr₁0]
          dsimp only; rw [h0, EncNFA.toFinAutomaton_start])
    · rw [EncNFA.mem_toFinAutomaton_step]
      change ((ρAfn i).val, (wfn i).val, (ρAfn (i + 1)).val) ∈ A.trans
      dsimp only [ρAfn, wfn]
      by_cases hi1 : i + 1 < u.length
      · have hi0 : i < u.length := by omega
        simp only [hi1, hi0, ↓reduceDIte]; exact (hr₁step i hi0).1
      · by_cases hi0 : i < u.length
        · have heq : i + 1 = u.length := by omega
          simp only [hi1, hi0, ↓reduceDIte, show i + 1 - u.length = 0 by omega, Nat.zero_mod]
          have h1 : (r₂ 0).1 = (r₁ (i + 1)).1 := by rw [hr₂0, ← hr₁len, ← heq]
          rw [h1]; exact (hr₁step i hi0).1
        · simp only [hi1, hi0, ↓reduceDIte]
          have hrem := Nat.mod_lt (i - u.length) hcpos
          have hst := (hr₂step ((i - u.length) % c.length) hrem).1
          by_cases hlast : (i - u.length) % c.length + 1 = c.length
          · have hmod : (i + 1 - u.length) % c.length = 0 := by
              rw [show i + 1 - u.length = i - u.length + 1 by omega, Nat.add_mod]
              have : ((i - u.length) % c.length + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
              simpa [Nat.add_mod_mod] using this
            have h1 : (r₂ ((i + 1 - u.length) % c.length)).1 =
                (r₂ ((i - u.length) % c.length + 1)).1 := by rw [hmod, hr₂0, ← hr₂len, hlast]
            rw [h1]; exact hst
          · have hmod : (i + 1 - u.length) % c.length = (i - u.length) % c.length + 1 := by
              rw [show i + 1 - u.length = i - u.length + 1 by omega]
              have hc1 : 1 < c.length := by omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt (by omega)]
            have h1 : (r₂ ((i + 1 - u.length) % c.length)).1 =
                (r₂ ((i - u.length) % c.length + 1)).1 := by rw [hmod]
            rw [h1]; exact hst
  -- Track `rD` along `u` and `c^ω`.
  have hrD1 : ∀ i ≤ u.length, rD i = (r₁ i).2 := by
    intro i
    induction i with
    | zero => intro _; rw [hr₁0]; rfl
    | succ i ih =>
      intro hi
      change dTotStep A D (rD i) (wfn i).val = (r₁ (i + 1)).2
      rw [ih (by omega)]
      simp only [wfn, show i < u.length by omega, ↓reduceDIte]
      exact (hr₁step i (by omega)).2.symm
  have hrD2 : ∀ m, rD (u.length + m) = (r₂ (m % c.length)).2 := by
    intro m
    induction m with
    | zero => simp [hrD1 u.length le_rfl, hr₁len, hr₂0]
    | succ m ih =>
      have hcur : rD (u.length + (m + 1)) =
        dTotStep A D (rD (u.length + m)) (wfn (u.length + m)).val :=
        rfl
      rw [hcur, ih]
      simp only [wfn, show ¬(u.length +
        m < u.length) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hrem := Nat.mod_lt m hcpos
      rw [← (hr₂step (m % c.length) hrem).2]
      by_cases hlast : m % c.length + 1 = c.length
      · have hmod : (m + 1) % c.length = 0 := by
          rw [Nat.add_mod]
          have : (m % c.length + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
          simpa [Nat.add_mod_mod] using this
        rw [hmod, hr₂0, ← hr₂len, hlast]
      · have hmod : (m + 1) % c.length = m % c.length + 1 := by
          have hc1 : 1 < c.length := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
  have hpair_tail : ∀ i ≥ u.length, ((ρA i).val, rD i) = r₂ ((i - u.length) % c.length) := by
    intro i hi
    have hnot : ¬(i < u.length) := by omega
    have h1 : (ρA i).val = (r₂ ((i - u.length) % c.length)).1 := by
      change (ρAfn i).val = _; simp [ρAfn, hnot]
    have h2 : rD i = (r₂ ((i - u.length) % c.length)).2 := by
      have h := hrD2 (i - u.length)
      rwa [Nat.add_sub_cancel' hi] at h
    exact Prod.ext h1 h2
  refine ⟨w, ρA, hρA_run, Filter.eventually_atTop.2 ⟨u.length, fun i hi => ?_⟩, fun v => ?_,
    fun ρD hρD i => ?_⟩
  · rw [hpair_tail i hi]; exact hr₂K _ (Nat.mod_lt _ hcpos).le
  · rw [Filter.frequently_atTop]
    constructor
    · intro hfreq
      obtain ⟨i, hi, heq⟩ := hfreq u.length
      rw [hpair_tail i hi] at heq
      rw [← heq]; exact hr₂K _ (Nat.mod_lt _ hcpos).le
    · intro hvK a
      obtain ⟨j, hj, hrj⟩ := hr₂vis v hvK
      refine ⟨u.length + a * c.length + j, by nlinarith, ?_⟩
      rw [hpair_tail (u.length + a * c.length + j) (by omega)]
      have hmod : (u.length + a * c.length + j - u.length) % c.length = j := by
        rw [show u.length + a * c.length + j - u.length = c.length * a + j by ring_nf; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hmod, hrj]
  · rw [PointedNA.isRunInf_iff] at hρD
    induction i with
    | zero =>
      exact (congrArg Fin.val hρD.1).trans (congrArg Fin.val (EncNFA.toFinAutomaton_start A hwf))
    | succ i ih =>
      have hst : ((ρD i).val, (w i).val, (ρD (i + 1)).val) ∈ D := hρD.2 i
      rw [ih] at hst
      exact (dTotStep_eq_of_mem hdet (ρD (i + 1)).isLt hst).symm

/-- **Run-to-SCC Extraction**: for any infinite run `ρA` of `A` on `w` and its totalized
deterministic counterpart `rD` in `D_tot`, the finite set `K` of product states occurring
infinitely often is a nonempty reachable strongly connected set inside `allProdV A.numStates`. -/
theorem exists_infOcc_scc_of_run {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hdet : isDetTrans D = true) (hsub : ∀ t ∈ D, t ∈ A.trans)
    (w : ωSequence (Fin A.numAlpha)) (ρA : ωSequence (Fin A.numStates))
    (hρA : (A.toFinAutomaton hwf).toPointedNA.IsRunInf w ρA) :
    let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
    ∃ K : Finset ProdV,
      K.Nonempty ∧
      (∀ v ∈ K, v ∈ allProdV A.numStates) ∧
      (∀ v ∈ K, v ∈ prodReachable A D) ∧
      (∀ᶠ i in atTop, ((ρA i).val, rD i) ∈ K) ∧
      (∀ v, v ∈ K ↔ ∃ᶠ i in atTop, ((ρA i).val, rD i) = v) ∧
      (∀ u ∈ K, ∀ v ∈ K, ∀ S : List ProdV, (∀ x ∈ K, x ∈ S) → v ∈ reachIn A D S u) ∧
      ((∀ v ∈ K, v.2 < A.numStates) →
        ∃ ρD : ωSequence (Fin A.numStates),
          (PointedNA.mk (A.toFinAutomaton hwf).start fun p a =>
            {q | (p.val, a.val, q.val) ∈ D}).IsRunInf w ρD ∧
          ∀ i, (ρD i).val = rD i) := by
  classical
  intro rD
  rw [PointedNA.isRunInf_iff] at hρA
  have hrD_le : ∀ i, rD i ≤ A.numStates := fun i => by
    cases i with
    | zero => exact hwf.start_lt.le
    | succ i => exact dTotStep_le A D _ _
  have hall_mem : ∀ i, ((ρA i).val, rD i) ∈ allProdV A.numStates := fun i =>
    mem_allProdV_iff.2 ⟨(ρA i).isLt, Nat.lt_succ_of_le (hrD_le i)⟩
  let K : Finset ProdV :=
    (allProdV A.numStates).toFinset.filter fun v => ∃ᶠ i in atTop, ((ρA i).val, rD i) = v
  have hK_iff : ∀ v, v ∈ K ↔ ∃ᶠ i in atTop, ((ρA i).val, rD i) = v := by
    intro v
    simp only [K, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    intro hfreq
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨i, _, rfl⟩ := hfreq 0
    exact hall_mem i
  have hK_ev : ∀ᶠ i in atTop, ((ρA i).val, rD i) ∈ K := by
    let bad := (allProdV A.numStates).toFinset \ K
    have hbad_fin : ∀ v ∈ bad, ∃ N, ∀ i ≥ N, ((ρA i).val, rD i) ≠ v := by
      intro v hv
      have hnotK : v ∉ K := (Finset.mem_sdiff.1 hv).2
      rw [hK_iff, Filter.not_frequently, Filter.eventually_atTop] at hnotK
      exact hnotK
    let M : ℕ := bad.sup fun v => if h : v ∈ bad then (hbad_fin v h).choose else 0
    refine Filter.eventually_atTop.2 ⟨M, fun i hi => ?_⟩
    by_contra hnotK
    have hmem_bad : ((ρA i).val, rD i) ∈ bad :=
      Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (hall_mem i), hnotK⟩
    have hle : (hbad_fin _ hmem_bad).choose ≤ M := by
      have h := Finset.le_sup (f := fun v => if h : v ∈ bad then (hbad_fin v h).choose else 0)
        hmem_bad
      simpa [hmem_bad] using h
    exact (hbad_fin _ hmem_bad).choose_spec i (le_trans hle hi) rfl
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hK_ev
  have hK_ne : K.Nonempty := ⟨_, hM M le_rfl⟩
  have hK_all : ∀ v ∈ K, v ∈ allProdV A.numStates := fun v hv =>
    List.mem_toFinset.1 (Finset.mem_filter.1 hv).1
  have hK_reach : ∀ v ∈ K, v ∈ prodReachable A D := by
    intro v hv
    rw [hK_iff, Filter.frequently_atTop] at hv
    obtain ⟨i, _, rfl⟩ := hv 0
    rw [mem_prodReachable_iff hwf]
    refine ⟨w.take i, fun t => ((ρA t).val, rD t),
      Prod.ext
        ((congrArg Fin.val hρA.1).trans (congrArg Fin.val (EncNFA.toFinAutomaton_start A hwf)))
        rfl,
      by simp, fun t ht => ?_⟩
    have hget : (w.take i)[t]'ht = w t := by simp
    rw [hget]
    exact ⟨(EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρA.2 t), rfl⟩
  have hK_scc : ∀ u ∈ K, ∀ v ∈ K, ∀ S : List ProdV, (∀ x ∈ K, x ∈ S) → v ∈ reachIn A D S u := by
    intro u hu v hv S hKS
    rw [hK_iff, Filter.frequently_atTop] at hu hv
    obtain ⟨i, hiM, hiEq⟩ := hu M
    obtain ⟨j, hj, hjEq⟩ := hv (i + 1)
    rw [mem_reachIn_iff hwf]
    refine ⟨List.ofFn (fun t : Fin (j - i) => w (i + t.val)),
      fun t => ((ρA (i + t)).val, rD (i + t)),
      by simp; omega, by simpa using hiEq,
      by simp only [List.length_ofFn, show i + (j - i) = j by omega, hjEq],
      fun t _ => hKS _ (hM (i + t) (by omega)), fun t ht => ?_⟩
    simp only [List.length_ofFn] at ht
    rw [List.getElem_ofFn]
    exact ⟨(EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρA.2 (i + t)), rfl⟩
  refine ⟨K, hK_ne, hK_all, hK_reach, hK_ev, hK_iff, hK_scc, fun hltK => ?_⟩
  -- Sink `A.numStates` is absorbing, so `rD M < A.numStates` forces `∀ i, rD i < A.numStates`.
  have hlt_all : ∀ i, rD i < A.numStates := by
    intro i
    rcases lt_or_ge (rD i) A.numStates with hlt | hge
    · exact hlt
    · exfalso
      have heq_sink : ∀ d, rD (i + d) = A.numStates := by
        intro d
        induction d with
        | zero => simp only [Nat.add_zero]; have := hrD_le i; omega
        | succ d ih =>
          change dTotStep A D (rD (i + d)) (w (i + d)).val = A.numStates
          rw [ih]
          refine dTotStep_eq_sink_of_forall_not_mem fun r _ hmem => ?_
          have := (hwf.trans_lt _ (hsub _ hmem)).1; omega
      have hm_lt : rD (max i M) < A.numStates := hltK _ (hM (max i M) (le_max_right _ _))
      have h1 := heq_sink (max i M - i)
      rw [Nat.add_sub_cancel' (le_max_left _ _)] at h1
      omega
  refine ⟨⟨fun i => ⟨rD i, hlt_all i⟩⟩, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩, fun _ => rfl⟩
  · exact (EncNFA.toFinAutomaton_start A hwf).symm
  · change (rD i, (w i).val, rD (i + 1)) ∈ D
    have hlt := hlt_all (i + 1)
    change dTotStep A D (rD i) (w i).val < A.numStates at hlt
    obtain ⟨r, hrlt, hrmem⟩ := (dTotStep_lt_iff hdet).1 hlt
    have heq : rD (i + 1) = r := dTotStep_eq_of_mem hdet hrlt hrmem
    rwa [heq]

/-! ### Part 3: Polynomial-Time Emerson–Lei Generalized Rabin–Streett Checker -/

/-- One round of the monotone greatest-fixed-point Emerson–Lei pruning operator: keep a vertex
`v ∈ M` iff `v ∈ R`, `v ∉ B`, `v` lies on a nontrivial cycle inside `M`, `v`'s SCC in `M` meets
`G`, and for every Streett pair `(E, F) ∈ stPairs`, `v ∈ F →` `v`'s SCC in `M` meets `E`. -/
private def emersonLeiKeepStep
    (p : ((((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × List ProdV) × List ProdV) ×
      List (List ProdV × List ProdV))
    (M : List ProdV) (v : ProdV) : Bool :=
  let A := p.1.1.1.1.1; let D := p.1.1.1.1.2; let R := p.1.1.1.2
  let G := p.1.1.2; let B := p.1.2; let stPairs := p.2
  decide (v ∈ R) && !decide (v ∈ B) && decide (v ∈ reachIn A D M v) &&
    (G.any fun g => inSameSCC A D M v g) &&
    (stPairs.all fun pair => !decide (v ∈ pair.2) || pair.1.any fun e => inSameSCC A D M v e)

/-- Greatest fixed point of surviving vertices under the Emerson–Lei pruning operator. -/
def emersonLeiSurvivors (A : EncNFA) (D : List (ℕ × ℕ × ℕ))
    (G B : List ProdV) (stPairs : List (List ProdV × List ProdV)) : List ProdV :=
  let U := allProdV A.numStates
  filterFixpoint emersonLeiKeepStep (((((A, D), prodReachable A D), G), B), stPairs) U U

/-- Polynomial-time emptiness test for a single Rabin pair `(G, B)` intersected with a Streett
condition `stPairs` on `A × D_tot`: returns `true` iff a witnessing reachable SCC exists. -/
def emersonLeiNonEmpty (A : EncNFA) (D : List (ℕ × ℕ × ℕ))
    (G B : List ProdV) (stPairs : List (List ProdV × List ProdV)) : Bool :=
  (emersonLeiSurvivors A D G B stPairs).any fun _ => true

theorem computableInPolyTime_emersonLeiNonEmpty :
    ComputableInPolyTime
      (fun p : ((((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × List ProdV) ×
        List (List ProdV × List ProdV)) =>
        emersonLeiNonEmpty p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        (encList encProdV)) (encList encProdV))
        (encList (encPair (encList encProdV) (encList encProdV))))
      encBool := by
  unfold emersonLeiNonEmpty emersonLeiSurvivors
  let encTr := encPair encNat (encPair encNat encNat)
  let encAD := encPair encNFA (encList encTr)
  let encL := encList encProdV
  let encSt := encList (encPair encL encL)
  let encIn := encPair (encPair (encPair encAD encL) encL) encSt
  let encP := encPair (encPair (encPair (encPair encAD encL) encL) encL) encSt
  have hAD : ComputableInPolyTime (fun p : _ => p.1.1.1) encIn encAD :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hG : ComputableInPolyTime (fun p : _ => p.1.1.2) encIn encL :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hB : ComputableInPolyTime (fun p : _ => p.1.2) encIn encL :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hSt : ComputableInPolyTime (fun p : _ => p.2) encIn encSt := .snd _ _
  have hR : ComputableInPolyTime (fun p : _ => prodReachable p.1.1.1.1 p.1.1.1.2) encIn encL :=
    computableInPolyTime_prodReachable.comp hAD
  have hParam : ComputableInPolyTime
      (fun p : _ => ((((p.1.1.1, prodReachable p.1.1.1.1 p.1.1.1.2), p.1.1.2), p.1.2), p.2))
      encIn encP := (((hAD.prod hR).prod hG).prod hB).prod hSt
  have hU : ComputableInPolyTime (fun p : _ => allProdV p.1.1.1.1.numStates) encIn encL :=
    computableInPolyTime_allProdV.comp
      (computableInPolyTime_encNFANumStates.comp ((ComputableInPolyTime.fst _ _).comp hAD))
  have hfp : ComputableInPolyTime
      (fun p : _ => filterFixpoint emersonLeiKeepStep
        ((((p.1.1.1, prodReachable p.1.1.1.1 p.1.1.1.2), p.1.1.2), p.1.2), p.2)
        (allProdV p.1.1.1.1.numStates) (allProdV p.1.1.1.1.numStates))
      encIn encL := by
    refine computableInPolyTime_filterFixpoint hParam hU hU (fun _ => List.Sublist.refl _) ?_
    unfold emersonLeiKeepStep
    let encQ := encPair (encPair encP encL) encProdV
    have hQ_P : ComputableInPolyTime (fun q : _ => q.1.1) encQ encP :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hQ_M : ComputableInPolyTime (fun q : _ => q.1.2) encQ encL :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hQ_v : ComputableInPolyTime (fun q : _ => q.2) encQ encProdV := .snd _ _
    have hQ_AD : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1) encQ encAD :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hQ_P)))
    have hQ_R : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.2) encQ encL :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hQ_P)))
    have hQ_G : ComputableInPolyTime (fun q : _ => q.1.1.1.1.2) encQ encL :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hQ_P))
    have hQ_B : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ encL :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hQ_P)
    have hQ_St : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encSt :=
      (ComputableInPolyTime.snd _ _).comp hQ_P
    have hc1 := ComputableInPolyTime.decide_mem hQ_R hQ_v
    have hc2 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hQ_B hQ_v)
    have hc3 := ComputableInPolyTime.decide_mem
      (computableInPolyTime_reachIn.comp ((hQ_AD.prod hQ_M).prod hQ_v)) hQ_v
    have hc4 : ComputableInPolyTime
        (fun q : ((((((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × List ProdV) × List ProdV) ×
            List (List ProdV × List ProdV)) × List ProdV) × ProdV =>
          q.1.1.1.1.2.any fun g => inSameSCC q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.2 q.2 g)
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hQ_G ?_
      exact computableInPolyTime_inSameSCC.comp
        ((((hQ_AD.comp (.fst _ _)).prod (hQ_M.comp (.fst _ _))).prod
          (hQ_v.comp (.fst _ _))).prod (.snd _ _))
    have hc5 : ComputableInPolyTime
        (fun q : ((((((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × List ProdV) × List ProdV) ×
            List (List ProdV × List ProdV)) × List ProdV) × ProdV =>
          q.1.1.2.all fun pair =>
            !decide (q.2 ∈ pair.2) ||
              pair.1.any fun e => inSameSCC q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.2 q.2 e)
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput hQ_St ?_
      let encQP := encPair encQ (encPair encL encL)
      have hqp_q : ComputableInPolyTime (fun z : _ => z.1) encQP encQ := .fst _ _
      have hqp_p1 : ComputableInPolyTime (fun z : _ => z.2.1) encQP encL :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      have hqp_p2 : ComputableInPolyTime (fun z : _ => z.2.2) encQP encL :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have hnotF := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem hqp_p2 (hQ_v.comp hqp_q))
      have hexE : ComputableInPolyTime
          (fun z : _ => z.2.1.any fun e =>
            inSameSCC z.1.1.1.1.1.1.1.1 z.1.1.1.1.1.1.1.2 z.1.1.2 z.1.2 e) encQP encBool := by
        refine ComputableInPolyTime.anyWithInput hqp_p1 ?_
        exact computableInPolyTime_inSameSCC.comp
          ((((hQ_AD.comp (hqp_q.comp (.fst _ _))).prod (hQ_M.comp (hqp_q.comp (.fst _ _)))).prod
            (hQ_v.comp (hqp_q.comp (.fst _ _)))).prod (.snd _ _))
      exact ComputableInPolyTime.bool_or' hnotF hexE
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).prod hc5)
  exact ComputableInPolyTime.anyWithInput hfp (.const true)

/-- **Soundness & Completeness of Emerson–Lei**: `emersonLeiNonEmpty A D G B stPairs = true` iff
there exists an infinite run `(ρA, rD)` of `A × D_tot` visiting `G` infinitely often, `B` finitely
often, and satisfying all Streett pairs in `stPairs`. -/
theorem emersonLeiNonEmpty_eq_true_iff {A : EncNFA} (hwf : A.WellFormed)
    {D : List (ℕ × ℕ × ℕ)} (hdet : isDetTrans D = true) (hsub : ∀ t ∈ D, t ∈ A.trans)
    (G B : List ProdV) (stPairs : List (List ProdV × List ProdV)) :
    emersonLeiNonEmpty A D G B stPairs = true ↔
      ∃ (w : ωSequence (Fin A.numAlpha)) (ρA : ωSequence (Fin A.numStates)),
        let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
        (A.toFinAutomaton hwf).toPointedNA.IsRunInf w ρA ∧
        (∃ᶠ i in atTop, ((ρA i).val, rD i) ∈ G) ∧
        (∀ᶠ i in atTop, ((ρA i).val, rD i) ∉ B) ∧
        (∀ pair ∈ stPairs,
          (∃ᶠ i in atTop, ((ρA i).val, rD i) ∈ pair.2) →
          (∃ᶠ i in atTop, ((ρA i).val, rD i) ∈ pair.1)) := by
  have hmono : ∀ M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) →
      emersonLeiKeepStep (((((A, D), prodReachable A D), G), B), stPairs) M₁ x = true →
      emersonLeiKeepStep (((((A, D), prodReachable A D), G), B), stPairs) M₂ x = true := by
    intro M₁ M₂ x hM h
    simp only [emersonLeiKeepStep, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true,
      inSameSCC_eq_true_iff] at h ⊢
    obtain ⟨⟨⟨⟨hxR, hxB⟩, hcyc⟩, ⟨g, hgG, h1, h2⟩⟩, hst⟩ := h
    refine ⟨⟨⟨⟨hxR, hxB⟩, reachIn_mono hwf hM hcyc⟩,
      ⟨g, hgG, reachIn_mono hwf hM h1, reachIn_mono hwf hM h2⟩⟩, fun pair hp => ?_⟩
    rcases hst pair hp with hnotF | ⟨e, he, h1, h2⟩
    · exact Or.inl hnotF
    · exact Or.inr ⟨e, he, reachIn_mono hwf hM h1, reachIn_mono hwf hM h2⟩
  have hfp := filterFixpoint_gfp_mem_iff
    (p := (((((A, D), prodReachable A D), G), B), stPairs)) (U := allProdV A.numStates) hmono
  set Sstar := emersonLeiSurvivors A D G B stPairs
  constructor
  · intro hne
    have hex : ∃ v₀, v₀ ∈ Sstar := by
      cases hS : Sstar with
      | nil => simp [emersonLeiNonEmpty, Sstar, hS] at hne
      | cons v₀ _ => exact ⟨v₀, by simp⟩
    obtain ⟨v₀, hv₀⟩ := hex
    have hv₀_spec := (hfp v₀).1 hv₀
    simp only [emersonLeiKeepStep, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true,
      inSameSCC_eq_true_iff] at hv₀_spec
    obtain ⟨_, ⟨⟨⟨hv₀R, _⟩, hv₀cyc⟩, ⟨g₀, hg₀G, hgv₀1, hgv₀2⟩⟩, _⟩ := hv₀_spec
    obtain ⟨w, ρA, hρA, hevK, hfreqK, _⟩ := exists_lasso_of_scc hwf hdet hv₀R hv₀cyc
    set K := Sstar.filter fun u => inSameSCC A D Sstar v₀ u
    let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
    refine ⟨w, ρA, hρA, ?_, ?_, ?_⟩
    · have hg₀K : g₀ ∈ K := by
        refine List.mem_filter.2 ⟨?_, inSameSCC_eq_true_iff.2 ⟨hgv₀1, hgv₀2⟩⟩
        obtain ⟨_, r, _, hr0, _, hrS, _⟩ := (mem_reachIn_iff hwf g₀ v₀).1 hgv₀1
        exact hr0 ▸ hrS 0 (Nat.zero_le _)
      have hf := (hfreqK g₀).2 hg₀K
      exact hf.mono fun i hi => hi.symm ▸ hg₀G
    · refine hevK.mono fun i hi => ?_
      have hiS : ((ρA i).val, rD i) ∈ Sstar := (List.mem_filter.1 hi).1
      have hspec := (hfp _).1 hiS
      simp only [emersonLeiKeepStep, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hspec
      exact hspec.2.1.1.1.2
    · intro pair hpair hfreqF
      -- Some `u ∈ K` must belong to `pair.2`, so its SCC in `Sstar` (= `K`) meets `pair.1`!
      have hex_u : ∃ u ∈ K, u ∈ pair.2 := by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevK
        obtain ⟨i, hiN, hiF⟩ := Filter.frequently_atTop.1 hfreqF N
        exact ⟨_, hN i hiN, hiF⟩
      obtain ⟨u, huK, huF⟩ := hex_u
      have huS : u ∈ Sstar := (List.mem_filter.1 huK).1
      have hu_scc := inSameSCC_eq_true_iff.1 (List.mem_filter.1 huK).2
      have hspec := (hfp u).1 huS
      simp only [emersonLeiKeepStep, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true,
        inSameSCC_eq_true_iff] at hspec
      rcases hspec.2.2 pair hpair with hnotF | ⟨e, heE, heu1, heu2⟩
      · exact absurd huF hnotF
      · have heK : e ∈ K := by
          refine List.mem_filter.2 ⟨?_, inSameSCC_eq_true_iff.2
            ⟨reachIn_trans hwf heu1 hu_scc.1, reachIn_trans hwf hu_scc.2 heu2⟩⟩
          obtain ⟨_, r, _, hr0, _, hrS, _⟩ := (mem_reachIn_iff hwf e u).1 heu1
          exact hr0 ▸ hrS 0 (Nat.zero_le _)
        exact ((hfreqK e).2 heK).mono fun i hi => hi.symm ▸ heE
  · rintro ⟨w, ρA, hρA, hG, hB, hSt⟩
    obtain ⟨K, ⟨v₀, hv₀K⟩, hK_all, hK_reach, hK_ev, hK_iff, hK_scc, _⟩ :=
      exists_infOcc_scc_of_run hwf hdet hsub w ρA hρA
    let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
    -- Every `x ∈ K` survives in the greatest fixed point `Sstar`!
    have hK_surv : ∀ x, x ∈ K → x ∈ Sstar := by
      refine filterFixpoint_gfp_ge (P := fun x => x ∈ K) hK_all fun M x hKM hxK => ?_
      simp only [emersonLeiKeepStep, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true,
        inSameSCC_eq_true_iff]
      have hxB : x ∉ B := by
        intro hxB
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hB
        obtain ⟨i, hiN, hiEq⟩ := Filter.frequently_atTop.1 ((hK_iff x).1 hxK) N
        exact hN i hiN (hiEq.symm ▸ hxB)
      have hexG : ∃ g ∈ K, g ∈ G := by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hK_ev
        obtain ⟨i, hiN, hiG⟩ := Filter.frequently_atTop.1 hG N
        exact ⟨_, hN i hiN, hiG⟩
      obtain ⟨g, hgK, hgG⟩ := hexG
      refine ⟨⟨⟨⟨hK_reach x hxK, hxB⟩, hK_scc x hxK x hxK M hKM⟩,
        ⟨g, hgG, hK_scc g hgK x hxK M hKM, hK_scc x hxK g hgK M hKM⟩⟩, fun pair hp => ?_⟩
      by_cases hxF : x ∈ pair.2
      · have hfreqF : ∃ᶠ i in atTop, ((ρA i).val, rD i) ∈ pair.2 :=
          ((hK_iff x).1 hxK).mono fun i hi => hi.symm ▸ hxF
        have hfreqE := hSt pair hp hfreqF
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hK_ev
        obtain ⟨i, hiN, hiE⟩ := Filter.frequently_atTop.1 hfreqE N
        exact Or.inr ⟨_, hiE, hK_scc _ (hN i hiN) x hxK M hKM, hK_scc x hxK _ (hN i hiN) M hKM⟩
      · exact Or.inl hxF
    have hv₀S : v₀ ∈ Sstar := hK_surv v₀ hv₀K
    cases hS : Sstar with
    | nil => rw [hS] at hv₀S; cases hv₀S
    | cons _ _ => simp [emersonLeiNonEmpty, Sstar, hS]

end Papers.arxiv_1811_00483

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.DominatingHardnessVar

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of `Dominating-Subdivision` (Section 4)

Formalizes the full-subdivision reduction and NP-hardness theorems of Section 4 of
`arXiv:1809.07214` under standard Lean axioms:

* `lemma_dom_np_hard` (**Lemma 5**, `main.tex:477`): `φ` is satisfiable iff
  `rectFaces (domSubdivision false φ)` has a dominating set of size `≤ n(2m + 2)`.
* `lemma_dom_all_faces` (Section 4 extension, `main.tex:495-511`): `φ` is satisfiable iff
  `boundedFaces (domSubdivision true φ)` has a dominating set of size `≤ n(2m + 2)`.
* `computableInPolyTime_domReduction`: polynomial-time computability of `domReduction allFaces`.
* `thm_dom_rect_npHard` (**Theorem 5**, `main.tex:489`) and `thm_dom_all_npHard` (Section 4
  all-faces theorem): unconditional NP-hardness of `DominatingSubdivisionRect` and
  `DominatingSubdivision` under standard Lean axioms.

## Main results

* `lemma_dom_np_hard`, `lemma_dom_all_faces`
* `computableInPolyTime_domReduction`
* `thm_dom_rect_npHard`, `thm_dom_all_npHard`
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Unified Completeness & Soundness of `domSubdivision` (Lemma 5 & All-Faces Extension) -/

private lemma dom_subdivision_iff_aux (allFaces : Bool) {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) :
    let F := if allFaces then boundedFaces (domSubdivision allFaces φ)
      else rectFaces (domSubdivision allFaces φ)
    IsSatisfiableRP3SAT φ ↔
      ∃ D : Finset (Set (ℝ × ℝ)),
        (↑D : Set (Set (ℝ × ℝ))) ⊆ F ∧ IsDominatingFaces F D ∧ D.card ≤ domTarget φ := by
  classical
  dsimp only
  let F := if allFaces then boundedFaces (domSubdivision allFaces φ)
    else rectFaces (domSubdivision allFaces φ)
  set m := φ.clauses.length with hm_def
  set n := φ.numVars with hn_def
  set L := 2 * m + 2 with hL_def
  have hm : 1 ≤ m := hval.2.1
  have hcyc_mem : ∀ i < n, ∀ u < 6 * m + 6, domCycleFace allFaces φ i u ∈ F := fun i hi u hu => by
    have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
    obtain ⟨hop, hcl, hrec⟩ := domCycleFace_mem_of_embedded hemb hu
    cases hAF : allFaces
    · subst hAF; simp only [F, Bool.false_eq_true, ↓reduceIte]; exact hrec rfl
    · subst hAF; simp only [F, ↓reduceIte]; exact ⟨_, hop, hcl⟩
  have hpkt_mem : ∀ i < n, ∀ k < L, domPocketRect allFaces m i k ∈ F := fun i hi k hk => by
    have hrec := domPocketRect_mem (allFaces := allFaces) hval hi hk
    cases hAF : allFaces
    · subst hAF; simp only [F, Bool.false_eq_true, ↓reduceIte]; exact hrec
    · subst hAF; simp only [F, ↓reduceIte]; exact hrec.1
  have hcls_mem : ∀ c ∈ φ.clauses, domClauseRect φ c ∈ F := fun c hc => by
    obtain ⟨_, hrec⟩ := domClauseRect_mem (allFaces := allFaces) hval hc
    cases hAF : allFaces
    · subst hAF; simp only [F, Bool.false_eq_true, ↓reduceIte]; exact hrec
    · subst hAF; simp only [F, ↓reduceIte]; exact hrec.1
  have hvar_face_x : ∀ i < n, ∀ f : Set (ℝ × ℝ),
      ((∃ u < 6 * m + 6, f = domCycleFace allFaces φ i u) ∨
       (∃ k < L, f = domPocketRect allFaces m i k)) →
      f.Nonempty ∧ ∀ p ∈ f, (domX0 m i : ℝ) ≤ p.1 ∧ p.1 ≤ ((domXR m i + 6 : ℤ) : ℝ) := by
    intro i _ f hf
    rcases hf with ⟨u, hu, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨(domCycleFace_adj_next (allFaces := allFaces) (i := i) hm hu
          (domTopY_ge_18 φ i) (domBotY_le_0 φ i)).mono Set.inter_subset_left,
        fun p hp => domCycleFace_x_subset hu (domTopY_ge_18 φ i) (domBotY_le_0 φ i) hp⟩
    · exact ⟨(domCycleFace_adj_pocket (allFaces := allFaces) (i := i) hm hk
          (domTopY_ge_18 φ i) (domBotY_le_0 φ i)).1.mono Set.inter_subset_right,
        fun p hp => domPocketRect_x_subset hm hk hp⟩
  have hvar_disj : ∀ i₁ < n, ∀ i₂ < n, i₁ ≠ i₂ → ∀ f₁ f₂ : Set (ℝ × ℝ),
      ((∃ u < 6 * m + 6, f₁ = domCycleFace allFaces φ i₁ u) ∨
       (∃ k < L, f₁ = domPocketRect allFaces m i₁ k)) →
      ((∃ u < 6 * m + 6, f₂ = domCycleFace allFaces φ i₂ u) ∨
       (∃ k < L, f₂ = domPocketRect allFaces m i₂ k)) →
      Disjoint f₁ f₂ := by
    intro i₁ hi₁ i₂ hi₂ hne f₁ f₂ hf₁ hf₂
    exact domVar_xBand_disjoint hne (hvar_face_x i₁ hi₁ f₁ hf₁).2 (hvar_face_x i₂ hi₂ f₂ hf₂).2
  constructor
  · -- Completeness (`→`): from a satisfying assignment `α`, select `D^i_2` if `α i`, else `D^i_1`.
    rintro ⟨α, hα⟩
    let Dvar : ℕ → Finset (Set (ℝ × ℝ)) := fun i =>
      (Finset.range L).image fun k =>
        domCycleFace allFaces φ i (if α i then 3 * k + 1 else 3 * k)
    let D : Finset (Set (ℝ × ℝ)) := (Finset.range n).biUnion Dvar
    refine ⟨D, ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hfi
      exact hcyc_mem i (Finset.mem_range.mp hi) _ (by
        have := Finset.mem_range.mp hk; split_ifs <;> omega)
    · intro f hf
      by_cases hcyc : ∃ i < n, ∃ u < 6 * m + 6, f = domCycleFace allFaces φ i u
      · obtain ⟨i, hi, u, hu, rfl⟩ := hcyc
        have hq : u / 3 < L := by omega
        cases hαi : α i
        · by_cases hm0 : u % 3 = 0
          · refine ⟨domCycleFace allFaces φ i (3 * (u / 3)),
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, by simp [hαi]⟩⟩, ?_⟩
            rw [show 3 * (u / 3) = u by omega, Set.inter_self]
            exact (domCycleFace_adj_next (allFaces := allFaces) (i := i) hm hu
              (domTopY_ge_18 φ i) (domBotY_le_0 φ i)).mono Set.inter_subset_left
          · by_cases hm1 : u % 3 = 1
            · refine ⟨domCycleFace allFaces φ i (3 * (u / 3)),
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                  Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, by simp [hαi]⟩⟩, ?_⟩
              have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := i) hm
                (u := 3 * (u / 3)) (by omega) (domTopY_ge_18 φ i) (domBotY_le_0 φ i)
              rw [Nat.mod_eq_of_lt (by omega), show 3 * (u / 3) + 1 = u by omega,
                Set.inter_comm] at hadj
              exact hadj
            · let k' := (u / 3 + 1) % L
              refine ⟨domCycleFace allFaces φ i (3 * k'),
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                  Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
                    by simp [hαi]⟩⟩, ?_⟩
              have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := i) hm hu
                (domTopY_ge_18 φ i) (domBotY_le_0 φ i)
              have hmod : (u + 1) % (6 * m + 6) = 3 * k' := by
                dsimp only [k']
                by_cases hlt : u / 3 + 1 < 2 * m + 2
                · rw [hL_def, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [hL_def, show u / 3 + 1 = 2 * m + 2 by omega, Nat.mod_self,
                    show u + 1 = 6 * m + 6 by omega, Nat.mod_self]
              rwa [hmod] at hadj
        · by_cases hm0 : u % 3 = 0
          · refine ⟨domCycleFace allFaces φ i (3 * (u / 3) + 1),
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, by simp [hαi]⟩⟩, ?_⟩
            have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := i) hm hu
              (domTopY_ge_18 φ i) (domBotY_le_0 φ i)
            rw [Nat.mod_eq_of_lt (by omega), show u + 1 = 3 * (u / 3) + 1 by omega] at hadj
            exact hadj
          · by_cases hm1 : u % 3 = 1
            · refine ⟨domCycleFace allFaces φ i (3 * (u / 3) + 1),
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                  Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, by simp [hαi]⟩⟩, ?_⟩
              rw [show 3 * (u / 3) + 1 = u by omega, Set.inter_self]
              exact (domCycleFace_adj_next (allFaces := allFaces) (i := i) hm hu
                (domTopY_ge_18 φ i) (domBotY_le_0 φ i)).mono Set.inter_subset_left
            · refine ⟨domCycleFace allFaces φ i (3 * (u / 3) + 1),
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                  Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, by simp [hαi]⟩⟩, ?_⟩
              have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := i) hm
                (u := 3 * (u / 3) + 1) (by omega) (domTopY_ge_18 φ i) (domBotY_le_0 φ i)
              rw [Nat.mod_eq_of_lt (by omega), show 3 * (u / 3) + 1 + 1 = u by omega,
                Set.inter_comm] at hadj
              exact hadj
      · by_cases hpkt : ∃ i < n, ∃ k < L, f = domPocketRect allFaces m i k
        · obtain ⟨i, hi, k, hk, rfl⟩ := hpkt
          refine ⟨domCycleFace allFaces φ i (if α i then 3 * k + 1 else 3 * k),
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
              Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩, ?_⟩
          rw [Set.inter_comm]
          cases hαi : α i <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact (domCycleFace_adj_pocket (allFaces := allFaces) (i := i) hm hk
              (domTopY_ge_18 φ i) (domBotY_le_0 φ i)).1
          · exact (domCycleFace_adj_pocket (allFaces := allFaces) (i := i) hm hk
              (domTopY_ge_18 φ i) (domBotY_le_0 φ i)).2
        · by_cases hR5 : allFaces = true ∧ ∃ i < n, f = domR5Rect m i
          · obtain ⟨hAF, i, hi, rfl⟩ := hR5
            subst hAF
            refine ⟨domCycleFace true φ i (if α i then 1 else 0),
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩, ?_⟩
            rw [Set.inter_comm]
            cases hαi : α i <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact (domCycleFace_adj_R5 (i := i) hm (domTopY_ge_18 φ i)).1
            · exact (domCycleFace_adj_R5 (i := i) hm (domTopY_ge_18 φ i)).2
          · by_cases hcls : ∃ c ∈ φ.clauses, f = domClauseRect φ c
            · obtain ⟨c, hc, rfl⟩ := hcls
              have hev := hα c hc
              have ⟨hv12, hv23, hv3n, _⟩ := hval.2.2.2.1 c hc
              simp only [RP3SATClause.eval_eq] at hev
              simp only [Bool.or_eq_true, beq_iff_eq] at hev
              have hdom_lit : ∀ (v : ℕ) (hv : v < n) (pol : Bool), α v = pol →
                  ((v = c.v1 ∧ pol = c.p1) ∨ (v = c.v2 ∧ pol = c.p2) ∨ (v = c.v3 ∧ pol = c.p3)) →
                  ∃ g ∈ D, (domClauseRect φ c ∩ g).Nonempty := by
                intro v hv pol hαv hlit
                let u := domAttachCycleIdx m c.side (portRank φ v c) pol
                have hpr : portRank φ v c < m := portRank_lt_length hval hc v
                have hu_lt : u < 6 * m + 6 := domAttachCycleIdx_lt hpr c.side pol
                have hu_mod : u % 3 = if pol then 1 else 0 := domAttachCycleIdx_mod hpr c.side pol
                refine ⟨domCycleFace allFaces φ v u, ?_,
                  domClauseRect_adj_leg allFaces hval hc hlit⟩
                apply Finset.mem_biUnion.mpr
                refine ⟨v, Finset.mem_range.mpr hv, Finset.mem_image.mpr ⟨u / 3,
                  Finset.mem_range.mpr (by omega), ?_⟩⟩
                have hequ : (if α v then 3 * (u / 3) + 1 else 3 * (u / 3)) = u := by
                  rw [hαv]; cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_mod ⊢ <;>
                    omega
                rw [hequ]
              rcases hev with (h1 | h2) | h3
              · exact hdom_lit c.v1 (by omega) c.p1 h1 (Or.inl ⟨rfl, rfl⟩)
              · exact hdom_lit c.v2 (by omega) c.p2 h2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact hdom_lit c.v3 (by omega) c.p3 h3 (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · -- Outer face: `domSubdivision_outer_dominated` touches BOTH `D^i_1` and `D^i_2`!
              push Not at hcyc hpkt hR5 hcls
              obtain ⟨i, hi, k₁, hk₁, k₂, hk₂, ht1, ht2⟩ :=
                domSubdivision_outer_dominated hval hf hcyc hpkt hR5 hcls
              cases hαi : α i
              · exact ⟨domCycleFace allFaces φ i (3 * k₁),
                  Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                    Finset.mem_image.mpr ⟨k₁, Finset.mem_range.mpr hk₁, by simp [hαi]⟩⟩, ht1⟩
              · exact ⟨domCycleFace allFaces φ i (3 * k₂ + 1),
                  Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                    Finset.mem_image.mpr ⟨k₂, Finset.mem_range.mpr hk₂, by simp [hαi]⟩⟩, ht2⟩
    · -- Cardinality `D.card ≤ n * L = domTarget φ`
      calc D.card ≤ ∑ i ∈ Finset.range n, (Dvar i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range n, L := Finset.sum_le_sum fun i _ =>
            (Finset.card_image_le).trans (by simp)
        _ = domTarget φ := by simp [domTarget_eq, n, L, m]
  · -- Soundness (`←`): from a dominating set `D` of size `≤ n(2m + 2)`, extract `α`.
    rintro ⟨D, hD_sub, hD_dom, hD_card⟩
    let B : ℕ → Fin L → Finset (Set (ℝ × ℝ)) := fun i k =>
      {domPocketRect allFaces m i k.1, domCycleFace allFaces φ i (3 * k.1),
        domCycleFace allFaces φ i (3 * k.1 + 1)}
    let Di : ℕ → Finset (Set (ℝ × ℝ)) := fun i => D.filter fun g => ∃ k : Fin L, g ∈ B i k
    have hB_in_var : ∀ i < n, ∀ k : Fin L, ∀ g ∈ B i k,
        (∃ u < 6 * m + 6, g = domCycleFace allFaces φ i u) ∨
        (∃ k' < L, g = domPocketRect allFaces m i k') := by
      intro i _ k g hg
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact Or.inr ⟨k.1, k.isLt, rfl⟩
      · exact Or.inl ⟨3 * k.1, by have := k.isLt; omega, rfl⟩
      · exact Or.inl ⟨3 * k.1 + 1, by have := k.isLt; omega, rfl⟩
    have hB_disj_same : ∀ i < n, ∀ k₁ k₂ : Fin L, k₁ ≠ k₂ → Disjoint (B i k₁) (B i k₂) := by
      intro i hi k₁ k₂ hne
      have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
      have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      have h1 := k₁.isLt; have h2 := k₂.isLt
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact domPocketRect_ne_of_ne hemb h1 h2 hne' h
      · exact domCycleFace_ne_domPocketRect hemb (by omega) h1 h.symm
      · exact domCycleFace_ne_domPocketRect hemb (by omega) h1 h.symm
      · exact domCycleFace_ne_domPocketRect hemb (by omega) h2 h
      · exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) h
      · exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) h
      · exact domCycleFace_ne_domPocketRect hemb (by omega) h2 h
      · exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) h
      · exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) h
    have hDi_disj : Set.PairwiseDisjoint (↑(Finset.range n)) Di := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi₁' := Finset.mem_range.mp hi₁; have hi₂' := Finset.mem_range.mp hi₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro g hg1 hg2
      obtain ⟨_, k₁, hgk₁⟩ := Finset.mem_filter.mp hg1
      obtain ⟨_, k₂, hgk₂⟩ := Finset.mem_filter.mp hg2
      have hdisj_geom := hvar_disj i₁ hi₁' i₂ hi₂' hne g g
        (hB_in_var i₁ hi₁' k₁ g hgk₁) (hB_in_var i₂ hi₂' k₂ g hgk₂)
      obtain ⟨p, hp⟩ := (hvar_face_x i₁ hi₁' g (hB_in_var i₁ hi₁' k₁ g hgk₁)).1
      exact Set.disjoint_left.mp hdisj_geom hp hp
    have hbucket : ∀ i < n, ∀ k : Fin L,
        domPocketRect allFaces m i k.1 ∈ Di i ∨
        domCycleFace allFaces φ i (3 * k.1) ∈ Di i ∨
        domCycleFace allFaces φ i (3 * k.1 + 1) ∈ Di i := by
      intro i hi k
      have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
      obtain ⟨g, hgD, hinter⟩ := hD_dom (domPocketRect allFaces m i k.1) (hpkt_mem i hi k.1 k.isLt)
      rcases domPocket_nbr_of_embedded hemb k.isLt (hD_sub hgD)
          (by rwa [Set.inter_comm] at hinter) with rfl | rfl | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨hgD, k, by simp [B]⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hgD, k, by simp [B]⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hgD, k, by simp [B]⟩))
    have hDi_ge : ∀ i < n, L ≤ (Di i).card := fun i hi => by
      let S : Fin L → Finset (Set (ℝ × ℝ)) := fun k => Di i ∩ B i k
      have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) S :=
        fun k₁ _ k₂ _ hne =>
        (hB_disj_same i hi k₁ k₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hS_pos : ∀ k : Fin L, 1 ≤ (S k).card := fun k =>
        Finset.card_pos.mpr (by
          rcases hbucket i hi k with h | h | h
          · exact ⟨_, Finset.mem_inter.mpr ⟨h, by simp [B]⟩⟩
          · exact ⟨_, Finset.mem_inter.mpr ⟨h, by simp [B]⟩⟩
          · exact ⟨_, Finset.mem_inter.mpr ⟨h, by simp [B]⟩⟩)
      calc L = ∑ _k : Fin L, 1 := by simp
        _ ≤ ∑ k : Fin L, (S k).card := Finset.sum_le_sum fun k _ => hS_pos k
        _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hS_disj).symm
        _ ≤ (Di i).card := Finset.card_le_card fun x hx => by
            obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxk).1
    have hU_sub : (Finset.range n).biUnion Di ⊆ D := fun g hg => by
      obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp hg; exact (Finset.mem_filter.mp hgi).1
    have hdt : domTarget φ = n * L := rfl
    have hsum_eq : ∑ i ∈ Finset.range n, L = ∑ i ∈ Finset.range n, (Di i).card := by
      have hle : ∑ i ∈ Finset.range n, L ≤ ∑ i ∈ Finset.range n, (Di i).card :=
        Finset.sum_le_sum fun i hi => hDi_ge i (Finset.mem_range.mp hi)
      have hge : ∑ i ∈ Finset.range n, (Di i).card ≤ n * L := by
        calc ∑ i ∈ Finset.range n, (Di i).card
            = ((Finset.range n).biUnion Di).card := (Finset.card_biUnion hDi_disj).symm
          _ ≤ D.card := Finset.card_le_card hU_sub
          _ ≤ n * L := hdt ▸ hD_card
      have h1 : ∑ _i ∈ Finset.range n, L = n * L := by simp
      omega
    have hDi_card : ∀ i < n, (Di i).card = L := fun i hi =>
      ((Finset.sum_eq_sum_iff_of_le fun j hj => hDi_ge j (Finset.mem_range.mp hj)).mp hsum_eq i
        (Finset.mem_range.mpr hi)).symm
    have hD_eq_U : (Finset.range n).biUnion Di = D := Finset.eq_of_subset_of_card_le hU_sub (by
      rw [Finset.card_biUnion hDi_disj, ← hsum_eq]
      have h1 : ∑ _i ∈ Finset.range n, L = n * L := by simp
      omega)
    -- Apply `dom_bucket_cycle_forcing` to every variable `i < n`!
    have hDi_forced : ∀ i < n,
        Di i = Finset.univ.image (fun k : Fin L => domCycleFace allFaces φ i (3 * k.1)) ∨
        Di i = Finset.univ.image (fun k : Fin L => domCycleFace allFaces φ i (3 * k.1 + 1)) := by
      intro i hi
      have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
      apply dom_bucket_cycle_forcing (L := L) (by omega)
        (fun k => domPocketRect allFaces m i k.1)
        (fun k => domCycleFace allFaces φ i (3 * k.1))
        (fun k => domCycleFace allFaces φ i (3 * k.1 + 1))
        (hB_disj_same i hi)
        (fun k => domCycleFace_ne_of_ne hemb (by have := k.isLt; omega)
          (by have := k.isLt; omega) (by omega))
        (hDi_card i hi).le (hbucket i hi)
      intro k
      have hk_lt : k.1 < 2 * m + 2 := k.isLt
      obtain ⟨g, hgD, hinter⟩ := hD_dom (domCycleFace allFaces φ i (3 * k.1 + 2))
        (hcyc_mem i hi (3 * k.1 + 2) (by omega))
      obtain ⟨i', hi', hgi'⟩ := Finset.mem_biUnion.mp (hD_eq_U.symm ▸ hgD)
      have hi'_lt := Finset.mem_range.mp hi'
      obtain ⟨_, k', hgk'⟩ := Finset.mem_filter.mp hgi'
      have hk'_lt : k'.1 < 2 * m + 2 := k'.isLt
      have hii : i' = i := by
        by_contra hne
        exact Set.not_disjoint_iff_nonempty_inter.mpr hinter
          (hvar_disj i hi i' hi'_lt (Ne.symm hne) _ _
            (Or.inl ⟨3 * k.1 + 2, by omega, rfl⟩)
            (hB_in_var i' hi'_lt k' g hgk'))
      subst hii
      have hbuf := domBuffer_nbr_in_buckets hemb hk_lt
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hgk'
      rcases hgk' with rfl | rfl | rfl
      · exact (Set.not_disjoint_iff_nonempty_inter.mpr hinter (hbuf.1 k'.1 hk'_lt)).elim
      · rcases hbuf.2 (3 * k'.1) (by omega) (by omega) hinter with h1 | h2
        · omega
        · right
          rw [← hm_def] at h2
          have hmod : (3 * k.1 + 3) % (6 * m + 6) = 3 * ((k.1 + 1) % L) := by
            by_cases hlt : k.1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show k.1 + 1 = L by omega, Nat.mod_self,
                show 3 * k.1 + 3 = 6 * m + 6 by omega, Nat.mod_self]
          have hkeq : k'.1 = (k.1 + 1) % L := by omega
          simpa [hkeq] using hgi'
      · rcases hbuf.2 (3 * k'.1 + 1) (by omega) (by omega) hinter with h1 | h2
        · left; have hkeq : k'.1 = k.1 := by omega
          simpa [hkeq] using hgi'
        · rw [← hm_def] at h2
          have hdiv3 : (3 * k.1 + 3) % (6 * m + 6) % 3 = 0 := by
            have := Nat.mod_mod_of_dvd (3 * k.1 + 3) (show 3 ∣ 6 * m + 6 from ⟨2 * m + 2, by omega⟩)
            omega
          omega
    -- Define truth assignment `α i := decide (domCycleFace allFaces φ i 1 ∈ Di i)`
    let α : ℕ → Bool := fun i => decide (domCycleFace allFaces φ i 1 ∈ Di i)
    refine ⟨α, fun c hc => ?_⟩
    obtain ⟨g, hgD, hinter⟩ := hD_dom (domClauseRect φ c) (hcls_mem c hc)
    obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp (hD_eq_U.symm ▸ hgD)
    have hi_lt := Finset.mem_range.mp hi
    obtain ⟨_, k, hgk⟩ := Finset.mem_filter.mp hgi
    have hhemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi_lt
    have hcn := domClauseRect_nbr_in_buckets (allFaces := allFaces) hval hc hi_lt
    have hgu : ∃ u < 6 * m + 6, g = domCycleFace allFaces φ i u ∧
        u % 3 = if α i then 1 else 0 := by
      rcases hDi_forced i hi_lt with h1 | h2
      · have h1not : domCycleFace allFaces φ i 1 ∉ Di i := by
          rw [h1]; intro hm1
          obtain ⟨k', _, heq⟩ := Finset.mem_image.mp hm1
          exact domCycleFace_ne_of_ne hhemb (by have := k'.isLt; omega) (by omega) (by omega) heq
        have hαf : α i = false := decide_eq_false h1not
        rw [h1] at hgi; obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hgi
        exact ⟨3 * k'.1, by have := k'.isLt; omega, rfl, by simp [hαf]⟩
      · have h1in : domCycleFace allFaces φ i 1 ∈ Di i := by
          rw [h2]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        have hαt : α i = true := decide_eq_true h1in
        rw [h2] at hgi; obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hgi
        exact ⟨3 * k'.1 + 1, by have := k'.isLt; omega, rfl, by simp [hαt]⟩
    obtain ⟨u, hu_lt, rfl, hu_mod⟩ := hgu
    simp only [RP3SATClause.eval_eq]
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hcn.2 u hu_lt hinter with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hpm := domAttachCycleIdx_mod (portRank_lt_length hval hc c.v1) c.side c.p1
      rw [hpm] at hu_mod
      left; left
      cases h1 : α c.v1 <;> cases h2 : c.p1 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hu_mod ⊢ <;> omega
    · have hpm := domAttachCycleIdx_mod (portRank_lt_length hval hc c.v2) c.side c.p2
      rw [hpm] at hu_mod
      left; right
      cases h1 : α c.v2 <;> cases h2 : c.p2 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hu_mod ⊢ <;> omega
    · have hpm := domAttachCycleIdx_mod (portRank_lt_length hval hc c.v3) c.side c.p3
      rw [hpm] at hu_mod
      right
      cases h1 : α c.v3 <;> cases h2 : c.p3 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hu_mod ⊢ <;> omega

/-- **Lemma 5** (Section 4, `main.tex:477`): a valid `RP3SAT` instance `φ` is satisfiable if and
only if `rectFaces (domSubdivision false φ)` admits a dominating set of size at most `n(2m + 2)`.
-/
theorem lemma_dom_np_hard {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsSatisfiableRP3SAT φ ↔
      ∃ D : Finset (Set (ℝ × ℝ)),
        (↑D : Set (Set (ℝ × ℝ))) ⊆ rectFaces (domSubdivision false φ) ∧
        IsDominatingFaces (rectFaces (domSubdivision false φ)) D ∧
        D.card ≤ domTarget φ := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using dom_subdivision_iff_aux false hval

/-- **Section 4 All-Rectilinear-Faces Extension** (`main.tex:495-511`): a valid `RP3SAT` instance
`φ` is satisfiable if and only if `boundedFaces (domSubdivision true φ)` admits a dominating set of
size at most `n(2m + 2)`. -/
theorem lemma_dom_all_faces {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsSatisfiableRP3SAT φ ↔
      ∃ D : Finset (Set (ℝ × ℝ)),
        (↑D : Set (Set (ℝ × ℝ))) ⊆ boundedFaces (domSubdivision true φ) ∧
        IsDominatingFaces (boundedFaces (domSubdivision true φ)) D ∧
        D.card ≤ domTarget φ := by
  simpa only [↓reduceIte] using dom_subdivision_iff_aux true hval

/-! ### 2. Polynomial-Time Computability of `domReduction` and Theorem 5 -/

private lemma computableInPolyTime_domClausePol :
    ComputableInPolyTime (fun p : RP3SATClause × ℕ => domClausePol p.1 p.2)
      (encPair encRP3SATClause encUnary) encBool := by
  let E := encPair encRP3SATClause encUnary
  have hc : ComputableInPolyTime (fun p : RP3SATClause × ℕ => p.1) E encRP3SATClause :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : RP3SATClause × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have h1 := (computableInPolyTime_rp3Clause_v1.comp hc).decide_eq' hi
  have h2 := (computableInPolyTime_rp3Clause_v2.comp hc).decide_eq' hi
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite h1 (computableInPolyTime_rp3Clause_p1.comp hc)
      (ComputableInPolyTime.ite h2 (computableInPolyTime_rp3Clause_p2.comp hc)
        (computableInPolyTime_rp3Clause_p3.comp hc)))
    fun p => by simp only [domClausePol_eq, Function.comp_apply, beq_iff_eq, decide_eq_true_eq]

private lemma computableInPolyTime_domFaceIdx (side : Bool) :
    ComputableInPolyTime (fun p : ℕ × Bool => domFaceIdx side p.1 p.2)
      (encPair encUnary encBool) encUnary := by
  let E := encPair encUnary encBool
  have hp : ComputableInPolyTime (fun p : ℕ × Bool => p.1) E encUnary :=
    ComputableInPolyTime.fst _ _
  have hpol : ComputableInPolyTime (fun p : ℕ × Bool => p.2) E encBool :=
    ComputableInPolyTime.snd _ _
  have h3p := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hp
  cases side
  · exact polyTime_of_fun_eq
      (ComputableInPolyTime.ite hpol
        (ComputableInPolyTime.unary_add' h3p (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.unary_add' h3p (ComputableInPolyTime.const 3)))
      fun _ => by simp only [domFaceIdx_eq, Bool.false_eq_true, ↓reduceIte]
  · exact polyTime_of_fun_eq
      (ComputableInPolyTime.ite hpol
        (ComputableInPolyTime.unary_add' h3p (ComputableInPolyTime.const 1)) h3p)
      fun _ => by simp only [domFaceIdx_eq, ↓reduceIte]

private lemma computableInPolyTime_domLegHeight (side : Bool) :
    ComputableInPolyTime
      (fun p : (RP3SATInstance × ℕ) × ℕ => domLegHeight p.1.1 side p.1.2 p.2)
      (encPair (encPair encRP3SAT encUnary) encUnary) encUnary := by
  let E := encPair (encPair encRP3SAT encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.1) E encRP3SAT :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : (RP3SATInstance × ℕ) × ℕ =>
        p.1.1.clauses.filter fun c =>
          (c.side == side) && clauseTouches c p.1.2 &&
          (domFaceIdx side (portRank p.1.1 p.1.2 c) (domClausePol c p.1.2) == p.2))
      E (encList encRP3SATClause) := by
    apply ComputableInPolyTime.filterWithInput (computableInPolyTime_rp3_clauses.comp hφ)
    let E2 := encPair E encRP3SATClause
    have hp : ComputableInPolyTime (fun q : ((RP3SATInstance × ℕ) × ℕ) × RP3SATClause => q.1)
        E2 E := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun q : ((RP3SATInstance × ℕ) × ℕ) × RP3SATClause => q.2)
        E2 encRP3SATClause := ComputableInPolyTime.snd _ _
    have hφ2 := hφ.comp hp
    have hi2 : ComputableInPolyTime (fun q : ((RP3SATInstance × ℕ) × ℕ) × RP3SATClause => q.1.1.2)
        E2 encUnary := ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp hp
    have hj2 : ComputableInPolyTime (fun q : ((RP3SATInstance × ℕ) × ℕ) × RP3SATClause => q.1.2)
        E2 encUnary := (ComputableInPolyTime.snd _ _).comp hp
    have hside := (computableInPolyTime_rp3Clause_side.comp hc).decide_eq'
      (ComputableInPolyTime.const side)
    have htch : ComputableInPolyTime
        (fun q : ((RP3SATInstance × ℕ) × ℕ) × RP3SATClause => clauseTouches q.2 q.1.1.2)
        E2 encBool :=
      polyTime_of_fun_eq
        (((computableInPolyTime_rp3Clause_v1.comp hc).decide_eq' hi2).bool_or'
          (((computableInPolyTime_rp3Clause_v2.comp hc).decide_eq' hi2).bool_or'
            ((computableInPolyTime_rp3Clause_v3.comp hc).decide_eq' hi2)))
        fun _ => by
          simp only [clauseTouches_eq, Function.comp_apply, Bool.or_assoc]
    have hpr := computableInPolyTime_portRank.comp ((hφ2.prod hi2).prod hc)
    have hpol := computableInPolyTime_domClausePol.comp (hc.prod hi2)
    have hfidx := (computableInPolyTime_domFaceIdx side).comp (hpr.prod hpol)
    have hjeq := hfidx.decide_eq' hj2
    exact polyTime_of_fun_eq ((hside.bool_and' htch).bool_and' hjeq) fun _ => by
      simp only [Function.comp_apply]
      exact Bool.eq_iff_iff.mpr (by simp)
  have hflat : ComputableInPolyTime
      (fun p : (RP3SATInstance × ℕ) × ℕ =>
        (p.1.1.clauses.filter fun c =>
          (c.side == side) && clauseTouches c p.1.2 &&
          (domFaceIdx side (portRank p.1.1 p.1.2 c) (domClausePol c p.1.2) == p.2)).flatMap
          fun c => List.range c.height)
      E (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hfilt
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_rp3Clause_height.comp (ComputableInPolyTime.snd E encRP3SATClause)))
  exact polyTime_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hflat)
    fun _ => by simp only [domLegHeight_eq, Function.comp_apply]

private lemma computableInPolyTime_domVarSegs (allFaces : Bool) :
    ComputableInPolyTime (fun p : RP3SATInstance × ℕ => domVarSegs allFaces p.1 p.2)
      (encPair encRP3SAT encUnary) (encList encSegmentInput) := by
  let E := encPair encRP3SAT encUnary
  have hφ : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => p.1) E encRP3SAT :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hm := (ComputableInPolyTime.length_list encRP3SATClause).comp
    (computableInPolyTime_rp3_clauses.comp hφ)
  have hmz := ComputableInPolyTime.intBin_natCast_unary.comp hm
  have hiz := ComputableInPolyTime.intBin_natCast_unary.comp hi
  have hx0 : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => domX0 p.1.clauses.length p.2)
      E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_mul' hiz
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 18) hmz)
          (ComputableInPolyTime.const 30)))
      fun _ => by simp only [domX0_eq, domStride_eq, Function.comp_apply]
  have hxL : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => domXL p.1.clauses.length p.2)
      E encIntBin :=
    polyTime_of_fun_eq (ComputableInPolyTime.intBin_add' hx0 (ComputableInPolyTime.const 6))
      fun _ => by simp only [domXL_eq]
  have hxR : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => domXR p.1.clauses.length p.2)
      E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_add' hxL
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
          (ComputableInPolyTime.intBin_add'
            (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 3) hmz)
            (ComputableInPolyTime.const 1))))
      fun _ => by simp only [domXR_eq, Function.comp_apply]
  have hxR6 := ComputableInPolyTime.intBin_add' hxR (ComputableInPolyTime.const 6)
  have c0 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (0 : ℤ)
  have c6 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (6 : ℤ)
  have c9 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (9 : ℤ)
  have c12 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (12 : ℤ)
  have c18 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (18 : ℤ)
  let app := ComputableInPolyTime.listAppend encSegmentInput
  -- 1. Frame
  have hframe : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      let x0 := domX0 p.1.clauses.length p.2; let xL := domXL p.1.clauses.length p.2
      let xR := domXR p.1.clauses.length p.2
      [vSeg x0 0 18, vSeg (xR + 6) 0 18,
       hSeg x0 xL 0, hSeg x0 xL 9, hSeg x0 xL 18,
       hSeg xR (xR + 6) 0, hSeg xR (xR + 6) 9, hSeg xR (xR + 6) 18,
       hSeg xL xR 6, hSeg xL xR 12, vSeg xL 6 12, vSeg xR 6 12])
      E (encList encSegmentInput) :=
    polyTime_of_fun_eq
      ((computableInPolyTime_vSeg hx0 c0 c18).cons'
        ((computableInPolyTime_vSeg hxR6 c0 c18).cons'
        ((computableInPolyTime_hSeg hx0 hxL c0).cons'
        ((computableInPolyTime_hSeg hx0 hxL c9).cons'
        ((computableInPolyTime_hSeg hx0 hxL c18).cons'
        ((computableInPolyTime_hSeg hxR hxR6 c0).cons'
        ((computableInPolyTime_hSeg hxR hxR6 c9).cons'
        ((computableInPolyTime_hSeg hxR hxR6 c18).cons'
        ((computableInPolyTime_hSeg hxL hxR c6).cons'
        ((computableInPolyTime_hSeg hxL hxR c12).cons'
        ((computableInPolyTime_vSeg hxL c6 c12).cons'
        ((computableInPolyTime_vSeg hxR c6 c12).cons'
          (ComputableInPolyTime.const [])))))))))))))
      fun _ => rfl
  -- 2. Top caps
  have h3m1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hm)
    (ComputableInPolyTime.const 1)
  have htopCaps : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      (List.range (3 * p.1.clauses.length + 1)).flatMap fun j : ℕ =>
        let xa := domXL p.1.clauses.length p.2 + 6 * (j : ℤ)
        let h := domTopY p.1 p.2 j
        hSeg xa (xa + 6) h :: if 18 < h then [vSeg xa 18 h, vSeg (xa + 6) 18 h] else [])
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h3m1)
    let E2 := encPair E encUnary
    have hp := ComputableInPolyTime.fst E encUnary
    have hj := ComputableInPolyTime.snd E encUnary
    have hxa := ComputableInPolyTime.intBin_add' (hxL.comp hp)
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.intBin_natCast_unary.comp hj))
    have hxa6 := ComputableInPolyTime.intBin_add' hxa (ComputableInPolyTime.const 6)
    have hleg := computableInPolyTime_domLegHeight true
    have hh : ComputableInPolyTime (fun q : (RP3SATInstance × ℕ) × ℕ => domTopY q.1.1 q.1.2 q.2)
        E2 encIntBin :=
      polyTime_of_fun_eq
        (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const 18)
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
            (ComputableInPolyTime.intBin_natCast_unary.comp hleg)))
        fun _ => by simp only [domTopY_eq, Function.comp_apply]
    have hcond := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hleg
    have htail := ComputableInPolyTime.ite hcond
      ((computableInPolyTime_vSeg hxa (ComputableInPolyTime.const 18) hh).cons'
        ((computableInPolyTime_vSeg hxa6 (ComputableInPolyTime.const 18) hh).cons'
          (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const [])
    exact polyTime_of_fun_eq ((computableInPolyTime_hSeg hxa hxa6 hh).cons' htail) fun q => by
      dsimp only [Function.comp_apply]; congr 1
      simp only [domTopY_eq]
      have hiff : (18 < 18 + 6 * (domLegHeight q.1.1 true q.1.2 q.2 : ℤ)) ↔
          (decide (0 < domLegHeight q.1.1 true q.1.2 q.2) = true) := by
        simp only [decide_eq_true_eq]; omega
      simp only [hiff]
  -- 3. Bottom caps
  have hbotCaps : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      (List.range (3 * p.1.clauses.length + 1)).flatMap fun j : ℕ =>
        let xa := domXL p.1.clauses.length p.2 + 6 * (j : ℤ)
        let d := domBotY p.1 p.2 j
        hSeg xa (xa + 6) d :: if d < 0 then [vSeg xa d 0, vSeg (xa + 6) d 0] else [])
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h3m1)
    let E2 := encPair E encUnary
    have hp := ComputableInPolyTime.fst E encUnary
    have hj := ComputableInPolyTime.snd E encUnary
    have hxa := ComputableInPolyTime.intBin_add' (hxL.comp hp)
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.intBin_natCast_unary.comp hj))
    have hxa6 := ComputableInPolyTime.intBin_add' hxa (ComputableInPolyTime.const 6)
    have hleg := computableInPolyTime_domLegHeight false
    have hd : ComputableInPolyTime (fun q : (RP3SATInstance × ℕ) × ℕ => domBotY q.1.1 q.1.2 q.2)
        E2 encIntBin :=
      polyTime_of_fun_eq
        (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
            (ComputableInPolyTime.intBin_natCast_unary.comp hleg)))
        fun _ => by simp only [domBotY_eq, Function.comp_apply, zero_sub]
    have hcond := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hleg
    have htail := ComputableInPolyTime.ite hcond
      ((computableInPolyTime_vSeg hxa hd (ComputableInPolyTime.const 0)).cons'
        ((computableInPolyTime_vSeg hxa6 hd (ComputableInPolyTime.const 0)).cons'
          (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const [])
    exact polyTime_of_fun_eq ((computableInPolyTime_hSeg hxa hxa6 hd).cons' htail) fun q => by
      dsimp only [Function.comp_apply]; congr 1
      simp only [domBotY_eq]
      have hiff : (-(6 * (domLegHeight q.1.1 false q.1.2 q.2 : ℤ)) < 0) ↔
          (decide (0 < domLegHeight q.1.1 false q.1.2 q.2) = true) := by
        simp only [decide_eq_true_eq]; omega
      simp only [hiff]
  -- 4. Middle walls
  have hwallsMid : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      (List.range p.1.clauses.length).flatMap fun q : ℕ =>
        let xA := domXL p.1.clauses.length p.2 + 18 * (q : ℤ)
        let xB := xA + 6; let xC := xA + 12
        let wA := if allFaces then [vSeg xA 12 18, vSeg xA 0 2, vSeg xA 4 6]
                  else [vSeg xA 12 18, vSeg xA 0 6]
        let wB := if allFaces then [vSeg xB 12 14, vSeg xB 16 18, vSeg xB 0 6]
                  else [vSeg xB 12 18, vSeg xB 0 6]
        wA ++ wB ++ [vSeg xC 12 18, vSeg xC 0 6])
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm)
    let E2 := encPair E encUnary
    have hxA := ComputableInPolyTime.intBin_add' (hxL.comp (ComputableInPolyTime.fst E encUnary))
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 18)
        (ComputableInPolyTime.intBin_natCast_unary.comp (ComputableInPolyTime.snd E encUnary)))
    have hxB := ComputableInPolyTime.intBin_add' hxA (ComputableInPolyTime.const 6)
    have hxC := ComputableInPolyTime.intBin_add' hxA (ComputableInPolyTime.const 12)
    let vS := fun {fx : (RP3SATInstance × ℕ) × ℕ → ℤ} (hfx : ComputableInPolyTime fx E2 encIntBin)
        (a b : ℤ) => computableInPolyTime_vSeg hfx (ComputableInPolyTime.const a)
          (ComputableInPolyTime.const b)
    cases allFaces
    · exact polyTime_of_fun_eq
        ((vS hxA 12 18).cons' ((vS hxA 0 6).cons' ((vS hxB 12 18).cons' ((vS hxB 0 6).cons'
          ((vS hxC 12 18).cons' ((vS hxC 0 6).cons' (ComputableInPolyTime.const [])))))))
        fun _ => rfl
    · exact polyTime_of_fun_eq
        ((vS hxA 12 18).cons' ((vS hxA 0 2).cons' ((vS hxA 4 6).cons' ((vS hxB 12 14).cons'
          ((vS hxB 16 18).cons' ((vS hxB 0 6).cons' ((vS hxC 12 18).cons'
            ((vS hxC 0 6).cons' (ComputableInPolyTime.const [])))))))))
        fun _ => rfl
  -- 5. End walls
  have hwallsEnd : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      let xA := domXL p.1.clauses.length p.2 + 18 * (p.1.clauses.length : ℤ)
      let xR := domXR p.1.clauses.length p.2
      let wA := if allFaces then [vSeg xA 12 18, vSeg xA 0 2, vSeg xA 4 6]
                else [vSeg xA 12 18, vSeg xA 0 6]
      let wR := if allFaces then [vSeg xR 12 14, vSeg xR 16 18, vSeg xR 0 6]
                else [vSeg xR 12 18, vSeg xR 0 6]
      wA ++ wR) E (encList encSegmentInput) := by
    have hxA := ComputableInPolyTime.intBin_add' hxL
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 18) hmz)
    let vS := fun {fx : RP3SATInstance × ℕ → ℤ} (hfx : ComputableInPolyTime fx E encIntBin)
        (a b : ℤ) => computableInPolyTime_vSeg hfx (ComputableInPolyTime.const a)
          (ComputableInPolyTime.const b)
    cases allFaces
    · exact polyTime_of_fun_eq
        ((vS hxA 12 18).cons' ((vS hxA 0 6).cons' ((vS hxR 12 18).cons'
          ((vS hxR 0 6).cons' (ComputableInPolyTime.const [])))))
        fun _ => rfl
    · exact polyTime_of_fun_eq
        ((vS hxA 12 18).cons' ((vS hxA 0 2).cons' ((vS hxA 4 6).cons' ((vS hxR 12 14).cons'
          ((vS hxR 16 18).cons' ((vS hxR 0 6).cons' (ComputableInPolyTime.const [])))))))
        fun _ => rfl
  -- 6. Pockets
  have hm1 := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have hpockets : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      (List.range (p.1.clauses.length + 1)).flatMap fun q : ℕ =>
        let xL := domXL p.1.clauses.length p.2
        let xR := domXR p.1.clauses.length p.2
        let xA := xL + 18 * (q : ℤ)
        if allFaces then
          rectSegs (xA + 5) (xA + 7) 14 16 ++ rectSegs (xA - 1) (xA + 1) 2 4
        else
          rectSegs (xA + 5) (if q < p.1.clauses.length then xA + 7 else xR) 10 12 ++
          rectSegs (if 0 < q then xA - 1 else xL) (xA + 1) 6 8)
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm1)
    let E2 := encPair E encUnary
    have hp := ComputableInPolyTime.fst E encUnary
    have hq := ComputableInPolyTime.snd E encUnary
    have hxL2 := hxL.comp hp
    have hxR2 := hxR.comp hp
    have hxA := ComputableInPolyTime.intBin_add' hxL2
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 18)
        (ComputableInPolyTime.intBin_natCast_unary.comp hq))
    have hxA5 := ComputableInPolyTime.intBin_add' hxA (ComputableInPolyTime.const 5)
    have hxA7 := ComputableInPolyTime.intBin_add' hxA (ComputableInPolyTime.const 7)
    have hxAm1 := ComputableInPolyTime.intBin_sub' hxA (ComputableInPolyTime.const 1)
    have hxAp1 := ComputableInPolyTime.intBin_add' hxA (ComputableInPolyTime.const 1)
    cases allFaces
    · have htopR := computableInPolyTime_rectSegs hxA5
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hq (hm.comp hp)) hxA7 hxR2)
        (ComputableInPolyTime.const 10) (ComputableInPolyTime.const 12)
      have hbotR := computableInPolyTime_rectSegs
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hq)
          hxAm1 hxL2)
        hxAp1 (ComputableInPolyTime.const 6) (ComputableInPolyTime.const 8)
      exact polyTime_of_fun_eq (app.comp (htopR.prod hbotR))
        fun _ => by
          simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, decide_eq_true_eq]
    · have htopR := computableInPolyTime_rectSegs hxA5 hxA7
        (ComputableInPolyTime.const 14) (ComputableInPolyTime.const 16)
      have hbotR := computableInPolyTime_rectSegs hxAm1 hxAp1
        (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 4)
      exact polyTime_of_fun_eq (app.comp (htopR.prod hbotR))
        fun _ => by simp only [↓reduceIte, Function.comp_apply]
  exact polyTime_of_fun_eq
    (app.comp ((app.comp ((app.comp ((app.comp ((app.comp
      (hframe.prod htopCaps)).prod hbotCaps)).prod hwallsMid)).prod hwallsEnd)).prod hpockets))
    fun _ => by simp only [domVarSegs_eq, domVarSegsFrom_eq, Function.comp_apply]

private lemma computableInPolyTime_domClauseSegs :
    ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => domClauseSegs p.1 p.2)
      (encPair encRP3SAT encRP3SATClause) (encList encSegmentInput) := by
  let E := encPair encRP3SAT encRP3SATClause
  have hφ : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => p.1) E encRP3SAT :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => p.2) E encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  have hm := (ComputableInPolyTime.length_list encRP3SATClause).comp
    (computableInPolyTime_rp3_clauses.comp hφ)
  have hmz := ComputableInPolyTime.intBin_natCast_unary.comp hm
  have hstr := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 18) hmz)
    (ComputableInPolyTime.const 30)
  have hside := computableInPolyTime_rp3Clause_side.comp hc
  have hlegX : ∀ (fv : RP3SATClause → ℕ), ComputableInPolyTime fv encRP3SATClause encUnary →
      ∀ (fp : RP3SATClause → Bool), ComputableInPolyTime fp encRP3SATClause encBool →
      ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause =>
        domXL p.1.clauses.length (fv p.2) +
          6 * (domFaceIdx p.2.side (portRank p.1 (fv p.2) p.2) (fp p.2) : ℤ)) E encIntBin :=
    fun fv hfv fp hfp => by
      have hv := hfv.comp hc; have hp := hfp.comp hc
      have hpr := computableInPolyTime_portRank.comp ((hφ.prod hv).prod hc)
      have hidx := ComputableInPolyTime.ite hside
        ((computableInPolyTime_domFaceIdx true).comp (hpr.prod hp))
        ((computableInPolyTime_domFaceIdx false).comp (hpr.prod hp))
      exact polyTime_of_fun_eq
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_add'
            (ComputableInPolyTime.intBin_mul'
              (ComputableInPolyTime.intBin_natCast_unary.comp hv) hstr)
            (ComputableInPolyTime.const 6))
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
            (ComputableInPolyTime.intBin_natCast_unary.comp hidx)))
        fun p => by
          cases hcs : p.2.side <;>
            simp only [domXL_eq, domX0_eq, domStride_eq, hcs, Bool.false_eq_true, ↓reduceIte,
              Function.comp_apply]
  have hx1 := hlegX _ computableInPolyTime_rp3Clause_v1 _ computableInPolyTime_rp3Clause_p1
  have hx3 := ComputableInPolyTime.intBin_add'
    (hlegX _ computableInPolyTime_rp3Clause_v3 _ computableInPolyTime_rp3Clause_p3)
    (ComputableInPolyTime.const 6)
  have h6h := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 6)
    (ComputableInPolyTime.intBin_natCast_unary.comp (computableInPolyTime_rp3Clause_height.comp hc))
  have hm6h := ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const 0) h6h
  have htop := computableInPolyTime_rectSegs hx1 hx3
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const 18) h6h)
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const 21) h6h)
  have hbot := computableInPolyTime_rectSegs hx1 hx3
    (ComputableInPolyTime.intBin_sub' hm6h (ComputableInPolyTime.const 3)) hm6h
  exact polyTime_of_fun_eq (ComputableInPolyTime.ite hside htop hbot) fun p => by
    cases hcs : p.2.side <;>
      simp only [domClauseSegs_eq, hcs, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        zero_sub]

/-- `domReduction allFaces` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_domReduction (allFaces : Bool) :
    ComputableInPolyTime (domReduction allFaces) encRP3SAT encSubdivisionTarget := by
  have hm := (ComputableInPolyTime.length_list encRP3SATClause).comp
    computableInPolyTime_rp3_clauses
  have hvars : ComputableInPolyTime
      (fun φ : RP3SATInstance => (List.range φ.numVars).flatMap (domVarSegs allFaces φ))
      encRP3SAT (encList encSegmentInput) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_rp3_numVars)
      (computableInPolyTime_domVarSegs allFaces)
  have hcls : ComputableInPolyTime
      (fun φ : RP3SATInstance => φ.clauses.flatMap (domClauseSegs φ))
      encRP3SAT (encList encSegmentInput) :=
    ComputableInPolyTime.flatMapWithInput computableInPolyTime_rp3_clauses
      computableInPolyTime_domClauseSegs
  have hsegs : ComputableInPolyTime (domSubdivision allFaces) encRP3SAT encSubdivision :=
    computableInPolyTime_subdivision_of_list
      (polyTime_of_fun_eq
        ((ComputableInPolyTime.listAppend encSegmentInput).comp (hvars.prod hcls))
        fun _ => by simp only [domSubdivision_eq, Function.comp_apply])
  have hk : ComputableInPolyTime domTarget encRP3SAT encUnary :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.unary_mul' computableInPolyTime_rp3_numVars
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)
          (ComputableInPolyTime.const 2)))
      fun _ => by simp only [domTarget_eq, Function.comp_apply]
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite computableInPolyTime_isValidRP3SATBool
      (computableInPolyTime_mkSubdivisionTarget hsegs hk)
      (ComputableInPolyTime.const ⟨unitSquareSegs, 0⟩))
    fun _ => by simp only [domReduction_eq]

/-- **Theorem 5** (Section 4, `main.tex:489`): `Dominating-Subdivision` for rectangular bounded
faces (`DominatingSubdivisionRect`) is unconditionally NP-hard under standard Lean axioms. -/
theorem thm_dom_rect_npHard : NPHard encSubdivisionTarget DominatingSubdivisionRect := by
  apply RP3SAT_npHard.trans
  refine ⟨domReduction false, computableInPolyTime_domReduction false, fun φ => ?_⟩
  simp only [mem_RP3SAT_iff, mem_dominatingSubdivisionRect_iff, domReduction_eq]
  cases hv : isValidRP3SATBool φ
  · have hnot : ¬IsValidRP3SAT φ := fun h => by
      have := (isValidRP3SATBool_eq_true_iff φ).mpr h; rw [hv] at this; simp at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨hval, _⟩ => (hnot hval).elim, fun ⟨_, D, _, hdom, hcard⟩ => ?_⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨g, hgD, _⟩ := hdom _ unitSquare_mem_rectFaces
    simp [hD0] at hgD
  · have hval : IsValidRP3SAT φ := (isValidRP3SATBool_eq_true_iff φ).mp hv
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨domSubdivision_valid false hval, (lemma_dom_np_hard hval).mp hsat⟩,
      fun ⟨_, hex⟩ => ⟨hval, (lemma_dom_np_hard hval).mpr hex⟩⟩

/-- **Section 4 All-Rectilinear-Faces Theorem** (`main.tex:495-511`): `Dominating-Subdivision` for
all bounded rectilinear faces (`DominatingSubdivision`) is unconditionally NP-hard under standard
Lean axioms. -/
theorem thm_dom_all_npHard : NPHard encSubdivisionTarget DominatingSubdivision := by
  apply RP3SAT_npHard.trans
  refine ⟨domReduction true, computableInPolyTime_domReduction true, fun φ => ?_⟩
  simp only [mem_RP3SAT_iff, mem_dominatingSubdivision_iff, domReduction_eq]
  cases hv : isValidRP3SATBool φ
  · have hnot : ¬IsValidRP3SAT φ := fun h => by
      have := (isValidRP3SATBool_eq_true_iff φ).mpr h; rw [hv] at this; simp at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨hval, _⟩ => (hnot hval).elim, fun ⟨_, D, _, hdom, hcard⟩ => ?_⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨g, hgD, _⟩ := hdom _ unitSquare_mem_rectFaces.1
    simp [hD0] at hgD
  · have hval : IsValidRP3SAT φ := (isValidRP3SATBool_eq_true_iff φ).mp hv
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨domSubdivision_valid true hval, (lemma_dom_all_faces hval).mp hsat⟩,
      fun ⟨_, hex⟩ => ⟨hval, (lemma_dom_all_faces hval).mpr hex⟩⟩

end Papers.arxiv_1809_07214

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

public import Papers.arxiv_1809_07214.DominatingHardnessOuter

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Variable Gadget Optimality & Bucket-Cycle Forcing for `Dominating-Subdivision` (Section 4)

Establishes the abstract bucket-cycle forcing lemma (`dom_bucket_cycle_forcing`), the complete
face classification of the standalone variable gadget (`domStandalone_face_mem`), **Lemma 4**
(`lemma_dom_var_gadget`, `main.tex:434`), and **Modified Lemma 4** (`lemma_dom_mod_var_gadget`,
`main.tex:511`) of `arXiv:1809.07214`.

## Main definitions

* `domStandaloneD1`, `domStandaloneD2`

## Main results

* `dom_bucket_cycle_forcing`
* `domStandalone_face_mem`
* `lemma_dom_var_gadget`, `lemma_dom_mod_var_gadget`
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Abstract Bucket-Cycle Forcing Lemma -/

/-- Combinatorial forcing for a cycle of `L ≥ 1` disjoint 3-element buckets `{p k, a k, b k}`
linked by buffer constraints `b k ∈ D ∨ a ((k + 1) % L) ∈ D`: any subset `D` of size `≤ L` hitting
every bucket and every buffer constraint has size `L` and equals either `{a k}` or `{b k}`. -/
lemma dom_bucket_cycle_forcing {α : Type*} [DecidableEq α] {L : ℕ} (hL : 1 ≤ L)
    (p a b : Fin L → α)
    (hdisj : ∀ k₁ k₂ : Fin L, k₁ ≠ k₂ →
      Disjoint ({p k₁, a k₁, b k₁} : Finset α) ({p k₂, a k₂, b k₂} : Finset α))
    (hab : ∀ k : Fin L, a k ≠ b k)
    {D : Finset α} (hcard : D.card ≤ L)
    (hbucket : ∀ k : Fin L, p k ∈ D ∨ a k ∈ D ∨ b k ∈ D)
    (hbuffer : ∀ k : Fin L, b k ∈ D ∨ a ⟨(k.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ D) :
    D = Finset.univ.image a ∨ D = Finset.univ.image b := by
  let B : Fin L → Finset α := fun k => {p k, a k, b k}
  let S : Fin L → Finset α := fun k => D ∩ B k
  have hS_pos : ∀ k : Fin L, 1 ≤ (S k).card := fun k => by
    apply Finset.card_pos.mpr
    rcases hbucket k with hp | ha | hb
    · exact ⟨p k, Finset.mem_inter.mpr ⟨hp, by simp [B]⟩⟩
    · exact ⟨a k, Finset.mem_inter.mpr ⟨ha, by simp [B]⟩⟩
    · exact ⟨b k, Finset.mem_inter.mpr ⟨hb, by simp [B]⟩⟩
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) S := fun k₁ _ k₂ _ hne =>
    (hdisj k₁ k₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hU_sub : Finset.univ.biUnion S ⊆ D := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxk).1
  have hsum_le : ∑ k : Fin L, (S k).card ≤ L := by
    calc ∑ k : Fin L, (S k).card
        = (Finset.univ.biUnion S).card := (Finset.card_biUnion hS_disj).symm
      _ ≤ D.card := Finset.card_le_card hU_sub
      _ ≤ L := hcard
  have hS_one : ∀ k : Fin L, (S k).card = 1 := fun k => by
    have hsum_eq : ∑ j : Fin L, 1 = ∑ j : Fin L, (S j).card := by
      have hge : ∑ j : Fin L, 1 ≤ ∑ j : Fin L, (S j).card :=
        Finset.sum_le_sum fun j _ => hS_pos j
      have h1 : ∑ _j : Fin L, (1 : ℕ) = L := by simp
      omega
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ => hS_pos j).mp hsum_eq k (Finset.mem_univ k)).symm
  have hD_card : D.card = L := by
    have hge : L ≤ (Finset.univ.biUnion S).card := by
      rw [Finset.card_biUnion hS_disj]; simp [hS_one]
    have := Finset.card_le_card hU_sub; omega
  have hnot_both : ∀ k : Fin L, a k ∈ D → b k ∉ D := fun k ha hb => by
    have hsub : ({a k, b k} : Finset α) ⊆ S k := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨ha, by simp [B]⟩
      · exact Finset.mem_inter.mpr ⟨hb, by simp [B]⟩
    have h2 : 2 ≤ (S k).card := by
      calc 2 = ({a k, b k} : Finset α).card := (Finset.card_pair (hab k)).symm
        _ ≤ (S k).card := Finset.card_le_card hsub
    have := hS_one k; omega
  have ha_inj : Function.Injective a := fun k₁ k₂ heq => by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj k₁ k₂ hne)
      (show a k₁ ∈ ({p k₁, a k₁, b k₁} : Finset α) by simp)
      (show a k₁ ∈ ({p k₂, a k₂, b k₂} : Finset α) by rw [heq]; simp)
  have hb_inj : Function.Injective b := fun k₁ k₂ heq => by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj k₁ k₂ hne)
      (show b k₁ ∈ ({p k₁, a k₁, b k₁} : Finset α) by simp)
      (show b k₁ ∈ ({p k₂, a k₂, b k₂} : Finset α) by rw [heq]; simp)
  by_cases hex : ∃ k₀ : Fin L, a k₀ ∈ D
  · left
    obtain ⟨k₀, hk₀⟩ := hex
    have hstep : ∀ d : ℕ, a ⟨(k₀.1 + d) % L, Nat.mod_lt _ (by omega)⟩ ∈ D := by
      intro d
      induction d with
      | zero =>
        simpa [Nat.mod_eq_of_lt k₀.isLt] using hk₀
      | succ d ih =>
        have hnb := hnot_both _ ih
        have hbuf := (hbuffer ⟨(k₀.1 + d) % L, Nat.mod_lt _ (by omega)⟩).resolve_left hnb
        convert hbuf using 2; ext; dsimp only
        rw [← Nat.add_assoc, Nat.mod_add_mod]
    have hall : ∀ k : Fin L, a k ∈ D := fun k => by
      have hd := hstep ((k.1 + L - k₀.1) % L)
      convert hd using 2; ext; dsimp only
      have hk0 := k₀.isLt; have hk := k.isLt
      rw [Nat.add_mod_mod, show k₀.1 + (k.1 + L - k₀.1) = k.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hsub : Finset.univ.image a ⊆ D := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hall k
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin,
        hD_card])).symm
  · right
    push Not at hex
    have hall : ∀ k : Fin L, b k ∈ D := fun k => (hbuffer k).resolve_right (hex _)
    have hsub : Finset.univ.image b ⊆ D := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hall k
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin,
        hD_card])).symm

/-! ### 2. Exact Face Classification of Standalone Variable Gadget, Lemma 4 & Modified Lemma 4 -/

/-- Every rectangular face (when `allFaces = false`) or bounded face (when `allFaces = true`) of
`domStandaloneVarSegs allFaces m` is a cycle face, a pocket rectangle, or (for `allFaces = true`)
the center rectangle `R₅`. -/
theorem domStandalone_face_mem {allFaces : Bool} {m : ℕ} (hm : 1 ≤ m) {f : Set (ℝ × ℝ)}
    (hf : f ∈ if allFaces then boundedFaces (domStandaloneVarSegs allFaces m)
      else rectFaces (domStandaloneVarSegs allFaces m)) :
    (∃ u < 6 * m + 6, f = domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0) u) ∨
    (∃ k < 2 * m + 2, f = domPocketRect allFaces m 0 k) ∨
    (allFaces = true ∧ f = domR5Rect m 0) := by
  have hemb := domVarEmbedded_standalone (allFaces := allFaces) hm
  have hxr : domXR m 0 = domXL m 0 + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m 0 = domX0 m 0 + 6 := rfl
  have hf_bf : f ∈ boundedFaces (domStandaloneVarSegs allFaces m) := by
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf
    · exact hf.1
    · exact hf
  obtain ⟨U, hU, rfl⟩ := hf_bf
  obtain ⟨z, hzna, hUeq, hUbd⟩ := hU
  have hzU : z ∈ U := hUeq ▸ mem_connectedComponentIn hzna
  have hseg_box : ∀ s ∈ domStandaloneVarSegs allFaces m,
      Cslib.Orthogonal.segment s.1 s.2 ⊆ intRect (domX0 m 0) (domXR m 0 + 6) 0 18 := by
    intro s hs p hp
    have hh_sub : ∀ {a b y : ℤ}, domX0 m 0 ≤ a → a ≤ b → b ≤ domXR m 0 + 6 → 0 ≤ y → y ≤ 18 →
        p ∈ Cslib.Orthogonal.segment (hSeg a b y).1 (hSeg a b y).2 →
        p ∈ intRect (domX0 m 0) (domXR m 0 + 6) 0 18 := by
      intro a b y h1 h2 h3 h4 h5 hq
      simp only [hSeg_eq] at hq; rw [mem_segment_hSeg_iff h2] at hq
      exact ⟨⟨le_trans (by exact_mod_cast h1) hq.2.1, le_trans hq.2.2 (by exact_mod_cast h3)⟩,
        ⟨by rw [hq.1]; exact_mod_cast h4, by rw [hq.1]; exact_mod_cast h5⟩⟩
    have hv_sub : ∀ {x a b : ℤ}, domX0 m 0 ≤ x → x ≤ domXR m 0 + 6 → 0 ≤ a → a ≤ b → b ≤ 18 →
        p ∈ Cslib.Orthogonal.segment (vSeg x a b).1 (vSeg x a b).2 →
        p ∈ intRect (domX0 m 0) (domXR m 0 + 6) 0 18 := by
      intro x a b h1 h2 h3 h4 h5 hq
      simp only [vSeg_eq] at hq; rw [mem_segment_vSeg_iff h4] at hq
      exact ⟨⟨by rw [hq.1]; exact_mod_cast h1, by rw [hq.1]; exact_mod_cast h2⟩,
        ⟨le_trans (by exact_mod_cast h3) hq.2.1, le_trans hq.2.2 (by exact_mod_cast h5)⟩⟩
    have hrec_sub : ∀ {a b c d : ℤ}, domX0 m 0 ≤ a → a ≤ b → b ≤ domXR m 0 + 6 →
        0 ≤ c → c ≤ d → d ≤ 18 → s ∈ rectSegs a b c d →
        p ∈ intRect (domX0 m 0) (domXR m 0 + 6) 0 18 := fun h1 h2 h3 h4 h5 h6 hseg => by
      simp only [mem_rectSegs_iff] at hseg
      rcases hseg with rfl | rfl | rfl | rfl
      · exact hh_sub h1 h2 h3 h4 (by omega) hp
      · exact hh_sub h1 h2 h3 (by omega) h6 hp
      · exact hv_sub h1 (by omega) h4 h5 h6 hp
      · exact hv_sub (by omega) h3 h4 h5 h6 hp
    simp only [domStandaloneVarSegs_eq, domVarSegsFrom_eq] at hs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range, lt_irrefl, ↓reduceIte] at hs
    rcases hs with (((((hfr | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨q, hq, h⟩) | h) | ⟨q, hq, h⟩)
    · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
    · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
    · exact hh_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at h
      · rcases h with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
          exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · rcases h with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
          exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at h
      · rcases h with (rfl | rfl) | (rfl | rfl) <;>
          exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
      · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact hv_sub (by omega) (by omega) (by omega) (by omega) (by omega) hp
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      · rcases h with h | h
        · exact hrec_sub (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
            (by omega) (by omega) (by omega) h
        · exact hrec_sub (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)
            (by omega) (by omega) (by omega) h
      · rcases h with h | h <;>
          exact hrec_sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  have hz_in : z ∈ intOpenRect (domX0 m 0) (domXR m 0 + 6) 0 18 := by
    by_contra hnot
    have hnot_cl : z ∉ intRect (domX0 m 0) (domXR m 0 + 6) 0 18 := by
      intro hcl; apply hzna
      have hvar := hemb.2.2.2.2.2.2.2.1
      by_cases hx1 : z.1 = (domX0 m 0 : ℝ)
      · exact (Prod.ext hx1 rfl : z = (_, z.2)) ▸
          mem_arrangement_of_vSeg (hvar (vSeg (domX0 m 0) 0 18) (by simp [domVarSegsFrom_eq]))
            (by omega) hcl.2.1 hcl.2.2
      · by_cases hx2 : z.1 = ((domXR m 0 + 6 : ℤ) : ℝ)
        · exact (Prod.ext hx2 rfl : z = (_, z.2)) ▸
            mem_arrangement_of_vSeg (hvar (vSeg (domXR m 0 + 6) 0 18) (by simp [domVarSegsFrom_eq]))
              (by omega) hcl.2.1 hcl.2.2
        · by_cases hy1 : z.2 = ((0 : ℤ) : ℝ)
          · have hz_eq : z = (z.1, ((0 : ℤ) : ℝ)) := Prod.ext rfl hy1
            rw [hz_eq]
            by_cases hL : z.1 ≤ (domXL m 0 : ℝ)
            · exact mem_arrangement_of_hSeg (hvar (hSeg (domX0 m 0) (domXL m 0) 0)
                (by simp [domVarSegsFrom_eq])) (by omega) hcl.1.1 hL
            · by_cases hR : (domXR m 0 : ℝ) ≤ z.1
              · exact mem_arrangement_of_hSeg (hvar (hSeg (domXR m 0) (domXR m 0 + 6) 0)
                  (by simp [domVarSegsFrom_eq])) (by omega) hR hcl.1.2
              · set fz : ℤ := ⌊(z.1 - (domXL m 0 : ℝ)) / 6⌋
                have hf0 : 0 ≤ fz := Int.floor_nonneg.mpr (by linarith [not_le.mp hL])
                set j : ℕ := fz.toNat
                have hj_eq : (j : ℤ) = fz := Int.toNat_of_nonneg hf0
                have hj_le : j ≤ 3 * m := by
                  have hlt_j : (j : ℝ) < 3 * (m : ℝ) + 1 := by
                    have hxre : (domXR m 0 : ℝ) = (domXL m 0 : ℝ) + 6 * (3 * (m : ℝ) + 1) := by
                      exact_mod_cast hxr
                    have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                    have := Int.floor_le ((z.1 - (domXL m 0 : ℝ)) / 6)
                    linarith [not_le.mp hR]
                  have : (j : ℤ) < 3 * (m : ℤ) + 1 := by exact_mod_cast hlt_j
                  omega
                have hcap : hSeg (domXL m 0 + 6 * (j : ℤ)) (domXL m 0 + 6 * (j : ℤ) + 6) 0 ∈
                    domStandaloneVarSegs allFaces m := by
                  simp only [domStandaloneVarSegs_eq, domVarSegsFrom_eq]
                  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                  apply List.mem_append_right
                  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
                have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                have hfl := Int.floor_le ((z.1 - (domXL m 0 : ℝ)) / 6)
                have hfu := Int.lt_floor_add_one ((z.1 - (domXL m 0 : ℝ)) / 6)
                exact mem_arrangement_of_hSeg hcap (by omega)
                  (by push_cast; linarith) (by push_cast; linarith)
          · have hy2 : z.2 = ((18 : ℤ) : ℝ) := by
              by_contra hne
              exact hnot ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm hx1), lt_of_le_of_ne hcl.1.2 hx2⟩,
                ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm hy1), lt_of_le_of_ne hcl.2.2 hne⟩⟩
            have hz_eq : z = (z.1, ((18 : ℤ) : ℝ)) := Prod.ext rfl hy2
            rw [hz_eq]
            by_cases hL : z.1 ≤ (domXL m 0 : ℝ)
            · exact mem_arrangement_of_hSeg (hvar (hSeg (domX0 m 0) (domXL m 0) 18)
                (by simp [domVarSegsFrom_eq])) (by omega) hcl.1.1 hL
            · by_cases hR : (domXR m 0 : ℝ) ≤ z.1
              · exact mem_arrangement_of_hSeg (hvar (hSeg (domXR m 0) (domXR m 0 + 6) 18)
                  (by simp [domVarSegsFrom_eq])) (by omega) hR hcl.1.2
              · set fz : ℤ := ⌊(z.1 - (domXL m 0 : ℝ)) / 6⌋
                have hf0 : 0 ≤ fz := Int.floor_nonneg.mpr (by linarith [not_le.mp hL])
                set j : ℕ := fz.toNat
                have hj_eq : (j : ℤ) = fz := Int.toNat_of_nonneg hf0
                have hj_le : j ≤ 3 * m := by
                  have hlt_j : (j : ℝ) < 3 * (m : ℝ) + 1 := by
                    have hxre : (domXR m 0 : ℝ) = (domXL m 0 : ℝ) + 6 * (3 * (m : ℝ) + 1) := by
                      exact_mod_cast hxr
                    have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                    have := Int.floor_le ((z.1 - (domXL m 0 : ℝ)) / 6)
                    linarith [not_le.mp hR]
                  have : (j : ℤ) < 3 * (m : ℤ) + 1 := by exact_mod_cast hlt_j
                  omega
                have hcap : hSeg (domXL m 0 + 6 * (j : ℤ)) (domXL m 0 + 6 * (j : ℤ) + 6) 18 ∈
                    domStandaloneVarSegs allFaces m := by
                  simp only [domStandaloneVarSegs_eq, domVarSegsFrom_eq]
                  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                  apply List.mem_append_left; apply List.mem_append_right
                  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
                have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                have hfl := Int.floor_le ((z.1 - (domXL m 0 : ℝ)) / 6)
                have hfu := Int.lt_floor_add_one ((z.1 - (domXL m 0 : ℝ)) / 6)
                exact mem_arrangement_of_hSeg hcap (by omega)
                  (by push_cast; linarith) (by push_cast; linarith)
    have hE_sub : (intRect (domX0 m 0) (domXR m 0 + 6) 0 18)ᶜ ⊆
        (arrangement (domStandaloneVarSegs allFaces m))ᶜ := fun q hq harr => by
      rw [mem_arrangement_iff] at harr
      obtain ⟨s, hs, hqs⟩ := harr
      exact hq (hseg_box s hs hqs)
    have hray : ∃ v : ℝ × ℝ, v ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → z + t • v ∈ (intRect (domX0 m 0) (domXR m 0 + 6) 0 18)ᶜ := by
      simp only [mem_intRect_iff, not_and_or, not_le] at hnot_cl
      rcases hnot_cl with (h | h) | (h | h)
      · refine ⟨(-1, 0), fun heq => by have := congrArg Prod.fst heq; norm_num at this,
          fun t ht hmem => ?_⟩
        simp only [mem_intRect_iff, Prod.fst_add, Prod.smul_fst,
          smul_eq_mul] at hmem
        linarith [hmem.1.1]
      · refine ⟨(1, 0), fun heq => by have := congrArg Prod.fst heq; norm_num at this,
          fun t ht hmem => ?_⟩
        simp only [mem_intRect_iff, Prod.fst_add, Prod.smul_fst,
          smul_eq_mul] at hmem
        linarith [hmem.1.2]
      · refine ⟨(0, -1), fun heq => by have := congrArg Prod.snd heq; norm_num at this,
          fun t ht hmem => ?_⟩
        simp only [mem_intRect_iff, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul] at hmem
        linarith [hmem.2.1]
      · refine ⟨(0, 1), fun heq => by have := congrArg Prod.snd heq; norm_num at this,
          fun t ht hmem => ?_⟩
        simp only [mem_intRect_iff, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul] at hmem
        linarith [hmem.2.2]
    obtain ⟨v, hv0, hray_mem⟩ := hray
    let R : Set (ℝ × ℝ) := (fun t : ℝ => z + t • v) '' Set.Ici (0 : ℝ)
    have hRconn : IsPreconnected R :=
      (convex_Ici (0 : ℝ)).isPreconnected.image _
        (Continuous.continuousOn (continuous_const.add (continuous_id.smul continuous_const)))
    have hRsub : R ⊆ U := by
      rw [hUeq]
      exact hRconn.subset_connectedComponentIn ⟨0, le_rfl, by simp⟩
        (fun q ⟨t, ht, hq⟩ => hq ▸ hE_sub (hray_mem t ht))
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hUbd
    have hvn : 0 < dist v 0 := dist_pos.mpr hv0
    let t0 : ℝ := (|C| + 1) / dist v 0
    have ht0 : 0 ≤ t0 := div_nonneg (by positivity) hvn.le
    have hd_le : dist (z + t0 • v) z ≤ C := hC (hRsub ⟨t0, ht0, rfl⟩) hzU
    have hd_eq : dist (z + t0 • v) z = t0 * dist v 0 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, dist_zero_right]
    rw [hd_eq, div_mul_cancel₀ _ hvn.ne'] at hd_le
    linarith [le_abs_self C]
  have hU_mem : U ∈ boundedOpenFaces (domStandaloneVarSegs allFaces m) := ⟨z, hzna, hUeq, hUbd⟩
  rcases domVarBox_point_mem_openFace hemb hz_in hzna with
    ⟨u, hu, hzu⟩ | ⟨k, hk, hzk⟩ | ⟨hAF, hzR⟩ | ⟨hAF, hzN⟩
  · left; refine ⟨u, hu, ?_⟩
    obtain ⟨hop, hcl, _⟩ := domCycleFace_mem_of_embedded hemb hu
    rw [boundedOpenFaces_eq_of_mem hU_mem hop hzU hzu, hcl]
  · right; left; refine ⟨k, hk, ?_⟩
    rw [boundedOpenFaces_eq_of_mem hU_mem (domPocket_mem_of_embedded hemb hk).1 hzU hzk,
      closure_domPocketOpen]
  · subst hAF
    right; right; refine ⟨rfl, ?_⟩
    rw [boundedOpenFaces_eq_of_mem hU_mem (domR5_mem_of_embedded_true hemb).1 hzU hzR]
    exact closure_intOpenRect (by omega) (by omega)
  · subst hAF
    have hrect : IsRectFace (closure U) := by simpa using hf.2
    have hR5 := domR5Notched_mem_of_embedded_false hemb
    exact (hR5.2 (boundedOpenFaces_eq_of_mem hU_mem hR5.1 hzU hzN ▸ hrect)).elim

/-- Canonical optimal dominating set `D₁ = {r_{3k} | k < 2m + 2}` of a standalone variable gadget.
-/
@[expose] noncomputable def domStandaloneD1 (allFaces : Bool) (m : ℕ) : Finset (Set (ℝ × ℝ)) :=
  by
    classical
    exact (Finset.range (2 * m + 2)).image fun k =>
      domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0) (3 * k)

/-- Canonical optimal dominating set `D₂ = {r_{3k+1} | k < 2m + 2}` of a standalone variable gadget.
-/
@[expose] noncomputable def domStandaloneD2 (allFaces : Bool) (m : ℕ) : Finset (Set (ℝ × ℝ)) :=
  by
    classical
    exact (Finset.range (2 * m + 2)).image fun k =>
      domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0) (3 * k + 1)

private lemma dom_var_gadget_optimal_aux (allFaces : Bool) {m : ℕ} (hm : 1 ≤ m) :
    let F := if allFaces then boundedFaces (domStandaloneVarSegs allFaces m)
      else rectFaces (domStandaloneVarSegs allFaces m)
    (domStandaloneD1 allFaces m).card = 2 * m + 2 ∧
    (domStandaloneD2 allFaces m).card = 2 * m + 2 ∧
    domStandaloneD1 allFaces m ≠ domStandaloneD2 allFaces m ∧
    ((↑(domStandaloneD1 allFaces m) : Set (Set (ℝ × ℝ))) ⊆ F ∧
      IsDominatingFaces F (domStandaloneD1 allFaces m)) ∧
    ((↑(domStandaloneD2 allFaces m) : Set (Set (ℝ × ℝ))) ⊆ F ∧
      IsDominatingFaces F (domStandaloneD2 allFaces m)) ∧
    (∀ D : Finset (Set (ℝ × ℝ)), (↑D : Set (Set (ℝ × ℝ))) ⊆ F → IsDominatingFaces F D →
      2 * m + 2 ≤ D.card ∧
      (D.card = 2 * m + 2 → D = domStandaloneD1 allFaces m ∨ D = domStandaloneD2 allFaces m)) := by
  classical
  dsimp only
  have hemb := domVarEmbedded_standalone (allFaces := allFaces) hm
  have htop : ∀ _j : ℕ, (18 : ℤ) ≤ 18 := fun _ => le_rfl
  have hbot : ∀ _j : ℕ, (0 : ℤ) ≤ 0 := fun _ => le_rfl
  let F := if allFaces then boundedFaces (domStandaloneVarSegs allFaces m)
    else rectFaces (domStandaloneVarSegs allFaces m)
  let cyc : ℕ → Set (ℝ × ℝ) := domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0)
  let pkt : ℕ → Set (ℝ × ℝ) := domPocketRect allFaces m 0
  have hcyc_mem : ∀ u < 6 * m + 6, cyc u ∈ F := fun u hu => by
    obtain ⟨hop, hcl, hrec⟩ := domCycleFace_mem_of_embedded hemb hu
    cases hAF : allFaces
    · subst hAF; simp only [F, Bool.false_eq_true, ↓reduceIte]; exact hrec rfl
    · subst hAF; simp only [F, ↓reduceIte]; exact ⟨_, hop, hcl⟩
  have hpkt_mem : ∀ k < 2 * m + 2, pkt k ∈ F := fun k hk => by
    have hrec := domPocketRect_mem_standalone (allFaces := allFaces) hm hk
    cases hAF : allFaces
    · subst hAF; simp only [F, Bool.false_eq_true, ↓reduceIte]; exact hrec
    · subst hAF; simp only [F, ↓reduceIte]; exact hrec.1
  have hD1_card : (domStandaloneD1 allFaces m).card = 2 * m + 2 := by
    unfold domStandaloneD1
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂
    by_contra hne
    exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) heq
  have hD2_card : (domStandaloneD2 allFaces m).card = 2 * m + 2 := by
    unfold domStandaloneD2
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂
    by_contra hne
    exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) heq
  have hD1_ne_D2 : domStandaloneD1 allFaces m ≠ domStandaloneD2 allFaces m := by
    intro heq
    have h0 : cyc 0 ∈ domStandaloneD1 allFaces m :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    rw [heq] at h0
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp h0
    have := Finset.mem_range.mp hk
    exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) hkeq
  have hD1_sub : (↑(domStandaloneD1 allFaces m) : Set (Set (ℝ × ℝ))) ⊆ F := fun f hf => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    exact hcyc_mem (3 * k) (by have := Finset.mem_range.mp hk; omega)
  have hD2_sub : (↑(domStandaloneD2 allFaces m) : Set (Set (ℝ × ℝ))) ⊆ F := fun f hf => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    exact hcyc_mem (3 * k + 1) (by have := Finset.mem_range.mp hk; omega)
  have hD1_dom : IsDominatingFaces F (domStandaloneD1 allFaces m) := fun f hf => by
    rcases domStandalone_face_mem hm hf with ⟨u, hu, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hAF, rfl⟩
    · have hq : u / 3 < 2 * m + 2 := by omega
      have hmod := Nat.mod_lt u (by omega : 0 < 3)
      by_cases hm0 : u % 3 = 0
      · refine ⟨cyc (3 * (u / 3)), Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
        rw [show 3 * (u / 3) = u by omega, Set.inter_self]
        exact (domCycleFace_adj_next hm hu htop hbot).mono Set.inter_subset_left
      · by_cases hm1 : u % 3 = 1
        · refine ⟨cyc (3 * (u / 3)),
            Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
          have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := 0) hm
            (u := 3 * (u / 3)) (by omega) htop hbot
          rw [Nat.mod_eq_of_lt (by omega), show 3 * (u / 3) + 1 = u by omega,
            Set.inter_comm] at hadj
          exact hadj
        · have hm2 : u % 3 = 2 := by omega
          let k' := (u / 3 + 1) % (2 * m + 2)
          refine ⟨cyc (3 * k'), Finset.mem_image.mpr ⟨k',
            Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩, ?_⟩
          have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := 0) hm hu htop hbot
          have hmod_u : (u + 1) % (6 * m + 6) = 3 * k' := by
            dsimp only [k']
            by_cases hlast : u / 3 + 1 < 2 * m + 2
            · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show u / 3 + 1 = 2 * m + 2 by omega, Nat.mod_self,
                show u + 1 = 6 * m + 6 by omega, Nat.mod_self]
          rwa [hmod_u] at hadj
    · refine ⟨cyc (3 * k), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, ?_⟩
      rw [Set.inter_comm]
      exact (domCycleFace_adj_pocket (allFaces := allFaces) (i := 0) hm hk htop hbot).1
    · subst hAF
      refine ⟨cyc 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [Set.inter_comm]
      exact (domCycleFace_adj_R5 (i := 0) hm htop).1
  have hD2_dom : IsDominatingFaces F (domStandaloneD2 allFaces m) := fun f hf => by
    rcases domStandalone_face_mem hm hf with ⟨u, hu, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hAF, rfl⟩
    · have hq : u / 3 < 2 * m + 2 := by omega
      by_cases hm0 : u % 3 = 0
      · refine ⟨cyc (3 * (u / 3) + 1),
          Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
        have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := 0) hm hu htop hbot
        rw [Nat.mod_eq_of_lt (by omega), show u + 1 = 3 * (u / 3) + 1 by omega] at hadj
        exact hadj
      · by_cases hm1 : u % 3 = 1
        · refine ⟨cyc (3 * (u / 3) + 1),
            Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
          rw [show 3 * (u / 3) + 1 = u by omega, Set.inter_self]
          exact (domCycleFace_adj_next hm hu htop hbot).mono Set.inter_subset_left
        · have hm2 : u % 3 = 2 := by omega
          refine ⟨cyc (3 * (u / 3) + 1),
            Finset.mem_image.mpr ⟨u / 3, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
          have hadj := domCycleFace_adj_next (allFaces := allFaces) (i := 0) hm
            (u := 3 * (u / 3) + 1) (by omega) htop hbot
          rw [Nat.mod_eq_of_lt (by omega), show 3 * (u / 3) + 1 + 1 = u by omega,
            Set.inter_comm] at hadj
          exact hadj
    · refine ⟨cyc (3 * k + 1), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, ?_⟩
      rw [Set.inter_comm]
      exact (domCycleFace_adj_pocket (allFaces := allFaces) (i := 0) hm hk htop hbot).2
    · subst hAF
      refine ⟨cyc 1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [Set.inter_comm]
      exact (domCycleFace_adj_R5 (i := 0) hm htop).2
  -- Lower bound & exact uniqueness via `dom_bucket_cycle_forcing`
  refine ⟨hD1_card, hD2_card, hD1_ne_D2, ⟨hD1_sub, hD1_dom⟩, ⟨hD2_sub, hD2_dom⟩, ?_⟩
  intro D hD_sub hD_dom
  let L := 2 * m + 2
  let pf : Fin L → Set (ℝ × ℝ) := fun k => pkt k.1
  let af : Fin L → Set (ℝ × ℝ) := fun k => cyc (3 * k.1)
  let bf : Fin L → Set (ℝ × ℝ) := fun k => cyc (3 * k.1 + 1)
  have hdisj : ∀ k₁ k₂ : Fin L, k₁ ≠ k₂ →
      Disjoint ({pf k₁, af k₁, bf k₁} : Finset (Set (ℝ × ℝ)))
        ({pf k₂, af k₂, bf k₂} : Finset (Set (ℝ × ℝ))) := by
    intro k₁ k₂ hne
    have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
    have h1 := k₁.isLt; have h2 := k₂.isLt
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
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
  have hbucket : ∀ k : Fin L, pf k ∈ D ∨ af k ∈ D ∨ bf k ∈ D := fun k => by
    obtain ⟨g, hgD, hinter⟩ := hD_dom (pf k) (hpkt_mem k.1 k.isLt)
    rcases domPocket_nbr_of_embedded hemb k.isLt (hD_sub hgD)
        (by rwa [Set.inter_comm] at hinter) with rfl | rfl | rfl
    · exact Or.inl hgD
    · exact Or.inr (Or.inl hgD)
    · exact Or.inr (Or.inr hgD)
  have hlb : L ≤ D.card := by
    let S : Fin L → Finset (Set (ℝ × ℝ)) := fun k => D ∩ {pf k, af k, bf k}
    have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) S := fun k₁ _ k₂ _ hne =>
      (hdisj k₁ k₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hS_pos : ∀ k : Fin L, 1 ≤ (S k).card := fun k =>
      Finset.card_pos.mpr (by
        rcases hbucket k with h | h | h
        · exact ⟨pf k, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
        · exact ⟨af k, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
        · exact ⟨bf k, Finset.mem_inter.mpr ⟨h, by simp⟩⟩)
    calc L = ∑ _k : Fin L, 1 := by simp
      _ ≤ ∑ k : Fin L, (S k).card := Finset.sum_le_sum fun k _ => hS_pos k
      _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hS_disj).symm
      _ ≤ D.card := Finset.card_le_card fun x hx => by
          obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxk).1
  refine ⟨hlb, fun hcard => ?_⟩
  have hD_in_buckets : ∀ g ∈ D, ∃ k : Fin L, g ∈ ({pf k, af k, bf k} : Finset (Set (ℝ × ℝ))) := by
    let S : Fin L → Finset (Set (ℝ × ℝ)) := fun k => D ∩ {pf k, af k, bf k}
    have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) S := fun k₁ _ k₂ _ hne =>
      (hdisj k₁ k₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hS_pos : ∀ k : Fin L, 1 ≤ (S k).card := fun k =>
      Finset.card_pos.mpr (by
        rcases hbucket k with h | h | h
        · exact ⟨pf k, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
        · exact ⟨af k, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
        · exact ⟨bf k, Finset.mem_inter.mpr ⟨h, by simp⟩⟩)
    have hsub : Finset.univ.biUnion S ⊆ D := fun x hx => by
      obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxk).1
    have heq : Finset.univ.biUnion S = D := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_biUnion hS_disj, hcard]
      calc L = ∑ _k : Fin L, 1 := by simp
        _ ≤ ∑ k : Fin L, (S k).card := Finset.sum_le_sum fun k _ => hS_pos k)
    intro g hg
    obtain ⟨k, _, hgk⟩ := Finset.mem_biUnion.mp (heq.symm ▸ hg)
    exact ⟨k, (Finset.mem_inter.mp hgk).2⟩
  have hbuffer : ∀ k : Fin L, bf k ∈ D ∨ af ⟨(k.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ D := by
    intro k
    have hk_lt : k.1 < 2 * m + 2 := k.isLt
    obtain ⟨g, hgD, hinter⟩ := hD_dom (cyc (3 * k.1 + 2)) (hcyc_mem (3 * k.1 + 2) (by omega))
    obtain ⟨k', hgk'⟩ := hD_in_buckets g hgD
    have hk'_lt : k'.1 < 2 * m + 2 := k'.isLt
    have hbuf := domBuffer_nbr_in_buckets hemb hk_lt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgk'
    rcases hgk' with rfl | rfl | rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr hinter (hbuf.1 k'.1 hk'_lt)).elim
    · rcases hbuf.2 (3 * k'.1) (by omega) (by omega) hinter with h1 | h2
      · omega
      · right
        have hmod : (3 * k.1 + 3) % (6 * m + 6) = 3 * ((k.1 + 1) % L) := by
          dsimp only [L]
          by_cases hlt : k.1 + 1 < 2 * m + 2
          · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show k.1 + 1 = 2 * m + 2 by omega, Nat.mod_self,
              show 3 * k.1 + 3 = 6 * m + 6 by omega, Nat.mod_self]
        have hkeq : k'.1 = (k.1 + 1) % L := by omega
        simpa [af, hkeq] using hgD
    · rcases hbuf.2 (3 * k'.1 + 1) (by omega) (by omega) hinter with h1 | h2
      · left; have hkeq : k'.1 = k.1 := by omega
        simpa [bf, hkeq] using hgD
      · have : (3 * k.1 + 3) % (6 * m + 6) % 3 = 0 := by
          have := Nat.mod_mod_of_dvd (3 * k.1 + 3) (show 3 ∣ 6 * m + 6 from ⟨2 * m + 2, by omega⟩)
          omega
        omega
  have hab : ∀ k : Fin L, af k ≠ bf k := fun k =>
    domCycleFace_ne_of_ne hemb (by have := k.isLt; omega) (by have := k.isLt; omega) (by omega)
  have hD_eq := dom_bucket_cycle_forcing (L := L) (by omega) pf af bf hdisj hab hcard.le hbucket
    hbuffer
  have himg_a : Finset.univ.image af = domStandaloneD1 allFaces m := by
    ext f; simp only [domStandaloneD1, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range, af, L]
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.isLt, hk⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩
  have himg_b : Finset.univ.image bf = domStandaloneD2 allFaces m := by
    ext f; simp only [domStandaloneD2, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range, bf, L]
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.isLt, hk⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩
  rwa [himg_a, himg_b] at hD_eq

/-- **Lemma 4** (Section 4, `main.tex:434`): the variable gadget `domStandaloneVarSegs false m`
has minimum rectangular dominating set size `2m + 2` and admits **exactly two** optimal dominating
sets of rectangles, `D₁ = domStandaloneD1 false m` and `D₂ = domStandaloneD2 false m`. -/
theorem lemma_dom_var_gadget {m : ℕ} (hm : 1 ≤ m) :
    (domStandaloneD1 false m).card = 2 * m + 2 ∧
    (domStandaloneD2 false m).card = 2 * m + 2 ∧
    domStandaloneD1 false m ≠ domStandaloneD2 false m ∧
    ((↑(domStandaloneD1 false m) : Set (Set (ℝ × ℝ))) ⊆
        rectFaces (domStandaloneVarSegs false m) ∧
      IsDominatingFaces (rectFaces (domStandaloneVarSegs false m))
        (domStandaloneD1 false m)) ∧
    ((↑(domStandaloneD2 false m) : Set (Set (ℝ × ℝ))) ⊆
        rectFaces (domStandaloneVarSegs false m) ∧
      IsDominatingFaces (rectFaces (domStandaloneVarSegs false m))
        (domStandaloneD2 false m)) ∧
    (∀ D : Finset (Set (ℝ × ℝ)),
      (↑D : Set (Set (ℝ × ℝ))) ⊆ rectFaces (domStandaloneVarSegs false m) →
      IsDominatingFaces (rectFaces (domStandaloneVarSegs false m)) D →
      2 * m + 2 ≤ D.card ∧
      (D.card = 2 * m + 2 → D = domStandaloneD1 false m ∨ D = domStandaloneD2 false m)) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using dom_var_gadget_optimal_aux false hm

/-- **Modified Lemma 4** (Section 4 all-faces extension, `main.tex:511`): the modified variable
gadget `domStandaloneVarSegs true m` has minimum bounded-face dominating set size `2m + 2` and
admits **exactly two** optimal dominating sets over **all** bounded rectilinear faces,
`D₁ = domStandaloneD1 true m` and `D₂ = domStandaloneD2 true m`. -/
theorem lemma_dom_mod_var_gadget {m : ℕ} (hm : 1 ≤ m) :
    (domStandaloneD1 true m).card = 2 * m + 2 ∧
    (domStandaloneD2 true m).card = 2 * m + 2 ∧
    domStandaloneD1 true m ≠ domStandaloneD2 true m ∧
    ((↑(domStandaloneD1 true m) : Set (Set (ℝ × ℝ))) ⊆
        boundedFaces (domStandaloneVarSegs true m) ∧
      IsDominatingFaces (boundedFaces (domStandaloneVarSegs true m))
        (domStandaloneD1 true m)) ∧
    ((↑(domStandaloneD2 true m) : Set (Set (ℝ × ℝ))) ⊆
        boundedFaces (domStandaloneVarSegs true m) ∧
      IsDominatingFaces (boundedFaces (domStandaloneVarSegs true m))
        (domStandaloneD2 true m)) ∧
    (∀ D : Finset (Set (ℝ × ℝ)),
      (↑D : Set (Set (ℝ × ℝ))) ⊆ boundedFaces (domStandaloneVarSegs true m) →
      IsDominatingFaces (boundedFaces (domStandaloneVarSegs true m)) D →
      2 * m + 2 ≤ D.card ∧
      (D.card = 2 * m + 2 → D = domStandaloneD1 true m ∨ D = domStandaloneD2 true m)) := by
  simpa only [↓reduceIte] using dom_var_gadget_optimal_aux true hm

end Papers.arxiv_1809_07214

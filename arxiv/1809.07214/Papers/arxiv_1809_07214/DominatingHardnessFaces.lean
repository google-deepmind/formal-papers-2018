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

public import Papers.arxiv_1809_07214.DominatingHardnessGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Face Recognition for `Dominating-Subdivision` Gadgets (Section 4)

Proves bounded-face and rectangular-face membership for the notched `R₅` open face
(`domR5Notched_mem_of_embedded_false`), all `6m + 6` cycle faces (`domCycleFace_mem_standalone`,
`domCycleFace_mem`), and all clause rectangles (`domClauseRect_mem`) in both `allFaces = false`
and `allFaces = true` constructions of Section 4 (`arXiv:1809.07214`).
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

private lemma joinedIn_of_segment {s : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (h : _root_.segment ℝ a b ⊆ s) : JoinedIn s a b :=
  (((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn a
    (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)).mono h

/-- For `allFaces = false`, `domR5NotchedOpen m i` is a bounded open face whose closure is NOT
a rectangular face. -/
lemma domR5Notched_mem_of_embedded_false {m i : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded false m i topH botD segs) :
    domR5NotchedOpen m i ∈ boundedOpenFaces segs ∧
    ¬ IsRectFace (closure (domR5NotchedOpen m i)) := by
  rcases hemb with ⟨hm, htop, hbot, _, _, _, _, hvar, hext⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  have hstrip_sub : intOpenRect (domXL m i) (domXR m i) 8 10 ⊆ domR5NotchedOpen m i := by
    intro p hp
    simp only [mem_intOpenRect_iff] at hp
    push_cast at hp
    refine ⟨⟨hp.1, ⟨by push_cast; linarith [hp.2.1], by push_cast; linarith [hp.2.2]⟩⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro k hk
    simp only [domPocketRect_eq, domPocketCoords_eq] at hk
    by_cases hkm : k.1 ≤ m
    · simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk
      push_cast at hk; linarith [hp.2.2, hk.2.1]
    · simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk
      push_cast at hk; linarith [hp.2.1, hk.2.2]
  have hpc : IsPathConnected (domR5NotchedOpen m i) := by
    refine ⟨((domXL m i : ℝ) + 2, 9), hstrip_sub ⟨⟨by linarith, by
      have : (domXL m i : ℝ) + 2 < (domXR m i : ℝ) := by exact_mod_cast (by omega)
      exact this⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    intro p hp
    have hvert : JoinedIn (domR5NotchedOpen m i) p (p.1, 9) := by
      apply joinedIn_of_segment
      intro z hz
      rw [mem_vertical] at hz
      rcases hz with ⟨hzx, hzy⟩
      refine ⟨⟨hzx ▸ hp.1.1, ?_⟩, ?_⟩
      · have hmin : min p.2 9 ≤ z.2 := hzy.1
        have hmax : z.2 ≤ max p.2 9 := hzy.2
        exact ⟨lt_of_lt_of_le (lt_min hp.1.2.1 (by norm_num)) hmin,
          lt_of_le_of_lt hmax (max_lt hp.1.2.2 (by norm_num))⟩
      · simp only [Set.mem_iUnion, not_exists]
        intro k hk
        have hpnot : p ∉ domPocketRect false m i k.1 := fun h =>
          hp.2 (Set.mem_iUnion.mpr ⟨k, h⟩)
        simp only [domPocketRect_eq, domPocketCoords_eq] at hk hpnot
        by_cases hkm : k.1 ≤ m
        · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hk hpnot
          have hp2_ge : (10 : ℝ) ≤ p.2 := by
            by_contra hlt; push Not at hlt
            have hmax : z.2 ≤ max p.2 9 := hzy.2
            have : max p.2 9 < 10 := max_lt hlt (by norm_num)
            have hk21 : (10 : ℝ) ≤ z.2 := by simpa using hk.2.1
            linarith
          exact hpnot ⟨hzx ▸ hk.1, ⟨by simpa using hp2_ge, hp.1.2.2.le⟩⟩
        · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hk hpnot
          have hp2_le : p.2 ≤ (8 : ℝ) := by
            by_contra hlt; push Not at hlt
            have hmin : min p.2 9 ≤ z.2 := hzy.1
            have : (8 : ℝ) < min p.2 9 := lt_min hlt (by norm_num)
            have hk22 : z.2 ≤ (8 : ℝ) := by simpa using hk.2.2
            linarith
          exact hpnot ⟨hzx ▸ hk.1, ⟨hp.1.2.1.le, by simpa using hp2_le⟩⟩
    have hhoriz : JoinedIn (domR5NotchedOpen m i) ((domXL m i : ℝ) + 2, 9) (p.1, 9) := by
      apply (joinedIn_of_segment (s := intOpenRect (domXL m i) (domXR m i) 8 10) _).mono
        hstrip_sub
      intro z hz
      rw [mem_horizontal] at hz
      rcases hz with ⟨hzy, hzx⟩
      have h1 : (domXL m i : ℝ) < (domXL m i : ℝ) + 2 := by linarith
      have h2 : (domXL m i : ℝ) + 2 < (domXR m i : ℝ) := by exact_mod_cast (by omega)
      exact ⟨⟨lt_of_lt_of_le (lt_min h1 hp.1.1.1) hzx.1,
        lt_of_le_of_lt hzx.2 (max_lt h2 hp.1.1.2)⟩,
        ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    exact hhoriz.trans hvert.symm
  have hOpen : IsOpen (domR5NotchedOpen m i) := by
    refine (isOpen_Ioo.prod isOpen_Ioo).sdiff ?_
    refine isClosed_iUnion_of_finite fun k => ?_
    exact isClosed_Icc.prod isClosed_Icc
  have hopen_mem : domR5NotchedOpen m i ∈ boundedOpenFaces segs := by
    apply mem_boundedOpenFaces_of_frontier
    · exact hOpen
    · exact hpc.nonempty
    · exact hpc.isConnected
    · exact ((Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)).subset Set.sdiff_subset
    · rw [Set.disjoint_left]
      intro p hp harr
      rw [mem_arrangement_iff] at harr
      obtain ⟨s, hs, hps⟩ := harr
      by_cases hvs : s ∈ domVarSegsFrom false m i topH botD
      · simp only [domVarSegsFrom_eq] at hvs
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
          List.mem_range, Bool.false_eq_true, ↓reduceIte] at hvs
        rcases hvs with (((((hfr | ⟨j, _, h⟩) | ⟨j, _, h⟩) | ⟨q, hq, h⟩) | h) | ⟨q, hq, h⟩)
        · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact Set.disjoint_left.mp (disjoint_intOpenRect_hSeg (by omega) (by omega)) hp.1 hps
            | exact Set.disjoint_left.mp (disjoint_intOpenRect_vSeg (by omega) (by omega)) hp.1 hps
        · rcases h with rfl | h
          · have := htop j
            exact Set.disjoint_left.mp (disjoint_intOpenRect_hSeg (by omega) (by omega)) hp.1 hps
          · split_ifs at h with hh
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;>
                exact Set.disjoint_left.mp (disjoint_intOpenRect_vSeg (by omega) (by omega))
                  hp.1 hps
            · simp at h
        · rcases h with rfl | h
          · have := hbot j
            exact Set.disjoint_left.mp (disjoint_intOpenRect_hSeg (by omega) (by omega)) hp.1 hps
          · split_ifs at h with hd
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;>
                exact Set.disjoint_left.mp (disjoint_intOpenRect_vSeg (by omega) (by omega))
                  hp.1 hps
            · simp at h
        · rcases h with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
            exact Set.disjoint_left.mp (disjoint_intOpenRect_vSeg (by omega) (by omega)) hp.1 hps
        · rcases h with (rfl | rfl) | (rfl | rfl) <;>
            exact Set.disjoint_left.mp (disjoint_intOpenRect_vSeg (by omega) (by omega)) hp.1 hps
        · have hrec_sub : ∀ {a b c d : ℤ}, a ≤ b → c ≤ d →
              ∀ seg ∈ rectSegs a b c d, Cslib.Orthogonal.segment seg.1 seg.2 ⊆ intRect a b c d := by
            intro a b c d hab hcd seg hseg z hz
            simp only [mem_rectSegs_iff] at hseg
            rcases hseg with rfl | rfl | rfl | rfl
            · simp only [hSeg_eq] at hz; rw [mem_segment_hSeg_iff hab] at hz
              exact ⟨hz.2, ⟨hz.1.symm.le, by rw [hz.1]; exact_mod_cast hcd⟩⟩
            · simp only [hSeg_eq] at hz; rw [mem_segment_hSeg_iff hab] at hz
              exact ⟨hz.2, ⟨by rw [hz.1]; exact_mod_cast hcd, hz.1.le⟩⟩
            · simp only [vSeg_eq] at hz; rw [mem_segment_vSeg_iff hcd] at hz
              exact ⟨⟨hz.1.symm.le, by rw [hz.1]; exact_mod_cast hab⟩, hz.2⟩
            · simp only [vSeg_eq] at hz; rw [mem_segment_vSeg_iff hcd] at hz
              exact ⟨⟨by rw [hz.1]; exact_mod_cast hab, hz.1.le⟩, hz.2⟩
          rcases h with h | h
          · apply hp.2 (Set.mem_iUnion.mpr ⟨⟨q, by omega⟩, ?_⟩)
            have hsub := hrec_sub (by split_ifs <;> omega) (by omega) s h hps
            simpa [domPocketRect_eq, domPocketCoords_eq, show q ≤ m by omega] using hsub
          · apply hp.2 (Set.mem_iUnion.mpr ⟨⟨2 * m + 1 - q, by omega⟩, ?_⟩)
            have hsub := hrec_sub (by split_ifs <;> omega) (by omega) s h hps
            have hnot_le : ¬(2 * m + 1 - q ≤ m) := by omega
            have hsub_eq : 2 * m + 1 - (2 * m + 1 - q) = q := by omega
            simpa [domPocketRect_eq, domPocketCoords_eq, hnot_le, hsub_eq] using hsub
      · exact Set.disjoint_left.mp (hext s hs hvs).1
          ⟨⟨lt_of_le_of_lt (by exact_mod_cast (by omega)) hp.1.1.1,
            lt_of_lt_of_le hp.1.1.2 (by exact_mod_cast (by omega))⟩,
           ⟨lt_of_le_of_lt (by exact_mod_cast (by omega)) hp.1.2.1,
            lt_of_lt_of_le hp.1.2.2 (by exact_mod_cast (by omega))⟩⟩ hps
    · rintro ⟨px, py⟩ ⟨hcl, hnot⟩
      rw [IsOpen.interior_eq hOpen] at hnot
      have hbox : (px, py) ∈ intRect (domXL m i) (domXR m i) 6 12 := by
        rw [← closure_intOpenRect (by omega) (by omega)]
        exact closure_mono Set.sdiff_subset hcl
      by_cases hxL : px = (domXL m i : ℝ)
      · rw [hxL]
        exact mem_arrangement_of_vSeg (hvar _ (by simp [domVarSegsFrom_eq])) (by omega)
          hbox.2.1 hbox.2.2
      · by_cases hxR : px = (domXR m i : ℝ)
        · rw [hxR]
          exact mem_arrangement_of_vSeg (hvar _ (by simp [domVarSegsFrom_eq])) (by omega)
            hbox.2.1 hbox.2.2
        · by_cases hy6 : py = (6 : ℝ)
          · rw [hy6]
            exact mem_arrangement_of_hSeg (hvar _ (by simp [domVarSegsFrom_eq])) (by omega)
              hbox.1.1 hbox.1.2
          · by_cases hy12 : py = (12 : ℝ)
            · rw [hy12]
              exact mem_arrangement_of_hSeg (hvar _ (by simp [domVarSegsFrom_eq])) (by omega)
                hbox.1.1 hbox.1.2
            · have hinR5 : (px, py) ∈ intOpenRect (domXL m i) (domXR m i) 6 12 :=
                ⟨⟨lt_of_le_of_ne hbox.1.1 (Ne.symm hxL), lt_of_le_of_ne hbox.1.2 hxR⟩,
                 ⟨lt_of_le_of_ne hbox.2.1 (Ne.symm hy6), lt_of_le_of_ne hbox.2.2 hy12⟩⟩
              have hinU : (px, py) ∈ ⋃ k : Fin (2 * m + 2), domPocketRect false m i k.1 := by
                by_contra hnu; exact hnot ⟨hinR5, hnu⟩
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hinU
              have hnot_open : (px, py) ∉ domPocketOpen false m i k.1 := by
                intro hop
                have hO : IsOpen (domPocketOpen false m i k.1) := isOpen_Ioo.prod isOpen_Ioo
                obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hcl _ hO hop
                apply hq2.2 (Set.mem_iUnion.mpr ⟨k, ?_⟩)
                exact ⟨⟨hq1.1.1.le, hq1.1.2.le⟩, ⟨hq1.2.1.le, hq1.2.2.le⟩⟩
              -- `(px, py)` lies on the frontier of pocket `k`, hence on one of its 4 segments
              have hpk_fr : ∀ {a b c d : ℤ}, a < b → c < d →
                  (∀ s ∈ rectSegs a b c d, s ∈ domVarSegsFrom false m i topH botD) →
                  (px, py) ∈ intRect a b c d → (px, py) ∉ intOpenRect a b c d →
                  (px, py) ∈ arrangement segs := by
                intro a b c d hab hcd hrec hcl' hno'
                by_cases h1 : px = (a : ℝ)
                · rw [h1]; exact mem_arrangement_of_vSeg
                    (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hcd.le hcl'.2.1 hcl'.2.2
                · by_cases h2 : px = (b : ℝ)
                  · rw [h2]; exact mem_arrangement_of_vSeg
                      (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hcd.le hcl'.2.1 hcl'.2.2
                  · by_cases h3 : py = (c : ℝ)
                    · rw [h3]; exact mem_arrangement_of_hSeg
                        (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hab.le hcl'.1.1 hcl'.1.2
                    · have h4 : py = (d : ℝ) := by
                        by_contra hne
                        exact hno' ⟨⟨lt_of_le_of_ne hcl'.1.1 (Ne.symm h1),
                          lt_of_le_of_ne hcl'.1.2 h2⟩,
                          ⟨lt_of_le_of_ne hcl'.2.1 (Ne.symm h3), lt_of_le_of_ne hcl'.2.2 hne⟩⟩
                      rw [h4]; exact mem_arrangement_of_hSeg
                        (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hab.le hcl'.1.1 hcl'.1.2
              simp only [domPocketRect_eq, domPocketCoords_eq] at hk
              simp only [domPocketOpen_eq, domPocketCoords_eq] at hnot_open
              by_cases hkm : k.1 ≤ m
              · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hk hnot_open
                exact hpk_fr (by split_ifs <;> omega) (by omega)
                  (fun s hs => by
                    simp only [domVarSegsFrom_eq]; simp only [Bool.false_eq_true, ↓reduceIte,
                      List.mem_append]
                    exact Or.inr (List.mem_flatMap.mpr ⟨k.1, List.mem_range.mpr (by omega),
                      List.mem_append_left _ hs⟩)) hk hnot_open
              · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hk hnot_open
                exact hpk_fr (by split_ifs <;> omega) (by omega)
                  (fun s hs => by
                    simp only [domVarSegsFrom_eq]; simp only [Bool.false_eq_true, ↓reduceIte,
                      List.mem_append]
                    exact Or.inr (List.mem_flatMap.mpr ⟨2 * m + 1 - k.1,
                      List.mem_range.mpr (by omega), List.mem_append_right _ hs⟩)) hk hnot_open
  refine ⟨hopen_mem, ?_⟩
  rintro ⟨a, b, c, d, hab, hcd, hrect⟩
  have hcl_sub : intRect (domXL m i) (domXR m i) 8 10 ⊆ closure (domR5NotchedOpen m i) := by
    rw [← closure_intOpenRect (by omega) (by omega)]
    exact closure_mono hstrip_sub
  have htop_sub : intOpenRect (domXL m i + 2) (domXL m i + 4) 10 12 ⊆ domR5NotchedOpen m i := by
    intro p hp
    simp only [mem_intOpenRect_iff] at hp
    push_cast at hp
    refine ⟨⟨⟨by linarith [hp.1.1],
      lt_trans (by push_cast; linarith [hp.1.2] : p.1 < ((domXL m i + 4 : ℤ) : ℝ))
        (by exact_mod_cast (by omega : domXL m i + 4 < domXR m i))⟩,
      ⟨by push_cast; linarith [hp.2.1], by push_cast; linarith [hp.2.2]⟩⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]; intro k hk
    simp only [domPocketRect_eq, domPocketCoords_eq] at hk
    by_cases hkm : k.1 ≤ m
    · simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk
      push_cast at hk
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      linarith [hp.1.2, hk.1.1]
    · simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk
      push_cast at hk; linarith [hp.2.1, hk.2.2]
  have hcl_top : intRect (domXL m i + 2) (domXL m i +
    4) 10 12 ⊆ closure (domR5NotchedOpen m i) := by
    rw [← closure_intOpenRect (by omega) (by omega)]
    exact closure_mono htop_sub
  have hp1 : ((domXL m i : ℝ), 9) ∈ closure (domR5NotchedOpen m i) :=
    hcl_sub ⟨⟨le_rfl, by dsimp only; exact_mod_cast (by omega : domXL m i ≤ domXR m i)⟩,
      ⟨by norm_num, by norm_num⟩⟩
  have hp2 : ((domXR m i : ℝ), 9) ∈ closure (domR5NotchedOpen m i) :=
    hcl_sub ⟨⟨by dsimp only; exact_mod_cast (by omega : domXL m i ≤ domXR m i), le_rfl⟩,
      ⟨by norm_num, by norm_num⟩⟩
  have hp3 : ((domXL m i : ℝ) + 3, 12) ∈ closure (domR5NotchedOpen m i) :=
    hcl_top ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [hrect] at hp1 hp2 hp3
  have hmid : ((domXL m i : ℝ) + 6, 11) ∈ closure (domR5NotchedOpen m i) := by
    rw [hrect]
    have : (domXL m i : ℝ) + 6 ≤ (domXR m i : ℝ) := by exact_mod_cast (by omega)
    exact ⟨⟨by linarith [hp1.1.1], by linarith [hp2.1.2]⟩,
      ⟨by linarith [hp1.2.1], by linarith [hp3.2.2]⟩⟩
  have hO0 : IsOpen (domPocketOpen false m i 0) := isOpen_Ioo.prod isOpen_Ioo
  have hmid_in : ((domXL m i : ℝ) + 6, 11) ∈ domPocketOpen false m i 0 := by
    simp only [domPocketOpen_eq, domPocketCoords_eq]
    simp only [Nat.zero_le, Bool.false_eq_true, ↓reduceIte, show 0 < m by omega]
    exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hmid _ hO0 hmid_in
  exact hq2.2 (Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ⟨⟨hq1.1.1.le, hq1.1.2.le⟩,
    ⟨hq1.2.1.le, hq1.2.2.le⟩⟩⟩)

/-- Every cycle face `u < 6m + 6` of an embedded variable gadget is a valid bounded face
(and rectangular when `allFaces = false`). -/
lemma domCycleFace_mem_of_embedded {allFaces : Bool} {m i u : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hu : u < 6 * m + 6) :
    domCycleOpenFrom allFaces m i topH botD u ∈ boundedOpenFaces segs ∧
    closure (domCycleOpenFrom allFaces m i topH botD u) =
      domCycleFaceFrom allFaces m i topH botD u ∧
    (allFaces = false → domCycleFaceFrom false m i topH botD u ∈ rectFaces segs) := by
  rcases hemb with ⟨hm, htop, hbot, htop_end, hbot_zero, htop_mod, hbot_mod, hvar, hext⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  -- Helper: vertical base wall coverage at `x = xL + 6*t` (`0 ≤ t ≤ 3m + 1`)
  have hv_top_unnotched : ∀ t ≤ 3 * m + 1, (allFaces = false ∨ t % 3 ≠ 1) →
      vSeg (domXL m i + 6 * (t : ℤ)) 12 18 ∈ domVarSegsFrom allFaces m i topH botD := by
    intro t ht hok
    simp only [domVarSegsFrom_eq]
    by_cases htm : t < 3 * m
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), ?_⟩
      have hrm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hrm with h0 | h1 | h2
      · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) := by omega
        rw [hteq]; cases allFaces <;> simp
      · rcases hok with rfl | hne
        · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 6 := by omega
          rw [hteq]; simp
        · exact (hne h1).elim
      · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 12 := by omega
        rw [hteq]; simp
    · apply List.mem_append_left; apply List.mem_append_right
      by_cases ht1 : t = 3 * m
      · subst ht1
        have hteq : domXL m i + 6 * ((3 * m : ℕ) : ℤ) = domXL m i + 18 * (m : ℤ) := by omega
        rw [hteq]; cases allFaces <;> simp
      · have ht2 : t = 3 * m + 1 := by omega
        subst ht2
        rcases hok with rfl | hne
        · have hteq : domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i := by omega
          rw [hteq]; simp
        · omega
  have hv_top_notched : ∀ t ≤ 3 * m + 1, t % 3 = 1 →
      vSeg (domXL m i + 6 * (t : ℤ)) 12 14 ∈ domVarSegsFrom true m i topH botD ∧
      vSeg (domXL m i + 6 * (t : ℤ)) 16 18 ∈ domVarSegsFrom true m i topH botD := by
    intro t ht h1
    by_cases htm : t < 3 * m
    · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 6 := by omega
      rw [hteq]
      constructor
      · simp only [domVarSegsFrom_eq]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
      · simp only [domVarSegsFrom_eq]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
    · have ht2 : t = 3 * m + 1 := by omega
      subst ht2
      have hteq : domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i := by omega
      rw [hteq]
      constructor
      · simp only [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right; simp
      · simp only [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right; simp
  have hv_bot_unnotched : ∀ t ≤ 3 * m + 1, (allFaces = false ∨ t % 3 ≠ 0) →
      vSeg (domXL m i + 6 * (t : ℤ)) 0 6 ∈ domVarSegsFrom allFaces m i topH botD := by
    intro t ht hok
    simp only [domVarSegsFrom_eq]
    by_cases htm : t < 3 * m
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), ?_⟩
      have hrm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hrm with h0 | h1 | h2
      · rcases hok with rfl | hne
        · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) := by omega
          rw [hteq]; simp
        · exact (hne h0).elim
      · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 6 := by omega
        rw [hteq]; cases allFaces <;> simp
      · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 12 := by omega
        rw [hteq]; simp
    · apply List.mem_append_left; apply List.mem_append_right
      by_cases ht1 : t = 3 * m
      · subst ht1
        rcases hok with rfl | hne
        · have hteq : domXL m i + 6 * ((3 * m : ℕ) : ℤ) = domXL m i + 18 * (m : ℤ) := by omega
          rw [hteq]; simp
        · omega
      · have ht2 : t = 3 * m + 1 := by omega
        subst ht2
        have hteq : domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i := by omega
        rw [hteq]; cases allFaces <;> simp
  have hv_bot_notched : ∀ t ≤ 3 * m + 1, t % 3 = 0 →
      vSeg (domXL m i + 6 * (t : ℤ)) 0 2 ∈ domVarSegsFrom true m i topH botD ∧
      vSeg (domXL m i + 6 * (t : ℤ)) 4 6 ∈ domVarSegsFrom true m i topH botD := by
    intro t ht h0
    by_cases htm : t < 3 * m
    · have hteq : domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) := by omega
      rw [hteq]
      constructor
      · simp only [domVarSegsFrom_eq]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
      · simp only [domVarSegsFrom_eq]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
    · have ht1 : t = 3 * m := by omega
      subst ht1
      have hteq : domXL m i + 6 * ((3 * m : ℕ) : ℤ) = domXL m i + 18 * (m : ℤ) := by omega
      rw [hteq]
      constructor
      · simp only [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right; simp
      · simp only [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right; simp
  have hpkt_top_true : ∀ q ≤ m,
      ∀ s ∈ rectSegs (domXL m i + 18 * (q : ℤ) + 5) (domXL m i + 18 * (q : ℤ) + 7) 14 16,
        s ∈ domVarSegsFrom true m i topH botD := fun q hq s hs => by
    simp only [domVarSegsFrom_eq]; simp only [↓reduceIte, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
      List.mem_append_left _ hs⟩)
  have hpkt_bot_true : ∀ q ≤ m,
      ∀ s ∈ rectSegs (domXL m i + 18 * (q : ℤ) - 1) (domXL m i + 18 * (q : ℤ) + 1) 2 4,
        s ∈ domVarSegsFrom true m i topH botD := fun q hq s hs => by
    simp only [domVarSegsFrom_eq]; simp only [↓reduceIte, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
      List.mem_append_right _ hs⟩)
  -- Helper: top vertical wall `[a, topH j]` when `a ∈ {12, 16}` (using base `[a, 18]` + leg ext)
  have hv_top_ext : ∀ (j : ℕ) (hj : j ≤ 3 * m) (x : ℤ) (a : ℤ) (ha : a ≤ 18),
      (x = domXL m i + 6 * (j : ℤ) ∨ x = domXL m i + 6 * (j : ℤ) + 6) →
      vSeg x a 18 ∈ domVarSegsFrom allFaces m i topH botD →
      ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ (topH j : ℝ) → ((x : ℝ), y) ∈ arrangement segs := by
    intro j hj x a ha hx hbase y hy1 hy2
    by_cases hy18 : y ≤ (18 : ℝ)
    · exact mem_arrangement_of_vSeg (hvar _ hbase) ha hy1 hy18
    · have hh : 18 < topH j := by
        have : (18 : ℝ) < (topH j : ℝ) := lt_of_not_ge hy18 |>.trans_le hy2
        exact_mod_cast this
      have hext_s : vSeg x 18 (topH j) ∈ domVarSegsFrom allFaces m i topH botD := by
        simp only [domVarSegsFrom_eq]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_left; apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
        simp only [hh, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact mem_arrangement_of_vSeg (hvar _ hext_s) hh.le (le_of_not_ge hy18) hy2
  have hv_bot_ext : ∀ (j : ℕ) (hj : j ≤ 3 * m) (x : ℤ) (b : ℤ) (hb : 0 ≤ b),
      (x = domXL m i + 6 * (j : ℤ) ∨ x = domXL m i + 6 * (j : ℤ) + 6) →
      vSeg x 0 b ∈ domVarSegsFrom allFaces m i topH botD →
      ∀ y : ℝ, (botD j : ℝ) ≤ y → y ≤ (b : ℝ) → ((x : ℝ), y) ∈ arrangement segs := by
    intro j hj x b hb hx hbase y hy1 hy2
    by_cases hy0 : ((0 : ℤ) : ℝ) ≤ y
    · exact mem_arrangement_of_vSeg (hvar _ hbase) hb hy0 hy2
    · have hd : botD j < 0 := by
        have : (botD j : ℝ) < ((0 : ℤ) : ℝ) := hy1.trans_lt (lt_of_not_ge hy0)
        exact_mod_cast this
      have hext_s : vSeg x (botD j) 0 ∈ domVarSegsFrom allFaces m i topH botD := by
        simp only [domVarSegsFrom_eq]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
        simp only [hd, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact mem_arrangement_of_vSeg (hvar _ hext_s) hd.le hy1 (le_of_not_ge hy0)
  have htopCap : ∀ j ≤ 3 * m,
      hSeg (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6) (topH j) ∈
        domVarSegsFrom allFaces m i topH botD := fun j hj => by
    simp only [domVarSegsFrom_eq]
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
  have hbotCap : ∀ j ≤ 3 * m,
      hSeg (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6) (botD j) ∈
        domVarSegsFrom allFaces m i topH botD := fun j hj => by
    simp only [domVarSegsFrom_eq]
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
  -- Helper: disjointness of any open sub-box inside a top/bot/R1/R3 region from `segs`
  have hdisj_box : ∀ {a b c d : ℤ},
      (∀ s ∈ segs, s ∉ domVarSegsFrom allFaces m i topH botD →
        Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2)) →
      (∀ s ∈ domVarSegsFrom allFaces m i topH botD,
        Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2)) →
      ∀ s ∈ segs, Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2) := by
    intro a b c d h1 h2 s hs
    by_cases hvs : s ∈ domVarSegsFrom allFaces m i topH botD
    · exact h2 s hvs
    · exact h1 s hs hvs
  have hdisj_union3 : ∀ {U₁ U₂ U₃ : Set (ℝ × ℝ)},
      (∀ s ∈ segs, Disjoint U₁ (Cslib.Orthogonal.segment s.1 s.2)) →
      (∀ s ∈ segs, Disjoint U₂ (Cslib.Orthogonal.segment s.1 s.2)) →
      (∀ s ∈ segs, Disjoint U₃ (Cslib.Orthogonal.segment s.1 s.2)) →
      ∀ s ∈ segs, Disjoint (U₁ ∪ U₂ ∪ U₃) (Cslib.Orthogonal.segment s.1 s.2) :=
    fun h1 h2 h3 s hs => ((h1 s hs).union_left (h2 s hs)).union_left (h3 s hs)
  -- Helper for disjointness of `intOpenRect a b c d` inside a top/bottom column `j` or `R₁`/`R₃`
  have hdisj_in_top : ∀ (j : ℕ) (hj : j ≤ 3 * m) {a b c d : ℤ},
      domXL m i + 6 * (j : ℤ) ≤ a → b ≤ domXL m i + 6 * (j : ℤ) + 6 →
      12 ≤ c → d ≤ topH j →
      (allFaces = true → ∀ q ≤ m,
        b ≤ domXL m i + 18 * (q : ℤ) + 5 ∨ domXL m i + 18 * (q : ℤ) + 7 ≤ a ∨
        d ≤ 14 ∨ 16 ≤ c) →
      ∀ s ∈ segs, Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2) := by
    intro j hj a b c d ha hb hc hd hpkt
    apply hdisj_box
    · intro s hs hnot
      apply Disjoint.mono_left _ ((hext s hs hnot).2.1 j hj)
      intro p hp
      exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast ha) hp.1.1,
          lt_of_lt_of_le hp.1.2 (by exact_mod_cast hb)⟩,
         ⟨lt_of_le_of_lt (by exact_mod_cast hc) hp.2.1,
          lt_of_lt_of_le hp.2.2 (by exact_mod_cast hd)⟩⟩
    · intro s hs
      apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ hs
      · intro s' hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · intro j' hj'
        by_cases hjeq : j' = j
        · subst hjeq; exact ⟨by omega, fun _ => by omega⟩
        · exact ⟨by omega, fun _ => by omega⟩
      · intro j' _; have := hbot j'; exact ⟨by omega, fun _ => by omega⟩
      · intro t _; exact ⟨by omega, by omega⟩
      · intro q hq
        cases hAF : allFaces
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [↓reduceIte]; have := hpkt hAF q hq; exact ⟨by omega, by omega⟩
  have hdisj_in_bot : ∀ (j : ℕ) (hj : j ≤ 3 * m) {a b c d : ℤ},
      domXL m i + 6 * (j : ℤ) ≤ a → b ≤ domXL m i + 6 * (j : ℤ) + 6 →
      botD j ≤ c → d ≤ 6 →
      (allFaces = true → ∀ q ≤ m,
        b ≤ domXL m i + 18 * (q : ℤ) - 1 ∨ domXL m i + 18 * (q : ℤ) + 1 ≤ a ∨
        d ≤ 2 ∨ 4 ≤ c) →
      ∀ s ∈ segs, Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2) := by
    intro j hj a b c d ha hb hc hd hpkt
    apply hdisj_box
    · intro s hs hnot
      apply Disjoint.mono_left _ ((hext s hs hnot).2.2 j hj)
      intro p hp
      exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast ha) hp.1.1,
          lt_of_lt_of_le hp.1.2 (by exact_mod_cast hb)⟩,
         ⟨lt_of_le_of_lt (by exact_mod_cast hc) hp.2.1,
          lt_of_lt_of_le hp.2.2 (by exact_mod_cast hd)⟩⟩
    · intro s hs
      apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ hs
      · intro s' hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · intro j' _; have := htop j'; exact ⟨by omega, fun _ => by omega⟩
      · intro j' hj'
        by_cases hjeq : j' = j
        · subst hjeq; exact ⟨by omega, fun _ => by omega⟩
        · exact ⟨by omega, fun _ => by omega⟩
      · intro t _; exact ⟨by omega, by omega⟩
      · intro q hq
        cases hAF : allFaces
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [↓reduceIte]; have := hpkt hAF q hq; exact ⟨by omega, by omega⟩
  have hdisj_in_side : ∀ {a b c d : ℤ},
      ((domX0 m i ≤ a ∧ b ≤ domXL m i) ∨ (domXR m i ≤ a ∧ b ≤ domXR m i + 6)) →
      ((0 ≤ c ∧ d ≤ 9) ∨ (9 ≤ c ∧ d ≤ 18)) →
      (allFaces = true →
        (∀ q ≤ m, b ≤ domXL m i + 18 * (q : ℤ) + 5 ∨ domXL m i + 18 * (q : ℤ) + 7 ≤ a ∨
          d ≤ 14 ∨ 16 ≤ c) ∧
        (∀ q ≤ m, b ≤ domXL m i + 18 * (q : ℤ) - 1 ∨ domXL m i + 18 * (q : ℤ) + 1 ≤ a ∨
          d ≤ 2 ∨ 4 ≤ c)) →
      ∀ s ∈ segs, Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2) := by
    intro a b c d hab hcd hpkt
    apply hdisj_box
    · intro s hs hnot
      apply Disjoint.mono_left _ (hext s hs hnot).1
      intro p hp
      exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast (by omega : domX0 m i ≤ a)) hp.1.1,
          lt_of_lt_of_le hp.1.2 (by exact_mod_cast (by omega : b ≤ domXR m i + 6))⟩,
         ⟨lt_of_le_of_lt (by exact_mod_cast (by omega : 0 ≤ c)) hp.2.1,
          lt_of_lt_of_le hp.2.2 (by exact_mod_cast (by omega : d ≤ 18))⟩⟩
    · intro s hs
      apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ hs
      · intro s' hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · intro j _; have := htop j; exact ⟨by omega, fun _ => by omega⟩
      · intro j _; have := hbot j; exact ⟨by omega, fun _ => by omega⟩
      · intro t _; exact ⟨by omega, by omega⟩
      · intro q hq
        cases hAF : allFaces
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by split_ifs <;> omega,
          by split_ifs <;> omega⟩
        · simp only [↓reduceIte]
          have hp := hpkt hAF
          exact ⟨by have := hp.1 q hq; omega, by have := hp.2 q hq; omega⟩
  have hf_vX0 : vSeg (domX0 m i) 0 18 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_vXR6 : vSeg (domXR m i + 6) 0 18 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hL0 : hSeg (domX0 m i) (domXL m i) 0 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hL9 : hSeg (domX0 m i) (domXL m i) 9 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hL18 : hSeg (domX0 m i) (domXL m i) 18 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hR0 : hSeg (domXR m i) (domXR m i + 6) 0 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hR9 : hSeg (domXR m i) (domXR m i + 6) 9 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hR18 : hSeg (domXR m i) (domXR m i + 6) 18 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hM6 : hSeg (domXL m i) (domXR m i) 6 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_hM12 : hSeg (domXL m i) (domXR m i) 12 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_vXL : vSeg (domXL m i) 6 12 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have hf_vXR : vSeg (domXR m i) 6 12 ∈ domVarSegsFrom allFaces m i topH botD := by
    simp [domVarSegsFrom_eq]
  have htop_un : ∀ t ≤ 3 * m + 1, (allFaces = false ∨ t % 3 ≠ 1) →
      ∀ x : ℤ, x = domXL m i + 6 * (t : ℤ) →
      vSeg x 12 18 ∈ domVarSegsFrom allFaces m i topH botD := fun t ht hok x hx =>
    hx ▸ hv_top_unnotched t ht hok
  have hbot_un : ∀ t ≤ 3 * m + 1, (allFaces = false ∨ t % 3 ≠ 0) →
      ∀ x : ℤ, x = domXL m i + 6 * (t : ℤ) →
      vSeg x 0 6 ∈ domVarSegsFrom allFaces m i topH botD := fun t ht hok x hx =>
    hx ▸ hv_bot_unnotched t ht hok
  have hpkt_top_h : ∀ q ≤ m, ∀ y : ℤ, (y = 14 ∨ y = 16) →
      hSeg (domXL m i + 18 * (q : ℤ) + 5) (domXL m i + 18 * (q : ℤ) + 7) y ∈
        domVarSegsFrom true m i topH botD := fun q hq y hy => by
    rcases hy with rfl | rfl
    · exact hpkt_top_true q hq _ (by simp [mem_rectSegs_iff])
    · exact hpkt_top_true q hq _ (by simp [mem_rectSegs_iff])
  have hpkt_top_v : ∀ q ≤ m, ∀ x : ℤ,
      (x = domXL m i + 18 * (q : ℤ) + 5 ∨ x = domXL m i + 18 * (q : ℤ) + 7) →
      vSeg x 14 16 ∈ domVarSegsFrom true m i topH botD := fun q hq x hx => by
    rcases hx with rfl | rfl
    · exact hpkt_top_true q hq _ (by simp [mem_rectSegs_iff])
    · exact hpkt_top_true q hq _ (by simp [mem_rectSegs_iff])
  have hpkt_bot_h : ∀ q ≤ m, ∀ y : ℤ, (y = 2 ∨ y = 4) →
      hSeg (domXL m i + 18 * (q : ℤ) - 1) (domXL m i + 18 * (q : ℤ) + 1) y ∈
        domVarSegsFrom true m i topH botD := fun q hq y hy => by
    rcases hy with rfl | rfl
    · exact hpkt_bot_true q hq _ (by simp [mem_rectSegs_iff])
    · exact hpkt_bot_true q hq _ (by simp [mem_rectSegs_iff])
  have hpkt_bot_v : ∀ q ≤ m, ∀ x : ℤ,
      (x = domXL m i + 18 * (q : ℤ) - 1 ∨ x = domXL m i + 18 * (q : ℤ) + 1) →
      vSeg x 2 4 ∈ domVarSegsFrom true m i topH botD := fun q hq x hx => by
    rcases hx with rfl | rfl
    · exact hpkt_bot_true q hq _ (by simp [mem_rectSegs_iff])
    · exact hpkt_bot_true q hq _ (by simp [mem_rectSegs_iff])
  -- Case split on the 6 cycle regions of `domCycleSpec`
  simp only [domCycleOpenFrom_eq, domCycleFaceFrom_eq, domCycleSpec_eq]
  by_cases h1 : u ≤ 3 * m
  · simp only [h1, ↓reduceIte]
    have htu := htop u
    have hB : ∀ x : ℝ, ((domXL m i + 6 * (u : ℤ) : ℤ) : ℝ) ≤ x →
        x ≤ ((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ) →
        (x, ((12 : ℤ) : ℝ)) ∈ arrangement segs :=
      fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hM12) (by omega)
        (le_trans (by exact_mod_cast (by omega : domXL m i ≤ domXL m i + 6 * (u : ℤ))) hx1)
        (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (u : ℤ) + 6 ≤ domXR m i)))
    have hT : ∀ x : ℝ, ((domXL m i + 6 * (u : ℤ) : ℤ) : ℝ) ≤ x →
        x ≤ ((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ) →
        (x, ((topH u : ℤ) : ℝ)) ∈ arrangement segs :=
      fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ (htopCap u h1)) (by omega) hx1 hx2
    cases hAF : allFaces
    · subst hAF
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hL := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ)) 12 (by omega) (Or.inl rfl)
        (htop_un u (by omega) (Or.inl rfl) _ rfl)
      have hR := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ) + 6) 12 (by omega) (Or.inr rfl)
        (htop_un (u + 1) (by omega) (Or.inl rfl) _ (by omega))
      have hdisj := hdisj_in_top u h1 le_rfl le_rfl le_rfl le_rfl (fun h => by simp at h)
      exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
        closure_intOpenRect (by omega) (by omega),
        fun _ => intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩
    · subst hAF
      have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · simp only [hm0, beq_self_eq_true, ↓reduceIte]
        have hL := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ)) 12 (by omega) (Or.inl rfl)
          (htop_un u (by omega) (Or.inr (by omega)) _ rfl)
        have hnt := hv_top_notched (u + 1) (by omega) (by omega)
        have hxe : domXL m i + 6 * ((u + 1 : ℕ) : ℤ) = domXL m i + 6 * (u : ℤ) + 6 := by omega
        rw [hxe] at hnt
        have hRb : ∀ y : ℝ, ((12 : ℤ) : ℝ) ≤ y → y ≤ ((14 : ℤ) : ℝ) →
            (((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hnt.1) (by omega) hy1 hy2
        have hRt := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ) + 6) 16 (by omega) (Or.inr rfl) hnt.2
        have hNv : ∀ y : ℝ, ((14 : ℤ) : ℝ) ≤ y → y ≤ ((16 : ℤ) : ℝ) →
            (((domXL m i + 6 * (u : ℤ) + 6 - 1 : ℤ) : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg
            (hvar _ (hpkt_top_v (u / 3) (by omega) _ (Or.inl (by omega)))) (by omega) hy1 hy2
        have hNb : ∀ x : ℝ, (((domXL m i + 6 * (u : ℤ) + 6 - 1 : ℤ) : ℝ)) ≤ x →
            x ≤ ((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ) →
            (x, ((14 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg
            (hvar _ (hpkt_top_h (u / 3) (by omega) 14 (Or.inl rfl))) (by omega)
            (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 5 ≤
              domXL m i + 6 * (u : ℤ) + 6 - 1)) hx1)
            (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (u : ℤ) + 6 ≤
              domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 7)))
        have hNt : ∀ x : ℝ, (((domXL m i + 6 * (u : ℤ) + 6 - 1 : ℤ) : ℝ)) ≤ x →
            x ≤ ((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ) →
            (x, ((16 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg
            (hvar _ (hpkt_top_h (u / 3) (by omega) 16 (Or.inr rfl))) (by omega)
            (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 5 ≤
              domXL m i + 6 * (u : ℤ) + 6 - 1)) hx1)
            (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (u : ℤ) + 6 ≤
              domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 7)))
        have hdisj : ∀ s ∈ segs, Disjoint
            (notchedRightOpen (domXL m i + 6 * (u : ℤ)) (domXL m i + 6 * (u : ℤ) + 6)
              12 (topH u) 14 16) (Cslib.Orthogonal.segment s.1 s.2) := hdisj_union3
          (hdisj_in_top u h1 le_rfl (by omega) le_rfl le_rfl (fun _ q _ => by omega))
          (hdisj_in_top u h1 le_rfl le_rfl le_rfl (by omega) (fun _ q _ => by omega))
          (hdisj_in_top u h1 le_rfl le_rfl (by omega) le_rfl (fun _ q _ => by omega))
        exact ⟨notchedRightOpen_mem_boundedOpenFaces (by omega) (by omega) (by omega) (by omega)
            hdisj hL hB hT hRb hRt hNv hNb hNt,
          closure_notchedRightOpen (by omega) (by omega) (by omega) (by omega),
          fun h => by simp at h⟩
      · simp only [hm1, show ¬(1 == 0) = true by decide, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        have hR := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ) + 6) 12 (by omega) (Or.inr rfl)
          (htop_un (u + 1) (by omega) (Or.inr (by omega)) _ (by omega))
        have hnt := hv_top_notched u (by omega) hm1
        have hLb : ∀ y : ℝ, ((12 : ℤ) : ℝ) ≤ y → y ≤ ((14 : ℤ) : ℝ) →
            (((domXL m i + 6 * (u : ℤ) : ℤ) : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hnt.1) (by omega) hy1 hy2
        have hLt := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ)) 16 (by omega) (Or.inl rfl) hnt.2
        have hNv : ∀ y : ℝ, ((14 : ℤ) : ℝ) ≤ y → y ≤ ((16 : ℤ) : ℝ) →
            (((domXL m i + 6 * (u : ℤ) + 1 : ℤ) : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg
            (hvar _ (hpkt_top_v (u / 3) (by omega) _ (Or.inr (by omega)))) (by omega) hy1 hy2
        have hNb : ∀ x : ℝ, ((domXL m i + 6 * (u : ℤ) : ℤ) : ℝ) ≤ x →
            x ≤ (((domXL m i + 6 * (u : ℤ) + 1 : ℤ) : ℝ)) →
            (x, ((14 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg
            (hvar _ (hpkt_top_h (u / 3) (by omega) 14 (Or.inl rfl))) (by omega)
            (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 5 ≤
              domXL m i + 6 * (u : ℤ))) hx1)
            (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (u : ℤ) + 1 ≤
              domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 7)))
        have hNt : ∀ x : ℝ, ((domXL m i + 6 * (u : ℤ) : ℤ) : ℝ) ≤ x →
            x ≤ (((domXL m i + 6 * (u : ℤ) + 1 : ℤ) : ℝ)) →
            (x, ((16 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg
            (hvar _ (hpkt_top_h (u / 3) (by omega) 16 (Or.inr rfl))) (by omega)
            (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 5 ≤
              domXL m i + 6 * (u : ℤ))) hx1)
            (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (u : ℤ) + 1 ≤
              domXL m i + 18 * ((u / 3 : ℕ) : ℤ) + 7)))
        have hdisj : ∀ s ∈ segs, Disjoint
            (notchedLeftOpen (domXL m i + 6 * (u : ℤ)) (domXL m i + 6 * (u : ℤ) + 6)
              12 (topH u) 14 16) (Cslib.Orthogonal.segment s.1 s.2) := hdisj_union3
          (hdisj_in_top u h1 (by omega) le_rfl le_rfl le_rfl (fun _ q _ => by omega))
          (hdisj_in_top u h1 le_rfl le_rfl le_rfl (by omega) (fun _ q _ => by omega))
          (hdisj_in_top u h1 le_rfl le_rfl (by omega) le_rfl (fun _ q _ => by omega))
        exact ⟨notchedLeftOpen_mem_boundedOpenFaces (by omega) (by omega) (by omega) (by omega)
            hdisj hR hB hT hLb hLt hNv hNb hNt,
          closure_notchedLeftOpen (by omega) (by omega) (by omega) (by omega),
          fun h => by simp at h⟩
      · simp only [hm2, show ¬(2 == 0) = true by decide, show ¬(2 == 1) = true by decide,
          Bool.false_eq_true, ↓reduceIte]
        have hL := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ)) 12 (by omega) (Or.inl rfl)
          (htop_un u (by omega) (Or.inr (by omega)) _ rfl)
        have hR := hv_top_ext u h1 (domXL m i + 6 * (u : ℤ) + 6) 12 (by omega) (Or.inr rfl)
          (htop_un (u + 1) (by omega) (Or.inr (by omega)) _ (by omega))
        have hdisj := hdisj_in_top u h1 le_rfl le_rfl le_rfl le_rfl (fun _ q _ => by omega)
        exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
          closure_intOpenRect (by omega) (by omega), fun h => by simp at h⟩
  · by_cases h2 : u = 3 * m + 1
    · -- `R₃ top = [xR, xR + 6] × [9, 18]`
      simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
      have hR : ∀ y : ℝ, ((9 : ℤ) : ℝ) ≤ y → y ≤ ((18 : ℤ) : ℝ) →
          (((domXR m i + 6 : ℤ) : ℝ), y) ∈ arrangement segs :=
        fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hf_vXR6) (by omega)
          (le_trans (by exact_mod_cast (by omega : (0 : ℤ) ≤ 9)) hy1) hy2
      have hB : ∀ x : ℝ, (domXR m i : ℝ) ≤ x → x ≤ ((domXR m i + 6 : ℤ) : ℝ) →
          (x, ((9 : ℤ) : ℝ)) ∈ arrangement segs :=
        fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hR9) (by omega) hx1 hx2
      have hT : ∀ x : ℝ, (domXR m i : ℝ) ≤ x → x ≤ ((domXR m i + 6 : ℤ) : ℝ) →
          (x, ((18 : ℤ) : ℝ)) ∈ arrangement segs :=
        fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hR18) (by omega) hx1 hx2
      cases hAF : allFaces
      · subst hAF
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hL : ∀ y : ℝ, ((9 : ℤ) : ℝ) ≤ y → y ≤ ((18 : ℤ) : ℝ) →
            ((domXR m i : ℝ), y) ∈ arrangement segs := by
          intro y hy1 hy2
          by_cases hy12 : y ≤ ((12 : ℤ) : ℝ)
          · exact mem_arrangement_of_vSeg (hvar _ hf_vXR) (by omega)
              (le_trans (by exact_mod_cast (by omega : (6 : ℤ) ≤ 9)) hy1) hy12
          · exact mem_arrangement_of_vSeg
              (hvar _ (htop_un (3 * m + 1) le_rfl (Or.inl rfl) _ (by omega)))
              (by omega) (le_of_not_ge hy12) hy2
        have hdisj := hdisj_in_side (Or.inr ⟨le_rfl, le_rfl⟩) (Or.inr ⟨le_rfl, le_rfl⟩)
          (fun h => by simp at h)
        exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
          closure_intOpenRect (by omega) (by omega),
          fun _ => intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩
      · subst hAF
        simp only [↓reduceIte]
        have hnt := hv_top_notched (3 * m + 1) le_rfl (by omega)
        rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega] at hnt
        have hLb : ∀ y : ℝ, ((9 : ℤ) : ℝ) ≤ y → y ≤ ((14 : ℤ) : ℝ) →
            ((domXR m i : ℝ), y) ∈ arrangement segs := by
          intro y hy1 hy2
          by_cases hy12 : y ≤ ((12 : ℤ) : ℝ)
          · exact mem_arrangement_of_vSeg (hvar _ hf_vXR) (by omega)
              (le_trans (by exact_mod_cast (by omega : (6 : ℤ) ≤ 9)) hy1) hy12
          · exact mem_arrangement_of_vSeg (hvar _ hnt.1) (by omega) (le_of_not_ge hy12) hy2
        have hLt : ∀ y : ℝ, ((16 : ℤ) : ℝ) ≤ y → y ≤ ((18 : ℤ) : ℝ) →
            ((domXR m i : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hnt.2) (by omega) hy1 hy2
        have hNv : ∀ y : ℝ, ((14 : ℤ) : ℝ) ≤ y → y ≤ ((16 : ℤ) : ℝ) →
            (((domXR m i + 1 : ℤ) : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg
            (hvar _ (hpkt_top_v m le_rfl _ (Or.inr (by omega)))) (by omega) hy1 hy2
        have hNb : ∀ x : ℝ, (domXR m i : ℝ) ≤ x → x ≤ (((domXR m i + 1 : ℤ) : ℝ)) →
            (x, ((14 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg
            (hvar _ (hpkt_top_h m le_rfl 14 (Or.inl rfl))) (by omega)
            (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * (m : ℤ) + 5 ≤ domXR m i))
              hx1)
            (le_trans hx2 (by exact_mod_cast (by omega : domXR m i + 1 ≤
              domXL m i + 18 * (m : ℤ) + 7)))
        have hNt : ∀ x : ℝ, (domXR m i : ℝ) ≤ x → x ≤ (((domXR m i + 1 : ℤ) : ℝ)) →
            (x, ((16 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg
            (hvar _ (hpkt_top_h m le_rfl 16 (Or.inr rfl))) (by omega)
            (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * (m : ℤ) + 5 ≤ domXR m i))
              hx1)
            (le_trans hx2 (by exact_mod_cast (by omega : domXR m i + 1 ≤
              domXL m i + 18 * (m : ℤ) + 7)))
        have hdisj : ∀ s ∈ segs, Disjoint
            (notchedLeftOpen (domXR m i) (domXR m i + 6) 9 18 14 16)
            (Cslib.Orthogonal.segment s.1 s.2) := hdisj_union3
          (hdisj_in_side (Or.inr ⟨by omega, le_rfl⟩) (Or.inr ⟨le_rfl, le_rfl⟩)
            (fun _ => ⟨fun q hq => by omega, fun q _ => by omega⟩))
          (hdisj_in_side (Or.inr ⟨le_rfl, le_rfl⟩) (Or.inr ⟨le_rfl, by omega⟩)
            (fun _ => ⟨fun q _ => by omega, fun q _ => by omega⟩))
          (hdisj_in_side (Or.inr ⟨le_rfl, le_rfl⟩) (Or.inr ⟨by omega, le_rfl⟩)
            (fun _ => ⟨fun q _ => by omega, fun q _ => by omega⟩))
        exact ⟨notchedLeftOpen_mem_boundedOpenFaces (by omega) (by omega) (by omega) (by omega)
            hdisj hR hB hT hLb hLt hNv hNb hNt,
          closure_notchedLeftOpen (by omega) (by omega) (by omega) (by omega),
          fun h => by simp at h⟩
    · by_cases h3 : u = 3 * m + 2
      · -- `R₃ bot = [xR, xR + 6] × [0, 9]` (always plain rect!)
        simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        have hL : ∀ y : ℝ, ((0 : ℤ) : ℝ) ≤ y → y ≤ ((9 : ℤ) : ℝ) →
            ((domXR m i : ℝ), y) ∈ arrangement segs := by
          intro y hy1 hy2
          by_cases hy6 : y ≤ ((6 : ℤ) : ℝ)
          · exact mem_arrangement_of_vSeg
              (hvar _ (hbot_un (3 * m + 1) le_rfl (Or.inr (by omega)) _ (by omega)))
              (by omega) hy1 hy6
          · exact mem_arrangement_of_vSeg (hvar _ hf_vXR) (by omega)
              (le_of_not_ge hy6) (le_trans hy2 (by exact_mod_cast (by omega : (9 : ℤ) ≤ 12)))
        have hR : ∀ y : ℝ, ((0 : ℤ) : ℝ) ≤ y → y ≤ ((9 : ℤ) : ℝ) →
            (((domXR m i + 6 : ℤ) : ℝ), y) ∈ arrangement segs :=
          fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hf_vXR6) (by omega)
            hy1 (le_trans hy2 (by exact_mod_cast (by omega : (9 : ℤ) ≤ 18)))
        have hB : ∀ x : ℝ, (domXR m i : ℝ) ≤ x → x ≤ ((domXR m i + 6 : ℤ) : ℝ) →
            (x, ((0 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hR0) (by omega) hx1 hx2
        have hT : ∀ x : ℝ, (domXR m i : ℝ) ≤ x → x ≤ ((domXR m i + 6 : ℤ) : ℝ) →
            (x, ((9 : ℤ) : ℝ)) ∈ arrangement segs :=
          fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hR9) (by omega) hx1 hx2
        have hdisj := hdisj_in_side (Or.inr ⟨le_rfl, le_rfl⟩) (Or.inl ⟨le_rfl, le_rfl⟩)
          (fun _ => ⟨fun q _ => by omega, fun q hq => by omega⟩)
        exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
          closure_intOpenRect (by omega) (by omega),
          fun _ => intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩
      · by_cases h4 : u ≤ 6 * m + 3
        · -- Bottom face `j = 6*m + 3 - u`
          simp only [h1, h2, h3, h4, ↓reduceIte]
          set j := 6 * m + 3 - u
          have hj : j ≤ 3 * m := by omega
          have hbd := hbot j
          have hT : ∀ x : ℝ, ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ x →
              x ≤ ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) →
              (x, ((6 : ℤ) : ℝ)) ∈ arrangement segs :=
            fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hM6) (by omega)
              (le_trans (by exact_mod_cast (by omega : domXL m i ≤ domXL m i + 6 * (j : ℤ))) hx1)
              (le_trans hx2 (by exact_mod_cast (by omega :
                domXL m i + 6 * (j : ℤ) + 6 ≤ domXR m i)))
          have hB : ∀ x : ℝ, ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ x →
              x ≤ ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) →
              (x, ((botD j : ℤ) : ℝ)) ∈ arrangement segs :=
            fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ (hbotCap j hj)) (by omega) hx1 hx2
          cases hAF : allFaces
          · subst hAF
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hL := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ)) 6 (by omega) (Or.inl rfl)
              (hbot_un j (by omega) (Or.inl rfl) _ rfl)
            have hR := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ) + 6) 6 (by omega) (Or.inr rfl)
              (hbot_un (j + 1) (by omega) (Or.inl rfl) _ (by omega))
            have hdisj := hdisj_in_bot j hj le_rfl le_rfl le_rfl le_rfl
              (fun h => by simp at h)
            exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
              closure_intOpenRect (by omega) (by omega),
              fun _ => intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩
          · subst hAF
            have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
            rcases hmod with hm0 | hm1 | hm2
            · simp only [hm0, beq_self_eq_true, ↓reduceIte]
              have hR := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ) + 6) 6 (by omega) (Or.inr rfl)
                (hbot_un (j + 1) (by omega) (Or.inr (by omega)) _ (by omega))
              have hnt := hv_bot_notched j (by omega) hm0
              have hLb := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ)) 2 (by omega) (Or.inl rfl) hnt.1
              have hLt : ∀ y : ℝ, ((4 : ℤ) : ℝ) ≤ y → y ≤ ((6 : ℤ) : ℝ) →
                  (((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ), y) ∈ arrangement segs :=
                fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hnt.2) (by omega) hy1 hy2
              have hNv : ∀ y : ℝ, ((2 : ℤ) : ℝ) ≤ y → y ≤ ((4 : ℤ) : ℝ) →
                  (((domXL m i + 6 * (j : ℤ) + 1 : ℤ) : ℝ), y) ∈ arrangement segs :=
                fun y hy1 hy2 => mem_arrangement_of_vSeg
                  (hvar _ (hpkt_bot_v (j / 3) (by omega) _ (Or.inr (by omega)))) (by omega) hy1 hy2
              have hNb : ∀ x : ℝ, ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ x →
                  x ≤ (((domXL m i + 6 * (j : ℤ) + 1 : ℤ) : ℝ)) →
                  (x, ((2 : ℤ) : ℝ)) ∈ arrangement segs :=
                fun x hx1 hx2 => mem_arrangement_of_hSeg
                  (hvar _ (hpkt_bot_h (j / 3) (by omega) 2 (Or.inl rfl))) (by omega)
                  (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * ((j / 3 : ℕ) : ℤ) - 1 ≤
                    domXL m i + 6 * (j : ℤ))) hx1)
                  (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (j : ℤ) + 1 ≤
                    domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 1)))
              have hNt : ∀ x : ℝ, ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ x →
                  x ≤ (((domXL m i + 6 * (j : ℤ) + 1 : ℤ) : ℝ)) →
                  (x, ((4 : ℤ) : ℝ)) ∈ arrangement segs :=
                fun x hx1 hx2 => mem_arrangement_of_hSeg
                  (hvar _ (hpkt_bot_h (j / 3) (by omega) 4 (Or.inr rfl))) (by omega)
                  (le_trans (by exact_mod_cast (by omega : domXL m i + 18 * ((j / 3 : ℕ) : ℤ) - 1 ≤
                    domXL m i + 6 * (j : ℤ))) hx1)
                  (le_trans hx2 (by exact_mod_cast (by omega : domXL m i + 6 * (j : ℤ) + 1 ≤
                    domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 1)))
              have hdisj : ∀ s ∈ segs, Disjoint
                  (notchedLeftOpen (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6)
                    (botD j) 6 2 4) (Cslib.Orthogonal.segment s.1 s.2) := hdisj_union3
                (hdisj_in_bot j hj (by omega) le_rfl le_rfl le_rfl (fun _ q _ => by omega))
                (hdisj_in_bot j hj le_rfl le_rfl le_rfl (by omega) (fun _ q _ => by omega))
                (hdisj_in_bot j hj le_rfl le_rfl (by omega) le_rfl (fun _ q _ => by omega))
              exact ⟨notchedLeftOpen_mem_boundedOpenFaces (by omega) (by omega) (by omega)
                (by omega) hdisj hR hB hT hLb hLt hNv hNb hNt,
                closure_notchedLeftOpen (by omega) (by omega) (by omega) (by omega),
                fun h => by simp at h⟩
            · simp only [hm1, show ¬(1 == 0) = true by decide, show ¬(1 == 2) = true by decide,
                Bool.false_eq_true, ↓reduceIte]
              have hL := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ)) 6 (by omega) (Or.inl rfl)
                (hbot_un j (by omega) (Or.inr (by omega)) _ rfl)
              have hR := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ) + 6) 6 (by omega) (Or.inr rfl)
                (hbot_un (j + 1) (by omega) (Or.inr (by omega)) _ (by omega))
              have hdisj := hdisj_in_bot j hj le_rfl le_rfl le_rfl le_rfl (fun _ q _ => by omega)
              exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
                closure_intOpenRect (by omega) (by omega), fun h => by simp at h⟩
            · simp only [hm2, show ¬(2 == 0) = true by decide, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              have hL := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ)) 6 (by omega) (Or.inl rfl)
                (hbot_un j (by omega) (Or.inr (by omega)) _ rfl)
              have hnt := hv_bot_notched (j + 1) (by omega) (by omega)
              have hxe : domXL m i + 6 * ((j + 1 : ℕ) : ℤ) = domXL m i + 6 * (j : ℤ) + 6 := by omega
              rw [hxe] at hnt
              have hRb := hv_bot_ext j hj (domXL m i + 6 * (j : ℤ) + 6) 2 (by omega) (Or.inr rfl)
                hnt.1
              have hRt : ∀ y : ℝ, ((4 : ℤ) : ℝ) ≤ y → y ≤ ((6 : ℤ) : ℝ) →
                  (((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ), y) ∈ arrangement segs :=
                fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hnt.2) (by omega) hy1 hy2
              have hNv : ∀ y : ℝ, ((2 : ℤ) : ℝ) ≤ y → y ≤ ((4 : ℤ) : ℝ) →
                  (((domXL m i + 6 * (j : ℤ) + 6 - 1 : ℤ) : ℝ), y) ∈ arrangement segs :=
                fun y hy1 hy2 => mem_arrangement_of_vSeg
                  (hvar _ (hpkt_bot_v ((j + 1) / 3) (by omega) _ (Or.inl (by omega))))
                  (by omega) hy1 hy2
              have hNb : ∀ x : ℝ, (((domXL m i + 6 * (j : ℤ) + 6 - 1 : ℤ) : ℝ)) ≤ x →
                  x ≤ ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) →
                  (x, ((2 : ℤ) : ℝ)) ∈ arrangement segs :=
                fun x hx1 hx2 => mem_arrangement_of_hSeg
                  (hvar _ (hpkt_bot_h ((j + 1) / 3) (by omega) 2 (Or.inl rfl))) (by omega)
                  (le_trans (by exact_mod_cast (by omega :
                    domXL m i + 18 * (((j + 1) / 3 : ℕ) : ℤ) - 1 ≤
                    domXL m i + 6 * (j : ℤ) + 6 - 1)) hx1)
                  (le_trans hx2 (by exact_mod_cast (by omega :
                    domXL m i + 6 * (j : ℤ) + 6 ≤
                    domXL m i + 18 * (((j + 1) / 3 : ℕ) : ℤ) + 1)))
              have hNt : ∀ x : ℝ, (((domXL m i + 6 * (j : ℤ) + 6 - 1 : ℤ) : ℝ)) ≤ x →
                  x ≤ ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) →
                  (x, ((4 : ℤ) : ℝ)) ∈ arrangement segs :=
                fun x hx1 hx2 => mem_arrangement_of_hSeg
                  (hvar _ (hpkt_bot_h ((j + 1) / 3) (by omega) 4 (Or.inr rfl))) (by omega)
                  (le_trans (by exact_mod_cast (by omega :
                    domXL m i + 18 * (((j + 1) / 3 : ℕ) : ℤ) - 1 ≤
                    domXL m i + 6 * (j : ℤ) + 6 - 1)) hx1)
                  (le_trans hx2 (by exact_mod_cast (by omega :
                    domXL m i + 6 * (j : ℤ) + 6 ≤
                    domXL m i + 18 * (((j + 1) / 3 : ℕ) : ℤ) + 1)))
              have hdisj : ∀ s ∈ segs, Disjoint
                  (notchedRightOpen (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6)
                    (botD j) 6 2 4) (Cslib.Orthogonal.segment s.1 s.2) := hdisj_union3
                (hdisj_in_bot j hj le_rfl (by omega) le_rfl le_rfl (fun _ q _ => by omega))
                (hdisj_in_bot j hj le_rfl le_rfl le_rfl (by omega) (fun _ q _ => by omega))
                (hdisj_in_bot j hj le_rfl le_rfl (by omega) le_rfl (fun _ q _ => by omega))
              exact ⟨notchedRightOpen_mem_boundedOpenFaces (by omega) (by omega) (by omega)
                (by omega) hdisj hL hB hT hRb hRt hNv hNb hNt,
                closure_notchedRightOpen (by omega) (by omega) (by omega) (by omega),
                fun h => by simp at h⟩
        · by_cases h5 : u = 6 * m + 4
          · -- `R₁ bot = [x0, xL] × [0, 9]`
            simp only [h1, h2, h3, h4, ↓reduceIte]; simp only [h5, ↓reduceIte]
            have hL : ∀ y : ℝ, ((0 : ℤ) : ℝ) ≤ y → y ≤ ((9 : ℤ) : ℝ) →
                ((domX0 m i : ℝ), y) ∈ arrangement segs :=
              fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hf_vX0) (by omega)
                hy1 (le_trans hy2 (by exact_mod_cast (by omega : (9 : ℤ) ≤ 18)))
            have hB : ∀ x : ℝ, (domX0 m i : ℝ) ≤ x → x ≤ (domXL m i : ℝ) →
                (x, ((0 : ℤ) : ℝ)) ∈ arrangement segs :=
              fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hL0) (by omega) hx1 hx2
            have hT : ∀ x : ℝ, (domX0 m i : ℝ) ≤ x → x ≤ (domXL m i : ℝ) →
                (x, ((9 : ℤ) : ℝ)) ∈ arrangement segs :=
              fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hL9) (by omega) hx1 hx2
            cases hAF : allFaces
            · subst hAF
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hR : ∀ y : ℝ, ((0 : ℤ) : ℝ) ≤ y → y ≤ ((9 : ℤ) : ℝ) →
                  ((domXL m i : ℝ), y) ∈ arrangement segs := by
                intro y hy1 hy2
                by_cases hy6 : y ≤ ((6 : ℤ) : ℝ)
                · exact mem_arrangement_of_vSeg
                    (hvar _ (hbot_un 0 (by omega) (Or.inl rfl) _ (by omega))) (by omega) hy1 hy6
                · exact mem_arrangement_of_vSeg (hvar _ hf_vXL) (by omega)
                    (le_of_not_ge hy6) (le_trans hy2 (by exact_mod_cast (by omega : (9 : ℤ) ≤ 12)))
              have hdisj := hdisj_in_side (Or.inl ⟨le_rfl, le_rfl⟩) (Or.inl ⟨le_rfl, le_rfl⟩)
                (fun h => by simp at h)
              exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
                closure_intOpenRect (by omega) (by omega),
                fun _ => intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩
            · subst hAF
              simp only [↓reduceIte]
              have hnt := hv_bot_notched 0 (by omega) rfl
              simp only [Nat.cast_zero, mul_zero, add_zero] at hnt
              have hRb : ∀ y : ℝ, ((0 : ℤ) : ℝ) ≤ y → y ≤ ((2 : ℤ) : ℝ) →
                  ((domXL m i : ℝ), y) ∈ arrangement segs :=
                fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hnt.1) (by omega) hy1 hy2
              have hRt : ∀ y : ℝ, ((4 : ℤ) : ℝ) ≤ y → y ≤ ((9 : ℤ) : ℝ) →
                  ((domXL m i : ℝ), y) ∈ arrangement segs := by
                intro y hy1 hy2
                by_cases hy6 : y ≤ ((6 : ℤ) : ℝ)
                · exact mem_arrangement_of_vSeg (hvar _ hnt.2) (by omega) hy1 hy6
                · exact mem_arrangement_of_vSeg (hvar _ hf_vXL) (by omega)
                    (le_of_not_ge hy6) (le_trans hy2 (by exact_mod_cast (by omega : (9 : ℤ) ≤ 12)))
              have hNv : ∀ y : ℝ, ((2 : ℤ) : ℝ) ≤ y → y ≤ ((4 : ℤ) : ℝ) →
                  (((domXL m i - 1 : ℤ) : ℝ), y) ∈ arrangement segs :=
                fun y hy1 hy2 => mem_arrangement_of_vSeg
                  (hvar _ (hpkt_bot_v 0 (by omega) _ (Or.inl (by omega)))) (by omega) hy1 hy2
              have hNb : ∀ x : ℝ, (((domXL m i - 1 : ℤ) : ℝ)) ≤ x → x ≤ (domXL m i : ℝ) →
                  (x, ((2 : ℤ) : ℝ)) ∈ arrangement segs :=
                fun x hx1 hx2 => mem_arrangement_of_hSeg
                  (hvar _ (hpkt_bot_h 0 (by omega) 2 (Or.inl rfl))) (by omega)
                  (le_trans (by exact_mod_cast (by omega :
                    domXL m i + 18 * ((0 : ℕ) : ℤ) - 1 ≤ domXL m i - 1)) hx1)
                  (le_trans hx2 (by exact_mod_cast (by omega :
                    domXL m i ≤ domXL m i + 18 * ((0 : ℕ) : ℤ) + 1)))
              have hNt : ∀ x : ℝ, (((domXL m i - 1 : ℤ) : ℝ)) ≤ x → x ≤ (domXL m i : ℝ) →
                  (x, ((4 : ℤ) : ℝ)) ∈ arrangement segs :=
                fun x hx1 hx2 => mem_arrangement_of_hSeg
                  (hvar _ (hpkt_bot_h 0 (by omega) 4 (Or.inr rfl))) (by omega)
                  (le_trans (by exact_mod_cast (by omega :
                    domXL m i + 18 * ((0 : ℕ) : ℤ) - 1 ≤ domXL m i - 1)) hx1)
                  (le_trans hx2 (by exact_mod_cast (by omega :
                    domXL m i ≤ domXL m i + 18 * ((0 : ℕ) : ℤ) + 1)))
              have hdisj : ∀ s ∈ segs, Disjoint
                  (notchedRightOpen (domX0 m i) (domXL m i) 0 9 2 4)
                  (Cslib.Orthogonal.segment s.1 s.2) := hdisj_union3
                (hdisj_in_side (Or.inl ⟨le_rfl, by omega⟩) (Or.inl ⟨le_rfl, le_rfl⟩)
                  (fun _ => ⟨fun q _ => by omega, fun q _ => by omega⟩))
                (hdisj_in_side (Or.inl ⟨le_rfl, le_rfl⟩) (Or.inl ⟨le_rfl, by omega⟩)
                  (fun _ => ⟨fun q _ => by omega, fun q _ => by omega⟩))
                (hdisj_in_side (Or.inl ⟨le_rfl, le_rfl⟩) (Or.inl ⟨by omega, le_rfl⟩)
                  (fun _ => ⟨fun q _ => by omega, fun q _ => by omega⟩))
              exact ⟨notchedRightOpen_mem_boundedOpenFaces (by omega) (by omega) (by omega)
                (by omega) hdisj hL hB hT hRb hRt hNv hNb hNt,
                closure_notchedRightOpen (by omega) (by omega) (by omega) (by omega),
                fun h => by simp at h⟩
          · -- `R₁ top = [x0, xL] × [9, 18]` (always plain rect!)
            simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            have hL : ∀ y : ℝ, ((9 : ℤ) : ℝ) ≤ y → y ≤ ((18 : ℤ) : ℝ) →
                ((domX0 m i : ℝ), y) ∈ arrangement segs :=
              fun y hy1 hy2 => mem_arrangement_of_vSeg (hvar _ hf_vX0) (by omega)
                (le_trans (by exact_mod_cast (by omega : (0 : ℤ) ≤ 9)) hy1) hy2
            have hR : ∀ y : ℝ, ((9 : ℤ) : ℝ) ≤ y → y ≤ ((18 : ℤ) : ℝ) →
                ((domXL m i : ℝ), y) ∈ arrangement segs := by
              intro y hy1 hy2
              by_cases hy12 : y ≤ ((12 : ℤ) : ℝ)
              · exact mem_arrangement_of_vSeg (hvar _ hf_vXL) (by omega)
                  (le_trans (by exact_mod_cast (by omega : (6 : ℤ) ≤ 9)) hy1) hy12
              · exact mem_arrangement_of_vSeg
                  (hvar _ (htop_un 0 (by omega) (Or.inr (by omega)) _ (by omega)))
                  (by omega) (le_of_not_ge hy12) hy2
            have hB : ∀ x : ℝ, (domX0 m i : ℝ) ≤ x → x ≤ (domXL m i : ℝ) →
                (x, ((9 : ℤ) : ℝ)) ∈ arrangement segs :=
              fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hL9) (by omega) hx1 hx2
            have hT : ∀ x : ℝ, (domX0 m i : ℝ) ≤ x → x ≤ (domXL m i : ℝ) →
                (x, ((18 : ℤ) : ℝ)) ∈ arrangement segs :=
              fun x hx1 hx2 => mem_arrangement_of_hSeg (hvar _ hf_hL18) (by omega) hx1 hx2
            have hdisj := hdisj_in_side (Or.inl ⟨le_rfl, le_rfl⟩) (Or.inr ⟨le_rfl, le_rfl⟩)
              (fun _ => ⟨fun q _ => by omega, fun q _ => by omega⟩)
            exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
              closure_intOpenRect (by omega) (by omega),
              fun _ => intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩

theorem domCycleFace_mem_standalone {allFaces : Bool} {m u : ℕ} (hm : 1 ≤ m) (hu : u < 6 * m + 6) :
    domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0) u ∈
      boundedFaces (domStandaloneVarSegs allFaces m) ∧
    (allFaces = false → domCycleFaceFrom false m 0 (fun _ => 18) (fun _ => 0) u ∈
      rectFaces (domStandaloneVarSegs false m)) := by
  obtain ⟨hop, hcl, hrec⟩ := domCycleFace_mem_of_embedded (domVarEmbedded_standalone hm) hu
  exact ⟨⟨_, hop, hcl⟩, fun h => by subst h; exact hrec rfl⟩

theorem domCycleFace_mem {allFaces : Bool} {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i u : ℕ} (hi : i < φ.numVars) (hu : u < 6 * φ.clauses.length + 6) :
    domCycleFace allFaces φ i u ∈ boundedFaces (domSubdivision allFaces φ) ∧
    (allFaces = false → domCycleFace false φ i u ∈ rectFaces (domSubdivision false φ)) := by
  obtain ⟨hop, hcl, hrec⟩ := domCycleFace_mem_of_embedded (domVarEmbedded_subdivision hval hi) hu
  exact ⟨⟨_, hop, hcl⟩, fun h => by subst h; exact hrec rfl⟩

/-- Every clause rectangle `r_c` is a rectangular bounded face of `domSubdivision allFaces φ`. -/
theorem domClauseRect_mem (allFaces : Bool) {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) :
    domClauseOpen φ c ∈ boundedOpenFaces (domSubdivision allFaces φ) ∧
    domClauseRect φ c ∈ rectFaces (domSubdivision allFaces φ) := by
  have hm := hval.2.1
  have hcv := hval.2.2.2.1 c hc
  have hch := hcv.2.2.2
  set m := φ.clauses.length
  set x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
  set x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
  have hx13 : x1 < x3 := by
    have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
    have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
    dsimp only [x1, x3]; simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
  have hmem_c : ∀ s ∈ domClauseSegs φ c, s ∈ domSubdivision allFaces φ := fun s hs =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hs⟩)
  have hdisj_all : ∀ {y₁ y₂ : ℤ},
      (c.side = true → y₁ = 18 + 6 * (c.height : ℤ) ∧ y₂ = 21 + 6 * (c.height : ℤ)) →
      (c.side = false → y₁ = -(6 * (c.height : ℤ)) - 3 ∧ y₂ = -(6 * (c.height : ℤ))) →
      ∀ s ∈ domSubdivision allFaces φ,
        Disjoint (intOpenRect x1 x3 y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
    intro y₁ y₂ hyt hyf s hs
    simp only [domSubdivision_eq, List.mem_append, List.mem_flatMap, List.mem_range] at hs
    rcases hs with ⟨i, hi, his⟩ | ⟨c', hc', hc's⟩
    · -- Disjoint from every variable segment of variable `i`
      have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
      have hxl : domXL m i = domX0 m i + 6 := rfl
      have hleg_out : ∀ (side : Bool) (j : ℕ) (hpos : 0 < domLegHeight φ side i j),
          side = c.side →
          domLegHeight φ side i j ≤ c.height ∨
          domXL m i + 6 * (j : ℤ) + 6 ≤ x1 ∨ x3 ≤ domXL m i + 6 * (j : ℤ) := by
        intro side j hpos hsd
        subst hsd
        obtain ⟨c', hc', hcs', ht', hidx', hheq⟩ := exists_clause_of_domLegHeight_pos hval hpos
        by_cases hle : c'.height ≤ c.height
        · left; omega
        · right
          have hnc := rp3_clause_nonCrossing_port hval hc hc' hcs'.symm (by omega) ht'
          rcases hnc with hvlt | ⟨rfl, hplt⟩ | ⟨rfl, hpgt⟩ | hvgt
          · left
            have hltX := domX0_lt_of_lt (m := m) hvlt
            have hjle := domFaceIdx_le (portRank_lt_length hval hc' i) c'.side (domClausePol c' i)
            rw [hcs', hidx'] at hjle
            dsimp only [x1]; simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX ⊢; omega
          · left
            have hfl := domFaceIdx_lt_of_lt (side := c.side)
              (pol₁ := domClausePol c' c.v1) (pol₂ := c.p1) hplt
            rw [hidx'] at hfl; dsimp only [x1]; omega
          · right
            have hfl := domFaceIdx_lt_of_lt (side := c.side)
              (pol₁ := c.p3) (pol₂ := domClausePol c' c.v3) hpgt
            rw [hidx'] at hfl; dsimp only [x3]; omega
          · right
            have hltX := domX0_lt_of_lt (m := m) hvgt
            have h3le := domFaceIdx_le (portRank_lt_length hval hc c.v3) c.side c.p3
            dsimp only [x3]; simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX ⊢; omega
      change s ∈ domVarSegsFrom allFaces m i (domTopY φ i) (domBotY φ i) at his
      apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ his
      · intro s' hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        cases hcs : c.side
        · have hy := hyf hcs
          rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · have hy := hyt hcs
          rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · intro j _
        cases hcs : c.side
        · have := hyf hcs; have := domTopY_ge_18 φ i j; exact ⟨by omega, fun _ => by omega⟩
        · have := hyt hcs
          by_cases h0 : domLegHeight φ true i j = 0
          · simp only [domTopY_eq]; rw [h0]; exact ⟨by omega, fun _ => by omega⟩
          · rcases hleg_out true j (by omega) hcs.symm with h | h | h <;>
              (simp only [domTopY_eq]; exact ⟨by omega, fun _ => by omega⟩)
      · intro j _
        cases hcs : c.side
        · have := hyf hcs
          by_cases h0 : domLegHeight φ false i j = 0
          · simp only [domBotY_eq]; rw [h0]; exact ⟨by omega, fun _ => by omega⟩
          · rcases hleg_out false j (by omega) hcs.symm with h | h | h <;>
              (simp only [domBotY_eq]; exact ⟨by omega, fun _ => by omega⟩)
        · have := hyt hcs; have := domBotY_le_0 φ i j; exact ⟨by omega, fun _ => by omega⟩
      · intro t _
        cases hcs : c.side
        · have := hyf hcs; exact ⟨by omega, by omega⟩
        · have := hyt hcs; exact ⟨by omega, by omega⟩
      · intro q _
        cases hAF : allFaces <;> cases hcs : c.side <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · have := hyf hcs; exact ⟨by omega, by omega⟩
        · have := hyt hcs; exact ⟨by omega, by omega⟩
        · have := hyf hcs; exact ⟨by omega, by omega⟩
        · have := hyt hcs; exact ⟨by omega, by omega⟩
    · -- Disjoint from clause `c'`
      have hcv' := hval.2.2.2.1 c' hc'
      have hx13' : domXL m c'.v1 + 6 * (domFaceIdx c'.side (portRank φ c'.v1 c') c'.p1 : ℤ) <
          domXL m c'.v3 + 6 * (domFaceIdx c'.side (portRank φ c'.v3 c') c'.p3 : ℤ) + 6 := by
        have h1 := domFaceIdx_le (portRank_lt_length hval hc' c'.v1) c'.side c'.p1
        have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv'.1 hcv'.2.1)
        simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
      have hsame : c' ≠ c → c'.side = c.side → c'.height = c.height →
          domXL m c'.v3 + 6 * (domFaceIdx c'.side (portRank φ c'.v3 c') c'.p3 : ℤ) + 6 ≤ x1 ∨
          x3 ≤ domXL m c'.v1 + 6 * (domFaceIdx c'.side (portRank φ c'.v1 c') c'.p1 : ℤ) := by
        intro hne hsd hh
        rcases rp3_clause_sameHeight_disjoint hval hc' hc hne hsd hh with hlt | hgt
        · left
          have hltX := domX0_lt_of_lt (m := m) hlt
          have h3' := domFaceIdx_le (portRank_lt_length hval hc' c'.v3) c'.side c'.p3
          dsimp only [x1]; simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX ⊢; omega
        · right
          have hltX := domX0_lt_of_lt (m := m) hgt
          have h3 := domFaceIdx_le (portRank_lt_length hval hc c.v3) c.side c.p3
          dsimp only [x3]; simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX ⊢; omega
      have hml : φ.clauses.length = m := rfl
      have hx1_eq : x1 = domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) := rfl
      have hx3_eq : x3 =
          domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := rfl
      simp only [domClauseSegs_eq] at hc's
      rw [hml] at hc's
      cases hcs : c.side <;> cases hcs' : c'.side <;>
        simp only [hcs', Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hc's
      · have hy := hyf hcs
        rw [hcs'] at hx13'; rw [hcs] at hx1_eq hx3_eq
        by_cases heq : c' = c
        · subst heq; rcases hc's with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · by_cases hh : c'.height = c.height
          · have hsx := hsame heq (hcs'.trans hcs.symm) hh
            rw [hcs'] at hsx
            rcases hc's with rfl | rfl | rfl | rfl
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · rcases hc's with rfl | rfl | rfl | rfl
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · have hy := hyf hcs
        rw [hcs'] at hx13'
        rcases hc's with rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · have hy := hyt hcs
        rw [hcs'] at hx13'
        rcases hc's with rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · have hy := hyt hcs
        rw [hcs'] at hx13'; rw [hcs] at hx1_eq hx3_eq
        by_cases heq : c' = c
        · subst heq; rcases hc's with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · by_cases hh : c'.height = c.height
          · have hsx := hsame heq (hcs'.trans hcs.symm) hh
            rw [hcs'] at hsx
            rcases hc's with rfl | rfl | rfl | rfl
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · rcases hc's with rfl | rfl | rfl | rfl
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  simp only [domClauseOpen_eq, domClauseRect_eq]
  cases hcs : c.side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hx1s : domXL φ.clauses.length c.v1 +
        6 * (domFaceIdx false (portRank φ c.v1 c) c.p1 : ℤ) = x1 := by
      dsimp only [x1, m]; rw [hcs]
    have hx3s : domXL φ.clauses.length c.v3 +
        6 * (domFaceIdx false (portRank φ c.v3 c) c.p3 : ℤ) + 6 = x3 := by
      dsimp only [x3, m]; rw [hcs]
    rw [hx1s, hx3s]
    set y₁ := -(6 * (c.height : ℤ)) - 3
    set y₂ := -(6 * (c.height : ℤ))
    have hseg_c : ∀ s ∈ rectSegs x1 x3 y₁ y₂, s ∈ domSubdivision allFaces φ := fun s hs =>
      hmem_c s (by
        simp only [domClauseSegs_eq]; simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        rwa [hx1s, hx3s])
    have hd := hdisj_all (fun h => by simp [hcs] at h) (fun _ => ⟨rfl, rfl⟩)
    have hL : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x1 : ℝ), y) ∈ arrangement _ :=
      fun y h1 h2 => mem_arrangement_of_vSeg (hseg_c (vSeg x1 y₁ y₂) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    have hR : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x3 : ℝ), y) ∈ arrangement _ :=
      fun y h1 h2 => mem_arrangement_of_vSeg (hseg_c (vSeg x3 y₁ y₂) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    have hB : ∀ x : ℝ, (x1 : ℝ) ≤ x → x ≤ (x3 : ℝ) → (x, (y₁ : ℝ)) ∈ arrangement _ :=
      fun x h1 h2 => mem_arrangement_of_hSeg (hseg_c (hSeg x1 x3 y₁) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    have hT : ∀ x : ℝ, (x1 : ℝ) ≤ x → x ≤ (x3 : ℝ) → (x, (y₂ : ℝ)) ∈ arrangement _ :=
      fun x h1 h2 => mem_arrangement_of_hSeg (hseg_c (hSeg x1 x3 y₂) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hd hL hR hB hT,
      intRect_mem_rectFaces (by omega) (by omega) hd hL hR hB hT⟩
  · simp only [↓reduceIte]
    have hx1s : domXL φ.clauses.length c.v1 +
        6 * (domFaceIdx true (portRank φ c.v1 c) c.p1 : ℤ) = x1 := by
      dsimp only [x1, m]; rw [hcs]
    have hx3s : domXL φ.clauses.length c.v3 +
        6 * (domFaceIdx true (portRank φ c.v3 c) c.p3 : ℤ) + 6 = x3 := by
      dsimp only [x3, m]; rw [hcs]
    rw [hx1s, hx3s]
    set y₁ := 18 + 6 * (c.height : ℤ)
    set y₂ := 21 + 6 * (c.height : ℤ)
    have hseg_c : ∀ s ∈ rectSegs x1 x3 y₁ y₂, s ∈ domSubdivision allFaces φ := fun s hs =>
      hmem_c s (by
        simp only [domClauseSegs_eq]; simp only [hcs, ↓reduceIte]
        rwa [hx1s, hx3s])
    have hd := hdisj_all (fun _ => ⟨rfl, rfl⟩) (fun h => by simp [hcs] at h)
    have hL : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x1 : ℝ), y) ∈ arrangement _ :=
      fun y h1 h2 => mem_arrangement_of_vSeg (hseg_c (vSeg x1 y₁ y₂) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    have hR : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x3 : ℝ), y) ∈ arrangement _ :=
      fun y h1 h2 => mem_arrangement_of_vSeg (hseg_c (vSeg x3 y₁ y₂) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    have hB : ∀ x : ℝ, (x1 : ℝ) ≤ x → x ≤ (x3 : ℝ) → (x, (y₁ : ℝ)) ∈ arrangement _ :=
      fun x h1 h2 => mem_arrangement_of_hSeg (hseg_c (hSeg x1 x3 y₁) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    have hT : ∀ x : ℝ, (x1 : ℝ) ≤ x → x ≤ (x3 : ℝ) → (x, (y₂ : ℝ)) ∈ arrangement _ :=
      fun x h1 h2 => mem_arrangement_of_hSeg (hseg_c (hSeg x1 x3 y₂) (by simp [mem_rectSegs_iff]))
        (by omega) h1 h2
    exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hd hL hR hB hT,
      intRect_mem_rectFaces (by omega) (by omega) hd hL hR hB hT⟩


end Papers.arxiv_1809_07214

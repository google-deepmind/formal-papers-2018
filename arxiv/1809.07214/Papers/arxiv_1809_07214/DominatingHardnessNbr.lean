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

public import Papers.arxiv_1809_07214.DominatingHardnessFaces

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Neighborhoods, Tiling, and Clause Adjacencies for `Dominating-Subdivision` (Section 4)

Establishes the exact closed pocket neighborhoods `N[p_{i,k}] = {p_{i,k}, r^i_{3k}, r^i_{3k+1}}`,
complete variable-box open-face tiling and standalone variable-gadget face classification,
cycle/pocket/buffer/R₅ adjacencies and distinctness, and exact clause-to-leg attachment
characterizations for both `allFaces = false` (`rectFaces`) and `allFaces = true` (`boundedFaces`)
in Section 4 of `arXiv:1809.07214`.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Open-Face Component Utilities and Embedded Wall Membership -/

/-- Two bounded open faces sharing a point are identical. -/
lemma boundedOpenFaces_eq_of_mem {segs : SubdivisionInput} {U V : Set (ℝ × ℝ)}
    (hU : U ∈ boundedOpenFaces segs) (hV : V ∈ boundedOpenFaces segs)
    {z : ℝ × ℝ} (hzU : z ∈ U) (hzV : z ∈ V) : U = V := by
  obtain ⟨x, _, rfl, _⟩ := hU
  obtain ⟨y, _, rfl, _⟩ := hV
  exact (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm

/-- Any point in the closure of a bounded open face `U` has an arbitrarily close point `z ∈ U`
outside `arrangement segs`. -/
lemma exists_near_mem_openFace {segs : SubdivisionInput} {U : Set (ℝ × ℝ)}
    (hU : U ∈ boundedOpenFaces segs) {p : ℝ × ℝ} (hp : p ∈ closure U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ U, z ∉ arrangement segs ∧ |z.1 - p.1| < ε ∧ |z.2 - p.2| < ε := by
  obtain ⟨z, hzB, hzU⟩ := mem_closure_iff.mp hp (Metric.ball p ε) Metric.isOpen_ball
    (Metric.mem_ball_self hε)
  have hna : z ∉ arrangement segs := by
    obtain ⟨x, _, rfl, _⟩ := hU
    exact connectedComponentIn_subset (arrangement segs)ᶜ x hzU
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzB
  exact ⟨z, hzU, hna, hzB.1, hzB.2⟩

/-- Two distinct bounded open faces have distinct closures. -/
lemma closure_ne_of_openFaces_ne {segs : SubdivisionInput} {U V : Set (ℝ × ℝ)}
    (hU : U ∈ boundedOpenFaces segs) (hV : V ∈ boundedOpenFaces segs)
    (hUo : IsOpen U) (hUne : U.Nonempty) (hne : U ≠ V) : closure U ≠ closure V := by
  intro heq
  obtain ⟨z, hzU⟩ := hUne
  have hzcl : z ∈ closure V := heq ▸ subset_closure hzU
  obtain ⟨w, hwU, hwV⟩ := mem_closure_iff.mp hzcl U hUo hzU
  exact hne (boundedOpenFaces_eq_of_mem hU hV hwU hwV)

/-- Closure of `domPocketOpen` equals `domPocketRect`. -/
lemma closure_domPocketOpen {allFaces : Bool} {m i k : ℕ} :
    closure (domPocketOpen allFaces m i k) = domPocketRect allFaces m i k := by
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  simp only [domPocketOpen_eq, domPocketRect_eq, domPocketCoords_eq]
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact closure_intOpenRect (by split_ifs <;> omega) (by omega)
    · exact closure_intOpenRect (by omega) (by omega)
  · simp only [hkm, ↓reduceIte]
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact closure_intOpenRect (by split_ifs <;> omega) (by omega)
    · exact closure_intOpenRect (by omega) (by omega)

/-- `domCycleOpenFrom` is open. -/
lemma isOpen_domCycleOpenFrom {allFaces : Bool} {m i u : ℕ} {topH botD : ℕ → ℤ} :
    IsOpen (domCycleOpenFrom allFaces m i topH botD u) := by
  simp only [domCycleOpenFrom_eq]
  split <;> first
    | exact ((isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)).union
        (isOpen_Ioo.prod isOpen_Ioo)
    | exact isOpen_Ioo.prod isOpen_Ioo

/-- `domPocketOpen` is open. -/
lemma isOpen_domPocketOpen {allFaces : Bool} {m i k : ℕ} :
    IsOpen (domPocketOpen allFaces m i k) :=
  isOpen_Ioo.prod isOpen_Ioo

private lemma domVar_vWall_top_mem {allFaces : Bool} {m i : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    {t : ℕ} (ht : t ≤ 3 * m + 1) (hok : allFaces = false ∨ t % 3 ≠ 1) :
    vSeg (domXL m i + 6 * (t : ℤ)) 12 18 ∈ segs := by
  rcases hemb with ⟨hm, _, _, _, _, _, _, hvar, _⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  apply hvar; simp only [domVarSegsFrom_eq]
  by_cases htm : t < 3 * m
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), ?_⟩
    have hrm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hrm with h0 | h1 | h2
    · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) by omega]
      cases allFaces <;> simp
    · rcases hok with rfl | hne
      · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 6 by omega]
        simp
      · exact (hne h1).elim
    · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 12 by omega]
      simp
  · apply List.mem_append_left; apply List.mem_append_right
    by_cases ht1 : t = 3 * m
    · subst ht1
      rw [show domXL m i + 6 * ((3 * m : ℕ) : ℤ) = domXL m i + 18 * (m : ℤ) by omega]
      cases allFaces <;> simp
    · have ht2 : t = 3 * m + 1 := by omega
      subst ht2
      rcases hok with rfl | hne
      · rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega]; simp
      · omega

private lemma domVar_vWall_top_notched_mem {m i : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded true m i topH botD segs)
    {t : ℕ} (ht : t ≤ 3 * m + 1) (h1 : t % 3 = 1) :
    vSeg (domXL m i + 6 * (t : ℤ)) 12 14 ∈ segs ∧
    vSeg (domXL m i + 6 * (t : ℤ)) 16 18 ∈ segs := by
  rcases hemb with ⟨hm, _, _, _, _, _, _, hvar, _⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  by_cases htm : t < 3 * m
  · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 6 by omega]
    constructor
    · apply hvar; simp only [domVarSegsFrom_eq]; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
    · apply hvar; simp only [domVarSegsFrom_eq]; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
  · have ht2 : t = 3 * m + 1 := by omega
    subst ht2
    rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega]
    constructor
    · apply hvar; rw [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right
      simp
    · apply hvar; rw [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right
      simp

private lemma domVar_vWall_bot_mem {allFaces : Bool} {m i : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    {t : ℕ} (ht : t ≤ 3 * m + 1) (hok : allFaces = false ∨ t % 3 ≠ 0) :
    vSeg (domXL m i + 6 * (t : ℤ)) 0 6 ∈ segs := by
  rcases hemb with ⟨hm, _, _, _, _, _, _, hvar, _⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  apply hvar; simp only [domVarSegsFrom_eq]
  by_cases htm : t < 3 * m
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), ?_⟩
    have hrm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hrm with h0 | h1 | h2
    · rcases hok with rfl | hne
      · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) by omega]; simp
      · exact (hne h0).elim
    · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 6 by omega]
      cases allFaces <;> simp
    · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) + 12 by omega]; simp
  · apply List.mem_append_left; apply List.mem_append_right
    by_cases ht1 : t = 3 * m
    · subst ht1
      rcases hok with rfl | hne
      · rw [show domXL m i + 6 * ((3 * m : ℕ) : ℤ) = domXL m i + 18 * (m : ℤ) by omega]; simp
      · omega
    · have ht2 : t = 3 * m + 1 := by omega
      subst ht2
      rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega]
      cases allFaces <;> simp

private lemma domVar_vWall_bot_notched_mem {m i : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded true m i topH botD segs)
    {t : ℕ} (ht : t ≤ 3 * m + 1) (h0 : t % 3 = 0) :
    vSeg (domXL m i + 6 * (t : ℤ)) 0 2 ∈ segs ∧
    vSeg (domXL m i + 6 * (t : ℤ)) 4 6 ∈ segs := by
  rcases hemb with ⟨hm, _, _, _, _, _, _, hvar, _⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  by_cases htm : t < 3 * m
  · rw [show domXL m i + 6 * (t : ℤ) = domXL m i + 18 * ((t / 3 : ℕ) : ℤ) by omega]
    constructor
    · apply hvar; simp only [domVarSegsFrom_eq]; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
    · apply hvar; simp only [domVarSegsFrom_eq]; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨t / 3, List.mem_range.mpr (by omega), by simp⟩
  · have ht1 : t = 3 * m := by omega
    subst ht1
    rw [show domXL m i + 6 * ((3 * m : ℕ) : ℤ) = domXL m i + 18 * (m : ℤ) by omega]
    constructor
    · apply hvar; rw [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right
      simp
    · apply hvar; rw [domVarSegsFrom_eq]; apply List.mem_append_left; apply List.mem_append_right
      simp

private lemma domVar_pocketSeg_mem {allFaces : Bool} {m i k : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hk : k < 2 * m + 2) :
    let c := domPocketCoords allFaces m i k
    ∀ s ∈ rectSegs c.1 c.2.1 c.2.2.1 c.2.2.2, s ∈ segs := by
  rcases hemb with ⟨hm, _, _, _, _, _, _, hvar, _⟩
  dsimp only
  intro s hs
  apply hvar
  simp only [domPocketCoords_eq] at hs
  simp only [domVarSegsFrom_eq]
  apply List.mem_append_right
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte] at hs
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · exact List.mem_append_left _ hs
    · exact List.mem_append_left _ hs
  · simp only [hkm, ↓reduceIte] at hs
    refine List.mem_flatMap.mpr ⟨2 * m + 1 - k, List.mem_range.mpr (by omega), ?_⟩
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · exact List.mem_append_right _ hs
    · exact List.mem_append_right _ hs

private lemma not_mem_rect_of_not_open_and_not_arr {segs : SubdivisionInput}
    {a b c d : ℤ} (hab : a < b) (hcd : c < d)
    (hrec : ∀ s ∈ rectSegs a b c d, s ∈ segs)
    {z : ℝ × ℝ} (hzna : z ∉ arrangement segs) (hno : z ∉ intOpenRect a b c d) :
    z ∉ intRect a b c d := by
  intro hcl
  apply hzna
  by_cases h1 : z.1 = (a : ℝ)
  · have : z = ((a : ℝ), z.2) := Prod.ext h1 rfl
    rw [this]; exact mem_arrangement_of_vSeg (hrec (vSeg a c d) (by simp [mem_rectSegs_iff])) hcd.le
      hcl.2.1 hcl.2.2
  · by_cases h2 : z.1 = (b : ℝ)
    · have : z = ((b : ℝ), z.2) := Prod.ext h2 rfl
      rw [this]
      exact mem_arrangement_of_vSeg (hrec (vSeg b c d) (by simp [mem_rectSegs_iff])) hcd.le
        hcl.2.1 hcl.2.2
    · by_cases h3 : z.2 = (c : ℝ)
      · have : z = (z.1, (c : ℝ)) := Prod.ext rfl h3
        rw [this]
        exact mem_arrangement_of_hSeg (hrec (hSeg a b c) (by simp [mem_rectSegs_iff])) hab.le
          hcl.1.1 hcl.1.2
      · have h4 : z.2 = (d : ℝ) := by
          by_contra hne
          exact hno ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm h1), lt_of_le_of_ne hcl.1.2 h2⟩,
            ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm h3), lt_of_le_of_ne hcl.2.2 hne⟩⟩
        have : z = (z.1, (d : ℝ)) := Prod.ext rfl h4
        rw [this]
        exact mem_arrangement_of_hSeg (hrec (hSeg a b d) (by simp [mem_rectSegs_iff])) hab.le
          hcl.1.1 hcl.1.2

/-! ### 2. Exact Closed Neighborhood of Every Pocket Rectangle -/

/-- Exact closed neighborhood of pocket `p_{i,k}` in any embedded variable gadget:
for `allFaces = false`, the only rectangular faces meeting `s_k` are `s_k`, `r_{3k}`, `r_{3k+1}`;
for `allFaces = true`, the only bounded faces meeting `b_k` are `b_k`, `r_{3k}`, `r_{3k+1}`. -/
lemma domPocket_nbr_of_embedded {allFaces : Bool} {m i k : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hk : k < 2 * m + 2) {f : Set (ℝ × ℝ)}
    (hf : f ∈ if allFaces then boundedFaces segs else rectFaces segs)
    (hint : (f ∩ domPocketRect allFaces m i k).Nonempty) :
    f = domPocketRect allFaces m i k ∨
    f = domCycleFaceFrom allFaces m i topH botD (3 * k) ∨
    f = domCycleFaceFrom allFaces m i topH botD (3 * k + 1) := by
  have hm := hemb.1
  have htop := hemb.2.1
  have hbot := hemb.2.2.1
  have hvar := hemb.2.2.2.2.2.2.2.1
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  have hf_bf : f ∈ boundedFaces segs := by
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf
    · exact hf.1
    · exact hf
  obtain ⟨U, hU, rfl⟩ := hf_bf
  obtain ⟨p, hpcl, hpp⟩ := hint
  obtain ⟨z, hzU, hzna, hzx, hzy⟩ := exists_near_mem_openFace hU hpcl (ε := 1 / 2) (by norm_num)
  have heq_pkt : z ∈ domPocketOpen allFaces m i k →
      closure U = domPocketRect allFaces m i k := fun hz => by
    rw [boundedOpenFaces_eq_of_mem hU (domPocket_mem_of_embedded hemb hk).1 hzU hz,
      closure_domPocketOpen]
  have heq_cyc : ∀ u < 6 * m + 6, z ∈ domCycleOpenFrom allFaces m i topH botD u →
      closure U = domCycleFaceFrom allFaces m i topH botD u := fun u hu hz => by
    obtain ⟨hop, hcl, _⟩ := domCycleFace_mem_of_embedded hemb hu
    rw [boundedOpenFaces_eq_of_mem hU hop hzU hz, hcl]
  cases hAF : allFaces
  · subst hAF
    have hrect : IsRectFace (closure U) := by simpa using hf.2
    have hR5 := domR5Notched_mem_of_embedded_false hemb
    have hnot_R5 : z ∉ domR5NotchedOpen m i := fun hz =>
      hR5.2 (boundedOpenFaces_eq_of_mem hU hR5.1 hzU hz ▸ hrect)
    by_cases hkm : k ≤ m
    · -- `allFaces = false`, top pocket `k ≤ m`
      simp only [domPocketRect_eq, domPocketCoords_eq] at hpp
      simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hpp
      push_cast at hpp
      have hz_x1 : (domXL m i : ℝ) + 18 * (k : ℝ) + 4 < z.1 := by
        have := (abs_lt.mp hzx).1; linarith [hpp.1.1]
      have hz_y1 : (9 : ℝ) < z.2 := by have := (abs_lt.mp hzy).1; linarith [hpp.2.1]
      have hz_y2 : z.2 < (13 : ℝ) := by have := (abs_lt.mp hzy).2; linarith [hpp.2.2]
      by_cases hkm_eq : k = m ∧ (domXR m i : ℝ) ≤ z.1
      · rcases hkm_eq with ⟨hkeq, hge⟩
        have hlt_z1 : (domXR m i : ℝ) < z.1 := by
          refine lt_of_le_of_ne hge (fun heq => hzna ?_)
          have hz_eq : z = ((domXR m i : ℝ), z.2) := Prod.ext heq.symm rfl
          rw [hz_eq]
          by_cases hy12 : z.2 ≤ ((12 : ℤ) : ℝ)
          · exact mem_arrangement_of_vSeg
              (hvar (vSeg (domXR m i) 6 12) (by simp [domVarSegsFrom_eq]))
              (by omega) (by push_cast; linarith) hy12
          · have hv := domVar_vWall_top_mem hemb (t := 3 * m + 1) le_rfl (Or.inl rfl)
            rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega] at hv
            exact mem_arrangement_of_vSeg hv (by omega) (le_of_not_ge hy12) (by push_cast; linarith)
        have hzx2 : z.1 < ((domXR m i + 6 : ℤ) : ℝ) := by
          rw [hkeq] at hpp; simp only [lt_irrefl, ↓reduceIte] at hpp
          have := (abs_lt.mp hzx).2; push_cast; linarith [hpp.1.2]
        right; right; rw [hkeq]
        apply heq_cyc (3 * m + 1) (by omega)
        simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
        simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hlt_z1, hzx2⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · have hz_ltR : z.1 < (domXR m i : ℝ) := by
          by_cases hkl : k < m
          · simp only [hkl, ↓reduceIte] at hpp
            have := (abs_lt.mp hzx).2
            have h1 : (domXL m i : ℝ) + 18 * (k : ℝ) + 8 < (domXR m i : ℝ) := by
              exact_mod_cast (by omega : domXL m i + 18 * (k : ℤ) + 8 < domXR m i)
            linarith [hpp.1.2]
          · have hkeq : k = m := by omega
            by_contra hge; exact hkm_eq ⟨hkeq, not_lt.mp hge⟩
        have hz_gtL : (domXL m i : ℝ) < z.1 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _; linarith
        have hne12 : z.2 ≠ (12 : ℝ) := fun heq => hzna (by
          have : z = (z.1, ((12 : ℤ) : ℝ)) := Prod.ext rfl (by push_cast; exact heq)
          rw [this]
          exact mem_arrangement_of_hSeg (hvar (hSeg (domXL m i) (domXR m i) 12)
            (by simp [domVarSegsFrom_eq])) (by omega) hz_gtL.le hz_ltR.le)
        rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
        · -- `9 < z.2 < 12`: either inside pocket `k` or contradicts `hnot_R5`
          by_cases hzp : z ∈ domPocketOpen false m i k
          · exact Or.inl (heq_pkt hzp)
          · exfalso; apply hnot_R5
            refine ⟨⟨⟨hz_gtL, hz_ltR⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩, ?_⟩
            simp only [Set.mem_iUnion, not_exists]
            intro k' hk'
            by_cases hkk : k'.1 = k
            · rw [hkk] at hk'
              have hps := domVar_pocketSeg_mem hemb hk
              simp only [domPocketCoords_eq] at hps
              simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hps
              simp only [domPocketOpen_eq, domPocketCoords_eq] at hzp
              simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hzp
              simp only [domPocketRect_eq, domPocketCoords_eq] at hk'
              simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hk'
              exact not_mem_rect_of_not_open_and_not_arr (by split_ifs <;> omega) (by omega)
                hps hzna hzp hk'
            · simp only [domPocketRect_eq, domPocketCoords_eq] at hk'
              by_cases hkm' : k'.1 ≤ m
              · simp only [hkm', Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk'
                have hz_x2 : z.1 < (domXL m i : ℝ) + 18 * (k : ℝ) + 8 := by
                  have := (abs_lt.mp hzx).2
                  by_cases hkl : k < m
                  · simp only [hkl, ↓reduceIte] at hpp; linarith [hpp.1.2]
                  · simp only [hkl, ↓reduceIte] at hpp
                    have hkeq : domXR m i = domXL m i + 18 * (k : ℤ) + 6 := by omega
                    have : (domXR m i : ℝ) = (domXL m i : ℝ) + 18 * (k : ℝ) + 6 := by
                      exact_mod_cast hkeq
                    linarith [hpp.1.2]
                by_cases hlt' : k'.1 < k
                · have h1 : (if k'.1 < m then domXL m i + 18 * (k'.1 : ℤ) + 7 else domXR m i) ≤
                      domXL m i + 18 * (k : ℤ) := by split_ifs <;> omega
                  have h1r : ((if k'.1 < m then domXL m i + 18 * (k'.1 : ℤ) + 7
                      else domXR m i : ℤ) : ℝ) ≤ (domXL m i : ℝ) + 18 * (k : ℝ) := by
                    exact_mod_cast h1
                  linarith [hk'.1.2]
                · have h1 : domXL m i + 18 * (k : ℤ) + 8 ≤ domXL m i + 18 * (k'.1 : ℤ) + 5 := by
                    omega
                  have h1r : (domXL m i : ℝ) + 18 * (k : ℝ) + 8 ≤
                      ((domXL m i + 18 * (k'.1 : ℤ) + 5 : ℤ) : ℝ) := by exact_mod_cast h1
                  linarith [hk'.1.1]
              · simp only [hkm', Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk'
                push_cast at hk'; linarith [hk'.2.2]
        · -- `12 < z.2 < 13`: lies in `r_{3k}` or `r_{3k+1}`
          have hne_wall : z.1 ≠ ((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ) := fun heq => hzna (by
            have hv := domVar_vWall_top_mem hemb (t := 3 * k + 1) (by omega) (Or.inl rfl)
            rw [show domXL m i + 6 * ((3 * k + 1 : ℕ) : ℤ) = domXL m i + 18 * (k : ℤ) + 6
              by omega] at hv
            have : z = (((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ), z.2) := Prod.ext heq rfl
            rw [this]
            exact mem_arrangement_of_vSeg hv (by omega) (by push_cast; linarith)
              (by push_cast; linarith))
          rcases lt_or_gt_of_ne hne_wall with hlt_w | hgt_w
          · right; left
            apply heq_cyc (3 * k) (by omega)
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show 3 * k ≤ 3 * m by omega, Bool.false_eq_true, ↓reduceIte]
            have ht3k : (18 : ℝ) ≤ (topH (3 * k) : ℝ) := by exact_mod_cast htop (3 * k)
            exact ⟨⟨by push_cast; linarith, by push_cast at hlt_w ⊢; linarith⟩,
              ⟨by push_cast; linarith, by linarith⟩⟩
          · have hkl : k < m := by
              by_contra hge; have hkeq : k = m := by omega
              have : ((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ) = (domXR m i : ℝ) := by
                exact_mod_cast (by omega : domXL m i + 18 * (k : ℤ) + 6 = domXR m i)
              linarith
            simp only [hkl, ↓reduceIte] at hpp
            have hz_x2 : z.1 < (domXL m i : ℝ) + 18 * (k : ℝ) + 8 := by
              have := (abs_lt.mp hzx).2; linarith [hpp.1.2]
            right; right
            apply heq_cyc (3 * k + 1) (by omega)
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show 3 * k + 1 ≤ 3 * m by omega, Bool.false_eq_true, ↓reduceIte]
            have ht3k : (18 : ℝ) ≤ (topH (3 * k + 1) : ℝ) := by exact_mod_cast htop (3 * k + 1)
            exact ⟨⟨by push_cast at hgt_w ⊢; linarith, by push_cast; linarith⟩,
              ⟨by push_cast; linarith, by linarith⟩⟩
    · -- `allFaces = false`, bottom pocket `k > m`
      simp only [domPocketRect_eq, domPocketCoords_eq] at hpp
      simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hpp
      set q := 2 * m + 1 - k
      have hqm : q ≤ m := by omega
      push_cast at hpp
      have hz_x2 : z.1 < (domXL m i : ℝ) + 18 * (q : ℝ) + 2 := by
        have := (abs_lt.mp hzx).2; linarith [hpp.1.2]
      have hz_y1 : (5 : ℝ) < z.2 := by have := (abs_lt.mp hzy).1; linarith [hpp.2.1]
      have hz_y2 : z.2 < (9 : ℝ) := by have := (abs_lt.mp hzy).2; linarith [hpp.2.2]
      by_cases hq0_le : q = 0 ∧ z.1 ≤ (domXL m i : ℝ)
      · rcases hq0_le with ⟨hq0, hle⟩
        have hlt_z1 : z.1 < (domXL m i : ℝ) := by
          refine lt_of_le_of_ne hle (fun heq => hzna ?_)
          have hz_eq : z = ((domXL m i : ℝ), z.2) := Prod.ext heq rfl
          rw [hz_eq]
          by_cases hy6 : ((6 : ℤ) : ℝ) ≤ z.2
          · exact mem_arrangement_of_vSeg
              (hvar (vSeg (domXL m i) 6 12) (by simp [domVarSegsFrom_eq]))
              (by omega) hy6 (by push_cast; linarith)
          · have hv := domVar_vWall_bot_mem hemb (t := 0) (by omega) (Or.inl rfl)
            simp only [Nat.cast_zero, mul_zero, add_zero] at hv
            exact mem_arrangement_of_vSeg hv (by omega) (by push_cast; linarith) (le_of_not_ge hy6)
        have hzx1 : (domX0 m i : ℝ) < z.1 := by
          simp only [hq0, lt_irrefl, ↓reduceIte] at hpp
          have := (abs_lt.mp hzx).1
          have : (domX0 m i : ℝ) + 6 = (domXL m i : ℝ) := by exact_mod_cast hxl.symm
          linarith [hpp.1.1]
        have hk_eq : 3 * k + 1 = 6 * m + 4 := by omega
        right; right; rw [hk_eq]
        apply heq_cyc (6 * m + 4) (by omega)
        simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
        simp only [show ¬(6 * m + 4 ≤ 3 * m) by omega, show 6 * m + 4 ≠ 3 * m + 1 by omega,
          show 6 * m + 4 ≠ 3 * m + 2 by omega, show ¬(6 * m + 4 ≤ 6 * m + 3) by omega,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hzx1, hlt_z1⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · have hz_gtL : (domXL m i : ℝ) < z.1 := by
          by_cases hqpos : 0 < q
          · simp only [hqpos, ↓reduceIte] at hpp
            have := (abs_lt.mp hzx).1
            have h1 : (domXL m i : ℝ) < (domXL m i : ℝ) + 18 * (q : ℝ) - 2 := by
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
              linarith
            linarith [hpp.1.1]
          · have hq0 : q = 0 := by omega
            by_contra hle; exact hq0_le ⟨hq0, not_lt.mp hle⟩
        have hz_ltR : z.1 < (domXR m i : ℝ) := by
          have : (domXL m i : ℝ) + 18 * (q : ℝ) + 2 < (domXR m i : ℝ) := by
            exact_mod_cast (by omega : domXL m i + 18 * (q : ℤ) + 2 < domXR m i)
          linarith
        have hne6 : z.2 ≠ (6 : ℝ) := fun heq => hzna (by
          have : z = (z.1, ((6 : ℤ) : ℝ)) := Prod.ext rfl (by push_cast; exact heq)
          rw [this]
          exact mem_arrangement_of_hSeg (hvar (hSeg (domXL m i) (domXR m i) 6)
            (by simp [domVarSegsFrom_eq])) (by omega) hz_gtL.le hz_ltR.le)
        rcases lt_or_gt_of_ne hne6 with hlt6 | hgt6
        · -- `5 < z.2 < 6`: lies in `r_{3k}` or `r_{3k+1}`
          have hne_wall : z.1 ≠ ((domXL m i + 18 * (q : ℤ) : ℤ) : ℝ) := fun heq => hzna (by
            have hv := domVar_vWall_bot_mem hemb (t := 3 * q) (by omega) (Or.inl rfl)
            rw [show domXL m i + 6 * ((3 * q : ℕ) : ℤ) = domXL m i + 18 * (q : ℤ) by omega] at hv
            have : z = (((domXL m i + 18 * (q : ℤ) : ℤ) : ℝ), z.2) := Prod.ext heq rfl
            rw [this]
            exact mem_arrangement_of_vSeg hv (by omega) (by push_cast; linarith)
              (by push_cast; linarith))
          rcases lt_or_gt_of_ne hne_wall with hlt_w | hgt_w
          · have hqpos : 0 < q := by
              by_contra h0; have hq0 : q = 0 := by omega
              rw [hq0] at hlt_w; push_cast at hlt_w; linarith
            simp only [hqpos, ↓reduceIte] at hpp
            have hz_x1 : (domXL m i : ℝ) + 18 * (q : ℝ) - 2 < z.1 := by
              have := (abs_lt.mp hzx).1; linarith [hpp.1.1]
            right; right
            apply heq_cyc (3 * k + 1) (by omega)
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show ¬(3 * k + 1 ≤ 3 * m) by omega, show 3 * k + 1 ≠ 3 * m + 1 by omega,
              show 3 * k + 1 ≠ 3 * m + 2 by omega, show 3 * k + 1 ≤ 6 * m + 3 by omega,
              Bool.false_eq_true, ↓reduceIte]
            have hj_eq : 6 * m + 3 - (3 * k + 1) = 3 * q - 1 := by omega
            have hbd : (botD (6 * m + 3 - (3 * k + 1)) : ℝ) ≤ (0 : ℝ) := by
              exact_mod_cast hbot (6 * m + 3 - (3 * k + 1))
            have hxa : ((domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) - 6 := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) =
                domXL m i + 18 * (q : ℤ) - 6)
            have hxb : ((domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) + 6 =
                domXL m i + 18 * (q : ℤ))
            push_cast at hlt_w
            exact ⟨⟨by rw [hxa]; linarith, by rw [hxb]; linarith⟩,
              ⟨by linarith, by push_cast; linarith⟩⟩
          · right; left
            apply heq_cyc (3 * k) (by omega)
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show ¬(3 * k ≤ 3 * m) by omega, show 3 * k ≠ 3 * m + 1 by omega,
              show 3 * k ≠ 3 * m + 2 by omega, show 3 * k ≤ 6 * m + 3 by omega,
              Bool.false_eq_true, ↓reduceIte]
            have hbd : (botD (6 * m + 3 - 3 * k) : ℝ) ≤ (0 : ℝ) := by
              exact_mod_cast hbot (6 * m + 3 - 3 * k)
            have hxa : ((domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) = domXL m i + 18 * (q : ℤ))
            have hxb : ((domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) + 6 := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) + 6 = domXL m i + 18 * (q : ℤ) + 6)
            push_cast at hgt_w
            exact ⟨⟨by rw [hxa]; linarith, by rw [hxb]; linarith⟩,
              ⟨by linarith, by push_cast; linarith⟩⟩
        · -- `6 < z.2 < 9`: inside pocket `k` or contradicts `hnot_R5`
          by_cases hzp : z ∈ domPocketOpen false m i k
          · exact Or.inl (heq_pkt hzp)
          · exfalso; apply hnot_R5
            refine ⟨⟨⟨hz_gtL, hz_ltR⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩, ?_⟩
            simp only [Set.mem_iUnion, not_exists]
            intro k' hk'
            by_cases hkk : k'.1 = k
            · rw [hkk] at hk'
              have hps := domVar_pocketSeg_mem hemb hk
              simp only [domPocketCoords_eq] at hps
              simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hps
              simp only [domPocketOpen_eq, domPocketCoords_eq] at hzp
              simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hzp
              simp only [domPocketRect_eq, domPocketCoords_eq] at hk'
              simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hk'
              exact not_mem_rect_of_not_open_and_not_arr (by split_ifs <;> omega) (by omega)
                hps hzna hzp hk'
            · simp only [domPocketRect_eq, domPocketCoords_eq] at hk'
              by_cases hkm' : k'.1 ≤ m
              · simp only [hkm', Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk'
                push_cast at hk'; linarith [hk'.2.1]
              · simp only [hkm', Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hk'
                set q' := 2 * m + 1 - k'.1
                have hz_x1 : (domXL m i : ℝ) + 18 * (q : ℝ) - 2 < z.1 := by
                  have := (abs_lt.mp hzx).1
                  by_cases hqpos : 0 < q
                  · simp only [hqpos, ↓reduceIte] at hpp; linarith [hpp.1.1]
                  · simp only [hqpos, ↓reduceIte] at hpp
                    have hq0 : q = 0 := by omega
                    rw [hq0]; push_cast; linarith [hpp.1.1]
                by_cases hlt' : q' < q
                · have h1 : domXL m i + 18 * (q' : ℤ) + 1 ≤ domXL m i + 18 * (q : ℤ) - 2 := by
                    omega
                  have h1r : ((domXL m i + 18 * (q' : ℤ) + 1 : ℤ) : ℝ) ≤
                      (domXL m i : ℝ) + 18 * (q : ℝ) - 2 := by exact_mod_cast h1
                  linarith [hk'.1.2]
                · have h1 : domXL m i + 18 * (q : ℤ) + 2 ≤
                      if 0 < q' then domXL m i + 18 * (q' : ℤ) - 1 else domXL m i := by
                    split_ifs <;> omega
                  have h1r : (domXL m i : ℝ) + 18 * (q : ℝ) + 2 ≤
                      ((if 0 < q' then domXL m i + 18 * (q' : ℤ) - 1 else domXL m i : ℤ) : ℝ) := by
                    exact_mod_cast h1
                  linarith [hk'.1.1]
  · -- `allFaces = true`
    subst hAF
    by_cases hzp : z ∈ domPocketOpen true m i k
    · exact Or.inl (heq_pkt hzp)
    · have hps := domVar_pocketSeg_mem hemb hk
      have hnot_pkt : z ∉ domPocketRect true m i k := by
        simp only [domPocketCoords_eq] at hps
        simp only [domPocketOpen_eq, domPocketCoords_eq] at hzp
        simp only [domPocketRect_eq, domPocketCoords_eq]
        by_cases hkm : k ≤ m
        · simp only [hkm, ↓reduceIte] at hps hzp ⊢
          exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hzp
        · simp only [hkm, ↓reduceIte] at hps hzp ⊢
          exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hzp
      by_cases hkm : k ≤ m
      · -- `allFaces = true`, top pocket `k ≤ m`: `[xA+5, xA+7] × [14, 16]`
        simp only [domPocketRect_eq, domPocketCoords_eq] at hpp hnot_pkt
        simp only [hkm, ↓reduceIte, mem_intRect_iff] at hpp hnot_pkt
        push_cast at hpp
        have hz_x1 : (domXL m i : ℝ) + 18 * (k : ℝ) + 4 < z.1 := by
          have := (abs_lt.mp hzx).1; linarith [hpp.1.1]
        have hz_x2 : z.1 < (domXL m i : ℝ) + 18 * (k : ℝ) + 8 := by
          have := (abs_lt.mp hzx).2; linarith [hpp.1.2]
        have hz_y1 : (13 : ℝ) < z.2 := by have := (abs_lt.mp hzy).1; linarith [hpp.2.1]
        have hz_y2 : z.2 < (17 : ℝ) := by have := (abs_lt.mp hzy).2; linarith [hpp.2.2]
        have hne_w : z.1 ≠ ((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ) := fun heq => by
          have hnt := domVar_vWall_top_notched_mem hemb (t := 3 * k + 1) (by omega) (by omega)
          rw [show domXL m i + 6 * ((3 * k + 1 : ℕ) : ℤ) = domXL m i + 18 * (k : ℤ) + 6
            by omega] at hnt
          have hz_eq : z = (((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ), z.2) := Prod.ext heq rfl
          by_cases h14 : z.2 ≤ ((14 : ℤ) : ℝ)
          · exact hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.1 (by omega)
              (by push_cast; linarith) h14)
          · by_cases h16 : ((16 : ℤ) : ℝ) ≤ z.2
            · exact hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.2 (by omega) h16
                (by push_cast; linarith))
            · exact hnot_pkt ⟨⟨by push_cast at heq ⊢; linarith, by push_cast at heq ⊢; linarith⟩,
                ⟨le_of_not_ge h14, le_of_not_ge h16⟩⟩
        rcases lt_or_gt_of_ne hne_w with hlt_w | hgt_w
        · -- Left side of notch: `z ∈ domCycleOpenFrom true ... (3*k)`
          right; left
          apply heq_cyc (3 * k) (by omega)
          simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
          simp only [show 3 * k ≤ 3 * m by omega, show (3 * k) % 3 = 0 by omega,
            beq_self_eq_true, ↓reduceIte, notchedRightOpen_eq]
          have ht3k : (18 : ℝ) ≤ (topH (3 * k) : ℝ) := by exact_mod_cast htop (3 * k)
          push_cast at hlt_w
          by_cases hxl5 : z.1 < ((domXL m i + 18 * (k : ℤ) + 5 : ℤ) : ℝ)
          · left; left
            exact ⟨⟨by push_cast; linarith, by push_cast at hxl5 ⊢; linarith⟩,
              ⟨by push_cast; linarith, by linarith⟩⟩
          · by_cases hy14 : z.2 < ((14 : ℤ) : ℝ)
            · left; right
              exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                ⟨by push_cast; linarith, hy14⟩⟩
            · have hy16 : ((16 : ℤ) : ℝ) < z.2 := by
                by_contra hle
                exact hnot_pkt ⟨⟨not_lt.mp hxl5, by push_cast; linarith⟩,
                  ⟨not_lt.mp hy14, not_lt.mp hle⟩⟩
              right
              exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hy16, by linarith⟩⟩
        · -- Right side of notch: `z ∈ domCycleOpenFrom true ... (3*k + 1)`
          right; right
          apply heq_cyc (3 * k + 1) (by omega)
          push_cast at hgt_w
          have hcase : ((domXL m i + 18 * (k : ℤ) + 7 : ℤ) : ℝ) < z.1 ∨
              z.2 < ((14 : ℤ) : ℝ) ∨ ((16 : ℤ) : ℝ) < z.2 := by
            by_contra hno; push Not at hno
            exact hnot_pkt ⟨⟨by push_cast; linarith, hno.1⟩, ⟨hno.2.1, hno.2.2⟩⟩
          by_cases hkl : k < m
          · simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show 3 * k + 1 ≤ 3 * m by omega, show (3 * k + 1) % 3 = 1 by omega,
              show ¬(1 == 0) = true by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              notchedLeftOpen_eq]
            have ht3k : (18 : ℝ) ≤ (topH (3 * k + 1) : ℝ) := by exact_mod_cast htop (3 * k + 1)
            rcases hcase with hx7 | hy14 | hy16
            · left; left
              exact ⟨⟨by push_cast at hx7 ⊢; linarith, by push_cast; linarith⟩,
                ⟨by push_cast; linarith, by linarith⟩⟩
            · left; right
              exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                ⟨by push_cast; linarith, hy14⟩⟩
            · right
              exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hy16, by linarith⟩⟩
          · have hkeq : k = m := by omega
            rw [hkeq] at hgt_w hz_x1 hz_x2 hcase ⊢
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, ↓reduceIte, notchedLeftOpen_eq]
            have hxre : (domXR m i : ℝ) = (domXL m i : ℝ) + 18 * (m : ℝ) + 6 := by
              exact_mod_cast (by omega : domXR m i = domXL m i + 18 * (m : ℤ) + 6)
            rcases hcase with hx7 | hy14 | hy16
            · left; left
              exact ⟨⟨by push_cast at hx7 ⊢; linarith, by push_cast; linarith⟩,
                ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
            · left; right
              exact ⟨⟨by linarith, by push_cast; linarith⟩,
                ⟨by push_cast; linarith, hy14⟩⟩
            · right
              exact ⟨⟨by linarith, by push_cast; linarith⟩,
                ⟨hy16, by push_cast; linarith⟩⟩
      · -- `allFaces = true`, bottom pocket `k > m`: `[xA-1, xA+1] × [2, 4]`
        set q := 2 * m + 1 - k
        have hqm : q ≤ m := by omega
        simp only [domPocketRect_eq, domPocketCoords_eq] at hpp hnot_pkt
        simp only [hkm, ↓reduceIte, mem_intRect_iff] at hpp hnot_pkt
        push_cast at hpp
        have hz_x1 : (domXL m i : ℝ) + 18 * (q : ℝ) - 2 < z.1 := by
          have := (abs_lt.mp hzx).1; linarith [hpp.1.1]
        have hz_x2 : z.1 < (domXL m i : ℝ) + 18 * (q : ℝ) + 2 := by
          have := (abs_lt.mp hzx).2; linarith [hpp.1.2]
        have hz_y1 : (1 : ℝ) < z.2 := by have := (abs_lt.mp hzy).1; linarith [hpp.2.1]
        have hz_y2 : z.2 < (5 : ℝ) := by have := (abs_lt.mp hzy).2; linarith [hpp.2.2]
        have hne_w : z.1 ≠ ((domXL m i + 18 * (q : ℤ) : ℤ) : ℝ) := fun heq => by
          have hnt := domVar_vWall_bot_notched_mem hemb (t := 3 * q) (by omega) (by omega)
          rw [show domXL m i + 6 * ((3 * q : ℕ) : ℤ) = domXL m i + 18 * (q : ℤ) by omega] at hnt
          have hz_eq : z = (((domXL m i + 18 * (q : ℤ) : ℤ) : ℝ), z.2) := Prod.ext heq rfl
          by_cases h2 : z.2 ≤ ((2 : ℤ) : ℝ)
          · exact hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.1 (by omega)
              (by push_cast; linarith) h2)
          · by_cases h4 : ((4 : ℤ) : ℝ) ≤ z.2
            · exact hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.2 (by omega) h4
                (by push_cast; linarith))
            · exact hnot_pkt ⟨⟨by push_cast at heq ⊢; linarith, by push_cast at heq ⊢; linarith⟩,
                ⟨le_of_not_ge h2, le_of_not_ge h4⟩⟩
        rcases lt_or_gt_of_ne hne_w with hlt_w | hgt_w
        · -- Left side of notch: `z ∈ domCycleOpenFrom true ... (3*k + 1)`
          right; right
          apply heq_cyc (3 * k + 1) (by omega)
          push_cast at hlt_w
          have hcase : z.1 < ((domXL m i + 18 * (q : ℤ) - 1 : ℤ) : ℝ) ∨
              z.2 < ((2 : ℤ) : ℝ) ∨ ((4 : ℤ) : ℝ) < z.2 := by
            by_contra hno; push Not at hno
            exact hnot_pkt ⟨⟨hno.1, by push_cast; linarith⟩, ⟨hno.2.1, hno.2.2⟩⟩
          by_cases hqpos : 0 < q
          · simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show ¬(3 * k + 1 ≤ 3 * m) by omega, show 3 * k + 1 ≠ 3 * m + 1 by omega,
              show 3 * k + 1 ≠ 3 * m + 2 by omega, show 3 * k + 1 ≤ 6 * m + 3 by omega,
              show (6 * m + 3 - (3 * k + 1)) % 3 = 2 by omega,
              show ¬(2 == 0) = true by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              notchedRightOpen_eq]
            have hbd : (botD (6 * m + 3 - (3 * k + 1)) : ℝ) ≤ (0 : ℝ) := by
              exact_mod_cast hbot (6 * m + 3 - (3 * k + 1))
            have hxa : ((domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) - 6 := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) =
                domXL m i + 18 * (q : ℤ) - 6)
            have hxb : ((domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) + 6 =
                domXL m i + 18 * (q : ℤ))
            have hxb1 : ((domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) + 6 - 1 : ℤ) : ℝ) =
                (domXL m i : ℝ) + 18 * (q : ℝ) - 1 := by
              exact_mod_cast (by omega :
                domXL m i + 6 * ((6 * m + 3 - (3 * k + 1) : ℕ) : ℤ) + 6 - 1 =
                domXL m i + 18 * (q : ℤ) - 1)
            rcases hcase with hx1 | hy2 | hy4
            · left; left
              exact ⟨⟨by rw [hxa]; linarith, by rw [hxb1]; push_cast at hx1; linarith⟩,
                ⟨by linarith, by push_cast; linarith⟩⟩
            · left; right
              exact ⟨⟨by rw [hxa]; linarith, by rw [hxb]; linarith⟩, ⟨by linarith, hy2⟩⟩
            · right
              exact ⟨⟨by rw [hxa]; linarith, by rw [hxb]; linarith⟩,
                ⟨hy4, by push_cast; linarith⟩⟩
          · have hq0 : q = 0 := by omega
            have hk_eq : 3 * k + 1 = 6 * m + 4 := by omega
            rw [hk_eq]
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show ¬(6 * m + 4 ≤ 3 * m) by omega, show 6 * m + 4 ≠ 3 * m + 1 by omega,
              show 6 * m + 4 ≠ 3 * m + 2 by omega, show ¬(6 * m + 4 ≤ 6 * m + 3) by omega,
              ↓reduceIte, notchedRightOpen_eq]
            have hxle : (domX0 m i : ℝ) + 6 = (domXL m i : ℝ) := by exact_mod_cast hxl.symm
            rw [hq0] at hcase hz_x1 hlt_w; push_cast at hcase hz_x1 hlt_w
            rcases hcase with hx1 | hy2 | hy4
            · left; left
              exact ⟨⟨by linarith, by push_cast; linarith⟩,
                ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
            · left; right
              exact ⟨⟨by linarith, by linarith⟩, ⟨by push_cast; linarith, hy2⟩⟩
            · right
              exact ⟨⟨by linarith, by linarith⟩, ⟨hy4, by push_cast; linarith⟩⟩
        · -- Right side of notch: `z ∈ domCycleOpenFrom true ... (3*k)`
          right; left
          apply heq_cyc (3 * k) (by omega)
          push_cast at hgt_w
          have hcase : ((domXL m i + 18 * (q : ℤ) + 1 : ℤ) : ℝ) < z.1 ∨
              z.2 < ((2 : ℤ) : ℝ) ∨ ((4 : ℤ) : ℝ) < z.2 := by
            by_contra hno; push Not at hno
            exact hnot_pkt ⟨⟨by push_cast; linarith, hno.1⟩, ⟨hno.2.1, hno.2.2⟩⟩
          simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
          simp only [show ¬(3 * k ≤ 3 * m) by omega, show 3 * k ≠ 3 * m + 1 by omega,
            show 3 * k ≠ 3 * m + 2 by omega, show 3 * k ≤ 6 * m + 3 by omega,
            show (6 * m + 3 - 3 * k) % 3 = 0 by omega, beq_self_eq_true, ↓reduceIte,
            notchedLeftOpen_eq]
          have hbd : (botD (6 * m + 3 - 3 * k) : ℝ) ≤ (0 : ℝ) := by
            exact_mod_cast hbot (6 * m + 3 - 3 * k)
          have hxa : ((domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) : ℤ) : ℝ) =
              (domXL m i : ℝ) + 18 * (q : ℝ) := by
            exact_mod_cast (by omega :
              domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) = domXL m i + 18 * (q : ℤ))
          have hxa1 : ((domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) + 1 : ℤ) : ℝ) =
              (domXL m i : ℝ) + 18 * (q : ℝ) + 1 := by
            exact_mod_cast (by omega :
              domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) + 1 = domXL m i + 18 * (q : ℤ) + 1)
          have hxb : ((domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
              (domXL m i : ℝ) + 18 * (q : ℝ) + 6 := by
            exact_mod_cast (by omega :
              domXL m i + 6 * ((6 * m + 3 - 3 * k : ℕ) : ℤ) + 6 = domXL m i + 18 * (q : ℤ) + 6)
          rcases hcase with hx1 | hy2 | hy4
          · left; left
            exact ⟨⟨by rw [hxa1]; push_cast at hx1; linarith, by rw [hxb]; linarith⟩,
              ⟨by linarith, by push_cast; linarith⟩⟩
          · left; right
            exact ⟨⟨by rw [hxa]; linarith, by rw [hxb]; linarith⟩, ⟨by linarith, hy2⟩⟩
          · right
            exact ⟨⟨by rw [hxa]; linarith, by rw [hxb]; linarith⟩,
              ⟨hy4, by push_cast; linarith⟩⟩

theorem domPocket_nbr_standalone {allFaces : Bool} {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 * m + 2)
    {f : Set (ℝ × ℝ)}
    (hf : f ∈ if allFaces then boundedFaces (domStandaloneVarSegs allFaces m)
      else rectFaces (domStandaloneVarSegs allFaces m))
    (hint : (f ∩ domPocketRect allFaces m 0 k).Nonempty) :
    f = domPocketRect allFaces m 0 k ∨
    f = domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0) (3 * k) ∨
    f = domCycleFaceFrom allFaces m 0 (fun _ => 18) (fun _ => 0) (3 * k + 1) :=
  domPocket_nbr_of_embedded (domVarEmbedded_standalone hm) hk hf hint

theorem domPocket_nbr {allFaces : Bool} {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i k : ℕ} (hi : i < φ.numVars) (hk : k < 2 * φ.clauses.length + 2) {f : Set (ℝ × ℝ)}
    (hf : f ∈ if allFaces then boundedFaces (domSubdivision allFaces φ)
      else rectFaces (domSubdivision allFaces φ))
    (hint : (f ∩ domPocketRect allFaces φ.clauses.length i k).Nonempty) :
    f = domPocketRect allFaces φ.clauses.length i k ∨
    f = domCycleFace allFaces φ i (3 * k) ∨
    f = domCycleFace allFaces φ i (3 * k + 1) :=
  domPocket_nbr_of_embedded (domVarEmbedded_subdivision hval hi) hk hf hint

/-! ### 3. Complete Variable-Box Tiling and Standalone Face Classification -/

/-- Every point inside the variable gadget box `(x0, xR+6) × (0, 18)` outside `arrangement segs`
belongs to one of the gadget's explicit open faces (cycle, pocket, or `R₅`). -/
lemma domVarBox_point_mem_openFace {allFaces : Bool} {m i : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    {z : ℝ × ℝ} (hzb : z ∈ intOpenRect (domX0 m i) (domXR m i + 6) 0 18)
    (hzna : z ∉ arrangement segs) :
    (∃ u < 6 * m + 6, z ∈ domCycleOpenFrom allFaces m i topH botD u) ∨
    (∃ k < 2 * m + 2, z ∈ domPocketOpen allFaces m i k) ∨
    (allFaces = true ∧ z ∈ intOpenRect (domXL m i) (domXR m i) 6 12) ∨
    (allFaces = false ∧ z ∈ domR5NotchedOpen m i) := by
  have hm := hemb.1
  have htop := hemb.2.1
  have hbot := hemb.2.2.1
  have hvar := hemb.2.2.2.2.2.2.2.1
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  simp only [mem_intOpenRect_iff] at hzb
  push_cast at hzb
  have hz_not_vL612 : z.1 = (domXL m i : ℝ) → ((6 : ℤ) : ℝ) ≤ z.2 → z.2 ≤ ((12 : ℤ) : ℝ) →
      False := fun hx h1 h2 => hzna ((Prod.ext hx rfl : z = ((domXL m i : ℝ), z.2)) ▸
    mem_arrangement_of_vSeg (hvar (vSeg (domXL m i) 6 12) (by simp [domVarSegsFrom_eq]))
      (by omega) h1 h2)
  have hz_not_vR612 : z.1 = (domXR m i : ℝ) → ((6 : ℤ) : ℝ) ≤ z.2 → z.2 ≤ ((12 : ℤ) : ℝ) →
      False := fun hx h1 h2 => hzna ((Prod.ext hx rfl : z = ((domXR m i : ℝ), z.2)) ▸
    mem_arrangement_of_vSeg (hvar (vSeg (domXR m i) 6 12) (by simp [domVarSegsFrom_eq]))
      (by omega) h1 h2)
  by_cases hxL : z.1 < (domXL m i : ℝ)
  · -- Left side column `(x0, xL) × (0, 18)`
    have hne9 : z.2 ≠ ((9 : ℤ) : ℝ) := fun hy => hzna (by
      have : z = (z.1, ((9 : ℤ) : ℝ)) := Prod.ext rfl hy
      rw [this]
      exact mem_arrangement_of_hSeg (hvar (hSeg (domX0 m i) (domXL m i) 9)
        (by simp [domVarSegsFrom_eq])) (by omega) hzb.1.1.le hxL.le)
    rcases lt_or_gt_of_ne hne9 with hlt9 | hgt9
    · cases hAF : allFaces
      · subst hAF
        left; refine ⟨6 * m + 4, by omega, ?_⟩
        simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
        simp only [show ¬(6 * m + 4 ≤ 3 * m) by omega, show 6 * m + 4 ≠ 3 * m + 1 by omega,
          show 6 * m + 4 ≠ 3 * m + 2 by omega, show ¬(6 * m + 4 ≤ 6 * m + 3) by omega,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hzb.1.1, hxL⟩, ⟨by push_cast; linarith, hlt9⟩⟩
      · subst hAF
        by_cases hp : z ∈ domPocketOpen true m i (2 * m + 1)
        · exact Or.inr (Or.inl ⟨2 * m + 1, by omega, hp⟩)
        · have hnot_p : z ∉ domPocketRect true m i (2 * m + 1) := by
            have hps := domVar_pocketSeg_mem hemb (k := 2 * m + 1) (by omega)
            simp only [domPocketCoords_eq] at hps
            simp only [show ¬(2 * m + 1 ≤ m) by omega, ↓reduceIte] at hps
            simp only [domPocketOpen_eq, domPocketCoords_eq] at hp
            simp only [domPocketRect_eq, domPocketCoords_eq]
            simp only [show ¬(2 * m + 1 ≤ m) by omega, ↓reduceIte] at hp ⊢
            exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hp
          simp only [domPocketRect_eq, domPocketCoords_eq] at hnot_p
          simp only [show ¬(2 * m + 1 ≤ m) by omega, Nat.sub_self, Nat.cast_zero, mul_zero,
            add_zero, ↓reduceIte, mem_intRect_iff] at hnot_p
          left; refine ⟨6 * m + 4, by omega, ?_⟩
          simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
          simp only [show ¬(6 * m + 4 ≤ 3 * m) by omega, show 6 * m + 4 ≠ 3 * m + 1 by omega,
            show 6 * m + 4 ≠ 3 * m + 2 by omega, show ¬(6 * m + 4 ≤ 6 * m + 3) by omega,
            ↓reduceIte, notchedRightOpen_eq]
          by_cases h1 : z.1 < ((domXL m i - 1 : ℤ) : ℝ)
          · left; left; exact ⟨⟨hzb.1.1, h1⟩, ⟨by push_cast; linarith, hlt9⟩⟩
          · by_cases h2 : z.2 < ((2 : ℤ) : ℝ)
            · left; right; exact ⟨⟨hzb.1.1, hxL⟩, ⟨by push_cast; linarith, h2⟩⟩
            · have h4 : ((4 : ℤ) : ℝ) < z.2 := by
                by_contra hle
                exact hnot_p ⟨⟨not_lt.mp h1, by push_cast; linarith⟩, ⟨not_lt.mp h2, not_lt.mp hle⟩⟩
              right; exact ⟨⟨hzb.1.1, hxL⟩, ⟨h4, hlt9⟩⟩
    · left; refine ⟨6 * m + 5, by omega, ?_⟩
      simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
      simp only [show ¬(6 * m + 5 ≤ 3 * m) by omega, show 6 * m + 5 ≠ 3 * m + 1 by omega,
        show 6 * m + 5 ≠ 3 * m + 2 by omega, show ¬(6 * m + 5 ≤ 6 * m + 3) by omega,
        show 6 * m + 5 ≠ 6 * m + 4 by omega, ↓reduceIte]
      exact ⟨⟨hzb.1.1, hxL⟩, ⟨hgt9, by push_cast; linarith⟩⟩
  · by_cases hxR : (domXR m i : ℝ) < z.1
    · -- Right side column `(xR, xR+6) × (0, 18)`
      have hne9 : z.2 ≠ ((9 : ℤ) : ℝ) := fun hy => hzna (by
        have : z = (z.1, ((9 : ℤ) : ℝ)) := Prod.ext rfl hy
        rw [this]
        exact mem_arrangement_of_hSeg (hvar (hSeg (domXR m i) (domXR m i + 6) 9)
          (by simp [domVarSegsFrom_eq])) (by omega) hxR.le (by push_cast; linarith [hzb.1.2]))
      rcases lt_or_gt_of_ne hne9 with hlt9 | hgt9
      · left; refine ⟨3 * m + 2, by omega, ?_⟩
        simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
        simp only [show ¬(3 * m + 2 ≤ 3 * m) by omega, show 3 * m + 2 ≠ 3 * m + 1 by omega,
          ↓reduceIte]
        exact ⟨⟨hxR, by push_cast; linarith [hzb.1.2]⟩, ⟨by push_cast; linarith, hlt9⟩⟩
      · cases hAF : allFaces
        · subst hAF
          left; refine ⟨3 * m + 1, by omega, ?_⟩
          simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
          simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨hxR, by push_cast; linarith [hzb.1.2]⟩, ⟨hgt9, by push_cast; linarith⟩⟩
        · subst hAF
          by_cases hp : z ∈ domPocketOpen true m i m
          · exact Or.inr (Or.inl ⟨m, by omega, hp⟩)
          · have hnot_p : z ∉ domPocketRect true m i m := by
              have hps := domVar_pocketSeg_mem hemb (k := m) (by omega)
              simp only [domPocketCoords_eq] at hps; simp only [le_refl, ↓reduceIte] at hps
              simp only [domPocketOpen_eq, domPocketCoords_eq] at hp
              simp only [domPocketRect_eq, domPocketCoords_eq]
              simp only [le_refl, ↓reduceIte] at hp ⊢
              exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hp
            simp only [domPocketRect_eq, domPocketCoords_eq] at hnot_p
            simp only [le_refl, ↓reduceIte, mem_intRect_iff] at hnot_p
            have hxre : (domXR m i : ℝ) = (domXL m i : ℝ) + 18 * (m : ℝ) + 6 := by
              exact_mod_cast (by omega : domXR m i = domXL m i + 18 * (m : ℤ) + 6)
            left; refine ⟨3 * m + 1, by omega, ?_⟩
            simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
            simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, ↓reduceIte, notchedLeftOpen_eq]
            by_cases h1 : ((domXR m i + 1 : ℤ) : ℝ) < z.1
            · left; left; exact ⟨⟨h1, by push_cast; linarith [hzb.1.2]⟩,
                ⟨hgt9, by push_cast; linarith⟩⟩
            · by_cases h2 : z.2 < ((14 : ℤ) : ℝ)
              · left; right; exact ⟨⟨hxR, by push_cast; linarith [hzb.1.2]⟩, ⟨hgt9, h2⟩⟩
              · have h16 : ((16 : ℤ) : ℝ) < z.2 := by
                  by_contra hle
                  exact hnot_p ⟨⟨by push_cast; linarith, by push_cast at h1 ⊢; linarith⟩,
                    ⟨not_lt.mp h2, not_lt.mp hle⟩⟩
                right; exact ⟨⟨hxR, by push_cast; linarith [hzb.1.2]⟩,
                  ⟨h16, by push_cast; linarith⟩⟩
    · -- Middle region `domXL ≤ z.1 ≤ domXR`
      have hle_L : (domXL m i : ℝ) ≤ z.1 := not_lt.mp hxL
      have hle_R : z.1 ≤ (domXR m i : ℝ) := not_lt.mp hxR
      have hne6 : z.2 ≠ ((6 : ℤ) : ℝ) := fun hy => hzna (by
        have : z = (z.1, ((6 : ℤ) : ℝ)) := Prod.ext rfl hy
        rw [this]
        exact mem_arrangement_of_hSeg (hvar (hSeg (domXL m i) (domXR m i) 6)
          (by simp [domVarSegsFrom_eq])) (by omega) hle_L hle_R)
      have hne12 : z.2 ≠ ((12 : ℤ) : ℝ) := fun hy => hzna (by
        have : z = (z.1, ((12 : ℤ) : ℝ)) := Prod.ext rfl hy
        rw [this]
        exact mem_arrangement_of_hSeg (hvar (hSeg (domXL m i) (domXR m i) 12)
          (by simp [domVarSegsFrom_eq])) (by omega) hle_L hle_R)
      by_cases hy6 : z.2 < ((6 : ℤ) : ℝ)
      · -- Bottom band `0 < z.2 < 6`
        by_cases hzeL : z.1 = (domXL m i : ℝ)
        · cases hAF : allFaces
          · subst hAF
            have hv := domVar_vWall_bot_mem hemb (t := 0) (by omega) (Or.inl rfl)
            simp only [Nat.cast_zero, mul_zero, add_zero] at hv
            exact (hzna ((Prod.ext hzeL rfl : z = ((domXL m i : ℝ), z.2)) ▸
              mem_arrangement_of_vSeg hv (by omega) (by push_cast; linarith) hy6.le)).elim
          · subst hAF
            have hnt := domVar_vWall_bot_notched_mem hemb (t := 0) (by omega) rfl
            simp only [Nat.cast_zero, mul_zero, add_zero] at hnt
            have hz_eq : z = ((domXL m i : ℝ), z.2) := Prod.ext hzeL rfl
            have hy2 : ((2 : ℤ) : ℝ) < z.2 := lt_of_not_ge fun h =>
              hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.1 (by omega) (by push_cast; linarith) h)
            have hy4 : z.2 < ((4 : ℤ) : ℝ) := lt_of_not_ge fun h =>
              hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.2 (by omega) h hy6.le)
            right; left; refine ⟨2 * m + 1, by omega, ?_⟩
            simp only [domPocketOpen_eq, domPocketCoords_eq]
            simp only [show ¬(2 * m + 1 ≤ m) by omega, Nat.sub_self, Nat.cast_zero, mul_zero,
              add_zero, ↓reduceIte]
            exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hy2, hy4⟩⟩
        · by_cases hzeR : z.1 = (domXR m i : ℝ)
          · have hv := domVar_vWall_bot_mem hemb (t := 3 * m + 1) le_rfl (Or.inr (by omega))
            rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega] at hv
            exact (hzna ((Prod.ext hzeR rfl : z = ((domXR m i : ℝ), z.2)) ▸
              mem_arrangement_of_vSeg hv (by omega) (by push_cast; linarith) hy6.le)).elim
          · have hgtL : (domXL m i : ℝ) < z.1 := lt_of_le_of_ne hle_L (Ne.symm hzeL)
            have hltR : z.1 < (domXR m i : ℝ) := lt_of_le_of_ne hle_R hzeR
            set fz : ℤ := ⌊(z.1 - (domXL m i : ℝ)) / 6⌋
            have hf0 : 0 ≤ fz := Int.floor_nonneg.mpr (by linarith)
            have hfl : (fz : ℝ) ≤ (z.1 - (domXL m i : ℝ)) / 6 := Int.floor_le _
            have hfu : (z.1 - (domXL m i : ℝ)) / 6 < (fz : ℝ) + 1 := Int.lt_floor_add_one _
            set j : ℕ := fz.toNat
            have hj_eq : (j : ℤ) = fz := Int.toNat_of_nonneg hf0
            have hj_le : j ≤ 3 * m := by
              have hlt_j : (j : ℝ) < 3 * (m : ℝ) + 1 := by
                have hxre : (domXR m i : ℝ) = (domXL m i : ℝ) + 6 * (3 * (m : ℝ) + 1) := by
                  exact_mod_cast hxr
                have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                linarith
              have : (j : ℤ) < 3 * (m : ℤ) + 1 := by exact_mod_cast hlt_j
              omega
            have hx_lo : ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ z.1 := by
              have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
              push_cast; linarith
            have hx_hi : z.1 < ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) := by
              have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
              push_cast; linarith
            by_cases hxeq : z.1 = ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ)
            · by_cases hok : allFaces = false ∨ j % 3 ≠ 0
              · have hv := domVar_vWall_bot_mem hemb (t := j) (by omega) hok
                exact (hzna ((Prod.ext hxeq rfl : z = (_, z.2)) ▸
                  mem_arrangement_of_vSeg hv (by omega) (by push_cast; linarith) hy6.le)).elim
              · push Not at hok
                obtain ⟨hAFt, hj0⟩ := hok
                have hAF : allFaces = true := by cases allFaces <;> simp_all
                subst hAF
                have hnt := domVar_vWall_bot_notched_mem hemb (t := j) (by omega) hj0
                have hz_eq : z = (((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ), z.2) := Prod.ext hxeq rfl
                have hy2 : ((2 : ℤ) : ℝ) < z.2 := lt_of_not_ge fun h =>
                  hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.1 (by omega) (by push_cast; linarith) h)
                have hy4 : z.2 < ((4 : ℤ) : ℝ) := lt_of_not_ge fun h =>
                  hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.2 (by omega) h hy6.le)
                right; left; refine ⟨2 * m + 1 - j / 3, by omega, ?_⟩
                simp only [domPocketOpen_eq, domPocketCoords_eq]
                simp only [show ¬(2 * m + 1 - j / 3 ≤ m) by omega,
                  show 2 * m + 1 - (2 * m + 1 - j / 3) = j / 3 by omega, ↓reduceIte]
                have hjeq : (domXL m i + 18 * ((j / 3 : ℕ) : ℤ) : ℤ) = domXL m i + 6 * (j : ℤ) :=
                  by omega
                have hjeqr : ((domXL m i + 18 * ((j / 3 : ℕ) : ℤ) : ℤ) : ℝ) =
                    ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hjeq
                push_cast at hjeqr hxeq
                exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hy2, hy4⟩⟩
            · have hx_gt : ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) < z.1 :=
                lt_of_le_of_ne hx_lo (Ne.symm hxeq)
              have hbd : (botD j : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hbot j
              set u := 6 * m + 3 - j
              have hu_lt : u < 6 * m + 6 := by omega
              have hju : 6 * m + 3 - u = j := by omega
              cases hAF : allFaces
              · subst hAF
                left; refine ⟨u, hu_lt, ?_⟩
                simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
                  show u ≠ 3 * m + 2 by omega, show u ≤ 6 * m + 3 by omega, hju,
                  Bool.false_eq_true, ↓reduceIte]
                exact ⟨⟨hx_gt, hx_hi⟩, ⟨by linarith, hy6⟩⟩
              · subst hAF
                have hrm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
                rcases hrm with hm0 | hm1 | hm2
                · by_cases hp : z ∈ domPocketOpen true m i (2 * m + 1 - j / 3)
                  · exact Or.inr (Or.inl ⟨2 * m + 1 - j / 3, by omega, hp⟩)
                  · have hnot_p : z ∉ domPocketRect true m i (2 * m + 1 - j / 3) := by
                      have hps := domVar_pocketSeg_mem hemb (k := 2 * m + 1 - j / 3) (by omega)
                      simp only [domPocketCoords_eq] at hps
                      simp only [show ¬(2 * m + 1 - j / 3 ≤ m) by omega, ↓reduceIte] at hps
                      simp only [domPocketOpen_eq, domPocketCoords_eq] at hp
                      simp only [domPocketRect_eq, domPocketCoords_eq]
                      simp only [show ¬(2 * m + 1 - j / 3 ≤ m) by omega, ↓reduceIte] at hp ⊢
                      exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hp
                    simp only [domPocketRect_eq, domPocketCoords_eq] at hnot_p
                    simp only [show ¬(2 * m + 1 - j / 3 ≤ m) by omega,
                      show 2 * m + 1 - (2 * m + 1 - j / 3) = j / 3 by omega, ↓reduceIte,
                      mem_intRect_iff] at hnot_p
                    have hjeq : ((domXL m i + 18 * ((j / 3 : ℕ) : ℤ) : ℤ) : ℝ) =
                        ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) := by
                      exact_mod_cast (by omega :
                        domXL m i + 18 * ((j / 3 : ℕ) : ℤ) = domXL m i + 6 * (j : ℤ))
                    left; refine ⟨u, hu_lt, ?_⟩
                    simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                    simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
                      show u ≠ 3 * m + 2 by omega, show u ≤ 6 * m + 3 by omega, hju, hm0,
                      beq_self_eq_true, ↓reduceIte, notchedLeftOpen_eq]
                    by_cases h1 : ((domXL m i + 6 * (j : ℤ) + 1 : ℤ) : ℝ) < z.1
                    · left; left; exact ⟨⟨h1, hx_hi⟩, ⟨by linarith, hy6⟩⟩
                    · by_cases h2 : z.2 < ((2 : ℤ) : ℝ)
                      · left; right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨by linarith, h2⟩⟩
                      · have h4 : ((4 : ℤ) : ℝ) < z.2 := by
                          by_contra hle; push_cast at hjeq hx_gt h1 ⊢
                          exact hnot_p ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                            ⟨not_lt.mp h2, not_lt.mp hle⟩⟩
                        right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨h4, hy6⟩⟩
                · left; refine ⟨u, hu_lt, ?_⟩
                  simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                  simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
                    show u ≠ 3 * m + 2 by omega, show u ≤ 6 * m + 3 by omega, hju, hm1,
                    show ¬(1 == 0) = true by decide, show ¬(1 == 2) = true by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  exact ⟨⟨hx_gt, hx_hi⟩, ⟨by linarith, hy6⟩⟩
                · by_cases hp : z ∈ domPocketOpen true m i (2 * m + 1 - (j + 1) / 3)
                  · exact Or.inr (Or.inl ⟨2 * m + 1 - (j + 1) / 3, by omega, hp⟩)
                  · have hnot_p : z ∉ domPocketRect true m i (2 * m + 1 - (j + 1) / 3) := by
                      have hps := domVar_pocketSeg_mem hemb (k :=
                        2 * m + 1 - (j + 1) / 3) (by omega)
                      simp only [domPocketCoords_eq] at hps
                      simp only [show ¬(2 * m + 1 - (j + 1) / 3 ≤ m) by omega, ↓reduceIte] at hps
                      simp only [domPocketOpen_eq, domPocketCoords_eq] at hp
                      simp only [domPocketRect_eq, domPocketCoords_eq]
                      simp only [show ¬(2 * m + 1 - (j + 1) / 3 ≤ m) by omega, ↓reduceIte] at hp ⊢
                      exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hp
                    simp only [domPocketRect_eq, domPocketCoords_eq] at hnot_p
                    simp only [show ¬(2 * m + 1 - (j + 1) / 3 ≤ m) by omega,
                      show 2 * m + 1 - (2 * m + 1 - (j + 1) / 3) = (j + 1) / 3 by omega, ↓reduceIte,
                      mem_intRect_iff] at hnot_p
                    have hjeq : ((domXL m i + 18 * (((j + 1) / 3 : ℕ) : ℤ) : ℤ) : ℝ) =
                        ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) := by
                      exact_mod_cast (by omega :
                        domXL m i + 18 * (((j + 1) / 3 : ℕ) : ℤ) = domXL m i + 6 * (j : ℤ) + 6)
                    left; refine ⟨u, hu_lt, ?_⟩
                    simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                    simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
                      show u ≠ 3 * m + 2 by omega, show u ≤ 6 * m + 3 by omega, hju, hm2,
                      show ¬(2 == 0) = true by decide, beq_self_eq_true, Bool.false_eq_true,
                      ↓reduceIte, notchedRightOpen_eq]
                    by_cases h1 : z.1 < ((domXL m i + 6 * (j : ℤ) + 6 - 1 : ℤ) : ℝ)
                    · left; left; exact ⟨⟨hx_gt, h1⟩, ⟨by linarith, hy6⟩⟩
                    · by_cases h2 : z.2 < ((2 : ℤ) : ℝ)
                      · left; right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨by linarith, h2⟩⟩
                      · have h4 : ((4 : ℤ) : ℝ) < z.2 := by
                          by_contra hle; push_cast at hjeq hx_hi h1 ⊢
                          exact hnot_p ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                            ⟨not_lt.mp h2, not_lt.mp hle⟩⟩
                        right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨h4, hy6⟩⟩
      · have hy6_gt : ((6 : ℤ) : ℝ) < z.2 := lt_of_le_of_ne (not_lt.mp hy6) (Ne.symm hne6)
        by_cases hy12 : z.2 < ((12 : ℤ) : ℝ)
        · -- Middle band `6 < z.2 < 12`
          have hgtL : (domXL m i : ℝ) < z.1 :=
            lt_of_le_of_ne hle_L (fun h => hz_not_vL612 h.symm hy6_gt.le hy12.le)
          have hltR : z.1 < (domXR m i : ℝ) :=
            lt_of_le_of_ne hle_R (fun h => hz_not_vR612 h hy6_gt.le hy12.le)
          cases hAF : allFaces
          · subst hAF
            by_cases hex : ∃ k < 2 * m + 2, z ∈ domPocketOpen false m i k
            · exact Or.inr (Or.inl hex)
            · right; right; right
              refine ⟨rfl, ⟨⟨hgtL, hltR⟩, ⟨hy6_gt, hy12⟩⟩, ?_⟩
              simp only [Set.mem_iUnion, not_exists]
              intro k hk'
              have hno : z ∉ domPocketOpen false m i k.1 := fun h => hex ⟨k.1, k.2, h⟩
              have hps := domVar_pocketSeg_mem hemb k.2
              simp only [domPocketCoords_eq] at hps
              simp only [domPocketOpen_eq, domPocketCoords_eq] at hno
              simp only [domPocketRect_eq, domPocketCoords_eq] at hk'
              by_cases hkm : k.1 ≤ m
              · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hps hno hk'
                exact not_mem_rect_of_not_open_and_not_arr (by split_ifs <;> omega) (by omega)
                  hps hzna hno hk'
              · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at hps hno hk'
                exact not_mem_rect_of_not_open_and_not_arr (by split_ifs <;> omega) (by omega)
                  hps hzna hno hk'
          · subst hAF
            exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hgtL, hltR⟩, ⟨hy6_gt, hy12⟩⟩))
        · -- Top band `12 < z.2 < 18`
          have hy12_gt : ((12 : ℤ) : ℝ) < z.2 := lt_of_le_of_ne (not_lt.mp hy12) (Ne.symm hne12)
          by_cases hzeL : z.1 = (domXL m i : ℝ)
          · have hv := domVar_vWall_top_mem hemb (t := 0) (by omega) (Or.inr (by omega))
            simp only [Nat.cast_zero, mul_zero, add_zero] at hv
            exact (hzna ((Prod.ext hzeL rfl : z = ((domXL m i : ℝ), z.2)) ▸
              mem_arrangement_of_vSeg hv (by omega) hy12_gt.le (by push_cast; linarith))).elim
          · by_cases hzeR : z.1 = (domXR m i : ℝ)
            · cases hAF : allFaces
              · subst hAF
                have hv := domVar_vWall_top_mem hemb (t := 3 * m + 1) le_rfl (Or.inl rfl)
                rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega] at hv
                exact (hzna ((Prod.ext hzeR rfl : z = ((domXR m i : ℝ), z.2)) ▸
                  mem_arrangement_of_vSeg hv (by omega) hy12_gt.le (by push_cast; linarith))).elim
              · subst hAF
                have hnt := domVar_vWall_top_notched_mem hemb (t := 3 * m + 1) le_rfl (by omega)
                rw [show domXL m i + 6 * ((3 * m + 1 : ℕ) : ℤ) = domXR m i by omega] at hnt
                have hz_eq : z = ((domXR m i : ℝ), z.2) := Prod.ext hzeR rfl
                have hy14 : ((14 : ℤ) : ℝ) < z.2 := lt_of_not_ge fun h =>
                  hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.1 (by omega) hy12_gt.le h)
                have hy16 : z.2 < ((16 : ℤ) : ℝ) := lt_of_not_ge fun h =>
                  hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.2 (by omega) h (by push_cast; linarith))
                right; left; refine ⟨m, by omega, ?_⟩
                simp only [domPocketOpen_eq, domPocketCoords_eq]; simp only [le_refl, ↓reduceIte]
                have hxre : (domXR m i : ℝ) = (domXL m i : ℝ) + 18 * (m : ℝ) + 6 := by
                  exact_mod_cast (by omega : domXR m i = domXL m i + 18 * (m : ℤ) + 6)
                exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hy14, hy16⟩⟩
            · have hgtL : (domXL m i : ℝ) < z.1 := lt_of_le_of_ne hle_L (Ne.symm hzeL)
              have hltR : z.1 < (domXR m i : ℝ) := lt_of_le_of_ne hle_R hzeR
              set fz : ℤ := ⌊(z.1 - (domXL m i : ℝ)) / 6⌋
              have hf0 : 0 ≤ fz := Int.floor_nonneg.mpr (by linarith)
              have hfl : (fz : ℝ) ≤ (z.1 - (domXL m i : ℝ)) / 6 := Int.floor_le _
              have hfu : (z.1 - (domXL m i : ℝ)) / 6 < (fz : ℝ) + 1 := Int.lt_floor_add_one _
              set j : ℕ := fz.toNat
              have hj_eq : (j : ℤ) = fz := Int.toNat_of_nonneg hf0
              have hj_le : j ≤ 3 * m := by
                have hlt_j : (j : ℝ) < 3 * (m : ℝ) + 1 := by
                  have hxre : (domXR m i : ℝ) = (domXL m i : ℝ) + 6 * (3 * (m : ℝ) + 1) := by
                    exact_mod_cast hxr
                  have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                  linarith
                have : (j : ℤ) < 3 * (m : ℤ) + 1 := by exact_mod_cast hlt_j
                omega
              have hx_lo : ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ z.1 := by
                have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                push_cast; linarith
              have hx_hi : z.1 < ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) := by
                have hjr : (j : ℝ) = (fz : ℝ) := by exact_mod_cast hj_eq
                push_cast; linarith
              by_cases hxeq : z.1 = ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ)
              · by_cases hok : allFaces = false ∨ j % 3 ≠ 1
                · have hv := domVar_vWall_top_mem hemb (t := j) (by omega) hok
                  exact (hzna ((Prod.ext hxeq rfl : z = (_, z.2)) ▸
                    mem_arrangement_of_vSeg hv (by omega) hy12_gt.le (by push_cast; linarith))).elim
                · push Not at hok
                  obtain ⟨hAFt, hj1⟩ := hok
                  have hAF : allFaces = true := by cases allFaces <;> simp_all
                  subst hAF
                  have hnt := domVar_vWall_top_notched_mem hemb (t := j) (by omega) hj1
                  have hz_eq : z = (((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ), z.2) := Prod.ext hxeq rfl
                  have hy14 : ((14 : ℤ) : ℝ) < z.2 := lt_of_not_ge fun h =>
                    hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.1 (by omega) hy12_gt.le h)
                  have hy16 : z.2 < ((16 : ℤ) : ℝ) := lt_of_not_ge fun h =>
                    hzna (hz_eq ▸ mem_arrangement_of_vSeg hnt.2 (by omega) h
                      (by push_cast; linarith))
                  right; left; refine ⟨j / 3, by omega, ?_⟩
                  simp only [domPocketOpen_eq, domPocketCoords_eq]
                  simp only [show j / 3 ≤ m by omega, ↓reduceIte]
                  have hjeq : (domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 6 : ℤ) =
                      domXL m i + 6 * (j : ℤ) := by omega
                  have hjeqr : ((domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
                      ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hjeq
                  push_cast at hjeqr hxeq
                  exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hy14, hy16⟩⟩
              · have hx_gt : ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) < z.1 :=
                  lt_of_le_of_ne hx_lo (Ne.symm hxeq)
                have hth : (18 : ℝ) ≤ (topH j : ℝ) := by exact_mod_cast htop j
                cases hAF : allFaces
                · subst hAF
                  left; refine ⟨j, by omega, ?_⟩
                  simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                  simp only [hj_le, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨⟨hx_gt, hx_hi⟩, ⟨hy12_gt, by linarith⟩⟩
                · subst hAF
                  have hrm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
                  rcases hrm with hm0 | hm1 | hm2
                  · by_cases hp : z ∈ domPocketOpen true m i (j / 3)
                    · exact Or.inr (Or.inl ⟨j / 3, by omega, hp⟩)
                    · have hnot_p : z ∉ domPocketRect true m i (j / 3) := by
                        have hps := domVar_pocketSeg_mem hemb (k := j / 3) (by omega)
                        simp only [domPocketCoords_eq] at hps
                        simp only [show j / 3 ≤ m by omega, ↓reduceIte] at hps
                        simp only [domPocketOpen_eq, domPocketCoords_eq] at hp
                        simp only [domPocketRect_eq, domPocketCoords_eq]
                        simp only [show j / 3 ≤ m by omega, ↓reduceIte] at hp ⊢
                        exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hp
                      simp only [domPocketRect_eq, domPocketCoords_eq] at hnot_p
                      simp only [show j / 3 ≤ m by omega, ↓reduceIte, mem_intRect_iff] at hnot_p
                      have hjeq : ((domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
                          ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) := by
                        exact_mod_cast (by omega :
                          domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 6 = domXL m i + 6 * (j : ℤ) + 6)
                      left; refine ⟨j, by omega, ?_⟩
                      simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                      simp only [hj_le, hm0, beq_self_eq_true, ↓reduceIte, notchedRightOpen_eq]
                      by_cases h1 : z.1 < ((domXL m i + 6 * (j : ℤ) + 6 - 1 : ℤ) : ℝ)
                      · left; left; exact ⟨⟨hx_gt, h1⟩, ⟨hy12_gt, by linarith⟩⟩
                      · by_cases h2 : z.2 < ((14 : ℤ) : ℝ)
                        · left; right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨hy12_gt, h2⟩⟩
                        · have h16 : ((16 : ℤ) : ℝ) < z.2 := by
                            by_contra hle; push_cast at hjeq hx_hi h1 ⊢
                            exact hnot_p ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                              ⟨not_lt.mp h2, not_lt.mp hle⟩⟩
                          right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨h16, by linarith⟩⟩
                  · by_cases hp : z ∈ domPocketOpen true m i (j / 3)
                    · exact Or.inr (Or.inl ⟨j / 3, by omega, hp⟩)
                    · have hnot_p : z ∉ domPocketRect true m i (j / 3) := by
                        have hps := domVar_pocketSeg_mem hemb (k := j / 3) (by omega)
                        simp only [domPocketCoords_eq] at hps
                        simp only [show j / 3 ≤ m by omega, ↓reduceIte] at hps
                        simp only [domPocketOpen_eq, domPocketCoords_eq] at hp
                        simp only [domPocketRect_eq, domPocketCoords_eq]
                        simp only [show j / 3 ≤ m by omega, ↓reduceIte] at hp ⊢
                        exact not_mem_rect_of_not_open_and_not_arr (by omega) (by omega) hps hzna hp
                      simp only [domPocketRect_eq, domPocketCoords_eq] at hnot_p
                      simp only [show j / 3 ≤ m by omega, ↓reduceIte, mem_intRect_iff] at hnot_p
                      have hjeq : ((domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 6 : ℤ) : ℝ) =
                          ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) := by
                        exact_mod_cast (by omega :
                          domXL m i + 18 * ((j / 3 : ℕ) : ℤ) + 6 = domXL m i + 6 * (j : ℤ))
                      left; refine ⟨j, by omega, ?_⟩
                      simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                      simp only [hj_le, hm1, show ¬(1 == 0) = true by decide, beq_self_eq_true,
                        Bool.false_eq_true, ↓reduceIte, notchedLeftOpen_eq]
                      by_cases h1 : ((domXL m i + 6 * (j : ℤ) + 1 : ℤ) : ℝ) < z.1
                      · left; left; exact ⟨⟨h1, hx_hi⟩, ⟨hy12_gt, by linarith⟩⟩
                      · by_cases h2 : z.2 < ((14 : ℤ) : ℝ)
                        · left; right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨hy12_gt, h2⟩⟩
                        · have h16 : ((16 : ℤ) : ℝ) < z.2 := by
                            by_contra hle; push_cast at hjeq hx_gt h1 ⊢
                            exact hnot_p ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                              ⟨not_lt.mp h2, not_lt.mp hle⟩⟩
                          right; exact ⟨⟨hx_gt, hx_hi⟩, ⟨h16, by linarith⟩⟩
                  · left; refine ⟨j, by omega, ?_⟩
                    simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
                    simp only [hj_le, hm2, show ¬(2 == 0) = true by decide,
                      show ¬(2 == 1) = true by decide, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨⟨hx_gt, hx_hi⟩, ⟨hy12_gt, by linarith⟩⟩

end Papers.arxiv_1809_07214

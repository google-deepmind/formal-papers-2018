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

public import Papers.arxiv_1809_07214.GridStabbing
public import Papers.arxiv_1809_07214.LocalityPlanar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Red-Blue Drawing and Local-Search Bound for Rectilinear Subdivisions

Constructs an explicit injective piecewise-linear drawing in `ℂ` of the red-blue face graph for
any subcollection `F' ⊆ boundedFaces segs` of a valid rectilinear subdivision
(`subdivision_satisfiesLocalityCondition`), and deduces the combined local-search approximation
bound handling overlapping `R ∩ B` (`kLocalOptimum_card_le_of_subdivision`).
-/

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal

public section

/-! ### 3. Explicit Injective Piecewise-Linear Planar Drawing for Rectilinear Subdivisions -/

/-- The subset of grid vertices (`Point`) stabbing a given closed face `f ⊆ ℝ × ℝ`. -/
@[expose] def faceVertexRange (f : Set (ℝ × ℝ)) : Set Point :=
  {p | realPoint p ∈ f}

private def toComplex (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma toComplex_re (p : ℝ × ℝ) : (toComplex p).re = p.1 := by
  simp [toComplex]

private lemma toComplex_im (p : ℝ × ℝ) : (toComplex p).im = p.2 := by
  simp [toComplex]

private lemma injective_toComplex : Function.Injective toComplex := by
  intro p q h
  exact Prod.ext
    (by simpa [toComplex_re] using congrArg Complex.re h)
    (by simpa [toComplex_im] using congrArg Complex.im h)

private lemma path_segment_toComplex (a b : ℝ × ℝ) (t : unitInterval) :
    _root_.Path.segment (toComplex a) (toComplex b) t =
      toComplex ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1,
        (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2) := by
  have hseg : _root_.Path.segment (toComplex a) (toComplex b) t =
      AffineMap.lineMap (toComplex a) (toComplex b) (t : ℝ) := by
    rw [← _root_.Path.extend_extends', _root_.Path.eqOn_extend_segment _ _ t.2]
  rw [hseg, AffineMap.lineMap_apply_module]
  apply Complex.ext <;> simp [toComplex]

private lemma injective_path_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    {γ₁ : _root_.Path a b} {γ₂ : _root_.Path b c}
    (h₁ : Function.Injective γ₁) (h₂ : Function.Injective γ₂)
    (hdisj : Disjoint (γ₁ '' Set.Iio (1 : unitInterval)) (γ₂ '' Set.Ioi (0 : unitInterval))) :
    Function.Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [hs, ht, ↓reduceDIte] at hst
    have hval := congrArg Subtype.val (h₁ hst)
    dsimp only at hval
    exact Subtype.ext (by linarith)
  · simp only [hs, ht, ↓reduceDIte] at hst
    by_cases hs_eq : (s : ℝ) = 1 / 2
    · have h1 : (⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ :
          unitInterval) = 1 := Subtype.ext (by dsimp; linarith)
      have h1' :
          γ₁ ⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ = b := by
        rw [h1, γ₁.target]
      have hst' : γ₂ 0 = γ₂ ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ :=
        γ₂.source.trans (h1'.symm.trans hst)
      have hval := congrArg Subtype.val (h₂ hst')
      simp only [Set.Icc.coe_zero] at hval
      linarith
    · have hs_lt : (s : ℝ) < 1 / 2 := lt_of_le_of_ne hs hs_eq
      have hmem1 : γ₁ ⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ ∈
          γ₁ '' Set.Iio (1 : unitInterval) :=
        ⟨_, show (2 * (s : ℝ)) < 1 by linarith, rfl⟩
      have hmem2 : γ₂ ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ ∈
          γ₂ '' Set.Ioi (0 : unitInterval) :=
        ⟨_, show (0 : ℝ) < 2 * (t : ℝ) - 1 by linarith, rfl⟩
      exact (Set.disjoint_left.mp hdisj hmem1 (hst ▸ hmem2)).elim
  · simp only [hs, ht, ↓reduceDIte] at hst
    by_cases ht_eq : (t : ℝ) = 1 / 2
    · have h1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :
          unitInterval) = 1 := Subtype.ext (by dsimp; linarith)
      have h1' :
          γ₁ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ = b := by
        rw [h1, γ₁.target]
      have hst' : γ₂ 0 = γ₂ ⟨2 * (s : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩ :=
        γ₂.source.trans (h1'.symm.trans hst.symm)
      have hval := congrArg Subtype.val (h₂ hst')
      simp only [Set.Icc.coe_zero] at hval
      linarith
    · have ht_lt : (t : ℝ) < 1 / 2 := lt_of_le_of_ne ht ht_eq
      have hmem1 : γ₁ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ ∈
          γ₁ '' Set.Iio (1 : unitInterval) :=
        ⟨_, show (2 * (t : ℝ)) < 1 by linarith, rfl⟩
      have hmem2 : γ₂ ⟨2 * (s : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩ ∈
          γ₂ '' Set.Ioi (0 : unitInterval) :=
        ⟨_, show (0 : ℝ) < 2 * (s : ℝ) - 1 by linarith, rfl⟩
      exact (Set.disjoint_left.mp hdisj hmem1 (hst.symm ▸ hmem2)).elim
  · simp only [hs, ht, ↓reduceDIte] at hst
    have hval := congrArg Subtype.val (h₂ hst)
    dsimp only at hval
    exact Subtype.ext (by linarith)

private lemma path_trans_mem_Ioo {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ₁ : _root_.Path a b) (γ₂ : _root_.Path b c)
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    (γ₁.trans γ₂) t ∈ γ₁ '' Set.Ioo (0 : unitInterval) 1 ∨
    (γ₁.trans γ₂) t = b ∨
    (γ₁.trans γ₂) t ∈ γ₂ '' Set.Ioo (0 : unitInterval) 1 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.trans_apply]
  by_cases h : (t : ℝ) ≤ 1 / 2
  · simp only [h, ↓reduceDIte]
    by_cases heq : (t : ℝ) = 1 / 2
    · right; left
      have h1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ :
          unitInterval) = 1 := Subtype.ext (by dsimp; linarith)
      rw [h1, γ₁.target]
    · left
      exact ⟨⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩,
        ⟨show (0 : ℝ) < 2 * (t : ℝ) by linarith,
         show 2 * (t : ℝ) < 1 by linarith [lt_of_le_of_ne h heq]⟩, rfl⟩
  · simp only [h, ↓reduceDIte]
    right; right
    exact ⟨⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩,
      ⟨show (0 : ℝ) < 2 * (t : ℝ) - 1 by linarith,
       show 2 * (t : ℝ) - 1 < 1 by linarith⟩, rfl⟩

private lemma realPoint_mem_arrangement_of_mem_subdivisionVertices {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) {p : Point} (hp : p ∈ subdivisionVertices segs) :
    realPoint p ∈ arrangement segs := by
  rw [mem_subdivisionVertices_iff, mem_subdivisionVertexList_iff] at hp
  rcases hp with ⟨s, hs, rfl | rfl⟩ | ⟨s, hs, t, _, hst⟩
  · exact mem_arrangement_iff.mpr ⟨s, hs, left_mem_segment ℝ _ _⟩
  · exact mem_arrangement_iff.mpr ⟨s, hs, right_mem_segment ℝ _ _⟩
  · rw [hvIntersection_eq] at hst
    split_ifs at hst with hcond
    cases hst
    rw [mem_arrangement_iff]
    refine ⟨s, hs, ?_⟩
    rw [mem_segment_axisAligned_iff (hval s hs)]
    right
    refine ⟨hcond.1, by simp [realPoint], ?_, ?_⟩
    · have : ((min s.1.1 s.2.1 : ℤ) : ℝ) ≤ (t.1.1 : ℝ) := by exact_mod_cast hcond.2.2.1
      simpa [realPoint, Int.cast_min] using this
    · have : (t.1.1 : ℝ) ≤ ((max s.1.1 s.2.1 : ℤ) : ℝ) := by exact_mod_cast hcond.2.2.2.1
      simpa [realPoint, Int.cast_max] using this

/-- Midpoint of the shared grid edge between two adjacent Hanan grid cells. -/
private noncomputable def edgeMid (segs : SubdivisionInput) (c₁ c₂ : GridCell segs) : ℝ × ℝ :=
  if c₂.1.1 = c₁.1.1 + 1 then
    (xAt segs (c₁.1.1 + 1), (yAt segs c₁.2.1 + yAt segs (c₁.2.1 + 1)) / 2)
  else if c₁.1.1 = c₂.1.1 + 1 then
    (xAt segs (c₂.1.1 + 1), (yAt segs c₂.2.1 + yAt segs (c₂.2.1 + 1)) / 2)
  else if c₂.2.1 = c₁.2.1 + 1 then
    ((xAt segs c₁.1.1 + xAt segs (c₁.1.1 + 1)) / 2, yAt segs (c₁.2.1 + 1))
  else
    ((xAt segs c₂.1.1 + xAt segs (c₂.1.1 + 1)) / 2, yAt segs (c₂.2.1 + 1))

private lemma gridGraph_adj_cells_cases {segs : SubdivisionInput} {c₁ c₂ : GridCell segs}
    (hadj : (gridGraph segs).Adj (some c₁) (some c₂)) :
    (c₂.1.1 = c₁.1.1 + 1 ∧ c₂.2 = c₁.2 ∧ vWall segs (c₁.1.1 + 1) c₁.2.1 = false) ∨
    (c₁.1.1 = c₂.1.1 + 1 ∧ c₁.2 = c₂.2 ∧ vWall segs (c₂.1.1 + 1) c₂.2.1 = false) ∨
    (c₂.2.1 = c₁.2.1 + 1 ∧ c₂.1 = c₁.1 ∧ hWall segs c₁.1.1 (c₁.2.1 + 1) = false) ∨
    (c₁.2.1 = c₂.2.1 + 1 ∧ c₁.1 = c₂.1 ∧ hWall segs c₂.1.1 (c₂.2.1 + 1) = false) := by
  rcases hadj.2 with h | h
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

private lemma edgeMid_spec {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    {c₁ c₂ : GridCell segs} (hadj : (gridGraph segs).Adj (some c₁) (some c₂)) :
    edgeMid segs c₁ c₂ ∈ closedCell segs c₁ ∧
    edgeMid segs c₁ c₂ ∈ closedCell segs c₂ ∧
    edgeMid segs c₁ c₂ ∉ arrangement segs ∧
    (∀ d : GridCell segs, edgeMid segs c₁ c₂ ∉ openCell segs d) ∧
    (∀ d : GridCell segs, edgeMid segs c₁ c₂ ∈ closedCell segs d → d = c₁ ∨ d = c₂) := by
  have hx1 := (cell_bounds_lt c₁).1
  have hy1 := (cell_bounds_lt c₁).2
  have hx2 := (cell_bounds_lt c₂).1
  have hy2 := (cell_bounds_lt c₂).2
  have hne_open_x : ∀ (k : ℕ) (hk : k < (xCoords segs).length) (d : GridCell segs) (y : ℝ),
      (xAt segs k, y) ∉ openCell segs d := by
    intro k hk d y hmem
    have hlt := hmem.1
    have h1 : xInt segs d.1.1 < xInt segs k := Int.cast_lt.mp hlt.1
    have h2 : xInt segs k < xInt segs (d.1.1 + 1) := Int.cast_lt.mp hlt.2
    have hmem_k : xInt segs k ∈ xCoords segs := xInt_mem_xCoords hk
    rcases mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt d.1) hmem_k with
      h | h
    · change xInt segs k ≤ xInt segs d.1.1 at h; omega
    · change xInt segs (d.1.1 + 1) ≤ xInt segs k at h; omega
  have hne_open_y : ∀ (k : ℕ) (hk : k < (yCoords segs).length) (d : GridCell segs) (x : ℝ),
      (x, yAt segs k) ∉ openCell segs d := by
    intro k hk d x hmem
    have hlt := hmem.2
    have h1 : yInt segs d.2.1 < yInt segs k := Int.cast_lt.mp hlt.1
    have h2 : yInt segs k < yInt segs (d.2.1 + 1) := Int.cast_lt.mp hlt.2
    have hmem_k : yInt segs k ∈ yCoords segs := yInt_mem_yCoords hk
    rcases mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt d.2) hmem_k with
      h | h
    · change yInt segs k ≤ yInt segs d.2.1 at h; omega
    · change yInt segs (d.2.1 + 1) ≤ yInt segs k at h; omega
  have hcol_adj : ∀ (k : ℕ) (hk : k < (xCoords segs).length) (d : GridCell segs),
      xAt segs d.1.1 ≤ xAt segs k → xAt segs k ≤ xAt segs (d.1.1 + 1) →
      d.1.1 = k ∨ d.1.1 + 1 = k := by
    intro k hk d hlo hhi
    have hloZ : xInt segs d.1.1 ≤ xInt segs k := Int.cast_le.mp hlo
    have hhiZ : xInt segs k ≤ xInt segs (d.1.1 + 1) := Int.cast_le.mp hhi
    by_contra hne
    push Not at hne
    have hlt1 : d.1.1 < k ∨ k < d.1.1 := lt_or_gt_of_ne hne.1
    rcases hlt1 with h1 | h1
    · have h2 : d.1.1 + 1 < k := by omega
      have := xInt_lt_xInt h2 hk
      omega
    · have := xInt_lt_xInt h1 (Nat.lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt d.1))
      omega
  have hrow_adj : ∀ (k : ℕ) (hk : k < (yCoords segs).length) (d : GridCell segs),
      yAt segs d.2.1 ≤ yAt segs k → yAt segs k ≤ yAt segs (d.2.1 + 1) →
      d.2.1 = k ∨ d.2.1 + 1 = k := by
    intro k hk d hlo hhi
    have hloZ : yInt segs d.2.1 ≤ yInt segs k := Int.cast_le.mp hlo
    have hhiZ : yInt segs k ≤ yInt segs (d.2.1 + 1) := Int.cast_le.mp hhi
    by_contra hne
    push Not at hne
    have hlt1 : d.2.1 < k ∨ k < d.2.1 := lt_or_gt_of_ne hne.1
    rcases hlt1 with h1 | h1
    · have h2 : d.2.1 + 1 < k := by omega
      have := yInt_lt_yInt h2 hk
      omega
    · have := yInt_lt_yInt h1 (Nat.lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt d.2))
      omega
  have hrow_mid : ∀ (j : Fin (yCount segs)) (d : GridCell segs),
      yAt segs d.2.1 ≤ (yAt segs j.1 + yAt segs (j.1 + 1)) / 2 →
      (yAt segs j.1 + yAt segs (j.1 + 1)) / 2 ≤ yAt segs (d.2.1 + 1) →
      d.2 = j := by
    intro j d hlo hhi
    have hjlt : yAt segs j.1 < yAt segs (j.1 + 1) :=
      yAt_lt_yAt (Nat.lt_succ_self _) (fin_y_succ_lt j)
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : yAt segs (d.2.1 + 1) ≤ yAt segs j.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt j))
      linarith
    · have : yAt segs (j.1 + 1) ≤ yAt segs d.2.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt d.2))
      linarith
  have hcol_mid : ∀ (i : Fin (xCount segs)) (d : GridCell segs),
      xAt segs d.1.1 ≤ (xAt segs i.1 + xAt segs (i.1 + 1)) / 2 →
      (xAt segs i.1 + xAt segs (i.1 + 1)) / 2 ≤ xAt segs (d.1.1 + 1) →
      d.1 = i := by
    intro i d hlo hhi
    have hilt : xAt segs i.1 < xAt segs (i.1 + 1) :=
      xAt_lt_xAt (Nat.lt_succ_self _) (fin_x_succ_lt i)
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : xAt segs (d.1.1 + 1) ≤ xAt segs i.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt i))
      linarith
    · have : xAt segs (i.1 + 1) ≤ xAt segs d.1.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt d.1))
      linarith
  rcases gridGraph_adj_cells_cases hadj with
    ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩ | ⟨hy, hx, hw⟩ | ⟨hy, hx, hw⟩
  · have hmid : edgeMid segs c₁ c₂ =
        (xAt segs (c₁.1.1 + 1), (yAt segs c₁.2.1 + yAt segs (c₁.2.1 + 1)) / 2) := by
      unfold edgeMid; simp [hx]
    have hyv : c₂.2.1 = c₁.2.1 := congrArg Fin.val hy
    rw [hmid]
    refine ⟨⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by rw [hx], by rw [← hx]; linarith⟩,
        ⟨by rw [hyv]; linarith, by rw [hyv]; linarith⟩⟩,
      ?_, fun d => hne_open_x _ (fin_x_succ_lt c₁.1) d _, ?_⟩
    · intro hmem
      have hvw := (mem_arrangement_on_vEdge hval (fin_y_succ_lt c₁.2)
        ⟨by linarith, by linarith⟩).mp hmem
      simp [hw] at hvw
    · intro d hd
      have hd2 := hrow_mid c₁.2 d hd.2.1 hd.2.2
      rcases hcol_adj (c₁.1.1 + 1) (fin_x_succ_lt c₁.1) d hd.1.1 hd.1.2 with h | h
      · right; exact Prod.ext (Fin.ext (by omega)) (hd2.trans hy.symm)
      · left; exact Prod.ext (Fin.ext (by omega)) hd2
  · have hmid : edgeMid segs c₁ c₂ =
        (xAt segs (c₂.1.1 + 1), (yAt segs c₂.2.1 + yAt segs (c₂.2.1 + 1)) / 2) := by
      unfold edgeMid
      have hne : c₂.1.1 ≠ c₁.1.1 + 1 := by omega
      simp only [hne, ↓reduceIte]
      simp only [hx, ↓reduceIte]
    have hyv : c₁.2.1 = c₂.2.1 := congrArg Fin.val hy
    rw [hmid]
    refine ⟨⟨⟨by rw [hx], by rw [← hx]; linarith⟩,
        ⟨by rw [hyv]; linarith, by rw [hyv]; linarith⟩⟩,
      ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩,
      ?_, fun d => hne_open_x _ (fin_x_succ_lt c₂.1) d _, ?_⟩
    · intro hmem
      have hvw := (mem_arrangement_on_vEdge hval (fin_y_succ_lt c₂.2)
        ⟨by linarith, by linarith⟩).mp hmem
      simp [hw] at hvw
    · intro d hd
      have hd2 := hrow_mid c₂.2 d hd.2.1 hd.2.2
      rcases hcol_adj (c₂.1.1 + 1) (fin_x_succ_lt c₂.1) d hd.1.1 hd.1.2 with h | h
      · left; exact Prod.ext (Fin.ext (by omega)) (hd2.trans hy.symm)
      · right; exact Prod.ext (Fin.ext (by omega)) hd2
  · have hmid : edgeMid segs c₁ c₂ =
        ((xAt segs c₁.1.1 + xAt segs (c₁.1.1 + 1)) / 2, yAt segs (c₁.2.1 + 1)) := by
      unfold edgeMid
      have hne1 : c₂.1.1 ≠ c₁.1.1 + 1 := by rw [hx]; omega
      have hne2 : c₁.1.1 ≠ c₂.1.1 + 1 := by rw [hx]; omega
      simp [hne1, hne2, hy]
    have hxv : c₂.1.1 = c₁.1.1 := congrArg Fin.val hx
    rw [hmid]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩⟩,
      ⟨⟨by rw [hxv]; linarith, by rw [hxv]; linarith⟩,
        ⟨by rw [hy], by rw [← hy]; linarith⟩⟩,
      ?_, fun d => hne_open_y _ (fin_y_succ_lt c₁.2) d _, ?_⟩
    · intro hmem
      have hhw := (mem_arrangement_on_hEdge hval (fin_x_succ_lt c₁.1)
        ⟨by linarith, by linarith⟩).mp hmem
      simp [hw] at hhw
    · intro d hd
      have hd1 := hcol_mid c₁.1 d hd.1.1 hd.1.2
      rcases hrow_adj (c₁.2.1 + 1) (fin_y_succ_lt c₁.2) d hd.2.1 hd.2.2 with h | h
      · right; exact Prod.ext (hd1.trans hx.symm) (Fin.ext (by omega))
      · left; exact Prod.ext hd1 (Fin.ext (by omega))
  · have hmid : edgeMid segs c₁ c₂ =
        ((xAt segs c₂.1.1 + xAt segs (c₂.1.1 + 1)) / 2, yAt segs (c₂.2.1 + 1)) := by
      unfold edgeMid
      have hne1 : c₂.1.1 ≠ c₁.1.1 + 1 := by rw [hx]; omega
      have hne2 : c₁.1.1 ≠ c₂.1.1 + 1 := by rw [hx]; omega
      have hne3 : c₂.2.1 ≠ c₁.2.1 + 1 := by omega
      simp [hne1, hne2, hne3]
    have hxv : c₁.1.1 = c₂.1.1 := congrArg Fin.val hx
    rw [hmid]
    refine ⟨⟨⟨by rw [hxv]; linarith, by rw [hxv]; linarith⟩,
        ⟨by rw [hy], by rw [← hy]; linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩⟩,
      ?_, fun d => hne_open_y _ (fin_y_succ_lt c₂.2) d _, ?_⟩
    · intro hmem
      have hhw := (mem_arrangement_on_hEdge hval (fin_x_succ_lt c₂.1)
        ⟨by linarith, by linarith⟩).mp hmem
      simp [hw] at hhw
    · intro d hd
      have hd1 := hcol_mid c₂.1 d hd.1.1 hd.1.2
      rcases hrow_adj (c₂.2.1 + 1) (fin_y_succ_lt c₂.2) d hd.2.1 hd.2.2 with h | h
      · left; exact Prod.ext (hd1.trans hx.symm) (Fin.ext (by omega))
      · right; exact Prod.ext hd1 (Fin.ext (by omega))

private lemma openCell_disjoint_of_ne {segs : SubdivisionInput} {c₁ c₂ : GridCell segs}
    (hne : c₁ ≠ c₂) : Disjoint (openCell segs c₁) (openCell segs c₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  apply Prod.ext <;> apply Fin.ext
  · by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : xAt segs (c₁.1.1 + 1) ≤ xAt segs c₂.1.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt c₂.1))
      linarith [hp₁.1.2, hp₂.1.1]
    · have : xAt segs (c₂.1.1 + 1) ≤ xAt segs c₁.1.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_x_succ_lt c₁.1))
      linarith [hp₂.1.2, hp₁.1.1]
  · by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : yAt segs (c₁.2.1 + 1) ≤ yAt segs c₂.2.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt c₂.2))
      linarith [hp₁.2.2, hp₂.2.1]
    · have : yAt segs (c₂.2.1 + 1) ≤ yAt segs c₁.2.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega)
          (Nat.lt_trans (Nat.lt_succ_self _) (fin_y_succ_lt c₁.2))
      linarith [hp₂.2.2, hp₁.2.1]

/-- Two-segment V-arc inside a single Hanan grid cell `c` from boundary point `a` through
`cellCenter c` to boundary point `b`. -/
private noncomputable def cellArc (segs : SubdivisionInput) (c : GridCell segs) (a b : ℝ × ℝ) :
    _root_.Path (toComplex a) (toComplex b) :=
  (_root_.Path.segment (toComplex a) (toComplex (cellCenter segs c))).trans
    (_root_.Path.segment (toComplex (cellCenter segs c)) (toComplex b))

private lemma segment_to_center_mem_openCell {segs : SubdivisionInput} (c : GridCell segs)
    {q : ℝ × ℝ} (hq : q ∈ closedCell segs c) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * q.1 + t * (cellCenter segs c).1,
      (1 - t) * q.2 + t * (cellCenter segs c).2) ∈ openCell segs c := by
  have hc := cellCenter_mem_openCell c
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2,
    hc.1.1, hc.1.2, hc.2.1, hc.2.2]

private lemma cellArc_spec {segs : SubdivisionInput} (c : GridCell segs)
    {a b : ℝ × ℝ}
    (ha : a ∈ closedCell segs c) (ha_bd : a ∉ openCell segs c)
    (hb : b ∈ closedCell segs c) (hb_bd : b ∉ openCell segs c)
    (hab : a ≠ b) :
    Function.Injective (cellArc segs c a b) ∧
    ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
      ∃ p ∈ openCell segs c, cellArc segs c a b t = toComplex p := by
  set ctr := cellCenter segs c with hctr_def
  have hctr : ctr ∈ openCell segs c := cellCenter_mem_openCell c
  have hac : a ≠ ctr := fun h => ha_bd (h ▸ hctr)
  have hcb : ctr ≠ b := fun h => hb_bd (h ▸ hctr)
  have h1 : Function.Injective (_root_.Path.segment (toComplex a) (toComplex ctr)) :=
    _root_.Path.segment_injective_of_ne (injective_toComplex.ne hac)
  have h2 : Function.Injective (_root_.Path.segment (toComplex ctr) (toComplex b)) :=
    _root_.Path.segment_injective_of_ne (injective_toComplex.ne hcb)
  -- Box norm `max (|p.1 - ctr.1| * dy) (|p.2 - ctr.2| * dx) = dx * dy` on `∂(closedCell c)`.
  let dx : ℝ := (xAt segs (c.1.1 + 1) - xAt segs c.1.1) / 2
  let dy : ℝ := (yAt segs (c.2.1 + 1) - yAt segs c.2.1) / 2
  have hdx : 0 < dx := by dsimp only [dx]; linarith [(cell_bounds_lt c).1]
  have hdy : 0 < dy := by dsimp only [dy]; linarith [(cell_bounds_lt c).2]
  have hbd_norm : ∀ p : ℝ × ℝ, p ∈ closedCell segs c → p ∉ openCell segs c →
      max (|p.1 - ctr.1| * dy) (|p.2 - ctr.2| * dx) = dx * dy := by
    intro p hp hpbd
    have hpx : |p.1 - ctr.1| ≤ dx := by
      rw [abs_le]; constructor <;> simp only [ctr, cellCenter_fst, dx] <;> linarith [hp.1.1, hp.1.2]
    have hpy : |p.2 - ctr.2| ≤ dy := by
      rw [abs_le]; constructor <;> simp only [ctr, cellCenter_snd, dy] <;> linarith [hp.2.1, hp.2.2]
    have hle : max (|p.1 - ctr.1| * dy) (|p.2 - ctr.2| * dx) ≤ dx * dy :=
      max_le (by nlinarith) (by nlinarith)
    have hge : dx * dy ≤ max (|p.1 - ctr.1| * dy) (|p.2 - ctr.2| * dx) := by
      by_cases hx1 : p.1 = xAt segs c.1.1
      · refine le_trans ?_ (le_max_left _ _)
        have : |p.1 - ctr.1| = dx := by
          rw [hx1]; simp only [ctr, cellCenter_fst, dx]
          rw [show xAt segs c.1.1 - (xAt segs c.1.1 + xAt segs (c.1.1 + 1)) / 2 =
            -((xAt segs (c.1.1 + 1) - xAt segs c.1.1) / 2) by ring, abs_neg,
            abs_of_pos (by linarith [(cell_bounds_lt c).1])]
        rw [this]
      · by_cases hx2 : p.1 = xAt segs (c.1.1 + 1)
        · refine le_trans ?_ (le_max_left _ _)
          have : |p.1 - ctr.1| = dx := by
            rw [hx2]; simp only [ctr, cellCenter_fst, dx]
            rw [show xAt segs (c.1.1 + 1) - (xAt segs c.1.1 + xAt segs (c.1.1 + 1)) / 2 =
              (xAt segs (c.1.1 + 1) - xAt segs c.1.1) / 2 by ring,
              abs_of_pos (by linarith [(cell_bounds_lt c).1])]
          rw [this]
        · by_cases hy1 : p.2 = yAt segs c.2.1
          · refine le_trans ?_ (le_max_right _ _)
            have : |p.2 - ctr.2| = dy := by
              rw [hy1]; simp only [ctr, cellCenter_snd, dy]
              rw [show yAt segs c.2.1 - (yAt segs c.2.1 + yAt segs (c.2.1 + 1)) / 2 =
                -((yAt segs (c.2.1 + 1) - yAt segs c.2.1) / 2) by ring, abs_neg,
                abs_of_pos (by linarith [(cell_bounds_lt c).2])]
            rw [this]; ring_nf; exact le_rfl
          · by_cases hy2 : p.2 = yAt segs (c.2.1 + 1)
            · refine le_trans ?_ (le_max_right _ _)
              have : |p.2 - ctr.2| = dy := by
                rw [hy2]; simp only [ctr, cellCenter_snd, dy]
                rw [show yAt segs (c.2.1 + 1) - (yAt segs c.2.1 + yAt segs (c.2.1 + 1)) / 2 =
                  (yAt segs (c.2.1 + 1) - yAt segs c.2.1) / 2 by ring,
                  abs_of_pos (by linarith [(cell_bounds_lt c).2])]
              rw [this]; ring_nf; exact le_rfl
            · exfalso; apply hpbd
              exact ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hx1), lt_of_le_of_ne hp.1.2 hx2⟩,
                ⟨lt_of_le_of_ne hp.2.1 (Ne.symm hy1), lt_of_le_of_ne hp.2.2 hy2⟩⟩
    exact le_antisymm hle hge
  have hdisj : Disjoint (_root_.Path.segment (toComplex a) (toComplex ctr) '' Set.Iio 1)
      (_root_.Path.segment (toComplex ctr) (toComplex b) '' Set.Ioi 0) := by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    rw [path_segment_toComplex, path_segment_toComplex] at hst
    have heq := injective_toComplex hst
    have hre : (1 - (s : ℝ)) * a.1 + (s : ℝ) * ctr.1 = (1 - (t : ℝ)) * ctr.1 + (t : ℝ) * b.1 :=
      congrArg Prod.fst heq.symm
    have him : (1 - (s : ℝ)) * a.2 + (s : ℝ) * ctr.2 = (1 - (t : ℝ)) * ctr.2 + (t : ℝ) * b.2 :=
      congrArg Prod.snd heq.symm
    have hs1 : (s : ℝ) < 1 := hs
    have ht0 : (0 : ℝ) < (t : ℝ) := ht
    have h1ms : 0 < 1 - (s : ℝ) := by linarith
    have hscale1 : (1 - (s : ℝ)) * (a.1 - ctr.1) = (t : ℝ) * (b.1 - ctr.1) := by linarith
    have hscale2 : (1 - (s : ℝ)) * (a.2 - ctr.2) = (t : ℝ) * (b.2 - ctr.2) := by linarith
    have hnorm_eq : (1 - (s : ℝ)) * max (|a.1 - ctr.1| * dy) (|a.2 - ctr.2| * dx) =
        (t : ℝ) * max (|b.1 - ctr.1| * dy) (|b.2 - ctr.2| * dx) := by
      rw [mul_max_of_nonneg _ _ h1ms.le, mul_max_of_nonneg _ _ ht0.le]
      congr 1
      · calc (1 - (s : ℝ)) * (|a.1 - ctr.1| * dy)
            = |(1 - (s : ℝ)) * (a.1 - ctr.1)| * dy := by
              rw [abs_mul, abs_of_pos h1ms]; ring
          _ = |(t : ℝ) * (b.1 - ctr.1)| * dy := by rw [hscale1]
          _ = (t : ℝ) * (|b.1 - ctr.1| * dy) := by rw [abs_mul, abs_of_pos ht0]; ring
      · calc (1 - (s : ℝ)) * (|a.2 - ctr.2| * dx)
            = |(1 - (s : ℝ)) * (a.2 - ctr.2)| * dx := by
              rw [abs_mul, abs_of_pos h1ms]; ring
          _ = |(t : ℝ) * (b.2 - ctr.2)| * dx := by rw [hscale2]
          _ = (t : ℝ) * (|b.2 - ctr.2| * dx) := by rw [abs_mul, abs_of_pos ht0]; ring
    rw [hbd_norm a ha ha_bd, hbd_norm b hb hb_bd] at hnorm_eq
    have hcoeff : 1 - (s : ℝ) = (t : ℝ) := mul_right_cancel₀ (mul_ne_zero hdx.ne' hdy.ne') hnorm_eq
    apply hab
    apply Prod.ext
    · rw [hcoeff] at hscale1; linarith [mul_left_cancel₀ ht0.ne' hscale1]
    · rw [hcoeff] at hscale2; linarith [mul_left_cancel₀ ht0.ne' hscale2]
  refine ⟨injective_path_trans h1 h2 hdisj, ?_⟩
  intro t ht
  dsimp only [cellArc]
  rcases path_trans_mem_Ioo (_root_.Path.segment (toComplex a) (toComplex ctr))
      (_root_.Path.segment (toComplex ctr) (toComplex b)) ht with
    ⟨s, hs, heq⟩ | heq | ⟨s, hs, heq⟩
  · rw [← heq, path_segment_toComplex]
    exact ⟨_, segment_to_center_mem_openCell c ha hs.1 hs.2, rfl⟩
  · exact ⟨ctr, hctr, heq⟩
  · rw [← heq, path_segment_toComplex]
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hmem := segment_to_center_mem_openCell c hb (t := 1 - (s : ℝ))
      (by linarith) (by linarith)
    refine ⟨((1 - (1 - (s : ℝ))) * b.1 + (1 - (s : ℝ)) * ctr.1,
      (1 - (1 - (s : ℝ))) * b.2 + (1 - (s : ℝ)) * ctr.2), hmem, ?_⟩
    congr 1; ext <;> ring

private def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

private lemma mem_adjPairs_mem {α : Type*} {xs : List α} {p : α × α} (hp : p ∈ adjPairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons a rest ih =>
    cases rest with
    | nil => cases hp
    | cons b tl =>
      simp only [adjPairs, List.mem_cons] at hp
      rcases hp with rfl | htail
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have h := ih htail
        exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩

private lemma exists_cellChain_arc {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent} :
    ∀ (cs : List (GridCell segs)) (hne : cs ≠ []),
      cs.Nodup →
      (∀ c ∈ cs, some c ∈ C.supp) →
      (∀ p ∈ adjPairs cs, (gridGraph segs).Adj (some p.1) (some p.2)) →
      ∀ (a b : ℝ × ℝ),
        a ∈ closedCell segs (cs.head hne) →
        (∀ c ∈ cs, a ∉ openCell segs c) →
        (∀ p ∈ adjPairs cs, a ≠ edgeMid segs p.1 p.2) →
        b ∈ closedCell segs (cs.getLast hne) →
        b ∈ arrangement segs →
        a ≠ b →
      ∃ γ : _root_.Path (toComplex a) (toComplex b),
        Function.Injective γ ∧
        ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
          ∃ p ∈ compRegion segs hx hy C,
            γ t = toComplex p ∧
            ((∃ c ∈ cs, p ∈ openCell segs c) ∨
              ∃ q ∈ adjPairs cs, p = edgeMid segs q.1 q.2) := by
  intro cs
  induction cs with
  | nil => intro hne; exact (hne rfl).elim
  | cons c rest ih =>
    cases rest with
    | nil =>
      intro _ _ hC _ a b ha_cl ha_op _ hb_cl hb_arr hab
      have hb_op : b ∉ openCell segs c := fun h =>
        Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) h hb_arr
      obtain ⟨hinj, hioo⟩ := cellArc_spec c ha_cl (ha_op c List.mem_cons_self) hb_cl hb_op hab
      refine ⟨cellArc segs c a b, hinj, ?_⟩
      intro t ht
      obtain ⟨p, hp, hpt⟩ := hioo t ht
      have hparr : p ∉ arrangement segs :=
        Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hp
      have hpcl : p ∈ closedCell segs c := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
      have hreach := reachable_of_closedCell_mem hval hx hy hparr hpcl
      have hpcomp : p ∈ compRegion segs hx hy C := by
        rw [mem_compRegion_iff]
        refine ⟨hparr, ?_⟩
        rw [SimpleGraph.ConnectedComponent.eq.mpr hreach]
        exact hC c List.mem_cons_self
      exact ⟨p, hpcomp, hpt, Or.inl ⟨c, List.mem_cons_self, hp⟩⟩
    | cons c' tl =>
      intro _ hnd hC hadj a b ha_cl ha_op ha_mid hb_cl hb_arr hab
      have hcc' : (gridGraph segs).Adj (some c) (some c') :=
        hadj (c, c') List.mem_cons_self
      obtain ⟨hm_c, hm_c', hm_arr, hm_open, hm_cells⟩ := edgeMid_spec hval hcc'
      let m := edgeMid segs c c'
      have ham : a ≠ m := ha_mid (c, c') List.mem_cons_self
      obtain ⟨h1_inj, h1_ioo⟩ := cellArc_spec c ha_cl (ha_op c List.mem_cons_self)
        hm_c (hm_open c) ham
      have hnd_tail : (c' :: tl).Nodup := (List.nodup_cons.mp hnd).2
      have hc_not_tail : c ∉ c' :: tl := (List.nodup_cons.mp hnd).1
      have htail_mid : ∀ p ∈ adjPairs (c' :: tl), m ≠ edgeMid segs p.1 p.2 := by
        intro p hp heq
        have hp_adj := hadj p (List.mem_cons_of_mem _ hp)
        have hspec_p := edgeMid_spec hval hp_adj
        have hp1_mem := (mem_adjPairs_mem hp).1
        have hp2_mem := (mem_adjPairs_mem hp).2
        have hp1_ne_c : p.1 ≠ c := fun h => hc_not_tail (h ▸ hp1_mem)
        have hp2_ne_c : p.2 ≠ c := fun h => hc_not_tail (h ▸ hp2_mem)
        have hm_in_p1 : m ∈ closedCell segs p.1 := heq ▸ hspec_p.1
        have hm_in_p2 : m ∈ closedCell segs p.2 := heq ▸ hspec_p.2.1
        rcases hm_cells p.1 hm_in_p1 with h1 | h1
        · exact hp1_ne_c h1
        · rcases hm_cells p.2 hm_in_p2 with h2 | h2
          · exact hp2_ne_c h2
          · exact hp_adj.ne (congrArg some (h1.trans h2.symm))
      obtain ⟨γ₂, h2_inj, h2_ioo⟩ := ih (List.cons_ne_nil c' tl) hnd_tail
        (fun d hd => hC d (List.mem_cons_of_mem c hd))
        (fun p hp => hadj p (List.mem_cons_of_mem _ hp))
        m b hm_c' (fun d _ => hm_open d) htail_mid hb_cl hb_arr
        (fun hmb => by dsimp only [m] at hmb; exact hm_arr (hmb ▸ hb_arr))
      let γ₁ := cellArc segs c a m
      have hdisj : Disjoint (γ₁ '' Set.Iio (1 : unitInterval))
          (γ₂ '' Set.Ioi (0 : unitInterval)) := by
        rw [Set.disjoint_left]
        rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
        by_cases hs0 : s = 0
        · subst hs0
          rw [γ₁.source] at hst
          by_cases ht1 : t = 1
          · subst ht1; rw [γ₂.target] at hst; exact hab (injective_toComplex hst.symm)
          · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨ht, lt_of_le_of_ne t.2.2 ht1⟩
            obtain ⟨p, _, hpt, hcase⟩ := h2_ioo t ht_ioo
            rw [hpt] at hst
            have hap : a = p := injective_toComplex hst.symm
            subst hap
            rcases hcase with ⟨d, hd, hopen⟩ | ⟨q, hq, hqeq⟩
            · exact ha_op d (List.mem_cons_of_mem c hd) hopen
            · exact ha_mid q (List.mem_cons_of_mem _ hq) hqeq
        · have hs_ioo : s ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), hs⟩
          obtain ⟨p₁, hp₁, hps⟩ := h1_ioo s hs_ioo
          rw [hps] at hst
          by_cases ht1 : t = 1
          · subst ht1
            rw [γ₂.target] at hst
            have hp₁b : p₁ = b := injective_toComplex hst.symm
            exact Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hp₁ (hp₁b ▸ hb_arr)
          · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨ht, lt_of_le_of_ne t.2.2 ht1⟩
            obtain ⟨p₂, _, hpt, hcase⟩ := h2_ioo t ht_ioo
            rw [hpt] at hst
            have hp_eq : p₁ = p₂ := injective_toComplex hst.symm
            subst hp_eq
            rcases hcase with ⟨d, hd, hopen⟩ | ⟨q, hq, hqeq⟩
            · have hcd : c ≠ d := fun h => hc_not_tail (h ▸ hd)
              exact Set.disjoint_left.mp (openCell_disjoint_of_ne hcd) hp₁ hopen
            · have hspec_q := edgeMid_spec hval (hadj q (List.mem_cons_of_mem _ hq))
              exact hspec_q.2.2.2.1 c (hqeq ▸ hp₁)
      refine ⟨γ₁.trans γ₂, injective_path_trans h1_inj h2_inj hdisj, ?_⟩
      intro t ht
      rcases path_trans_mem_Ioo γ₁ γ₂ ht with ⟨s, hs, heq⟩ | heq | ⟨s, hs, heq⟩
      · obtain ⟨p, hp, hps⟩ := h1_ioo s hs
        have hparr : p ∉ arrangement segs :=
          Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hp
        have hpcl : p ∈ closedCell segs c := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
        have hreach := reachable_of_closedCell_mem hval hx hy hparr hpcl
        have hpcomp : p ∈ compRegion segs hx hy C := by
          rw [mem_compRegion_iff]
          refine ⟨hparr, ?_⟩
          rw [SimpleGraph.ConnectedComponent.eq.mpr hreach]
          exact hC c List.mem_cons_self
        exact ⟨p, hpcomp, heq.symm.trans hps, Or.inl ⟨c, List.mem_cons_self, hp⟩⟩
      · have hreach := reachable_of_closedCell_mem hval hx hy hm_arr hm_c
        have hmcomp : m ∈ compRegion segs hx hy C := by
          rw [mem_compRegion_iff]
          refine ⟨hm_arr, ?_⟩
          rw [SimpleGraph.ConnectedComponent.eq.mpr hreach]
          exact hC c List.mem_cons_self
        exact ⟨m, hmcomp, heq, Or.inr ⟨(c, c'), List.mem_cons_self, rfl⟩⟩
      · obtain ⟨p, hpcomp, hps, hcase⟩ := h2_ioo s hs
        refine ⟨p, hpcomp, heq.symm.trans hps, ?_⟩
        rcases hcase with ⟨d, hd, hopen⟩ | ⟨q, hq, hqeq⟩
        · exact Or.inl ⟨d, List.mem_cons_of_mem c hd, hopen⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩

private lemma exists_arc_in_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hne : C ≠ (gridGraph segs).connectedComponentMk none)
    {u v : Point}
    (hu_arr : realPoint u ∈ arrangement segs) (hv_arr : realPoint v ∈ arrangement segs)
    (hu_cl : realPoint u ∈ closure (compRegion segs hx hy C))
    (hv_cl : realPoint v ∈ closure (compRegion segs hx hy C))
    (huv : u ≠ v) :
    ∃ γ : _root_.Path (toComplex (realPoint u)) (toComplex (realPoint v)),
      Function.Injective γ ∧
      ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
        ∃ p ∈ compRegion segs hx hy C, γ t = toComplex p := by
  obtain ⟨c₀, hc₀C, hu_c₀⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hu_cl
  obtain ⟨c₁, hc₁C, hv_c₁⟩ := (mem_closure_compRegion_iff hval hx hy hne).mp hv_cl
  have hreach : (gridGraph segs).Reachable (some c₀) (some c₁) :=
    SimpleGraph.ConnectedComponent.exact (hc₀C.trans hc₁C.symm)
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  -- Extract the `List (GridCell segs)` from `p.1.support` (none of its vertices is `none`!)
  have hnone_notMem : ∀ x ∈ p.1.support, x ≠ none := by
    intro x hxmem hxeq
    subst hxeq
    have hreach_x : (gridGraph segs).Reachable (some c₀) none :=
      (p.1.takeUntil none hxmem).reachable
    exact hne (hc₀C.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hreach_x))
  have hex_cells : ∀ (xs : List (Option (GridCell segs))),
      (∀ x ∈ xs, x ≠ none) →
      ∃ cs : List (GridCell segs), cs.map some = xs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x tl ih =>
      intro hnn
      cases x with
      | none => exact (hnn none List.mem_cons_self rfl).elim
      | some c =>
        obtain ⟨cs, hcs⟩ := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
        exact ⟨c :: cs, by simp [hcs]⟩
  obtain ⟨cs, hcs_map⟩ := hex_cells p.1.support hnone_notMem
  have hcs_ne : cs ≠ [] := by
    intro h; rw [h] at hcs_map; exact p.1.support_ne_nil hcs_map.symm
  have hcs_nd : cs.Nodup := by
    have hnd : (cs.map some).Nodup := hcs_map ▸ p.2.support_nodup
    exact List.Nodup.of_map some hnd
  have hcs_head : cs.head hcs_ne = c₀ := by
    have h1 : (cs.map some).head (by simp [hcs_ne]) = some (cs.head hcs_ne) := by
      cases cs with | nil => exact (hcs_ne rfl).elim | cons a _ => rfl
    have h2 : p.1.support.head p.1.support_ne_nil = some c₀ := p.1.head_support
    have h3 : (cs.map some).head? = p.1.support.head? := congrArg List.head? hcs_map
    rw [List.head?_eq_some_head (by simp [hcs_ne]),
      List.head?_eq_some_head p.1.support_ne_nil, h1, h2] at h3
    exact Option.some.inj (Option.some.inj h3)
  have hcs_last : cs.getLast hcs_ne = c₁ := by
    have h1 : (cs.map some).getLast (by simp [hcs_ne]) = some (cs.getLast hcs_ne) :=
      List.getLast_map (by simp [hcs_ne])
    have h2 : p.1.support.getLast p.1.support_ne_nil = some c₁ := p.1.getLast_support
    have h3 : (cs.map some).getLast? = p.1.support.getLast? := congrArg List.getLast? hcs_map
    rw [List.getLast?_eq_some_getLast (by simp [hcs_ne]),
      List.getLast?_eq_some_getLast p.1.support_ne_nil, h1, h2] at h3
    exact Option.some.inj (Option.some.inj h3)
  have hcs_C : ∀ c ∈ cs, some c ∈ C.supp := by
    intro c hc
    have hmem : some c ∈ p.1.support := hcs_map ▸ List.mem_map_of_mem hc
    have hrc : (gridGraph segs).Reachable (some c₀) (some c) :=
      (p.1.takeUntil (some c) hmem).reachable
    exact (SimpleGraph.ConnectedComponent.eq.mpr hrc.symm).trans hc₀C
  have hcs_adj : ∀ q ∈ adjPairs cs, (gridGraph segs).Adj (some q.1) (some q.2) := by
    have hchain : (cs.map some).IsChain (gridGraph segs).Adj := hcs_map ▸ p.1.isChain_adj_support
    have haux : ∀ (ls : List (GridCell segs)),
        (ls.map some).IsChain (gridGraph segs).Adj →
        ∀ q ∈ adjPairs ls, (gridGraph segs).Adj (some q.1) (some q.2) := by
      intro ls
      induction ls with
      | nil => intro _ _ hq; cases hq
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _ hq; cases hq
        | cons b tl =>
          intro hch q hq
          simp only [List.map_cons, List.isChain_cons_cons] at hch
          simp only [adjPairs, List.mem_cons] at hq
          rcases hq with rfl | htail
          · exact hch.1
          · exact ih hch.2 q htail
    exact haux cs hchain
  have ha_op : ∀ c ∈ cs, realPoint u ∉ openCell segs c := fun c _ h =>
    Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) h hu_arr
  have ha_mid : ∀ q ∈ adjPairs cs, realPoint u ≠ edgeMid segs q.1 q.2 := by
    intro q hq heq
    exact (edgeMid_spec hval (hcs_adj q hq)).2.2.1 (heq ▸ hu_arr)
  have huv_real : realPoint u ≠ realPoint v := by
    intro h; apply huv
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst h))
      (Int.cast_injective (congrArg Prod.snd h))
  obtain ⟨γ, hinj, hioo⟩ := exists_cellChain_arc hval hx hy cs hcs_ne hcs_nd hcs_C hcs_adj
    (realPoint u) (realPoint v) (hcs_head.symm ▸ hu_c₀) ha_op ha_mid
    (hcs_last.symm ▸ hv_c₁) hv_arr huv_real
  exact ⟨γ, hinj, fun t ht => let ⟨q, hq, hqt, _⟩ := hioo t ht; ⟨q, hq, hqt⟩⟩

/-- Every subcollection `F' ⊆ boundedFaces segs` of bounded rectilinear faces of a valid rectilinear
subdivision satisfies the Mustafa–Ray locality condition with respect to
`subdivisionVertices segs`. -/
theorem subdivision_satisfiesLocalityCondition {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs)
    {F' : Set (Set (ℝ × ℝ))} (hF' : F' ⊆ boundedFaces segs) :
    SatisfiesLocalityCondition (subdivisionVertices segs : Set Point) (faceVertexRange '' F') := by
  classical
  intro R B hdisj hRV hBV hRhit hBhit
  by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
  · -- Degenerate subdivision: `boundedFaces segs = ∅`, so `F' = ∅`, empty graph works!
    have hF'empty : F' = ∅ := by
      have hempty : boundedFaces segs = ∅ :=
        boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)
      exact Set.subset_empty_iff.mp (hF'.trans hempty.subset)
    refine ⟨⊥, ?_, fun _ _ h => h.elim, fun f hf => ?_⟩
    · refine SimpleGraph.isTopologicallyPlanar_iff.mpr
        ⟨fun p => toComplex (realPoint p.1), fun _ _ h => h.elim,
         SimpleGraph.isPlanarDrawing_iff.mpr ⟨?_, fun _ _ h => h.elim, fun _ _ h => h.elim,
           fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩⟩
      intro p q hpq
      have h1 := injective_toComplex hpq
      exact Subtype.ext (Prod.ext (Int.cast_injective (congrArg Prod.fst h1))
        (Int.cast_injective (congrArg Prod.snd h1)))
    · rcases hf with ⟨f₀, hf₀, _⟩
      rw [hF'empty] at hf₀
      cases hf₀
  · push Not at hdeg
    have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
    have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
    -- Index the bounded components corresponding to faces in `F'`
    let CSet : Set (gridGraph segs).ConnectedComponent :=
      {C | C ≠ (gridGraph segs).connectedComponentMk none ∧
        closure (compRegion segs hx hy C) ∈ F'}
    -- For each `C ∈ CSet`, pick one red vertex `rOf C ∈ R` and one blue vertex `bOf C ∈ B`
    have hpick : ∀ C ∈ CSet, ∃ r ∈ R, ∃ b ∈ B,
        realPoint r ∈ closure (compRegion segs hx hy C) ∧
        realPoint b ∈ closure (compRegion segs hx hy C) := by
      intro C hC
      have hmem : faceVertexRange (closure (compRegion segs hx hy C)) ∈ faceVertexRange '' F' :=
        ⟨closure (compRegion segs hx hy C), hC.2, rfl⟩
      obtain ⟨r, hrR, hrf⟩ := hRhit _ hmem
      obtain ⟨b, hbB, hbf⟩ := hBhit _ hmem
      exact ⟨r, hrR, b, hbB, hrf, hbf⟩
    let rOf : (C : (gridGraph segs).ConnectedComponent) → C ∈ CSet → ↥(R ∪ B : Finset Point) :=
      fun C hC => ⟨(hpick C hC).choose, Finset.mem_union_left B (hpick C hC).choose_spec.1⟩
    let bOf : (C : (gridGraph segs).ConnectedComponent) → C ∈ CSet → ↥(R ∪ B : Finset Point) :=
      fun C hC => ⟨(hpick C hC).choose_spec.2.choose,
        Finset.mem_union_right R (hpick C hC).choose_spec.2.choose_spec.1⟩
    have hrOf_R : ∀ C (hC : C ∈ CSet), (rOf C hC).1 ∈ R := fun C hC =>
      (hpick C hC).choose_spec.1
    have hbOf_B : ∀ C (hC : C ∈ CSet), (bOf C hC).1 ∈ B := fun C hC =>
      (hpick C hC).choose_spec.2.choose_spec.1
    have hrOf_cl : ∀ C (hC : C ∈ CSet),
        realPoint (rOf C hC).1 ∈ closure (compRegion segs hx hy C) := fun C hC =>
      (hpick C hC).choose_spec.2.choose_spec.2.1
    have hbOf_cl : ∀ C (hC : C ∈ CSet),
        realPoint (bOf C hC).1 ∈ closure (compRegion segs hx hy C) := fun C hC =>
      (hpick C hC).choose_spec.2.choose_spec.2.2
    -- Define the bipartite graph `G` on `↥(R ∪ B)` with edge `s(rOf C, bOf C)` per `C ∈ CSet`
    let G : SimpleGraph ↥(R ∪ B : Finset Point) :=
      { Adj := fun u v => ∃ (C : (gridGraph segs).ConnectedComponent) (hC : C ∈ CSet),
          (u = rOf C hC ∧ v = bOf C hC) ∨ (u = bOf C hC ∧ v = rOf C hC)
        symm := ⟨fun u v ⟨C, hC, h⟩ => ⟨C, hC, h.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun u ⟨C, hC, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.disjoint_left.mp hdisj (h1 ▸ hrOf_R C hC) (h2 ▸ hbOf_B C hC)
          · exact Finset.disjoint_left.mp hdisj (h2 ▸ hrOf_R C hC) (h1 ▸ hbOf_B C hC)⟩ }
    have hbip : ∀ u v : ↥(R ∪ B : Finset Point), G.Adj u v →
        (u.1 ∈ R ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ R) := by
      rintro u v ⟨C, hC, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hrOf_R C hC, hbOf_B C hC⟩
      · exact Or.inr ⟨hbOf_B C hC, hrOf_R C hC⟩
    -- For each oriented edge `u ∈ R, v ∈ B` with `G.Adj u v`, pick its canonical component `C_e`
    have hex_comp : ∀ (u v : ↥(R ∪ B : Finset Point)), G.Adj u v → u.1 ∈ R →
        ∃ (C : (gridGraph segs).ConnectedComponent) (hC : C ∈ CSet),
          u = rOf C hC ∧ v = bOf C hC := by
      intro u v ⟨C, hC, h⟩ huR
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨C, hC, h1, h2⟩
      · exact (Finset.disjoint_left.mp hdisj huR (h1 ▸ hbOf_B C hC)).elim
    let compOf : ∀ (u v : ↥(R ∪ B : Finset Point)), G.Adj u v → u.1 ∈ R →
        (gridGraph segs).ConnectedComponent :=
      fun u v h huR => (hex_comp u v h huR).choose
    have compOf_mem : ∀ u v h huR, compOf u v h huR ∈ CSet :=
      fun u v h huR => (hex_comp u v h huR).choose_spec.choose
    have compOf_eq : ∀ u v h huR,
        u = rOf (compOf u v h huR) (compOf_mem u v h huR) ∧
        v = bOf (compOf u v h huR) (compOf_mem u v h huR) :=
      fun u v h huR => (hex_comp u v h huR).choose_spec.choose_spec
    have hvertex_arr : ∀ w : ↥(R ∪ B : Finset Point), realPoint w.1 ∈ arrangement segs := by
      intro w
      apply realPoint_mem_arrangement_of_mem_subdivisionVertices hval
      rcases Finset.mem_union.mp w.2 with hR | hB
      · exact hRV w.1 hR
      · exact hBV w.1 hB
    -- Canonical injective arc from `u ∈ R` to `v ∈ B` inside `compRegion (compOf u v)`
    have hex_arc_RB : ∀ (u v : ↥(R ∪ B : Finset Point)) (h : G.Adj u v) (huR : u.1 ∈ R),
        ∃ γ : _root_.Path (toComplex (realPoint u.1)) (toComplex (realPoint v.1)),
          Function.Injective γ ∧
          ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
            ∃ p ∈ compRegion segs hx hy (compOf u v h huR), γ t = toComplex p := by
      intro u v h huR
      have hC := compOf_mem u v h huR
      obtain ⟨hu_eq, hv_eq⟩ := compOf_eq u v h huR
      have huv_ne : u.1 ≠ v.1 := fun heq => h.ne (Subtype.ext heq)
      have hu_cl : realPoint u.1 ∈ closure (compRegion segs hx hy (compOf u v h huR)) := by
        rw [congrArg Subtype.val hu_eq]; exact hrOf_cl _ hC
      have hv_cl : realPoint v.1 ∈ closure (compRegion segs hx hy (compOf u v h huR)) := by
        rw [congrArg Subtype.val hv_eq]; exact hbOf_cl _ hC
      exact exists_arc_in_compRegion hval hx hy hC.1 (hvertex_arr u) (hvertex_arr v)
        hu_cl hv_cl huv_ne
    let arcRB : ∀ (u v : ↥(R ∪ B : Finset Point)) (h : G.Adj u v) (huR : u.1 ∈ R),
        _root_.Path (toComplex (realPoint u.1)) (toComplex (realPoint v.1)) :=
      fun u v h huR => (hex_arc_RB u v h huR).choose
    have arcRB_inj : ∀ u v h huR, Function.Injective (arcRB u v h huR) :=
      fun u v h huR => (hex_arc_RB u v h huR).choose_spec.1
    have arcRB_ioo : ∀ u v h huR, ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
        ∃ p ∈ compRegion segs hx hy (compOf u v h huR), arcRB u v h huR t = toComplex p :=
      fun u v h huR => (hex_arc_RB u v h huR).choose_spec.2
    let ν : ↥(R ∪ B : Finset Point) → ℂ := fun p => toComplex (realPoint p.1)
    let γ : ∀ ⦃u v : ↥(R ∪ B : Finset Point)⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
      fun u v h =>
        if huR : u.1 ∈ R then arcRB u v h huR
        else (arcRB v u h.symm (by
          rcases hbip u v h with ⟨hR, _⟩ | ⟨_, hR⟩
          · exact (huR hR).elim
          · exact hR)).symm
    have hν_inj : Function.Injective ν := by
      intro p q hpq
      have h1 := injective_toComplex hpq
      exact Subtype.ext (Prod.ext (Int.cast_injective (congrArg Prod.fst h1))
        (Int.cast_injective (congrArg Prod.snd h1)))
    have hγ_inj : ∀ ⦃u v⦄ (h : G.Adj u v), Function.Injective (γ h) := by
      intro u v h
      dsimp only [γ]
      split_ifs with huR
      · exact arcRB_inj u v h huR
      · intro s t hst
        have hvR : v.1 ∈ R := ((hbip u v h).resolve_left (fun h => huR h.1)).2
        have h1 := arcRB_inj v u h.symm hvR hst
        simpa [unitInterval.symm_symm] using congrArg unitInterval.symm h1
    have hγ_symm : ∀ ⦃u v⦄ (h : G.Adj u v), Set.range (γ h.symm) = Set.range (γ h) := by
      intro u v h
      dsimp only [γ]
      rcases hbip u v h with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
      · have hvnotR : v.1 ∉ R := fun hR => Finset.disjoint_left.mp hdisj hR hvB
        simp only [huR, hvnotR, ↓reduceDIte, _root_.Path.symm_range]
      · have hunotR : u.1 ∉ R := fun hR => Finset.disjoint_left.mp hdisj hR huB
        simp only [hvR, hunotR, ↓reduceDIte, _root_.Path.symm_range]
    -- Helper: interior points of `γ h` lie in `compRegion C` for the edge's canonical component
    have hγ_ioo : ∀ ⦃u v⦄ (h : G.Adj u v) {t : unitInterval},
        t ∈ Set.Ioo (0 : unitInterval) 1 →
        ∃ (C : (gridGraph segs).ConnectedComponent) (hC : C ∈ CSet) (p : ℝ × ℝ),
          s(u, v) = s(rOf C hC, bOf C hC) ∧
          p ∈ compRegion segs hx hy C ∧ γ h t = toComplex p := by
      intro u v h t ht
      dsimp only [γ]
      split_ifs with huR
      · obtain ⟨p, hp, hpt⟩ := arcRB_ioo u v h huR t ht
        obtain ⟨h1, h2⟩ := compOf_eq u v h huR
        exact ⟨compOf u v h huR, compOf_mem u v h huR, p, by rw [← h1, ← h2], hp, hpt⟩
      · have hvR : v.1 ∈ R := (hbip u v h).resolve_left (fun h => huR h.1) |>.2
        have hst : unitInterval.symm t ∈ Set.Ioo (0 : unitInterval) 1 := by
          constructor
          · exact sub_pos.mpr ht.2
          · exact sub_lt_self 1 ht.1
        obtain ⟨p, hp, hpt⟩ := arcRB_ioo v u h.symm hvR (unitInterval.symm t) hst
        obtain ⟨h1, h2⟩ := compOf_eq v u h.symm hvR
        refine ⟨compOf v u h.symm hvR, compOf_mem v u h.symm hvR, p, ?_, hp, hpt⟩
        rw [← h1, ← h2, Sym2.eq_swap]
    refine ⟨G, ?_, hbip, ?_⟩
    · refine SimpleGraph.isTopologicallyPlanar_iff.mpr ⟨ν, γ,
        SimpleGraph.isPlanarDrawing_iff.mpr ⟨hν_inj, hγ_inj, hγ_symm, ?_, ?_⟩⟩
      · -- No vertex in edge interior
        rintro u v h w ⟨t, ht, htw⟩
        obtain ⟨C, _, p, _, hpcomp, hpt⟩ := hγ_ioo h ht
        have hp_eq : p = realPoint w.1 := injective_toComplex (hpt.symm.trans htw)
        exact (mem_compRegion_iff.mp hpcomp).1 (hp_eq ▸ hvertex_arr w)
      · -- Disjoint edge interiors for distinct edges
        intro u v u' v' h h' hne
        rw [Set.disjoint_left]
        rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
        obtain ⟨C₁, hC₁, p₁, he₁, hp₁, hps⟩ := hγ_ioo h hs
        obtain ⟨C₂, hC₂, p₂, he₂, hp₂, hpt⟩ := hγ_ioo h' ht
        have hp_eq : p₁ = p₂ := injective_toComplex (hps.symm.trans (hst.symm.trans hpt))
        have hC_eq : C₁ = C₂ := by
          rw [← (mem_compRegion_iff.mp hp₁).2, ← (mem_compRegion_iff.mp hp₂).2, hp_eq]
        subst hC_eq
        exact hne (he₁.trans he₂.symm)
    · -- Every range `f ∈ faceVertexRange '' F'` contains an edge of `G`
      rintro _ ⟨f₀, hf₀, rfl⟩
      have hf₀_bd : f₀ ∈ boundedFaces segs := hF' hf₀
      rw [boundedFaces_eq_image_comp hval hx hy] at hf₀_bd
      rcases hf₀_bd with ⟨C, hCne, rfl⟩
      have hC : C ∈ CSet := ⟨hCne, hf₀⟩
      refine ⟨rOf C hC, bOf C hC, hrOf_R C hC, hrOf_cl C hC, hbOf_B C hC, hbOf_cl C hC, ?_⟩
      exact ⟨C, hC, Or.inl ⟨rfl, rfl⟩⟩

/-- Combined local-search approximation bound for rectilinear subdivisions, handling overlapping
`R ∩ B` by restricting to the faces unhit by `R ∩ B` (Section 2.3). -/
theorem kLocalOptimum_card_le_of_subdivision {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) {R B : Finset Point} {k : ℕ}
    (hk : planarLocalSearchThreshold ≤ k)
    (hRV : ∀ r ∈ R, r ∈ subdivisionVertices segs)
    (hRhit : IsHittingSet (faceVertexRange '' boundedFaces segs) R)
    (hBloc : IsKLocalOptimum (subdivisionVertices segs : Set Point)
      (faceVertexRange '' boundedFaces segs) k B) :
    (B.card : ℝ) ≤ (1 + planarLocalSearchConst / Real.sqrt (k : ℝ)) * (R.card : ℝ) := by
  classical
  let S : Finset Point := R ∩ B
  let R' : Finset Point := R \ B
  let B' : Finset Point := B \ R
  let F' : Set (Set (ℝ × ℝ)) :=
    {f ∈ boundedFaces segs | ∀ s ∈ S, realPoint s ∉ f}
  have hF'sub : F' ⊆ boundedFaces segs := fun _ hf => hf.1
  have hdisj : Disjoint R' B' := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hR'V : ∀ r ∈ R', r ∈ subdivisionVertices segs :=
    fun r hr => hRV r (Finset.mem_sdiff.mp hr).1
  have hB'V : ∀ b ∈ B', b ∈ subdivisionVertices segs :=
    fun b hb => hBloc.1 b (Finset.mem_sdiff.mp hb).1
  have hR'hit : IsHittingSet (faceVertexRange '' F') R' := by
    rintro _ ⟨f, ⟨hf, hnoS⟩, rfl⟩
    obtain ⟨r, hrR, hrf⟩ := hRhit _ ⟨f, hf, rfl⟩
    have hrnotB : r ∉ B := fun hrB => hnoS r (Finset.mem_inter.mpr ⟨hrR, hrB⟩) hrf
    exact ⟨r, Finset.mem_sdiff.mpr ⟨hrR, hrnotB⟩, hrf⟩
  have hB'hit : IsHittingSet (faceVertexRange '' F') B' := by
    rintro _ ⟨f, ⟨hf, hnoS⟩, rfl⟩
    obtain ⟨b, hbB, hbf⟩ := hBloc.2.1 _ ⟨f, hf, rfl⟩
    have hbnotR : b ∉ R := fun hbR => hnoS b (Finset.mem_inter.mpr ⟨hbR, hbB⟩) hbf
    exact ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbnotR⟩, hbf⟩
  have hB'loc : IsKLocalOptimum (subdivisionVertices segs : Set Point)
      (faceVertexRange '' F') k B' := by
    refine ⟨hB'V, hB'hit, fun X' Y hX'sub hYV hYlt hX'le hhit' => ?_⟩
    have hX'B : X' ⊆ B := hX'sub.trans Finset.sdiff_subset
    apply hBloc.2.2 X' Y hX'B hYV hYlt hX'le
    rintro _ ⟨f, hf, rfl⟩
    by_cases hS : ∃ s ∈ S, realPoint s ∈ f
    · obtain ⟨s, hsS, hsf⟩ := hS
      have hsB : s ∈ B := (Finset.mem_inter.mp hsS).2
      have hsR : s ∈ R := (Finset.mem_inter.mp hsS).1
      have hsnotX' : s ∉ X' := fun hx => (Finset.mem_sdiff.mp (hX'sub hx)).2 hsR
      exact ⟨s, Finset.mem_union_left Y (Finset.mem_sdiff.mpr ⟨hsB, hsnotX'⟩), hsf⟩
    · push Not at hS
      obtain ⟨p, hp, hpf⟩ := hhit' _ ⟨f, ⟨hf, hS⟩, rfl⟩
      refine ⟨p, ?_, hpf⟩
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_sdiff.mp hp1 with ⟨hpB', hpX'⟩
        exact Finset.mem_union_left Y
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hpB').1, hpX'⟩)
      · exact Finset.mem_union_right _ hp2
  have hloc := subdivision_satisfiesLocalityCondition hval hF'sub
  obtain ⟨G, hplan, hbip, hexp⟩ :=
    theorem_neighborhood_expansion hloc hdisj hR'V hR'hit hB'loc
  -- Lift `R'` and `B'` into `Finset ↥(R' ∪ B')` to invoke `lemma_planar_local_search`
  let Rsub : Finset ↥(R' ∪ B' : Finset Point) :=
    Finset.univ.filter fun x => x.1 ∈ R'
  let Bsub : Finset ↥(R' ∪ B' : Finset Point) :=
    Finset.univ.filter fun x => x.1 ∈ B'
  have hsub_disj : Disjoint Rsub Bsub := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hsub_cover : Rsub ∪ Bsub = Finset.univ := by
    ext x
    simp only [Rsub, Bsub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp x.2
  have hRsub_card : Rsub.card = R'.card := by
    have himg : Rsub.image Subtype.val = R' := by
      ext v; simp only [Rsub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hv; exact ⟨⟨v, Finset.mem_union_left B' hv⟩, hv, rfl⟩
    exact (Finset.card_image_of_injective Rsub Subtype.val_injective).symm.trans
      (congrArg Finset.card himg)
  have hBsub_card : Bsub.card = B'.card := by
    have himg : Bsub.image Subtype.val = B' := by
      ext v; simp only [Bsub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hv; exact ⟨⟨v, Finset.mem_union_right R' hv⟩, hv, rfl⟩
    exact (Finset.card_image_of_injective Bsub Subtype.val_injective).symm.trans
      (congrArg Finset.card himg)
  have hsub_bip : ∀ u v : ↥(R' ∪ B' : Finset Point), G.Adj u v →
      (u ∈ Rsub ∧ v ∈ Bsub) ∨ (u ∈ Bsub ∧ v ∈ Rsub) := by
    intro u v hadj
    simp only [Rsub, Bsub, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbip u v hadj
  have hsub_exp : ∀ B'' : Finset ↥(R' ∪ B' : Finset Point), B'' ⊆ Bsub → B''.card ≤ k →
      B''.card ≤ (graphNeighborhood G B'').card := by
    intro B'' hsub hle
    exact hexp B'' (fun x hx => (Finset.mem_filter.mp (hsub hx)).2) hle
  have hbound := lemma_planar_local_search G Rsub Bsub k hplan hsub_disj hsub_cover
    hsub_bip hk hsub_exp
  rw [hRsub_card, hBsub_card] at hbound
  have hBsplit : B.card = B'.card + S.card := by
    have h1 : B' ∪ S = B := by
      ext x; simp only [B', S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h2 : Disjoint B' S := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
    rw [← h1, Finset.card_union_of_disjoint h2]
  have hRsplit : R.card = R'.card + S.card := by
    have h1 : R' ∪ S = R := by
      ext x; simp only [R', S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h2 : Disjoint R' S := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    rw [← h1, Finset.card_union_of_disjoint h2]
  have hc_nonneg : (0 : ℝ) ≤ planarLocalSearchConst / Real.sqrt (k : ℝ) := by
    rw [planarLocalSearchConst_eq]; positivity
  rw [hBsplit, hRsplit, Nat.cast_add, Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

end

end Papers.arxiv_1809_07214

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Timothy Johnson, "Low
   Ply Drawings of Trees and 2-Trees", arXiv:1808.03139, https://arxiv.org/abs/1808.03139.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_1808_03139.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max

/-!
# Layered Star Separation, 2-Drawings of Paths, and `DrawPath`

This module formalizes the three geometric path and layering lemmas from Section 3 of
Goodrich and Johnson, *Low Ply Drawings of Trees and 2-Trees* (`arXiv:1808.03139`):

- `starGraph_disjoint_plyDisk_of_three_mul_le` (Lemma `lemma:layer-size`, `main.tex:201-204`):
  in a star graph rooted at `r`, two children at distances `d₁, d₂` with `d₂ ≥ 3 d₁` have
  disjoint `(1 / 2)`-ply disks.
- `IsTwoDrawing` and `plyNumber_le_two_of_isTwoDrawing` (`main.tex:237-250`): a 2-drawing of a
  path has `(1 / 2)`-ply number at most `2` (together with the general shifted-first-vertex
  variants `card_ply_along_twoDrawing_le_two` and `card_ply_along_twoDrawing_le_three`).
- `drawPathLengths`, `drawPathDrawing`, and `drawPath_isTwoDrawing_and_length_le` (Lemma
  `lem:two-drawing-length`, `main.tex:266-282`): the decreasing-order relaxation algorithm
  `DrawPath` produces a 2-drawing satisfying `l(v, v₁) ≥ n₁`, `l(v_i, v_{i+1}) ≥ n_i + n_{i+1}`,
  and total path length `l(P) ≤ 6 n`.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph

section StarLayerLemma

/-- **Lemma (`lemma:layer-size`, `main.tex:201-204`)**: Suppose `r` is the root of a star graph
`SimpleGraph.starGraph r`, and `v₁, v₂` are children of `r` at distances `d₁, d₂` with
`d₂ ≥ 3 d₁`. Then at `α = 1 / 2`, the open ply disks of `v₁` and `v₂` are disjoint. -/
theorem starGraph_disjoint_plyDisk_of_three_mul_le {V : Type*} [Fintype V] (r : V)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) {v₁ v₂ : V} (hv₁ : v₁ ≠ r) (hv₂ : v₂ ≠ r)
    (hdist : 3 * dist (Γ r) (Γ v₁) ≤ dist (Γ r) (Γ v₂)) :
    Disjoint (plyDisk (SimpleGraph.starGraph r) Γ (1 / 2) v₁)
      (plyDisk (SimpleGraph.starGraph r) Γ (1 / 2) v₂) := by
  have hmax1 : maxIncidentEdgeLength (SimpleGraph.starGraph r) Γ v₁ ≤ dist (Γ r) (Γ v₁) := by
    refine maxIncidentEdgeLength_le dist_nonneg ?_
    intro w hw
    rw [SimpleGraph.starGraph_adj] at hw
    rcases hw.2 with h1 | h2
    · exact (hv₁ h1).elim
    · rw [h2, _root_.dist_comm]
  have hmax2 : maxIncidentEdgeLength (SimpleGraph.starGraph r) Γ v₂ ≤ dist (Γ r) (Γ v₂) := by
    refine maxIncidentEdgeLength_le dist_nonneg ?_
    intro w hw
    rw [SimpleGraph.starGraph_adj] at hw
    rcases hw.2 with h1 | h2
    · exact (hv₂ h1).elim
    · rw [h2, _root_.dist_comm]
  have hr1 : plyRadius (SimpleGraph.starGraph r) Γ (1 / 2) v₁ ≤
      (1 / 2) * dist (Γ r) (Γ v₁) :=
    plyRadius_le_mul (by norm_num) hmax1
  have hr2 : plyRadius (SimpleGraph.starGraph r) Γ (1 / 2) v₂ ≤
      (1 / 2) * dist (Γ r) (Γ v₂) :=
    plyRadius_le_mul (by norm_num) hmax2
  rw [Set.disjoint_left]
  intro q hq1 hq2
  rw [mem_plyDisk_iff] at hq1 hq2
  have htri1 : dist (Γ r) q ≤ dist (Γ r) (Γ v₁) + dist (Γ v₁) q := dist_triangle _ _ _
  have htri2 : dist (Γ r) (Γ v₂) ≤ dist (Γ r) q + dist q (Γ v₂) := dist_triangle _ _ _
  rw [_root_.dist_comm (Γ v₁) q] at htri1
  linarith

end StarLayerLemma

section TwoDrawing

/-- A planar straight-line drawing `Γ : Fin m → EuclideanSpace ℝ (Fin 2)` of the path
`pathGraph m` is a *2-drawing* (`main.tex:237-242`) if the vertices appear strictly in order
along a single line segment and every pair of consecutive edge lengths differs by at most a
factor of `2`. -/
def IsTwoDrawing {m : ℕ} (Γ : Fin m → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (p₀ u : EuclideanSpace ℝ (Fin 2)) (t : Fin m → ℝ),
    ‖u‖ = 1 ∧
    (∀ i, Γ i = p₀ + t i • u) ∧
    StrictMono t ∧
    ∀ (i : ℕ) (h : i + 2 < m),
      (t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩) / 2 ≤ t ⟨i + 2, h⟩ - t ⟨i + 1, by omega⟩ ∧
      t ⟨i + 2, h⟩ - t ⟨i + 1, by omega⟩ ≤ 2 * (t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩)

private lemma abs_proj_sub_le_dist {p₀ u q : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (t : ℝ) :
    |@inner ℝ _ _ (q - p₀) u - t| ≤ dist q (p₀ + t • u) := by
  have hinner : @inner ℝ _ _ (q - (p₀ + t • u)) u = @inner ℝ _ _ (q - p₀) u - t := by
    have hsplit : q - (p₀ + t • u) = (q - p₀) - t • u := by abel
    rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    ring
  rw [← hinner, dist_eq_norm]
  calc
    |@inner ℝ _ _ (q - (p₀ + t • u)) u| ≤ ‖q - (p₀ + t • u)‖ * ‖u‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖q - (p₀ + t • u)‖ := by rw [hu, mul_one]

/-- General interval-overlap bound along a 1D line: if a family of balls `B(p₀ + t i • u, r i)`
indexed by `i : Fin m` satisfies `r i ≤ t (i + 1) - t i` (when `i + 1 < m`) and
`r i ≤ t i - t (i - 1)` (when `0 < i`), then any point `q ∈ ℝ²` lies in at most `2` balls. -/
theorem card_filter_ball_le_two_of_line_radii {m : ℕ} {p₀ u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {t : Fin m → ℝ} (ht : StrictMono t) {r : Fin m → ℝ}
    (hright : ∀ (i : ℕ) (h : i + 1 < m),
      r ⟨i, by omega⟩ ≤ t ⟨i + 1, h⟩ - t ⟨i, by omega⟩)
    (hleft : ∀ (i : ℕ) (h : i + 1 < m),
      r ⟨i + 1, h⟩ ≤ t ⟨i + 1, h⟩ - t ⟨i, by omega⟩)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (Finset.univ.filter (fun i : Fin m ↦ dist q (p₀ + t i • u) < r i)).card ≤ 2 := by
  classical
  set S := Finset.univ.filter (fun i : Fin m ↦ dist q (p₀ + t i • u) < r i)
  set s := @inner ℝ _ _ (q - p₀) u
  have hgap : ∀ i ∈ S, ∀ j ∈ S, i.val + 2 ≤ j.val → False := by
    intro i hi j hj hij
    have hdi : dist q (p₀ + t i • u) < r i := (Finset.mem_filter.mp hi).2
    have hdj : dist q (p₀ + t j • u) < r j := (Finset.mem_filter.mp hj).2
    have hsi : |s - t i| < r i := lt_of_le_of_lt (abs_proj_sub_le_dist hu (t i)) hdi
    have hsj : |s - t j| < r j := lt_of_le_of_lt (abs_proj_sub_le_dist hu (t j)) hdj
    have hi_lt : i.val + 1 < m := by omega
    have hj_lt : (j.val - 1) + 1 < m := by omega
    have hri : r i ≤ t ⟨i.val + 1, hi_lt⟩ - t i := hright i.val hi_lt
    have hrj : r j ≤ t j - t ⟨j.val - 1, by omega⟩ := by
      have hj_eq : (⟨(j.val - 1) + 1, hj_lt⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      have := hleft (j.val - 1) hj_lt
      rwa [hj_eq] at this
    have hmono : t ⟨i.val + 1, hi_lt⟩ ≤ t ⟨j.val - 1, by omega⟩ := by
      rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val - 1 by omega) with heq | hlt
      · have hfin : (⟨i.val + 1, hi_lt⟩ : Fin m) = ⟨j.val - 1, by omega⟩ := Fin.ext heq
        rw [hfin]
      · exact (ht hlt).le
    have h1 : s - t i < r i := (abs_lt.mp hsi).2
    have h2 : -(r j) < s - t j := (abs_lt.mp hsj).1
    linarith
  by_cases hne : S.Nonempty
  · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image (fun i : Fin m ↦ i.val) hne
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ j.val = i₀.val ∨ j.val = i₀.val + 1) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      have hge : i₀.val ≤ j.val := hi₀_min j hj
      have hlt2 : ¬(i₀.val + 2 ≤ j.val) := hgap i₀ hi₀_mem j hj
      omega
    have hcard_pair :
        (Finset.univ.filter (fun j : Fin m ↦ j.val = i₀.val ∨ j.val = i₀.val + 1)).card ≤ 2 := by
      by_cases hnext : i₀.val + 1 < m
      · have heq : Finset.univ.filter (fun j : Fin m ↦ j.val = i₀.val ∨ j.val = i₀.val + 1) =
            {i₀, ⟨i₀.val + 1, hnext⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        rw [heq]
        exact Finset.card_le_two
      · have heq : Finset.univ.filter (fun j : Fin m ↦ j.val = i₀.val ∨ j.val = i₀.val + 1) =
            {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [heq]
        simp
    exact (Finset.card_le_card hsub).trans hcard_pair
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Variant of `card_filter_ball_le_two_of_line_radii` allowing the first vertex `0` to have an
arbitrarily enlarged radius (such as when an anchored path is translated outward from its anchor):
any point `q ∈ ℝ²` lies in at most `3` balls (`main.tex:292`). -/
theorem card_filter_ball_le_three_of_line_radii_tail {m : ℕ} {p₀ u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {t : Fin m → ℝ} (ht : StrictMono t) {r : Fin m → ℝ}
    (hright : ∀ (i : ℕ) (h : i + 2 < m),
      r ⟨i + 1, by omega⟩ ≤ t ⟨i + 2, h⟩ - t ⟨i + 1, by omega⟩)
    (hleft : ∀ (i : ℕ) (h : i + 2 < m),
      r ⟨i + 2, h⟩ ≤ t ⟨i + 2, h⟩ - t ⟨i + 1, by omega⟩)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (Finset.univ.filter (fun i : Fin m ↦ dist q (p₀ + t i • u) < r i)).card ≤ 3 := by
  classical
  cases m with
  | zero => simp
  | succ k =>
    let t' : Fin k → ℝ := fun i ↦ t i.succ
    let r' : Fin k → ℝ := fun i ↦ r i.succ
    have ht' : StrictMono t' := fun a b hab ↦ ht (Fin.succ_lt_succ_iff.mpr hab)
    have htail := card_filter_ball_le_two_of_line_radii (p₀ := p₀) hu ht' (r := r')
      (fun i hi ↦ hright i (Nat.succ_lt_succ hi))
      (fun i hi ↦ hleft i (Nat.succ_lt_succ hi)) q
    set S := Finset.univ.filter (fun i : Fin (k + 1) ↦ dist q (p₀ + t i • u) < r i)
    set T := Finset.univ.filter (fun i : Fin k ↦ dist q (p₀ + t' i • u) < r' i)
    have hsub : S ⊆ insert (0 : Fin (k + 1)) (T.image Fin.succ) := by
      intro i hi
      cases i using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ j =>
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hi).2⟩
    calc
      S.card ≤ (insert (0 : Fin (k + 1)) (T.image Fin.succ)).card := Finset.card_le_card hsub
      _ ≤ (T.image Fin.succ).card + 1 := Finset.card_insert_le _ _
      _ ≤ T.card + 1 := by linarith [Finset.card_image_le (f := Fin.succ) (s := T)]
      _ ≤ 3 := by omega

/-- **Lemma (`main.tex:244-246`)**: Every 2-drawing of the path `pathGraph m` has `(1 / 2)`-ply
number at most `2`. -/
theorem plyNumber_le_two_of_isTwoDrawing {m : ℕ} {Γ : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hΓ : IsTwoDrawing Γ) :
    plyNumber (SimpleGraph.pathGraph m) Γ (1 / 2) ≤ 2 := by
  rcases hΓ with ⟨p₀, u, t, hu, hpos, ht, hratio⟩
  rw [plyNumber_le_iff]
  intro q
  have hdist : ∀ a b : Fin m, dist (Γ a) (Γ b) = |t a - t b| := by
    intro a b
    rw [hpos a, hpos b, dist_eq_norm]
    have hsub : (p₀ + t a • u) - (p₀ + t b • u) = (t a - t b) • u := by
      rw [sub_smul]
      abel
    rw [hsub, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hright : ∀ (i : ℕ) (h : i + 1 < m),
      plyRadius (SimpleGraph.pathGraph m) Γ (1 / 2) ⟨i, by omega⟩ ≤
        t ⟨i + 1, h⟩ - t ⟨i, by omega⟩ := by
    intro i hi
    have hlen_pos : 0 ≤ t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩ :=
      sub_nonneg.mpr (ht (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by simp)).le
    have hmax : maxIncidentEdgeLength (SimpleGraph.pathGraph m) Γ ⟨i, by omega⟩ ≤
        2 * (t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩) := by
      refine maxIncidentEdgeLength_le (by linarith) ?_
      intro w hw
      rw [SimpleGraph.pathGraph_adj] at hw
      rw [hdist]
      rcases hw with h1 | h2
      · have hweq : w = ⟨i + 1, hi⟩ := Fin.ext (by dsimp only at h1 ⊢; omega)
        rw [hweq, abs_sub_comm, abs_of_nonneg hlen_pos]
        linarith
      · have hipos : 0 < i := by dsimp only at h2; omega
        have hweq : w = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only at h2 ⊢; omega)
        rw [hweq]
        have hprev : 0 ≤ t ⟨i, by omega⟩ - t ⟨i - 1, by omega⟩ :=
          sub_nonneg.mpr (ht (show (⟨i - 1, by omega⟩ : Fin m) < ⟨i, by omega⟩ by
            simp; omega)).le
        rw [abs_of_nonneg hprev]
        have hrat := (hratio (i - 1) (by omega)).1
        have h1' : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2' : (⟨i - 1 + 2, by omega⟩ : Fin m) = ⟨i + 1, hi⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1', h2'] at hrat
        linarith
    have hr := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax
    linarith
  have hleft : ∀ (i : ℕ) (h : i + 1 < m),
      plyRadius (SimpleGraph.pathGraph m) Γ (1 / 2) ⟨i + 1, h⟩ ≤
        t ⟨i + 1, h⟩ - t ⟨i, by omega⟩ := by
    intro i hi
    have hlen_pos : 0 ≤ t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩ :=
      sub_nonneg.mpr (ht (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by simp)).le
    have hmax : maxIncidentEdgeLength (SimpleGraph.pathGraph m) Γ ⟨i + 1, hi⟩ ≤
        2 * (t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩) := by
      refine maxIncidentEdgeLength_le (by linarith) ?_
      intro w hw
      rw [SimpleGraph.pathGraph_adj] at hw
      rw [hdist]
      rcases hw with h1 | h2
      · have hi2 : i + 2 < m := by dsimp only at h1; omega
        have hweq : w = ⟨i + 2, hi2⟩ := Fin.ext (by dsimp only at h1 ⊢; omega)
        rw [hweq, abs_sub_comm]
        have hnext : 0 ≤ t ⟨i + 2, hi2⟩ - t ⟨i + 1, hi⟩ :=
          sub_nonneg.mpr (ht (show (⟨i + 1, hi⟩ : Fin m) < ⟨i + 2, hi2⟩ by simp)).le
        rw [abs_of_nonneg hnext]
        exact (hratio i hi2).2
      · have hweq : w = ⟨i, by omega⟩ := Fin.ext (by dsimp only at h2 ⊢; omega)
        rw [hweq, abs_of_nonneg hlen_pos]
        linarith
    have hr := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax
    linarith
  have hcard := card_filter_ball_le_two_of_line_radii (p₀ := p₀) hu ht hright hleft q
  classical
  have hset : plySetAt (SimpleGraph.pathGraph m) Γ (1 / 2) q =
      Finset.univ.filter
        (fun i : Fin m ↦ dist q (p₀ + t i • u) <
          plyRadius (SimpleGraph.pathGraph m) Γ (1 / 2) i) := by
    ext i
    simp only [mem_plySetAt_iff, mem_plyDisk_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      hpos i]
  rw [plyAt_eq_card, hset]
  exact hcard

end TwoDrawing

section DrawPathAlgorithm

/-- Initial edge lengths assigned by `DrawPath` (`main.tex:270`): `a(0) = w(0)` (corresponding to
`l(v, v₁) = n₁`) and `a(i) = w(i - 1) + w(i)` for `i ≥ 1` (corresponding to
`l(v_i, v_{i+1}) = n_i + n_{i+1}`). -/
def drawPathInit {k : ℕ} (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : i.val = 0 then w i else w ⟨i.val - 1, by omega⟩ + w i

/-- Single relaxation step of `DrawPath` (`main.tex:271-274`): visiting edge `p` updates its
immediate neighboring edges to be at least half as long as edge `p`. -/
noncomputable def drawPathRelaxStep {k : ℕ} (len : Fin k → ℝ) (p : Fin k) (j : Fin k) : ℝ :=
  if j.val + 1 = p.val ∨ p.val + 1 = j.val then max (len p / 2) (len j) else len j

/-- Greedy decreasing-order relaxation loop of `DrawPath`: at each iteration, pick an unvisited
edge of maximum current length and relax its neighbors (`main.tex:270-274`). -/
noncomputable def drawPathLoop {k : ℕ} :
    ℕ → Finset (Fin k) → (Fin k → ℝ) → (Fin k → ℝ)
  | 0, _, len => len
  | t + 1, S, len =>
    if h : (Finset.univ \ S).Nonempty then
      let p := Classical.choose ((Finset.univ \ S).exists_max_image len h)
      drawPathLoop t (insert p S) (drawPathRelaxStep len p)
    else
      len

/-- Edge lengths produced by algorithm `DrawPath` (`main.tex:270-274`) on positive weights
`w : Fin k → ℝ`. -/
noncomputable def drawPathLengths {k : ℕ} (w : Fin k → ℝ) : Fin k → ℝ :=
  drawPathLoop k ∅ (drawPathInit w)

/-- Closed-form target lengths `max_j a_j / 2^|i - j|` computed by `DrawPath`. -/
private noncomputable def drawPathTarget {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun j : Fin k ↦ a j / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val))

private lemma drawPathTarget_ge {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (i j : Fin k) :
    a j / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) ≤ drawPathTarget hk a i := by
  unfold drawPathTarget
  exact Finset.le_sup' (f := fun j : Fin k ↦ a j / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val))
    (Finset.mem_univ j)

private lemma drawPathTarget_ge_self {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (i : Fin k) :
    a i ≤ drawPathTarget hk a i := by
  have h := drawPathTarget_ge hk a i i
  simpa using h

private lemma drawPathTarget_half_le_neighbor_nonneg {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ l, 0 ≤ a l) {p j : Fin k} (hnb : j.val + 1 = p.val ∨ p.val + 1 = j.val) :
    drawPathTarget hk a p / 2 ≤ drawPathTarget hk a j := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  unfold drawPathTarget
  refine Finset.sup'_le _ _ ?_
  intro l _
  have hle : a l / (2 : ℝ) ^ Int.natAbs ((j.val : ℤ) - l.val) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin k ↦ a x / (2 : ℝ) ^ Int.natAbs ((j.val : ℤ) - x.val)) :=
    Finset.le_sup' (f := fun x : Fin k ↦ a x / (2 : ℝ) ^ Int.natAbs ((j.val : ℤ) - x.val))
      (Finset.mem_univ l)
  have hdist : Int.natAbs ((j.val : ℤ) - l.val) ≤ Int.natAbs ((p.val : ℤ) - l.val) + 1 := by
    omega
  have hpow : (2 : ℝ) ^ Int.natAbs ((j.val : ℤ) - l.val) ≤
      (2 : ℝ) ^ (Int.natAbs ((p.val : ℤ) - l.val) + 1) :=
    pow_le_pow_right₀ (by norm_num) hdist
  calc
    a l / (2 : ℝ) ^ Int.natAbs ((p.val : ℤ) - l.val)
        = (a l / (2 : ℝ) ^ (Int.natAbs ((p.val : ℤ) - l.val) + 1)) * 2 := by
          rw [pow_succ]; ring
    _ ≤ (a l / (2 : ℝ) ^ Int.natAbs ((j.val : ℤ) - l.val)) * 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (ha l) (by positivity) hpow)
            (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by norm_num)

private lemma drawPathLoop_eq_target {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∀ (t : ℕ) (S : Finset (Fin k)) (len : Fin k → ℝ),
      S.card + t = k →
      (∀ i, a i ≤ len i ∧ len i ≤ drawPathTarget hk a i) →
      (∀ i ∈ S, len i = drawPathTarget hk a i) →
      (∀ i ∈ S, ∀ j : Fin k, j.val + 1 = i.val ∨ i.val + 1 = j.val → len i / 2 ≤ len j) →
      ∀ i, drawPathLoop t S len i = drawPathTarget hk a i := by
  intro t
  induction t with
  | zero =>
    intro S len hcard _ hS _ i
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    exact hS i (hSuniv ▸ Finset.mem_univ i)
  | succ t ih =>
    intro S len hcard hbounds hS hrelax i
    have hrem : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
      omega
    rw [drawPathLoop]
    split_ifs
    set p := Classical.choose ((Finset.univ \ S).exists_max_image len hrem)
    have hp_spec := Classical.choose_spec ((Finset.univ \ S).exists_max_image len hrem)
    have hp_notS : p ∉ S := (Finset.mem_sdiff.mp hp_spec.1).2
    have hp_max : ∀ q : Fin k, q ∉ S → len q ≤ len p := fun q hq ↦
      hp_spec.2 q (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩)
    -- Show `len p = drawPathTarget hk a p`
    have hp_eq : len p = drawPathTarget hk a p := by
      refine le_antisymm (hbounds p).2 ?_
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      unfold drawPathTarget
      refine Finset.sup'_le _ _ ?_
      intro j _
      -- Walk along indices from `j` toward `p`
      have hwalk : ∀ (d : ℕ) (x : Fin k),
          Int.natAbs ((x.val : ℤ) - j.val) = d →
          (x ∉ S → a j / (2 : ℝ) ^ d ≤ len p) ∧
          (x ∈ S → a j / (2 : ℝ) ^ d ≤ len x) := by
        intro d
        induction d with
        | zero =>
          intro x hdx
          have hxj : x = j := Fin.ext (by omega)
          subst hxj
          refine ⟨fun hnotS ↦ ?_, fun _ ↦ by simpa using (hbounds x).1⟩
          simpa using (hbounds x).1.trans (hp_max x hnotS)
        | succ d ihd =>
          intro x hdx
          -- Step one index closer to `j`
          have hprev_ex : ∃ y : Fin k, (x.val + 1 = y.val ∨ y.val + 1 = x.val) ∧
              Int.natAbs ((y.val : ℤ) - j.val) = d := by
            by_cases hlt : j.val < x.val
            · exact ⟨⟨x.val - 1, by omega⟩, Or.inr (by dsimp only; omega), by dsimp only; omega⟩
            · exact ⟨⟨x.val + 1, by omega⟩, Or.inl rfl, by dsimp only; omega⟩
          obtain ⟨y, hnb, hdy⟩ := hprev_ex
          have ihy := ihd y hdy
          have hstep : a j / (2 : ℝ) ^ (d + 1) ≤ (a j / (2 : ℝ) ^ d) / 2 := by
            rw [pow_succ, div_div]
          have hstep2 : (a j / (2 : ℝ) ^ d) / 2 ≤ a j / (2 : ℝ) ^ d := by
            have hnn : 0 ≤ a j / (2 : ℝ) ^ d := div_nonneg (ha j) (by positivity)
            linarith
          refine ⟨fun hxnotS ↦ ?_, fun hxS ↦ ?_⟩
          · by_cases hyS : y ∈ S
            · have hy_len : a j / (2 : ℝ) ^ d ≤ len y := ihy.2 hyS
              have hrel := hrelax y hyS x hnb
              have hx_le := hp_max x hxnotS
              linarith
            · exact (hstep.trans hstep2).trans (ihy.1 hyS)
          · rw [hS x hxS]
            have hge := drawPathTarget_ge hk a x j
            rwa [hdx] at hge
      exact (hwalk _ p rfl).1 hp_notS
    -- Apply induction hypothesis to `(t, insert p S, drawPathRelaxStep len p)`
    have hcard' : (insert p S).card + t = k := by
      rw [Finset.card_insert_of_notMem hp_notS]
      omega
    have hbounds' : ∀ q, a q ≤ drawPathRelaxStep len p q ∧
        drawPathRelaxStep len p q ≤ drawPathTarget hk a q := by
      intro q
      unfold drawPathRelaxStep
      split_ifs with hnb
      · refine ⟨(hbounds q).1.trans (le_max_right _ _), max_le ?_ (hbounds q).2⟩
        rw [hp_eq]
        exact drawPathTarget_half_le_neighbor_nonneg hk ha hnb
      · exact hbounds q
    have hS' : ∀ q ∈ insert p S, drawPathRelaxStep len p q = drawPathTarget hk a q := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · unfold drawPathRelaxStep
        have hnot : ¬(p.val + 1 = p.val ∨ p.val + 1 = p.val) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hp_eq]
      · refine le_antisymm (hbounds' q).2 ?_
        rw [← hS q hqS]
        unfold drawPathRelaxStep
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl
    have hrelax' : ∀ q ∈ insert p S, ∀ r : Fin k,
        r.val + 1 = q.val ∨ q.val + 1 = r.val →
        drawPathRelaxStep len p q / 2 ≤ drawPathRelaxStep len p r := by
      intro q hq r hnb
      have hge_old : ∀ x, len x ≤ drawPathRelaxStep len p x := by
        intro x
        unfold drawPathRelaxStep
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · have hp_unch : drawPathRelaxStep len p p = len p := by
          unfold drawPathRelaxStep
          have hnot : ¬(p.val + 1 = p.val ∨ p.val + 1 = p.val) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
        rw [hp_unch]
        unfold drawPathRelaxStep
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hnb).elim)]
        exact le_max_left _ _
      · have hq_eq : drawPathRelaxStep len p q = len q := by
          rw [hS' q (Finset.mem_insert_of_mem hqS), hS q hqS]
        rw [hq_eq]
        exact (hrelax q hqS r hnb).trans (hge_old r)
    exact ih (insert p S) (drawPathRelaxStep len p) hcard' hbounds' hS' hrelax' i

private lemma drawPathInit_nonneg {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin k) :
    0 ≤ drawPathInit w i := by
  unfold drawPathInit
  split_ifs
  · exact hw i
  · exact add_nonneg (hw _) (hw _)

/-- Exact closed-form characterization of `drawPathLengths` for nonnegative weights. -/
theorem drawPathLengths_eq_sup {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : Fin k) :
    drawPathLengths w i = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun j : Fin k ↦ drawPathInit w j / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val)) := by
  have ha := drawPathInit_nonneg hw
  exact drawPathLoop_eq_target hk ha k ∅ (drawPathInit w) (by simp)
    (fun j ↦ ⟨le_rfl, drawPathTarget_ge_self hk (drawPathInit w) j⟩)
    (by simp) (by simp) i

/-- Lower bound on the first edge `l(v, v₁) ≥ n₁` produced by `DrawPath`. -/
theorem drawPathLengths_zero_ge {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) :
    w ⟨0, hk⟩ ≤ drawPathLengths w ⟨0, hk⟩ := by
  have heq := drawPathLengths_eq_sup hk hw ⟨0, hk⟩
  have hge := drawPathTarget_ge_self hk (drawPathInit w) ⟨0, hk⟩
  have hinit : drawPathInit w ⟨0, hk⟩ = w ⟨0, hk⟩ := by simp [drawPathInit]
  rw [heq]
  simpa [drawPathTarget, hinit] using hge

/-- Lower bound on internal path edges `l(v_i, v_{i+1}) ≥ n_i + n_{i+1}` produced by `DrawPath`. -/
theorem drawPathLengths_succ_ge {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {i : ℕ} (hi : i + 1 < k) :
    w ⟨i, by omega⟩ + w ⟨i + 1, hi⟩ ≤ drawPathLengths w ⟨i + 1, hi⟩ := by
  have hk : 0 < k := by omega
  have heq := drawPathLengths_eq_sup hk hw ⟨i + 1, hi⟩
  have hge := drawPathTarget_ge_self hk (drawPathInit w) ⟨i + 1, hi⟩
  have hinit : drawPathInit w ⟨i + 1, hi⟩ = w ⟨i, by omega⟩ + w ⟨i + 1, hi⟩ := by
    simp [drawPathInit]
  rw [heq]
  simpa [drawPathTarget, hinit] using hge

/-- Consecutive edge lengths produced by `DrawPath` satisfy the 2-drawing ratio condition. -/
theorem drawPathLengths_ratio {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {i : ℕ} (hi : i + 1 < k) :
    drawPathLengths w ⟨i, by omega⟩ / 2 ≤ drawPathLengths w ⟨i + 1, hi⟩ ∧
      drawPathLengths w ⟨i + 1, hi⟩ ≤ 2 * drawPathLengths w ⟨i, by omega⟩ := by
  have hk : 0 < k := by omega
  have ha := drawPathInit_nonneg hw
  have h1 := drawPathTarget_half_le_neighbor_nonneg hk ha
    (p := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) (Or.inr rfl)
  have h2 := drawPathTarget_half_le_neighbor_nonneg hk ha
    (p := ⟨i + 1, hi⟩) (j := ⟨i, by omega⟩) (Or.inl rfl)
  have heq1 : drawPathLengths w ⟨i, by omega⟩ = drawPathTarget hk (drawPathInit w) ⟨i, by omega⟩ :=
    drawPathLengths_eq_sup hk hw ⟨i, by omega⟩
  have heq2 : drawPathLengths w ⟨i + 1, hi⟩ = drawPathTarget hk (drawPathInit w) ⟨i + 1, hi⟩ :=
    drawPathLengths_eq_sup hk hw ⟨i + 1, hi⟩
  rw [heq1, heq2]
  exact ⟨h1, by linarith⟩

private lemma sum_inv_two_pow_natAbs_le_three (k : ℕ) (j : Fin k) :
    ∑ i : Fin k, (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) ≤ 3 := by
  have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m ≤ 2 := by
    intro n
    have hsum : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ n := by
      rw [geom_sum_eq (by norm_num)]
      ring
    rw [hsum]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hsplit : ∑ i : Fin k, (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) ≤
      (∑ d ∈ Finset.range (j.val + 1), (1 / 2 : ℝ) ^ d) +
        (∑ d ∈ Finset.range (k - j.val), (1 / 2 : ℝ) ^ d) - 1 := by
    have hleft : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val ≤ j.val),
        (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) ≤
        ∑ d ∈ Finset.range (j.val + 1), (1 / 2 : ℝ) ^ d := by
      set L := Finset.univ.filter (fun i : Fin k ↦ i.val ≤ j.val)
      have hterm : ∀ i ∈ L, (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) =
          (1 / 2 : ℝ) ^ (j.val - i.val) := by
        intro i hi
        have hle : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
        have habs : Int.natAbs ((i.val : ℤ) - j.val) = j.val - i.val := by omega
        rw [habs, one_div_pow]
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn (fun i : Fin k ↦ j.val - i.val) (L : Set (Fin k)) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : a.val ≤ j.val := (Finset.mem_filter.mp ha).2
        have hb' : b.val ≤ j.val := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      rw [← Finset.sum_image (f := fun d : ℕ ↦ (1 / 2 : ℝ) ^ d) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have hle : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    have hright : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ j.val < i.val),
        (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) ≤
        (∑ d ∈ Finset.range (k - j.val), (1 / 2 : ℝ) ^ d) - 1 := by
      have hpos : 0 < k - j.val := by omega
      have hrange : ∑ d ∈ Finset.range (k - j.val), (1 / 2 : ℝ) ^ d =
          1 + ∑ d ∈ (Finset.range (k - j.val)).erase 0, (1 / 2 : ℝ) ^ d := by
        have h0 : 0 ∈ Finset.range (k - j.val) := Finset.mem_range.mpr hpos
        rw [← Finset.add_sum_erase _ _ h0, pow_zero]
      rw [hrange, add_sub_cancel_left]
      set R := Finset.univ.filter (fun i : Fin k ↦ j.val < i.val)
      have hterm : ∀ i ∈ R, (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) =
          (1 / 2 : ℝ) ^ (i.val - j.val) := by
        intro i hi
        have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
        have habs : Int.natAbs ((i.val : ℤ) - j.val) = i.val - j.val := by omega
        rw [habs, one_div_pow]
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn (fun i : Fin k ↦ i.val - j.val) (R : Set (Fin k)) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : j.val < a.val := (Finset.mem_filter.mp ha).2
        have hb' : j.val < b.val := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      rw [← Finset.sum_image (f := fun d : ℕ ↦ (1 / 2 : ℝ) ^ d) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hpart : ∑ i : Fin k, (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val ≤ j.val),
          (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬(i.val ≤ j.val)),
          (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val ≤ j.val) _).symm
    have hnot : Finset.univ.filter (fun i : Fin k ↦ ¬(i.val ≤ j.val)) =
        Finset.univ.filter (fun i : Fin k ↦ j.val < i.val) := by
      ext i; simp [not_le]
    rw [hpart, hnot]
    linarith
  linarith [hgeom (j.val + 1), hgeom (k - j.val)]

/-- Total length bound of `DrawPath`: `∑ i, drawPathLengths w i ≤ 6 * ∑ i, w i`. -/
theorem sum_drawPathLengths_le {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i : Fin k, drawPathLengths w i ≤ 6 * ∑ i : Fin k, w i := by
  cases k with
  | zero => simp
  | succ k' =>
    have hk : 0 < k' + 1 := Nat.succ_pos k'
    have ha := drawPathInit_nonneg hw
    have hpoint : ∀ i : Fin (k' + 1),
        drawPathLengths w i ≤
          ∑ j : Fin (k' + 1),
            drawPathInit w j / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) := by
      intro i
      rw [drawPathLengths_eq_sup hk hw i]
      refine Finset.sup'_le _ _ ?_
      intro j _
      exact Finset.single_le_sum (f := fun l : Fin (k' + 1) ↦
        drawPathInit w l / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - l.val))
        (fun l _ ↦ div_nonneg (ha l) (by positivity)) (Finset.mem_univ j)
    have hsum_init : ∑ j : Fin (k' + 1), drawPathInit w j ≤ 2 * ∑ j : Fin (k' + 1), w j := by
      have hterm : ∀ j : Fin (k' + 1), drawPathInit w j =
          w j + if h : 0 < j.val then w ⟨j.val - 1, by omega⟩ else 0 := by
        intro j
        unfold drawPathInit
        by_cases hj : j.val = 0
        · simp [hj]
        · have hjpos : 0 < j.val := by omega
          simp [hj, hjpos, add_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hshift : ∑ j : Fin (k' + 1),
          (if h : 0 < j.val then w ⟨j.val - 1, by omega⟩ else 0) ≤
          ∑ j : Fin (k' + 1), w j := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ, Nat.succ_pos,
          Nat.add_sub_cancel, zero_add]
        have hlast := hw (Fin.last k')
        rw [Fin.sum_univ_castSucc]
        have heq : ∑ i : Fin k', w ⟨i.val, by omega⟩ = ∑ i : Fin k', w i.castSucc := rfl
        rw [heq]
        linarith
      linarith
    calc
      ∑ i : Fin (k' + 1), drawPathLengths w i
          ≤ ∑ i : Fin (k' + 1), ∑ j : Fin (k' + 1),
              drawPathInit w j / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) :=
        Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = ∑ j : Fin (k' + 1), ∑ i : Fin (k' + 1),
              drawPathInit w j * ((1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = ∑ j : Fin (k' + 1), drawPathInit w j *
              ∑ i : Fin (k' + 1), (1 : ℝ) / (2 : ℝ) ^ Int.natAbs ((i.val : ℤ) - j.val) := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : Fin (k' + 1), drawPathInit w j * 3 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_natAbs_le_three (k' + 1) j) (ha j)
      _ = 3 * ∑ j : Fin (k' + 1), drawPathInit w j := by
        rw [← Finset.sum_mul, mul_comm]
      _ ≤ 6 * ∑ j : Fin (k' + 1), w j := by linarith

/-- Cumulative 1D coordinates along the path `(v, v₁, ..., v_k)` built from `drawPathLengths w`. -/
noncomputable def drawPathCoord {k : ℕ} (w : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val), drawPathLengths w j

/-- Straight-line planar drawing of `pathGraph (k + 1)` (representing `(v, v₁, ..., v_k)`)
constructed by `DrawPath` along the horizontal axis. -/
noncomputable def drawPathDrawing {k : ℕ} (w : Fin k → ℝ) (i : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  drawPathCoord w i • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma drawPathCoord_succ_sub {k : ℕ} (w : Fin k → ℝ) (i : Fin k) :
    drawPathCoord w i.succ - drawPathCoord w i.castSucc = drawPathLengths w i := by
  unfold drawPathCoord
  have hfilter : Finset.univ.filter (fun j : Fin k ↦ j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin k ↦ j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < i.castSucc.val) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem]
  ring

private lemma drawPathCoord_last {k : ℕ} (w : Fin k → ℝ) :
    drawPathCoord w (Fin.last k) = ∑ j : Fin k, drawPathLengths w j := by
  unfold drawPathCoord
  have hfilter : Finset.univ.filter (fun j : Fin k ↦ j.val < (Fin.last k).val) = Finset.univ := by
    ext j
    simp
  rw [hfilter]

/-- **Lemma (`lem:two-drawing-length`, `main.tex:276-278`)**: For positive vertex weights
`w : Fin k → ℝ` with `∑ i, w i ≤ n`, algorithm `DrawPath` produces a 2-drawing `Γ` of the
anchored path `(v, v₁, ..., v_k)` such that `l(v, v₁) ≥ w(0)`, `l(v_i, v_{i+1}) ≥ w(i - 1) + w(i)`,
and total path length `l(P) = dist (Γ 0) (Γ k) ≤ 6 * n`. -/
theorem drawPath_isTwoDrawing_and_length_le {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) {n : ℝ} (hn : ∑ i : Fin k, w i ≤ n) :
    IsTwoDrawing (drawPathDrawing w) ∧
    w ⟨0, hk⟩ ≤ dist (drawPathDrawing w 0) (drawPathDrawing w ⟨1, by omega⟩) ∧
    (∀ (i : ℕ) (hi : i + 1 < k),
      w ⟨i, by omega⟩ + w ⟨i + 1, hi⟩ ≤
        dist (drawPathDrawing w ⟨i + 1, by omega⟩) (drawPathDrawing w ⟨i + 2, by omega⟩)) ∧
    dist (drawPathDrawing w 0) (drawPathDrawing w (Fin.last k)) ≤ 6 * n := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hlen_pos : ∀ i : Fin k, 0 < drawPathLengths w i := by
    intro i
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
      rw [hi0]
      exact lt_of_lt_of_le (hw ⟨0, hk⟩) (drawPathLengths_zero_ge hk hw0)
    | succ m =>
      have hmlt : m + 1 < k := by omega
      have him : i = ⟨m + 1, hmlt⟩ := Fin.ext hi
      rw [him]
      exact lt_of_lt_of_le (add_pos (hw ⟨m, by omega⟩) (hw ⟨m + 1, hmlt⟩))
        (drawPathLengths_succ_ge hw0 hmlt)
  have hmono : StrictMono (drawPathCoord w) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    have hsub := drawPathCoord_succ_sub w i
    linarith [hlen_pos i]
  have hu : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp
  have hdist : ∀ a b : Fin (k + 1),
      dist (drawPathDrawing w a) (drawPathDrawing w b) =
        |drawPathCoord w a - drawPathCoord w b| := by
    intro a b
    unfold drawPathDrawing
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), drawPathCoord w, hu,
      fun i ↦ by simp [drawPathDrawing], hmono, ?_⟩
    intro i hi
    have hi' : i + 1 < k := by omega
    have hs1 := drawPathCoord_succ_sub w ⟨i, by omega⟩
    have hs2 := drawPathCoord_succ_sub w ⟨i + 1, hi'⟩
    have heq1 : (⟨i, by omega⟩ : Fin k).castSucc = ⟨i, by omega⟩ := rfl
    have heq2 : (⟨i, by omega⟩ : Fin k).succ = ⟨i + 1, by omega⟩ := rfl
    have heq3 : (⟨i + 1, hi'⟩ : Fin k).castSucc = ⟨i + 1, by omega⟩ := rfl
    have heq4 : (⟨i + 1, hi'⟩ : Fin k).succ = ⟨i + 2, hi⟩ := rfl
    rw [heq1, heq2] at hs1
    rw [heq3, heq4] at hs2
    rw [hs1, hs2]
    exact drawPathLengths_ratio hw0 hi'
  · rw [hdist]
    have hs0 := drawPathCoord_succ_sub w ⟨0, hk⟩
    have h0 : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
    have h1 : (⟨0, hk⟩ : Fin k).succ = ⟨1, by omega⟩ := rfl
    rw [h0, h1] at hs0
    rw [abs_sub_comm, hs0, abs_of_pos (hlen_pos ⟨0, hk⟩)]
    exact drawPathLengths_zero_ge hk hw0
  · intro i hi
    rw [hdist]
    have hsi := drawPathCoord_succ_sub w ⟨i + 1, hi⟩
    have h1 : (⟨i + 1, hi⟩ : Fin k).castSucc = ⟨i + 1, by omega⟩ := rfl
    have h2 : (⟨i + 1, hi⟩ : Fin k).succ = ⟨i + 2, by omega⟩ := rfl
    rw [h1, h2] at hsi
    rw [abs_sub_comm, hsi, abs_of_pos (hlen_pos ⟨i + 1, hi⟩)]
    exact drawPathLengths_succ_ge hw0 hi
  · rw [hdist]
    have hcoord0 : drawPathCoord w 0 = 0 := by simp [drawPathCoord]
    rw [hcoord0, zero_sub, abs_neg, drawPathCoord_last,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ (hlen_pos j).le)]
    exact (sum_drawPathLengths_le hw0).trans (by linarith)

end DrawPathAlgorithm

end Papers.arxiv_1808_03139

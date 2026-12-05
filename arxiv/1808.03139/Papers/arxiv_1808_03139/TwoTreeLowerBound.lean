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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Combinatorics.SimpleGraph.KTree
public import Papers.arxiv_1808_03139.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lower Bound of `Ω(√(n / log n))` on the Ply Number of `2`-Trees

This module formalizes Section 4 of Goodrich and Johnson, *Low Ply Drawings of Trees and 2-Trees*
(`arXiv:1808.03139`):

- `mem_plyDisk_of_dist_gt` (Lemma, `main.tex:321-323`): if two adjacent vertices `w₁, w₂` satisfy
  `d(v, w₁) > (1 + 1 / α) d(v, w₂)` (with `α > 0`), then the `α`-ply disk of `w₂` contains `v`.
- `twoTreeGraph` and `twoTreeGraph_isTwoTree`: an explicit family of `2`-trees
  (`SimpleGraph.IsTwoTree`) containing an apex vertex adjacent to `m` disjoint complete binary
  trees of height `h` (`main.tex:317`).
- `twoTreeGraph_plyNumber_lowerBound`: the two-case / annulus-packing area lower bound showing
  that every injective planar drawing of `twoTreeGraph m h` has `α`-ply number at least
  `min m ((2^h / (2 * h)) * (α² / ((α + 1)² * (1 + 1 / α)²)))`.
- `exists_twoTree_plyNumber_lowerBound` (Theorem, `main.tex:346-348`): for every `n ≥ 4`,
  `twoTreeFamily n` is a `2`-tree on at most `5 * n` vertices such that for any fixed `α > 0`,
  there exists `C > 0` with `C * √(n / log n) ≤ plyNumber (twoTreeFamily n) Γ α` for every
  injective drawing `Γ`.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph MeasureTheory

section DistanceRatioLemma

/-- **Lemma (`main.tex:321-323`)**: If two adjacent vertices `w₁` and `w₂` satisfy
`dist q (Γ w₁) > (1 + 1 / α) * dist q (Γ w₂)` with `α > 0`, then the open `α`-ply disk of `w₂`
contains `q`. -/
theorem mem_plyDisk_of_dist_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (Γ : V → EuclideanSpace ℝ (Fin 2)) {α : ℝ} (hα : 0 < α)
    {w₁ w₂ : V} (hadj : G.Adj w₁ w₂) {q : EuclideanSpace ℝ (Fin 2)}
    (hgt : (1 + 1 / α) * dist q (Γ w₂) < dist q (Γ w₁)) :
    q ∈ plyDisk G Γ α w₂ := by
  rw [mem_plyDisk_iff]
  have htri : dist q (Γ w₁) ≤ dist q (Γ w₂) + dist (Γ w₂) (Γ w₁) := dist_triangle _ _ _
  have hgap : (1 / α) * dist q (Γ w₂) < dist (Γ w₂) (Γ w₁) := by linarith
  have hmul : α * ((1 / α) * dist q (Γ w₂)) < α * dist (Γ w₂) (Γ w₁) :=
    mul_lt_mul_of_pos_left hgap hα
  have hcancel : α * ((1 / α) * dist q (Γ w₂)) = dist q (Γ w₂) := by
    field_simp [hα.ne']
  rw [hcancel] at hmul
  exact lt_of_lt_of_le hmul (mul_dist_le_plyRadius hα.le hadj.symm)

end DistanceRatioLemma

section TwoTreeConstruction

/-- Number of vertices in a complete binary tree of height `h` (`2^(h+1) - 1`). -/
def binTreeSize (h : ℕ) : ℕ :=
  2 ^ (h + 1) - 1

/-- Total number of vertices `1 + m * (2^(h+1) - 1)` in `twoTreeGraph m h`. -/
def twoTreeOrder (m h : ℕ) : ℕ :=
  1 + m * binTreeSize h

private lemma three_le_binTreeSize {h : ℕ} (hh : 1 ≤ h) : 3 ≤ binTreeSize h := by
  unfold binTreeSize
  have hpow : 4 ≤ 2 ^ (h + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

/-- The non-apex earlier parent of vertex `p ≥ 3` in the elimination order of `twoTreeGraph m h`:
within each copy `T_i`, vertex `(i, k)` (`k ≥ 2`) attaches to `(i, k / 2)`, and each additional
root `(i, 1)` (`i ≥ 1`) attaches to `(0, 1)`. -/
def twoTreeSecondParent (h p : ℕ) : ℕ :=
  let s := binTreeSize h
  let i := (p - 1) / s
  let r := (p - 1) % s
  if r = 0 then 1 else 1 + i * s + ((r + 1) / 2 - 1)

private lemma twoTreeSecondParent_bounds {h p : ℕ} (hh : 1 ≤ h) (hp : 3 ≤ p) :
    1 ≤ twoTreeSecondParent h p ∧ twoTreeSecondParent h p < p := by
  unfold twoTreeSecondParent
  dsimp only
  set s := binTreeSize h
  have hs3 : 3 ≤ s := three_le_binTreeSize hh
  split_ifs with hr
  · omega
  · have hdiv := Nat.div_add_mod (p - 1) s
    have hrem : (p - 1) % s < s := Nat.mod_lt _ (by omega)
    have hr1 : 1 ≤ (p - 1) % s := by omega
    have hhalf : ((p - 1) % s + 1) / 2 - 1 < (p - 1) % s := by omega
    constructor
    · omega
    · rw [Nat.mul_comm] at hdiv
      omega

/-- Symmetric adjacency relation for the `2`-tree `twoTreeGraph m h` on `Fin (twoTreeOrder m h)`:
vertex `0` is the apex adjacent to every other vertex, `{0, 1, 2}` is a triangle, and every vertex
`p ≥ 3` is adjacent to `0` and `twoTreeSecondParent h p`. -/
def twoTreeAdj (m h : ℕ) (x y : Fin (twoTreeOrder m h)) : Prop :=
  (x.val < y.val ∧
    (x.val = 0 ∨ (y.val = 2 ∧ x.val = 1) ∨ (3 ≤ y.val ∧ x.val = twoTreeSecondParent h y.val))) ∨
  (y.val < x.val ∧
    (y.val = 0 ∨ (x.val = 2 ∧ y.val = 1) ∨ (3 ≤ x.val ∧ y.val = twoTreeSecondParent h x.val)))

/-- The `2`-tree on `1 + m * (2^(h+1) - 1)` vertices consisting of an apex vertex `0` connected to
all vertices of `m` disjoint complete binary trees of height `h` (with roots linked to `(0, 1)` to
form a full `2`-tree). -/
def twoTreeGraph (m h : ℕ) : SimpleGraph (Fin (twoTreeOrder m h)) where
  Adj := twoTreeAdj m h
  symm := ⟨fun _ _ hxy ↦ hxy.symm⟩
  loopless := ⟨fun _ hx ↦ by
    unfold twoTreeAdj at hx
    rcases hx with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega⟩

/-- General induction principle: any graph on `Fin (N + 3)` whose first `3` vertices form a
triangle and in which every vertex `p ≥ 3` has exactly two adjacent earlier neighbors is a
`2`-tree (`SimpleGraph.IsTwoTree`). -/
private lemma isTwoTree_of_elim_order :
    ∀ (N : ℕ) (G : SimpleGraph (Fin (N + 3))),
      (∀ i j : Fin (N + 3), i.val < 3 → j.val < 3 → i ≠ j → G.Adj i j) →
      (∀ p : Fin (N + 3), 3 ≤ p.val →
        ∃ a b : Fin (N + 3), a.val < b.val ∧ b.val < p.val ∧ G.Adj a b ∧
          ∀ q : Fin (N + 3), q.val < p.val → (G.Adj p q ↔ q = a ∨ q = b)) →
      G.IsTwoTree
  | 0, G, htri, _ => by
    have htop : G = ⊤ := by
      ext i j
      simp only [top_adj]
      exact ⟨fun h ↦ h.ne, fun hne ↦ htri i j i.isLt j.isLt hne⟩
    subst htop
    exact (isKTree_top_of_card (V := Fin 3) (k := 2) (by simp)).isTwoTree
  | N + 1, G, htri, helim => by
    let v : Fin (N + 4) := Fin.last (N + 3)
    have hv3 : 3 ≤ v.val := by simp [v]
    obtain ⟨a, b, hab, hbv, hG_ab, hnb⟩ := helim v hv3
    have hne_ab : a ≠ b := fun h ↦ by subst h; omega
    let U : Finset (Fin (N + 4)) := {a, b}
    have hUcard : U.card = 2 := Finset.card_pair hne_ab
    have hUcl : G.IsClique (U : Set (Fin (N + 4))) := by
      intro x hx y hy hxy
      simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hG_ab
      · exact hG_ab.symm
      · exact (hxy rfl).elim
    have hN : ∀ q : Fin (N + 4), G.Adj v q ↔ q ∈ U := by
      intro q
      simp only [U, Finset.mem_insert, Finset.mem_singleton]
      by_cases hqv : q = v
      · subst hqv
        refine ⟨fun h ↦ (G.loopless.irrefl v h).elim, ?_⟩
        rintro (h | h) <;> (have := congrArg Fin.val h; simp [v] at this; omega)
      · have hqlt : q.val < v.val := by
          have := q.isLt
          have : q.val ≠ v.val := fun h ↦ hqv (Fin.ext h)
          simp only [v, Fin.val_last] at this ⊢
          omega
        exact hnb q hqlt
    let H : SimpleGraph (Fin (N + 3)) := G.comap Fin.castSucc
    have hH : H.IsTwoTree := isTwoTree_of_elim_order N H
      (fun i j hi hj hij ↦
        htri i.castSucc j.castSucc hi hj (fun h ↦ hij (Fin.castSucc_injective _ h)))
      (fun p hp ↦ by
        obtain ⟨a', b', hab', hb'p, hGa'b', hnb'⟩ := helim p.castSucc hp
        have ha'lt : a'.val < N + 3 := by have := p.isLt; omega
        have hb'lt : b'.val < N + 3 := by have := p.isLt; omega
        refine ⟨⟨a'.val, ha'lt⟩, ⟨b'.val, hb'lt⟩, hab', hb'p, ?_, ?_⟩
        · change G.Adj (Fin.castSucc ⟨a'.val, ha'lt⟩) (Fin.castSucc ⟨b'.val, hb'lt⟩)
          simpa using hGa'b'
        · intro q hqp
          change G.Adj p.castSucc q.castSucc ↔ _
          rw [hnb' q.castSucc hqp]
          simp only [Fin.ext_iff, Fin.val_castSucc])
    let e : G.induce {x : Fin (N + 4) | x ≠ v} ≃g H :=
      { toFun := fun x ↦ ⟨x.1.val, by
          have hne : x.1.val ≠ N + 3 := fun h ↦ x.2 (Fin.ext (by simpa [v] using h))
          have := x.1.isLt
          omega⟩
        invFun := fun y ↦ ⟨y.castSucc, Fin.castSucc_ne_last y⟩
        left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun y ↦ Fin.ext rfl
        map_rel_iff' := fun {x y} ↦ by
          change G.Adj _ _ ↔ G.Adj x.1 y.1
          rfl }
    have hInd : (G.induce {x : Fin (N + 4) | x ≠ v}).IsTwoTree :=
      (SimpleGraph.Iso.isTwoTree_iff e).mpr hH
    rw [SimpleGraph.isTwoTree_iff, SimpleGraph.isKTree_iff]
    refine Or.inr ⟨by simp, v, U, hN, hUcard, hUcl, (SimpleGraph.isTwoTree_iff _).mp hInd⟩

/-- `twoTreeGraph m h` is a genuine `2`-tree (`SimpleGraph.IsTwoTree`) whenever `m ≥ 1` and
`h ≥ 1`. -/
theorem twoTreeGraph_isTwoTree {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) :
    (twoTreeGraph m h).IsTwoTree := by
  have hs3 : 3 ≤ binTreeSize h := three_le_binTreeSize hh
  have hord : 3 ≤ twoTreeOrder m h := by
    unfold twoTreeOrder
    nlinarith
  let N := twoTreeOrder m h - 3
  have hNeq : twoTreeOrder m h = N + 3 := by omega
  let e : twoTreeGraph m h ≃g (twoTreeGraph m h).comap (Fin.cast hNeq.symm) :=
    { toFun := Fin.cast hNeq
      invFun := Fin.cast hNeq.symm
      left_inv := fun x ↦ Fin.ext rfl
      right_inv := fun x ↦ Fin.ext rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [SimpleGraph.Iso.isTwoTree_iff e]
  refine isTwoTree_of_elim_order N _ ?_ ?_
  · intro i j hi hj hij
    change twoTreeAdj m h (Fin.cast hNeq.symm i) (Fin.cast hNeq.symm j)
    unfold twoTreeAdj
    simp only [Fin.val_cast]
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Or.inl ⟨hlt, ?_⟩
      omega
    · refine Or.inr ⟨hgt, ?_⟩
      omega
  · intro p hp
    have hbd := twoTreeSecondParent_bounds hh hp
    let a : Fin (N + 3) := ⟨0, by omega⟩
    let b : Fin (N + 3) := ⟨twoTreeSecondParent h p.val, by omega⟩
    refine ⟨a, b, hbd.1, hbd.2, ?_, ?_⟩
    · change twoTreeAdj m h (Fin.cast hNeq.symm a) (Fin.cast hNeq.symm b)
      unfold twoTreeAdj
      exact Or.inl ⟨by simp only [a, b, Fin.val_cast]; omega, Or.inl rfl⟩
    · intro q hqp
      change twoTreeAdj m h (Fin.cast hNeq.symm p) (Fin.cast hNeq.symm q) ↔ q = a ∨ q = b
      unfold twoTreeAdj
      simp only [Fin.val_cast, Fin.ext_iff, a, b]
      constructor
      · rintro (⟨hlt, _⟩ | ⟨_, h0 | ⟨hp2, _⟩ | ⟨_, hsp⟩⟩)
        · omega
        · exact Or.inl h0
        · omega
        · exact Or.inr hsp
      · rintro (hq0 | hqb)
        · exact Or.inr ⟨hqp, Or.inl hq0⟩
        · exact Or.inr ⟨hqp, Or.inr (Or.inr ⟨hp, hqb⟩)⟩

/-- Index of the `k`-th heap-indexed node (`1 ≤ k ≤ binTreeSize h`) of tree copy `i : Fin m` inside
`twoTreeGraph m h`. -/
def nodeIdx {m h : ℕ} (i : Fin m) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ binTreeSize h) :
    Fin (twoTreeOrder m h) :=
  ⟨1 + i.val * binTreeSize h + (k - 1), by
    unfold twoTreeOrder
    have hi : i.val + 1 ≤ m := i.isLt
    have hmul : (i.val + 1) * binTreeSize h ≤ m * binTreeSize h :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at hmul
    omega⟩

private lemma nodeIdx_ne_zero {m h : ℕ} (i : Fin m) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ binTreeSize h) :
    nodeIdx i k hk1 hk2 ≠ ⟨0, by unfold twoTreeOrder; omega⟩ := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [nodeIdx] at hval
  omega

private lemma adj_apex_nodeIdx {m h : ℕ} (i : Fin m) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ binTreeSize h) :
    (twoTreeGraph m h).Adj ⟨0, by unfold twoTreeOrder; omega⟩ (nodeIdx i k hk1 hk2) := by
  change twoTreeAdj m h _ _
  unfold twoTreeAdj
  refine Or.inl ⟨?_, Or.inl rfl⟩
  simp only [nodeIdx]
  omega

private lemma adj_parent_nodeIdx {m h : ℕ} (i : Fin m) {k : ℕ} (hk2 : 2 ≤ k)
    (hkU : k ≤ binTreeSize h) :
    (twoTreeGraph m h).Adj (nodeIdx i (k / 2) (by omega) (by omega))
      (nodeIdx i k (by omega) hkU) := by
  change twoTreeAdj m h _ _
  unfold twoTreeAdj
  refine Or.inl ⟨?_, ?_⟩
  · simp only [nodeIdx]
    omega
  · by_cases hcase : (nodeIdx i k (by omega) hkU).val = 2
    · refine Or.inr (Or.inl ⟨hcase, ?_⟩)
      simp only [nodeIdx] at hcase ⊢
      have hi0 : i.val = 0 := by
        by_contra hne
        have : 1 ≤ i.val := by omega
        have hs : 2 ≤ binTreeSize h := by omega
        nlinarith
      rw [hi0] at hcase ⊢
      omega
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · simp only [nodeIdx] at hcase ⊢
        omega
      · change 1 + i.val * binTreeSize h + (k / 2 - 1) =
            twoTreeSecondParent h (1 + i.val * binTreeSize h + (k - 1))
        unfold twoTreeSecondParent
        set s := binTreeSize h
        have hr_lt : k - 1 < s := by omega
        have hsub : 1 + i.val * s + (k - 1) - 1 = i.val * s + (k - 1) := by omega
        have hdiv : (i.val * s + (k - 1)) / s = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, add_zero]
        have hmod : (i.val * s + (k - 1)) % s = k - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        dsimp only
        rw [hsub, hdiv, hmod]
        have hrne : k - 1 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hrne h).elim)]
        have hksub : k - 1 + 1 = k := by omega
        rw [hksub]

end TwoTreeConstruction

section VolumeAndAnnulusLowerBound

private lemma plyNumber_ge_card_mul_area_ratio {V : Type*} [Fintype V] {G : SimpleGraph V}
    (Γ : V → EuclideanSpace ℝ (Fin 2)) {α : ℝ}
    (S : Finset V) (c : EuclideanSpace ℝ (Fin 2)) {rSmall rBig : ℝ}
    (hrS : 0 < rSmall) (hrB : 0 < rBig)
    (hsub_ply : ∀ w ∈ S, Metric.ball (Γ w) rSmall ⊆ plyDisk G Γ α w)
    (hsub_big : ∀ w ∈ S, Metric.ball (Γ w) rSmall ⊆ Metric.ball c rBig) :
    (S.card : ℝ) * rSmall ^ 2 ≤ (plyNumber G Γ α : ℝ) * rBig ^ 2 := by
  have hpt : ∀ q : EuclideanSpace ℝ (Fin 2),
      (∑ w ∈ S, (Metric.ball (Γ w) rSmall).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) q) ≤
        (plyNumber G Γ α : ENNReal) *
          (Metric.ball c rBig).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) q := by
    intro q
    by_cases hqD : q ∈ Metric.ball c rBig
    · classical
      rw [Set.indicator_of_mem hqD, Pi.one_apply, mul_one]
      have hsum_eq : (∑ w ∈ S,
            (Metric.ball (Γ w) rSmall).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) q) =
          ((S.filter (fun w ↦ q ∈ Metric.ball (Γ w) rSmall)).card : ENNReal) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hqw : q ∈ Metric.ball (Γ w) rSmall
        · simp [hqw]
        · simp [hqw]
      rw [hsum_eq]
      have hcard_le : (S.filter (fun w ↦ q ∈ Metric.ball (Γ w) rSmall)).card ≤
          plyNumber G Γ α := by
        refine le_trans ?_ (plyAt_le_plyNumber G Γ α q)
        rw [plyAt_eq_card]
        refine Finset.card_le_card ?_
        intro w hw
        rw [mem_plySetAt_iff]
        have hw' := Finset.mem_filter.mp hw
        exact hsub_ply w hw'.1 hw'.2
      exact_mod_cast hcard_le
    · rw [Set.indicator_of_notMem hqD, mul_zero]
      refine le_of_eq ?_
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hnot : q ∉ Metric.ball (Γ w) rSmall := fun h ↦ hqD (hsub_big w hw h)
      exact Set.indicator_of_notMem hnot _
  have hint :
      (∫⁻ q, ∑ w ∈ S,
          (Metric.ball (Γ w) rSmall).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) q ∂volume) ≤
        ∫⁻ q, (plyNumber G Γ α : ENNReal) *
          (Metric.ball c rBig).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) q ∂volume :=
    lintegral_mono hpt
  rw [lintegral_finsetSum S
      (f := fun w q ↦
        (Metric.ball (Γ w) rSmall).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) q)
      (fun w _ ↦ measurable_const.indicator measurableSet_ball),
    lintegral_const_mul (plyNumber G Γ α : ENNReal)
      (f := (Metric.ball c rBig).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal))
      (measurable_const.indicator measurableSet_ball)] at hint
  simp_rw [lintegral_indicator_one measurableSet_ball, EuclideanSpace.volume_ball_fin_two] at hint
  rw [Finset.sum_const, nsmul_eq_mul] at hint
  have hlhs : ((S.card : ℝ) * rSmall ^ 2 * Real.pi) ≥ 0 := by positivity
  have hrhs : ((plyNumber G Γ α : ℝ) * rBig ^ 2 * Real.pi) ≥ 0 := by positivity
  have hcastL : (S.card : ENNReal) * (ENNReal.ofReal rSmall ^ 2 * ENNReal.ofReal Real.pi) =
      ENNReal.ofReal ((S.card : ℝ) * rSmall ^ 2 * Real.pi) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hrS.le, ENNReal.ofReal_natCast, mul_assoc]
  have hcastR : (plyNumber G Γ α : ENNReal) * (ENNReal.ofReal rBig ^ 2 * ENNReal.ofReal Real.pi) =
      ENNReal.ofReal ((plyNumber G Γ α : ℝ) * rBig ^ 2 * Real.pi) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hrB.le, ENNReal.ofReal_natCast, mul_assoc]
  rw [hcastL, hcastR] at hint
  have hreal : (S.card : ℝ) * rSmall ^ 2 * Real.pi ≤
      (plyNumber G Γ α : ℝ) * rBig ^ 2 * Real.pi :=
    (ENNReal.ofReal_le_ofReal_iff hrhs).mp hint
  exact le_of_mul_le_mul_right hreal Real.pi_pos

/-- Explicit lower bound for `twoTreeGraph m h`: for any `m`, `h ≥ 1`, `α > 0`, and any
injective straight-line drawing `Γ`, either `plyNumber ≥ m` or
`plyNumber ≥ (2^h / (2 * h)) * (α² / ((α + 1)² * (1 + 1 / α)²))`. -/
theorem twoTreeGraph_plyNumber_lowerBound {m h : ℕ} (hh : 1 ≤ h)
    {α : ℝ} (hα : 0 < α) {Γ : Fin (twoTreeOrder m h) → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective Γ) :
    min (m : ℝ)
      (((2 : ℝ) ^ h / (2 * (h : ℝ))) *
        (α ^ 2 / ((α + 1) ^ 2 * (1 + 1 / α) ^ 2))) ≤
      (plyNumber (twoTreeGraph m h) Γ α : ℝ) := by
  let apex : Fin (twoTreeOrder m h) := ⟨0, by unfold twoTreeOrder; omega⟩
  by_cases hcase : ∀ i : Fin m,
      ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ binTreeSize h),
        Γ apex ∈ plyDisk (twoTreeGraph m h) Γ α (nodeIdx i k hk1 hk2)
  · -- Case 1: every binary tree T_i has a vertex whose ply disk contains the apex
    refine (min_le_left _ _).trans ?_
    choose fk hfk1 hfk2 hfk_mem using hcase
    let f : Fin m → Fin (twoTreeOrder m h) := fun i ↦ nodeIdx i (fk i) (hfk1 i) (hfk2 i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have hval := congrArg Fin.val heq
      simp only [f, nodeIdx] at hval
      set s := binTreeSize h
      have h1 : fk i₁ - 1 < s := by have := hfk2 i₁; have := hfk1 i₁; omega
      have h2 : fk i₂ - 1 < s := by have := hfk2 i₂; have := hfk1 i₂; omega
      have hmul_eq : i₁.val * s + (fk i₁ - 1) = i₂.val * s + (fk i₂ - 1) := by omega
      have hdiv1 : (i₁.val * s + (fk i₁ - 1)) / s = i₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
      have hdiv2 : (i₂.val * s + (fk i₂ - 1)) / s = i₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
      exact Fin.ext (by rw [← hdiv1, hmul_eq, hdiv2])
    have hsub : Finset.univ.image f ⊆ plySetAt (twoTreeGraph m h) Γ α (Γ apex) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact mem_plySetAt_iff.mpr (hfk_mem i)
    have hcard : m ≤ plyNumber (twoTreeGraph m h) Γ α := by
      calc
        m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (plySetAt (twoTreeGraph m h) Γ α (Γ apex)).card := Finset.card_le_card hsub
        _ = plyAt (twoTreeGraph m h) Γ α (Γ apex) := (plyAt_eq_card _ _ _ _).symm
        _ ≤ plyNumber (twoTreeGraph m h) Γ α := plyAt_le_plyNumber _ _ _ _
    exact_mod_cast hcard
  · -- Case 2: some binary tree T_i has no vertex whose ply disk contains the apex
    refine (min_le_right _ _).trans ?_
    push Not at hcase
    obtain ⟨i, hi_none⟩ := hcase
    set c : ℝ := 1 + 1 / α
    have hc1 : 1 < c := by
      have : 0 < 1 / α := div_pos one_pos hα
      linarith
    have hcpos : 0 < c := by linarith
    have hs1 : 1 ≤ binTreeSize h := by have := three_le_binTreeSize hh; omega
    let rootV := nodeIdx i 1 le_rfl hs1
    set d₀ := dist (Γ apex) (Γ rootV)
    have hd₀ : 0 < d₀ := dist_pos.mpr fun heq ↦
      nodeIdx_ne_zero i 1 le_rfl hs1 (hinj heq.symm)
    -- Step 1: distance bounds c^(-level) * d₀ ≤ dist (Γ apex) (Γ (i, k)) ≤ c^level * d₀
    have hlevel_bounds : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ binTreeSize h),
        d₀ * c ^ (-(Nat.log 2 k : ℤ)) ≤ dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) ∧
        dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) ≤ d₀ * c ^ (Nat.log 2 k : ℤ) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk1 hk2
        by_cases hk_one : k = 1
        · subst hk_one
          simp [d₀, rootV]
        · have hk_ge2 : 2 ≤ k := by omega
          have hp_lt : k / 2 < k := Nat.div_lt_self (by omega) (by norm_num)
          have hp1 : 1 ≤ k / 2 := by omega
          have hp2 : k / 2 ≤ binTreeSize h := by omega
          obtain ⟨hlo_p, hhi_p⟩ := ih (k / 2) hp_lt hp1 hp2
          have hadj := adj_parent_nodeIdx i hk_ge2 hk2
          have hnot_par : Γ apex ∉ plyDisk (twoTreeGraph m h) Γ α (nodeIdx i (k / 2) hp1 hp2) :=
            hi_none (k / 2) hp1 hp2
          have hnot_ch : Γ apex ∉ plyDisk (twoTreeGraph m h) Γ α (nodeIdx i k hk1 hk2) :=
            hi_none k hk1 hk2
          have hup : dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) ≤
              c * dist (Γ apex) (Γ (nodeIdx i (k / 2) hp1 hp2)) := by
            by_contra hgt
            push Not at hgt
            exact hnot_par (mem_plyDisk_of_dist_gt Γ hα hadj.symm hgt)
          have hdown : dist (Γ apex) (Γ (nodeIdx i (k / 2) hp1 hp2)) ≤
              c * dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) := by
            by_contra hgt
            push Not at hgt
            exact hnot_ch (mem_plyDisk_of_dist_gt Γ hα hadj hgt)
          have hlog : Nat.log 2 k = Nat.log 2 (k / 2) + 1 := by
            rw [Nat.log_of_one_lt_of_le (by norm_num) hk_ge2]
          have hlog_int : (Nat.log 2 k : ℤ) = (Nat.log 2 (k / 2) : ℤ) + 1 := by
            exact_mod_cast hlog
          constructor
          · rw [hlog_int, neg_add, zpow_add₀ hcpos.ne', zpow_neg_one]
            have h1 : d₀ * c ^ (-(Nat.log 2 (k / 2) : ℤ)) ≤
                c * dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) := hlo_p.trans hdown
            calc
              d₀ * (c ^ (-(Nat.log 2 (k / 2) : ℤ)) * c⁻¹)
                  = (d₀ * c ^ (-(Nat.log 2 (k / 2) : ℤ))) * c⁻¹ := by ring
              _ ≤ (c * dist (Γ apex) (Γ (nodeIdx i k hk1 hk2))) * c⁻¹ :=
                  mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hcpos.le)
              _ = dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) := by
                  field_simp [hcpos.ne']
          · rw [hlog_int, zpow_add₀ hcpos.ne', zpow_one]
            calc
              dist (Γ apex) (Γ (nodeIdx i k hk1 hk2))
                  ≤ c * (d₀ * c ^ (Nat.log 2 (k / 2) : ℤ)) :=
                    hup.trans (mul_le_mul_of_nonneg_left hhi_p hcpos.le)
              _ = d₀ * (c ^ (Nat.log 2 (k / 2) : ℤ) * c) := by ring
    -- Step 2: every node in T_i lies in one of the 2h annuli [d₀ c^l, d₀ c^(l+1)], -h ≤ l ≤ h-1
    let verts : Finset (Fin (twoTreeOrder m h)) :=
      (Finset.Icc 1 (binTreeSize h)).attach.image fun x ↦
        nodeIdx i x.1 (Finset.mem_Icc.mp x.2).1 (Finset.mem_Icc.mp x.2).2
    have hverts_card : verts.card = binTreeSize h := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hval := congrArg Fin.val hab
        simp only [nodeIdx] at hval
        have ha := (Finset.mem_Icc.mp a.2).1
        have hb := (Finset.mem_Icc.mp b.2).1
        exact Subtype.ext (by omega)
    have hverts_in : ∀ w ∈ verts,
        (twoTreeGraph m h).Adj apex w ∧
        ∃ t : Fin (2 * h),
          d₀ * c ^ ((t.val : ℤ) - h) ≤ dist (Γ apex) (Γ w) ∧
          dist (Γ apex) (Γ w) ≤ d₀ * c ^ ((t.val : ℤ) - h + 1) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨k, hk⟩, -, rfl⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ binTreeSize h := (Finset.mem_Icc.mp hk).2
      refine ⟨adj_apex_nodeIdx i k hk1 hk2, ?_⟩
      obtain ⟨hlo, hhi⟩ := hlevel_bounds k hk1 hk2
      have hlog_le : Nat.log 2 k ≤ h := by
        have hklt : k < 2 ^ (h + 1) := by unfold binTreeSize at hk2; omega
        exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hklt)
      have hlo_h : d₀ * c ^ (-(h : ℤ)) ≤ dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) := by
        have hpow : c ^ (-(h : ℤ)) ≤ c ^ (-(Nat.log 2 k : ℤ)) :=
          zpow_le_zpow_right₀ hc1.le (by omega)
        exact (mul_le_mul_of_nonneg_left hpow hd₀.le).trans hlo
      have hhi_h : dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)) ≤ d₀ * c ^ (h : ℤ) := by
        have hpow : c ^ (Nat.log 2 k : ℤ) ≤ c ^ (h : ℤ) :=
          zpow_le_zpow_right₀ hc1.le (by omega)
        exact hhi.trans (mul_le_mul_of_nonneg_left hpow hd₀.le)
      -- Pick the largest t : Fin (2 * h) with d₀ * c ^ (t - h) ≤ dist
      let A := Finset.univ.filter
        (fun t : Fin (2 * h) ↦ d₀ * c ^ ((t.val : ℤ) - h) ≤ dist (Γ apex) (Γ (nodeIdx i k hk1 hk2)))
      have hA_ne : A.Nonempty := by
        refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hlo_h
      obtain ⟨t, ht_mem, ht_max⟩ := A.exists_max_image (fun x : Fin (2 * h) ↦ x.val) hA_ne
      refine ⟨t, (Finset.mem_filter.mp ht_mem).2, ?_⟩
      by_cases htop : t.val + 1 < 2 * h
      · by_contra hgt
        push Not at hgt
        let t' : Fin (2 * h) := ⟨t.val + 1, htop⟩
        have ht'_mem : t' ∈ A := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hexp : ((t'.val : ℤ) - h) = (t.val : ℤ) - h + 1 := by
            simp only [t']; push_cast; ring
          rw [hexp]
          exact hgt.le
        have hle := ht_max t' ht'_mem
        simp only [t'] at hle
        omega
      · have heq : (t.val : ℤ) - h + 1 = (h : ℤ) := by omega
        rw [heq]
        exact hhi_h
    -- Step 3: pigeonhole over the 2h annuli
    let bucket : Fin (2 * h) → Finset (Fin (twoTreeOrder m h)) := fun t ↦
      verts.filter fun w ↦
        d₀ * c ^ ((t.val : ℤ) - h) ≤ dist (Γ apex) (Γ w) ∧
        dist (Γ apex) (Γ w) ≤ d₀ * c ^ ((t.val : ℤ) - h + 1)
    have hcover : verts ⊆ Finset.univ.biUnion bucket := by
      intro w hw
      obtain ⟨_, t, ht⟩ := hverts_in w hw
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨hw, ht⟩⟩
    have hsum_ge : binTreeSize h ≤ ∑ t : Fin (2 * h), (bucket t).card := by
      rw [← hverts_card]
      exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2h_pos : 0 < 2 * h := by omega
    have : Nonempty (Fin (2 * h)) := ⟨⟨0, h2h_pos⟩⟩
    obtain ⟨t₀, -, ht₀_max⟩ :=
      (Finset.univ : Finset (Fin (2 * h))).exists_max_image (fun t ↦ (bucket t).card)
        Finset.univ_nonempty
    have hcard_mul : binTreeSize h ≤ (2 * h) * (bucket t₀).card := by
      calc
        binTreeSize h ≤ ∑ t : Fin (2 * h), (bucket t).card := hsum_ge
        _ ≤ ∑ _t : Fin (2 * h), (bucket t₀).card :=
            Finset.sum_le_sum fun t _ ↦ ht₀_max t (Finset.mem_univ t)
        _ = (2 * h) * (bucket t₀).card := by simp
    have h2pow_le : 2 ^ h ≤ (2 * h) * (bucket t₀).card := by
      have : 2 ^ h ≤ binTreeSize h := by
        unfold binTreeSize
        have hp : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
        rw [pow_succ]
        omega
      exact this.trans hcard_mul
    -- Step 4: apply the Lebesgue volume-ratio lower bound on `bucket t₀`
    set l : ℤ := (t₀.val : ℤ) - h
    set rSmall : ℝ := α * d₀ * c ^ l
    set rBig : ℝ := (α + 1) * d₀ * c ^ (l + 1)
    have hrS : 0 < rSmall := mul_pos (mul_pos hα hd₀) (zpow_pos hcpos l)
    have hrB : 0 < rBig := mul_pos (mul_pos (by linarith) hd₀) (zpow_pos hcpos (l + 1))
    have hvol := plyNumber_ge_card_mul_area_ratio (G := twoTreeGraph m h) Γ (α := α)
      (bucket t₀) (Γ apex) hrS hrB
      (fun w hw ↦ by
        have hw' := Finset.mem_filter.mp hw
        have hadj := (hverts_in w hw'.1).1
        intro q hq
        rw [mem_plyDisk_iff]
        rw [Metric.mem_ball] at hq
        have hrad : rSmall ≤ plyRadius (twoTreeGraph m h) Γ α w := by
          have h1 := mul_dist_le_plyRadius (Γ := Γ) hα.le hadj.symm
          rw [_root_.dist_comm] at h1
          have h2 : α * (d₀ * c ^ l) ≤ α * dist (Γ apex) (Γ w) :=
            mul_le_mul_of_nonneg_left hw'.2.1 hα.le
          have h3 : rSmall = α * (d₀ * c ^ l) := by ring
          linarith
        exact lt_of_lt_of_le hq hrad)
      (fun w hw ↦ by
        have hw' := Finset.mem_filter.mp hw
        intro q hq
        rw [Metric.mem_ball] at hq ⊢
        have htri : dist q (Γ apex) ≤ dist q (Γ w) + dist (Γ w) (Γ apex) := dist_triangle _ _ _
        rw [_root_.dist_comm (Γ w) (Γ apex)] at htri
        have hc_le : c ^ l ≤ c ^ (l + 1) := zpow_le_zpow_right₀ hc1.le (by omega)
        have hrS_le : rSmall ≤ α * d₀ * c ^ (l + 1) := by
          have h1 : α * d₀ * c ^ l ≤ α * d₀ * c ^ (l + 1) :=
            mul_le_mul_of_nonneg_left hc_le (mul_pos hα hd₀).le
          exact h1
        have hsum : α * d₀ * c ^ (l + 1) + d₀ * c ^ (l + 1) = rBig := by ring
        linarith [hw'.2.2])
    have hcard_real : (2 : ℝ) ^ h / (2 * (h : ℝ)) ≤ ((bucket t₀).card : ℝ) := by
      have h2h_r : (0 : ℝ) < 2 * (h : ℝ) := by positivity
      rw [div_le_iff₀ h2h_r]
      have hcast : ((2 ^ h : ℕ) : ℝ) ≤ ((2 * h * (bucket t₀).card : ℕ) : ℝ) := by
        exact_mod_cast h2pow_le
      push_cast at hcast
      linarith
    have hratio_eq : rSmall ^ 2 / rBig ^ 2 = α ^ 2 / ((α + 1) ^ 2 * c ^ 2) := by
      have hcp : c ^ (l + 1) = c ^ l * c := zpow_add_one₀ hcpos.ne' l
      have hcl_ne : c ^ l ≠ 0 := (zpow_pos hcpos l).ne'
      have hd₀_ne : d₀ ≠ 0 := hd₀.ne'
      have hα1_ne : α + 1 ≠ 0 := by linarith
      dsimp only [rSmall, rBig]
      rw [hcp]
      field_simp [hcl_ne, hd₀_ne, hα1_ne, hcpos.ne']
    have hdiv := div_le_div_of_nonneg_right hvol (sq_nonneg rBig)
    have hrB2_ne : rBig ^ 2 ≠ 0 := (pow_pos hrB 2).ne'
    have hrhs_eq : (plyNumber (twoTreeGraph m h) Γ α : ℝ) * rBig ^ 2 / rBig ^ 2 =
        (plyNumber (twoTreeGraph m h) Γ α : ℝ) := by
      field_simp [hrB2_ne]
    rw [hrhs_eq, mul_div_assoc, hratio_eq] at hdiv
    have hconst_nn : 0 ≤ α ^ 2 / ((α + 1) ^ 2 * c ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_right hcard_real hconst_nn).trans hdiv

end VolumeAndAnnulusLowerBound

section AsymptoticTwoTreeFamily

/-- Height parameter `h(n) = ⌊log₂ ⌊√(n · ⌊log₂ n⌋)⌋⌋` for the `O(n)`-vertex `2`-tree family. -/
def twoTreeH (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.sqrt (n * Nat.log 2 n))

/-- Copy-count parameter `m(n) = ⌊√(n / ⌊log₂ n⌋)⌋ + 1` for the `O(n)`-vertex `2`-tree family. -/
def twoTreeM (n : ℕ) : ℕ :=
  Nat.sqrt (n / Nat.log 2 n) + 1

/-- The `O(n)`-vertex `2`-tree family realizing the `Ω(√(n / log n))` ply lower bound
(`main.tex:342-348`). -/
abbrev twoTreeFamily (n : ℕ) : SimpleGraph (Fin (twoTreeOrder (twoTreeM n) (twoTreeH n))) :=
  twoTreeGraph (twoTreeM n) (twoTreeH n)

private lemma one_le_twoTreeH {n : ℕ} (hn : 4 ≤ n) : 1 ≤ twoTreeH n := by
  unfold twoTreeH
  have hL : 2 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hprod : 4 ≤ n * Nat.log 2 n := by nlinarith
  have hsq : 2 ≤ Nat.sqrt (n * Nat.log 2 n) := by
    rw [Nat.le_sqrt]
    omega
  exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)

private lemma one_le_twoTreeM (n : ℕ) : 1 ≤ twoTreeM n := by
  unfold twoTreeM
  omega

/-- Every graph in `twoTreeFamily n` (`n ≥ 4`) is a `2`-tree (`SimpleGraph.IsTwoTree`). -/
theorem twoTreeFamily_isTwoTree {n : ℕ} (hn : 4 ≤ n) : (twoTreeFamily n).IsTwoTree :=
  twoTreeGraph_isTwoTree (one_le_twoTreeM n) (one_le_twoTreeH hn)

/-- Vertex count of `twoTreeFamily n` is `O(n)` (specifically at most `5 * n` for `n ≥ 4`). -/
theorem twoTreeFamily_card_le {n : ℕ} (hn : 4 ≤ n) :
    twoTreeOrder (twoTreeM n) (twoTreeH n) ≤ 5 * n := by
  set L := Nat.log 2 n
  have hL2 : 2 ≤ L := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hL_le : L ≤ n := Nat.log_le_self 2 n
  have hq1 : 1 ≤ n / L := Nat.div_pos hL_le (by omega)
  have h2h : 2 ^ twoTreeH n ≤ Nat.sqrt (n * L) := by
    unfold twoTreeH
    change 2 ^ Nat.log 2 (Nat.sqrt (n * L)) ≤ Nat.sqrt (n * L)
    exact Nat.pow_log_le_self 2 (by
      have hprod : 4 ≤ n * L := by nlinarith
      have : 2 ≤ Nat.sqrt (n * L) := Nat.le_sqrt.mpr (by omega)
      omega)
  have hm_le : twoTreeM n ≤ 2 * Nat.sqrt (n / L) := by
    unfold twoTreeM
    change Nat.sqrt (n / L) + 1 ≤ 2 * Nat.sqrt (n / L)
    have h1 : 1 ≤ Nat.sqrt (n / L) := Nat.le_sqrt.mpr (by omega)
    omega
  have hsq_prod : Nat.sqrt (n / L) * Nat.sqrt (n * L) ≤ n := by
    have h1 : (Nat.sqrt (n / L) * Nat.sqrt (n * L)) ^ 2 ≤ n ^ 2 := by
      calc
        (Nat.sqrt (n / L) * Nat.sqrt (n * L)) ^ 2
            = (Nat.sqrt (n / L) * Nat.sqrt (n / L)) * (Nat.sqrt (n * L) * Nat.sqrt (n * L)) := by
              ring
        _ ≤ (n / L) * (n * L) := Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)
        _ = ((n / L) * L) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n (Nat.div_mul_le_self n L)
        _ = n ^ 2 := (sq n).symm
    by_contra hlt
    push Not at hlt
    nlinarith
  unfold twoTreeOrder binTreeSize
  have h2hp : 2 ^ (twoTreeH n + 1) - 1 ≤ 2 * Nat.sqrt (n * L) := by
    rw [pow_succ]
    omega
  calc
    1 + twoTreeM n * (2 ^ (twoTreeH n + 1) - 1)
        ≤ 1 + (2 * Nat.sqrt (n / L)) * (2 * Nat.sqrt (n * L)) :=
          Nat.add_le_add_left (Nat.mul_le_mul hm_le h2hp) 1
    _ = 1 + 4 * (Nat.sqrt (n / L) * Nat.sqrt (n * L)) := by ring
    _ ≤ 1 + 4 * n := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hsq_prod) 1
    _ ≤ 5 * n := by omega

/-- **Theorem (`main.tex:346-348`)**: For every fixed `α > 0`, there exists a constant `C > 0`
such that for all `n ≥ 4`, `twoTreeFamily n` is a `2`-tree on at most `5 * n` vertices (`O(n)`)
for which every injective straight-line drawing `Γ` has `α`-ply number at least
`C * √(n / log n)`. -/
theorem exists_twoTree_plyNumber_lowerBound {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (n : ℕ) (_hn : 4 ≤ n),
      (twoTreeFamily n).IsTwoTree ∧
      Fintype.card (Fin (twoTreeOrder (twoTreeM n) (twoTreeH n))) ≤ 5 * n ∧
      ∀ (Γ : Fin (twoTreeOrder (twoTreeM n) (twoTreeH n)) → EuclideanSpace ℝ (Fin 2)),
        Function.Injective Γ →
        C * Real.sqrt ((n : ℝ) / Real.log n) ≤ (plyNumber (twoTreeFamily n) Γ α : ℝ) := by
  let c : ℝ := 1 + 1 / α
  let κ : ℝ := α ^ 2 / ((α + 1) ^ 2 * c ^ 2)
  have hκ : 0 < κ := by
    have hc : 0 < c := by positivity
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := min 1 (κ / (4 * Real.sqrt 2)) * Real.sqrt (Real.log 2)
  have hC : 0 < C := by
    have hmin : 0 < min 1 (κ / (4 * Real.sqrt 2)) := lt_min one_pos (by positivity)
    exact mul_pos hmin (Real.sqrt_pos.mpr hlog2)
  refine ⟨C, hC, fun n hn ↦ ⟨twoTreeFamily_isTwoTree hn, ?_, fun Γ hinj ↦ ?_⟩⟩
  · simpa using twoTreeFamily_card_le hn
  · set L := Nat.log 2 n
    have hL2 : 2 ≤ L := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
    have hL_pos : (0 : ℝ) < L := by positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlogb_pos : 0 < Real.logb 2 n :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    -- Relate L = ⌊log₂ n⌋ to log₂ n = log n / log 2
    have hL_le_logb : (L : ℝ) ≤ Real.logb 2 n := by
      have hpow : ((2 ^ L : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_natCast]
      exact hpow
    have hlogb_lt_L1 : Real.logb 2 n < (L : ℝ) + 1 := by
      have hlt : (n : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
      rw [Nat.cast_pow, Nat.cast_ofNat] at hlt
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn_pos]
      have hcast : (L : ℝ) + 1 = ((L + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
      exact hlt
    have hlogb_le_2L : Real.logb 2 n ≤ 2 * (L : ℝ) := by
      have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      linarith
    -- Relate √(n / log₂ n) and √(n / log n)
    have hsqrt_rel : Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) / Real.log n) =
        Real.sqrt ((n : ℝ) / Real.logb 2 n) := by
      rw [← Real.sqrt_mul hlog2.le, Real.logb]
      congr 1
      field_simp [hlog2.ne', hlog_pos.ne']
    -- Bound 1: twoTreeM n ≥ √(n / log₂ n)
    have hm_ge : Real.sqrt ((n : ℝ) / Real.logb 2 n) ≤ (twoTreeM n : ℝ) := by
      have hsq_gt : (n : ℝ) / (L : ℝ) < ((twoTreeM n : ℝ)) ^ 2 := by
        have hlt_nat : n / L < (Nat.sqrt (n / L) + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt (n / L)
        have hge_nat : n / L + 1 ≤ (twoTreeM n) ^ 2 := hlt_nat
        have hdiv_lt : (n : ℝ) / (L : ℝ) < (n / L : ℕ) + 1 := by
          rw [div_lt_iff₀ hL_pos]
          have hmod : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
          have hrem : n % L < L := Nat.mod_lt n (by omega)
          have hcast : (n : ℝ) = (L : ℝ) * (n / L : ℕ) + (n % L : ℕ) := by exact_mod_cast hmod
          have hrem_r : ((n % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast hrem
          linarith
        have hcast : ((n / L : ℕ) : ℝ) + 1 ≤ (twoTreeM n : ℝ) ^ 2 := by exact_mod_cast hge_nat
        linarith
      have hdiv_le : (n : ℝ) / Real.logb 2 n ≤ (n : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le hL_pos hL_le_logb
      have hsq_le : (n : ℝ) / Real.logb 2 n ≤ (twoTreeM n : ℝ) ^ 2 := hdiv_le.trans hsq_gt.le
      calc
        Real.sqrt ((n : ℝ) / Real.logb 2 n)
            ≤ Real.sqrt ((twoTreeM n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = (twoTreeM n : ℝ) := Real.sqrt_sq (by positivity)
    -- Bound 2: 2^(twoTreeH n) / (2 * twoTreeH n) ≥ (1 / (4 √2)) * √(n / log₂ n)
    have hh_ge : (1 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n) ≤
        (2 : ℝ) ^ twoTreeH n / (2 * (twoTreeH n : ℝ)) := by
      have hh1 : 1 ≤ twoTreeH n := one_le_twoTreeH hn
      have hh_pos : (0 : ℝ) < twoTreeH n := by positivity
      -- Upper bound on twoTreeH n: twoTreeH n ≤ log₂ n
      have hh_le_logb : (twoTreeH n : ℝ) ≤ Real.logb 2 n := by
        have hL_le_n : L ≤ n := Nat.log_le_self 2 n
        have hsq_le_n : Nat.sqrt (n * L) ≤ n := by
          have h1 : Nat.sqrt (n * L) * Nat.sqrt (n * L) ≤ n * n :=
            (Nat.sqrt_le (n * L)).trans (Nat.mul_le_mul_left n hL_le_n)
          by_contra hgt
          push Not at hgt
          nlinarith
        have hpow_le : 2 ^ twoTreeH n ≤ n := by
          unfold twoTreeH
          change 2 ^ Nat.log 2 (Nat.sqrt (n * L)) ≤ n
          exact (Nat.pow_log_le_self 2 (by
            have : 4 ≤ n * L := by nlinarith
            have : 2 ≤ Nat.sqrt (n * L) := Nat.le_sqrt.mpr (by omega)
            omega)).trans hsq_le_n
        rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_natCast]
        exact_mod_cast hpow_le
      -- Lower bound on 2^(twoTreeH n): (1 / 2) * √(n * L) ≤ 2^(twoTreeH n)
      have h2h_ge : Real.sqrt ((n : ℝ) * (L : ℝ)) / 2 ≤ (2 : ℝ) ^ twoTreeH n := by
        have hlt1 : Nat.sqrt (n * L) < 2 ^ (twoTreeH n + 1) := by
          unfold twoTreeH
          exact Nat.lt_pow_succ_log_self (by norm_num) _
        have hge1 : Nat.sqrt (n * L) + 1 ≤ 2 ^ (twoTreeH n + 1) := hlt1
        have hsq_lt : n * L < (2 ^ (twoTreeH n + 1)) ^ 2 := by
          have h1 : n * L < (Nat.sqrt (n * L) + 1) ^ 2 := by
            simpa [sq] using Nat.lt_succ_sqrt (n * L)
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hge1 2)
        have hcast : (n : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ (twoTreeH n + 1)) ^ 2 := by
          exact_mod_cast hsq_lt.le
        have hrt : Real.sqrt ((n : ℝ) * (L : ℝ)) ≤ (2 : ℝ) ^ (twoTreeH n + 1) := by
          calc
            Real.sqrt ((n : ℝ) * (L : ℝ))
                ≤ Real.sqrt (((2 : ℝ) ^ (twoTreeH n + 1)) ^ 2) := Real.sqrt_le_sqrt hcast
            _ = (2 : ℝ) ^ (twoTreeH n + 1) := Real.sqrt_sq (by positivity)
        rw [pow_succ] at hrt
        linarith
      -- Lower bound on L / log₂ n: 1 / 2 ≤ L / log₂ n
      have hL_ratio : (1 / Real.sqrt 2) * Real.sqrt ((n : ℝ) / Real.logb 2 n) ≤
          Real.sqrt ((n : ℝ) * (L : ℝ)) / Real.logb 2 n := by
        have h1 : (n : ℝ) / Real.logb 2 n / 2 ≤
            (n : ℝ) * (L : ℝ) / (Real.logb 2 n) ^ 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hlogb_le_2L (mul_pos hn_pos hlogb_pos).le
          linarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_div (div_nonneg hn_pos.le hlogb_pos.le),
          Real.sqrt_div (mul_nonneg hn_pos.le hL_pos.le),
          Real.sqrt_sq hlogb_pos.le] at h2
        rw [one_div_mul_eq_div]
        exact h2
      calc
        (1 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n)
            = (1 / 4) * ((1 / Real.sqrt 2) * Real.sqrt ((n : ℝ) / Real.logb 2 n)) := by ring
        _ ≤ (1 / 4) * (Real.sqrt ((n : ℝ) * (L : ℝ)) / Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hL_ratio (by norm_num)
        _ = (Real.sqrt ((n : ℝ) * (L : ℝ)) / 2) / (2 * Real.logb 2 n) := by ring
        _ ≤ (2 : ℝ) ^ twoTreeH n / (2 * (twoTreeH n : ℝ)) := by
            have hnum := div_le_div_of_nonneg_right h2h_ge
              (by positivity : (0 : ℝ) ≤ 2 * Real.logb 2 n)
            have hden := div_le_div_of_nonneg_left
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ twoTreeH n)
              (by positivity : (0 : ℝ) < 2 * (twoTreeH n : ℝ))
              (by linarith : 2 * (twoTreeH n : ℝ) ≤ 2 * Real.logb 2 n)
            exact hnum.trans hden
    -- Combine with `twoTreeGraph_plyNumber_lowerBound`
    have hlb := twoTreeGraph_plyNumber_lowerBound (m := twoTreeM n) (one_le_twoTreeH hn) hα hinj
    have hC_le : C * Real.sqrt ((n : ℝ) / Real.log n) ≤
        min (twoTreeM n : ℝ) (((2 : ℝ) ^ twoTreeH n / (2 * (twoTreeH n : ℝ))) * κ) := by
      have hrew : C * Real.sqrt ((n : ℝ) / Real.log n) =
          min 1 (κ / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n) := by
        dsimp only [C]
        rw [mul_assoc, hsqrt_rel]
      rw [hrew]
      refine le_min ?_ ?_
      · calc
          min 1 (κ / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n)
              ≤ 1 * Real.sqrt ((n : ℝ) / Real.logb 2 n) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
          _ = Real.sqrt ((n : ℝ) / Real.logb 2 n) := one_mul _
          _ ≤ (twoTreeM n : ℝ) := hm_ge
      · calc
          min 1 (κ / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n)
              ≤ (κ / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
          _ = ((1 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / Real.logb 2 n)) * κ := by ring
          _ ≤ ((2 : ℝ) ^ twoTreeH n / (2 * (twoTreeH n : ℝ))) * κ :=
                mul_le_mul_of_nonneg_right hh_ge hκ.le
    exact hC_le.trans hlb

end AsymptoticTwoTreeFamily

end Papers.arxiv_1808_03139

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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1808_03139.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Tight 1-Ply Drawing for Trees of Maximum Degree 4

This module formalizes the Section 2 remark (`main.tex:168-172`, Figures `fig:wedge-manhattan`
and `one-ply-example`) of Goodrich and Johnson, *Low Ply Drawings of Trees and 2-Trees*
(`arXiv:1808.03139`):

- Every finite tree `T` with maximum degree at most `4` admits an injective planar straight-line
  drawing with `f = 1 / 2` and `α = 1 / 3` having `(1 / 3)`-ply number at most `1`
  (`exists_onePly_drawing_degFour`), proved via the Manhattan (`ℓ₁`) wedge confinement argument.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph

variable {V : Type*} [Fintype V]

private def orthoUnit (k : ℕ) : ℂ :=
  match k % 4 with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

private def IsOrthoDir (d : ℂ) : Prop :=
  d = 1 ∨ d = Complex.I ∨ d = -1 ∨ d = -Complex.I

private lemma isOrthoDir_orthoUnit (k : ℕ) : IsOrthoDir (orthoUnit k) := by
  unfold orthoUnit IsOrthoDir
  have h := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases (k % 4) <;> simp

private lemma isOrthoDir_mul {d₁ d₂ : ℂ} (h₁ : IsOrthoDir d₁) (h₂ : IsOrthoDir d₂) :
    IsOrthoDir (d₁ * d₂) := by
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
    simp [IsOrthoDir]

private lemma isOrthoDir_conj {d : ℂ} (h : IsOrthoDir d) : IsOrthoDir (star d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsOrthoDir]

private lemma isOrthoDir_neg {d : ℂ} (h : IsOrthoDir d) : IsOrthoDir (-d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsOrthoDir]

private lemma norm_of_isOrthoDir {d : ℂ} (h : IsOrthoDir d) : ‖d‖ = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma l1_of_isOrthoDir {d : ℂ} (h : IsOrthoDir d) : |d.re| + |d.im| = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma l1_mul_of_isOrthoDir {d : ℂ} (hd : IsOrthoDir d) (z : ℂ) :
    |(d * z).re| + |(d * z).im| = |z.re| + |z.im| := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [abs_neg, add_comm]

private lemma conj_mul_self_of_isOrthoDir {d : ℂ} (hd : IsOrthoDir d) :
    star d * d = 1 := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp

private lemma not_two_ortho_quadrants {d₁ d₂ z : ℂ} (h₁ : IsOrthoDir d₁) (h₂ : IsOrthoDir d₂)
    (hne : d₁ ≠ d₂) (hq₁ : |(star d₁ * z).im| < (star d₁ * z).re)
    (hq₂ : |(star d₂ * z).im| < (star d₂ * z).re) : False := by
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
  all_goals try exact hne rfl
  all_goals
    simp only [star_one, one_mul, Complex.star_def, Complex.conj_I, star_neg, neg_mul,
      Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im, abs_neg] at hq₁ hq₂
    linarith [le_abs_self z.re, neg_le_abs z.re, le_abs_self z.im, neg_le_abs z.im]

private lemma l1_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm, Complex.normSq_apply]
    have h1 : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    have h2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|z.re| - |z.im|)]
  have hnn : 0 ≤ Real.sqrt 2 * ‖z‖ := by positivity
  nlinarith [sq_nonneg (|z.re| + |z.im| - Real.sqrt 2 * ‖z‖)]

private lemma orthoUnit_inj {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (heq : orthoUnit a = orthoUnit b) : a = b := by
  unfold orthoUnit at heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  interval_cases a <;> interval_cases b <;>
    simp_all [Complex.ext_iff] <;> norm_num at heq

private noncomputable def orthoChildren {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ hT.IsChild r u v)

private lemma mem_orthoChildren_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    v ∈ orthoChildren hT r u ↔ hT.IsChild r u v := by
  classical
  simp [orthoChildren]

private lemma card_orthoChildren_le {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {r u : V} (hΔ : T.maxDegree ≤ 4) :
    (orthoChildren hT r u).card ≤ 4 := by
  have hsub : orthoChildren hT r u ⊆ T.neighborFinset u := fun x hx ↦
    (mem_neighborFinset T u x).mpr ((mem_orthoChildren_iff hT).mp hx).adj
  exact (Finset.card_le_card hsub).trans
    ((card_neighborFinset_eq_degree (G := T) (v := u)).le.trans
      ((T.degree_le_maxDegree u).trans hΔ))

private lemma card_orthoChildren_nonroot_le {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {r u : V} (hu : u ≠ r) (hΔ : T.maxDegree ≤ 4) :
    (orthoChildren hT r u).card ≤ 3 := by
  classical
  have hpar_adj : T.Adj u (hT.treeParent r u) := (hT.isChild_treeParent hu).adj.symm
  have hpar_mem : hT.treeParent r u ∈ T.neighborFinset u := (mem_neighborFinset T u _).mpr hpar_adj
  have hsub : orthoChildren hT r u ⊆ (T.neighborFinset u).erase (hT.treeParent r u) := by
    intro x hx
    have hxc : hT.IsChild r u x := (mem_orthoChildren_iff hT).mp hx
    refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset T u x).mpr hxc.adj⟩
    intro heq
    have hlen1 := hxc.vertexLength_eq
    have hlen2 := hT.vertexLength_treeParent_add_one hu
    rw [heq] at hlen1
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpar_mem, card_neighborFinset_eq_degree] at hle
  have hdeg : T.degree u ≤ 4 := (T.degree_le_maxDegree u).trans hΔ
  omega

private noncomputable def orthoSlot {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : ℕ := by
  classical
  exact if hv : hT.IsChild r u v then
    if u = r then ((orthoChildren hT r u).equivFin ⟨v, (mem_orthoChildren_iff hT).mpr hv⟩).val
    else ((orthoChildren hT r u).equivFin ⟨v, (mem_orthoChildren_iff hT).mpr hv⟩).val + 1
  else 0

private lemma orthoSlot_lt_four {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {r u v : V} (hv : hT.IsChild r u v) (hΔ : T.maxDegree ≤ 4) :
    orthoSlot hT r u v < 4 := by
  classical
  unfold orthoSlot
  split_ifs with hur
  · have hlt := ((orthoChildren hT r u).equivFin ⟨v, (mem_orthoChildren_iff hT).mpr hv⟩).isLt
    have hc := card_orthoChildren_le hT (r := r) (u := u) hΔ
    omega
  · have hlt := ((orthoChildren hT r u).equivFin ⟨v, (mem_orthoChildren_iff hT).mpr hv⟩).isLt
    have hc := card_orthoChildren_nonroot_le hT hur hΔ
    omega

private lemma orthoSlot_pos_of_ne_root {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (hu : u ≠ r) (hv : hT.IsChild r u v) :
    1 ≤ orthoSlot hT r u v := by
  classical
  unfold orthoSlot
  split_ifs
  omega

private lemma orthoSlot_inj {T : SimpleGraph V} (hT : T.IsTree) {r u v₁ v₂ : V}
    (h₁ : hT.IsChild r u v₁) (h₂ : hT.IsChild r u v₂)
    (heq : orthoSlot hT r u v₁ = orthoSlot hT r u v₂) : v₁ = v₂ := by
  classical
  unfold orthoSlot at heq
  split_ifs at heq
  · exact congrArg Subtype.val ((orthoChildren hT r u).equivFin.injective (Fin.ext heq))
  · have hval : ((orthoChildren hT r u).equivFin ⟨v₁, (mem_orthoChildren_iff hT).mpr h₁⟩).val =
        ((orthoChildren hT r u).equivFin ⟨v₂, (mem_orthoChildren_iff hT).mpr h₂⟩).val := by
      omega
    exact congrArg Subtype.val ((orthoChildren hT r u).equivFin.injective (Fin.ext hval))

/-- Orthogonal `(f = 1 / 2)` fractal layout `(pos v, dir v)` for a rooted finite tree `(T, r)` of
maximum degree at most `4`. -/
noncomputable def orthoLayout {T : SimpleGraph V} (hT : T.IsTree) (r : V) : V → ℂ × ℂ :=
  WellFounded.fix (measure (T.vertexLength r)).wf fun v rec ↦ by
    classical
    by_cases hv : v = r
    · exact (0, 1)
    · have hlt : T.vertexLength r (hT.treeParent r v) < T.vertexLength r v := by
        have := hT.vertexLength_treeParent_add_one hv
        omega
      let p := hT.treeParent r v
      let pd := rec p hlt
      let baseDir : ℂ := if p = r then 1 else -pd.2
      let dirV : ℂ := baseDir * orthoUnit (orthoSlot hT r p v)
      let posV : ℂ := pd.1 + (((1 / 2 : ℝ) ^ T.vertexLength r p : ℝ) : ℂ) * dirV
      exact (posV, dirV)

/-- Planar straight-line drawing corresponding to `orthoLayout`. -/
noncomputable def orthoDrawing {T : SimpleGraph V} (hT : T.IsTree) (r : V) (v : V) :
    EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (orthoLayout hT r v).1

private lemma orthoLayout_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    orthoLayout hT r r = (0, 1) := by
  classical
  rw [orthoLayout, WellFounded.fix_eq]
  simp

private lemma orthoLayout_child_root {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hc : hT.IsChild r r v) :
    orthoLayout hT r v =
      ((orthoLayout hT r r).1 +
          (((1 / 2 : ℝ) ^ T.vertexLength r r : ℝ) : ℂ) * orthoUnit (orthoSlot hT r r v),
        orthoUnit (orthoSlot hT r r v)) := by
  classical
  have hne : v ≠ r := hc.ne_root
  have hpar : hT.treeParent r v = r := hT.isAncestor_treeParent_of_isChild hc
  conv_lhs => rw [orthoLayout, WellFounded.fix_eq]
  split_ifs with h1
  · exact (hne h1).elim
  · dsimp only
    change ((orthoLayout hT r (hT.treeParent r v)).1 +
      (((1 / 2 : ℝ) ^ T.vertexLength r (hT.treeParent r v) : ℝ) : ℂ) *
        ((if hT.treeParent r v = r then 1 else -(orthoLayout hT r (hT.treeParent r v)).2) *
          orthoUnit (orthoSlot hT r (hT.treeParent r v) v)),
      (if hT.treeParent r v = r then 1 else -(orthoLayout hT r (hT.treeParent r v)).2) *
        orthoUnit (orthoSlot hT r (hT.treeParent r v) v)) = _
    simp only [hpar, ↓reduceIte, one_mul]

private lemma orthoLayout_child_nonroot {T : SimpleGraph V} (hT : T.IsTree) {r p v : V}
    (hp : p ≠ r) (hc : hT.IsChild r p v) :
    let dirV : ℂ := -(orthoLayout hT r p).2 * orthoUnit (orthoSlot hT r p v)
    orthoLayout hT r v =
      ((orthoLayout hT r p).1 + (((1 / 2 : ℝ) ^ T.vertexLength r p : ℝ) : ℂ) * dirV, dirV) := by
  classical
  dsimp only
  have hne : v ≠ r := hc.ne_root
  have hpar : hT.treeParent r v = p := hT.isAncestor_treeParent_of_isChild hc
  conv_lhs => rw [orthoLayout, WellFounded.fix_eq]
  split_ifs with h1
  · exact (hne h1).elim
  · dsimp only
    change ((orthoLayout hT r (hT.treeParent r v)).1 +
      (((1 / 2 : ℝ) ^ T.vertexLength r (hT.treeParent r v) : ℝ) : ℂ) *
        ((if hT.treeParent r v = r then 1 else -(orthoLayout hT r (hT.treeParent r v)).2) *
          orthoUnit (orthoSlot hT r (hT.treeParent r v) v)),
      (if hT.treeParent r v = r then 1 else -(orthoLayout hT r (hT.treeParent r v)).2) *
        orthoUnit (orthoSlot hT r (hT.treeParent r v) v)) = _
    simp only [hpar, hp, ↓reduceIte]

private lemma orthoLayout_child_pos {T : SimpleGraph V} (hT : T.IsTree) {r p v : V}
    (hc : hT.IsChild r p v) :
    (orthoLayout hT r v).1 =
      (orthoLayout hT r p).1 +
        (((1 / 2 : ℝ) ^ T.vertexLength r p : ℝ) : ℂ) * (orthoLayout hT r v).2 := by
  by_cases hp : p = r
  · subst hp
    rw [orthoLayout_child_root hT hc]
  · rw [orthoLayout_child_nonroot hT hp hc]

private lemma isOrthoDir_snd {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    IsOrthoDir (orthoLayout hT r v).2 := by
  induction hn : T.vertexLength r v generalizing v with
  | zero =>
    have hvr : v = r := (hT.vertexLength_eq_zero_iff).mp hn
    subst hvr
    rw [orthoLayout_root]
    exact Or.inl rfl
  | succ n ih =>
    have hne : v ≠ r := by rintro rfl; simp [vertexLength_self] at hn
    have hc := hT.isChild_treeParent hne
    have hplen : T.vertexLength r (hT.treeParent r v) = n := by
      have := hT.vertexLength_treeParent_add_one hne; omega
    have ihp := ih (hT.treeParent r v) hplen
    by_cases hp : hT.treeParent r v = r
    · rw [hp] at hc
      rw [orthoLayout_child_root hT hc]
      exact isOrthoDir_orthoUnit _
    · rw [orthoLayout_child_nonroot hT hp hc]
      exact isOrthoDir_mul (isOrthoDir_neg ihp) (isOrthoDir_orthoUnit _)

private lemma orthoLayout_sibling_dir_ne {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {r a c₁ c₂ : V} (hΔ : T.maxDegree ≤ 4)
    (h₁ : hT.IsChild r a c₁) (h₂ : hT.IsChild r a c₂) (hcne : c₁ ≠ c₂) :
    (orthoLayout hT r c₁).2 ≠ (orthoLayout hT r c₂).2 := by
  intro heqd
  by_cases har : a = r
  · subst har
    rw [orthoLayout_child_root hT h₁, orthoLayout_child_root hT h₂] at heqd
    exact hcne (orthoSlot_inj hT h₁ h₂
      (orthoUnit_inj (orthoSlot_lt_four hT h₁ hΔ) (orthoSlot_lt_four hT h₂ hΔ) heqd))
  · rw [orthoLayout_child_nonroot hT har h₁, orthoLayout_child_nonroot hT har h₂] at heqd
    dsimp only at heqd
    have hne0 : -(orthoLayout hT r a).2 ≠ 0 := neg_ne_zero.mpr (by
      intro h0; have := norm_of_isOrthoDir (isOrthoDir_snd hT r a); simp [h0] at this)
    have hu_eq := mul_left_cancel₀ hne0 heqd
    exact hcne (orthoSlot_inj hT h₁ h₂
      (orthoUnit_inj (orthoSlot_lt_four hT h₁ hΔ) (orthoSlot_lt_four hT h₂ hΔ) hu_eq))

private lemma dist_orthoDrawing_eq {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    dist (orthoDrawing hT r u) (orthoDrawing hT r v) =
      ‖(orthoLayout hT r u).1 - (orthoLayout hT r v).1‖ := by
  unfold orthoDrawing
  rw [Complex.orthonormalBasisOneI.repr.isometry.dist_eq, dist_eq_norm]

private lemma dist_orthoDrawing_child {T : SimpleGraph V} (hT : T.IsTree) {r p v : V}
    (hc : hT.IsChild r p v) :
    dist (orthoDrawing hT r p) (orthoDrawing hT r v) = (1 / 2 : ℝ) ^ T.vertexLength r p := by
  rw [dist_orthoDrawing_eq, orthoLayout_child_pos hT hc]
  rw [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_of_isOrthoDir (isOrthoDir_snd hT r v), mul_one]

private lemma plyRadius_orthoDrawing_child_le {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hc : hT.IsChild r u v) :
    plyRadius T (orthoDrawing hT r) (1 / 3) v ≤
      (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ T.vertexLength r u := by
  have hmax : maxIncidentEdgeLength T (orthoDrawing hT r) v ≤
      (1 / 2 : ℝ) ^ T.vertexLength r u := by
    refine maxIncidentEdgeLength_le (by positivity) fun w hw ↦ ?_
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hch | hpar
    · rw [dist_orthoDrawing_child hT hch, hc.vertexLength_eq, pow_succ]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T.vertexLength r u := by positivity
      linarith
    · have hwu : w = u := hpar.unique_parent hc
      subst hwu
      rw [_root_.dist_comm, dist_orthoDrawing_child hT hc]
  exact plyRadius_le_mul (by norm_num) hmax

private lemma plyRadius_orthoDrawing_le {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    plyRadius T (orthoDrawing hT r) (1 / 3) u ≤
      (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ T.vertexLength r u := by
  by_cases hur : u = r
  · rw [hur]
    have hmax : maxIncidentEdgeLength T (orthoDrawing hT r) r ≤ 1 := by
      refine maxIncidentEdgeLength_le (by norm_num) fun w hw ↦ ?_
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hch | hpar
      · rw [dist_orthoDrawing_child hT hch, vertexLength_self, pow_zero]
      · exact (hpar.ne_root rfl).elim
    have hr := plyRadius_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 3) hmax
    rw [vertexLength_self, pow_zero]
    linarith
  · have hpc := hT.isChild_treeParent hur
    have hrad := plyRadius_orthoDrawing_child_le hT hpc
    have hlen := hT.vertexLength_treeParent_add_one hur
    rw [← hlen, pow_succ]
    linarith

/-- Manhattan (`ℓ₁`) bound on subtree displacement below `c`: every descendant `x` at relative
depth `t` below `c` satisfies `|Re(pos x - pos c)| + |Im(pos x - pos c)| ≤ L * (1 - (1/2)^t)`,
where `L = (1/2)^(depth c - 1)` is the edge entering `c`. -/
private lemma l1_subtree_displacement {T : SimpleGraph V} (hT : T.IsTree) {r p c : V}
    (hc : hT.IsChild r p c) :
    ∀ (t : ℕ) (x : V), hT.IsAncestor r c x → T.vertexLength r x = T.vertexLength r c + t →
      |((orthoLayout hT r x).1 - (orthoLayout hT r c).1).re| +
        |((orthoLayout hT r x).1 - (orthoLayout hT r c).1).im| ≤
        (1 / 2 : ℝ) ^ T.vertexLength r p * (1 - (1 / 2 : ℝ) ^ t) := by
  intro t
  induction t with
  | zero =>
    intro x hcx hxlen
    have hxc : x = c := by
      by_contra hne
      have := hT.vertexLength_lt_of_isAncestor_ne hcx (Ne.symm hne)
      omega
    subst hxc
    simp
  | succ t ih =>
    intro x hcx hxlen
    have hxc : x ≠ c := by rintro rfl; omega
    have hxr : x ≠ r := by rintro rfl; exact hc.ne_root ((hT.isAncestor_root_iff).mp hcx)
    set q := hT.treeParent r x
    have hqx : hT.IsChild r q x := hT.isChild_treeParent hxr
    have hcq : hT.IsAncestor r c q := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hcx with rfl | h
      · exact (hxc rfl).elim
      · exact h
    have hqlen : T.vertexLength r q = T.vertexLength r c + t := by
      have h1 := hT.vertexLength_treeParent_add_one hxr
      change T.vertexLength r q + 1 = T.vertexLength r x at h1
      omega
    have ihq := ih q hcq hqlen
    have hstep_eq : (orthoLayout hT r x).1 - (orthoLayout hT r q).1 =
        (((1 / 2 : ℝ) ^ T.vertexLength r q : ℝ) : ℂ) * (orthoLayout hT r x).2 := by
      rw [orthoLayout_child_pos hT hqx]
      ring
    have hstep_l1 : |((orthoLayout hT r x).1 - (orthoLayout hT r q).1).re| +
        |((orthoLayout hT r x).1 - (orthoLayout hT r q).1).im| =
        (1 / 2 : ℝ) ^ T.vertexLength r q := by
      rw [hstep_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, zero_mul, add_zero, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T.vertexLength r q), ← mul_add,
        l1_of_isOrthoDir (isOrthoDir_snd hT r x), mul_one]
    have htri_re : |((orthoLayout hT r x).1 - (orthoLayout hT r c).1).re| ≤
        |((orthoLayout hT r x).1 - (orthoLayout hT r q).1).re| +
          |((orthoLayout hT r q).1 - (orthoLayout hT r c).1).re| := by
      have hsub : ((orthoLayout hT r x).1 - (orthoLayout hT r c).1).re =
          ((orthoLayout hT r x).1 - (orthoLayout hT r q).1).re +
            ((orthoLayout hT r q).1 - (orthoLayout hT r c).1).re := by simp
      rw [hsub]
      exact abs_add_le _ _
    have htri_im : |((orthoLayout hT r x).1 - (orthoLayout hT r c).1).im| ≤
        |((orthoLayout hT r x).1 - (orthoLayout hT r q).1).im| +
          |((orthoLayout hT r q).1 - (orthoLayout hT r c).1).im| := by
      have hsub : ((orthoLayout hT r x).1 - (orthoLayout hT r c).1).im =
          ((orthoLayout hT r x).1 - (orthoLayout hT r q).1).im +
            ((orthoLayout hT r q).1 - (orthoLayout hT r c).1).im := by simp
      rw [hsub]
      exact abs_add_le _ _
    have hqpow : (1 / 2 : ℝ) ^ T.vertexLength r q =
        (1 / 2 : ℝ) ^ T.vertexLength r p * (1 / 2 : ℝ) ^ (t + 1) := by
      rw [hqlen, hc.vertexLength_eq, ← pow_add]
      congr 1
      omega
    rw [hqpow] at hstep_l1
    have hsum_eq : (1 / 2 : ℝ) ^ T.vertexLength r p * (1 - (1 / 2 : ℝ) ^ t) +
        (1 / 2 : ℝ) ^ T.vertexLength r p * (1 / 2 : ℝ) ^ (t + 1) =
        (1 / 2 : ℝ) ^ T.vertexLength r p * (1 - (1 / 2 : ℝ) ^ (t + 1)) := by
      rw [pow_succ]; ring
    linarith

/-- **Section 2 Degree-4 Tight Bound (`main.tex:168-172`)**: Every finite tree `T` with maximum
degree at most `4` admits an injective planar straight-line drawing with `(1 / 3)`-ply number at
most `1` (using geometric edge ratio `f = 1 / 2`). -/
theorem exists_onePly_drawing_degFour {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hΔ : T.maxDegree ≤ 4) :
    ∃ Γ : V → EuclideanSpace ℝ (Fin 2),
      Function.Injective Γ ∧ plyNumber T Γ (1 / 3) ≤ 1 := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨orthoDrawing hT r, ?_, ?_⟩
  · have hdisj_pos : ∀ {u v : V}, u ≠ v → orthoDrawing hT r u ≠ orthoDrawing hT r v := by
      intro u v hne heq
      have hpos_eq : (orthoLayout hT r u).1 = (orthoLayout hT r v).1 :=
        Complex.orthonormalBasisOneI.repr.injective heq
      classical
      let common : Finset V := hT.ancestorFinset r u ∩ hT.ancestorFinset r v
      have hcom_ne : common.Nonempty := ⟨r, Finset.mem_inter.mpr
        ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u),
         (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)⟩⟩
      obtain ⟨a, ha_mem, ha_max⟩ := common.exists_max_image (T.vertexLength r) hcom_ne
      have hau : hT.IsAncestor r a u :=
        (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).1
      have hav : hT.IsAncestor r a v :=
        (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).2
      have hanc_ne : ∀ {x y : V}, hT.IsAncestor r x y → x ≠ y →
          (orthoLayout hT r x).1 ≠ (orthoLayout hT r y).1 := by
        intro x y hxy hne' heq'
        obtain ⟨c, ⟨hxc, hcy⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := y)).mp
            ⟨hxy, Ne.symm hne'⟩
        set t := T.vertexLength r y - T.vertexLength r c
        have ht : T.vertexLength r y = T.vertexLength r c + t := by
          have := hT.vertexLength_le_of_isAncestor hcy; omega
        have hl1 := l1_subtree_displacement hT hxc t y hcy ht
        have hstep_c : (orthoLayout hT r c).1 - (orthoLayout hT r x).1 =
            (((1 / 2 : ℝ) ^ T.vertexLength r x : ℝ) : ℂ) * (orthoLayout hT r c).2 := by
          rw [orthoLayout_child_pos hT hxc]; ring
        have hstep_l1 : |((orthoLayout hT r c).1 - (orthoLayout hT r x).1).re| +
            |((orthoLayout hT r c).1 - (orthoLayout hT r x).1).im| =
            (1 / 2 : ℝ) ^ T.vertexLength r x := by
          rw [hstep_c, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, zero_mul, add_zero, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T.vertexLength r x), ← mul_add,
            l1_of_isOrthoDir (isOrthoDir_snd hT r c), mul_one]
        rw [heq'] at hstep_l1
        have hneg : |((orthoLayout hT r c).1 - (orthoLayout hT r y).1).re| +
            |((orthoLayout hT r c).1 - (orthoLayout hT r y).1).im| =
            |((orthoLayout hT r y).1 - (orthoLayout hT r c).1).re| +
              |((orthoLayout hT r y).1 - (orthoLayout hT r c).1).im| := by
          rw [← neg_sub (orthoLayout hT r y).1, Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]
        rw [hneg] at hstep_l1
        have hpos_L : (0 : ℝ) < (1 / 2 : ℝ) ^ T.vertexLength r x := by positivity
        have hpos_t : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
        nlinarith
      by_cases hua : u = a
      · subst hua; exact hanc_ne hav hne hpos_eq
      · by_cases hva : v = a
        · subst hva; exact hanc_ne hau (Ne.symm hne) hpos_eq.symm
        · obtain ⟨c₁, ⟨hac₁, hc₁u⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := u)).mp ⟨hau, hua⟩
          obtain ⟨c₂, ⟨hac₂, hc₂v⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := v)).mp ⟨hav, hva⟩
          have hcne : c₁ ≠ c₂ := by
            rintro rfl
            have hle := ha_max c₁ (Finset.mem_inter.mpr
              ⟨(hT.mem_ancestorFinset_iff).mpr hc₁u, (hT.mem_ancestorFinset_iff).mpr hc₂v⟩)
            have := hac₁.vertexLength_eq; omega
          have hdir_ne := orthoLayout_sibling_dir_ne hT hΔ hac₁ hac₂ hcne
          have hquad : ∀ c x, hT.IsChild r a c → hT.IsAncestor r c x →
              |(star (orthoLayout hT r c).2 *
                ((orthoLayout hT r x).1 - (orthoLayout hT r a).1)).im| <
                (star (orthoLayout hT r c).2 *
                  ((orthoLayout hT r x).1 - (orthoLayout hT r a).1)).re := by
            intro c x hac hcx
            set t := T.vertexLength r x - T.vertexLength r c
            have ht : T.vertexLength r x = T.vertexLength r c + t := by
              have := hT.vertexLength_le_of_isAncestor hcx; omega
            have hl1 := l1_subtree_displacement hT hac t x hcx ht
            have hd := isOrthoDir_snd hT r c
            have hdecomp : star (orthoLayout hT r c).2 *
                ((orthoLayout hT r x).1 - (orthoLayout hT r a).1) =
                (((1 / 2 : ℝ) ^ T.vertexLength r a : ℝ) : ℂ) +
                  star (orthoLayout hT r c).2 *
                    ((orthoLayout hT r x).1 - (orthoLayout hT r c).1) := by
              have hstep : (orthoLayout hT r c).1 - (orthoLayout hT r a).1 =
                  (((1 / 2 : ℝ) ^ T.vertexLength r a : ℝ) : ℂ) * (orthoLayout hT r c).2 := by
                rw [orthoLayout_child_pos hT hac]; ring
              calc
                star (orthoLayout hT r c).2 * ((orthoLayout hT r x).1 - (orthoLayout hT r a).1)
                    = star (orthoLayout hT r c).2 *
                        (((orthoLayout hT r c).1 - (orthoLayout hT r a).1) +
                          ((orthoLayout hT r x).1 - (orthoLayout hT r c).1)) := by ring
                _ = (((1 / 2 : ℝ) ^ T.vertexLength r a : ℝ) : ℂ) *
                      (star (orthoLayout hT r c).2 * (orthoLayout hT r c).2) +
                      star (orthoLayout hT r c).2 *
                        ((orthoLayout hT r x).1 - (orthoLayout hT r c).1) := by rw [hstep]; ring
                _ = _ := by rw [conj_mul_self_of_isOrthoDir hd, mul_one]
            rw [hdecomp, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_add]
            have hrot := l1_mul_of_isOrthoDir (isOrthoDir_conj hd)
              ((orthoLayout hT r x).1 - (orthoLayout hT r c).1)
            have hge := neg_abs_le (star (orthoLayout hT r c).2 *
              ((orthoLayout hT r x).1 - (orthoLayout hT r c).1)).re
            have hpos_L : (0 : ℝ) < (1 / 2 : ℝ) ^ T.vertexLength r a := by positivity
            have hpos_t : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
            nlinarith
          have hq1 := hquad c₁ u hac₁ hc₁u
          have hq2 := hquad c₂ v hac₂ hc₂v
          rw [← hpos_eq] at hq2
          exact not_two_ortho_quadrants (isOrthoDir_snd hT r c₁) (isOrthoDir_snd hT r c₂)
            hdir_ne hq1 hq2
    intro u v heq
    by_contra hne
    exact hdisj_pos hne heq
  · rw [plyNumber_le_one_iff_pairwise_disjoint]
    intro u v hne
    rw [Set.disjoint_left]
    intro q hqu hqv
    rw [mem_plyDisk_iff] at hqu hqv
    classical
    let common : Finset V := hT.ancestorFinset r u ∩ hT.ancestorFinset r v
    have hcom_ne : common.Nonempty := ⟨r, Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u),
       (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)⟩⟩
    obtain ⟨a, ha_mem, ha_max⟩ := common.exists_max_image (T.vertexLength r) hcom_ne
    have hau : hT.IsAncestor r a u :=
      (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).1
    have hav : hT.IsAncestor r a v :=
      (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).2
    have hanc_disj : ∀ {x y : V}, hT.IsAncestor r x y → x ≠ y →
        dist q (orthoDrawing hT r x) < plyRadius T (orthoDrawing hT r) (1 / 3) x →
        dist q (orthoDrawing hT r y) < plyRadius T (orthoDrawing hT r) (1 / 3) y → False := by
      intro x y hxy hne' hqx hqy
      obtain ⟨c, ⟨hxc, hcy⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := y)).mp
          ⟨hxy, Ne.symm hne'⟩
      have htri : dist (orthoDrawing hT r x) (orthoDrawing hT r y) ≤
          dist q (orthoDrawing hT r x) + dist q (orthoDrawing hT r y) := by
        rw [_root_.dist_comm q (orthoDrawing hT r x)]
        exact dist_triangle _ _ _
      have hrx := plyRadius_orthoDrawing_le hT r x
      by_cases hyc : y = c
      · subst hyc
        have hdist := dist_orthoDrawing_child hT hxc
        have hry := plyRadius_orthoDrawing_child_le hT hxc
        linarith
      · obtain ⟨c', ⟨hcc', hc'y⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := c) (v := y)).mp ⟨hcy, hyc⟩
        set t := T.vertexLength r y - T.vertexLength r c'
        have ht : T.vertexLength r y = T.vertexLength r c' + t := by
          have := hT.vertexLength_le_of_isAncestor hc'y; omega
        have hl1_sub := l1_subtree_displacement hT hcc' t y hc'y ht
        have hpc_y : plyRadius T (orthoDrawing hT r) (1 / 3) y ≤
            (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (T.vertexLength r x + (t + 1)) := by
          have hyr : y ≠ r := by rintro rfl; exact hcc'.ne_root ((hT.isAncestor_root_iff).mp hc'y)
          have hry := plyRadius_orthoDrawing_child_le hT (hT.isChild_treeParent hyr)
          have hlen1 := hT.vertexLength_treeParent_add_one hyr
          have hlen2 : T.vertexLength r (hT.treeParent r y) = T.vertexLength r x + (t + 1) := by
            have := hxc.vertexLength_eq
            have := hcc'.vertexLength_eq
            omega
          rwa [hlen2] at hry
        set d := (orthoLayout hT r c).2
        set d' := (orthoLayout hT r c').2
        have hd : IsOrthoDir d := isOrthoDir_snd hT r c
        have hd' : IsOrthoDir d' := isOrthoDir_snd hT r c'
        have hrel_dir : IsOrthoDir (star d * d') ∧ star d * d' ≠ -1 := by
          refine ⟨isOrthoDir_mul (isOrthoDir_conj hd) hd', ?_⟩
          have hcr : c ≠ r := hxc.ne_root
          have hslot_pos := orthoSlot_pos_of_ne_root hT hcr hcc'
          have hslot_lt := orthoSlot_lt_four hT hcc' hΔ
          have hd'_eq : d' = -d * orthoUnit (orthoSlot hT r c c') := by
            dsimp only [d, d']
            rw [orthoLayout_child_nonroot hT hcr hcc']
          rw [hd'_eq]
          have hmul : star d * (-d * orthoUnit (orthoSlot hT r c c')) =
              -orthoUnit (orthoSlot hT r c c') := by
            calc
              star d * (-d * orthoUnit (orthoSlot hT r c c'))
                  = -(star d * d) * orthoUnit (orthoSlot hT r c c') := by ring
              _ = -orthoUnit (orthoSlot hT r c c') := by rw [conj_mul_self_of_isOrthoDir hd]; ring
          rw [hmul]
          unfold orthoUnit
          rw [Nat.mod_eq_of_lt hslot_lt]
          set s := orthoSlot hT r c c'
          interval_cases s <;> simp [Complex.ext_iff]
          norm_num
        set L : ℝ := (1 / 2 : ℝ) ^ T.vertexLength r x
        have hLpos : 0 < L := by positivity
        have hbase : star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1) =
            (L : ℂ) + ((L / 2 : ℝ) : ℂ) * (star d * d') := by
          have hc1 : (orthoLayout hT r c).1 - (orthoLayout hT r x).1 = (L : ℂ) * d := by
            rw [orthoLayout_child_pos hT hxc]; dsimp only [d, L]; ring
          have hc2 : (orthoLayout hT r c').1 - (orthoLayout hT r c).1 = ((L / 2 : ℝ) : ℂ) * d' := by
            rw [orthoLayout_child_pos hT hcc', hxc.vertexLength_eq, pow_succ]
            dsimp only [d', L]
            push_cast
            ring
          calc
            star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1)
                = star d * (((orthoLayout hT r c).1 - (orthoLayout hT r x).1) +
                    ((orthoLayout hT r c').1 - (orthoLayout hT r c).1)) := by ring
            _ = (L : ℂ) * (star d * d) + ((L / 2 : ℝ) : ℂ) * (star d * d') := by
                rw [hc1, hc2]; ring
            _ = _ := by rw [conj_mul_self_of_isOrthoDir hd, mul_one]
        have hl1_c' : |(star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1)).re| +
            |(star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1)).im| =
            (3 / 2 : ℝ) * L := by
          rw [hbase]
          rcases hrel_dir.1 with h | h | h | h
          · rw [h, mul_one]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
              add_zero, abs_zero]
            rw [abs_of_pos (by linarith)]
            linarith
          · rw [h]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, mul_one, zero_add]
            rw [abs_of_pos hLpos, abs_of_pos (by linarith)]
            linarith
          · exact (hrel_dir.2 h).elim
          · rw [h]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re,
              Complex.I_re, Complex.ofReal_im, Complex.neg_im, Complex.I_im, neg_zero, mul_zero,
              sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_neg, mul_one, zero_add,
              abs_neg]
            rw [abs_of_pos hLpos, abs_of_pos (by linarith)]
            linarith
        have hrot_y : |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r c').1)).re| +
            |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r c').1)).im| ≤
            (L / 2) * (1 - (1 / 2 : ℝ) ^ t) := by
          rw [l1_mul_of_isOrthoDir (isOrthoDir_conj hd)]
          rw [hxc.vertexLength_eq, pow_succ] at hl1_sub
          dsimp only [L]
          linarith
        have hl1_y : |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r x).1)).re| +
            |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r x).1)).im| ≥
            L * (1 + (1 / 2 : ℝ) ^ (t + 1)) := by
          have hsub_z : star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1) =
              star d * ((orthoLayout hT r y).1 - (orthoLayout hT r x).1) -
                star d * ((orthoLayout hT r y).1 - (orthoLayout hT r c').1) := by ring
          have hre : |(star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1)).re| ≤
              |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r x).1)).re| +
                |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r c').1)).re| := by
            rw [hsub_z, Complex.sub_re]
            exact abs_sub _ _
          have him : |(star d * ((orthoLayout hT r c').1 - (orthoLayout hT r x).1)).im| ≤
              |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r x).1)).im| +
                |(star d * ((orthoLayout hT r y).1 - (orthoLayout hT r c').1)).im| := by
            rw [hsub_z, Complex.sub_im]
            exact abs_sub _ _
          have hpow1 : (1 / 2 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) ^ t * (1 / 2) := pow_succ _ _
          nlinarith
        have hdist_ge : L * (1 + (1 / 2 : ℝ) ^ (t + 1)) ≤
            Real.sqrt 2 * dist (orthoDrawing hT r x) (orthoDrawing hT r y) := by
          have hnorm := l1_le_sqrt_two_mul_norm
            (star d * ((orthoLayout hT r y).1 - (orthoLayout hT r x).1))
          rw [norm_mul, norm_of_isOrthoDir (isOrthoDir_conj hd), one_mul] at hnorm
          rw [_root_.dist_comm, dist_orthoDrawing_eq]
          linarith
        have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
          have h1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          nlinarith
        have hsum_rad : plyRadius T (orthoDrawing hT r) (1 / 3) x +
            plyRadius T (orthoDrawing hT r) (1 / 3) y ≤
            L * (2 / 3 + (1 / 3) * (1 / 2 : ℝ) ^ (t + 1)) := by
          rw [pow_add] at hpc_y
          dsimp only [L] at hrx ⊢
          linarith
        have hpt_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 1) := by positivity
        have hrad_lt : Real.sqrt 2 *
            (plyRadius T (orthoDrawing hT r) (1 / 3) x +
              plyRadius T (orthoDrawing hT r) (1 / 3) y) <
            L * (1 + (1 / 2 : ℝ) ^ (t + 1)) := by
          have h1 : Real.sqrt 2 * (2 / 3 + (1 / 3) * (1 / 2 : ℝ) ^ (t + 1)) <
              1 + (1 / 2 : ℝ) ^ (t + 1) := by nlinarith
          have h2 : Real.sqrt 2 *
              (plyRadius T (orthoDrawing hT r) (1 / 3) x +
                plyRadius T (orthoDrawing hT r) (1 / 3) y) ≤
              Real.sqrt 2 * (L * (2 / 3 + (1 / 3) * (1 / 2 : ℝ) ^ (t + 1))) :=
            mul_le_mul_of_nonneg_left hsum_rad (Real.sqrt_nonneg 2)
          nlinarith
        have htri_mul : Real.sqrt 2 * dist (orthoDrawing hT r x) (orthoDrawing hT r y) ≤
            Real.sqrt 2 * (dist q (orthoDrawing hT r x) + dist q (orthoDrawing hT r y)) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg 2)
        have hstrict : Real.sqrt 2 * (dist q (orthoDrawing hT r x) + dist q (orthoDrawing hT r y)) <
            Real.sqrt 2 * (plyRadius T (orthoDrawing hT r) (1 / 3) x +
              plyRadius T (orthoDrawing hT r) (1 / 3) y) :=
          mul_lt_mul_of_pos_left (by linarith) (Real.sqrt_pos.mpr (by norm_num))
        linarith
    by_cases hua : u = a
    · subst hua; exact hanc_disj hav hne hqu hqv
    · by_cases hva : v = a
      · subst hva; exact hanc_disj hau (Ne.symm hne) hqv hqu
      · obtain ⟨c₁, ⟨hac₁, hc₁u⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := u)).mp ⟨hau, hua⟩
        obtain ⟨c₂, ⟨hac₂, hc₂v⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := v)).mp ⟨hav, hva⟩
        have hcne : c₁ ≠ c₂ := by
          rintro rfl
          have hle := ha_max c₁ (Finset.mem_inter.mpr
            ⟨(hT.mem_ancestorFinset_iff).mpr hc₁u, (hT.mem_ancestorFinset_iff).mpr hc₂v⟩)
          have := hac₁.vertexLength_eq; omega
        have hdir_ne := orthoLayout_sibling_dir_ne hT hΔ hac₁ hac₂ hcne
        set qC : ℂ := Complex.orthonormalBasisOneI.repr.symm q
        have hquad_q : ∀ c x, hT.IsChild r a c → hT.IsAncestor r c x →
            dist q (orthoDrawing hT r x) < plyRadius T (orthoDrawing hT r) (1 / 3) x →
            |(star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r a).1)).im| <
              (star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r a).1)).re := by
          intro c x hac hcx hqx
          set t := T.vertexLength r x - T.vertexLength r c
          have ht : T.vertexLength r x = T.vertexLength r c + t := by
            have := hT.vertexLength_le_of_isAncestor hcx; omega
          have hl1 := l1_subtree_displacement hT hac t x hcx ht
          have hrad_x : plyRadius T (orthoDrawing hT r) (1 / 3) x ≤
              (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ T.vertexLength r a * (1 / 2 : ℝ) ^ t) := by
            have hxr : x ≠ r := by rintro rfl; exact hac.ne_root ((hT.isAncestor_root_iff).mp hcx)
            have hrad := plyRadius_orthoDrawing_child_le hT (hT.isChild_treeParent hxr)
            have hlen1 := hT.vertexLength_treeParent_add_one hxr
            have hlen2 : T.vertexLength r (hT.treeParent r x) = T.vertexLength r a + t := by
              have := hac.vertexLength_eq; omega
            rw [hlen2, pow_add] at hrad
            exact hrad
          have hqx_norm : ‖qC - (orthoLayout hT r x).1‖ <
              (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ T.vertexLength r a * (1 / 2 : ℝ) ^ t) := by
            have hd_eq : dist q (orthoDrawing hT r x) = ‖qC - (orthoLayout hT r x).1‖ := by
              unfold orthoDrawing
              rw [← Complex.orthonormalBasisOneI.repr.symm.isometry.dist_eq,
                LinearIsometryEquiv.symm_apply_apply, dist_eq_norm]
            linarith
          have hd := isOrthoDir_snd hT r c
          have hq_l1 : |(star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1)).re| +
              |(star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1)).im| <
              (1 / 2 : ℝ) ^ T.vertexLength r a * (1 / 2 : ℝ) ^ t := by
            have h1 := l1_le_sqrt_two_mul_norm
              (star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1))
            rw [norm_mul, norm_of_isOrthoDir (isOrthoDir_conj hd), one_mul] at h1
            have hsqrt2_lt : Real.sqrt 2 < 3 := by
              have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
              nlinarith
            have h2 : Real.sqrt 2 * ‖qC - (orthoLayout hT r x).1‖ <
                Real.sqrt 2 *
                  ((1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ T.vertexLength r a * (1 / 2 : ℝ) ^ t)) :=
              mul_lt_mul_of_pos_left hqx_norm (Real.sqrt_pos.mpr (by norm_num))
            have hpos_prod : (0 : ℝ) < (1 / 2 : ℝ) ^ T.vertexLength r a * (1 / 2 : ℝ) ^ t := by
              positivity
            nlinarith
          have hdecomp : star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r a).1) =
              (((1 / 2 : ℝ) ^ T.vertexLength r a : ℝ) : ℂ) +
                star (orthoLayout hT r c).2 * ((orthoLayout hT r x).1 - (orthoLayout hT r c).1) +
                star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1) := by
            have hstep : (orthoLayout hT r c).1 - (orthoLayout hT r a).1 =
                (((1 / 2 : ℝ) ^ T.vertexLength r a : ℝ) : ℂ) * (orthoLayout hT r c).2 := by
              rw [orthoLayout_child_pos hT hac]; ring
            calc
              star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r a).1)
                  = star (orthoLayout hT r c).2 *
                      (((orthoLayout hT r c).1 - (orthoLayout hT r a).1) +
                        ((orthoLayout hT r x).1 - (orthoLayout hT r c).1) +
                        (qC - (orthoLayout hT r x).1)) := by ring
              _ = (((1 / 2 : ℝ) ^ T.vertexLength r a : ℝ) : ℂ) *
                    (star (orthoLayout hT r c).2 * (orthoLayout hT r c).2) +
                    star (orthoLayout hT r c).2 *
                      ((orthoLayout hT r x).1 - (orthoLayout hT r c).1) +
                    star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1) := by
                  rw [hstep]; ring
              _ = _ := by rw [conj_mul_self_of_isOrthoDir hd, mul_one]
          rw [hdecomp, Complex.add_re, Complex.add_re, Complex.add_im, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_add]
          have hrot := l1_mul_of_isOrthoDir (isOrthoDir_conj hd)
            ((orthoLayout hT r x).1 - (orthoLayout hT r c).1)
          have htri_im := abs_add_le
            (star (orthoLayout hT r c).2 * ((orthoLayout hT r x).1 - (orthoLayout hT r c).1)).im
            (star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1)).im
          have hge1 := neg_abs_le (star (orthoLayout hT r c).2 *
            ((orthoLayout hT r x).1 - (orthoLayout hT r c).1)).re
          have hge2 := neg_abs_le (star (orthoLayout hT r c).2 * (qC - (orthoLayout hT r x).1)).re
          linarith
        have hq1 := hquad_q c₁ u hac₁ hc₁u hqu
        have hq2 := hquad_q c₂ v hac₂ hc₂v hqv
        exact not_two_ortho_quadrants (isOrthoDir_snd hT r c₁) (isOrthoDir_snd hT r c₂)
          hdir_ne hq1 hq2

end Papers.arxiv_1808_03139

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Won Bae, Arpita Baral, Priya Ranjan
   Sinha Mahapatra, "Maximum-Width Empty Square and Rectangular Annulus", arXiv:1811.06217,
   https://arxiv.org/abs/1811.06217. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06217.CostModel
public import Papers.arxiv_1811_06217.Defs
public import Papers.arxiv_1811_06217.PWLFunc

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active-Domain Minimization of `F(x)` for Empty Square Annuli

This module formalizes the active-domain guard and linear-time minimization of the explicit
piecewise-linear upper envelope `F(x)` for Case (i) of Section 3.3 (`main.tex:450–490, 535–555`)
of Sang Won Bae, Arpita Baral, and Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and
Rectangular Annulus"* (`arXiv:1811.06217`).

## Main definitions

* `inActiveDomain`: open active center domain `⋃_{p ∈ pts} (p.1 - r, p.1 + r)`.
* `buildActiveDomain`: merges the open intervals `(p.1 - r, p.1 + r)` of `x`-sorted interior points
  into disjoint sorted open intervals in `O(m)` time and `O(m)` space.
* `minValidF`: exact minimum of `F(x) = PWLFunc.eval f x` over `[cLo, cHi] ∩ U` in
  `O(|f| + |dom|)` time and `O(|dom|)` space.

## Main results

* `sq_unguarded_envF_counterexample`: Case-1 counterexample on an 8-point C-shaped configuration
  showing that minimizing unguarded `F(x)` over the entire center segment `C` yields a width
  exceeding the true maximum valid empty square annulus width (an invalid empty-inner annulus).
* `buildActiveDomain_spec`, `buildActiveDomain_time`, `buildActiveDomain_space`.
* `minValidF_spec`, `minValidF_time`, `minValidF_space`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Case-1 Counterexample: Unguarded `F(x)` on a C-Shaped Point Set (`main.tex:456–464`) -/

/-- An 8-point C-shaped configuration whose consecutive points along the C-path are at `L∞`
distance `2`. -/
@[expose] noncomputable def cShapePts : Finset (ℝ × ℝ) :=
  {(0, 6), (2, 6), (4, 6), (4, 4), (4, 2), (4, 0), (2, 0), (0, 0)}

/-- Every valid empty square annulus on a finite path whose edges have `L∞` length `≤ d` has
width at most `d`. -/
private theorem sqAnnulus_width_le_of_chain {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) {d : ℝ} (l : List (ℝ × ℝ))
    (hSub : ∀ p ∈ l, p ∈ P)
    (hCov : ∀ p ∈ P, p ∈ l)
    (hAdj : l.IsChain (fun u v => dist u v ≤ d)) :
    A.width ≤ d := by
  obtain ⟨hEmpty, ⟨pIn, hpInP, hpInMem⟩, ⟨pOut, hpOutP, hpOutMem⟩⟩ := hA
  have hCross : ∀ (m : List (ℝ × ℝ)), m.IsChain (fun u v => dist u v ≤ d) →
      ∀ u ∈ m, ∀ v ∈ m, u ∈ A.innerSquare.closedSet → v ∉ A.innerSquare.closedSet →
      ∃ a ∈ m, ∃ b ∈ m, dist a b ≤ d ∧
        a ∈ A.innerSquare.closedSet ∧ b ∉ A.innerSquare.closedSet := by
    intro m
    induction m with
    | nil => intro _ u hu; cases hu
    | cons x xs ih =>
      intro hm u hu v hv huIn hvOut
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at hu hv
        subst hu; subst hv; exact absurd huIn hvOut
      | cons y ys =>
        have hxy : dist x y ≤ d := (List.isChain_cons_cons.mp hm).1
        have hRest : (y :: ys).IsChain (fun a b => dist a b ≤ d) :=
          (List.isChain_cons_cons.mp hm).2
        by_cases hxIn : x ∈ A.innerSquare.closedSet
        · by_cases hyIn : y ∈ A.innerSquare.closedSet
          · have hv' : v ∈ y :: ys := by
              rcases List.mem_cons.mp hv with rfl | h
              · exact absurd hxIn hvOut
              · exact h
            obtain ⟨a, ha, b, hb, hab, haIn, hbOut⟩ :=
              ih hRest y List.mem_cons_self v hv' hyIn hvOut
            exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, haIn, hbOut⟩
          · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ List.mem_cons_self,
              hxy, hxIn, hyIn⟩
        · by_cases hyIn : y ∈ A.innerSquare.closedSet
          · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, x, List.mem_cons_self,
              by rwa [dist_comm], hyIn, hxIn⟩
          · have hu' : u ∈ y :: ys := by
              rcases List.mem_cons.mp hu with rfl | h
              · exact absurd huIn hxIn
              · exact h
            obtain ⟨a, ha, b, hb, hab, haIn, hbOut⟩ :=
              ih hRest u hu' y List.mem_cons_self huIn hyIn
            exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, haIn, hbOut⟩
  obtain ⟨a, _, b, hb, hab, haIn, hbOut⟩ :=
    hCross l hAdj pIn (hCov pIn hpInP) pOut (hCov pOut hpOutP) hpInMem hpOutMem
  have haDist : dist a A.center ≤ A.innerRadius := haIn
  have hbDist : A.outerRadius ≤ dist b A.center := by
    by_contra hlt
    exact hbOut (hEmpty b (hSub b hb) (not_le.mp hlt))
  have htri : dist b A.center ≤ dist b a + dist a A.center := dist_triangle b a A.center
  rw [dist_comm b a] at htri
  change A.outerRadius - A.innerRadius ≤ d
  linarith

/-- **Case-1 counterexample (`main.tex:456–464`)**: on the C-shaped point set `cShapePts`, for the
opposite outer pair `p_i = (0, 6)` and `p_j = (0, 0)` (`yMid = 3`, `r = 3`, interior strip
`P_{ij} = [(4, 2), (4, 4)]`, center segment `C = [-3, 3]`), evaluating the unguarded upper envelope
`envF` at `x = 0 ∈ C` yields `envF 3 3 [(4, 2), (4, 4)] 0 = 0` and claimed width `3`, whereas the
resulting annulus `⟨(0, 3), 0, 3⟩` is invalid (`P_in = ∅`) and EVERY valid empty square annulus for
`cShapePts` has width `≤ 2`. -/
theorem sq_unguarded_envF_counterexample :
    let p_i : ℝ × ℝ := (0, 6)
    let p_j : ℝ × ℝ := (0, 0)
    let yMid : ℝ := (p_i.2 + p_j.2) / 2
    let r : ℝ := (p_i.2 - p_j.2) / 2
    let ptsIJ : List (ℝ × ℝ) := [(4, 2), (4, 4)]
    p_i ∈ cShapePts ∧ p_j ∈ cShapePts ∧
    (∀ p ∈ ptsIJ, p ∈ cShapePts ∧ p_j.2 < p.2 ∧ p.2 < p_i.2) ∧
    (∀ p ∈ cShapePts, p_j.2 < p.2 ∧ p.2 < p_i.2 → p ∈ ptsIJ) ∧
    (max p_i.1 p_j.1 - r ≤ 0 ∧ 0 ≤ min p_i.1 p_j.1 + r) ∧
    envF yMid r ptsIJ 0 = 0 ∧
    (let A0 : SquareAnnulus := ⟨(0, yMid), 0, r, le_rfl, by norm_num [r, p_i, p_j]⟩
     ¬ A0.IsValidEmpty cShapePts ∧ A0.width = 3) ∧
    (∀ A : SquareAnnulus, A.IsValidEmpty cShapePts → A.width ≤ 2) := by
  have hdist2 : ∀ a b : ℝ × ℝ, |a.1 - b.1| ≤ 2 → |a.2 - b.2| ≤ 2 → dist a b ≤ 2 := fun a b h1 h2 =>
    by rw [dist_prod_eq_max_abs]; exact max_le h1 h2
  refine ⟨by simp [cShapePts], by simp [cShapePts], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [cShapePts] <;> norm_num
  · intro p hp ⟨h1, h2⟩
    simp only [cShapePts, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (simp; done) | (exfalso; dsimp only at h1 h2; linarith)
  · norm_num
  · have hd1 : ¬(dist ((4 : ℝ), (2 : ℝ)) ((0 : ℝ), (3 : ℝ)) < 3) := by
      rw [dist_prod_eq_max_abs]; norm_num
    have hd2 : ¬(dist ((4 : ℝ), (4 : ℝ)) ((0 : ℝ), (3 : ℝ)) < 3) := by
      rw [dist_prod_eq_max_abs]; norm_num
    have hy : ((6 : ℝ) + 0) / 2 = 3 := by norm_num
    have hr : ((6 : ℝ) - 0) / 2 = 3 := by norm_num
    simp only [envF_eq_listMax0, listMax0_eq_foldl, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, fPoint_eq_ite, hy, hr, hd1, hd2, ↓reduceIte, max_self]
  · refine ⟨fun hVE => ?_, by simp [SquareAnnulus.width_eq_sub]; norm_num⟩
    obtain ⟨_, ⟨p, hp, hpIn⟩, _⟩ := hVE
    change dist p (0, ((6 : ℝ) + 0) / 2) ≤ 0 at hpIn
    rw [dist_prod_eq_max_abs, max_le_iff] at hpIn
    simp only [cShapePts, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hpIn
  · intro A hA
    let chain : List (ℝ × ℝ) :=
      [(0, 6), (2, 6), (4, 6), (4, 4), (4, 2), (4, 0), (2, 0), (0, 0)]
    refine sqAnnulus_width_le_of_chain hA chain ?_ ?_ ?_
    · intro p hp
      simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cShapePts]
    · intro p hp
      simp only [cShapePts, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [chain]
    · simp only [chain, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨hdist2 _ _ (by norm_num) (by norm_num),
        hdist2 _ _ (by norm_num) (by norm_num),
        hdist2 _ _ (by norm_num) (by norm_num),
        hdist2 _ _ (by norm_num) (by norm_num),
        hdist2 _ _ (by norm_num) (by norm_num),
        hdist2 _ _ (by norm_num) (by norm_num),
        hdist2 _ _ (by norm_num) (by norm_num)⟩

/-! ### Open Active Domain `U = ⋃_{p ∈ pts} (p.1 - r, p.1 + r)` -/

/-- Membership in the open active center domain `⋃_{p ∈ pts} (p.1 - r, p.1 + r)`. -/
@[expose] def inActiveDomain (pts : List (ℝ × ℝ)) (r x : ℝ) : Prop :=
  ∃ p ∈ pts, p.1 - r < x ∧ x < p.1 + r

/-- Linear-time union of sorted equal-length open intervals `(p.1 - r, p.1 + r)`. -/
noncomputable def mergeOpenIntervals (curL curR : ℝ) (rest : List (ℝ × ℝ)) (r : ℝ) :
    TimeSpaceM (List (ℝ × ℝ)) :=
  match rest with
  | [] => ⟨[(curL, curR)], 1, 2⟩
  | p :: ps =>
    if p.1 - r < curR then do
      TimeSpaceM.step 1 2
      mergeOpenIntervals curL (max curR (p.1 + r)) ps r
    else do
      TimeSpaceM.step 1 (ps.length + 2)
      let tail ← mergeOpenIntervals (p.1 - r) (p.1 + r) ps r
      return (curL, curR) :: tail

/-- Compute the disjoint sorted open-interval decomposition of `inActiveDomain pts r` for
`x`-sorted `pts` in `O(m)` time and `O(m)` space. -/
noncomputable def buildActiveDomain (pts : List (ℝ × ℝ)) (r : ℝ) : TimeSpaceM (List (ℝ × ℝ)) :=
  match pts with
  | [] => ⟨[], 1, 1⟩
  | p :: ps => mergeOpenIntervals (p.1 - r) (p.1 + r) ps r

private theorem mergeOpenIntervals_time_space_len (curL curR : ℝ) (rest : List (ℝ × ℝ)) (r : ℝ) :
    (mergeOpenIntervals curL curR rest r).time ≤ rest.length + 1 ∧
    (mergeOpenIntervals curL curR rest r).space ≤ rest.length + 2 ∧
    (mergeOpenIntervals curL curR rest r).ret.length ≤ rest.length + 1 := by
  fun_induction mergeOpenIntervals curL curR rest r with
  | case1 curL curR => simp
  | case2 curL curR p ps hlt ih =>
    obtain ⟨ht, hs, hl⟩ := ih
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
      at ht hs hl ⊢
    omega
  | case3 curL curR p ps hge ih =>
    obtain ⟨ht, hs, hl⟩ := ih
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.space_pure,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons] at ht hs hl ⊢
    omega

private theorem mergeOpenIntervals_spec {r : ℝ} (hr : 0 < r) (curL curR : ℝ)
    (rest : List (ℝ × ℝ)) (hLR : curL < curR)
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) rest)
    (hGe : ∀ p ∈ rest, curL ≤ p.1 - r) :
    let dom := (mergeOpenIntervals curL curR rest r).ret
    (∀ x, (∃ iv ∈ dom, iv.1 < x ∧ x < iv.2) ↔
      (curL < x ∧ x < curR) ∨ inActiveDomain rest r x) ∧
    (∀ iv ∈ dom, curL ≤ iv.1 ∧ iv.1 < iv.2) ∧
    List.Pairwise (fun a b => a.2 ≤ b.1) dom := by
  fun_induction mergeOpenIntervals curL curR rest r with
  | case1 curL curR =>
    refine ⟨fun x => ?_, fun iv hiv => ?_, List.pairwise_singleton _ _⟩
    · simp [inActiveDomain]
    · simp only [List.mem_singleton] at hiv; subst hiv; exact ⟨le_rfl, hLR⟩
  | case2 curL curR p ps hlt ih =>
    have hHead := (List.pairwise_cons.mp hSort).1
    have hTail := (List.pairwise_cons.mp hSort).2
    have hLR' : curL < max curR (p.1 + r) := lt_of_lt_of_le hLR (le_max_left _ _)
    have hGe' : ∀ q ∈ ps, curL ≤ q.1 - r := fun q hq => hGe q (List.mem_cons_of_mem _ hq)
    obtain ⟨hMem, hBnd, hPair⟩ := ih hLR' hTail hGe'
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_step]
    refine ⟨fun x => ?_, hBnd, hPair⟩
    rw [hMem x]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨q, hq, h1, h2⟩)
      · by_cases hltR : x < curR
        · exact Or.inl ⟨h1, hltR⟩
        · have hxGe : curR ≤ x := not_lt.mp hltR
          rcases max_choice curR (p.1 + r) with hm | hm
          · rw [hm] at h2; exact absurd h2 (not_lt.mpr hxGe)
          · rw [hm] at h2
            exact Or.inr ⟨p, List.mem_cons_self, lt_of_lt_of_le hlt hxGe, h2⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨q, hq, h1, h2⟩)
      · exact Or.inl ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl ⟨lt_of_le_of_lt (hGe q List.mem_cons_self) h1,
            lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · exact Or.inr ⟨q, hq', h1, h2⟩
  | case3 curL curR p ps hge ih =>
    have hHead := (List.pairwise_cons.mp hSort).1
    have hTail := (List.pairwise_cons.mp hSort).2
    have hcurRLe : curR ≤ p.1 - r := not_lt.mp hge
    have hGe' : ∀ q ∈ ps, p.1 - r ≤ q.1 - r := fun q hq => by linarith [hHead q hq]
    obtain ⟨hMem, hBnd, hPair⟩ := ih (by linarith) hTail hGe'
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    refine ⟨fun x => ?_, fun iv hiv => ?_, List.pairwise_cons.mpr ⟨?_, hPair⟩⟩
    · constructor
      · rintro ⟨iv, hiv, h1, h2⟩
        rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact Or.inl ⟨h1, h2⟩
        · rcases (hMem x).mp ⟨iv, hiv', h1, h2⟩ with ⟨ha, hb⟩ | ⟨q, hq, ha, hb⟩
          · exact Or.inr ⟨p, List.mem_cons_self, ha, hb⟩
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, ha, hb⟩
      · rintro (⟨h1, h2⟩ | ⟨q, hq, h1, h2⟩)
        · exact ⟨(curL, curR), List.mem_cons_self, h1, h2⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · obtain ⟨iv, hiv, ha, hb⟩ := (hMem x).mpr (Or.inl ⟨h1, h2⟩)
            exact ⟨iv, List.mem_cons_of_mem _ hiv, ha, hb⟩
          · obtain ⟨iv, hiv, ha, hb⟩ := (hMem x).mpr (Or.inr ⟨q, hq', h1, h2⟩)
            exact ⟨iv, List.mem_cons_of_mem _ hiv, ha, hb⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact ⟨le_rfl, hLR⟩
      · obtain ⟨h1, h2⟩ := hBnd iv hiv'
        exact ⟨le_trans (le_of_lt hLR) (le_trans hcurRLe h1), h2⟩
    · intro iv hiv
      exact le_trans hcurRLe (hBnd iv hiv).1

/-- Correctness, disjointness, and length bound for `buildActiveDomain`. -/
theorem buildActiveDomain_spec {r : ℝ} (hr : 0 < r) {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) pts) :
    let dom := (buildActiveDomain pts r).ret
    (∀ x, (∃ iv ∈ dom, iv.1 < x ∧ x < iv.2) ↔ inActiveDomain pts r x) ∧
    (∀ iv ∈ dom, iv.1 < iv.2) ∧
    List.Pairwise (fun a b => a.2 ≤ b.1) dom ∧
    dom.length ≤ pts.length := by
  cases pts with
  | nil =>
    refine ⟨fun x => by simp [buildActiveDomain, inActiveDomain],
      (fun _ h => by cases h), List.Pairwise.nil, by simp [buildActiveDomain]⟩
  | cons p ps =>
    have hHead := (List.pairwise_cons.mp hSort).1
    have hTail := (List.pairwise_cons.mp hSort).2
    have hGe : ∀ q ∈ ps, p.1 - r ≤ q.1 - r := fun q hq => by linarith [hHead q hq]
    obtain ⟨hMem, hBnd, hPair⟩ := mergeOpenIntervals_spec hr (p.1 - r) (p.1 + r) ps
      (by linarith) hTail hGe
    have hLen := (mergeOpenIntervals_time_space_len (p.1 - r) (p.1 + r) ps r).2.2
    refine ⟨fun x => ?_, fun iv hiv => (hBnd iv hiv).2, hPair,
      by simpa [buildActiveDomain] using hLen⟩
    simpa [buildActiveDomain, inActiveDomain] using hMem x

/-- Time bound for `buildActiveDomain`: `≤ pts.length + 1`. -/
theorem buildActiveDomain_time (pts : List (ℝ × ℝ)) (r : ℝ) :
    (buildActiveDomain pts r).time ≤ pts.length + 1 := by
  cases pts with
  | nil => simp [buildActiveDomain]
  | cons p ps =>
    have h := (mergeOpenIntervals_time_space_len (p.1 - r) (p.1 + r) ps r).1
    simp only [buildActiveDomain, List.length_cons] at h ⊢
    omega

/-- Space bound for `buildActiveDomain`: `≤ pts.length + 2`. -/
theorem buildActiveDomain_space (pts : List (ℝ × ℝ)) (r : ℝ) :
    (buildActiveDomain pts r).space ≤ pts.length + 2 := by
  cases pts with
  | nil => simp [buildActiveDomain]
  | cons p ps =>
    have h := (mergeOpenIntervals_time_space_len (p.1 - r) (p.1 + r) ps r).2.1
    simp only [buildActiveDomain, List.length_cons] at h ⊢
    omega

/-! ### Elementary Boundary and Lower-Semicontinuity Lemmas for `envF` -/

/-- If `(a, b) ⊆ inActiveDomain pts r` and `a ∉ inActiveDomain pts r`, then some point of `pts` has
left endpoint `p.1 - r = a`. -/
private theorem exists_left_endpoint_of_not_inActiveDomain {pts : List (ℝ × ℝ)} {r a b : ℝ}
    (hab : a < b) (hOpen : ∀ t, a < t → t < b → inActiveDomain pts r t)
    (haNot : ¬ inActiveDomain pts r a) :
    ∃ p ∈ pts, p.1 - r = a := by
  by_contra hNo
  push Not at hNo
  -- Every point `p ∈ pts` either has `p.1 + r ≤ a` or `a < p.1 - r`.
  let gtList := (pts.filter (fun p => a < p.1 - r)).map (fun p => p.1 - r)
  have hGtPos : ∀ v ∈ gtList, a < v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  -- Find a threshold `δ > 0` strictly below `b - a` and below all `v - a` for `v ∈ gtList`.
  have hExDelta : ∃ δ : ℝ, 0 < δ ∧ a + δ < b ∧ ∀ v ∈ gtList, a + δ < v := by
    have hAux : ∀ l : List ℝ, (∀ v ∈ l, a < v) →
        ∃ δ : ℝ, 0 < δ ∧ a + δ < b ∧ ∀ v ∈ l, a + δ < v := by
      intro l
      induction l with
      | nil => intro _; exact ⟨(b - a) / 2, by linarith, by linarith, fun _ h => by cases h⟩
      | cons v vs ih =>
        intro hv
        obtain ⟨δ, hδPos, hδB, hδVs⟩ := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))
        have hvA : a < v := hv v List.mem_cons_self
        refine ⟨min δ ((v - a) / 2), lt_min hδPos (by linarith),
          by linarith [min_le_left δ ((v - a) / 2)], fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · linarith [min_le_right δ ((u - a) / 2)]
        · linarith [min_le_left δ ((v - a) / 2), hδVs u hu']
    exact hAux gtList hGtPos
  obtain ⟨δ, hδPos, hδB, hδGt⟩ := hExDelta
  obtain ⟨p, hp, hp1, hp2⟩ := hOpen (a + δ) (by linarith) hδB
  have hne : p.1 - r ≠ a := hNo p hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hleA : p.1 + r ≤ a := by
      by_contra hltA
      exact haNot ⟨p, hp, hlt, not_le.mp hltA⟩
    linarith
  · have hvMem : p.1 - r ∈ gtList :=
      List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hgt⟩, rfl⟩
    linarith [hδGt (p.1 - r) hvMem]

/-- Symmetric version at the right boundary `b`. -/
private theorem exists_right_endpoint_of_not_inActiveDomain {pts : List (ℝ × ℝ)} {r a b : ℝ}
    (hab : a < b) (hOpen : ∀ t, a < t → t < b → inActiveDomain pts r t)
    (hbNot : ¬ inActiveDomain pts r b) :
    ∃ p ∈ pts, p.1 + r = b := by
  by_contra hNo
  push Not at hNo
  let ltList := (pts.filter (fun p => p.1 + r < b)).map (fun p => p.1 + r)
  have hLtPos : ∀ v ∈ ltList, v < b := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  have hExDelta : ∃ δ : ℝ, 0 < δ ∧ a < b - δ ∧ ∀ v ∈ ltList, v < b - δ := by
    have hAux : ∀ l : List ℝ, (∀ v ∈ l, v < b) →
        ∃ δ : ℝ, 0 < δ ∧ a < b - δ ∧ ∀ v ∈ l, v < b - δ := by
      intro l
      induction l with
      | nil => intro _; exact ⟨(b - a) / 2, by linarith, by linarith, fun _ h => by cases h⟩
      | cons v vs ih =>
        intro hv
        obtain ⟨δ, hδPos, hδA, hδVs⟩ := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))
        have hvB : v < b := hv v List.mem_cons_self
        refine ⟨min δ ((b - v) / 2), lt_min hδPos (by linarith),
          by linarith [min_le_left δ ((b - v) / 2)], fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · linarith [min_le_right δ ((b - u) / 2)]
        · linarith [min_le_left δ ((b - v) / 2), hδVs u hu']
    exact hAux ltList hLtPos
  obtain ⟨δ, hδPos, hδA, hδLt⟩ := hExDelta
  obtain ⟨p, hp, hp1, hp2⟩ := hOpen (b - δ) hδA (by linarith)
  have hne : p.1 + r ≠ b := hNo p hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hvMem : p.1 + r ∈ ltList :=
      List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hlt⟩, rfl⟩
    linarith [hδLt (p.1 + r) hvMem]
  · have hgeB : b ≤ p.1 - r := by
      by_contra hltB
      exact hbNot ⟨p, hp, not_le.mp hltB, hgt⟩
    linarith

/-- If `envF` equals `s * t + d` with `s > 0` on an open interval `(a, b) ⊆ inActiveDomain pts r`,
then `a ∈ inActiveDomain pts r` and `envF a ≤ s * a + d`. -/
private theorem envF_left_limit_of_pos_slope {yMid r a b s d : ℝ} {pts : List (ℝ × ℝ)}
    (hr : 0 < r) (hab : a < b) (hs : 0 < s)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r)
    (hOpen : ∀ t, a < t → t < b → inActiveDomain pts r t)
    (hLin : ∀ t, a < t → t < b → envF yMid r pts t = s * t + d) :
    inActiveDomain pts r a ∧ envF yMid r pts a ≤ s * a + d := by
  have hMidLtR : s * a + d < r := by
    have hm := envF_lt_radius hr pts ((a + b) / 2) (yMid := yMid)
    rw [hLin ((a + b) / 2) (by linarith) (by linarith)] at hm
    nlinarith
  have hInU : inActiveDomain pts r a := by
    by_contra haNot
    obtain ⟨p, hp, hpEq⟩ := exists_left_endpoint_of_not_inActiveDomain hab hOpen haNot
    have hgap : 0 < r - (s * a + d) := sub_pos.mpr hMidLtR
    let ε : ℝ := min ((b - a) / 2) (min (r / 2) ((r - (s * a + d)) / (2 * (s + 1))))
    have hεPos : 0 < ε := by
      refine lt_min (by linarith) (lt_min (by linarith) (div_pos hgap (by linarith)))
    have hεB : a + ε < b := by
      have h1 : ε ≤ (b - a) / 2 := min_le_left _ _
      linarith
    have hεR : ε < r := by
      have h1 : ε ≤ r / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hεG : ε ≤ (r - (s * a + d)) / (2 * (s + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hdistLt : dist p (a + ε, yMid) < r := by
      rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, hY p hp⟩
    have hGe : r - ε ≤ envF yMid r pts (a + ε) := by
      have hmem : dist p (a + ε, yMid) ∈ pts.map (fun q => fPoint yMid r q (a + ε)) :=
        List.mem_map.mpr ⟨p, hp, by simp [fPoint_eq_ite, hdistLt]⟩
      have h1 : dist p (a + ε, yMid) ≤ envF yMid r pts (a + ε) := le_listMax0_of_mem hmem
      have h2 : r - ε ≤ dist p (a + ε, yMid) := by
        rw [dist_prod_eq_max_abs]
        exact le_trans (by rw [show p.1 - (a + ε) = r - ε by linarith]; exact le_abs_self _)
          (le_max_left _ _)
      linarith
    rw [hLin (a + ε) (by linarith) hεB] at hGe
    have hMul : (s + 1) * ε ≤ (r - (s * a + d)) / 2 := by
      have hpos : (0 : ℝ) < 2 * (s + 1) := by linarith
      have := (le_div_iff₀ hpos).mp hεG
      linarith
    linarith
  have hNonneg : 0 ≤ s * a + d := by
    by_contra hneg
    have hlt0 : s * a + d < 0 := not_le.mp hneg
    let ε : ℝ := min ((b - a) / 2) (-(s * a + d) / (2 * s))
    have hεPos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hεB : a + ε < b := by linarith [min_le_left ((b - a) / 2) (-(s * a + d) / (2 * s))]
    have hεS : s * ε ≤ -(s * a + d) / 2 := by
      have h1 : ε ≤ -(s * a + d) / (2 * s) := min_le_right _ _
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * s)).mp h1
      linarith
    have hval := hLin (a + ε) (by linarith) hεB
    have hnn : 0 ≤ envF yMid r pts (a + ε) := listMax0_nonneg _
    linarith
  refine ⟨hInU, ?_⟩
  rw [envF_eq_listMax0, listMax0_le_iff]
  refine ⟨hNonneg, fun v hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  simp only [fPoint_eq_ite]
  split_ifs with hltA
  · by_contra hgt
    have hδ2 : 0 < dist p (a, yMid) - (s * a + d) := sub_pos.mpr (not_le.mp hgt)
    have hδ1 : 0 < r - dist p (a, yMid) := sub_pos.mpr hltA
    let ε : ℝ := min ((b - a) / 2)
      (min ((r - dist p (a, yMid)) / 2)
        ((dist p (a, yMid) - (s * a + d)) / (2 * (s + 1))))
    have hεPos : 0 < ε :=
      lt_min (by linarith) (lt_min (by linarith) (div_pos hδ2 (by linarith)))
    have hεB : a + ε < b := by
      have h1 : ε ≤ (b - a) / 2 := min_le_left _ _
      linarith
    have hε1 : ε < r - dist p (a, yMid) := by
      have h1 : ε ≤ (r - dist p (a, yMid)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hε2 : (s + 1) * ε ≤ (dist p (a, yMid) - (s * a + d)) / 2 := by
      have h1 : ε ≤ (dist p (a, yMid) - (s * a + d)) / (2 * (s + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (s + 1))).mp h1
      linarith
    have hDistMove : dist (a, yMid) (a + ε, yMid) = ε := by
      rw [dist_prod_eq_max_abs, sub_self, abs_zero,
        show a - (a + ε) = -ε by ring, abs_neg, abs_of_pos hεPos, max_eq_left (le_of_lt hεPos)]
    have hltT : dist p (a + ε, yMid) < r := by
      have htri := dist_triangle p (a, yMid) (a + ε, yMid)
      rw [hDistMove] at htri; linarith
    have hmem : dist p (a + ε, yMid) ∈ pts.map (fun q => fPoint yMid r q (a + ε)) :=
      List.mem_map.mpr ⟨p, hp, by simp [fPoint_eq_ite, hltT]⟩
    have hleEnv : dist p (a + ε, yMid) ≤ envF yMid r pts (a + ε) := le_listMax0_of_mem hmem
    rw [hLin (a + ε) (by linarith) hεB] at hleEnv
    have htri2 := dist_triangle p (a + ε, yMid) (a, yMid)
    rw [dist_comm (a + ε, yMid) (a, yMid), hDistMove] at htri2
    linarith
  · exact hNonneg

/-- Symmetric lemma for negative slope `s < 0` at the right endpoint `b`. -/
private theorem envF_right_limit_of_neg_slope {yMid r a b s d : ℝ} {pts : List (ℝ × ℝ)}
    (hr : 0 < r) (hab : a < b) (hs : s < 0)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r)
    (hOpen : ∀ t, a < t → t < b → inActiveDomain pts r t)
    (hLin : ∀ t, a < t → t < b → envF yMid r pts t = s * t + d) :
    inActiveDomain pts r b ∧ envF yMid r pts b ≤ s * b + d := by
  have hMidLtR : s * b + d < r := by
    have hm := envF_lt_radius hr pts ((a + b) / 2) (yMid := yMid)
    rw [hLin ((a + b) / 2) (by linarith) (by linarith)] at hm
    nlinarith
  have hInU : inActiveDomain pts r b := by
    by_contra hbNot
    obtain ⟨p, hp, hpEq⟩ := exists_right_endpoint_of_not_inActiveDomain hab hOpen hbNot
    have hgap : 0 < r - (s * b + d) := sub_pos.mpr hMidLtR
    let ε : ℝ := min ((b - a) / 2) (min (r / 2) ((r - (s * b + d)) / (2 * (1 - s))))
    have hεPos : 0 < ε :=
      lt_min (by linarith) (lt_min (by linarith) (div_pos hgap (by linarith)))
    have hεA : a < b - ε := by
      have h1 : ε ≤ (b - a) / 2 := min_le_left _ _
      linarith
    have hεR : ε < r := by
      have h1 : ε ≤ r / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hεG : ε ≤ (r - (s * b + d)) / (2 * (1 - s)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hdistLt : dist p (b - ε, yMid) < r := by
      rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, hY p hp⟩
    have hGe : r - ε ≤ envF yMid r pts (b - ε) := by
      have hmem : dist p (b - ε, yMid) ∈ pts.map (fun q => fPoint yMid r q (b - ε)) :=
        List.mem_map.mpr ⟨p, hp, by simp [fPoint_eq_ite, hdistLt]⟩
      have h1 : dist p (b - ε, yMid) ≤ envF yMid r pts (b - ε) := le_listMax0_of_mem hmem
      have h2 : r - ε ≤ dist p (b - ε, yMid) := by
        rw [dist_prod_eq_max_abs]
        have heq : |p.1 - (b - ε)| = r - ε := by
          rw [show p.1 - (b - ε) = -(r - ε) by linarith, abs_neg, abs_of_pos (by linarith)]
        exact le_trans (le_of_eq heq.symm) (le_max_left _ _)
      linarith
    rw [hLin (b - ε) hεA (by linarith)] at hGe
    have hMul : (1 - s) * ε ≤ (r - (s * b + d)) / 2 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - s))).mp hεG
      linarith
    linarith
  have hNonneg : 0 ≤ s * b + d := by
    by_contra hneg
    have hlt0 : s * b + d < 0 := not_le.mp hneg
    let ε : ℝ := min ((b - a) / 2) (-(s * b + d) / (2 * (-s)))
    have hεPos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hεA : a < b - ε := by
      have h1 : ε ≤ (b - a) / 2 := min_le_left _ _
      linarith
    have hεS : (-s) * ε ≤ -(s * b + d) / 2 := by
      have h1 : ε ≤ -(s * b + d) / (2 * (-s)) := min_le_right _ _
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (-s))).mp h1
      linarith
    have hval := hLin (b - ε) hεA (by linarith)
    have hnn : 0 ≤ envF yMid r pts (b - ε) := listMax0_nonneg _
    linarith
  refine ⟨hInU, ?_⟩
  rw [envF_eq_listMax0, listMax0_le_iff]
  refine ⟨hNonneg, fun v hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  simp only [fPoint_eq_ite]
  split_ifs with hltB
  · by_contra hgt
    have hδ2 : 0 < dist p (b, yMid) - (s * b + d) := sub_pos.mpr (not_le.mp hgt)
    let ε : ℝ := min ((b - a) / 2)
      (min ((r - dist p (b, yMid)) / 2) ((dist p (b, yMid) - (s * b + d)) / (2 * (1 - s))))
    have hεPos : 0 < ε :=
      lt_min (by linarith) (lt_min (by linarith) (div_pos hδ2 (by linarith)))
    have hεA : a < b - ε := by
      have h1 : ε ≤ (b - a) / 2 := min_le_left _ _
      linarith
    have hε1 : ε < r - dist p (b, yMid) := by
      have h1 : ε ≤ (r - dist p (b, yMid)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hε2 : (1 - s) * ε ≤ (dist p (b, yMid) - (s * b + d)) / 2 := by
      have h1 : ε ≤ (dist p (b, yMid) - (s * b + d)) / (2 * (1 - s)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - s))).mp h1
      linarith
    have hDistMove : dist (b, yMid) (b - ε, yMid) = ε := by
      rw [dist_prod_eq_max_abs, sub_self, abs_zero,
        show b - (b - ε) = ε by ring, abs_of_pos hεPos, max_eq_left (le_of_lt hεPos)]
    have hltT : dist p (b - ε, yMid) < r := by
      have htri := dist_triangle p (b, yMid) (b - ε, yMid)
      rw [hDistMove] at htri; linarith
    have hmem : dist p (b - ε, yMid) ∈ pts.map (fun q => fPoint yMid r q (b - ε)) :=
      List.mem_map.mpr ⟨p, hp, by simp [fPoint_eq_ite, hltT]⟩
    have hleEnv : dist p (b - ε, yMid) ≤ envF yMid r pts (b - ε) := le_listMax0_of_mem hmem
    rw [hLin (b - ε) hεA (by linarith)] at hleEnv
    have htri2 := dist_triangle p (b - ε, yMid) (b, yMid)
    rw [dist_comm (b - ε, yMid) (b, yMid), hDistMove] at htri2
    linarith
  · exact hNonneg

/-! ### Linear-Time Active-Domain Minimizer `minValidF` -/

/-- Keep the smaller-value candidate `(x, val)`. -/
@[expose] noncomputable def pickMinOpt (candX candV : ℝ) (best : Option (ℝ × ℝ)) :
    Option (ℝ × ℝ) :=
  match best with
  | none => some (candX, candV)
  | some (bx, bv) => if candV < bv then some (candX, candV) else some (bx, bv)

/-- Evaluate `PWLFunc.evalFrom` at a single point `t` with explicit linear time and `O(1)` space. -/
noncomputable def evalPWLAt (curS curB : ℝ) (f : List PWLPiece) (t : ℝ) : TimeSpaceM ℝ :=
  match f with
  | [] => ⟨curS * t + curB, 1, 1⟩
  | p :: ps =>
    if t < p.x then ⟨curS * t + curB, 1, 1⟩
    else if t = p.x then ⟨p.ptVal, 1, 1⟩
    else do
      TimeSpaceM.step 1 1
      evalPWLAt p.slope p.intercept ps t

private theorem evalPWLAt_spec (curS curB : ℝ) (f : List PWLPiece) (t : ℝ) :
    (evalPWLAt curS curB f t).ret = PWLFunc.evalFrom curS curB f t ∧
    (evalPWLAt curS curB f t).time ≤ f.length + 1 ∧
    (evalPWLAt curS curB f t).space ≤ 1 := by
  fun_induction evalPWLAt curS curB f t with
  | case1 curS curB => simp []
  | case2 curS curB p ps hlt => simp [PWLFunc.evalFrom_cons, hlt]
  | case3 curS curB p ps hge heq => simp [PWLFunc.evalFrom_cons, heq]
  | case4 curS curB p ps hge hne ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [PWLFunc.evalFrom_cons, hge, hne, ↓reduceIte,
      TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons] at h1 h2 h3 ⊢
    exact ⟨h1, by omega, by omega⟩

/-- Check whether `t` lies inside one of the open intervals in `dom` in `O(|dom|)` time and `O(1)`
space. -/
noncomputable def memOpenDom (dom : List (ℝ × ℝ)) (t : ℝ) : TimeSpaceM Bool :=
  match dom with
  | [] => ⟨false, 1, 1⟩
  | iv :: ds =>
    if iv.1 < t ∧ t < iv.2 then ⟨true, 1, 1⟩
    else do
      TimeSpaceM.step 1 1
      memOpenDom ds t

private theorem memOpenDom_spec (dom : List (ℝ × ℝ)) (t : ℝ) :
    ((memOpenDom dom t).ret = true ↔ ∃ iv ∈ dom, iv.1 < t ∧ t < iv.2) ∧
    (memOpenDom dom t).time ≤ dom.length + 1 ∧
    (memOpenDom dom t).space ≤ 1 := by
  fun_induction memOpenDom dom t with
  | case1 => simp
  | case2 iv ds h =>
    refine ⟨⟨fun _ => ⟨iv, List.mem_cons_self, h⟩, fun _ => rfl⟩, by simp, by simp⟩
  | case3 iv ds h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
      at h1 h2 h3 ⊢
    refine ⟨?_, by omega, by omega⟩
    rw [h1]
    constructor
    · rintro ⟨w, hw, hlt⟩; exact ⟨w, List.mem_cons_of_mem _ hw, hlt⟩
    · rintro ⟨w, hw, hlt⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd hlt h
      · exact ⟨w, hw', hlt⟩

/-- Clip a list of disjoint open intervals to `[cLo, cHi]` in `O(|dom|)` time and `O(|dom|)`
space. -/
noncomputable def clipOpenDom (dom : List (ℝ × ℝ)) (cLo cHi : ℝ) : TimeSpaceM (List (ℝ × ℝ)) :=
  match dom with
  | [] => ⟨[], 1, 1⟩
  | iv :: ds =>
    let a := max iv.1 cLo
    let b := min iv.2 cHi
    if a < b then do
      TimeSpaceM.step 1 (ds.length + 2)
      let tail ← clipOpenDom ds cLo cHi
      return (a, b) :: tail
    else do
      TimeSpaceM.step 1 (ds.length + 2)
      clipOpenDom ds cLo cHi

private theorem clipOpenDom_spec (dom : List (ℝ × ℝ)) (cLo cHi : ℝ)
    (hPair : List.Pairwise (fun a b => a.2 ≤ b.1) dom) :
    let res := (clipOpenDom dom cLo cHi).ret
    (∀ x, (∃ iv ∈ res, iv.1 < x ∧ x < iv.2) ↔
      cLo < x ∧ x < cHi ∧ ∃ iv ∈ dom, iv.1 < x ∧ x < iv.2) ∧
    (∀ iv ∈ res, cLo ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ cHi ∧
      ∃ orig ∈ dom, iv.1 = max orig.1 cLo ∧ iv.2 = min orig.2 cHi) ∧
    List.Pairwise (fun a b => a.2 ≤ b.1) res ∧
    res.length ≤ dom.length ∧
    (clipOpenDom dom cLo cHi).time ≤ dom.length + 1 ∧
    (clipOpenDom dom cLo cHi).space ≤ dom.length + 2 := by
  fun_induction clipOpenDom dom cLo cHi with
  | case1 =>
    refine ⟨fun x => by simp, (fun _ h => by cases h), List.Pairwise.nil, by simp, by simp,
      by simp⟩
  | case2 iv ds a b hab ih =>
    have hHead := (List.pairwise_cons.mp hPair).1
    have hTail := (List.pairwise_cons.mp hPair).2
    obtain ⟨hMem, hBnd, hP, hLen, hT, hS⟩ := ih hTail
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.space_pure, TimeSpaceM.ret_step,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons] at hLen hT hS ⊢
    refine ⟨fun x => ?_, fun w hw => ?_, List.pairwise_cons.mpr ⟨?_, hP⟩,
      by omega, by omega, by omega⟩
    · constructor
      · rintro ⟨w, hw, h1, h2⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨lt_of_le_of_lt (le_max_right _ _) h1, lt_of_lt_of_le h2 (min_le_right _ _),
            iv, List.mem_cons_self, lt_of_le_of_lt (le_max_left _ _) h1,
            lt_of_lt_of_le h2 (min_le_left _ _)⟩
        · obtain ⟨hc1, hc2, orig, horig, ho1, ho2⟩ := (hMem x).mp ⟨w, hw', h1, h2⟩
          exact ⟨hc1, hc2, orig, List.mem_cons_of_mem _ horig, ho1, ho2⟩
      · rintro ⟨hc1, hc2, orig, horig, ho1, ho2⟩
        rcases List.mem_cons.mp horig with rfl | horig'
        · exact ⟨(a, b), List.mem_cons_self, max_lt ho1 hc1, lt_min ho2 hc2⟩
        · obtain ⟨w, hw, h1, h2⟩ := (hMem x).mpr ⟨hc1, hc2, orig, horig', ho1, ho2⟩
          exact ⟨w, List.mem_cons_of_mem _ hw, h1, h2⟩
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨le_max_right _ _, hab, min_le_right _ _, iv, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨h1, h2, h3, orig, horig, heq1, heq2⟩ := hBnd w hw'
        exact ⟨h1, h2, h3, orig, List.mem_cons_of_mem _ horig, heq1, heq2⟩
    · intro w hw
      obtain ⟨_, _, _, orig, horig, heq1, _⟩ := hBnd w hw
      rw [heq1]
      exact le_trans (min_le_left iv.2 cHi) (le_trans (hHead orig horig) (le_max_left orig.1 cLo))
  | case3 iv ds a b hnab ih =>
    have hTail := (List.pairwise_cons.mp hPair).2
    obtain ⟨hMem, hBnd, hP, hLen, hT, hS⟩ := ih hTail
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.ret_step, TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
      at hLen hT hS ⊢
    refine ⟨fun x => ?_, fun w hw => ?_, hP, by omega, by omega, by omega⟩
    · rw [hMem x]
      constructor
      · rintro ⟨hc1, hc2, orig, ho, h1, h2⟩
        exact ⟨hc1, hc2, orig, List.mem_cons_of_mem _ ho, h1, h2⟩
      · rintro ⟨hc1, hc2, orig, ho, h1, h2⟩
        rcases List.mem_cons.mp ho with rfl | ho'
        · exfalso
          have h1' : a < x := max_lt h1 hc1
          have h2' : x < b := lt_min h2 hc2
          exact hnab (lt_trans h1' h2')
        · exact ⟨hc1, hc2, orig, ho', h1, h2⟩
    · obtain ⟨h1, h2, h3, orig, horig, heq1, heq2⟩ := hBnd w hw
      exact ⟨h1, h2, h3, orig, List.mem_cons_of_mem _ horig, heq1, heq2⟩

/-- Two-pointer sweep finding the exact minimum of `f` over all open intervals in `domC` in
`O(|f| + |domC|)` time and `O(1)` extra space. -/
noncomputable def scanMinLoop (curS curB : ℝ) (f : List PWLPiece) (domC : List (ℝ × ℝ))
    (best : Option (ℝ × ℝ)) : TimeSpaceM (Option (ℝ × ℝ)) :=
  match domC with
  | [] => ⟨best, 1, 1⟩
  | (a, b) :: ds =>
    match f with
    | [] =>
      let m := (a + b) / 2
      let best1 := pickMinOpt m (curS * m + curB) best
      let mNext := scanMinLoop curS curB [] ds best1
      ⟨mNext.ret, 1 + mNext.time, max 1 mNext.space⟩
    | p :: ps =>
      if p.x ≤ a then
        let mNext := scanMinLoop p.slope p.intercept ps ((a, b) :: ds) best
        ⟨mNext.ret, 1 + mNext.time, max 1 mNext.space⟩
      else if p.x < b then
        let m := (a + p.x) / 2
        let best1 := pickMinOpt m (curS * m + curB) best
        let best2 := pickMinOpt p.x p.ptVal best1
        let mNext := scanMinLoop p.slope p.intercept ps ((p.x, b) :: ds) best2
        ⟨mNext.ret, 1 + mNext.time, max 1 mNext.space⟩
      else
        let m := (a + b) / 2
        let best1 := pickMinOpt m (curS * m + curB) best
        let mNext := scanMinLoop curS curB (p :: ps) ds best1
        ⟨mNext.ret, 1 + mNext.time, max 1 mNext.space⟩
termination_by f.length + domC.length

private theorem scanMinLoop_time_space (curS curB : ℝ) (f : List PWLPiece) (domC : List (ℝ × ℝ))
    (best : Option (ℝ × ℝ)) :
    (scanMinLoop curS curB f domC best).time ≤ f.length + domC.length + 1 ∧
    (scanMinLoop curS curB f domC best).space ≤ 1 := by
  fun_induction scanMinLoop curS curB f domC best with
  | case1 => simp
  | case2 curS curB best a b ds m best1 mNext ih =>
    obtain ⟨h1, h2⟩ := ih; dsimp only [mNext, List.length_cons] at h1 h2 ⊢; omega
  | case3 curS curB best a b ds p ps hle mNext ih =>
    obtain ⟨h1, h2⟩ := ih; dsimp only [mNext, List.length_cons] at h1 h2 ⊢; omega
  | case4 curS curB best a b ds p ps hgt hlt m best1 best2 mNext ih =>
    obtain ⟨h1, h2⟩ := ih; dsimp only [mNext, List.length_cons] at h1 h2 ⊢; omega
  | case5 curS curB best a b ds p ps hgt hge m best1 mNext ih =>
    obtain ⟨h1, h2⟩ := ih; dsimp only [mNext, List.length_cons] at h1 h2 ⊢; omega

/-- Helper: `pickMinOpt` preserves soundness and achieves `≤ min candV bv`. -/
private theorem pickMinOpt_sound {P : ℝ → ℝ → Prop} {candX candV : ℝ} {best : Option (ℝ × ℝ)}
    (hCand : P candX candV)
    (hBest : ∀ bx bv, best = some (bx, bv) → P bx bv) :
    (∀ bx bv, pickMinOpt candX candV best = some (bx, bv) → P bx bv) ∧
    (∃ bx bv, pickMinOpt candX candV best = some (bx, bv) ∧ bv ≤ candV) ∧
    (∀ bx0 bv0, best = some (bx0, bv0) →
      ∃ bx bv, pickMinOpt candX candV best = some (bx, bv) ∧ bv ≤ bv0) := by
  cases best with
  | none =>
    refine ⟨fun bx bv h => by
        simp only [pickMinOpt, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact hCand,
      ⟨candX, candV, rfl, le_rfl⟩, fun _ _ h => by cases h⟩
  | some p =>
    rcases p with ⟨x0, v0⟩
    simp only [pickMinOpt]
    split_ifs with hlt
    · refine ⟨fun bx bv h => by cases h; exact hCand, ⟨candX, candV, rfl, le_rfl⟩,
        fun bx0 bv0 h => by cases h; exact ⟨candX, candV, rfl, le_of_lt hlt⟩⟩
    · refine ⟨fun bx bv h => by cases h; exact hBest x0 v0 rfl,
        ⟨x0, v0, rfl, not_lt.mp hlt⟩,
        fun bx0 bv0 h => by cases h; exact ⟨x0, v0, rfl, le_rfl⟩⟩

private theorem scanMinLoop_spec {yMid r cLo cHi : ℝ} {pts : List (ℝ × ℝ)}
    (hr : 0 < r) (hY : ∀ p ∈ pts, |p.2 - yMid| < r)
    (curS curB : ℝ) (f : List PWLPiece) (domC : List (ℝ × ℝ))
    (best : Option (ℝ × ℝ)) (lb : ℝ)
    (hEval : ∀ t, lb < t → PWLFunc.evalFrom curS curB f t = envF yMid r pts t)
    (hDomLb : ∀ iv ∈ domC, lb ≤ iv.1)
    (hDomBnd : ∀ iv ∈ domC, cLo ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ cHi)
    (hDomOpen : ∀ iv ∈ domC, ∀ t, iv.1 < t → t < iv.2 → inActiveDomain pts r t)
    (hDomPair : List.Pairwise (fun a b => a.2 ≤ b.1) domC)
    (hBestSound : ∀ bx bv, best = some (bx, bv) →
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx)
    (hLeftCov : ∀ iv ∈ domC, inActiveDomain pts r iv.1 →
      ∃ bx bv, best = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.1)
    (hRightCov : ∀ iv ∈ domC, inActiveDomain pts r iv.2 →
      ∃ bx bv, best = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.2) :
    let res := (scanMinLoop curS curB f domC best).ret
    (∀ bx bv, res = some (bx, bv) →
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx) ∧
    (∀ bx0 bv0, best = some (bx0, bv0) → ∃ bx bv, res = some (bx, bv) ∧ bv ≤ bv0) ∧
    (∀ iv ∈ domC, ∀ x, iv.1 < x → x < iv.2 →
      ∃ bx bv, res = some (bx, bv) ∧ bv ≤ envF yMid r pts x) := by
  -- Helper: on any open `(u, v)` where `envF = s * t + d`, midpoint + endpoints suffice.
  have hPieceMin : ∀ (u v s d : ℝ) (bOpt : Option (ℝ × ℝ)),
      u < v →
      (∀ t, u < t → t < v → inActiveDomain pts r t) →
      (∀ t, u < t → t < v → envF yMid r pts t = s * t + d) →
      (∃ bx bv, bOpt = some (bx, bv) ∧ bv ≤ s * ((u + v) / 2) + d) →
      (inActiveDomain pts r u → ∃ bx bv, bOpt = some (bx, bv) ∧ bv ≤ envF yMid r pts u) →
      (inActiveDomain pts r v → ∃ bx bv, bOpt = some (bx, bv) ∧ bv ≤ envF yMid r pts v) →
      ∀ x, u < x → x < v → ∃ bx bv, bOpt = some (bx, bv) ∧ bv ≤ envF yMid r pts x := by
    intro u v s d bOpt huv hU hLin hMid hL hR x hx1 hx2
    rw [hLin x hx1 hx2]
    rcases lt_trichotomy s 0 with hsNeg | rfl | hsPos
    · obtain ⟨hInV, hValV⟩ := envF_right_limit_of_neg_slope hr huv hsNeg hY hU hLin
      obtain ⟨bx, bv, hb, hle⟩ := hR hInV
      exact ⟨bx, bv, hb, by nlinarith⟩
    · obtain ⟨bx, bv, hb, hle⟩ := hMid
      exact ⟨bx, bv, hb, by linarith⟩
    · obtain ⟨hInU, hValU⟩ := envF_left_limit_of_pos_slope hr huv hsPos hY hU hLin
      obtain ⟨bx, bv, hb, hle⟩ := hL hInU
      exact ⟨bx, bv, hb, by nlinarith⟩
  fun_induction scanMinLoop curS curB f domC best generalizing lb with
  | case1 curS curB f best =>
    exact ⟨hBestSound, fun bx0 bv0 h => ⟨bx0, bv0, h, le_rfl⟩, fun _ h => by cases h⟩
  | case2 curS curB best a b ds m best1 mNext ih =>
    obtain ⟨haLo, hab, hbHi⟩ := hDomBnd (a, b) List.mem_cons_self
    have hLbA : lb ≤ a := hDomLb (a, b) List.mem_cons_self
    have hLin : ∀ t, a < t → t < b → envF yMid r pts t = curS * t + curB := fun t ht1 _ => by
      have := hEval t (lt_of_le_of_lt hLbA ht1)
      simpa [PWLFunc.evalFrom_cons] using this.symm
    have hmIn : cLo ≤ m ∧ m ≤ cHi ∧ inActiveDomain pts r m ∧ curS * m + curB = envF yMid r pts m :=
      ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith,
       hDomOpen (a, b) List.mem_cons_self m (by dsimp only [m]; linarith)
         (by dsimp only [m]; linarith),
       (hLin m (by dsimp only [m]; linarith) (by dsimp only [m]; linarith)).symm⟩
    obtain ⟨hB1S, hB1Mid, hB1Mon⟩ := pickMinOpt_sound (P := fun bx bv =>
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx) hmIn hBestSound
    have hL1 : ∀ iv ∈ ds, inActiveDomain pts r iv.1 →
        ∃ bx bv, best1 = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.1 := fun iv hiv hU => by
      obtain ⟨bx0, bv0, h0, hle0⟩ := hLeftCov iv (List.mem_cons_of_mem _ hiv) hU
      obtain ⟨bx, bv, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      exact ⟨bx, bv, h1, le_trans hle1 hle0⟩
    have hR1 : ∀ iv ∈ ds, inActiveDomain pts r iv.2 →
        ∃ bx bv, best1 = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.2 := fun iv hiv hU => by
      obtain ⟨bx0, bv0, h0, hle0⟩ := hRightCov iv (List.mem_cons_of_mem _ hiv) hU
      obtain ⟨bx, bv, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      exact ⟨bx, bv, h1, le_trans hle1 hle0⟩
    obtain ⟨hS, hMon, hCov⟩ := ih lb hEval
      (fun iv hiv => hDomLb iv (List.mem_cons_of_mem _ hiv))
      (fun iv hiv => hDomBnd iv (List.mem_cons_of_mem _ hiv))
      (fun iv hiv => hDomOpen iv (List.mem_cons_of_mem _ hiv))
      (List.pairwise_cons.mp hDomPair).2 hB1S hL1 hR1
    refine ⟨hS, fun bx0 bv0 h0 => ?_, fun iv hiv x hx1 hx2 => ?_⟩
    · obtain ⟨bx1, bv1, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      obtain ⟨bx2, bv2, h2, hle2⟩ := hMon bx1 bv1 h1
      exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · obtain ⟨bx1, bv1, h1, hle1⟩ := hPieceMin a b curS curB best1 hab
          (hDomOpen (a, b) List.mem_cons_self) hLin hB1Mid
          (fun hU => by
            obtain ⟨bx0, bv0, h0, hle0⟩ := hLeftCov (a, b) List.mem_cons_self hU
            obtain ⟨bx, bv, hb, hle⟩ := hB1Mon bx0 bv0 h0
            exact ⟨bx, bv, hb, le_trans hle hle0⟩)
          (fun hU => by
            obtain ⟨bx0, bv0, h0, hle0⟩ := hRightCov (a, b) List.mem_cons_self hU
            obtain ⟨bx, bv, hb, hle⟩ := hB1Mon bx0 bv0 h0
            exact ⟨bx, bv, hb, le_trans hle hle0⟩)
          x hx1 hx2
        obtain ⟨bx2, bv2, h2, hle2⟩ := hMon bx1 bv1 h1
        exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
      · exact hCov iv hiv' x hx1 hx2
  | case3 curS curB best a b ds p ps hle mNext ih =>
    have hLbA : lb ≤ a := hDomLb (a, b) List.mem_cons_self
    have hEval' : ∀ t, a < t → PWLFunc.evalFrom p.slope p.intercept ps t = envF yMid r pts t := by
      intro t ht
      have h1 := hEval t (lt_of_le_of_lt hLbA ht)
      simp only [PWLFunc.evalFrom_cons, show ¬(t < p.x) by linarith,
        show t ≠ p.x by linarith, ↓reduceIte] at h1
      exact h1
    have hDomLb' : ∀ iv ∈ (a, b) :: ds, a ≤ iv.1 := by
      intro iv hiv
      rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact le_rfl
      · have hab := (hDomBnd (a, b) List.mem_cons_self).2.1
        have hbp := (List.pairwise_cons.mp hDomPair).1 iv hiv'
        linarith
    exact ih a hEval' hDomLb' hDomBnd hDomOpen hDomPair hBestSound hLeftCov hRightCov
  | case4 curS curB best a b ds p ps hgt hlt m best1 best2 mNext ih =>
    have haLtPx : a < p.x := not_le.mp hgt
    obtain ⟨haLo, hab, hbHi⟩ := hDomBnd (a, b) List.mem_cons_self
    have hLbA : lb ≤ a := hDomLb (a, b) List.mem_cons_self
    have hLin : ∀ t, a < t → t < p.x → envF yMid r pts t = curS * t + curB := fun t ht1 ht2 => by
      have h1 := hEval t (lt_of_le_of_lt hLbA ht1)
      simp only [PWLFunc.evalFrom_cons, ht2, ↓reduceIte] at h1
      exact h1.symm
    have hPxVal : p.ptVal = envF yMid r pts p.x := by
      have h1 := hEval p.x (lt_of_le_of_lt hLbA haLtPx)
      simpa [PWLFunc.evalFrom_cons, lt_irrefl] using h1
    have hmIn : cLo ≤ m ∧ m ≤ cHi ∧ inActiveDomain pts r m ∧ curS * m + curB = envF yMid r pts m :=
      ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith,
       hDomOpen (a, b) List.mem_cons_self m (by dsimp only [m]; linarith)
         (by dsimp only [m]; linarith),
       (hLin m (by dsimp only [m]; linarith) (by dsimp only [m]; linarith)).symm⟩
    have hPxIn : cLo ≤ p.x ∧ p.x ≤ cHi ∧ inActiveDomain pts r p.x ∧
        p.ptVal = envF yMid r pts p.x :=
      ⟨by linarith, by linarith, hDomOpen (a, b) List.mem_cons_self p.x haLtPx hlt, hPxVal⟩
    obtain ⟨hB1S, hB1Mid, hB1Mon⟩ := pickMinOpt_sound (P := fun bx bv =>
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx) hmIn hBestSound
    obtain ⟨hB2S, hB2Px, hB2Mon⟩ := pickMinOpt_sound (P := fun bx bv =>
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx) hPxIn hB1S
    have hB02Mon : ∀ bx0 bv0, best = some (bx0, bv0) →
        ∃ bx bv, best2 = some (bx, bv) ∧ bv ≤ bv0 := fun bx0 bv0 h0 => by
      obtain ⟨bx1, bv1, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      obtain ⟨bx2, bv2, h2, hle2⟩ := hB2Mon bx1 bv1 h1
      exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
    have hEval' : ∀ t, p.x < t → PWLFunc.evalFrom p.slope p.intercept ps t = envF yMid r pts t := by
      intro t ht
      have h1 := hEval t (lt_of_le_of_lt hLbA (lt_trans haLtPx ht))
      simp only [PWLFunc.evalFrom_cons, show ¬(t < p.x) by linarith,
        show t ≠ p.x by linarith, ↓reduceIte] at h1
      exact h1
    have hDomLb' : ∀ iv ∈ (p.x, b) :: ds, p.x ≤ iv.1 := by
      intro iv hiv
      rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact le_rfl
      · have hbp := (List.pairwise_cons.mp hDomPair).1 iv hiv'
        linarith
    have hDomBnd' : ∀ iv ∈ (p.x, b) :: ds, cLo ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ cHi := by
      intro iv hiv
      rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact ⟨by linarith, hlt, hbHi⟩
      · exact hDomBnd iv (List.mem_cons_of_mem _ hiv')
    have hDomOpen' : ∀ iv ∈ (p.x, b) :: ds, ∀ t, iv.1 < t → t < iv.2 → inActiveDomain pts r t := by
      intro iv hiv t ht1 ht2
      rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact hDomOpen (a, b) List.mem_cons_self t (lt_trans haLtPx ht1) ht2
      · exact hDomOpen iv (List.mem_cons_of_mem _ hiv') t ht1 ht2
    have hDomPair' : List.Pairwise (fun x y => x.2 ≤ y.1) ((p.x, b) :: ds) :=
      List.pairwise_cons.mpr
        ⟨(List.pairwise_cons.mp hDomPair).1, (List.pairwise_cons.mp hDomPair).2⟩
    have hL2 : ∀ iv ∈ (p.x, b) :: ds, inActiveDomain pts r iv.1 →
        ∃ bx bv, best2 = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.1 := by
      intro iv hiv hU
      rcases List.mem_cons.mp hiv with rfl | hiv'
      · obtain ⟨bx, bv, hb, hle⟩ := hB2Px
        exact ⟨bx, bv, hb, by rwa [← hPxVal]⟩
      · obtain ⟨bx0, bv0, h0, hle0⟩ := hLeftCov iv (List.mem_cons_of_mem _ hiv') hU
        obtain ⟨bx, bv, h2, hle2⟩ := hB02Mon bx0 bv0 h0
        exact ⟨bx, bv, h2, le_trans hle2 hle0⟩
    have hR2 : ∀ iv ∈ (p.x, b) :: ds, inActiveDomain pts r iv.2 →
        ∃ bx bv, best2 = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.2 := by
      intro iv hiv hU
      rcases List.mem_cons.mp hiv with rfl | hiv'
      · obtain ⟨bx0, bv0, h0, hle0⟩ := hRightCov (a, b) List.mem_cons_self hU
        obtain ⟨bx, bv, h2, hle2⟩ := hB02Mon bx0 bv0 h0
        exact ⟨bx, bv, h2, le_trans hle2 hle0⟩
      · obtain ⟨bx0, bv0, h0, hle0⟩ := hRightCov iv (List.mem_cons_of_mem _ hiv') hU
        obtain ⟨bx, bv, h2, hle2⟩ := hB02Mon bx0 bv0 h0
        exact ⟨bx, bv, h2, le_trans hle2 hle0⟩
    obtain ⟨hS, hMon, hCov⟩ := ih p.x hEval' hDomLb' hDomBnd' hDomOpen' hDomPair' hB2S hL2 hR2
    refine ⟨hS, fun bx0 bv0 h0 => ?_, fun iv hiv x hx1 hx2 => ?_⟩
    · obtain ⟨bx2, bv2, h2, hle2⟩ := hB02Mon bx0 bv0 h0
      obtain ⟨bx3, bv3, h3, hle3⟩ := hMon bx2 bv2 h2
      exact ⟨bx3, bv3, h3, le_trans hle3 hle2⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · rcases lt_trichotomy x p.x with hxp | rfl | hpx
        · obtain ⟨bx1, bv1, h1, hle1⟩ := hPieceMin a p.x curS curB best2 haLtPx
            (fun t ht1 ht2 => hDomOpen (a, b) List.mem_cons_self t ht1 (lt_trans ht2 hlt))
            hLin
            (by
              obtain ⟨bxm, bvm, hm, hlem⟩ := hB1Mid
              obtain ⟨bx2, bv2, h2, hle2⟩ := hB2Mon bxm bvm hm
              exact ⟨bx2, bv2, h2, le_trans hle2 hlem⟩)
            (fun hU => by
              obtain ⟨bx0, bv0, h0, hle0⟩ := hLeftCov (a, b) List.mem_cons_self hU
              obtain ⟨bx2, bv2, h2, hle2⟩ := hB02Mon bx0 bv0 h0
              exact ⟨bx2, bv2, h2, le_trans hle2 hle0⟩)
            (fun _ => by
              obtain ⟨bx2, bv2, h2, hle2⟩ := hB2Px
              exact ⟨bx2, bv2, h2, by rwa [← hPxVal]⟩)
            x hx1 hxp
          obtain ⟨bx3, bv3, h3, hle3⟩ := hMon bx1 bv1 h1
          exact ⟨bx3, bv3, h3, le_trans hle3 hle1⟩
        · obtain ⟨bx2, bv2, h2, hle2⟩ := hB2Px
          obtain ⟨bx3, bv3, h3, hle3⟩ := hMon bx2 bv2 h2
          exact ⟨bx3, bv3, h3, by rw [← hPxVal]; exact le_trans hle3 hle2⟩
        · exact hCov (p.x, b) List.mem_cons_self x hpx hx2
      · exact hCov iv (List.mem_cons_of_mem _ hiv') x hx1 hx2
  | case5 curS curB best a b ds p ps hgt hge m best1 mNext ih =>
    obtain ⟨haLo, hab, hbHi⟩ := hDomBnd (a, b) List.mem_cons_self
    have hLbA : lb ≤ a := hDomLb (a, b) List.mem_cons_self
    have hbLePx : b ≤ p.x := not_lt.mp hge
    have hLin : ∀ t, a < t → t < b → envF yMid r pts t = curS * t + curB := fun t ht1 ht2 => by
      have h1 := hEval t (lt_of_le_of_lt hLbA ht1)
      simp only [PWLFunc.evalFrom_cons, show t < p.x by linarith, ↓reduceIte]
        at h1
      exact h1.symm
    have hmIn : cLo ≤ m ∧ m ≤ cHi ∧ inActiveDomain pts r m ∧ curS * m + curB = envF yMid r pts m :=
      ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith,
       hDomOpen (a, b) List.mem_cons_self m (by dsimp only [m]; linarith)
         (by dsimp only [m]; linarith),
       (hLin m (by dsimp only [m]; linarith) (by dsimp only [m]; linarith)).symm⟩
    obtain ⟨hB1S, hB1Mid, hB1Mon⟩ := pickMinOpt_sound (P := fun bx bv =>
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx) hmIn hBestSound
    have hL1 : ∀ iv ∈ ds, inActiveDomain pts r iv.1 →
        ∃ bx bv, best1 = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.1 := fun iv hiv hU => by
      obtain ⟨bx0, bv0, h0, hle0⟩ := hLeftCov iv (List.mem_cons_of_mem _ hiv) hU
      obtain ⟨bx, bv, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      exact ⟨bx, bv, h1, le_trans hle1 hle0⟩
    have hR1 : ∀ iv ∈ ds, inActiveDomain pts r iv.2 →
        ∃ bx bv, best1 = some (bx, bv) ∧ bv ≤ envF yMid r pts iv.2 := fun iv hiv hU => by
      obtain ⟨bx0, bv0, h0, hle0⟩ := hRightCov iv (List.mem_cons_of_mem _ hiv) hU
      obtain ⟨bx, bv, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      exact ⟨bx, bv, h1, le_trans hle1 hle0⟩
    obtain ⟨hS, hMon, hCov⟩ := ih lb hEval
      (fun iv hiv => hDomLb iv (List.mem_cons_of_mem _ hiv))
      (fun iv hiv => hDomBnd iv (List.mem_cons_of_mem _ hiv))
      (fun iv hiv => hDomOpen iv (List.mem_cons_of_mem _ hiv))
      (List.pairwise_cons.mp hDomPair).2 hB1S hL1 hR1
    refine ⟨hS, fun bx0 bv0 h0 => ?_, fun iv hiv x hx1 hx2 => ?_⟩
    · obtain ⟨bx1, bv1, h1, hle1⟩ := hB1Mon bx0 bv0 h0
      obtain ⟨bx2, bv2, h2, hle2⟩ := hMon bx1 bv1 h1
      exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · obtain ⟨bx1, bv1, h1, hle1⟩ := hPieceMin a b curS curB best1 hab
          (hDomOpen (a, b) List.mem_cons_self) hLin hB1Mid
          (fun hU => by
            obtain ⟨bx0, bv0, h0, hle0⟩ := hLeftCov (a, b) List.mem_cons_self hU
            obtain ⟨bx, bv, hb, hle⟩ := hB1Mon bx0 bv0 h0
            exact ⟨bx, bv, hb, le_trans hle hle0⟩)
          (fun hU => by
            obtain ⟨bx0, bv0, h0, hle0⟩ := hRightCov (a, b) List.mem_cons_self hU
            obtain ⟨bx, bv, hb, hle⟩ := hB1Mon bx0 bv0 h0
            exact ⟨bx, bv, hb, le_trans hle hle0⟩)
          x hx1 hx2
        obtain ⟨bx2, bv2, h2, hle2⟩ := hMon bx1 bv1 h1
        exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
      · exact hCov iv hiv' x hx1 hx2

/-- Minimize explicit piecewise-linear `f` over `[cLo, cHi] ∩ U` (where `dom` is the disjoint sorted
open-interval union of `U`) in `O(|f| + |dom|)` time and `O(|dom|)` space. -/
noncomputable def minValidF (f : List PWLPiece) (dom : List (ℝ × ℝ)) (cLo cHi : ℝ) :
    TimeSpaceM (Option (ℝ × ℝ)) := do
  let inLo ← memOpenDom dom cLo
  let best0 ←
    if inLo then do
      let vLo ← evalPWLAt 0 0 f cLo
      pure (some (cLo, vLo))
    else
      pure none
  let inHi ← memOpenDom dom cHi
  let best1 ←
    if inHi then do
      let vHi ← evalPWLAt 0 0 f cHi
      pure (pickMinOpt cHi vHi best0)
    else
      pure best0
  let domC ← clipOpenDom dom cLo cHi
  TimeSpaceM.withSpace (domC.length + 2) (scanMinLoop 0 0 f domC best1)

/-- Exact correctness and optimality of `minValidF` over all `x ∈ [cLo, cHi] ∩ inActiveDomain`. -/
theorem minValidF_spec {yMid r cLo cHi : ℝ} {pts : List (ℝ × ℝ)} {f : List PWLPiece}
    {dom : List (ℝ × ℝ)}
    (hr : 0 < r) (hc : cLo ≤ cHi)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r)
    (hFEval : ∀ t, PWLFunc.eval f t = envF yMid r pts t)
    (hDomMem : ∀ x, (∃ iv ∈ dom, iv.1 < x ∧ x < iv.2) ↔ inActiveDomain pts r x)
    (hDomPos : ∀ iv ∈ dom, iv.1 < iv.2)
    (hDomPair : List.Pairwise (fun a b => a.2 ≤ b.1) dom) :
    let res := (minValidF f dom cLo cHi).ret
    (∀ bx bv, res = some (bx, bv) →
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx) ∧
    (∀ x, cLo ≤ x → x ≤ cHi → inActiveDomain pts r x →
      ∃ bx bv, res = some (bx, bv) ∧ bv ≤ envF yMid r pts x) := by
  -- Disjoint open intervals never contain their own endpoints.
  have hNotEndL : ∀ iv ∈ dom, ¬ inActiveDomain pts r iv.1 := fun iv hiv hIn => by
    obtain ⟨w, hw, h1, h2⟩ := (hDomMem iv.1).mpr hIn
    have hAux : ∀ l : List (ℝ × ℝ), List.Pairwise (fun a b => a.2 ≤ b.1) l →
        (∀ z ∈ l, z.1 < z.2) →
        ∀ u ∈ l, ∀ v ∈ l, ¬(v.1 < u.1 ∧ u.1 < v.2) := by
      intro l hl hpos u hu v hv ⟨hvu1, hvu2⟩
      induction l with
      | nil => cases hu
      | cons a as ih =>
        have hHead := (List.pairwise_cons.mp hl).1
        have hTail := (List.pairwise_cons.mp hl).2
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact lt_irrefl _ hvu1
          · have h1' := hHead v hv'
            have h2' := hpos u List.mem_cons_self
            linarith
        · rcases List.mem_cons.mp hv with rfl | hv'
          · have h1' := hHead u hu'
            linarith
          · exact ih hTail (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hu' hv'
    exact hAux dom hDomPair hDomPos iv hiv w hw ⟨h1, h2⟩
  have hNotEndR : ∀ iv ∈ dom, ¬ inActiveDomain pts r iv.2 := fun iv hiv hIn => by
    obtain ⟨w, hw, h1, h2⟩ := (hDomMem iv.2).mpr hIn
    have hAux : ∀ l : List (ℝ × ℝ), List.Pairwise (fun a b => a.2 ≤ b.1) l →
        (∀ z ∈ l, z.1 < z.2) →
        ∀ u ∈ l, ∀ v ∈ l, ¬(v.1 < u.2 ∧ u.2 < v.2) := by
      intro l hl hpos u hu v hv ⟨hvu1, hvu2⟩
      induction l with
      | nil => cases hu
      | cons a as ih =>
        have hHead := (List.pairwise_cons.mp hl).1
        have hTail := (List.pairwise_cons.mp hl).2
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact lt_irrefl _ hvu2
          · have h1' := hHead v hv'
            linarith
        · rcases List.mem_cons.mp hv with rfl | hv'
          · have h1' := hHead u hu'
            have h2' := hpos u (List.mem_cons_of_mem _ hu')
            linarith
          · exact ih hTail (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hu' hv'
    exact hAux dom hDomPair hDomPos iv hiv w hw ⟨h1, h2⟩
  set inLo := (memOpenDom dom cLo).ret
  have hinLo : inLo = true ↔ inActiveDomain pts r cLo :=
    (memOpenDom_spec dom cLo).1.trans (hDomMem cLo)
  set best0 : Option (ℝ × ℝ) :=
    if inLo then some (cLo, (evalPWLAt 0 0 f cLo).ret) else none
  have hB0Sound : ∀ bx bv, best0 = some (bx, bv) →
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx := by
    intro bx bv hb
    dsimp only [best0] at hb
    split_ifs at hb with h
    cases hb
    exact ⟨le_rfl, hc, hinLo.mp h, by rw [(evalPWLAt_spec 0 0 f cLo).1]; exact hFEval cLo⟩
  have hB0Lo : inActiveDomain pts r cLo →
      ∃ bx bv, best0 = some (bx, bv) ∧ bv ≤ envF yMid r pts cLo := by
    intro hU
    have hT : inLo = true := hinLo.mpr hU
    refine ⟨cLo, (evalPWLAt 0 0 f cLo).ret, by simp [best0, hT], ?_⟩
    rw [(evalPWLAt_spec 0 0 f cLo).1]
    exact le_of_eq (hFEval cLo)
  set inHi := (memOpenDom dom cHi).ret
  have hinHi : inHi = true ↔ inActiveDomain pts r cHi :=
    (memOpenDom_spec dom cHi).1.trans (hDomMem cHi)
  set best1 : Option (ℝ × ℝ) :=
    if inHi then pickMinOpt cHi (evalPWLAt 0 0 f cHi).ret best0 else best0
  have hB1Sound : ∀ bx bv, best1 = some (bx, bv) →
      cLo ≤ bx ∧ bx ≤ cHi ∧ inActiveDomain pts r bx ∧ bv = envF yMid r pts bx := by
    intro bx bv hb
    dsimp only [best1] at hb
    split_ifs at hb with h
    · have hCand : cLo ≤ cHi ∧ cHi ≤ cHi ∧ inActiveDomain pts r cHi ∧
          (evalPWLAt 0 0 f cHi).ret = envF yMid r pts cHi :=
        ⟨hc, le_rfl, hinHi.mp h, by rw [(evalPWLAt_spec 0 0 f cHi).1]; exact hFEval cHi⟩
      exact (pickMinOpt_sound (P := fun x v =>
        cLo ≤ x ∧ x ≤ cHi ∧ inActiveDomain pts r x ∧ v = envF yMid r pts x)
        hCand hB0Sound).1 bx bv hb
    · exact hB0Sound bx bv hb
  have hB1Lo : inActiveDomain pts r cLo →
      ∃ bx bv, best1 = some (bx, bv) ∧ bv ≤ envF yMid r pts cLo := by
    intro hU
    obtain ⟨bx0, bv0, h0, hle0⟩ := hB0Lo hU
    dsimp only [best1]
    split_ifs with h
    · have hCand : cLo ≤ cHi ∧ cHi ≤ cHi ∧ inActiveDomain pts r cHi ∧
          (evalPWLAt 0 0 f cHi).ret = envF yMid r pts cHi :=
        ⟨hc, le_rfl, hinHi.mp h, by rw [(evalPWLAt_spec 0 0 f cHi).1]; exact hFEval cHi⟩
      obtain ⟨bx, bv, h1, hle1⟩ := (pickMinOpt_sound (P := fun x v =>
        cLo ≤ x ∧ x ≤ cHi ∧ inActiveDomain pts r x ∧ v = envF yMid r pts x)
        hCand hB0Sound).2.2 bx0 bv0 h0
      exact ⟨bx, bv, h1, le_trans hle1 hle0⟩
    · exact ⟨bx0, bv0, h0, hle0⟩
  have hB1Hi : inActiveDomain pts r cHi →
      ∃ bx bv, best1 = some (bx, bv) ∧ bv ≤ envF yMid r pts cHi := by
    intro hU
    have hT : inHi = true := hinHi.mpr hU
    dsimp only [best1]
    simp only [hT, ↓reduceIte]
    have hCand : cLo ≤ cHi ∧ cHi ≤ cHi ∧ inActiveDomain pts r cHi ∧
        (evalPWLAt 0 0 f cHi).ret = envF yMid r pts cHi :=
      ⟨hc, le_rfl, hU, by rw [(evalPWLAt_spec 0 0 f cHi).1]; exact hFEval cHi⟩
    obtain ⟨bx, bv, h1, hle1⟩ := (pickMinOpt_sound (P := fun x v =>
      cLo ≤ x ∧ x ≤ cHi ∧ inActiveDomain pts r x ∧ v = envF yMid r pts x)
      hCand hB0Sound).2.1
    exact ⟨bx, bv, h1, by rw [(evalPWLAt_spec 0 0 f cHi).1] at hle1; rwa [← hFEval cHi]⟩
  obtain ⟨hClipMem, hClipBnd, hClipPair, _, _, _⟩ := clipOpenDom_spec dom cLo cHi hDomPair
  set domC := (clipOpenDom dom cLo cHi).ret
  have hRetEq : (minValidF f dom cLo cHi).ret = (scanMinLoop 0 0 f domC best1).ret := by
    cases hLo : (memOpenDom dom cLo).ret <;> cases hHi : (memOpenDom dom cHi).ret <;>
      simp [minValidF, best1, best0, inLo, inHi, domC, hLo, hHi]
  obtain ⟨hS, hMon, hCov⟩ := scanMinLoop_spec hr hY 0 0 f domC best1 (cLo - 1)
    (fun t _ => hFEval t)
    (fun iv hiv => by linarith [(hClipBnd iv hiv).1])
    (fun iv hiv => ⟨(hClipBnd iv hiv).1, (hClipBnd iv hiv).2.1, (hClipBnd iv hiv).2.2.1⟩)
    (fun iv hiv t ht1 ht2 => (hDomMem t).mp ((hClipMem t).mp ⟨iv, hiv, ht1, ht2⟩).2.2)
    hClipPair hB1Sound
    (fun iv hiv hU => by
      obtain ⟨orig, horig, heq1, _⟩ := (hClipBnd iv hiv).2.2.2
      rw [heq1] at hU ⊢
      rcases max_choice orig.1 cLo with hm | hm
      · rw [hm] at hU; exact absurd hU (hNotEndL orig horig)
      · rw [hm] at hU ⊢; exact hB1Lo hU)
    (fun iv hiv hU => by
      obtain ⟨orig, horig, _, heq2⟩ := (hClipBnd iv hiv).2.2.2
      rw [heq2] at hU ⊢
      rcases min_choice orig.2 cHi with hm | hm
      · rw [hm] at hU; exact absurd hU (hNotEndR orig horig)
      · rw [hm] at hU ⊢; exact hB1Hi hU)
  rw [hRetEq]
  refine ⟨hS, fun x hx1 hx2 hU => ?_⟩
  by_cases hEqLo : x = cLo
  · subst hEqLo
    obtain ⟨bx1, bv1, h1, hle1⟩ := hB1Lo hU
    obtain ⟨bx2, bv2, h2, hle2⟩ := hMon bx1 bv1 h1
    exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
  · by_cases hEqHi : x = cHi
    · subst hEqHi
      obtain ⟨bx1, bv1, h1, hle1⟩ := hB1Hi hU
      obtain ⟨bx2, bv2, h2, hle2⟩ := hMon bx1 bv1 h1
      exact ⟨bx2, bv2, h2, le_trans hle2 hle1⟩
    · have hxOpen : cLo < x ∧ x < cHi :=
        ⟨lt_of_le_of_ne hx1 (Ne.symm hEqLo), lt_of_le_of_ne hx2 hEqHi⟩
      obtain ⟨iv, hiv, h1, h2⟩ := (hClipMem x).mpr ⟨hxOpen.1, hxOpen.2, (hDomMem x).mpr hU⟩
      exact hCov iv hiv x h1 h2

/-- Time bound for `minValidF`: `≤ 3 * f.length + 4 * dom.length + 6`. -/
theorem minValidF_time (f : List PWLPiece) (dom : List (ℝ × ℝ)) (cLo cHi : ℝ)
    (hPair : List.Pairwise (fun a b => a.2 ≤ b.1) dom) :
    (minValidF f dom cLo cHi).time ≤ 3 * f.length + 4 * dom.length + 6 := by
  have hM1 := (memOpenDom_spec dom cLo).2.1
  have hM2 := (memOpenDom_spec dom cHi).2.1
  have hE1 := (evalPWLAt_spec 0 0 f cLo).2.1
  have hE2 := (evalPWLAt_spec 0 0 f cHi).2.1
  have hCl := clipOpenDom_spec dom cLo cHi hPair
  have hClLen := hCl.2.2.2.1
  have hClT := hCl.2.2.2.2.1
  have hSc : ∀ b, (scanMinLoop 0 0 f (clipOpenDom dom cLo cHi).ret b).time ≤
      f.length + (clipOpenDom dom cLo cHi).ret.length + 1 :=
    fun b => (scanMinLoop_time_space 0 0 f _ b).1
  cases hLo : (memOpenDom dom cLo).ret <;> cases hHi : (memOpenDom dom cHi).ret
  · have := hSc none
    simp only [minValidF, hLo, hHi, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.time_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.time_withSpace]
    omega
  · have := hSc (pickMinOpt cHi (evalPWLAt 0 0 f cHi).ret none)
    simp only [minValidF, hLo, hHi, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.time_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.time_withSpace]
    omega
  · have := hSc (some (cLo, (evalPWLAt 0 0 f cLo).ret))
    simp only [minValidF, hLo, hHi, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.time_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.time_withSpace]
    omega
  · have := hSc (pickMinOpt cHi (evalPWLAt 0 0 f cHi).ret (some (cLo, (evalPWLAt 0 0 f cLo).ret)))
    simp only [minValidF, hLo, hHi, ↓reduceIte, TimeSpaceM.time_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.time_withSpace]
    omega

/-- Space bound for `minValidF`: `≤ dom.length + 3`. -/
theorem minValidF_space (f : List PWLPiece) (dom : List (ℝ × ℝ)) (cLo cHi : ℝ)
    (hPair : List.Pairwise (fun a b => a.2 ≤ b.1) dom) :
    (minValidF f dom cLo cHi).space ≤ dom.length + 3 := by
  have hM1 := (memOpenDom_spec dom cLo).2.2
  have hM2 := (memOpenDom_spec dom cHi).2.2
  have hE1 := (evalPWLAt_spec 0 0 f cLo).2.2
  have hE2 := (evalPWLAt_spec 0 0 f cHi).2.2
  have hCl := clipOpenDom_spec dom cLo cHi hPair
  have hClLen := hCl.2.2.2.1
  have hClS := hCl.2.2.2.2.2
  have hSc : ∀ b, (scanMinLoop 0 0 f (clipOpenDom dom cLo cHi).ret b).space ≤ 1 :=
    fun b => (scanMinLoop_time_space 0 0 f _ b).2
  cases hLo : (memOpenDom dom cLo).ret <;> cases hHi : (memOpenDom dom cHi).ret
  · have := hSc none
    simp only [minValidF, hLo, hHi, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.space_pure, TimeSpaceM.space_withSpace]
    omega
  · have := hSc (pickMinOpt cHi (evalPWLAt 0 0 f cHi).ret none)
    simp only [minValidF, hLo, hHi, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.space_pure, TimeSpaceM.space_withSpace]
    omega
  · have := hSc (some (cLo, (evalPWLAt 0 0 f cLo).ret))
    simp only [minValidF, hLo, hHi, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.space_pure, TimeSpaceM.space_withSpace]
    omega
  · have := hSc (pickMinOpt cHi (evalPWLAt 0 0 f cHi).ret (some (cLo, (evalPWLAt 0 0 f cLo).ret)))
    simp only [minValidF, hLo, hHi, ↓reduceIte, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.space_pure, TimeSpaceM.space_withSpace]
    omega

end Papers.arxiv_1811_06217

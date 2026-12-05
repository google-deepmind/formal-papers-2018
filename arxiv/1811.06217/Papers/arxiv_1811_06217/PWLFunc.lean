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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Upper Envelopes and Explicit Piecewise-Linear Functions

This module defines the Section 3 point functions (`fPoint`, `gPoint`, `hPoint`) and exact upper
envelopes (`envF`, `envG`, `envH`) of Sang Won Bae, Arpita Baral, and Priya Ranjan Sinha
Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"* (`arXiv:1811.06217`,
`main.tex:456–505`), together with an explicit piecewise-linear function representation
(`PWLPiece`, `PWLFunc.eval`) and an `O(|f1| + |f2|)`-time, `O(|f1| + |f2|)`-space pointwise
maximum merge (`PWLFunc.pwlMax`).

## Main definitions

* `fPoint`, `gPoint`, `hPoint`, `envF`, `envG`, `envH`: point functions and upper envelopes.
* `PWLPiece`, `PWLFunc.evalFrom`, `PWLFunc.eval`, `PWLFunc.StrictlySorted`: explicit
  piecewise-linear representation exact at every real coordinate `t : ℝ`.
* `PWLFunc.pwlMax`: linear-time pointwise maximum of two strictly sorted breakpoint lists.

## Main results

* `envF_eq_max_envG_envH`: `envF yMid r pts x = max (envG yMid r pts x) (envH yMid r pts x)`.
* `envF_lt_radius`: `envF yMid r pts x < r` whenever `0 < r`.
* `PWLFunc.pwlMax_spec`, `PWLFunc.pwlMax_time`, `PWLFunc.pwlMax_space`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Point Functions and Upper Envelopes `F`, `G`, `H` -/

/-- The point function `f_p(x)` on the horizontal center line `y = yMid` (`main.tex:458–462`). -/
@[expose] noncomputable def fPoint (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  if dist p (x, yMid) < r then dist p (x, yMid) else 0

/-- The horizontal component `g_p(x)` (`main.tex:496–499`). -/
@[expose] noncomputable def gPoint (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  if dist p (x, yMid) < r then |p.1 - x| else 0

/-- The vertical component `h_p(x)` (`main.tex:496–499`). -/
@[expose] noncomputable def hPoint (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  if dist p (x, yMid) < r then |p.2 - yMid| else 0

/-- Maximum of a list of reals floored at `0`. -/
@[expose] noncomputable def listMax0 (vals : List ℝ) : ℝ :=
  vals.foldl max 0

/-- Upper envelope `F(x) = max_{p ∈ pts} f_p(x)` (floored at `0`). -/
@[expose] noncomputable def envF (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  listMax0 (pts.map (fun p => fPoint yMid r p x))

/-- Upper envelope `G(x) = max_{p ∈ pts} g_p(x)` (floored at `0`). -/
@[expose] noncomputable def envG (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  listMax0 (pts.map (fun p => gPoint yMid r p x))

/-- Upper envelope `H(x) = max_{p ∈ pts} h_p(x)` (floored at `0`). -/
@[expose] noncomputable def envH (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  listMax0 (pts.map (fun p => hPoint yMid r p x))

/-- Explicit branch equation for `fPoint`. -/
theorem fPoint_eq_ite (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) :
    fPoint yMid r p x = if dist p (x, yMid) < r then dist p (x, yMid) else 0 := rfl

/-- Explicit branch equation for `gPoint`. -/
theorem gPoint_eq_ite (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) :
    gPoint yMid r p x = if dist p (x, yMid) < r then |p.1 - x| else 0 := rfl

/-- Explicit branch equation for `hPoint`. -/
theorem hPoint_eq_ite (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) :
    hPoint yMid r p x = if dist p (x, yMid) < r then |p.2 - yMid| else 0 := rfl

@[simp] theorem listMax0_nil : listMax0 [] = 0 := rfl

/-- Fold expansion for `listMax0`. -/
theorem listMax0_eq_foldl (vals : List ℝ) : listMax0 vals = vals.foldl max 0 := rfl

/-- Envelope `F` expressed via `listMax0`. -/
theorem envF_eq_listMax0 (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) :
    envF yMid r pts x = listMax0 (pts.map (fun p => fPoint yMid r p x)) := rfl

/-- Envelope `G` expressed via `listMax0`. -/
theorem envG_eq_listMax0 (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) :
    envG yMid r pts x = listMax0 (pts.map (fun p => gPoint yMid r p x)) := rfl

/-- Envelope `H` expressed via `listMax0`. -/
theorem envH_eq_listMax0 (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) :
    envH yMid r pts x = listMax0 (pts.map (fun p => hPoint yMid r p x)) := rfl

private theorem foldl_max_ge_init (acc : ℝ) (l : List ℝ) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons a t ih => exact le_trans (le_max_left _ _) (ih (max acc a))

private theorem foldl_max_ge_mem (acc : ℝ) (l : List ℝ) {v : ℝ} (hv : v ∈ l) :
    v ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => cases hv
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init _ _)
    · exact ih (max acc a) hv'

private theorem foldl_max_le_iff (acc : ℝ) (l : List ℝ) (M : ℝ) :
    l.foldl max acc ≤ M ↔ acc ≤ M ∧ ∀ v ∈ l, v ≤ M := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- `0 ≤ listMax0 vals`. -/
theorem listMax0_nonneg (vals : List ℝ) : 0 ≤ listMax0 vals :=
  foldl_max_ge_init 0 vals

/-- Every member of `vals` is `≤ listMax0 vals`. -/
theorem le_listMax0_of_mem {vals : List ℝ} {v : ℝ} (hv : v ∈ vals) : v ≤ listMax0 vals :=
  foldl_max_ge_mem 0 vals hv

/-- `listMax0 vals ≤ M` iff `0 ≤ M` and every element of `vals` is `≤ M`. -/
theorem listMax0_le_iff {vals : List ℝ} {M : ℝ} :
    listMax0 vals ≤ M ↔ 0 ≤ M ∧ ∀ v ∈ vals, v ≤ M :=
  foldl_max_le_iff 0 vals M

/-- `listMax0` of nonnegative values equals either `0` or some element of `vals`. -/
theorem listMax0_eq_zero_or_mem (vals : List ℝ) :
    listMax0 vals = 0 ∨ listMax0 vals ∈ vals := by
  have h : ∀ (acc : ℝ) (l : List ℝ), l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
    intro acc l
    induction l generalizing acc with
    | nil => exact Or.inl rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rcases ih (max acc a) with h1 | h2
      · rw [h1]
        rcases max_choice acc a with hm | hm
        · exact Or.inl hm
        · exact Or.inr (by simp [hm])
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  exact h 0 vals

/-- Pointwise decomposition `f_p(x) = max (g_p(x)) (h_p(x))`. -/
theorem fPoint_eq_max (yMid r : ℝ) (p : ℝ × ℝ) (x : ℝ) :
    fPoint yMid r p x = max (gPoint yMid r p x) (hPoint yMid r p x) := by
  simp only [fPoint, gPoint, hPoint]
  split_ifs with h
  · exact dist_prod_eq_max_abs p (x, yMid)
  · simp

/-- Envelope decomposition `F(x) = max (G(x)) (H(x))` (`main.tex:504–505`). -/
theorem envF_eq_max_envG_envH (yMid r : ℝ) (pts : List (ℝ × ℝ)) (x : ℝ) :
    envF yMid r pts x = max (envG yMid r pts x) (envH yMid r pts x) := by
  apply le_antisymm
  · rw [envF, listMax0_le_iff]
    refine ⟨le_trans (listMax0_nonneg _) (le_max_left _ _), fun v hv => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    rw [fPoint_eq_max]
    exact max_le_max (le_listMax0_of_mem (List.mem_map_of_mem hp))
      (le_listMax0_of_mem (List.mem_map_of_mem hp))
  · apply max_le
    · rw [envG, listMax0_le_iff]
      refine ⟨listMax0_nonneg _, fun v hv => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact le_trans (by rw [fPoint_eq_max]; exact le_max_left _ _)
        (le_listMax0_of_mem (List.mem_map_of_mem hp))
    · rw [envH, listMax0_le_iff]
      refine ⟨listMax0_nonneg _, fun v hv => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact le_trans (by rw [fPoint_eq_max]; exact le_max_right _ _)
        (le_listMax0_of_mem (List.mem_map_of_mem hp))

/-- Every value of `envF` is strictly less than `r` whenever `0 < r`. -/
theorem envF_lt_radius {yMid r : ℝ} (hr : 0 < r) (pts : List (ℝ × ℝ)) (x : ℝ) :
    envF yMid r pts x < r := by
  rcases listMax0_eq_zero_or_mem (pts.map (fun p => fPoint yMid r p x)) with h0 | hmem
  · rw [envF, h0]; exact hr
  · rw [envF]
    obtain ⟨p, _, hpEq⟩ := List.mem_map.mp hmem
    rw [← hpEq]
    simp only [fPoint]
    split_ifs with hlt
    · exact hlt
    · exact hr

/-! ### Explicit Piecewise-Linear Representation (`PWLPiece`) -/

/-- A breakpoint record for an explicit piecewise-linear function on `ℝ`: at `x`, the function
takes value `ptVal`; on the open interval immediately to the right of `x` (up to the next
breakpoint, or `+∞`), the function equals `slope * t + intercept`. -/
@[ext]
structure PWLPiece where
  /-- Breakpoint coordinate. -/
  x : ℝ
  /-- Exact function value at `x`. -/
  ptVal : ℝ
  /-- Slope on the open interval immediately to the right of `x`. -/
  slope : ℝ
  /-- Intercept on the open interval immediately to the right of `x`. -/
  intercept : ℝ

namespace PWLFunc

/-- Evaluate a breakpoint list given the active affine piece `(curS, curB)` to the left of the
first breakpoint. -/
@[expose] noncomputable def evalFrom (curS curB : ℝ) : List PWLPiece → ℝ → ℝ
  | [], t => curS * t + curB
  | p :: rest, t =>
    if t < p.x then curS * t + curB
    else if t = p.x then p.ptVal
    else evalFrom p.slope p.intercept rest t

/-- Evaluate an explicit piecewise-linear function on `ℝ` (identically `0` left of its first
breakpoint). -/
@[expose] noncomputable def eval (f : List PWLPiece) (t : ℝ) : ℝ :=
  evalFrom 0 0 f t

/-- Strict sortedness of breakpoints in `f`. -/
@[expose] def StrictlySorted : List PWLPiece → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.x < q.x ∧ StrictlySorted (q :: rest)

/-- All breakpoints in `f` lie strictly to the right of `x0`. -/
@[expose] def AllGt (x0 : ℝ) (f : List PWLPiece) : Prop :=
  ∀ p ∈ f, x0 < p.x

/-- The trailing affine piece after the last breakpoint is identically `0`. -/
@[expose] def EndsZero (curS curB : ℝ) : List PWLPiece → Prop
  | [] => curS = 0 ∧ curB = 0
  | p :: rest => EndsZero p.slope p.intercept rest

@[simp] theorem evalFrom_nil (curS curB t : ℝ) :
    evalFrom curS curB [] t = curS * t + curB := rfl

/-- Step equation for `evalFrom` on a cons list. -/
theorem evalFrom_cons (curS curB : ℝ) (p : PWLPiece) (rest : List PWLPiece) (t : ℝ) :
    evalFrom curS curB (p :: rest) t =
      if t < p.x then curS * t + curB
      else if t = p.x then p.ptVal
      else evalFrom p.slope p.intercept rest t := rfl

/-- Evaluation of `PWLFunc` from the zero left piece. -/
theorem eval_eq_evalFrom (f : List PWLPiece) (t : ℝ) :
    eval f t = evalFrom 0 0 f t := rfl

@[simp] theorem strictlySorted_nil : StrictlySorted [] := trivial

@[simp] theorem strictlySorted_singleton (p : PWLPiece) : StrictlySorted [p] := trivial

/-- Cons-cons characterization of `StrictlySorted`. -/
theorem strictlySorted_cons_cons_iff (p q : PWLPiece) (rest : List PWLPiece) :
    StrictlySorted (p :: q :: rest) ↔ p.x < q.x ∧ StrictlySorted (q :: rest) := Iff.rfl

/-- `StrictlySorted` implies `p.x < q.x` for every `q` in the tail. -/
theorem strictlySorted_tail_gt {p : PWLPiece} {rest : List PWLPiece}
    (hs : StrictlySorted (p :: rest)) : AllGt p.x rest := by
  induction rest generalizing p with
  | nil => intro _ h; cases h
  | cons q qs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hs.1
    · exact lt_trans hs.1 (ih hs.2 r hr')

/-- Combining two affine pieces `(s1, b1)` and `(s2, b2)` on `(x0, nextX)` for `pwlMax`. -/
noncomputable def combineOpenInterval (x0 nextX s1 b1 s2 b2 : ℝ) (after : List PWLPiece) :
    (ℝ × ℝ) × List PWLPiece :=
  if s1 = s2 then
    ((s1, max b1 b2), after)
  else
    let xC := (b2 - b1) / (s1 - s2)
    if x0 < xC ∧ xC < nextX then
      if s1 < s2 then
        ((s1, b1), ⟨xC, s1 * xC + b1, s2, b2⟩ :: after)
      else
        ((s2, b2), ⟨xC, s1 * xC + b1, s1, b1⟩ :: after)
    else if xC ≤ x0 then
      if s1 < s2 then ((s2, b2), after) else ((s1, b1), after)
    else
      if s1 < s2 then ((s1, b1), after) else ((s2, b2), after)

/-- Combining two affine pieces on the unbounded ray `(x0, +∞)`. -/
noncomputable def combineRay (x0 s1 b1 s2 b2 : ℝ) : (ℝ × ℝ) × List PWLPiece :=
  if s1 = s2 then
    ((s1, max b1 b2), [])
  else
    let xC := (b2 - b1) / (s1 - s2)
    if x0 < xC then
      if s1 < s2 then
        ((s1, b1), [⟨xC, s1 * xC + b1, s2, b2⟩])
      else
        ((s2, b2), [⟨xC, s1 * xC + b1, s1, b1⟩])
    else
      if s1 < s2 then ((s2, b2), []) else ((s1, b1), [])

private theorem combineOpenInterval_spec {x0 nextX s1 b1 s2 b2 : ℝ}
    {p0 : PWLPiece} {ps : List PWLPiece} (hp0 : p0.x = nextX) :
    let after := p0 :: ps
    let res := combineOpenInterval x0 nextX s1 b1 s2 b2 after
    (∀ t, x0 < t → t < nextX →
      evalFrom res.1.1 res.1.2 res.2 t = max (s1 * t + b1) (s2 * t + b2)) ∧
    (∀ t, nextX ≤ t →
      ∀ s' b', evalFrom res.1.1 res.1.2 res.2 t = evalFrom s' b' after t) ∧
    (AllGt x0 after → StrictlySorted after → AllGt x0 res.2 ∧ StrictlySorted res.2) ∧
    res.2.length ≤ after.length + 1 := by
  intro after
  have hLinear : ∀ {t : ℝ}, s1 ≠ s2 →
      (s1 * t + b1) - (s2 * t + b2) = (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) := by
    intro t hne
    have hne' : s1 - s2 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hne']
    ring
  dsimp only [combineOpenInterval]
  split_ifs with heq hcross hlt1 hle1 hlt2 hlt3
  · refine ⟨fun t _ ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ⟨h1, h2⟩, by simp⟩
    · subst heq
      simp only [after, evalFrom, hp0, ht2, ↓reduceIte, add_max]
    · simp only [after, evalFrom, hp0, show ¬(t < nextX) by linarith, ↓reduceIte]
  · set xC := (b2 - b1) / (s1 - s2)
    have hAt : s1 * xC + b1 = s2 * xC + b2 := by
      have h := hLinear (t := xC) heq; simp only [xC, sub_self, mul_zero] at h; linarith
    refine ⟨fun t _ ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ?_, by simp⟩
    · simp only [evalFrom]
      split_ifs with h1 h2
      · have hdiff := hLinear (t := t) heq
        have hpos : 0 < (s1 - s2) * (t - xC) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hlt1) (sub_neg.mpr h1)
        exact (max_eq_left (by linarith)).symm
      · subst h2; rw [hAt]; exact (max_self _).symm
      · have hgt : xC < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have hdiff := hLinear (t := t) heq
        have hneg : (s1 - s2) * (t - xC) < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr hlt1) (sub_pos.mpr hgt)
        simp only [after, evalFrom, hp0, ht2, ↓reduceIte]
        exact (max_eq_right (by linarith)).symm
    · simp only [after, evalFrom, hp0, show ¬(t < xC) by linarith, show t ≠ xC by linarith,
        show ¬(t < nextX) by linarith, ↓reduceIte]
    · refine ⟨fun r hr => ?_, ⟨by rw [hp0]; exact hcross.2, h2⟩⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hcross.1
      · exact h1 r hr'
  · set xC := (b2 - b1) / (s1 - s2)
    have hs21 : s2 < s1 := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq)
    have hAt : s1 * xC + b1 = s2 * xC + b2 := by
      have h := hLinear (t := xC) heq; simp only [xC, sub_self, mul_zero] at h; linarith
    refine ⟨fun t _ ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ?_, by simp⟩
    · simp only [evalFrom]
      split_ifs with h1 h2
      · have hdiff := hLinear (t := t) heq
        have hneg : (s1 - s2) * (t - xC) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hs21) (sub_neg.mpr h1)
        exact (max_eq_right (by linarith)).symm
      · subst h2; exact (max_eq_left (by linarith)).symm
      · have hgt : xC < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have hdiff := hLinear (t := t) heq
        have hpos : 0 < (s1 - s2) * (t - xC) := mul_pos (sub_pos.mpr hs21) (sub_pos.mpr hgt)
        simp only [after, evalFrom, hp0, ht2, ↓reduceIte]
        exact (max_eq_left (by linarith)).symm
    · simp only [after, evalFrom, hp0, show ¬(t < xC) by linarith, show t ≠ xC by linarith,
        show ¬(t < nextX) by linarith, ↓reduceIte]
    · refine ⟨fun r hr => ?_, ⟨by rw [hp0]; exact hcross.2, h2⟩⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hcross.1
      · exact h1 r hr'
  · refine ⟨fun t ht1 ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ⟨h1, h2⟩, by simp⟩
    · have hdiff := hLinear (t := t) heq
      have hneg : (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hlt2) (by linarith)
      simp only [after, evalFrom, hp0, ht2, ↓reduceIte]
      exact (max_eq_right (by linarith)).symm
    · simp only [after, evalFrom, hp0, show ¬(t < nextX) by linarith, ↓reduceIte]
  · have hs21 : s2 < s1 := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm heq)
    refine ⟨fun t ht1 ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ⟨h1, h2⟩, by simp⟩
    · have hdiff := hLinear (t := t) heq
      have hpos : 0 < (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) :=
        mul_pos (sub_pos.mpr hs21) (by linarith)
      simp only [after, evalFrom, hp0, ht2, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · simp only [after, evalFrom, hp0, show ¬(t < nextX) by linarith, ↓reduceIte]
  · have hge : nextX ≤ (b2 - b1) / (s1 - s2) :=
      not_lt.mp (fun hlt => hcross ⟨not_le.mp hle1, hlt⟩)
    refine ⟨fun t _ ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ⟨h1, h2⟩, by simp⟩
    · have hdiff := hLinear (t := t) heq
      have hpos : 0 < (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hlt3) (by linarith)
      simp only [after, evalFrom, hp0, ht2, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · simp only [after, evalFrom, hp0, show ¬(t < nextX) by linarith, ↓reduceIte]
  · have hs21 : s2 < s1 := lt_of_le_of_ne (not_lt.mp hlt3) (Ne.symm heq)
    have hge : nextX ≤ (b2 - b1) / (s1 - s2) :=
      not_lt.mp (fun hlt => hcross ⟨not_le.mp hle1, hlt⟩)
    refine ⟨fun t _ ht2 => ?_, fun t ht s' b' => ?_, fun h1 h2 => ⟨h1, h2⟩, by simp⟩
    · have hdiff := hLinear (t := t) heq
      have hneg : (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hs21) (by linarith)
      simp only [after, evalFrom, hp0, ht2, ↓reduceIte]
      exact (max_eq_right (by linarith)).symm
    · simp only [after, evalFrom, hp0, show ¬(t < nextX) by linarith, ↓reduceIte]

private theorem combineRay_spec (x0 s1 b1 s2 b2 : ℝ) :
    let res := combineRay x0 s1 b1 s2 b2
    (∀ t, x0 < t → evalFrom res.1.1 res.1.2 res.2 t = max (s1 * t + b1) (s2 * t + b2)) ∧
    AllGt x0 res.2 ∧ StrictlySorted res.2 ∧ res.2.length ≤ 1 := by
  have hLinear : ∀ {t : ℝ}, s1 ≠ s2 →
      (s1 * t + b1) - (s2 * t + b2) = (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) := by
    intro t hne
    have hne' : s1 - s2 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hne']
    ring
  dsimp only [combineRay]
  split_ifs with heq hcross hlt1 hlt2
  · refine ⟨fun t _ => ?_, (fun _ h => by cases h), trivial, by simp⟩
    subst heq; simp [evalFrom, add_max]
  · set xC := (b2 - b1) / (s1 - s2)
    have hAt : s1 * xC + b1 = s2 * xC + b2 := by
      have h := hLinear (t := xC) heq; simp only [xC, sub_self, mul_zero] at h; linarith
    refine ⟨fun t ht => ?_,
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hcross,
      trivial, by simp⟩
    simp only [evalFrom]
    split_ifs with h1 h2
    · have hdiff := hLinear (t := t) heq
      have hpos : 0 < (s1 - s2) * (t - xC) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hlt1) (sub_neg.mpr h1)
      exact (max_eq_left (by linarith)).symm
    · subst h2; rw [hAt]; exact (max_self _).symm
    · have hgt : xC < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have hdiff := hLinear (t := t) heq
      have hneg : (s1 - s2) * (t - xC) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hlt1) (sub_pos.mpr hgt)
      exact (max_eq_right (by linarith)).symm
  · set xC := (b2 - b1) / (s1 - s2)
    have hs21 : s2 < s1 := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq)
    have hAt : s1 * xC + b1 = s2 * xC + b2 := by
      have h := hLinear (t := xC) heq; simp only [xC, sub_self, mul_zero] at h; linarith
    refine ⟨fun t ht => ?_,
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hcross,
      trivial, by simp⟩
    simp only [evalFrom]
    split_ifs with h1 h2
    · have hdiff := hLinear (t := t) heq
      have hneg : (s1 - s2) * (t - xC) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hs21) (sub_neg.mpr h1)
      exact (max_eq_right (by linarith)).symm
    · subst h2; exact (max_eq_left (by linarith)).symm
    · have hgt : xC < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have hdiff := hLinear (t := t) heq
      have hpos : 0 < (s1 - s2) * (t - xC) := mul_pos (sub_pos.mpr hs21) (sub_pos.mpr hgt)
      exact (max_eq_left (by linarith)).symm
  · refine ⟨fun t ht => ?_, (fun _ h => by cases h), trivial, by simp⟩
    have hle : (b2 - b1) / (s1 - s2) ≤ x0 := not_lt.mp hcross
    have hdiff := hLinear (t := t) heq
    have hneg : (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hlt2) (by linarith)
    simp only [evalFrom]; exact (max_eq_right (by linarith)).symm
  · have hs21 : s2 < s1 := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm heq)
    refine ⟨fun t ht => ?_, (fun _ h => by cases h), trivial, by simp⟩
    have hle : (b2 - b1) / (s1 - s2) ≤ x0 := not_lt.mp hcross
    have hdiff := hLinear (t := t) heq
    have hpos : 0 < (s1 - s2) * (t - (b2 - b1) / (s1 - s2)) :=
      mul_pos (sub_pos.mpr hs21) (by linarith)
    simp only [evalFrom]; exact (max_eq_left (by linarith)).symm

/-- Linear-time two-pointer pointwise maximum of two sorted breakpoint lists on `(x0, +∞)`. -/
noncomputable def pwlMaxSeg (x0 s1 b1 s2 b2 : ℝ) (f1 f2 : List PWLPiece) :
    TimeSpaceM ((ℝ × ℝ) × List PWLPiece) :=
  match f1, f2 with
  | [], [] => ⟨combineRay x0 s1 b1 s2 b2, 1, 2⟩
  | p :: r1, [] => do
    TimeSpaceM.step 1 (2 * (r1.length + 1) + 2)
    let ((ts, tb), tps) ← pwlMaxSeg p.x p.slope p.intercept s2 b2 r1 []
    let after := ⟨p.x, max p.ptVal (s2 * p.x + b2), ts, tb⟩ :: tps
    return combineOpenInterval x0 p.x s1 b1 s2 b2 after
  | [], q :: r2 => do
    TimeSpaceM.step 1 (2 * (r2.length + 1) + 2)
    let ((ts, tb), tps) ← pwlMaxSeg q.x s1 b1 q.slope q.intercept [] r2
    let after := ⟨q.x, max (s1 * q.x + b1) q.ptVal, ts, tb⟩ :: tps
    return combineOpenInterval x0 q.x s1 b1 s2 b2 after
  | p :: r1, q :: r2 =>
    if p.x < q.x then do
      TimeSpaceM.step 1 (2 * (r1.length + r2.length + 2) + 2)
      let ((ts, tb), tps) ← pwlMaxSeg p.x p.slope p.intercept s2 b2 r1 (q :: r2)
      let after := ⟨p.x, max p.ptVal (s2 * p.x + b2), ts, tb⟩ :: tps
      return combineOpenInterval x0 p.x s1 b1 s2 b2 after
    else if q.x < p.x then do
      TimeSpaceM.step 1 (2 * (r1.length + r2.length + 2) + 2)
      let ((ts, tb), tps) ← pwlMaxSeg q.x s1 b1 q.slope q.intercept (p :: r1) r2
      let after := ⟨q.x, max (s1 * q.x + b1) q.ptVal, ts, tb⟩ :: tps
      return combineOpenInterval x0 q.x s1 b1 s2 b2 after
    else do
      TimeSpaceM.step 1 (2 * (r1.length + r2.length + 2) + 2)
      let ((ts, tb), tps) ← pwlMaxSeg p.x p.slope p.intercept q.slope q.intercept r1 r2
      let after := ⟨p.x, max p.ptVal q.ptVal, ts, tb⟩ :: tps
      return combineOpenInterval x0 p.x s1 b1 s2 b2 after
termination_by f1.length + f2.length

private theorem pwlMaxSeg_time (x0 s1 b1 s2 b2 : ℝ) (f1 f2 : List PWLPiece) :
    (pwlMaxSeg x0 s1 b1 s2 b2 f1 f2).time ≤ f1.length + f2.length + 1 := by
  fun_induction pwlMaxSeg x0 s1 b1 s2 b2 f1 f2 with
  | case1 => simp
  | case2 x0 s1 b1 s2 b2 p r1 ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons, List.length_nil] at ih ⊢
    omega
  | case3 x0 s1 b1 s2 b2 q r2 ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons, List.length_nil] at ih ⊢
    omega
  | case4 x0 s1 b1 s2 b2 p r1 q r2 hlt ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢
    omega
  | case5 x0 s1 b1 s2 b2 p r1 q r2 hnot hlt ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢
    omega
  | case6 x0 s1 b1 s2 b2 p r1 q r2 hnot1 hnot2 ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢
    omega

private theorem pwlMaxSeg_space (x0 s1 b1 s2 b2 : ℝ) (f1 f2 : List PWLPiece) :
    (pwlMaxSeg x0 s1 b1 s2 b2 f1 f2).space ≤ 2 * (f1.length + f2.length) + 2 := by
  fun_induction pwlMaxSeg x0 s1 b1 s2 b2 f1 f2 with
  | case1 => simp
  | case2 x0 s1 b1 s2 b2 p r1 ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons,
      List.length_nil] at ih ⊢
    omega
  | case3 x0 s1 b1 s2 b2 q r2 ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons,
      List.length_nil] at ih ⊢
    omega
  | case4 x0 s1 b1 s2 b2 p r1 q r2 hlt ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons] at ih ⊢
    omega
  | case5 x0 s1 b1 s2 b2 p r1 q r2 hnot hlt ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons] at ih ⊢
    omega
  | case6 x0 s1 b1 s2 b2 p r1 q r2 hnot1 hnot2 ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons] at ih ⊢
    omega

private theorem pwlMaxSeg_spec (x0 s1 b1 s2 b2 : ℝ) (f1 f2 : List PWLPiece)
    (hgt1 : AllGt x0 f1) (hgt2 : AllGt x0 f2)
    (hs1 : StrictlySorted f1) (hs2 : StrictlySorted f2) :
    let res := (pwlMaxSeg x0 s1 b1 s2 b2 f1 f2).ret
    (∀ t, x0 < t → evalFrom res.1.1 res.1.2 res.2 t =
      max (evalFrom s1 b1 f1 t) (evalFrom s2 b2 f2 t)) ∧
    AllGt x0 res.2 ∧ StrictlySorted res.2 ∧
    res.2.length ≤ 2 * (f1.length + f2.length) + 1 := by
  fun_induction pwlMaxSeg x0 s1 b1 s2 b2 f1 f2 with
  | case1 x0 s1 b1 s2 b2 =>
    have hc := combineRay_spec x0 s1 b1 s2 b2
    exact ⟨fun t ht => by simpa [evalFrom] using hc.1 t ht, hc.2.1, hc.2.2.1, by simp [hc.2.2.2]⟩
  | case2 x0 s1 b1 s2 b2 p r1 ih =>
    have hpx : x0 < p.x := hgt1 p (by simp)
    have hr1Gt : AllGt p.x r1 := strictlySorted_tail_gt hs1
    have hr1S : StrictlySorted r1 := by cases r1 <;> [trivial; exact hs1.2]
    obtain ⟨hEval, hGt, hS, hLen⟩ := ih hr1Gt (fun _ h => by cases h) hr1S trivial
    set tail := (pwlMaxSeg p.x p.slope p.intercept s2 b2 r1 []).ret
    let after : List PWLPiece := ⟨p.x, max p.ptVal (s2 * p.x + b2), tail.1.1, tail.1.2⟩ :: tail.2
    have hAfterGe : ∀ r ∈ after, p.x ≤ r.x := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_rfl
      · exact le_of_lt (hGt r hr')
    have hAfterGt : AllGt x0 after := fun r hr => lt_of_lt_of_le hpx (hAfterGe r hr)
    have hAfterS : StrictlySorted after := by
      dsimp only [after]
      cases ht2 : tail.2 with
      | nil => trivial
      | cons q qs => exact ⟨hGt q (by simp [ht2]), by simpa [ht2] using hS⟩
    have hc := combineOpenInterval_spec (x0 := x0) (nextX := p.x) (s1 := s1) (b1 := b1)
      (s2 := s2) (b2 := b2) (p0 := ⟨p.x, max p.ptVal (s2 * p.x + b2), tail.1.1, tail.1.2⟩)
      (ps := tail.2) rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    change let res := combineOpenInterval x0 p.x s1 b1 s2 b2 after; _
    refine ⟨fun t ht => ?_, (hc.2.2.1 hAfterGt hAfterS).1,
      (hc.2.2.1 hAfterGt hAfterS).2, ?_⟩
    · by_cases hlt : t < p.x
      · rw [hc.1 t ht hlt]
        simp [evalFrom, hlt]
      · have hge : p.x ≤ t := not_lt.mp hlt
        rw [hc.2.1 t hge 0 0]
        simp only [evalFrom, hlt, ↓reduceIte]
        by_cases heq : t = p.x
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          have hgt : p.x < t := lt_of_le_of_ne hge (Ne.symm heq)
          exact hEval t hgt
    · exact le_trans hc.2.2.2 (by simp only [List.length_cons, List.length_nil] at hLen ⊢; omega)
  | case3 x0 s1 b1 s2 b2 q r2 ih =>
    have hqx : x0 < q.x := hgt2 q (by simp)
    have hr2Gt : AllGt q.x r2 := strictlySorted_tail_gt hs2
    have hr2S : StrictlySorted r2 := by cases r2 <;> [trivial; exact hs2.2]
    obtain ⟨hEval, hGt, hS, hLen⟩ := ih (fun _ h => by cases h) hr2Gt trivial hr2S
    set tail := (pwlMaxSeg q.x s1 b1 q.slope q.intercept [] r2).ret
    let after : List PWLPiece := ⟨q.x, max (s1 * q.x + b1) q.ptVal, tail.1.1, tail.1.2⟩ :: tail.2
    have hAfterGe : ∀ r ∈ after, q.x ≤ r.x := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_rfl
      · exact le_of_lt (hGt r hr')
    have hAfterGt : AllGt x0 after := fun r hr => lt_of_lt_of_le hqx (hAfterGe r hr)
    have hAfterS : StrictlySorted after := by
      dsimp only [after]
      cases ht2 : tail.2 with
      | nil => trivial
      | cons p ps => exact ⟨hGt p (by simp [ht2]), by simpa [ht2] using hS⟩
    have hc := combineOpenInterval_spec (x0 := x0) (nextX := q.x) (s1 := s1) (b1 := b1)
      (s2 := s2) (b2 := b2) (p0 := ⟨q.x, max (s1 * q.x + b1) q.ptVal, tail.1.1, tail.1.2⟩)
      (ps := tail.2) rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    change let res := combineOpenInterval x0 q.x s1 b1 s2 b2 after; _
    refine ⟨fun t ht => ?_, (hc.2.2.1 hAfterGt hAfterS).1,
      (hc.2.2.1 hAfterGt hAfterS).2, ?_⟩
    · by_cases hlt : t < q.x
      · rw [hc.1 t ht hlt]
        simp [evalFrom, hlt]
      · have hge : q.x ≤ t := not_lt.mp hlt
        rw [hc.2.1 t hge 0 0]
        simp only [evalFrom, hlt, ↓reduceIte]
        by_cases heq : t = q.x
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          have hgt : q.x < t := lt_of_le_of_ne hge (Ne.symm heq)
          exact hEval t hgt
    · exact le_trans hc.2.2.2 (by simp only [List.length_cons, List.length_nil] at hLen ⊢; omega)
  | case4 x0 s1 b1 s2 b2 p r1 q r2 hpq ih =>
    have hpx : x0 < p.x := hgt1 p (by simp)
    have hr1Gt : AllGt p.x r1 := strictlySorted_tail_gt hs1
    have hr1S : StrictlySorted r1 := by cases r1 <;> [trivial; exact hs1.2]
    have hqGt : AllGt p.x (q :: r2) := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hpq
      · exact lt_trans hpq (strictlySorted_tail_gt hs2 r hr')
    obtain ⟨hEval, hGt, hS, hLen⟩ := ih hr1Gt hqGt hr1S hs2
    set tail := (pwlMaxSeg p.x p.slope p.intercept s2 b2 r1 (q :: r2)).ret
    let after : List PWLPiece := ⟨p.x, max p.ptVal (s2 * p.x + b2), tail.1.1, tail.1.2⟩ :: tail.2
    have hAfterGe : ∀ r ∈ after, p.x ≤ r.x := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_rfl
      · exact le_of_lt (hGt r hr')
    have hAfterGt : AllGt x0 after := fun r hr => lt_of_lt_of_le hpx (hAfterGe r hr)
    have hAfterS : StrictlySorted after := by
      dsimp only [after]
      cases ht2 : tail.2 with
      | nil => trivial
      | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
    have hc := combineOpenInterval_spec (x0 := x0) (nextX := p.x) (s1 := s1) (b1 := b1)
      (s2 := s2) (b2 := b2) (p0 := ⟨p.x, max p.ptVal (s2 * p.x + b2), tail.1.1, tail.1.2⟩)
      (ps := tail.2) rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    change let res := combineOpenInterval x0 p.x s1 b1 s2 b2 after; _
    refine ⟨fun t ht => ?_, (hc.2.2.1 hAfterGt hAfterS).1,
      (hc.2.2.1 hAfterGt hAfterS).2, ?_⟩
    · by_cases hlt : t < p.x
      · rw [hc.1 t ht hlt]
        simp [evalFrom, hlt, lt_trans hlt hpq]
      · have hge : p.x ≤ t := not_lt.mp hlt
        rw [hc.2.1 t hge 0 0]
        simp only [evalFrom, hlt, ↓reduceIte]
        by_cases heq : t = p.x
        · subst heq; simp [hpq]
        · simp only [heq, ↓reduceIte]
          have hgt : p.x < t := lt_of_le_of_ne hge (Ne.symm heq)
          exact hEval t hgt
    · exact le_trans hc.2.2.2 (by simp only [List.length_cons] at hLen ⊢; omega)
  | case5 x0 s1 b1 s2 b2 p r1 q r2 hnot hqp ih =>
    have hqx : x0 < q.x := hgt2 q (by simp)
    have hr2Gt : AllGt q.x r2 := strictlySorted_tail_gt hs2
    have hr2S : StrictlySorted r2 := by cases r2 <;> [trivial; exact hs2.2]
    have hpGt : AllGt q.x (p :: r1) := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hqp
      · exact lt_trans hqp (strictlySorted_tail_gt hs1 r hr')
    obtain ⟨hEval, hGt, hS, hLen⟩ := ih hpGt hr2Gt hs1 hr2S
    set tail := (pwlMaxSeg q.x s1 b1 q.slope q.intercept (p :: r1) r2).ret
    let after : List PWLPiece := ⟨q.x, max (s1 * q.x + b1) q.ptVal, tail.1.1, tail.1.2⟩ :: tail.2
    have hAfterGe : ∀ r ∈ after, q.x ≤ r.x := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_rfl
      · exact le_of_lt (hGt r hr')
    have hAfterGt : AllGt x0 after := fun r hr => lt_of_lt_of_le hqx (hAfterGe r hr)
    have hAfterS : StrictlySorted after := by
      dsimp only [after]
      cases ht2 : tail.2 with
      | nil => trivial
      | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
    have hc := combineOpenInterval_spec (x0 := x0) (nextX := q.x) (s1 := s1) (b1 := b1)
      (s2 := s2) (b2 := b2) (p0 := ⟨q.x, max (s1 * q.x + b1) q.ptVal, tail.1.1, tail.1.2⟩)
      (ps := tail.2) rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    change let res := combineOpenInterval x0 q.x s1 b1 s2 b2 after; _
    refine ⟨fun t ht => ?_, (hc.2.2.1 hAfterGt hAfterS).1,
      (hc.2.2.1 hAfterGt hAfterS).2, ?_⟩
    · by_cases hlt : t < q.x
      · rw [hc.1 t ht hlt]
        simp [evalFrom, hlt, lt_trans hlt hqp]
      · have hge : q.x ≤ t := not_lt.mp hlt
        rw [hc.2.1 t hge 0 0]
        simp only [evalFrom, hlt, ↓reduceIte]
        by_cases heq : t = q.x
        · subst heq; simp [hqp]
        · simp only [heq, ↓reduceIte]
          have hgt : q.x < t := lt_of_le_of_ne hge (Ne.symm heq)
          exact hEval t hgt
    · exact le_trans hc.2.2.2 (by simp only [List.length_cons] at hLen ⊢; omega)
  | case6 x0 s1 b1 s2 b2 p r1 q r2 hnot1 hnot2 ih =>
    have heqX : p.x = q.x := le_antisymm (not_lt.mp hnot2) (not_lt.mp hnot1)
    have hpx : x0 < p.x := hgt1 p (by simp)
    have hr1Gt : AllGt p.x r1 := strictlySorted_tail_gt hs1
    have hr2Gt : AllGt p.x r2 := heqX ▸ strictlySorted_tail_gt hs2
    have hr1S : StrictlySorted r1 := by cases r1 <;> [trivial; exact hs1.2]
    have hr2S : StrictlySorted r2 := by cases r2 <;> [trivial; exact hs2.2]
    obtain ⟨hEval, hGt, hS, hLen⟩ := ih hr1Gt hr2Gt hr1S hr2S
    set tail := (pwlMaxSeg p.x p.slope p.intercept q.slope q.intercept r1 r2).ret
    let after : List PWLPiece := ⟨p.x, max p.ptVal q.ptVal, tail.1.1, tail.1.2⟩ :: tail.2
    have hAfterGe : ∀ r ∈ after, p.x ≤ r.x := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_rfl
      · exact le_of_lt (hGt r hr')
    have hAfterGt : AllGt x0 after := fun r hr => lt_of_lt_of_le hpx (hAfterGe r hr)
    have hAfterS : StrictlySorted after := by
      dsimp only [after]
      cases ht2 : tail.2 with
      | nil => trivial
      | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
    have hc := combineOpenInterval_spec (x0 := x0) (nextX := p.x) (s1 := s1) (b1 := b1)
      (s2 := s2) (b2 := b2) (p0 := ⟨p.x, max p.ptVal q.ptVal, tail.1.1, tail.1.2⟩)
      (ps := tail.2) rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    change let res := combineOpenInterval x0 p.x s1 b1 s2 b2 after; _
    refine ⟨fun t ht => ?_, (hc.2.2.1 hAfterGt hAfterS).1,
      (hc.2.2.1 hAfterGt hAfterS).2, ?_⟩
    · by_cases hlt : t < p.x
      · rw [hc.1 t ht hlt]
        simp [evalFrom, hlt, ← heqX]
      · have hge : p.x ≤ t := not_lt.mp hlt
        rw [hc.2.1 t hge 0 0]
        simp only [evalFrom, hlt, ← heqX, ↓reduceIte]
        by_cases heq : t = p.x
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          have hgt : p.x < t := lt_of_le_of_ne hge (Ne.symm heq)
          exact hEval t hgt
    · exact le_trans hc.2.2.2 (by simp only [List.length_cons] at hLen ⊢; omega)

/-- Pointwise maximum of two sorted `List PWLPiece` in `O(|f1| + |f2|)` time and space. -/
noncomputable def pwlMax (f1 f2 : List PWLPiece) : TimeSpaceM (List PWLPiece) :=
  match f1, f2 with
  | [], [] => ⟨[], 1, 1⟩
  | p :: r1, [] => do
    TimeSpaceM.step 1 (2 * (r1.length + 1) + 2)
    let ((ts, tb), tps) ← pwlMaxSeg p.x p.slope p.intercept 0 0 r1 []
    return ⟨p.x, max p.ptVal 0, ts, tb⟩ :: tps
  | [], q :: r2 => do
    TimeSpaceM.step 1 (2 * (r2.length + 1) + 2)
    let ((ts, tb), tps) ← pwlMaxSeg q.x 0 0 q.slope q.intercept [] r2
    return ⟨q.x, max 0 q.ptVal, ts, tb⟩ :: tps
  | p :: r1, q :: r2 =>
    if p.x < q.x then do
      TimeSpaceM.step 1 (2 * (r1.length + r2.length + 2) + 2)
      let ((ts, tb), tps) ← pwlMaxSeg p.x p.slope p.intercept 0 0 r1 (q :: r2)
      return ⟨p.x, max p.ptVal 0, ts, tb⟩ :: tps
    else if q.x < p.x then do
      TimeSpaceM.step 1 (2 * (r1.length + r2.length + 2) + 2)
      let ((ts, tb), tps) ← pwlMaxSeg q.x 0 0 q.slope q.intercept (p :: r1) r2
      return ⟨q.x, max 0 q.ptVal, ts, tb⟩ :: tps
    else do
      TimeSpaceM.step 1 (2 * (r1.length + r2.length + 2) + 2)
      let ((ts, tb), tps) ← pwlMaxSeg p.x p.slope p.intercept q.slope q.intercept r1 r2
      return ⟨p.x, max p.ptVal q.ptVal, ts, tb⟩ :: tps

/-- Correctness, sortedness, and linear size bound for `pwlMax`. -/
theorem pwlMax_spec {f1 f2 : List PWLPiece} (hs1 : StrictlySorted f1) (hs2 : StrictlySorted f2) :
    (∀ t, eval (pwlMax f1 f2).ret t = max (eval f1 t) (eval f2 t)) ∧
    StrictlySorted (pwlMax f1 f2).ret ∧
    (pwlMax f1 f2).ret.length ≤ 2 * (f1.length + f2.length) := by
  cases f1 with
  | nil =>
    cases f2 with
    | nil => exact ⟨fun _ => by simp [pwlMax, eval, evalFrom], trivial, by simp [pwlMax]⟩
    | cons q r2 =>
      have hr2Gt := strictlySorted_tail_gt hs2
      have hr2S : StrictlySorted r2 := by cases r2 <;> [trivial; exact hs2.2]
      obtain ⟨hE, hGt, hS, hLen⟩ := pwlMaxSeg_spec q.x 0 0 q.slope q.intercept [] r2
        (fun _ h => by cases h) hr2Gt trivial hr2S
      set tail := (pwlMaxSeg q.x 0 0 q.slope q.intercept [] r2).ret
      have hRet : (pwlMax [] (q :: r2)).ret =
          ⟨q.x, max 0 q.ptVal, tail.1.1, tail.1.2⟩ :: tail.2 := by
        simp only [pwlMax, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, tail]
      rw [hRet]
      refine ⟨fun t => ?_, ?_, ?_⟩
      · by_cases h1 : t < q.x
        · simp [eval, evalFrom, h1]
        · by_cases h2 : t = q.x
          · subst h2; simp [eval, evalFrom]
          · have he := hE t (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
            simpa [eval, evalFrom, h1, h2] using he
      · cases ht2 : tail.2 with
        | nil => trivial
        | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
      · simp only [List.length_cons, List.length_nil] at hLen ⊢; omega
  | cons p r1 =>
    cases f2 with
    | nil =>
      have hr1Gt := strictlySorted_tail_gt hs1
      have hr1S : StrictlySorted r1 := by cases r1 <;> [trivial; exact hs1.2]
      obtain ⟨hE, hGt, hS, hLen⟩ := pwlMaxSeg_spec p.x p.slope p.intercept 0 0 r1 []
        hr1Gt (fun _ h => by cases h) hr1S trivial
      set tail := (pwlMaxSeg p.x p.slope p.intercept 0 0 r1 []).ret
      have hRet : (pwlMax (p :: r1) []).ret =
          ⟨p.x, max p.ptVal 0, tail.1.1, tail.1.2⟩ :: tail.2 := by
        simp only [pwlMax, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, tail]
      rw [hRet]
      refine ⟨fun t => ?_, ?_, ?_⟩
      · by_cases h1 : t < p.x
        · simp [eval, evalFrom, h1]
        · by_cases h2 : t = p.x
          · subst h2; simp [eval, evalFrom]
          · have he := hE t (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
            simpa [eval, evalFrom, h1, h2] using he
      · cases ht2 : tail.2 with
        | nil => trivial
        | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
      · simp only [List.length_cons, List.length_nil] at hLen ⊢; omega
    | cons q r2 =>
      by_cases hpq : p.x < q.x
      · have hr1Gt := strictlySorted_tail_gt hs1
        have hr1S : StrictlySorted r1 := by cases r1 <;> [trivial; exact hs1.2]
        have hqGt : AllGt p.x (q :: r2) := fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hpq
          · exact lt_trans hpq (strictlySorted_tail_gt hs2 r hr')
        obtain ⟨hE, hGt, hS, hLen⟩ := pwlMaxSeg_spec p.x p.slope p.intercept 0 0 r1 (q :: r2)
          hr1Gt hqGt hr1S hs2
        set tail := (pwlMaxSeg p.x p.slope p.intercept 0 0 r1 (q :: r2)).ret
        have hRet : (pwlMax (p :: r1) (q :: r2)).ret =
            ⟨p.x, max p.ptVal 0, tail.1.1, tail.1.2⟩ :: tail.2 := by
          simp only [pwlMax, hpq, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
            tail]
        rw [hRet]
        refine ⟨fun t => ?_, ?_, ?_⟩
        · by_cases h1 : t < p.x
          · simp [eval, evalFrom, h1, lt_trans h1 hpq]
          · by_cases h2 : t = p.x
            · subst h2; simp [eval, evalFrom, hpq]
            · have he := hE t (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
              simpa [eval, evalFrom, h1, h2] using he
        · cases ht2 : tail.2 with
          | nil => trivial
          | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
        · simp only [List.length_cons] at hLen ⊢; omega
      · by_cases hqp : q.x < p.x
        · have hr2Gt := strictlySorted_tail_gt hs2
          have hr2S : StrictlySorted r2 := by cases r2 <;> [trivial; exact hs2.2]
          have hpGt : AllGt q.x (p :: r1) := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hqp
            · exact lt_trans hqp (strictlySorted_tail_gt hs1 r hr')
          obtain ⟨hE, hGt, hS, hLen⟩ := pwlMaxSeg_spec q.x 0 0 q.slope q.intercept (p :: r1) r2
            hpGt hr2Gt hs1 hr2S
          set tail := (pwlMaxSeg q.x 0 0 q.slope q.intercept (p :: r1) r2).ret
          have hRet : (pwlMax (p :: r1) (q :: r2)).ret =
              ⟨q.x, max 0 q.ptVal, tail.1.1, tail.1.2⟩ :: tail.2 := by
            simp only [pwlMax, hpq, hqp, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
              tail]
          rw [hRet]
          refine ⟨fun t => ?_, ?_, ?_⟩
          · by_cases h1 : t < q.x
            · simp [eval, evalFrom, h1, lt_trans h1 hqp]
            · by_cases h2 : t = q.x
              · subst h2; simp [eval, evalFrom, hqp]
              · have he := hE t (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
                simpa [eval, evalFrom, h1, h2] using he
          · cases ht2 : tail.2 with
            | nil => trivial
            | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
          · simp only [List.length_cons] at hLen ⊢; omega
        · have heqX : p.x = q.x := le_antisymm (not_lt.mp hqp) (not_lt.mp hpq)
          have hr1Gt := strictlySorted_tail_gt hs1
          have hr2Gt : AllGt p.x r2 := heqX ▸ strictlySorted_tail_gt hs2
          have hr1S : StrictlySorted r1 := by cases r1 <;> [trivial; exact hs1.2]
          have hr2S : StrictlySorted r2 := by cases r2 <;> [trivial; exact hs2.2]
          obtain ⟨hE, hGt, hS, hLen⟩ :=
            pwlMaxSeg_spec p.x p.slope p.intercept q.slope q.intercept r1 r2
              hr1Gt hr2Gt hr1S hr2S
          set tail := (pwlMaxSeg p.x p.slope p.intercept q.slope q.intercept r1 r2).ret
          have hRet : (pwlMax (p :: r1) (q :: r2)).ret =
              ⟨p.x, max p.ptVal q.ptVal, tail.1.1, tail.1.2⟩ :: tail.2 := by
            simp only [pwlMax, hpq, hqp, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
              tail]
          rw [hRet]
          refine ⟨fun t => ?_, ?_, ?_⟩
          · by_cases h1 : t < p.x
            · simp [eval, evalFrom, h1, ← heqX]
            · by_cases h2 : t = p.x
              · subst h2; simp [eval, evalFrom, ← heqX]
              · have he := hE t (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
                simpa [eval, evalFrom, h1, h2, ← heqX] using he
          · cases ht2 : tail.2 with
            | nil => trivial
            | cons a as => exact ⟨hGt a (by simp [ht2]), by simpa [ht2] using hS⟩
          · simp only [List.length_cons] at hLen ⊢; omega

/-- Time bound for `pwlMax`: `≤ f1.length + f2.length + 1`. -/
theorem pwlMax_time (f1 f2 : List PWLPiece) :
    (pwlMax f1 f2).time ≤ f1.length + f2.length + 1 := by
  cases f1 with
  | nil =>
    cases f2 with
    | nil => simp [pwlMax]
    | cons q r2 =>
      have h := pwlMaxSeg_time q.x 0 0 q.slope q.intercept [] r2
      simp only [pwlMax, TimeSpaceM.time_bind,
        TimeSpaceM.time_pure, TimeSpaceM.time_step, List.length_cons,
        List.length_nil] at h ⊢
      omega
  | cons p r1 =>
    cases f2 with
    | nil =>
      have h := pwlMaxSeg_time p.x p.slope p.intercept 0 0 r1 []
      simp only [pwlMax, TimeSpaceM.time_bind,
        TimeSpaceM.time_pure, TimeSpaceM.time_step, List.length_cons,
        List.length_nil] at h ⊢
      omega
    | cons q r2 =>
      simp only [pwlMax]
      split_ifs
      · have h := pwlMaxSeg_time p.x p.slope p.intercept 0 0 r1 (q :: r2)
        simp only [TimeSpaceM.time_bind,
          TimeSpaceM.time_pure, TimeSpaceM.time_step, List.length_cons]
          at h ⊢; omega
      · have h := pwlMaxSeg_time q.x 0 0 q.slope q.intercept (p :: r1) r2
        simp only [TimeSpaceM.time_bind,
          TimeSpaceM.time_pure, TimeSpaceM.time_step, List.length_cons]
          at h ⊢; omega
      · have h := pwlMaxSeg_time p.x p.slope p.intercept q.slope q.intercept r1 r2
        simp only [TimeSpaceM.time_bind,
          TimeSpaceM.time_pure, TimeSpaceM.time_step, List.length_cons]
          at h ⊢; omega

/-- Space bound for `pwlMax`: `≤ 2 * (f1.length + f2.length) + 2`. -/
theorem pwlMax_space (f1 f2 : List PWLPiece) :
    (pwlMax f1 f2).space ≤ 2 * (f1.length + f2.length) + 2 := by
  cases f1 with
  | nil =>
    cases f2 with
    | nil => simp [pwlMax]
    | cons q r2 =>
      have h := pwlMaxSeg_space q.x 0 0 q.slope q.intercept [] r2
      simp only [pwlMax, TimeSpaceM.space_bind,
        TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons,
        List.length_nil]
        at h ⊢; omega
  | cons p r1 =>
    cases f2 with
    | nil =>
      have h := pwlMaxSeg_space p.x p.slope p.intercept 0 0 r1 []
      simp only [pwlMax, TimeSpaceM.space_bind,
        TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons,
        List.length_nil]
        at h ⊢; omega
    | cons q r2 =>
      simp only [pwlMax]
      split_ifs
      · have h := pwlMaxSeg_space p.x p.slope p.intercept 0 0 r1 (q :: r2)
        simp only [TimeSpaceM.space_bind,
          TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
          at h ⊢; omega
      · have h := pwlMaxSeg_space q.x 0 0 q.slope q.intercept (p :: r1) r2
        simp only [TimeSpaceM.space_bind,
          TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
          at h ⊢; omega
      · have h := pwlMaxSeg_space p.x p.slope p.intercept q.slope q.intercept r1 r2
        simp only [TimeSpaceM.space_bind,
          TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
          at h ⊢; omega

end PWLFunc

end Papers.arxiv_1811_06217

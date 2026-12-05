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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Construction of the Horizontal Upper Envelope `G`

This module constructs the explicit piecewise-linear upper envelope `G = max G⁻ G⁺` (`main.tex:
517–526`, first half of Lemma 1 / `lem:sq_GH`) of Sang Won Bae, Arpita Baral, and Priya Ranjan
Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"* (`arXiv:1811.06217`).

## Main definitions

* `dedupSorted`: `O(n)` deduplication of adjacent equal reals in a sorted list.
* `envGMinus`, `envGPlus`: `-1`-slope and `+1`-slope components of `G`.
* `buildGMinusAux`, `buildGPlusAux`, `computeGPlus`, `computeG`: `O(n)`-time, `O(n)`-space
  explicit `List PWLPiece` construction of `G`.

## Main results

* `computeG_spec`, `computeG_time`, `computeG_space`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Linear-Time Construction of `G = max G⁻ G⁺` -/

/-- Deduplicate adjacent equal coordinates in a sorted list of reals in `O(n)` time. -/
noncomputable def dedupSorted : List ℝ → TimeSpaceM (List ℝ)
  | [] => ⟨[], 1, 1⟩
  | [a] => ⟨[a], 1, 1⟩
  | a :: b :: rest => do
    TimeSpaceM.step 1 (rest.length + 2)
    let tail ← dedupSorted (b :: rest)
    if a = b then return tail else return a :: tail

private theorem dedupSorted_length (xs : List ℝ) : (dedupSorted xs).ret.length ≤ xs.length := by
  fun_induction dedupSorted xs with
  | case1 => simp
  | case2 => simp
  | case3 a b rest ih =>
    simp only [TimeSpaceM.ret_bind, List.length_cons] at ih ⊢
    split_ifs
    · exact le_trans ih (by simp)
    · simp only [TimeSpaceM.ret_pure, List.length_cons]; omega

private theorem dedupSorted_spec (xs : List ℝ) (hSort : List.Pairwise (· ≤ ·) xs) :
    List.Pairwise (· < ·) (dedupSorted xs).ret ∧
    (∀ x, x ∈ (dedupSorted xs).ret ↔ x ∈ xs) := by
  fun_induction dedupSorted xs with
  | case1 => exact ⟨List.Pairwise.nil, fun _ => by simp⟩
  | case2 a => exact ⟨by simp, fun _ => by simp⟩
  | case3 a b rest ih =>
    have hTailS := (List.pairwise_cons.mp hSort).2
    have hHead := (List.pairwise_cons.mp hSort).1
    obtain ⟨hStrict, hMem⟩ := ih hTailS
    simp only [TimeSpaceM.ret_bind]
    split_ifs with hab
    · subst hab
      simp only [TimeSpaceM.ret_pure]
      exact ⟨hStrict, fun x => by rw [hMem]; simp⟩
    · simp only [TimeSpaceM.ret_pure]
      have hlt : a < b := lt_of_le_of_ne (hHead b (by simp)) hab
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hStrict⟩, fun x => by simp [hMem]⟩
      have hyMem : y ∈ b :: rest := (hMem y).mp hy
      rcases List.mem_cons.mp hyMem with rfl | hy'
      · exact hlt
      · exact lt_of_lt_of_le hlt ((List.pairwise_cons.mp hTailS).1 y hy')

private theorem dedupSorted_time (xs : List ℝ) : (dedupSorted xs).time ≤ xs.length + 1 := by
  fun_induction dedupSorted xs with
  | case1 => simp
  | case2 => simp
  | case3 a b rest ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_step, List.length_cons] at ih ⊢
    split_ifs <;> simp only [TimeSpaceM.time_pure] <;> omega

private theorem dedupSorted_space (xs : List ℝ) : (dedupSorted xs).space ≤ xs.length + 1 := by
  fun_induction dedupSorted xs with
  | case1 => simp
  | case2 => simp
  | case3 a b rest ih =>
    simp only [TimeSpaceM.space_bind, TimeSpaceM.space_step, List.length_cons] at ih ⊢
    split_ifs <;> simp only [TimeSpaceM.space_pure] <;> omega

/-- Exact left-slope envelope `G⁻(t) = max_{xi ∈ xs} (if xi - r < t < xi then xi - t else 0)`. -/
@[expose] noncomputable def envGMinus (r : ℝ) (xs : List ℝ) (t : ℝ) : ℝ :=
  listMax0 (xs.map (fun xi => if xi - r < t ∧ t < xi then xi - t else 0))

/-- Exact right-slope envelope `G⁺(t) = max_{xi ∈ xs} (if xi < t < xi + r then t - xi else 0)`. -/
@[expose] noncomputable def envGPlus (r : ℝ) (xs : List ℝ) (t : ℝ) : ℝ :=
  listMax0 (xs.map (fun xi => if xi < t ∧ t < xi + r then t - xi else 0))

/-- Linear-time builder for `G⁻` on strictly increasing `x`-coordinates. -/
noncomputable def buildGMinusAux (r prevVal : ℝ) : List ℝ → TimeSpaceM (List PWLPiece)
  | [] => ⟨[], 1, 1⟩
  | [x0] => ⟨[⟨x0 - r, prevVal, -1, x0⟩, ⟨x0, 0, 0, 0⟩], 1, 2⟩
  | x0 :: x1 :: rest =>
    if x0 < x1 - r then do
      TimeSpaceM.step 1 (2 * (rest.length + 2) + 2)
      let tail ← buildGMinusAux r 0 (x1 :: rest)
      return ⟨x0 - r, prevVal, -1, x0⟩ :: ⟨x0, 0, 0, 0⟩ :: tail
    else do
      TimeSpaceM.step 1 (2 * (rest.length + 2) + 2)
      let tail ← buildGMinusAux r (x0 - (x1 - r)) (x1 :: rest)
      return ⟨x0 - r, prevVal, -1, x0⟩ :: tail

/-- Linear-time builder for `G⁺` on strictly increasing `x`-coordinates. -/
noncomputable def buildGPlusAux (r curStart : ℝ) : List ℝ → TimeSpaceM (List PWLPiece)
  | [] => ⟨[], 1, 1⟩
  | [x0] => ⟨[⟨curStart, curStart - x0, 1, -x0⟩, ⟨x0 + r, 0, 0, 0⟩], 1, 2⟩
  | x0 :: x1 :: rest =>
    if x0 + r < x1 then do
      TimeSpaceM.step 1 (2 * (rest.length + 2) + 2)
      let tail ← buildGPlusAux r x1 (x1 :: rest)
      return ⟨curStart, curStart - x0, 1, -x0⟩ :: ⟨x0 + r, 0, 0, 0⟩ :: tail
    else do
      TimeSpaceM.step 1 (2 * (rest.length + 2) + 2)
      let tail ← buildGPlusAux r (x0 + r) (x1 :: rest)
      return ⟨curStart, curStart - x0, 1, -x0⟩ :: tail

private theorem buildGMinusAux_length (r prevVal : ℝ) (xs : List ℝ) :
    (buildGMinusAux r prevVal xs).ret.length ≤ 2 * xs.length := by
  fun_induction buildGMinusAux r prevVal xs with
  | case1 => simp
  | case2 => simp
  | case3 prevVal x0 x1 rest hlt ih =>
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, List.length_cons]
      at ih ⊢; omega
  | case4 prevVal x0 x1 rest hge ih =>
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, List.length_cons]
      at ih ⊢; omega

private theorem buildGPlusAux_length (r curStart : ℝ) (xs : List ℝ) :
    (buildGPlusAux r curStart xs).ret.length ≤ 2 * xs.length := by
  fun_induction buildGPlusAux r curStart xs with
  | case1 => simp
  | case2 => simp
  | case3 curStart x0 x1 rest hlt ih =>
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, List.length_cons]
      at ih ⊢; omega
  | case4 curStart x0 x1 rest hge ih =>
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, List.length_cons]
      at ih ⊢; omega

private theorem buildGMinusAux_time (r prevVal : ℝ) (xs : List ℝ) :
    (buildGMinusAux r prevVal xs).time ≤ xs.length + 1 := by
  fun_induction buildGMinusAux r prevVal xs with
  | case1 => simp
  | case2 => simp
  | case3 prevVal x0 x1 rest hlt ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢; omega
  | case4 prevVal x0 x1 rest hge ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢; omega

private theorem buildGMinusAux_space (r prevVal : ℝ) (xs : List ℝ) :
    (buildGMinusAux r prevVal xs).space ≤ 2 * xs.length + 2 := by
  fun_induction buildGMinusAux r prevVal xs with
  | case1 => simp
  | case2 => simp
  | case3 prevVal x0 x1 rest hlt ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
      at ih ⊢; omega
  | case4 prevVal x0 x1 rest hge ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
      at ih ⊢; omega

private theorem buildGPlusAux_time (r curStart : ℝ) (xs : List ℝ) :
    (buildGPlusAux r curStart xs).time ≤ xs.length + 1 := by
  fun_induction buildGPlusAux r curStart xs with
  | case1 => simp
  | case2 => simp
  | case3 curStart x0 x1 rest hlt ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢; omega
  | case4 curStart x0 x1 rest hge ih =>
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
      TimeSpaceM.time_step, List.length_cons] at ih ⊢; omega

private theorem buildGPlusAux_space (r curStart : ℝ) (xs : List ℝ) :
    (buildGPlusAux r curStart xs).space ≤ 2 * xs.length + 2 := by
  fun_induction buildGPlusAux r curStart xs with
  | case1 => simp
  | case2 => simp
  | case3 curStart x0 x1 rest hlt ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
      at ih ⊢; omega
  | case4 curStart x0 x1 rest hge ih =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, List.length_cons]
      at ih ⊢; omega

private theorem buildGMinusAux_spec {r : ℝ} (hr : 0 < r) (prevVal : ℝ) (xs : List ℝ)
    (hStrict : List.Pairwise (· < ·) xs) :
    let res := (buildGMinusAux r prevVal xs).ret
    (∀ t, (match xs with | [] => True | x0 :: _ => x0 - r < t) →
      PWLFunc.evalFrom 0 0 res t = envGMinus r xs t) ∧
    (∀ x0 rest, xs = x0 :: rest →
      (∃ p ps, res = p :: ps ∧ p.x = x0 - r ∧ p.ptVal = prevVal)) ∧
    PWLFunc.StrictlySorted res := by
  fun_induction buildGMinusAux r prevVal xs with
  | case1 prevVal =>
    exact ⟨fun _ _ => by simp [envGMinus, listMax0_eq_foldl],
      (fun _ _ h => by cases h), trivial⟩
  | case2 prevVal x0 =>
    refine ⟨fun t ht => ?_, (fun a rs h => by cases h; exact ⟨_, _, rfl, rfl, rfl⟩),
      ⟨by linarith, trivial⟩⟩
    simp only [PWLFunc.evalFrom_nil, PWLFunc.evalFrom_cons, envGMinus,
      listMax0_eq_foldl, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      show ¬(t < x0 - r) by linarith, show t ≠ x0 - r by linarith, ↓reduceIte]
    by_cases hlt : t < x0
    · simp only [hlt, ht, and_self, ↓reduceIte]
      rw [max_eq_right (by linarith)]; ring
    · simp only [hlt, and_false, ↓reduceIte, max_self]
      split_ifs <;> ring
  | case3 prevVal x0 x1 rest hgap ih =>
    have hTailS := (List.pairwise_cons.mp hStrict).2
    obtain ⟨hEval, hFirst, hS⟩ := ih hTailS
    obtain ⟨q, qs, hqEq, hqx, hqv⟩ := hFirst x1 rest rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    refine ⟨fun t ht => ?_, (fun a rs h => by cases h; exact ⟨_, _, rfl, rfl, rfl⟩), ?_⟩
    · simp only [PWLFunc.evalFrom_cons, show ¬(t < x0 - r) by linarith,
      show t ≠ x0 - r by linarith, ↓reduceIte]
      by_cases hlt0 : t < x0
      · simp only [hlt0, ↓reduceIte]
        symm; apply le_antisymm
        · rw [envGMinus, listMax0_le_iff]
          refine ⟨by linarith, fun v hv => ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          rcases List.mem_cons.mp hy with rfl | hy'
          · simp only [ht, hlt0, and_self, ↓reduceIte]; linarith
          · have hyGe : x1 ≤ y := by
              rcases List.mem_cons.mp hy' with rfl | hy''
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
            simp only [show ¬(y - r < t ∧ t < y) by intro ⟨h1, _⟩; linarith, ↓reduceIte]; linarith
        · have hmem : x0 - t ∈ (x0 :: x1 :: rest).map
              (fun xi => if xi - r < t ∧ t < xi then xi - t else 0) :=
            List.mem_map.mpr ⟨x0, by simp, by simp [ht, hlt0]⟩
          have hle : x0 - t ≤ envGMinus r (x0 :: x1 :: rest) t := le_listMax0_of_mem hmem
          linarith
      · simp only [hlt0, ↓reduceIte]
        by_cases heq0 : t = x0
        · subst t; simp only [↓reduceIte]
          symm; apply le_antisymm
          · rw [envGMinus, listMax0_le_iff]
            refine ⟨le_rfl, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · simp
            · have hyGe : x1 ≤ y := by
                rcases List.mem_cons.mp hy' with rfl | hy''
                · exact le_rfl
                · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
              simp only [show ¬(y - r < x0 ∧ x0 < y) by intro ⟨h1, _⟩; linarith, ↓reduceIte]
              exact le_rfl
          · exact listMax0_nonneg _
        · simp only [heq0, ↓reduceIte]
          by_cases hlt1 : t < x1 - r
          · rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx, hlt1,
            ↓reduceIte, zero_mul, zero_add]
            symm; apply le_antisymm
            · rw [envGMinus, listMax0_le_iff]
              refine ⟨le_rfl, fun v hv => ?_⟩
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
              rcases List.mem_cons.mp hy with rfl | hy'
              · simp [hlt0]
              · have hyGe : x1 ≤ y := by
                  rcases List.mem_cons.mp hy' with rfl | hy''
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
                simp [show ¬(y - r < t ∧ t < y) by intro ⟨h1, _⟩; linarith]
            · exact listMax0_nonneg _
          · by_cases heq1 : t = x1 - r
            · subst t
              rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx, lt_irrefl,
                ↓reduceIte, hqv]
              symm; apply le_antisymm
              · rw [envGMinus, listMax0_le_iff]
                refine ⟨le_rfl, fun v hv => ?_⟩
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
                rcases List.mem_cons.mp hy with rfl | hy'
                · simp [hlt0]
                · have hyGe : x1 ≤ y := by
                    rcases List.mem_cons.mp hy' with rfl | hy''
                    · exact le_rfl
                    · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
                  simp only [show ¬(y - r < x1 - r ∧ x1 - r < y) by intro ⟨h1, _⟩; linarith,
                    ↓reduceIte]
                  exact le_rfl
              · exact listMax0_nonneg _
            · have hgt1 : x1 - r < t := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
              rw [hEval t hgt1]
              have hx0Drop : (if x0 - r < t ∧ t < x0 then x0 - t else 0) = 0 := by simp [hlt0]
              simp only [envGMinus, listMax0_eq_foldl, List.map_cons, List.foldl_cons,
                hx0Drop, max_self]
    · rw [hqEq]
      exact ⟨by linarith, by rw [hqx]; exact hgap, by simpa [hqEq] using hS⟩
  | case4 prevVal x0 x1 rest hnogap ih =>
    have hHead := (List.pairwise_cons.mp hStrict).1
    have hTailS := (List.pairwise_cons.mp hStrict).2
    have hx01 : x0 < x1 := hHead x1 (by simp)
    obtain ⟨hEval, hFirst, hS⟩ := ih hTailS
    obtain ⟨q, qs, hqEq, hqx, hqv⟩ := hFirst x1 rest rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    refine ⟨fun t ht => ?_, (fun a rs h => by cases h; exact ⟨_, _, rfl, rfl, rfl⟩), ?_⟩
    · simp only [PWLFunc.evalFrom_cons, show ¬(t < x0 - r) by linarith,
      show t ≠ x0 - r by linarith, ↓reduceIte]
      rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx]
      by_cases hlt1 : t < x1 - r
      · simp only [hlt1, ↓reduceIte]
        have hlt0 : t < x0 := by linarith [not_lt.mp hnogap]
        symm; apply le_antisymm
        · rw [envGMinus, listMax0_le_iff]
          refine ⟨by linarith, fun v hv => ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          rcases List.mem_cons.mp hy with rfl | hy'
          · simp only [ht, hlt0, and_self, ↓reduceIte]; linarith
          · have hyGe : x1 ≤ y := by
              rcases List.mem_cons.mp hy' with rfl | hy''
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
            simp only [show ¬(y - r < t ∧ t < y) by intro ⟨h1, _⟩; linarith, ↓reduceIte]; linarith
        · have hmem : x0 - t ∈ (x0 :: x1 :: rest).map
              (fun xi => if xi - r < t ∧ t < xi then xi - t else 0) :=
            List.mem_map.mpr ⟨x0, by simp, by simp [ht, hlt0]⟩
          have hle : x0 - t ≤ envGMinus r (x0 :: x1 :: rest) t := le_listMax0_of_mem hmem
          linarith
      · by_cases heq1 : t = x1 - r
        · subst t; simp only [lt_irrefl, ↓reduceIte, hqv]
          have hle0 : x1 - r ≤ x0 := not_lt.mp hnogap
          symm; apply le_antisymm
          · rw [envGMinus, listMax0_le_iff]
            refine ⟨by linarith, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · split_ifs <;> linarith
            · have hyGe : x1 ≤ y := by
                rcases List.mem_cons.mp hy' with rfl | hy''
                · exact le_rfl
                · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
              simp only [show ¬(y - r < x1 - r ∧ x1 - r < y) by intro ⟨h1, _⟩; linarith, ↓reduceIte]
              linarith
          · by_cases hlt0 : x1 - r < x0
            · have hmem : x0 - (x1 - r) ∈ (x0 :: x1 :: rest).map
                  (fun xi => if xi - r < x1 - r ∧ x1 - r < xi then xi - (x1 - r) else 0) :=
                List.mem_map.mpr ⟨x0, by simp, by simp [ht, hlt0]⟩
              exact le_listMax0_of_mem hmem
            · have heq0 : x0 = x1 - r := le_antisymm (not_lt.mp hlt0) hle0
              rw [heq0, sub_self]; exact listMax0_nonneg _
        · have hgt1 : x1 - r < t := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
          have hEval' : PWLFunc.evalFrom q.slope q.intercept qs t = envGMinus r (x1 :: rest) t := by
            have := hEval t hgt1
            rw [hqEq] at this
            simpa [PWLFunc.evalFrom_cons, hqx, hlt1, heq1] using this
          simp only [hlt1, heq1, ↓reduceIte, hEval']
          apply le_antisymm
          · rw [envGMinus, listMax0_le_iff]
            refine ⟨listMax0_nonneg _, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            exact le_listMax0_of_mem (List.mem_map_of_mem (List.mem_cons_of_mem _ hy))
          · rw [envGMinus, listMax0_le_iff]
            refine ⟨listMax0_nonneg _, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · split_ifs with hc
              · have hmem : x1 - t ∈ (x1 :: rest).map
                    (fun xi => if xi - r < t ∧ t < xi then xi - t else 0) :=
                  List.mem_map.mpr ⟨x1, by simp, by simp [hgt1, lt_trans hc.2 hx01]⟩
                have hle : x1 - t ≤ envGMinus r (x1 :: rest) t := le_listMax0_of_mem hmem
                linarith
              · exact listMax0_nonneg _
            · exact le_listMax0_of_mem (List.mem_map_of_mem hy')
    · rw [hqEq]
      exact ⟨by rw [hqx]; linarith, by simpa [hqEq] using hS⟩

private theorem buildGPlusAux_spec {r : ℝ} (hr : 0 < r) (curStart : ℝ) (xs : List ℝ)
    (hStrict : List.Pairwise (· < ·) xs)
    (hStart : match xs with | [] => True | x0 :: _ => x0 ≤ curStart ∧ curStart < x0 + r) :
    let res := (buildGPlusAux r curStart xs).ret
    (∀ t, (match xs with | [] => True | _ :: _ => curStart ≤ t) →
      PWLFunc.evalFrom 0 0 res t = envGPlus r xs t) ∧
    (∀ x0 rest, xs = x0 :: rest →
      (∃ p ps, res = p :: ps ∧ p.x = curStart)) ∧
    PWLFunc.StrictlySorted res := by
  fun_induction buildGPlusAux r curStart xs with
  | case1 curStart =>
    exact ⟨fun _ _ => by simp [envGPlus, listMax0_eq_foldl],
      (fun _ _ h => by cases h), trivial⟩
  | case2 curStart x0 =>
    obtain ⟨hs1, hs2⟩ := hStart
    refine ⟨fun t ht => ?_, (fun a rs h => by cases h; exact ⟨_, _, rfl, rfl⟩), ⟨hs2, trivial⟩⟩
    simp only [PWLFunc.evalFrom_nil, PWLFunc.evalFrom_cons, envGPlus,
      listMax0_eq_foldl, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      show ¬(t < curStart) by linarith, ↓reduceIte]
    by_cases heq : t = curStart
    · subst t; simp only [↓reduceIte]
      by_cases hlt : x0 < curStart
      · simp only [hlt, hs2, and_self, ↓reduceIte]; exact (max_eq_right (by linarith)).symm
      · have h0 : curStart = x0 := le_antisymm (not_lt.mp hlt) hs1
        subst h0; simp
    · simp only [heq, ↓reduceIte]
      have hgt : curStart < t := lt_of_le_of_ne ht (Ne.symm heq)
      by_cases hlt : t < x0 + r
      · simp only [hlt, show x0 < t by linarith, and_self, ↓reduceIte]
        rw [max_eq_right (by linarith)]; ring
      · simp only [hlt, and_false, ↓reduceIte, max_self]
        split_ifs <;> ring
  | case3 curStart x0 x1 rest hgap ih =>
    obtain ⟨hs1, hs2⟩ := hStart
    have hTailS := (List.pairwise_cons.mp hStrict).2
    obtain ⟨hEval, hFirst, hS⟩ := ih hTailS ⟨le_rfl, by linarith⟩
    obtain ⟨q, qs, hqEq, hqx⟩ := hFirst x1 rest rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    refine ⟨fun t ht => ?_, (fun a rs h => by cases h; exact ⟨_, _, rfl, rfl⟩), ?_⟩
    · simp only [PWLFunc.evalFrom_cons, show ¬(t < curStart) by linarith,
      ↓reduceIte]
      by_cases hlt0 : t < x0 + r
      · have hAllZero : ∀ y ∈ x1 :: rest, ¬(y < t ∧ t < y + r) := fun y hy ⟨h1, _⟩ => by
          have hyGe : x1 ≤ y := by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy')
          linarith
        have hVal : envGPlus r (x0 :: x1 :: rest) t = max 0 (t - x0) := by
          apply le_antisymm
          · rw [envGPlus, listMax0_le_iff]
            refine ⟨le_max_left _ _, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]
            · simp [hAllZero y hy']
          · apply max_le (listMax0_nonneg _)
            by_cases hx0 : x0 < t
            · exact le_listMax0_of_mem (List.mem_map.mpr ⟨x0, by simp, by simp [hx0, hlt0]⟩)
            · exact le_trans (by linarith) (listMax0_nonneg _)
        rw [hVal]
        by_cases heq : t = curStart
        · subst t; simp only [↓reduceIte]; exact (max_eq_right (by linarith)).symm
        · simp only [heq, hlt0, ↓reduceIte]; rw [max_eq_right (by linarith)]; ring
      · have hge0 : x0 + r ≤ t := not_lt.mp hlt0
        simp only [show t ≠ curStart by linarith, hlt0, ↓reduceIte]
        by_cases heq0 : t = x0 + r
        · subst t; simp only [↓reduceIte]
          symm; apply le_antisymm
          · rw [envGPlus, listMax0_le_iff]
            refine ⟨le_rfl, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · simp
            · have hyGe : x1 ≤ y := by
                rcases List.mem_cons.mp hy' with rfl | hy''
                · exact le_rfl
                · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
              simp only [show ¬(y < x0 + r ∧ x0 + r < y + r) by intro ⟨h1, _⟩; linarith,
                ↓reduceIte]
              exact le_rfl
          · exact listMax0_nonneg _
        · simp only [heq0, ↓reduceIte]
          by_cases hlt1 : t < x1
          · rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx, hlt1,
            ↓reduceIte, zero_mul, zero_add]
            symm; apply le_antisymm
            · rw [envGPlus, listMax0_le_iff]
              refine ⟨le_rfl, fun v hv => ?_⟩
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
              rcases List.mem_cons.mp hy with rfl | hy'
              · simp [hlt0]
              · have hyGe : x1 ≤ y := by
                  rcases List.mem_cons.mp hy' with rfl | hy''
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp hTailS).1 y hy'')
                simp [show ¬(y < t ∧ t < y + r) by intro ⟨h1, _⟩; linarith]
            · exact listMax0_nonneg _
          · have hge1 : x1 ≤ t := not_lt.mp hlt1
            rw [hEval t hge1]
            have hx0Drop : (if x0 < t ∧ t < x0 + r then t - x0 else 0) = 0 := by simp [hlt0]
            simp only [envGPlus, listMax0_eq_foldl, List.map_cons, List.foldl_cons,
              hx0Drop, max_self]
    · rw [hqEq]
      exact ⟨hs2, by rw [hqx]; exact hgap, by simpa [hqEq] using hS⟩
  | case4 curStart x0 x1 rest hnogap ih =>
    obtain ⟨hs1, hs2⟩ := hStart
    have hHead := (List.pairwise_cons.mp hStrict).1
    have hTailS := (List.pairwise_cons.mp hStrict).2
    have hx01 : x0 < x1 := hHead x1 (by simp)
    obtain ⟨hEval, hFirst, hS⟩ := ih hTailS ⟨not_lt.mp hnogap, by linarith⟩
    obtain ⟨q, qs, hqEq, hqx⟩ := hFirst x1 rest rfl
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_step]
    refine ⟨fun t ht => ?_, (fun a rs h => by cases h; exact ⟨_, _, rfl, rfl⟩), ?_⟩
    · simp only [PWLFunc.evalFrom_cons, show ¬(t < curStart) by linarith,
      ↓reduceIte]
      by_cases hlt0 : t < x0 + r
      · have hVal : envGPlus r (x0 :: x1 :: rest) t = t - x0 := by
          apply le_antisymm
          · rw [envGPlus, listMax0_le_iff]
            refine ⟨by linarith, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · split_ifs <;> linarith
            · have hyGt : x0 < y := hHead y hy'
              split_ifs <;> linarith
          · by_cases hx0 : x0 < t
            · exact le_listMax0_of_mem (List.mem_map.mpr ⟨x0, by simp, by simp [hx0, hlt0]⟩)
            · have hEq0 : t = x0 := le_antisymm (not_lt.mp hx0) (by linarith)
              rw [hEq0, sub_self]; exact listMax0_nonneg _
        rw [hVal]
        by_cases heq : t = curStart
        · subst t; simp
        · rw [hqEq]
          simp only [heq, PWLFunc.evalFrom_cons, hqx, hlt0, ↓reduceIte]; ring
      · have hge0 : x0 + r ≤ t := not_lt.mp hlt0
        simp only [show t ≠ curStart by linarith, ↓reduceIte]
        have hEqEval : PWLFunc.evalFrom 1 (-x0) (buildGPlusAux r (x0 + r) (x1 :: rest)).ret t =
            PWLFunc.evalFrom 0 0 (buildGPlusAux r (x0 + r) (x1 :: rest)).ret t := by
          rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx, hlt0, ↓reduceIte]
        rw [hEqEval, hEval t hge0]
        have hx0Drop : (if x0 < t ∧ t < x0 + r then t - x0 else 0) = 0 := by simp [hlt0]
        simp only [envGPlus, listMax0_eq_foldl, List.map_cons, List.foldl_cons,
          hx0Drop, max_self]
    · rw [hqEq]
      exact ⟨by rw [hqx]; exact hs2, by simpa [hqEq] using hS⟩

/-- Build `G⁺` from a deduplicated sorted list of `x`-coordinates. -/
noncomputable def computeGPlus (r : ℝ) (xs : List ℝ) : TimeSpaceM (List PWLPiece) :=
  match xs with
  | [] => ⟨[], 1, 1⟩
  | x0 :: _ => buildGPlusAux r x0 xs

/-- Compute explicit piecewise-linear `G` for `pts` (sorted by `x`, `|p.2 - yMid| < r`) in `O(n)`
time and `O(n)` space. -/
noncomputable def computeG (r : ℝ) (pts : List (ℝ × ℝ)) : TimeSpaceM (List PWLPiece) := do
  let rawXs := pts.map Prod.fst
  TimeSpaceM.step (pts.length + 1) (pts.length + 1)
  let xs ← TimeSpaceM.withSpace (pts.length + 1) (dedupSorted rawXs)
  let gm ← TimeSpaceM.withSpace (2 * pts.length + 2) (buildGMinusAux r 0 xs)
  let gp ← TimeSpaceM.withSpace (4 * pts.length + 4) (computeGPlus r xs)
  TimeSpaceM.withSpace (6 * pts.length + 6) (PWLFunc.pwlMax gm gp)

/-- Correctness, sortedness, and linear size bound for `computeG`. -/
theorem computeG_spec {yMid r : ℝ} (hr : 0 < r) {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) pts)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r) :
    (∀ t, PWLFunc.eval (computeG r pts).ret t = envG yMid r pts t) ∧
    PWLFunc.StrictlySorted (computeG r pts).ret ∧
    (computeG r pts).ret.length ≤ 8 * pts.length := by
  have hSortRaw : List.Pairwise (· ≤ ·) (pts.map Prod.fst) := List.pairwise_map.mpr hSort
  obtain ⟨hStrict, hMemXs⟩ := dedupSorted_spec (pts.map Prod.fst) hSortRaw
  have hLenXs := dedupSorted_length (pts.map Prod.fst)
  set xs := (dedupSorted (pts.map Prod.fst)).ret
  obtain ⟨hEm, hFm, hSm⟩ := buildGMinusAux_spec hr 0 xs hStrict
  have hLm := buildGMinusAux_length r 0 xs
  set gm := (buildGMinusAux r 0 xs).ret
  set gp := (computeGPlus r xs).ret
  have hgpSpec : (∀ t, PWLFunc.eval gp t = envGPlus r xs t) ∧
      PWLFunc.StrictlySorted gp ∧ gp.length ≤ 2 * xs.length := by
    cases hxs : xs with
    | nil =>
      refine ⟨fun _ => by
          simp [gp, computeGPlus, hxs, PWLFunc.eval_eq_evalFrom, envGPlus,
            listMax0_eq_foldl],
        by simp [gp, computeGPlus, hxs],
        by simp [gp, computeGPlus, hxs]⟩
    | cons x0 rest =>
      obtain ⟨hEp, hFp, hSp⟩ :=
        buildGPlusAux_spec hr x0 (x0 :: rest) (hxs ▸ hStrict) ⟨le_rfl, by linarith⟩
      have hLp := buildGPlusAux_length r x0 (x0 :: rest)
      obtain ⟨q, qs, hqEq, hqx⟩ := hFp x0 rest rfl
      refine ⟨fun t => ?_, by simpa [gp, computeGPlus, hxs] using hSp,
        by simpa [gp, computeGPlus, hxs] using hLp⟩
      simp only [gp, computeGPlus, hxs, PWLFunc.eval_eq_evalFrom]
      by_cases hlt : t < x0
      · rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx, hlt, ↓reduceIte,
        zero_mul, zero_add]
        symm; apply le_antisymm
        · rw [envGPlus, listMax0_le_iff]
          refine ⟨le_rfl, fun v hv => ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          have hyGe : x0 ≤ y := by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp (hxs ▸ hStrict)).1 y hy')
          simp [show ¬(y < t ∧ t < y + r) by intro ⟨h1, _⟩; linarith]
        · exact listMax0_nonneg _
      · exact hEp t (not_lt.mp hlt)
  have hgmSpec : ∀ t, PWLFunc.eval gm t = envGMinus r xs t := by
    intro t
    cases hxs : xs with
    | nil => simp [gm, hxs, buildGMinusAux, PWLFunc.eval_eq_evalFrom,
      envGMinus, listMax0_eq_foldl]
    | cons x0 rest =>
      obtain ⟨q, qs, hqEq, hqx, hqv⟩ := hFm x0 rest hxs
      simp only [PWLFunc.eval_eq_evalFrom]
      by_cases hlt : t < x0 - r
      · rw [hqEq]; simp only [PWLFunc.evalFrom_cons, hqx, hlt, ↓reduceIte,
        zero_mul, zero_add]
        symm; apply le_antisymm
        · rw [envGMinus, listMax0_le_iff]
          refine ⟨le_rfl, fun v hv => ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          have hyGe : x0 ≤ y := by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp (hxs ▸ hStrict)).1 y hy')
          simp [show ¬(y - r < t ∧ t < y) by intro ⟨h1, _⟩; linarith]
        · exact listMax0_nonneg _
      · by_cases heq : t = x0 - r
        · subst heq
          rw [hqEq]
          simp only [PWLFunc.evalFrom_cons, hqx, lt_irrefl, ↓reduceIte, hqv]
          symm; apply le_antisymm
          · rw [envGMinus, listMax0_le_iff]
            refine ⟨le_rfl, fun v hv => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            rcases List.mem_cons.mp hy with rfl | hy'
            · simp
            · have hyGe : x0 ≤ y := le_of_lt ((List.pairwise_cons.mp (hxs ▸ hStrict)).1 y hy')
              simp only [show ¬(y - r < x0 - r ∧ x0 - r < y) by intro ⟨h1, _⟩; linarith, ↓reduceIte]
              exact le_rfl
          · exact listMax0_nonneg _
        · have hgt : x0 - r < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have := hEm t (by simp [hxs, hgt])
          simpa [gm, hxs] using this
  obtain ⟨hMaxEval, hMaxS, hMaxLen⟩ := PWLFunc.pwlMax_spec hSm hgpSpec.2.1
  have hRet : (computeG r pts).ret = (PWLFunc.pwlMax gm gp).ret := rfl
  rw [hRet]
  refine ⟨fun t => ?_, hMaxS, ?_⟩
  · rw [hMaxEval t, hgmSpec t, hgpSpec.1 t]
    have hPointDecomp : ∀ p ∈ pts, gPoint yMid r p t =
        max (if p.1 - r < t ∧ t < p.1 then p.1 - t else 0)
            (if p.1 < t ∧ t < p.1 + r then t - p.1 else 0) := fun p hp => by
      have hpy := hY p hp
      have hdist : dist p (t, yMid) < r ↔ p.1 - r < t ∧ t < p.1 + r := by
        rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
        exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨by linarith, by linarith⟩,
               fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, hpy⟩⟩
      simp only [gPoint_eq_ite, hdist]
      by_cases h1 : p.1 - r < t ∧ t < p.1
      · have hlt : p.1 - r < t ∧ t < p.1 + r := ⟨h1.1, by linarith [h1.2]⟩
        have hnot2 : ¬(p.1 < t) := by linarith [h1.2]
        simp only [h1.1, h1.2, hlt.2, hnot2, and_self, false_and, ↓reduceIte]
        rw [abs_of_pos (by linarith [h1.2]), max_eq_left (by linarith [h1.2])]
      · by_cases h2 : p.1 < t ∧ t < p.1 + r
        · have hlt : p.1 - r < t ∧ t < p.1 + r := ⟨by linarith [h2.1], h2.2⟩
          have hnot1 : ¬(t < p.1) := by linarith [h2.1]
          simp only [hlt.1, h2.1, h2.2, hnot1, and_self, and_false, ↓reduceIte]
          rw [abs_of_neg (by linarith [h2.1]), neg_sub, max_eq_right (by linarith [h2.1])]
        · simp only [h1, h2, ↓reduceIte, max_self]
          split_ifs with hc
          · have heq : t = p.1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · exact h1 ⟨hc.1, h⟩
              · exact h2 ⟨h, hc.2⟩
            subst heq; simp
          · rfl
    apply le_antisymm
    · apply max_le
      · rw [envGMinus, listMax0_le_iff]
        refine ⟨listMax0_nonneg _, fun v hv => ?_⟩
        obtain ⟨xi, hxi, rfl⟩ := List.mem_map.mp hv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hMemXs xi).mp hxi)
        exact le_trans (by rw [hPointDecomp p hp]; exact le_max_left _ _)
          (le_listMax0_of_mem (List.mem_map_of_mem hp))
      · rw [envGPlus, listMax0_le_iff]
        refine ⟨listMax0_nonneg _, fun v hv => ?_⟩
        obtain ⟨xi, hxi, rfl⟩ := List.mem_map.mp hv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hMemXs xi).mp hxi)
        exact le_trans (by rw [hPointDecomp p hp]; exact le_max_right _ _)
          (le_listMax0_of_mem (List.mem_map_of_mem hp))
    · rw [envG_eq_listMax0, listMax0_le_iff]
      refine ⟨le_trans (listMax0_nonneg _) (le_max_left _ _), fun v hv => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      rw [hPointDecomp p hp]
      have hxi : p.1 ∈ xs := (hMemXs p.1).mpr (List.mem_map_of_mem hp)
      exact max_le_max (le_listMax0_of_mem (List.mem_map_of_mem hxi))
        (le_listMax0_of_mem (List.mem_map_of_mem hxi))
  · simp only [List.length_map] at hLenXs
    have hgpL := hgpSpec.2.2
    omega

/-- Time bound for `computeG`: `≤ 8 * pts.length + 5`. -/
theorem computeG_time (r : ℝ) (pts : List (ℝ × ℝ)) :
    (computeG r pts).time ≤ 8 * pts.length + 5 := by
  set xs := (dedupSorted (pts.map Prod.fst)).ret
  have hd := dedupSorted_time (pts.map Prod.fst)
  have hLenXs : xs.length ≤ pts.length := by
    simpa [xs] using dedupSorted_length (pts.map Prod.fst)
  have hm := buildGMinusAux_time r 0 xs
  have hLm := buildGMinusAux_length r 0 xs
  have hp : (computeGPlus r xs).time ≤ xs.length + 1 := by
    cases hxs : xs with
    | nil => simp [computeGPlus]
    | cons x0 rest => simpa [computeGPlus, hxs] using buildGPlusAux_time r x0 (x0 :: rest)
  have hLp : (computeGPlus r xs).ret.length ≤ 2 * xs.length := by
    cases hxs : xs with
    | nil => simp [computeGPlus]
    | cons x0 rest => simpa [computeGPlus, hxs] using buildGPlusAux_length r x0 (x0 :: rest)
  have hmax := PWLFunc.pwlMax_time (buildGMinusAux r 0 xs).ret (computeGPlus r xs).ret
  simp only [List.length_map] at hd
  simp only [computeG, TimeSpaceM.time_bind,
    TimeSpaceM.time_step, TimeSpaceM.ret_withSpace, TimeSpaceM.time_withSpace]
  change (pts.length + 1) + ((dedupSorted (pts.map Prod.fst)).time +
    ((buildGMinusAux r 0 xs).time + ((computeGPlus r xs).time +
      (PWLFunc.pwlMax (buildGMinusAux r 0 xs).ret (computeGPlus r xs).ret).time))) ≤
    8 * pts.length + 5
  omega

/-- Space bound for `computeG`: `≤ 14 * pts.length + 8`. -/
theorem computeG_space (r : ℝ) (pts : List (ℝ × ℝ)) :
    (computeG r pts).space ≤ 14 * pts.length + 8 := by
  set xs := (dedupSorted (pts.map Prod.fst)).ret
  have hd := dedupSorted_space (pts.map Prod.fst)
  have hLenXs : xs.length ≤ pts.length := by
    simpa [xs] using dedupSorted_length (pts.map Prod.fst)
  have hm := buildGMinusAux_space r 0 xs
  have hLm := buildGMinusAux_length r 0 xs
  have hp : (computeGPlus r xs).space ≤ 2 * xs.length + 2 := by
    cases hxs : xs with
    | nil => simp [computeGPlus]
    | cons x0 rest => simpa [computeGPlus, hxs] using buildGPlusAux_space r x0 (x0 :: rest)
  have hLp : (computeGPlus r xs).ret.length ≤ 2 * xs.length := by
    cases hxs : xs with
    | nil => simp [computeGPlus]
    | cons x0 rest => simpa [computeGPlus, hxs] using buildGPlusAux_length r x0 (x0 :: rest)
  have hmax := PWLFunc.pwlMax_space (buildGMinusAux r 0 xs).ret (computeGPlus r xs).ret
  simp only [List.length_map] at hd
  simp only [computeG, TimeSpaceM.space_bind,
    TimeSpaceM.space_step, TimeSpaceM.ret_withSpace, TimeSpaceM.space_withSpace]
  change max (pts.length + 1)
    (max (pts.length + 1 + (dedupSorted (pts.map Prod.fst)).space)
      (max (2 * pts.length + 2 + (buildGMinusAux r 0 xs).space)
        (max (4 * pts.length + 4 + (computeGPlus r xs).space)
          (6 * pts.length + 6 +
            (PWLFunc.pwlMax (buildGMinusAux r 0 xs).ret (computeGPlus r xs).ret).space)))) ≤
    14 * pts.length + 8
  omega

end Papers.arxiv_1811_06217

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1810_07422.NK2Sweeps

/-!
# Same-Direction Monotone-Piles DP Sweep for Algorithm 2

This module implements and verifies `sameDirPilesSweep` (`main.tex:373-386`, extended for in-place
`i = k`), performing the intra-part DP transition across `r ≤ min(k, |S_ℓ|)` same-direction
monotone piles in $O((r + 1) |S_\ell| + r^2)$ time.

## Main definitions

* `Papers.arxiv_1810_07422.buildPileOf`: builds the index-to-pile lookup table in $O(|S_\ell|)$
  time.
* `Papers.arxiv_1810_07422.sameDirPilesSweep`: position-order sweep across same-direction piles.

## Main results

* `Papers.arxiv_1810_07422.sameDirPilesSweep_spec`: soundness, optimality (including in-place
  transitivity for `i = k`), and $O((r + 1) |S_\ell| + r^2)$ time bound.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section SameDirPilesSweep

variable {α : Type*} {n : ℕ}

private theorem idx_lt_sq {a b m : ℕ} (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  have h1 : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Build lookup table mapping `j - l` to its pile index `a < piles.size` in $O(|S_\ell|)$ time. -/
private def fillPileOfList (l : ℕ) (a : ℕ) :
    List (Fin n) → Array ℕ → TimeM ℕ (Array ℕ)
  | [], arr => pure arr
  | j :: js, arr => do
    TimeM.tick 1
    let idx := j.val - l
    let arr' := if h : idx < arr.size then arr.set idx a h else arr
    fillPileOfList l a js arr'

private theorem fillPileOfList_size (l a : ℕ) :
    ∀ (js : List (Fin n)) (arr : Array ℕ), (fillPileOfList l a js arr).ret.size = arr.size
  | [], _ => rfl
  | j :: js, arr => by
    simp only [fillPileOfList, TimeM.ret_bind]
    rw [fillPileOfList_size]
    split_ifs <;> simp

private theorem fillPileOfList_spec (l a : ℕ) (js : List (Fin n)) (arr : Array ℕ) :
    let out := fillPileOfList l a js arr
    out.ret.size = arr.size ∧
      (∀ u (hu : u < arr.size), (∀ j ∈ js, j.val - l ≠ u) →
        out.ret[u]'(by rw [fillPileOfList_size]; exact hu) = arr[u]'hu) ∧
      (∀ j ∈ js, ∀ (hlt : j.val - l < arr.size),
        out.ret[j.val - l]'(by rw [fillPileOfList_size]; exact hlt) = a) ∧
      out.time = js.length := by
  induction js generalizing arr with
  | nil => simp [fillPileOfList]
  | cons j js ih =>
    set arr1 := if h : j.val - l < arr.size then arr.set (j.val - l) a h else arr
    have hsz1 : arr1.size = arr.size := by dsimp only [arr1]; split_ifs <;> simp
    have hrec := ih arr1
    have hout_ret : (fillPileOfList l a (j :: js) arr).ret = (fillPileOfList l a js arr1).ret := by
      rw [fillPileOfList]; simp only [TimeM.ret_bind, arr1]
    have hout_time :
        (fillPileOfList l a (j :: js) arr).time = 1 + (fillPileOfList l a js arr1).time := by
      rw [fillPileOfList]; simp only [TimeM.time_bind, TimeM.time_tick, arr1]
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨by rw [hrec.1, hsz1], fun u hu hne => ?_, fun x hx hlt => ?_,
      by rw [hrec.2.2.2]; simp; omega⟩
    · rw [hrec.2.1 u (by omega) (fun x hx => hne x (List.mem_cons_of_mem j hx))]
      dsimp only [arr1]
      split_ifs with hj
      · exact Array.getElem_set_ne hj hu (hne j (by simp))
      · rfl
    · by_cases hxjs : x ∈ js
      · exact hrec.2.2.1 x hxjs (by omega)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · by_cases hsame : ∃ y ∈ js, y.val - l = x.val - l
          · obtain ⟨y, hy, hyeq⟩ := hsame
            have h1 := hrec.2.2.1 y hy (by omega)
            simpa [hyeq] using h1
          · push Not at hsame
            rw [hrec.2.1 (x.val - l) (by omega) hsame]
            dsimp only [arr1]
            simp only [hlt, ↓reduceDIte, Array.getElem_set_self]
        · exact absurd hx' hxjs

private def buildPileOfAux (l : ℕ) (piles : Array (List (Fin n)))
    (a : ℕ) (arr : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if ha : a < piles.size then do
    let arr' ← fillPileOfList l a piles[a] arr
    buildPileOfAux l piles (a + 1) arr'
  else
    pure arr
termination_by piles.size - a

/-- Build array `pileOf` of size `r - l` such that `pileOf[j.val - l] = a` for `j ∈ piles[a]`. -/
def buildPileOf (l r : ℕ) (piles : Array (List (Fin n))) : TimeM ℕ (Array ℕ) := do
  TimeM.tick (r - l)
  buildPileOfAux l piles 0 (Array.replicate (r - l) 0)

private theorem buildPileOfAux_size (l : ℕ) (piles : Array (List (Fin n))) :
    ∀ (a : ℕ) (arr : Array ℕ), (buildPileOfAux l piles a arr).ret.size = arr.size := by
  intro a
  induction hrem : piles.size - a generalizing a with
  | zero =>
    intro arr
    have hnot : ¬ a < piles.size := by omega
    rw [buildPileOfAux]; simp [hnot]
  | succ d ih =>
    intro arr
    have ha : a < piles.size := by omega
    rw [buildPileOfAux]
    simp only [ha, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (a + 1) (by omega), fillPileOfList_size]

/-- `buildPileOf` produces an array of size `r - l`. -/
theorem buildPileOf_size (l r : ℕ) (piles : Array (List (Fin n))) :
    (buildPileOf l r piles).ret.size = r - l := by
  simp [buildPileOf, buildPileOfAux_size]

private theorem buildPileOfAux_spec (l : ℕ) (piles : Array (List (Fin n))) :
    ∀ (a : ℕ) (arr : Array ℕ),
      (∀ (p : ℕ), p < a → ∀ (hpl : p < piles.size) (j : Fin n),
        j ∈ piles[p]'hpl → ∀ (hlt : j.val - l < arr.size), arr[j.val - l]'hlt = p) →
      (∀ (p q : ℕ) (hp : p < piles.size) (hq : q < piles.size), p ≠ q →
        ∀ j, j ∈ piles[p]'hp → j ∉ piles[q]'hq) →
      (∀ (p : ℕ) (hp : p < piles.size) (j : Fin n), j ∈ piles[p]'hp → l ≤ j.val) →
      let out := buildPileOfAux l piles a arr
      out.ret.size = arr.size ∧
        (∀ (p : ℕ) (hp : p < piles.size) (j : Fin n),
          j ∈ piles[p]'hp → ∀ (hlt : j.val - l < arr.size),
            out.ret[j.val - l]'(by rw [buildPileOfAux_size]; exact hlt) = p) ∧
        out.time = (piles.toList.drop a).flatten.length := by
  intro a
  induction hrem : piles.size - a generalizing a with
  | zero =>
    intro arr hprev _ _
    have hnot : ¬ a < piles.size := by omega
    have hout_ret : (buildPileOfAux l piles a arr).ret = arr := by
      rw [buildPileOfAux]; simp [hnot]
    have hout_time : (buildPileOfAux l piles a arr).time = 0 := by
      rw [buildPileOfAux]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨trivial, fun p hp j hj hlt => hprev p (by omega) hp j hj hlt, ?_⟩
    rw [List.drop_of_length_le (by simp; omega)]; rfl
  | succ d ih =>
    intro arr hprev hdisj hge
    have ha : a < piles.size := by omega
    have hfill := fillPileOfList_spec l a (piles[a]'ha) arr
    set arr1 := (fillPileOfList l a (piles[a]'ha) arr).ret
    have hprev1 : ∀ (p : ℕ) (hp : p < a + 1) (hpl : p < piles.size) (j : Fin n),
        j ∈ piles[p]'hpl → ∀ (hlt : j.val - l < arr1.size), arr1[j.val - l]'hlt = p := by
      intro p hp hpl j hj hlt
      have hlt0 : j.val - l < arr.size := by rw [← hfill.1]; exact hlt
      by_cases hpa : p = a
      · subst hpa; exact hfill.2.2.1 j hj hlt0
      · rw [hfill.2.1 (j.val - l) hlt0]
        · exact hprev p (by omega) hpl j hj hlt0
        · intro x hx heq
          have hlj := hge p hpl j hj
          have hlx := hge a ha x hx
          have hxj : x = j := Fin.ext (by omega)
          exact hdisj p a hpl ha hpa j hj (hxj ▸ hx)
    have hrec := ih (a + 1) (by omega) arr1 hprev1 hdisj hge
    have hout_ret : (buildPileOfAux l piles a arr).ret =
        (buildPileOfAux l piles (a + 1) arr1).ret := by
      rw [buildPileOfAux]; simp only [ha, ↓reduceDIte, TimeM.ret_bind, arr1]
    have hout_time : (buildPileOfAux l piles a arr).time =
        (fillPileOfList l a (piles[a]'ha) arr).time +
          (buildPileOfAux l piles (a + 1) arr1).time := by
      rw [buildPileOfAux]; simp only [ha, ↓reduceDIte, TimeM.time_bind, arr1]
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨by rw [hrec.1, hfill.1], fun p hp j hj hlt =>
        hrec.2.1 p hp j hj (by rw [hfill.1]; exact hlt), ?_⟩
    rw [hrec.2.2, hfill.2.2.2]
    have hdrop : piles.toList.drop a = piles[a]'ha :: piles.toList.drop (a + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using ha)]; simp
    rw [hdrop, List.flatten_cons, List.length_append]

private theorem buildPileOf_spec (l r : ℕ) (piles : Array (List (Fin n)))
    (hdisj : ∀ (p q : ℕ) (hp : p < piles.size) (hq : q < piles.size), p ≠ q →
      ∀ j, j ∈ piles[p]'hp → j ∉ piles[q]'hq)
    (hrange : ∀ (p : ℕ) (hp : p < piles.size), InRange l r (piles[p]'hp)) :
    let out := buildPileOf l r piles
    out.ret.size = r - l ∧
      (∀ (p : ℕ) (hp : p < piles.size) (j : Fin n) (hj : j ∈ piles[p]'hp),
        out.ret[j.val - l]'(by
          rw [buildPileOf_size]
          have := inRange_iff.mp (hrange p hp) j hj
          omega) = p) ∧
      out.time = (r - l) + piles.toList.flatten.length := by
  have h := buildPileOfAux_spec l piles 0 (Array.replicate (r - l) 0)
    (fun _ hp => by omega) hdisj (fun p hp j hj => (inRange_iff.mp (hrange p hp) j hj).1)
  dsimp only
  simp only [buildPileOf, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  refine ⟨by rw [h.1, Array.size_replicate], fun p hp j hj => ?_, ?_⟩
  · exact h.2.1 p hp j hj (by have := inRange_iff.mp (hrange p hp) j hj; simp; omega)
  · simpa using h.2.2

/-- Advance pointer `ptr` along increasing-in-both-index-and-`lt` pile `pileB` while
`h < j ∧ lt (S h) (S j)`, updating `best`. -/
private def advancePilePtr (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (pileB : Array (Fin n)) (j : Fin n)
    (ptr : ℕ) (best : Option (ℕ × Fin n)) : TimeM ℕ (ℕ × Option (ℕ × Fin n)) :=
  if hptr : ptr < pileB.size then
    let h := pileB[ptr]
    if h < j ∧ lt (S h) (S j) then do
      TimeM.tick 1
      let hlen := readDPLen srcOpt dst h
      advancePilePtr S lt srcOpt dst pileB j (ptr + 1) (bestPair best hlen h)
    else
      pure (ptr, best)
  else
    pure (ptr, best)
termination_by pileB.size - ptr

private theorem advancePilePtr_le (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (pileB : Array (Fin n)) (j : Fin n) :
    ∀ (ptr : ℕ), ptr ≤ pileB.size → ∀ (best : Option (ℕ × Fin n)),
      (advancePilePtr S lt srcOpt dst pileB j ptr best).ret.1 ≤ pileB.size := by
  intro ptr
  induction hrem : pileB.size - ptr generalizing ptr with
  | zero =>
    intro hptr best
    have hnot : ¬ ptr < pileB.size := by omega
    rw [advancePilePtr]; simp [hnot, hptr]
  | succ d ih =>
    intro hptr best
    have hlt : ptr < pileB.size := by omega
    rw [advancePilePtr]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · simp only [TimeM.ret_bind]
      exact ih (ptr + 1) (by omega) (by omega) _
    · simpa using hptr

private theorem advancePilePtr_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (_hdst : dst.size = n) (_hsrc : ∀ s, srcOpt = some s → s.size = n)
    (pileB : Array (Fin n))
    (hpileB_pw : pileB.toList.Pairwise (fun u v => u < v ∧ lt (S u) (S v) = true))
    (j : Fin n) :
    ∀ (ptr : ℕ) (hptr : ptr ≤ pileB.size) (best : Option (ℕ × Fin n)),
      (∀ u (hu : u < ptr), pileB[u]'(by omega) < j ∧ lt (S (pileB[u]'(by omega))) (S j) = true) →
      (∀ p, best = some p →
        0 < p.1 ∧ p.1 = readDPLen srcOpt dst p.2 ∧
        ∃ u, ∃ (hu : u < ptr), pileB[u]'(by omega) = p.2) →
      (∀ u (hu : u < ptr), 0 < readDPLen srcOpt dst (pileB[u]'(by omega)) →
        ∃ bl bi, best = some (bl, bi) ∧ readDPLen srcOpt dst (pileB[u]'(by omega)) ≤ bl) →
      let out := advancePilePtr S lt srcOpt dst pileB j ptr best
      let ptr' := out.ret.1
      let best' := out.ret.2
      ptr ≤ ptr' ∧ ptr' ≤ pileB.size ∧
        (∀ u (hu : u < ptr'),
          have hle : ptr' ≤ pileB.size := advancePilePtr_le S lt srcOpt dst pileB j ptr hptr best
          pileB[u]'(by omega) < j ∧ lt (S (pileB[u]'(by omega))) (S j) = true) ∧
        (∀ u (hu : u < pileB.size), ptr' ≤ u →
          ¬ (pileB[u]'hu < j ∧ lt (S (pileB[u]'hu)) (S j) = true)) ∧
        (∀ p, best' = some p →
          0 < p.1 ∧ p.1 = readDPLen srcOpt dst p.2 ∧
          ∃ u, ∃ (hu : u < ptr'),
            have hle : ptr' ≤ pileB.size := advancePilePtr_le S lt srcOpt dst pileB j ptr hptr best
            pileB[u]'(by omega) = p.2) ∧
        (∀ u (hu : u < ptr'),
          have hle : ptr' ≤ pileB.size := advancePilePtr_le S lt srcOpt dst pileB j ptr hptr best
          0 < readDPLen srcOpt dst (pileB[u]'(by omega)) →
          ∃ bl bi, best' = some (bl, bi) ∧ readDPLen srcOpt dst (pileB[u]'(by omega)) ≤ bl) ∧
        out.time = ptr' - ptr := by
  intro ptr
  induction hrem : pileB.size - ptr generalizing ptr with
  | zero =>
    intro hptr best hlt_prev hbest_ok hbest_max
    have hnot : ¬ ptr < pileB.size := by omega
    have hout_ret : (advancePilePtr S lt srcOpt dst pileB j ptr best).ret = (ptr, best) := by
      rw [advancePilePtr]; simp [hnot]
    have hout_time : (advancePilePtr S lt srcOpt dst pileB j ptr best).time = 0 := by
      rw [advancePilePtr]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨le_rfl, hptr, hlt_prev, fun u hu hge => by omega, hbest_ok, hbest_max, by omega⟩
  | succ d ih =>
    intro hptr best hlt_prev hbest_ok hbest_max
    have hlt : ptr < pileB.size := by omega
    set h := pileB[ptr]'hlt
    by_cases hcond : h < j ∧ lt (S h) (S j) = true
    · set hlen := readDPLen srcOpt dst h
      have hbp := bestPair_spec
        (fun p => p.1 = readDPLen srcOpt dst p.2 ∧
          ∃ u, ∃ (hu : u < ptr + 1), pileB[u]'(by omega) = p.2)
        best hlen h
        (fun p hp => by
          obtain ⟨h1, h2, u, hu, heq⟩ := hbest_ok p hp
          exact ⟨h1, h2, u, by omega, heq⟩)
        (fun _ => ⟨rfl, ptr, by omega, rfl⟩)
      have hlt_next : ∀ u (hu : u < ptr + 1),
          pileB[u]'(by omega) < j ∧ lt (S (pileB[u]'(by omega))) (S j) = true := by
        intro u hu
        by_cases hup : u < ptr
        · exact hlt_prev u hup
        · have hueq : u = ptr := by omega
          subst hueq; exact hcond
      have hmax_next : ∀ u (hu : u < ptr + 1),
          0 < readDPLen srcOpt dst (pileB[u]'(by omega)) →
          ∃ bl bi, bestPair best hlen h = some (bl, bi) ∧
            readDPLen srcOpt dst (pileB[u]'(by omega)) ≤ bl := by
        intro u hu hpos
        by_cases hup : u < ptr
        · obtain ⟨bl, bi, hb, hle⟩ := hbest_max u hup hpos
          obtain ⟨bl', bi', hb', hle'⟩ := hbp.2.1 bl bi hb
          exact ⟨bl', bi', hb', le_trans hle hle'⟩
        · have hueq : u = ptr := by omega
          subst hueq
          exact hbp.2.2 hpos
      have hrem' : pileB.size - (ptr + 1) = d := by rw [← Nat.sub_sub, hrem]; rfl
      have hrec := ih (ptr + 1) hrem' hlt (bestPair best hlen h)
        hlt_next hbp.1 hmax_next
      set recOut := advancePilePtr S lt srcOpt dst pileB j (ptr + 1) (bestPair best hlen h)
      have hout_ret : (advancePilePtr S lt srcOpt dst pileB j ptr best).ret = recOut.ret := by
        rw [advancePilePtr]
        simp only [hlt, ↓reduceDIte, h, hcond, and_self, ↓reduceIte, TimeM.ret_bind, hlen, recOut]
      have hout_time :
          (advancePilePtr S lt srcOpt dst pileB j ptr best).time = 1 + recOut.time := by
        rw [advancePilePtr]
        simp only [hlt, ↓reduceDIte, h, hcond, and_self, ↓reduceIte, TimeM.time_bind,
          TimeM.time_tick, hlen, recOut]
      dsimp only
      simp only [hout_ret, hout_time]
      have h1 : ptr + 1 ≤ recOut.ret.1 := hrec.1
      have h2 : recOut.time = recOut.ret.1 - (ptr + 1) := hrec.2.2.2.2.2.2
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      omega
    · have hcond' : ¬ (h < j ∧ lt (S h) (S j)) := by simpa using hcond
      have hout_ret : (advancePilePtr S lt srcOpt dst pileB j ptr best).ret = (ptr, best) := by
        rw [advancePilePtr]; simp [hlt, h, hcond']
      have hout_time : (advancePilePtr S lt srcOpt dst pileB j ptr best).time = 0 := by
        rw [advancePilePtr]; simp [hlt, h, hcond']
      dsimp only
      simp only [hout_ret, hout_time]
      refine ⟨le_rfl, hptr, hlt_prev, fun u hu hge hbad => ?_, hbest_ok, hbest_max, by omega⟩
      by_cases hup : u = ptr
      · subst hup; exact hcond hbad
      · have hpw := (List.pairwise_iff_getElem.mp hpileB_pw) ptr u (by simpa using hlt)
          (by simpa using hu) (by omega)
        simp only [Array.getElem_toList] at hpw
        exact hcond ⟨lt_trans hpw.1 hbad.1, hcmp.trans (S h) (S (pileB[u]'hu)) (S j) hpw.2 hbad.2⟩

/-- Inner loop over all piles `b = 0, ..., r - 1` for a single position `j` in pile `a`. -/
private def sameDirInnerLoop (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) (a : ℕ) (j : Fin n)
    (b : ℕ) (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n))) (dst : Array (DPEntry n)) :
    TimeM ℕ (Array ℕ × Array (Option (ℕ × Fin n)) × Array (DPEntry n)) :=
  if hb : b < pilesArr.size then do
    TimeM.tick 2
    let idx := a * pilesArr.size + b
    let curPtr := ptrs[idx]?.getD 0
    let curBest := bests[idx]?.getD none
    let (ptr', best') ← advancePilePtr S lt srcOpt dst pilesArr[b] j curPtr curBest
    let ptrs' := if h1 : idx < ptrs.size then ptrs.set idx ptr' h1 else ptrs
    let bests' := if h2 : idx < bests.size then bests.set idx best' h2 else bests
    let dst' := match best' with
      | some (bl, bi) => relaxDP dst j bl bi predTag
      | none => dst
    sameDirInnerLoop S lt srcOpt pilesArr predTag a j (b + 1) ptrs' bests' dst'
  else
    pure (ptrs, bests, dst)
termination_by pilesArr.size - b

/-- Outer loop sweeping positions `cur = l, l + 1, ..., r - 1` in order. -/
private def sameDirOuterLoop (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (pileOf : Array ℕ) (predTag : Bool × ℕ) (l r : ℕ) (hr : r ≤ n)
    (cur : ℕ) (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n))) (dst : Array (DPEntry n)) :
    TimeM ℕ (Array (DPEntry n)) :=
  if hc : cur < r then do
    let j : Fin n := ⟨cur, lt_of_lt_of_le hc hr⟩
    let a := pileOf[cur - l]?.getD 0
    let (ptrs', bests', dst') ←
      sameDirInnerLoop S lt srcOpt pilesArr predTag a j 0 ptrs bests dst
    sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr (cur + 1) ptrs' bests' dst'
  else
    pure dst
termination_by r - cur

/-- Same-direction piles sweep (`main.tex:373-386`, extended to handle in-place `i = k`):
given a part `[l, r)` partitioned into `r_p ≤ min(k, r - l)` piles that are strictly increasing
in BOTH position and `lt`-value, sweeps `j = l, ..., r - 1` updating `dst[j]` from
`srcOpt` (or in-place from `dst` when `srcOpt = none`) in $O((r_p + 1) \cdot (r - l))$ time. -/
def sameDirPilesSweep (S : Fin n → α) (lt : α → α → Bool)
    (l r : ℕ) (hr : r ≤ n) (piles : Array (List (Fin n)))
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (predTag : Bool × ℕ) : TimeM ℕ (Array (DPEntry n)) := do
  let pilesArr ← pilesToArrays piles
  let pileOf ← buildPileOf l r piles
  let numP := pilesArr.size
  TimeM.tick (2 * numP * numP)
  let ptrs := Array.replicate (numP * numP) 0
  let bests := Array.replicate (numP * numP) none
  sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr l ptrs bests dst

private theorem sameDirInnerLoop_dst_size (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) (a : ℕ) (j : Fin n) :
    ∀ (b : ℕ) (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n))) (dst : Array (DPEntry n)),
      (sameDirInnerLoop S lt srcOpt pilesArr predTag a j b ptrs bests dst).ret.2.2.size =
        dst.size := by
  intro b
  induction hrem : pilesArr.size - b generalizing b with
  | zero =>
    intro ptrs bests dst
    have hnot : ¬ b < pilesArr.size := by omega
    rw [sameDirInnerLoop]; simp [hnot]
  | succ d ih =>
    intro ptrs bests dst
    have hb : b < pilesArr.size := by omega
    rw [sameDirInnerLoop]
    simp only [hb, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (b + 1) (by omega)]
    split
    · exact relaxDP_size dst j _ _ predTag
    · rfl

private theorem sameDirOuterLoop_size (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (pileOf : Array ℕ) (predTag : Bool × ℕ) (l r : ℕ) (hr : r ≤ n) :
    ∀ (cur : ℕ) (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n))) (dst : Array (DPEntry n)),
      (sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr cur ptrs bests dst).ret.size =
        dst.size := by
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro ptrs bests dst
    have hnot : ¬ cur < r := by omega
    rw [sameDirOuterLoop]; simp [hnot]
  | succ d ih =>
    intro ptrs bests dst
    have hc : cur < r := by omega
    rw [sameDirOuterLoop]
    simp only [hc, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (cur + 1) (by omega), sameDirInnerLoop_dst_size]

/-- `sameDirPilesSweep` preserves the size of `dst`. -/
theorem sameDirPilesSweep_size (S : Fin n → α) (lt : α → α → Bool)
    (l r : ℕ) (hr : r ≤ n) (piles : Array (List (Fin n)))
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (predTag : Bool × ℕ) :
    (sameDirPilesSweep S lt l r hr piles srcOpt dst predTag).ret.size = dst.size := by
  simp [sameDirPilesSweep, sameDirOuterLoop_size]

/-- Invariant for the `r_p × r_p` pointer and running-max tables after visiting `[l, cur)`. -/
private structure SameDirInv (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (l cur : ℕ) (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n)))
    (dst : Array (DPEntry n)) : Prop where
  ptrs_sz : ptrs.size = pilesArr.size * pilesArr.size
  bests_sz : bests.size = pilesArr.size * pilesArr.size
  ptr_le : ∀ (a b : ℕ) (ha : a < pilesArr.size) (hb : b < pilesArr.size),
    ptrs[a * pilesArr.size + b]'(ptrs_sz ▸ idx_lt_sq ha hb) ≤ (pilesArr[b]'hb).size
  /-- Every index `< ptr[a, b]` lies strictly before `cur`, AND before every unvisited element
  of `pile[a]` (both in position and `lt`-value). -/
  ptr_lt_cur : ∀ (a b : ℕ) (ha : a < pilesArr.size) (hb : b < pilesArr.size)
    (u : ℕ) (hu : u < ptrs[a * pilesArr.size + b]'(ptrs_sz ▸ idx_lt_sq ha hb)),
    ((pilesArr[b]'hb)[u]'(Nat.lt_of_lt_of_le hu (ptr_le a b ha hb))).val < cur
  ptr_lt_unvisited : ∀ (a b : ℕ) (ha : a < pilesArr.size) (hb : b < pilesArr.size)
    (j : Fin n), j ∈ (pilesArr[a]'ha).toList → cur ≤ j.val →
    ∀ (u : ℕ) (hu : u < ptrs[a * pilesArr.size + b]'(ptrs_sz ▸ idx_lt_sq ha hb)),
      let h := (pilesArr[b]'hb)[u]'(Nat.lt_of_lt_of_le hu (ptr_le a b ha hb))
      h < j ∧ lt (S h) (S j) = true
  best_ok : ∀ (a b : ℕ) (ha : a < pilesArr.size) (hb : b < pilesArr.size) (p : ℕ × Fin n),
    bests[a * pilesArr.size + b]'(bests_sz ▸ idx_lt_sq ha hb) = some p →
    0 < p.1 ∧ p.1 = readDPLen srcOpt dst p.2 ∧
    ∃ u, ∃ (hu : u < ptrs[a * pilesArr.size + b]'(ptrs_sz ▸ idx_lt_sq ha hb)),
      (pilesArr[b]'hb)[u]'(Nat.lt_of_lt_of_le hu (ptr_le a b ha hb)) = p.2
  best_max : ∀ (a b : ℕ) (ha : a < pilesArr.size) (hb : b < pilesArr.size)
    (u : ℕ) (hu : u < ptrs[a * pilesArr.size + b]'(ptrs_sz ▸ idx_lt_sq ha hb)),
    let h := (pilesArr[b]'hb)[u]'(Nat.lt_of_lt_of_le hu (ptr_le a b ha hb))
    0 < readDPLen srcOpt dst h →
    ∃ bl bi, bests[a * pilesArr.size + b]'(bests_sz ▸ idx_lt_sq ha hb) = some (bl, bi) ∧
      readDPLen srcOpt dst h ≤ bl

/-- Sum of all pointer values in `ptrs`. -/
private def ptrSum (ptrs : Array ℕ) : ℕ :=
  ptrs.toList.sum

private theorem ptrSum_set {ptrs : Array ℕ} {idx v : ℕ} (hi : idx < ptrs.size)
    (hle : ptrs[idx]'hi ≤ v) :
    ptrSum (ptrs.set idx v hi) = ptrSum ptrs + (v - ptrs[idx]'hi) := by
  have h1 : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l[k]'hk ≤ v →
      (l.set k v).sum = l.sum + (v - l[k]'hk) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
      intro k hk hle'
      cases k with
      | zero => simp at hle' ⊢; omega
      | succ k =>
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at hle' ⊢
        have := ih k (by simp at hk; omega) hle'
        omega
  unfold ptrSum
  rw [Array.toList_set]
  exact h1 ptrs.toList idx (by simpa using hi) (by simpa using hle)

private theorem ptrSum_le_bound {pilesArr : Array (Array (Fin n))} {ptrs : Array ℕ}
    (hsz : ptrs.size = pilesArr.size * pilesArr.size)
    (hle : ∀ (a b : ℕ) (ha : a < pilesArr.size) (hb : b < pilesArr.size),
      ptrs[a * pilesArr.size + b]'(by rw [hsz]; exact idx_lt_sq ha hb) ≤ (pilesArr[b]'hb).size) :
    ptrSum ptrs ≤ pilesArr.size * (pilesArr.toList.map Array.size).sum := by
  set m := pilesArr.size
  have hrow : ∀ (a : ℕ) (ha : a < m),
      ((List.range m).map fun b =>
        if hb : b < m then ptrs[a * m + b]'(by rw [hsz]; exact idx_lt_sq ha hb) else 0).sum ≤
        (pilesArr.toList.map Array.size).sum := by
    intro a ha
    have hmap_eq : (pilesArr.toList.map Array.size) =
        (List.range m).map (fun b => if hb : b < m then (pilesArr[b]'hb).size else 0) := by
      apply List.ext_getElem
      · simp [m]
      · intro i hi1 hi2
        have him : i < m := by
          simpa only [List.length_map, Array.length_toList] using hi1
        simp [him]
    rw [hmap_eq]
    have hle_sum : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hfg x (by simp)
        have := ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))
        omega
    refine hle_sum (List.range m) _ _ fun b hb => ?_
    rw [List.mem_range] at hb
    simp only [hb, ↓reduceDIte]
    exact hle a b ha hb
  -- Rewrite `ptrSum ptrs` as double sum over `a < m`, `b < m`
  have hsum_eq : ptrSum ptrs =
      ((List.range m).map fun a =>
        ((List.range m).map fun b =>
          if hab : a * m + b < ptrs.size then ptrs[a * m + b]'hab else 0).sum).sum := by
    have hgen : ∀ k, k ≤ m →
        (ptrs.toList.take (k * m)).sum =
        ((List.range k).map fun a =>
          ((List.range m).map fun b =>
            if hab : a * m + b < ptrs.size then ptrs[a * m + b]'hab else 0).sum).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ← ih (by omega)]
        have hkm1 : (k + 1) * m ≤ ptrs.size := by
          rw [hsz]; exact Nat.mul_le_mul_right m hk
        have hkm0 : k * m ≤ ptrs.size := by
          rw [hsz]; exact Nat.mul_le_mul_right m (Nat.le_of_succ_le hk)
        have hslice : ptrs.toList.take ((k + 1) * m) =
            ptrs.toList.take (k * m) ++
              ((List.range m).map fun b =>
                if hab : k * m + b < ptrs.size then ptrs[k * m + b]'hab else 0) := by
          apply List.ext_getElem
          · simp only [List.length_take, Array.length_toList, List.length_append, List.length_map,
              List.length_range, Nat.min_eq_left hkm1, Nat.min_eq_left hkm0]
            rw [Nat.add_mul, Nat.one_mul]
          · intro i hi1 hi2
            have hi_km : (ptrs.toList.take (k * m)).length = k * m := by
              simp only [List.length_take, Array.length_toList, Nat.min_eq_left hkm0]
            have hi_lt : i < (k + 1) * m := by
              simp only [List.length_take, Array.length_toList, Nat.min_eq_left hkm1] at hi1
              exact hi1
            have hadd_m : (k + 1) * m = k * m + m := by rw [Nat.add_mul, Nat.one_mul]
            by_cases h1 : i < k * m
            · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
            · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_map,
                List.getElem_range]
              have hidx : k * m + (i - (ptrs.toList.take (k * m)).length) = i := by omega
              have hi_sz : i < ptrs.size := lt_of_lt_of_le hi_lt hkm1
              simp only [hidx, hi_sz, ↓reduceDIte, Array.getElem_toList]
        rw [hslice, List.sum_append]
    have := hgen m le_rfl
    rw [← hsz, List.take_of_length_le (by simp)] at this
    exact this
  rw [hsum_eq]
  have hle_outer : ∀ (l : List ℕ) (f : ℕ → ℕ) (C : ℕ), (∀ x ∈ l, f x ≤ C) →
      (l.map f).sum ≤ l.length * C := by
    intro l f C hf
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hf x (by simp)
      have := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
      have : (xs.length + 1) * C = xs.length * C + C := by rw [Nat.add_mul, Nat.one_mul]
      omega
  have hbound := hle_outer (List.range m)
    (fun a => ((List.range m).map fun b =>
      if hab : a * m + b < ptrs.size then ptrs[a * m + b]'hab else 0).sum)
    (pilesArr.toList.map Array.size).sum
    (fun a ha => by
      rw [List.mem_range] at ha
      have heq_in : ((List.range m).map fun b =>
          if hab : a * m + b < ptrs.size then ptrs[a * m + b]'hab else 0) =
        ((List.range m).map fun b =>
          if hb : b < m then ptrs[a * m + b]'(by rw [hsz]; exact idx_lt_sq ha hb) else 0) := by
        apply List.map_congr_left
        intro b hb
        rw [List.mem_range] at hb
        have hab : a * m + b < ptrs.size := by rw [hsz]; exact idx_lt_sq ha hb
        simp [hb, hab]
      rw [heq_in]
      exact hrow a ha)
  simpa [List.length_range] using hbound

private theorem sameDirInnerLoop_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpiles_pw : ∀ (p : ℕ) (hp : p < pilesArr.size),
      (pilesArr[p]'hp).toList.Pairwise (fun u v => u < v ∧ lt (S u) (S v) = true))
    (l cur : ℕ) (_hlc : l ≤ cur) (hcur : cur < n)
    (a : ℕ) (ha : a < pilesArr.size)
    (hj_mem : (⟨cur, hcur⟩ : Fin n) ∈ (pilesArr[a]'ha).toList) :
    ∀ (b : ℕ) (hb : b ≤ pilesArr.size)
      (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n))) (dst : Array (DPEntry n))
      (hdst : dst.size = n)
      (hpsz : ptrs.size = pilesArr.size * pilesArr.size)
      (hbsz : bests.size = pilesArr.size * pilesArr.size)
      (hple : ∀ (a' b' : ℕ) (ha' : a' < pilesArr.size) (hb' : b' < pilesArr.size),
        ptrs[a' * pilesArr.size + b']'(hpsz ▸ idx_lt_sq ha' hb') ≤
          (pilesArr[b']'hb').size),
      (∀ (a' b' : ℕ) (ha' : a' < pilesArr.size) (hb' : b' < pilesArr.size)
        (u : ℕ) (hu : u < ptrs[a' * pilesArr.size + b']'(hpsz ▸ idx_lt_sq ha' hb')),
        ((pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple a' b' ha' hb'))).val < cur) →
      (∀ (a' b' : ℕ) (ha' : a' < pilesArr.size) (hb' : b' < pilesArr.size)
        (x : Fin n), x ∈ (pilesArr[a']'ha').toList →
        (if a' = a ∧ b' < b then cur + 1 ≤ x.val else cur ≤ x.val) →
        ∀ (u : ℕ) (hu : u < ptrs[a' * pilesArr.size + b']'(hpsz ▸ idx_lt_sq ha' hb')),
          let h := (pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple a' b' ha' hb'))
          h < x ∧ lt (S h) (S x) = true) →
      (∀ (a' b' : ℕ) (ha' : a' < pilesArr.size) (hb' : b' < pilesArr.size) (p : ℕ × Fin n),
        bests[a' * pilesArr.size + b']'(hbsz ▸ idx_lt_sq ha' hb') = some p →
        0 < p.1 ∧ p.1 = readDPLen srcOpt dst p.2 ∧
        ∃ u, ∃ (hu : u < ptrs[a' * pilesArr.size + b']'(hpsz ▸ idx_lt_sq ha' hb')),
          (pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple a' b' ha' hb')) = p.2) →
      (∀ (a' b' : ℕ) (ha' : a' < pilesArr.size) (hb' : b' < pilesArr.size)
        (u : ℕ) (hu : u < ptrs[a' * pilesArr.size + b']'(hpsz ▸ idx_lt_sq ha' hb')),
        let h := (pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple a' b' ha' hb'))
        0 < readDPLen srcOpt dst h →
        ∃ bl bi,
          bests[a' * pilesArr.size + b']'(hbsz ▸ idx_lt_sq ha' hb') = some (bl, bi) ∧
          readDPLen srcOpt dst h ≤ bl) →
      let j : Fin n := ⟨cur, hcur⟩
      let out := sameDirInnerLoop S lt srcOpt pilesArr predTag a j b ptrs bests dst
      let ptrs' := out.ret.1
      let bests' := out.ret.2.1
      let dst' := out.ret.2.2
      dst'.size = n ∧
        (∀ u (hu : u < n), u ≠ cur →
          dst'[u]'(by rw [sameDirInnerLoop_dst_size]; omega) = dst[u]'(by omega)) ∧
        (dst[cur]'(by omega)).len ≤
          (dst'[cur]'(by rw [sameDirInnerLoop_dst_size]; omega)).len ∧
        (dst'[cur]'(by rw [sameDirInnerLoop_dst_size]; omega) = dst[cur]'(by omega) ∨
          ∃ (b' : ℕ) (hb' : b' < pilesArr.size) (h : Fin n),
            b ≤ b' ∧ h ∈ (pilesArr[b']'hb').toList ∧ h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt dst h ∧
            dst'[cur]'(by rw [sameDirInnerLoop_dst_size]; omega) =
              ⟨readDPLen srcOpt dst h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ (b' : ℕ) (hb' : b' < pilesArr.size) (h : Fin n),
          b ≤ b' → h ∈ (pilesArr[b']'hb').toList → h < j → lt (S h) (S j) = true →
          0 < readDPLen srcOpt dst h →
          readDPLen srcOpt dst h + 1 ≤
            (dst'[cur]'(by rw [sameDirInnerLoop_dst_size]; omega)).len) ∧
        SameDirInv S lt srcOpt pilesArr l (cur + 1) ptrs' bests' dst' ∧
        ptrSum ptrs ≤ ptrSum ptrs' ∧
        out.time = 2 * (pilesArr.size - b) + (ptrSum ptrs' - ptrSum ptrs) := by
  -- Modifying `dst` ONLY at `cur` leaves `readDPLen srcOpt dst h` unchanged for `h.val < cur`.
  have hread_stable : ∀ (d1 d2 : Array (DPEntry n)) (h : Fin n)
      (hd1 : d1.size = n) (hd2 : d2.size = n),
      (∀ u (hu : u < n), u ≠ cur → d2[u]'(by omega) = d1[u]'(by omega)) →
      h.val < cur → readDPLen srcOpt d2 h = readDPLen srcOpt d1 h := by
    intro d1 d2 h hd1 hd2 hne hlt
    rw [readDPLen_eq_of_size hd2 hsrc, readDPLen_eq_of_size hd1 hsrc]
    cases srcOpt with
    | some s => rfl
    | none =>
      dsimp only
      rw [hne h.val h.isLt (ne_of_lt hlt)]
  set j : Fin n := ⟨cur, hcur⟩
  intro b
  induction hrem : pilesArr.size - b generalizing b with
  | zero =>
    intro hb ptrs bests dst hdst hpsz hbsz hple hplt_cur hplt_unv hbok hbmax
    have hnot : ¬ b < pilesArr.size := by omega
    have hbeq : b = pilesArr.size := by omega
    have hout_ret : (sameDirInnerLoop S lt srcOpt pilesArr predTag a j b ptrs bests dst).ret =
        (ptrs, bests, dst) := by
      rw [sameDirInnerLoop]; simp [hnot]
    have hout_time :
        (sameDirInnerLoop S lt srcOpt pilesArr predTag a j b ptrs bests dst).time = 0 := by
      rw [sameDirInnerLoop]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨hdst, fun _ _ _ => trivial, le_rfl, .inl trivial, fun b' hb' _ hge => by omega, ?_,
      le_rfl, by omega⟩
    exact
      { ptrs_sz := hpsz
        bests_sz := hbsz
        ptr_le := hple
        ptr_lt_cur := fun a' b' ha' hb' u hu =>
          Nat.lt_succ_of_lt (hplt_cur a' b' ha' hb' u hu)
        ptr_lt_unvisited := fun a' b' ha' hb' x hx hge u hu => by
          apply hplt_unv a' b' ha' hb' x hx _ u hu
          split_ifs <;> omega
        best_ok := hbok
        best_max := hbmax }
  | succ d ih =>
    intro hb ptrs bests dst hdst hpsz hbsz hple hplt_cur hplt_unv hbok hbmax
    have hb_lt : b < pilesArr.size := by omega
    let m := pilesArr.size
    let idx := a * m + b
    have hidx_p : idx < ptrs.size := by rw [hpsz]; exact idx_lt_sq ha hb_lt
    have hidx_b : idx < bests.size := by rw [hbsz]; exact idx_lt_sq ha hb_lt
    have hcurP_eq : ptrs[idx]?.getD 0 = ptrs[idx]'hidx_p := by
      simp [Array.getElem?_eq_getElem hidx_p]
    have hcurB_eq : bests[idx]?.getD none = bests[idx]'hidx_b := by
      simp [Array.getElem?_eq_getElem hidx_b]
    let curPtr := ptrs[idx]'hidx_p
    let curBest := bests[idx]'hidx_b
    have hcurP_le : curPtr ≤ (pilesArr[b]'hb_lt).size := hple a b ha hb_lt
    have hcurP_lt_j : ∀ u (hu : u < curPtr),
        (pilesArr[b]'hb_lt)[u]'(by omega) < j ∧
        lt (S ((pilesArr[b]'hb_lt)[u]'(by omega))) (S j) = true := by
      intro u hu
      have := hplt_unv a b ha hb_lt j hj_mem (by simp [j]) u hu
      exact this
    have hadv := advancePilePtr_spec S lt hcmp srcOpt dst hdst hsrc (pilesArr[b]'hb_lt)
      (hpiles_pw b hb_lt) j curPtr hcurP_le curBest hcurP_lt_j (hbok a b ha hb_lt)
      (hbmax a b ha hb_lt)
    let advOut := advancePilePtr S lt srcOpt dst (pilesArr[b]'hb_lt) j curPtr curBest
    let ptr' := advOut.ret.1
    let best' := advOut.ret.2
    obtain ⟨hptr_ge, hptr_le, hptr'_lt, hptr'_nlt, hbest'_ok, hbest'_max, hadv_t⟩ := hadv
    let ptrs1 := ptrs.set idx ptr' hidx_p
    let bests1 := bests.set idx best' hidx_b
    let dst1 := match best' with | some (bl, bi) => relaxDP dst j bl bi predTag | none => dst
    have hptrs1_sz : ptrs1.size = m * m := by simp [ptrs1, hpsz, m]
    have hbests1_sz : bests1.size = m * m := by simp [bests1, hbsz, m]
    have hdst1_sz : dst1.size = n := by
      dsimp only [dst1]; cases best' with | none => exact hdst | some p => rw [relaxDP_size, hdst]
    have hdst1_ne : ∀ u (hu : u < n), u ≠ cur → dst1[u]'(by omega) = dst[u]'(by omega) := by
      intro u hu hne
      cases hb' : advOut.ret.2 with
      | none =>
        have hEq : dst1 = dst := by simp [dst1, best', hb']
        simp only [hEq]
      | some p =>
        have hEq : dst1 = relaxDP dst j p.1 p.2 predTag := by simp [dst1, best', hb']
        simp only [hEq]
        exact relaxDP_get_ne (by omega) hne
    have hidx_inj : ∀ (a' b' : ℕ), a' < m → b' < m →
        (a' * m + b' = idx ↔ a' = a ∧ b' = b) := by
      intro a' b' ha' hb'
      constructor
      · intro heq
        have h1 : (a' * m + b') / m = (a * m + b) / m := congrArg (· / m) heq
        have h2 : (a' * m + b') % m = (a * m + b) % m := congrArg (· % m) heq
        have hmpos : 0 < m := by omega
        rw [Nat.mul_comm a' m, Nat.mul_comm a m, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hb',
          Nat.add_zero, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hb_lt, Nat.add_zero] at h1
        rw [Nat.mul_comm a' m, Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb',
          Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨rfl, rfl⟩; rfl
    -- Verify step invariants for recursive call `b + 1`
    have hple1 : ∀ (a' b' : ℕ) (ha' : a' < m) (hb' : b' < m),
        ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') ≤
          (pilesArr[b']'hb').size := by
      intro a' b' ha' hb'
      by_cases heq : a' * m + b' = idx
      · obtain ⟨rfl, rfl⟩ := (hidx_inj a' b' ha' hb').mp heq
        simp only [ptrs1, idx, Array.getElem_set_self]; exact hptr_le
      · rw [Array.getElem_set_ne hidx_p (hpsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)]
        exact hple a' b' ha' hb'
    have hplt_cur1 : ∀ (a' b' : ℕ) (ha' : a' < m) (hb' : b' < m)
        (u : ℕ) (hu : u < ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb')),
        ((pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple1 a' b' ha' hb'))).val < cur := by
      intro a' b' ha' hb' u hu
      by_cases heq : a' * m + b' = idx
      · obtain ⟨rfl, rfl⟩ := (hidx_inj a' b' ha' hb').mp heq
        have hget : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') = ptr' := by
          simp only [ptrs1, idx, Array.getElem_set_self]
        have hu' : u < ptr' := hget ▸ hu
        exact Fin.lt_def.mp (hptr'_lt u hu').1
      · have hget : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') =
            ptrs[a' * m + b']'(hpsz ▸ idx_lt_sq ha' hb') :=
          Array.getElem_set_ne hidx_p (hpsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)
        exact hplt_cur a' b' ha' hb' u (hget ▸ hu)
    have hplt_unv1 : ∀ (a' b' : ℕ) (ha' : a' < m) (hb' : b' < m)
        (x : Fin n), x ∈ (pilesArr[a']'ha').toList →
        (if a' = a ∧ b' < b + 1 then cur + 1 ≤ x.val else cur ≤ x.val) →
        ∀ (u : ℕ) (hu : u < ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb')),
          let h := (pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple1 a' b' ha' hb'))
          h < x ∧ lt (S h) (S x) = true := by
      intro a' b' ha' hb' x hx hge u hu
      by_cases heq : a' * m + b' = idx
      · obtain ⟨rfl, rfl⟩ := (hidx_inj a' b' ha' hb').mp heq
        have hget : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') = ptr' := by
          simp only [ptrs1, idx, Array.getElem_set_self]
        have hu' : u < ptr' := hget ▸ hu
        have hx_gt : cur + 1 ≤ x.val := by simpa [Nat.lt_succ_self] using hge
        have hjx : j < x := Fin.lt_def.mpr (by simp [j]; omega)
        -- Since both `j` and `x` lie in `pilesArr[a']` and `j < x`, `lt (S j) (S x) = true`!
        have hjx_val : lt (S j) (S x) = true := by
          rw [List.mem_iff_getElem] at hj_mem hx
          obtain ⟨pj, hpj, heqj⟩ := hj_mem
          obtain ⟨px, hpx, heqx⟩ := hx
          have hltp : pj < px := by
            by_contra hnot
            rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hgt
            · rw [heqj] at heqx; exact ne_of_lt hjx heqx
            · have := (List.pairwise_iff_getElem.mp (hpiles_pw a' ha')) px pj hpx hpj hgt
              rw [heqj, heqx] at this; exact lt_asymm hjx this.1
          have := (List.pairwise_iff_getElem.mp (hpiles_pw a' ha')) pj px hpj hpx hltp
          rw [heqj, heqx] at this; exact this.2
        have h1 := hptr'_lt u hu'
        exact ⟨lt_trans h1.1 hjx, hcmp.trans _ (S j) (S x) h1.2 hjx_val⟩
      · have hget : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') =
            ptrs[a' * m + b']'(hpsz ▸ idx_lt_sq ha' hb') :=
          Array.getElem_set_ne hidx_p (hpsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)
        have hge' : if a' = a ∧ b' < b then cur + 1 ≤ x.val else cur ≤ x.val := by
          have hne_pair : ¬ (a' = a ∧ b' = b) := fun h => heq ((hidx_inj a' b' ha' hb').mpr h)
          split_ifs at hge ⊢ <;> omega
        exact hplt_unv a' b' ha' hb' x hx hge' u (hget ▸ hu)
    have hbok1 : ∀ (a' b' : ℕ) (ha' : a' < m) (hb' : b' < m) (p : ℕ × Fin n),
        bests1[a' * m + b']'(hbests1_sz ▸ idx_lt_sq ha' hb') = some p →
        0 < p.1 ∧ p.1 = readDPLen srcOpt dst1 p.2 ∧
        ∃ u, ∃ (hu : u < ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb')),
          (pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple1 a' b' ha' hb')) = p.2 := by
      intro a' b' ha' hb' p hp
      by_cases heq : a' * m + b' = idx
      · obtain ⟨rfl, rfl⟩ := (hidx_inj a' b' ha' hb').mp heq
        have hgetB : bests1[a' * m + b']'(hbests1_sz ▸ idx_lt_sq ha' hb') = best' := by
          simp only [bests1, idx, Array.getElem_set_self]
        have hgetP : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') = ptr' := by
          simp only [ptrs1, idx, Array.getElem_set_self]
        have hp' : best' = some p := hgetB ▸ hp
        obtain ⟨h1, h2, u, hu, hequ⟩ := hbest'_ok p hp'
        have hult : p.2.val < cur := hequ ▸ Fin.lt_def.mp (hptr'_lt u hu).1
        rw [hread_stable dst dst1 p.2 hdst hdst1_sz hdst1_ne hult]
        exact ⟨h1, h2, u, hgetP.symm ▸ hu, hequ⟩
      · have hgetB : bests1[a' * m + b']'(hbests1_sz ▸ idx_lt_sq ha' hb') =
            bests[a' * m + b']'(hbsz ▸ idx_lt_sq ha' hb') :=
          Array.getElem_set_ne hidx_b (hbsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)
        have hgetP : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') =
            ptrs[a' * m + b']'(hpsz ▸ idx_lt_sq ha' hb') :=
          Array.getElem_set_ne hidx_p (hpsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)
        obtain ⟨h1, h2, u, hu, hequ⟩ := hbok a' b' ha' hb' p (hgetB ▸ hp)
        have hult : p.2.val < cur := hequ ▸ hplt_cur a' b' ha' hb' u hu
        rw [hread_stable dst dst1 p.2 hdst hdst1_sz hdst1_ne hult]
        exact ⟨h1, h2, u, hgetP.symm ▸ hu, hequ⟩
    have hbmax1 : ∀ (a' b' : ℕ) (ha' : a' < m) (hb' : b' < m)
        (u : ℕ) (hu : u < ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb')),
        let h := (pilesArr[b']'hb')[u]'(Nat.lt_of_lt_of_le hu (hple1 a' b' ha' hb'))
        0 < readDPLen srcOpt dst1 h →
        ∃ bl bi,
          bests1[a' * m + b']'(hbests1_sz ▸ idx_lt_sq ha' hb') = some (bl, bi) ∧
          readDPLen srcOpt dst1 h ≤ bl := by
      intro a' b' ha' hb' u hu h hpos
      have hult : h.val < cur := hplt_cur1 a' b' ha' hb' u hu
      rw [hread_stable dst dst1 h hdst hdst1_sz hdst1_ne hult] at hpos ⊢
      by_cases heq : a' * m + b' = idx
      · obtain ⟨rfl, rfl⟩ := (hidx_inj a' b' ha' hb').mp heq
        have hgetB : bests1[a' * m + b']'(hbests1_sz ▸ idx_lt_sq ha' hb') = best' := by
          simp only [bests1, idx, Array.getElem_set_self]
        have hgetP : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') = ptr' := by
          simp only [ptrs1, idx, Array.getElem_set_self]
        have hu' : u < ptr' := hgetP ▸ hu
        rw [hgetB]
        exact hbest'_max u hu' hpos
      · have hgetB : bests1[a' * m + b']'(hbests1_sz ▸ idx_lt_sq ha' hb') =
            bests[a' * m + b']'(hbsz ▸ idx_lt_sq ha' hb') :=
          Array.getElem_set_ne hidx_b (hbsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)
        have hgetP : ptrs1[a' * m + b']'(hptrs1_sz ▸ idx_lt_sq ha' hb') =
            ptrs[a' * m + b']'(hpsz ▸ idx_lt_sq ha' hb') :=
          Array.getElem_set_ne hidx_p (hpsz ▸ idx_lt_sq ha' hb') (Ne.symm heq)
        rw [hgetB]
        exact hbmax a' b' ha' hb' u (hgetP ▸ hu) hpos
    -- Relax properties of `dst1[cur]`
    have hdst1_cur :
        (dst[cur]'(by omega)).len ≤ (dst1[cur]'(by omega)).len ∧
        (dst1[cur]'(by omega) = dst[cur]'(by omega) ∨
          ∃ h ∈ (pilesArr[b]'hb_lt).toList, h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt dst h ∧
            dst1[cur]'(by omega) =
              ⟨readDPLen srcOpt dst h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ h ∈ (pilesArr[b]'hb_lt).toList, h < j → lt (S h) (S j) = true →
          0 < readDPLen srcOpt dst h →
          readDPLen srcOpt dst h + 1 ≤ (dst1[cur]'(by omega)).len) := by
      cases hb' : advOut.ret.2 with
      | none =>
        have hEq : dst1 = dst := by simp [dst1, best', hb']
        simp only [hEq]
        refine ⟨le_rfl, .inl trivial, fun h hh hltj hltS hpos => ?_⟩
        exfalso
        rw [List.mem_iff_getElem] at hh
        obtain ⟨u, hu, rfl⟩ := hh
        have hu' : u < (pilesArr[b]'hb_lt).size := by simpa using hu
        have hup : u < ptr' := by
          by_contra hnot
          exact hptr'_nlt u hu' (not_lt.mp hnot) ⟨by simpa using hltj, by simpa using hltS⟩
        obtain ⟨bl, bi, hb1, _⟩ := hbest'_max u hup (by simpa using hpos)
        rw [hb'] at hb1; cases hb1
      | some p =>
        rcases p with ⟨bl, bi⟩
        have hEq : dst1 = relaxDP dst j bl bi predTag := by simp [dst1, best', hb']
        simp only [hEq]
        obtain ⟨hbl_pos, hbl_eq, u, hu, hbi_eq⟩ := hbest'_ok (bl, bi) hb'
        dsimp only at hbl_pos hbl_eq hbi_eq
        have hrel := relaxDP_get_self (dst := dst) (j := j) (candLen := bl) (candPred := bi)
          (predTag := predTag) (by omega)
        have hbi_mem : bi ∈ (pilesArr[b]'hb_lt).toList := by
          rw [← hbi_eq]
          have hmem' : (pilesArr[b]'hb_lt).toList[u]'(by simp; omega) ∈
              (pilesArr[b]'hb_lt).toList := List.getElem_mem _
          simpa only [Array.getElem_toList] using hmem'
        have hbi_lt : bi < j ∧ lt (S bi) (S j) = true := by
          have h1 := hptr'_lt u hu
          dsimp only at h1
          rwa [hbi_eq] at h1
        refine ⟨hrel.1, ?_, fun h hh hltj hltS hpos => ?_⟩
        · rcases hrel.2.2 with hsame | ⟨_, hnew⟩
          · exact .inl hsame
          · exact .inr ⟨bi, hbi_mem, hbi_lt.1, hbi_lt.2, hbl_eq ▸ hbl_pos, by rw [hnew, hbl_eq]⟩
        · rw [List.mem_iff_getElem] at hh
          obtain ⟨u', hu', rfl⟩ := hh
          have hu'' : u' < (pilesArr[b]'hb_lt).size := by simpa using hu'
          have hup : u' < ptr' := by
            by_contra hnot
            exact hptr'_nlt u' hu'' (not_lt.mp hnot) ⟨by simpa using hltj, by simpa using hltS⟩
          obtain ⟨bl1, bi1, hb1, hle1⟩ := hbest'_max u' hup (by simpa using hpos)
          rw [hb'] at hb1; cases hb1
          have hrel_le :
              bl + 1 ≤
                ((relaxDP dst j bl bi predTag)[cur]'(by rw [relaxDP_size]; omega)).len := by
            simpa only [j] using hrel.2.1 hbl_pos
          simp only [Array.getElem_toList] at hle1 ⊢
          omega
    have hrec := ih (b + 1) (by omega) (by omega) ptrs1 bests1 dst1 hdst1_sz hptrs1_sz hbests1_sz
      hple1 hplt_cur1 hplt_unv1 hbok1 hbmax1
    let recOut := sameDirInnerLoop S lt srcOpt pilesArr predTag a j (b + 1) ptrs1 bests1 dst1
    have hstep_ret : (sameDirInnerLoop S lt srcOpt pilesArr predTag a j b ptrs bests dst).ret =
        recOut.ret := by
      rw [sameDirInnerLoop]
      simp only [hb_lt, ↓reduceDIte, TimeM.ret_bind, m, idx, hcurP_eq, hcurB_eq, curPtr, curBest,
        advOut, ptr', best', hidx_p, hidx_b, ptrs1, bests1, dst1, recOut]
    have hstep_time : (sameDirInnerLoop S lt srcOpt pilesArr predTag a j b ptrs bests dst).time =
        2 + advOut.time + recOut.time := by
      rw [sameDirInnerLoop]
      simp only [hb_lt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, m, idx, hcurP_eq, hcurB_eq,
        curPtr, curBest, advOut, ptr', best', hidx_p, hidx_b, ptrs1, bests1, dst1, recOut,
        Nat.add_assoc]
    have hps_step : ptrSum ptrs1 = ptrSum ptrs + (ptr' - curPtr) :=
      ptrSum_set hidx_p hptr_ge
    dsimp only
    simp only [hstep_ret, hstep_time]
    refine ⟨hrec.1, ?_, ?_, ?_, ?_, hrec.2.2.2.2.2.1, ?_, ?_⟩
    · intro u hu hne
      have h1 := hrec.2.1 u hu hne
      rwa [hdst1_ne u hu hne] at h1
    · exact le_trans hdst1_cur.1 hrec.2.2.1
    · rcases hrec.2.2.2.1 with hsame | ⟨b', hb', h, hge', hmem, hltj, hltS, hpos, hnew⟩
      · rcases hdst1_cur.2.1 with h0 | ⟨h, hmem, hltj, hltS, hpos, hnew⟩
        · exact .inl (hsame.trans h0)
        · exact .inr ⟨b, hb_lt, h, le_rfl, hmem, hltj, hltS, hpos, hsame.trans hnew⟩
      · have hhlt : h.val < cur := Fin.lt_def.mp hltj
        rw [hread_stable dst dst1 h hdst hdst1_sz hdst1_ne hhlt] at hpos hnew
        exact .inr ⟨b', hb', h, by omega, hmem, hltj, hltS, hpos, hnew⟩
    · intro b' hb' h hge hmem hltj hltS hpos
      have hhlt : h.val < cur := Fin.lt_def.mp hltj
      by_cases hbb : b' = b
      · subst hbb
        exact le_trans (hdst1_cur.2.2 h hmem hltj hltS hpos) hrec.2.2.1
      · have hpos1 : 0 < readDPLen srcOpt dst1 h := by
          rwa [hread_stable dst dst1 h hdst hdst1_sz hdst1_ne hhlt]
        have h1 := hrec.2.2.2.2.1 b' hb' h (by omega) hmem hltj hltS hpos1
        rwa [hread_stable dst dst1 h hdst hdst1_sz hdst1_ne hhlt] at h1
    · have h1 : ptrSum ptrs1 ≤ ptrSum recOut.ret.1 := hrec.2.2.2.2.2.2.1
      omega
    · have h1 : ptrSum ptrs1 ≤ ptrSum recOut.ret.1 := hrec.2.2.2.2.2.2.1
      have h2 : recOut.time = 2 * d + (ptrSum recOut.ret.1 - ptrSum ptrs1) :=
        hrec.2.2.2.2.2.2.2
      have hadv_t' : advOut.time = ptr' - curPtr := hadv_t
      omega

private theorem sameDirOuterLoop_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (pileOf : Array ℕ) (predTag : Bool × ℕ) (l r : ℕ) (hr : r ≤ n)
    (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpiles_pw : ∀ (p : ℕ) (hp : p < pilesArr.size),
      (pilesArr[p]'hp).toList.Pairwise (fun u v => u < v ∧ lt (S u) (S v) = true))
    (hpiles_range : ∀ (p : ℕ) (hp : p < pilesArr.size), InRange l r (pilesArr[p]'hp).toList)
    (hpileOf_sz : pileOf.size = r - l)
    (hpileOf_ok : ∀ (j : Fin n) (h1 : l ≤ j.val) (h2 : j.val < r),
      ∃ (ha : pileOf[j.val - l]'(by omega) < pilesArr.size),
        j ∈ (pilesArr[pileOf[j.val - l]'(by omega)]'ha).toList) :
    ∀ (cur : ℕ), l ≤ cur → cur ≤ r →
      ∀ (ptrs : Array ℕ) (bests : Array (Option (ℕ × Fin n))) (dst : Array (DPEntry n))
      (hdst : dst.size = n),
      SameDirInv S lt srcOpt pilesArr l cur ptrs bests dst →
      let out := sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr cur ptrs bests dst
      out.ret.size = n ∧
        (∀ u (hu : u < n), (u < cur ∨ r ≤ u) →
          out.ret[u]'(by rw [sameDirOuterLoop_size]; omega) = dst[u]'(by omega)) ∧
        (∀ j : Fin n,
          (dst[j.val]'(by omega)).len ≤
            (out.ret[j.val]'(by rw [sameDirOuterLoop_size]; omega)).len) ∧
        (∀ j : Fin n, cur ≤ j.val → j.val < r →
          out.ret[j.val]'(by rw [sameDirOuterLoop_size]; omega) = dst[j.val]'(by omega) ∨
          ∃ h : Fin n, l ≤ h.val ∧ h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt out.ret h ∧
            out.ret[j.val]'(by rw [sameDirOuterLoop_size]; omega) =
              ⟨readDPLen srcOpt out.ret h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ j : Fin n, cur ≤ j.val → j.val < r →
          ∀ h : Fin n, l ≤ h.val → h < j → lt (S h) (S j) = true →
          0 < readDPLen srcOpt out.ret h →
          readDPLen srcOpt out.ret h + 1 ≤
            (out.ret[j.val]'(by rw [sameDirOuterLoop_size]; omega)).len) ∧
        out.time ≤ 2 * (r - cur) * pilesArr.size +
          (pilesArr.size * (pilesArr.toList.map Array.size).sum - ptrSum ptrs) := by
  have hread_eq_lt : ∀ (d1 d2 : Array (DPEntry n)) (cur : ℕ) (h : Fin n)
      (hd1 : d1.size = n) (hd2 : d2.size = n),
      (∀ u (hu : u < n), u < cur → d2[u]'(by omega) = d1[u]'(by omega)) →
      h.val < cur → readDPLen srcOpt d2 h = readDPLen srcOpt d1 h := by
    intro d1 d2 cur h hd1 hd2 hsame hlt
    rw [readDPLen_eq_of_size hd2 hsrc, readDPLen_eq_of_size hd1 hsrc]
    cases srcOpt with
    | some s => rfl
    | none => dsimp only; rw [hsame h.val h.isLt hlt]
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro hlc hcr ptrs bests dst hdst _
    have hnot : ¬ cur < r := by omega
    have hout_ret : (sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr cur
        ptrs bests dst).ret = dst := by
      rw [sameDirOuterLoop]; simp [hnot]
    have hout_time : (sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr cur
        ptrs bests dst).time = 0 := by
      rw [sameDirOuterLoop]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨hdst, fun _ _ _ => trivial, fun _ => le_rfl, fun _ h1 h2 => by omega,
      fun _ h1 h2 => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro hlc hcr ptrs bests dst hdst hinv
    have hlt : cur < r := by omega
    have hcur_n : cur < n := lt_of_lt_of_le hlt hr
    set j : Fin n := ⟨cur, hcur_n⟩
    have hidx_po : cur - l < pileOf.size := by omega
    have ha_eq : pileOf[cur - l]?.getD 0 = pileOf[cur - l]'hidx_po := by
      simp [Array.getElem?_eq_getElem hidx_po]
    set a := pileOf[cur - l]'hidx_po
    obtain ⟨ha, hj_mem⟩ := hpileOf_ok j hlc hlt
    have hinner := sameDirInnerLoop_spec S lt hcmp srcOpt pilesArr predTag hsrc hpiles_pw
      l cur hlc hcur_n a ha hj_mem 0 (Nat.zero_le _) ptrs bests dst hdst hinv.ptrs_sz hinv.bests_sz
      hinv.ptr_le hinv.ptr_lt_cur
      (fun a' b' ha' hb' x hx hge u hu => by
        simp only [Nat.not_lt_zero, and_false, ↓reduceIte] at hge
        exact hinv.ptr_lt_unvisited a' b' ha' hb' x hx hge u hu)
      hinv.best_ok hinv.best_max
    set inOut := sameDirInnerLoop S lt srcOpt pilesArr predTag a j 0 ptrs bests dst
    set ptrs1 := inOut.ret.1
    set bests1 := inOut.ret.2.1
    set dst1 := inOut.ret.2.2
    have hrec := ih (cur + 1) (by omega) (by omega) (by omega) ptrs1 bests1 dst1
      hinner.1 hinner.2.2.2.2.2.1
    set recOut := sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr (cur + 1)
      ptrs1 bests1 dst1
    have hout_ret : (sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr cur
        ptrs bests dst).ret = recOut.ret := by
      rw [sameDirOuterLoop]
      simp only [hlt, ↓reduceDIte, TimeM.ret_bind, j, ha_eq, a, inOut, ptrs1, bests1, dst1, recOut]
    have hout_time : (sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr cur
        ptrs bests dst).time = inOut.time + recOut.time := by
      rw [sameDirOuterLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, j, ha_eq, a, inOut, ptrs1, bests1, dst1, recOut]
    have hrec_lt : ∀ u (hu : u < n), u < cur + 1 →
        recOut.ret[u]'(by rw [sameDirOuterLoop_size, hinner.1]; exact hu) =
          dst1[u]'(by rw [hinner.1]; exact hu) :=
      fun u hu hlt1 => hrec.2.1 u hu (.inl hlt1)
    have hrec_lt_dst : ∀ u (hu : u < n), u < cur →
        recOut.ret[u]'(by rw [sameDirOuterLoop_size, hinner.1]; exact hu) = dst[u]'(by omega) := by
      intro u hu hlt1
      rw [hrec_lt u hu (by omega), hinner.2.1 u hu (ne_of_lt hlt1)]
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨hrec.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hor
      rcases hor with hlt1 | hge1
      · exact hrec_lt_dst u hu hlt1
      · rw [hrec.2.1 u hu (.inr hge1), hinner.2.1 u hu (by omega)]
    · intro x
      have hle2 := hrec.2.2.1 x
      by_cases hx : x.val = cur
      · have hxj : x = j := Fin.ext hx
        subst hxj
        exact le_trans hinner.2.2.1 hle2
      · rw [hinner.2.1 x.val x.isLt hx] at hle2; exact hle2
    · intro x hx_ge hx_lt
      by_cases hxeq : x.val = cur
      · have hxjeq : x = j := Fin.ext hxeq
        subst hxjeq
        rw [hrec_lt cur hcur_n (Nat.lt_succ_self cur)]
        rcases hinner.2.2.2.1 with hsame | ⟨b', hb', h, _, hmem, hltj, hltS, hpos, hnew⟩
        · exact .inl hsame
        · have hh_r := inRange_iff.mp (hpiles_range b' hb') h hmem
          have hh_lt : h.val < cur := Fin.lt_def.mp hltj
          have hreq := hread_eq_lt dst recOut.ret cur h hdst hrec.1 hrec_lt_dst hh_lt
          exact .inr ⟨h, hh_r.1, hltj, hltS, hreq ▸ hpos, by rw [hnew, hreq]⟩
      · have h1 := hrec.2.2.2.1 x (by omega) hx_lt
        rwa [hinner.2.1 x.val x.isLt hxeq] at h1
    · intro x hx_ge hx_lt h hhl hlt_x hltS hpos
      by_cases hxeq : x.val = cur
      · have hxjeq : x = j := Fin.ext hxeq
        subst hxjeq
        rw [hrec_lt cur hcur_n (Nat.lt_succ_self cur)]
        have hh_lt : h.val < cur := Fin.lt_def.mp hlt_x
        have hreq := hread_eq_lt dst recOut.ret cur h hdst hrec.1 hrec_lt_dst hh_lt
        obtain ⟨hb', hmem⟩ := hpileOf_ok h hhl (by omega)
        have h1 := hinner.2.2.2.2.1 _ hb' h (Nat.zero_le _) hmem hlt_x hltS (hreq ▸ hpos)
        rwa [← hreq] at h1
      · exact hrec.2.2.2.2.1 x (by omega) hx_lt h hhl hlt_x hltS hpos
    · have ht_in : inOut.time = 2 * pilesArr.size + (ptrSum ptrs1 - ptrSum ptrs) := by
        simpa only [inOut, ptrs1, Nat.sub_zero] using hinner.2.2.2.2.2.2.2
      have hps_le : ptrSum ptrs ≤ ptrSum ptrs1 := hinner.2.2.2.2.2.2.1
      have hps1_bound : ptrSum ptrs1 ≤ pilesArr.size * (pilesArr.toList.map Array.size).sum :=
        ptrSum_le_bound hinner.2.2.2.2.2.1.ptrs_sz hinner.2.2.2.2.2.1.ptr_le
      have ht_rec : recOut.time ≤ 2 * d * pilesArr.size +
          (pilesArr.size * (pilesArr.toList.map Array.size).sum - ptrSum ptrs1) :=
        hrec.2.2.2.2.2
      have hmul : 2 * (d + 1) * pilesArr.size =
          2 * pilesArr.size + 2 * d * pilesArr.size := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      omega

/-- Specification of `sameDirPilesSweep` (`main.tex:373-386`, including in-place `i = k`):
for a part `[l, r)` partitioned into `piles` (each strictly increasing in index and `lt`-value),
updates `dst` on `[l, r)` soundly and optimally (using `srcOpt`, or in-place `dst'` when
`srcOpt = none`) in at most `(3 * piles.size + 4) * (r - l) + 3 * piles.size * piles.size` ticks. -/
theorem sameDirPilesSweep_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ n) (piles : Array (List (Fin n)))
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n)) (predTag : Bool × ℕ)
    (hdst : dst.size = n) (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpiles_pw : ∀ (p : ℕ) (hp : p < piles.size),
      (piles[p]'hp).Pairwise (fun u v => u < v ∧ lt (S u) (S v) = true))
    (hpiles_range : ∀ (p : ℕ) (hp : p < piles.size), InRange l r (piles[p]'hp))
    (hpiles_perm : piles.toList.flatten.Perm
      ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < r))) :
    let out := sameDirPilesSweep S lt l r hr piles srcOpt dst predTag
    out.ret.size = n ∧
      (∀ u (hu : u < n), (u < l ∨ r ≤ u) →
        out.ret[u]'(by rw [sameDirPilesSweep_size]; omega) = dst[u]'(by omega)) ∧
      (∀ j : Fin n,
        (dst[j.val]'(by omega)).len ≤
          (out.ret[j.val]'(by rw [sameDirPilesSweep_size]; omega)).len) ∧
      (∀ j : Fin n, l ≤ j.val → j.val < r →
        out.ret[j.val]'(by rw [sameDirPilesSweep_size]; omega) = dst[j.val]'(by omega) ∨
        ∃ h : Fin n, l ≤ h.val ∧ h < j ∧ lt (S h) (S j) = true ∧
          0 < readDPLen srcOpt out.ret h ∧
          out.ret[j.val]'(by rw [sameDirPilesSweep_size]; omega) =
            ⟨readDPLen srcOpt out.ret h + 1, some (h, predTag.1, predTag.2)⟩) ∧
      (∀ j : Fin n, l ≤ j.val → j.val < r →
        ∀ h : Fin n, l ≤ h.val → h < j → lt (S h) (S j) = true →
        0 < readDPLen srcOpt out.ret h →
        readDPLen srcOpt out.ret h + 1 ≤
          (out.ret[j.val]'(by rw [sameDirPilesSweep_size]; omega)).len) ∧
      out.time ≤ (3 * piles.size + 4) * (r - l) + 3 * piles.size * piles.size := by
  have hnd_flat : piles.toList.flatten.Nodup :=
    hpiles_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hdisj : ∀ (p q : ℕ) (hp : p < piles.size) (hq : q < piles.size), p ≠ q →
      ∀ j, j ∈ piles[p]'hp → j ∉ piles[q]'hq := by
    intro p q hp hq hpq j hjp hjq
    have hpw := (List.nodup_flatten.mp hnd_flat).2
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ((List.pairwise_iff_getElem.mp hpw) p q (by simpa using hp) (by simpa using hq) hlt)
        (by simpa using hjp) (by simpa using hjq)
    · exact ((List.pairwise_iff_getElem.mp hpw) q p (by simpa using hq) (by simpa using hp) hgt)
        (by simpa using hjq) (by simpa using hjp)
  have hmem_ex : ∀ j : Fin n, l ≤ j.val → j.val < r →
      ∃ (p : ℕ) (hp : p < piles.size), j ∈ piles[p]'hp := by
    intro j h1 h2
    have hmem : j ∈ piles.toList.flatten := by
      rw [hpiles_perm.mem_iff]; simp [h1, h2]
    rw [List.mem_flatten] at hmem
    obtain ⟨pile, hpile, hj⟩ := hmem
    rw [List.mem_iff_getElem] at hpile
    obtain ⟨p, hp, rfl⟩ := hpile
    exact ⟨p, by simpa using hp, by simpa using hj⟩
  have hflat_len : piles.toList.flatten.length = r - l := by
    rw [hpiles_perm.length_eq]
    have hfin : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem <;> simp
    let p : ℕ → Bool := fun x => decide (l ≤ x ∧ x < r)
    have hmap : ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val =
        (List.range n).filter p := by rw [← List.filter_map, hfin]
    have hlen1 : ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < r)).length =
        ((List.range n).filter p).length := by rw [← hmap, List.length_map]; rfl
    rw [hlen1]
    have hgen : ∀ m, ((List.range m).filter p).length = min m r - min m l := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil, p]
        by_cases hm : l ≤ m ∧ m < r
        · simp only [hm, and_self, decide_true, ↓reduceIte, List.length_singleton]; omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    rw [hgen n]; omega
  have hpa := pilesToArrays_spec piles
  set paOut := pilesToArrays piles
  set pilesArr := paOut.ret
  have hpo := buildPileOf_spec l r piles hdisj hpiles_range
  set poOut := buildPileOf l r piles
  set pileOf := poOut.ret
  have hpilesArr_pw : ∀ (p : ℕ) (hp : p < pilesArr.size),
      (pilesArr[p]'hp).toList.Pairwise (fun u v => u < v ∧ lt (S u) (S v) = true) := by
    intro p hp
    have hp' : p < piles.size := by rw [← hpa.1]; exact hp
    rw [hpa.2.1 p hp']; exact hpiles_pw p hp'
  have hpilesArr_range : ∀ (p : ℕ) (hp : p < pilesArr.size),
      InRange l r (pilesArr[p]'hp).toList := by
    intro p hp
    have hp' : p < piles.size := by rw [← hpa.1]; exact hp
    rw [hpa.2.1 p hp']; exact hpiles_range p hp'
  have hpileOf_ok : ∀ (j : Fin n) (h1 : l ≤ j.val) (h2 : j.val < r),
      ∃ (ha : pileOf[j.val - l]'(by rw [hpo.1]; omega) < pilesArr.size),
        j ∈ (pilesArr[pileOf[j.val - l]'(by rw [hpo.1]; omega)]'ha).toList := by
    intro j h1 h2
    obtain ⟨p, hp, hmem⟩ := hmem_ex j h1 h2
    have heq : pileOf[j.val - l]'(by rw [hpo.1]; omega) = p := hpo.2.1 p hp j hmem
    refine ⟨by rw [heq, hpa.1]; exact hp, ?_⟩
    have hidx_eq :
        pilesArr[pileOf[j.val - l]'(by rw [hpo.1]; omega)]'(by rw [heq, hpa.1]; exact hp) =
        pilesArr[p]'(by rw [hpa.1]; exact hp) := by simp [heq]
    rw [hidx_eq, hpa.2.1 p hp]
    exact hmem
  have hinv0 : SameDirInv S lt srcOpt pilesArr l l
      (Array.replicate (pilesArr.size * pilesArr.size) 0)
      (Array.replicate (pilesArr.size * pilesArr.size) none) dst :=
    { ptrs_sz := by simp
      bests_sz := by simp
      ptr_le := fun _ _ _ _ => by simp
      ptr_lt_cur := fun _ _ _ _ u hu => by simp at hu
      ptr_lt_unvisited := fun _ _ _ _ _ _ _ u hu => by simp at hu
      best_ok := fun _ _ _ _ p hp => by simp at hp
      best_max := fun _ _ _ _ u hu => by simp at hu }
  have houter := sameDirOuterLoop_spec S lt hcmp srcOpt pilesArr pileOf predTag l r hr hsrc
    hpilesArr_pw hpilesArr_range hpo.1 hpileOf_ok l le_rfl hlr
    (Array.replicate (pilesArr.size * pilesArr.size) 0)
    (Array.replicate (pilesArr.size * pilesArr.size) none) dst hdst hinv0
  have hsum_arr : (pilesArr.toList.map Array.size).sum = r - l := by
    have hmap_eq : pilesArr.toList.map Array.size = piles.toList.map List.length := by
      apply List.ext_getElem
      · simp [pilesArr, paOut, pilesToArrays_size]
      · intro i hi1 hi2
        have hi' : i < piles.size := by
          simpa only [List.length_map, Array.length_toList] using hi2
        simp only [List.getElem_map, Array.getElem_toList]
        rw [← Array.length_toList, hpa.2.1 i hi']
    rw [hmap_eq, ← List.length_flatten, hflat_len]
  have hps_le_sq : piles.size ≤ piles.size * piles.size := by
    rcases Nat.eq_zero_or_pos piles.size with h0 | hpos
    · simp [h0]
    · exact Nat.le_mul_self piles.size
  set outLoop := sameDirOuterLoop S lt srcOpt pilesArr pileOf predTag l r hr l
    (Array.replicate (pilesArr.size * pilesArr.size) 0)
    (Array.replicate (pilesArr.size * pilesArr.size) none) dst
  have hout_ret : (sameDirPilesSweep S lt l r hr piles srcOpt dst predTag).ret = outLoop.ret := by
    simp [sameDirPilesSweep, paOut, pilesArr, poOut, pileOf, outLoop]
  have hout_time : (sameDirPilesSweep S lt l r hr piles srcOpt dst predTag).time =
      paOut.time + (poOut.time + (2 * pilesArr.size * pilesArr.size + outLoop.time)) := by
    simp [sameDirPilesSweep, paOut, pilesArr, poOut, pileOf, outLoop]
  dsimp only
  simp only [hout_ret, hout_time]
  refine ⟨houter.1, houter.2.1, houter.2.2.1, houter.2.2.2.1, houter.2.2.2.2.1, ?_⟩
  have ht1 : paOut.time = (r - l) + piles.size := by rw [hpa.2.2, hflat_len]
  have ht2 : poOut.time = (r - l) + (r - l) := by rw [hpo.2.2, hflat_len]
  have ht3_raw : outLoop.time ≤ 2 * (r - l) * pilesArr.size +
      (pilesArr.size * (pilesArr.toList.map Array.size).sum -
        ptrSum (Array.replicate (pilesArr.size * pilesArr.size) 0)) := houter.2.2.2.2.2
  have hsz_eq : pilesArr.size = piles.size := hpa.1
  have h2m : 2 * (r - l) * pilesArr.size = 2 * (r - l) * piles.size := by rw [hsz_eq]
  have h1m : pilesArr.size * (pilesArr.toList.map Array.size).sum = piles.size * (r - l) := by
    rw [hsz_eq, hsum_arr]
  have h2sq : 2 * pilesArr.size * pilesArr.size = 2 * piles.size * piles.size := by rw [hsz_eq]
  have hmul_eq : (3 * piles.size + 4) * (r - l) =
      2 * (r - l) * piles.size + piles.size * (r - l) + 4 * (r - l) := by
    rw [Nat.add_mul, Nat.mul_comm (3 * piles.size) (r - l)]
    have h3 : (r - l) * (3 * piles.size) =
        2 * (r - l) * piles.size + piles.size * (r - l) := by
      have : 3 * piles.size = 2 * piles.size + piles.size := by omega
      rw [this, Nat.mul_add, ← Nat.mul_assoc,
        Nat.mul_comm (r - l) 2, Nat.mul_comm (r - l) piles.size]
    omega
  have hsq3 : 3 * piles.size * piles.size =
      2 * piles.size * piles.size + piles.size * piles.size := by
    have : 3 * piles.size = 2 * piles.size + piles.size := by omega
    rw [this, Nat.add_mul]
  omega

end SameDirPilesSweep

end Papers.arxiv_1810_07422

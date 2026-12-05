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

public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import CslibFrontier.Foundations.Data.List.ListsUpTo
public import Papers.arxiv_1809_07214.GridPolyTime
public import Papers.arxiv_1809_07214.SubdivisionPlanar

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.MinMax
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Approximation Algorithms and PTAS for `Stabbing-Subdivision`

Formalizes Sections 2.2 and 2.3 of arXiv:1809.07214 ("Covering and Packing of Rectilinear
Subdivision" by Satyabrata Jana and Supantha Pandit):

* **Section 2.2**: Reduction of `Stabbing-Subdivision` to Set Cover with sets of size at most `4`,
  giving a polynomial-time greedy $H_4 = 25/12$-approximation algorithm (`greedyStabbing`),
  together with a formal analysis of the paper's `2.083` truncation (`harmonic_four_gt_2083` and
  `greedy_setCover_four_attains_25_div_12`) and a literal `2.083`-approximation theorem
  (`thm_stabbing_2083_approx`).
* **Section 2.3**: Polynomial-time `k`-level local search (`localSearchStabbing`), establishing
  `stabbingSubdivision_ptas : stabbingOptProblem.PTAS` and the real-plane PTAS
  `stabbingSubdivision_ptas_real`.

## Main definitions

* `subdivisionUniqueVertices`, `greedyPickVertex`, `greedyStep`, `greedyStabbing`: polynomial-time
  greedy Set Cover algorithm for stabbing all bounded rectilinear faces.
* `localSearchCandidates`, `localSearchStep`, `localSearchStabbing`: polynomial-time `k`-level
  local search algorithm.
* `ptasLevel`: local-search swap threshold `max planarLocalSearchThreshold ((1280 * m) ^ 2 + 1)`.

## Main results

* `computableInPolyTime_greedyStabbing`, `greedyStabbing_feasible`,
  `greedyStabbing_approx_harmonic_four`: polynomial-time $H_4 = 25/12$ greedy approximation.
* `harmonic_four_eq`, `harmonic_four_gt_2083`, `greedy_setCover_four_attains_25_div_12`: exact
  evaluation $H_4 = 25/12 > 2.083$ and a tight 48-element / 12-OPT Set Cover witness attaining
  ratio $25/12$.
* `computableInPolyTime_localSearchStabbing`, `localSearchStabbing_feasible`,
  `localSearchStabbing_isKLocalOptimum`: correctness and polynomial-time complexity of `k`-level
  local search.
* `stabbingSubdivision_ptas`, `stabbingSubdivision_ptas_real`: PTAS for `Stabbing-Subdivision`
  (Section 2.3).
* `thm_stabbing_2083_approx`: literal `2.083`-factor polynomial-time approximation algorithm
  (Section 2.2, Theorem 2).
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Cslib.Algorithms.Lean.SetCover Turing.MultiTapeTM

/-! ### 1. Shared Deduplicated Vertex List -/

/-- Duplicate-free list of all subdivision vertices. -/
@[expose] def subdivisionUniqueVertices (segs : SubdivisionInput) : Route :=
  (subdivisionVertexList segs).eraseDupsBy (fun a b => decide (a = b))

theorem nodup_subdivisionUniqueVertices (segs : SubdivisionInput) :
    (subdivisionUniqueVertices segs).Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_subdivisionUniqueVertices_iff (segs : SubdivisionInput) (v : Point) :
    v ∈ subdivisionUniqueVertices segs ↔ v ∈ subdivisionVertices segs := by
  rw [subdivisionUniqueVertices, List.mem_eraseDupsBy_eq, mem_subdivisionVertices_iff]

/-- `subdivisionUniqueVertices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_subdivisionUniqueVertices :
    ComputableInPolyTime subdivisionUniqueVertices encSubdivision encRoute := by
  unfold subdivisionUniqueVertices
  apply ComputableInPolyTime.eraseDupsByWithInput computableInPolyTime_subdivisionVertexList
  have h1 : ComputableInPolyTime (fun p : (SubdivisionInput × Point) × Point => p.1.2)
      (encPair (encPair encSubdivision encPoint) encPoint) encPoint :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : (SubdivisionInput × Point) × Point => p.2)
      (encPair (encPair encSubdivision encPoint) encPoint) encPoint :=
    ComputableInPolyTime.snd _ _
  exact h1.decide_eq' h2

private theorem route_encLength_bound_of_nodup_sub {segs : SubdivisionInput} {pts : Route}
    (hnd : pts.Nodup) (hsub : ∀ v ∈ pts, v ∈ subdivisionVertices segs) :
    (encRoute pts).length ≤
      (encList encPoint (subdivisionVertexList segs)).length *
        (2 * (encList encPoint (subdivisionVertexList segs)).length + 1) := by
  let L := (encList encPoint (subdivisionVertexList segs)).length
  have helem : ∀ v ∈ pts, (encPoint v).length ≤ L := fun v hv =>
    SizedListEncoding.length_elem_le (encA := encPoint) (encL := encList encPoint)
      (subdivisionVertexList segs) v (mem_subdivisionVertices_iff.mp (hsub v hv))
  have hlen : pts.length ≤ L := by
    have hcard : pts.toFinset.card ≤ (subdivisionVertexList segs).toFinset.card :=
      Finset.card_le_card fun v hv => hsub v (List.mem_toFinset.mp hv)
    calc pts.length = pts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (subdivisionVertexList segs).toFinset.card := hcard
      _ ≤ (subdivisionVertexList segs).length := List.toFinset_card_le _
      _ ≤ L := SizedListEncoding.length_le (encA := encPoint) (encL := encList encPoint) _
  exact (length_encList_le encPoint pts helem).trans (Nat.mul_le_mul_right (2 * L + 1) hlen)

/-! ### 2. Section 2.2: Polynomial-Time Greedy $H_4 = 25/12$ Set Cover Algorithm -/

/-- Pick the first subdivision vertex stabbing the maximum positive number of remaining faces
in `R`, matching `Cslib.Algorithms.Lean.SetCover.bestSet` with unit weights. -/
@[expose] def greedyPickVertex (segs : SubdivisionInput) (R : List (List (ℕ × ℕ))) :
    Option Point :=
  let J := (subdivisionUniqueVertices segs).filter fun v =>
    R.any fun F => vertexStabsFaceCells segs v F
  J.find? fun v =>
    J.all fun w =>
      decide ((R.filter fun F => vertexStabsFaceCells segs w F).length ≤
        (R.filter fun F => vertexStabsFaceCells segs v F).length)

/-- One round of the greedy Set Cover loop: append the best vertex (in reverse order) and filter
out all faces stabbed by it. -/
@[expose] def greedyStep (segs : SubdivisionInput) (st : Route × List (List (ℕ × ℕ))) :
    Route × List (List (ℕ × ℕ)) :=
  let pick := greedyPickVertex segs st.2
  if pick.isSome then
    let v := pick.getD (0, 0)
    (v :: st.1, st.2.filter fun F => !vertexStabsFaceCells segs v F)
  else
    st

/-- Polynomial-time greedy Set Cover algorithm for `Stabbing-Subdivision` (Section 2.2). -/
@[expose] def greedyStabbing (segs : SubdivisionInput) : Route :=
  if decide (IsValidSubdivision segs) then
    (((greedyStep segs)^[(boundedFaceCells segs).length] ([], boundedFaceCells segs)).1).reverse
  else
    []

private lemma find?_argmax_eq_argmin {α : Type*} {f : α → ℚ} {g : α → ℕ}
    {l : List α} (hrev : ∀ a ∈ l, ∀ b ∈ l, f a ≤ f b ↔ g b ≤ g a) :
    (l.find? fun v => l.all fun w => decide (g w ≤ g v)) = l.argmin f := by
  classical
  by_cases hnil : l = []
  · subst hnil; simp
  · rcases harg : l.argmin f with _ | m
    · exact absurd (List.argmin_eq_none.mp harg) hnil
    · have hm := (List.argmin_eq_some_iff (f := f)).mp harg
      obtain ⟨hm_mem, hm_min, hm_first⟩ := hm
      have hPm : (l.all fun w => decide (g w ≤ g m)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro w hw
        exact (hrev m hm_mem w hw).mp (hm_min w hw)
      have hfind_ne : (l.find? fun v => l.all fun w => decide (g w ≤ g v)) ≠ none := by
        rw [ne_eq, List.find?_eq_none]
        push Not
        exact ⟨m, hm_mem, by simp [hPm]⟩
      rcases hfind : l.find? (fun v => l.all fun w => decide (g w ≤ g v)) with _ | u
      · exact absurd hfind hfind_ne
      · obtain ⟨hPu, xs, ys, hl_eq, hxs⟩ := List.find?_eq_some_iff_append.mp hfind
        have hu_mem : u ∈ l := by rw [hl_eq]; simp
        have hu_max : ∀ w ∈ l, g w ≤ g u := by
          simpa only [List.all_eq_true, decide_eq_true_eq] using hPu
        have hf_um : f u ≤ f m := (hrev u hu_mem m hm_mem).mpr (hu_max m hm_mem)
        have hidx_mu : l.idxOf m ≤ l.idxOf u := hm_first u hu_mem hf_um
        have hm_not_xs : m ∉ xs := fun hmx => by
          have hfalse := hxs m hmx
          simp [hPm] at hfalse
        have hu_not_xs : u ∉ xs := fun hux => by
          have hfalse := hxs u hux
          simp [hPu] at hfalse
        have hidx_u : l.idxOf u = xs.length := by
          rw [hl_eq, List.idxOf_append_of_notMem hu_not_xs]
          simp
        have hidx_m : xs.length ≤ l.idxOf m := by
          rw [hl_eq, List.idxOf_append_of_notMem hm_not_xs]
          exact Nat.le_add_right _ _
        have hidx_eq : l.idxOf m = l.idxOf u := Nat.le_antisymm hidx_mu (hidx_u ▸ hidx_m)
        have hmu : m = u := (List.idxOf_inj hm_mem).mp hidx_eq
        exact congrArg some hmu.symm

/-- Set-cover incidence map for a subdivision: each vertex covers the bounded face cell-lists it
stabs. -/
noncomputable def faceCoverSet (segs : SubdivisionInput) (v : Point) :
    Finset (List (ℕ × ℕ)) :=
  (boundedFaceCells segs).toFinset.filter fun F => vertexStabsFaceCells segs v F = true

private lemma greedyPickVertex_eq_bestSet (segs : SubdivisionInput) {R : List (List (ℕ × ℕ))}
    (hnd : R.Nodup) (hsub : ∀ F ∈ R, F ∈ boundedFaceCells segs) :
    greedyPickVertex segs R =
      bestSet (faceCoverSet segs) (fun _ => (1 : ℚ))
        (subdivisionUniqueVertices segs) R.toFinset := by
  dsimp only [greedyPickVertex, bestSet]
  have hfilt_eq :
      ((subdivisionUniqueVertices segs).filter fun v =>
        R.any fun F => vertexStabsFaceCells segs v F) =
      ((subdivisionUniqueVertices segs).filter fun v =>
        decide ((faceCoverSet segs v ∩ R.toFinset).Nonempty)) := by
    apply List.filter_congr
    intro v _
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [List.any_eq_true, Finset.Nonempty, Finset.mem_inter,
      faceCoverSet, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨F, hFR, hst⟩; exact ⟨F, ⟨hsub F hFR, hst⟩, hFR⟩
    · rintro ⟨F, ⟨_, hst⟩, hFR⟩; exact ⟨F, hFR, hst⟩
  rw [hfilt_eq]
  apply find?_argmax_eq_argmin
  intro a ha b hb
  have ha_ne : 0 < (faceCoverSet segs a ∩ R.toFinset).card := by
    have hmem := (List.mem_filter.mp ha).2
    exact (of_decide_eq_true hmem).card_pos
  have hb_ne : 0 < (faceCoverSet segs b ∩ R.toFinset).card := by
    have hmem := (List.mem_filter.mp hb).2
    exact (of_decide_eq_true hmem).card_pos
  have hcard : ∀ v : Point,
      (R.filter fun F => vertexStabsFaceCells segs v F).length =
        (faceCoverSet segs v ∩ R.toFinset).card := by
    intro v
    have hnd_f : (R.filter fun F => vertexStabsFaceCells segs v F).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext F
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_inter, faceCoverSet,
      Finset.mem_filter]
    constructor
    · rintro ⟨hFR, hst⟩; exact ⟨⟨hsub F hFR, hst⟩, hFR⟩
    · rintro ⟨⟨_, hst⟩, hFR⟩; exact ⟨hFR, hst⟩
  rw [hcard a, hcard b]
  simp only [costPerUncovered, one_div]
  have ha_pos : (0 : ℚ) < ((faceCoverSet segs a ∩ R.toFinset).card : ℚ) := by exact_mod_cast ha_ne
  have hb_pos : (0 : ℚ) < ((faceCoverSet segs b ∩ R.toFinset).card : ℚ) := by exact_mod_cast hb_ne
  rw [inv_le_inv₀ ha_pos hb_pos]
  exact_mod_cast Iff.rfl

private lemma greedyStep_iterate_spec (segs : SubdivisionInput) :
    ∀ (k : ℕ) (chosen : Route) (R : List (List (ℕ × ℕ))),
      R.Nodup → (∀ F ∈ R, F ∈ boundedFaceCells segs) →
      (((greedyStep segs)^[k] (chosen, R)).1).reverse =
        chosen.reverse ++
          greedyLoop (faceCoverSet segs) (fun _ => (1 : ℚ)) (subdivisionUniqueVertices segs)
            k R.toFinset := by
  intro k
  induction k with
  | zero =>
    intro chosen R _ _
    simp [greedyLoop]
  | succ k ih =>
    intro chosen R hnd hsub
    rw [Function.iterate_succ_apply]
    dsimp only [greedyStep, greedyLoop]
    rw [greedyPickVertex_eq_bestSet segs hnd hsub]
    rcases hbest : bestSet (faceCoverSet segs) (fun _ => (1 : ℚ))
        (subdivisionUniqueVertices segs) R.toFinset with _ | v
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hfix : ∀ t, (greedyStep segs)^[t] (chosen, R) = (chosen, R) := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', iht]
          dsimp only [greedyStep]
          rw [greedyPickVertex_eq_bestSet segs hnd hsub, hbest]
          rfl
      rw [hfix k]
      simp
    · simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      let R' := R.filter fun F => !vertexStabsFaceCells segs v F
      have hnd' : R'.Nodup := hnd.filter _
      have hsub' : ∀ F ∈ R', F ∈ boundedFaceCells segs :=
        fun F hF => hsub F (List.mem_filter.mp hF).1
      have hR'_eq : R'.toFinset = R.toFinset \ faceCoverSet segs v := by
        ext F
        simp only [R', List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
          Finset.mem_sdiff, faceCoverSet, Finset.mem_filter]
        constructor
        · rintro ⟨hFR, hnot⟩
          exact ⟨hFR, fun ⟨_, hst⟩ => by simp [hst] at hnot⟩
        · rintro ⟨hFR, hnot⟩
          refine ⟨hFR, ?_⟩
          cases hst : vertexStabsFaceCells segs v F
          · rfl
          · exact (hnot ⟨hsub F hFR, hst⟩).elim
      rw [ih (v :: chosen) R' hnd' hsub', hR'_eq]
      simp [List.reverse_cons, List.append_assoc]

/-- On every valid subdivision, `greedyStabbing` produces the exact same sequence of vertices as
`Cslib.Algorithms.Lean.SetCover.greedy` with unit weights. -/
theorem greedyStabbing_eq_setCover_greedy {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) :
    greedyStabbing segs =
      greedy (faceCoverSet segs) (fun _ => (1 : ℚ)) (subdivisionUniqueVertices segs)
        (boundedFaceCells segs).toFinset := by
  have hnd : (boundedFaceCells segs).Nodup := List.nodup_eraseDupsBy_eq _
  have hcard : (boundedFaceCells segs).toFinset.card = (boundedFaceCells segs).length :=
    List.toFinset_card_of_nodup hnd
  simp only [greedyStabbing, hval, decide_true, ↓reduceIte, greedy, hcard]
  simpa using greedyStep_iterate_spec segs (boundedFaceCells segs).length [] (boundedFaceCells segs)
    hnd (fun _ h => h)

/-- `greedyPickVertex` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_greedyPickVertex :
    ComputableInPolyTime
      (fun p : SubdivisionInput × List (List (ℕ × ℕ)) => greedyPickVertex p.1 p.2)
      (encPair encSubdivision (encList (encList (encPair encUnary encUnary))))
      (encOption encPoint) := by
  let encF := encList (encPair encUnary encUnary)
  let E := encPair encSubdivision (encList encF)
  dsimp only [greedyPickVertex]
  have hJ : ComputableInPolyTime
      (fun p : SubdivisionInput × List (List (ℕ × ℕ)) =>
        (subdivisionUniqueVertices p.1).filter fun v =>
          p.2.any fun F => vertexStabsFaceCells p.1 v F)
      E encRoute := by
    apply ComputableInPolyTime.filterWithInput
      (computableInPolyTime_subdivisionUniqueVertices.comp (ComputableInPolyTime.fst _ _))
    apply ComputableInPolyTime.anyWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    let E2 := encPair (encPair E encPoint) encF
    have hsegs : ComputableInPolyTime
        (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × List (ℕ × ℕ) => q.1.1.1)
        E2 encSubdivision :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hv : ComputableInPolyTime
        (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × List (ℕ × ℕ) => q.1.2)
        E2 encPoint :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hF : ComputableInPolyTime
        (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × List (ℕ × ℕ) => q.2)
        E2 encF :=
      ComputableInPolyTime.snd _ _
    exact computableInPolyTime_vertexStabsFaceCells.comp ((hsegs.prod hv).prod hF)
  apply ComputableInPolyTime.findWithInput hJ
  apply ComputableInPolyTime.allWithInput (hJ.comp (ComputableInPolyTime.fst _ _))
  let E3 := encPair (encPair E encPoint) encPoint
  have hsegs : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × Point => q.1.1.1)
      E3 encSubdivision :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hR : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × Point => q.1.1.2)
      E3 (encList encF) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × Point => q.1.2)
      E3 encPoint :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × Point => q.2)
      E3 encPoint :=
    ComputableInPolyTime.snd _ _
  have hscore_w : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × Point =>
        (q.1.1.2.filter fun F => vertexStabsFaceCells q.1.1.1 q.2 F).length)
      E3 encUnary := by
    apply (ComputableInPolyTime.length_list encF).comp
    apply ComputableInPolyTime.filterWithInput hR
    exact computableInPolyTime_vertexStabsFaceCells.comp
      (((hsegs.comp (ComputableInPolyTime.fst _ _)).prod
        (hw.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
  have hscore_v : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (List (ℕ × ℕ))) × Point) × Point =>
        (q.1.1.2.filter fun F => vertexStabsFaceCells q.1.1.1 q.1.2 F).length)
      E3 encUnary := by
    apply (ComputableInPolyTime.length_list encF).comp
    apply ComputableInPolyTime.filterWithInput hR
    exact computableInPolyTime_vertexStabsFaceCells.comp
      (((hsegs.comp (ComputableInPolyTime.fst _ _)).prod
        (hv.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.unary_le' hscore_w hscore_v

private lemma computableInPolyTime_greedyStep_pick :
    ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => greedyPickVertex p.1 p.2.2)
      (encPair encSubdivision (encPair encRoute (encList (encList (encPair encUnary encUnary)))))
      (encOption encPoint) := by
  let encF := encList (encPair encUnary encUnary)
  let encSt := encPair encRoute (encList encF)
  let E := encPair encSubdivision encSt
  have hsegs0 : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => p.1) E encSubdivision :=
    ComputableInPolyTime.fst encSubdivision encSt
  have hrem0 : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => p.2.2) E (encList encF) :=
    (ComputableInPolyTime.snd encRoute (encList encF)).comp
      (ComputableInPolyTime.snd encSubdivision encSt)
  exact computableInPolyTime_greedyPickVertex.comp (hsegs0.prod hrem0)

private lemma computableInPolyTime_greedyStep_rem :
    ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) =>
        p.2.2.filter fun F =>
          !vertexStabsFaceCells p.1 ((greedyPickVertex p.1 p.2.2).getD (0, 0)) F)
      (encPair encSubdivision (encPair encRoute (encList (encList (encPair encUnary encUnary)))))
      (encList (encList (encPair encUnary encUnary))) := by
  let encF := encList (encPair encUnary encUnary)
  let encSt := encPair encRoute (encList encF)
  let E := encPair encSubdivision encSt
  have hsegs0 : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => p.1) E encSubdivision :=
    ComputableInPolyTime.fst encSubdivision encSt
  have hrem0 : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => p.2.2) E (encList encF) :=
    (ComputableInPolyTime.snd encRoute (encList encF)).comp
      (ComputableInPolyTime.snd encSubdivision encSt)
  have hv : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) =>
        (greedyPickVertex p.1 p.2.2).getD (0, 0)) E encPoint :=
    ComputableInPolyTime.optionGetDWithInput computableInPolyTime_greedyStep_pick
      (ComputableInPolyTime.const ((0, 0) : Point))
  apply ComputableInPolyTime.filterWithInput hrem0
  let E3 := encPair E encF
  have hp3 : ComputableInPolyTime
      (fun r : (SubdivisionInput × (Route × List (List (ℕ × ℕ)))) × List (ℕ × ℕ) => r.1) E3 E :=
    ComputableInPolyTime.fst E encF
  have hF3 : ComputableInPolyTime
      (fun r : (SubdivisionInput × (Route × List (List (ℕ × ℕ)))) × List (ℕ × ℕ) => r.2)
      E3 encF :=
    ComputableInPolyTime.snd E encF
  exact ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_vertexStabsFaceCells.comp
      (((hsegs0.comp hp3).prod (hv.comp hp3)).prod hF3))

/-- `greedyStep` is computable in polynomial time. -/
theorem computableInPolyTime_greedyStep :
    ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => greedyStep p.1 p.2)
      (encPair encSubdivision (encPair encRoute (encList (encList (encPair encUnary encUnary)))))
      (encPair encRoute (encList (encList (encPair encUnary encUnary)))) := by
  let encF := encList (encPair encUnary encUnary)
  let encSt := encPair encRoute (encList encF)
  let E := encPair encSubdivision encSt
  have hst0 : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => p.2) E encSt :=
    ComputableInPolyTime.snd encSubdivision encSt
  have hchosen0 : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) => p.2.1) E encRoute :=
    (ComputableInPolyTime.fst encRoute (encList encF)).comp hst0
  have hcond : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) =>
        (greedyPickVertex p.1 p.2.2).isSome) E encBool :=
    ComputableInPolyTime.optionIsSome computableInPolyTime_greedyStep_pick
  have hv : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) =>
        (greedyPickVertex p.1 p.2.2).getD (0, 0)) E encPoint :=
    ComputableInPolyTime.optionGetDWithInput computableInPolyTime_greedyStep_pick
      (ComputableInPolyTime.const ((0, 0) : Point))
  have hchosen : ComputableInPolyTime
      (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) =>
        (greedyPickVertex p.1 p.2.2).getD (0, 0) :: p.2.1) E encRoute :=
    hv.cons' hchosen0
  change ComputableInPolyTime
    (fun p : SubdivisionInput × (Route × List (List (ℕ × ℕ))) =>
      if (greedyPickVertex p.1 p.2.2).isSome then
        ((greedyPickVertex p.1 p.2.2).getD (0, 0) :: p.2.1,
         p.2.2.filter fun F =>
           !vertexStabsFaceCells p.1 ((greedyPickVertex p.1 p.2.2).getD (0, 0)) F)
      else p.2) E encSt
  exact ComputableInPolyTime.ite hcond (hchosen.prod computableInPolyTime_greedyStep_rem) hst0

private lemma greedyStep_iterate_inv (segs : SubdivisionInput) :
    ∀ k : ℕ,
      let st := (greedyStep segs)^[k] ([], boundedFaceCells segs)
      st.1.length ≤ k ∧
      (∀ v ∈ st.1, v ∈ subdivisionVertices segs) ∧
      List.Sublist st.2 (boundedFaceCells segs) := by
  intro k
  induction k with
  | zero => exact ⟨le_rfl, fun _ h => by simp at h, List.Sublist.refl _⟩
  | succ k ih =>
    obtain ⟨hlen, hsubV, hsubR⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (greedyStep segs)^[k] ([], boundedFaceCells segs)
    dsimp only [greedyStep]
    rcases hpick : greedyPickVertex segs st.2 with _ | v
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hlen.trans (Nat.le_succ k), hsubV, hsubR⟩
    · simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      refine ⟨by simp; omega, ?_, (List.filter_sublist).trans hsubR⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hmem : u ∈ (subdivisionUniqueVertices segs).filter fun w =>
            st.2.any fun F => vertexStabsFaceCells segs w F := List.mem_of_find?_eq_some hpick
        exact (mem_subdivisionUniqueVertices_iff segs u).mp (List.mem_filter.mp hmem).1
      · exact hsubV u hu'

/-- `greedyStabbing` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_greedyStabbing :
    ComputableInPolyTime greedyStabbing encSubdivision encRoute := by
  let encF := encList (encPair encUnary encUnary)
  let encSt := encPair encRoute (encList encF)
  unfold greedyStabbing
  apply ComputableInPolyTime.ite computableInPolyTime_isValidSubdivision
  · apply (ComputableInPolyTime.listReverse encPoint).comp
    apply (ComputableInPolyTime.fst encRoute (encList encF)).comp
    have hcount : ComputableInPolyTime (fun segs => (boundedFaceCells segs).length)
        encSubdivision encUnary :=
      (ComputableInPolyTime.length_list encF).comp computableInPolyTime_boundedFaceCells
    have hinit : ComputableInPolyTime
        (fun segs : SubdivisionInput => (([] : Route), boundedFaceCells segs))
        encSubdivision encSt :=
      (ComputableInPolyTime.const ([] : Route)).prod computableInPolyTime_boundedFaceCells
    let LV : SubdivisionInput → ℕ :=
      fun segs => (encList encPoint (subdivisionVertexList segs)).length
    let LF : SubdivisionInput → ℕ :=
      fun segs => (encList encF (boundedFaceCells segs)).length
    let B : SubdivisionInput → ℕ :=
      fun segs => 2 * ((boundedFaceCells segs).length * (2 * LV segs + 1)) + 1 + LF segs
    have hLV : ComputableInPolyTime LV encSubdivision encUnary :=
      (ComputableInPolyTime.encoding_length _).comp computableInPolyTime_subdivisionVertexList
    have hLF : ComputableInPolyTime LF encSubdivision encUnary :=
      (ComputableInPolyTime.encoding_length _).comp computableInPolyTime_boundedFaceCells
    have hB : PolyBounded (fun segs => (encSubdivision segs).length) B :=
      (by fun_prop : ComputableInPolyTime B encSubdivision encUnary).polyBounded
    exact ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount hinit
      computableInPolyTime_greedyStep hB fun segs i hi => by
        obtain ⟨hlen, hsubV, hsubR⟩ := greedyStep_iterate_inv segs i
        set st := (greedyStep segs)^[i] ([], boundedFaceCells segs)
        have helem : ∀ v ∈ st.1, (encPoint v).length ≤ LV segs := fun v hv =>
          SizedListEncoding.length_elem_le (encA := encPoint) (encL := encList encPoint)
            (subdivisionVertexList segs) v (mem_subdivisionVertices_iff.mp (hsubV v hv))
        have h1 : (encRoute st.1).length ≤ (boundedFaceCells segs).length * (2 * LV segs + 1) :=
          (length_encList_le encPoint st.1 helem).trans
            (Nat.mul_le_mul_right _ (hlen.trans hi))
        have h2 : (encList encF st.2).length ≤ LF segs := length_encList_sublist encF hsubR
        rw [length_encPair]
        dsimp only [B]
        omega
  · exact ComputableInPolyTime.const ([] : Route)

/-- `greedyStabbing` always outputs a feasible solution to `stabbingOptProblem`. -/
theorem greedyStabbing_feasible (segs : SubdivisionInput) :
    stabbingOptProblem.Feasible segs (greedyStabbing segs) := by
  rw [stabbingOptProblem_feasible]
  by_cases hval : IsValidSubdivision segs
  · rw [greedyStabbing_eq_setCover_greedy hval]
    refine ⟨nodup_greedy, fun v hv =>
        (mem_subdivisionUniqueVertices_iff segs v).mp (greedy_subset hv), fun _ => ?_⟩
    by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
    · intro f hf
      have hemp : boundedFaces segs = ∅ :=
        boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)
      rw [hemp] at hf; exact False.elim hf
    · push Not at hdeg
      have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
      have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
      have hcov : ∀ F ∈ (boundedFaceCells segs).toFinset,
          ∃ v ∈ subdivisionUniqueVertices segs, F ∈ faceCoverSet segs v := by
        intro F hF
        have hF' : F ∈ boundedFaceCells segs := List.mem_toFinset.mp hF
        obtain ⟨C, hCne, rfl⟩ := mem_boundedFaceCells_iff.mp hF'
        obtain ⟨v, hv, hvC⟩ := exists_vertex_in_bounded_comp hval hx hy hCne
        refine ⟨v, (mem_subdivisionUniqueVertices_iff segs v).mpr hv,
          Finset.mem_filter.mpr ⟨hF, (vertexStabsFaceCells_compCellList_iff hval hx hy hCne v).mpr
            hvC⟩⟩
      intro f hf
      rw [boundedFaces_eq_image_comp hval hx hy] at hf
      obtain ⟨C, hCne, rfl⟩ := hf
      have hF : compCellList segs C ∈ (boundedFaceCells segs).toFinset :=
        List.mem_toFinset.mpr (mem_boundedFaceCells_iff.mpr ⟨C, hCne, rfl⟩)
      obtain ⟨v, hv_g, hv_cov⟩ := greedy_covers (w := fun _ => (1 : ℚ)) hcov _ hF
      have hst : vertexStabsFaceCells segs v (compCellList segs C) = true :=
        (Finset.mem_filter.mp hv_cov).2
      exact ⟨realPoint v, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv_g),
        (vertexStabsFaceCells_compCellList_iff hval hx hy hCne v).mp hst⟩
  · simp only [greedyStabbing, hval, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨List.nodup_nil, fun _ h => by simp at h, fun hv => absurd hv hval⟩

private lemma faceCoverSet_card_le_four {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    (v : Point) : (faceCoverSet segs v ∩ (boundedFaceCells segs).toFinset).card ≤ 4 := by
  classical
  by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
  · have hbf : boundedFaceCells segs = [] := boundedFaceCells_eq_nil_of_degenerate hdeg
    simp [faceCoverSet, hbf]
  · push Not at hdeg
    have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
    have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
    let S₀ : Finset (List (ℕ × ℕ)) := faceCoverSet segs v ∩ (boundedFaceCells segs).toFinset
    let φ : List (ℕ × ℕ) → Set (ℝ × ℝ) := fun F =>
      if h : ∃ C : (gridGraph segs).ConnectedComponent,
          C ≠ (gridGraph segs).connectedComponentMk none ∧ F = compCellList segs C then
        closure (compRegion segs hx hy h.choose)
      else ∅
    have hinj : Set.InjOn φ (S₀ : Set (List (ℕ × ℕ))) := by
      intro F₁ hF₁ F₂ hF₂ hφ
      have h1 : ∃ C : (gridGraph segs).ConnectedComponent,
          C ≠ (gridGraph segs).connectedComponentMk none ∧ F₁ = compCellList segs C :=
        mem_boundedFaceCells_iff.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hF₁).2)
      have h2 : ∃ C : (gridGraph segs).ConnectedComponent,
          C ≠ (gridGraph segs).connectedComponentMk none ∧ F₂ = compCellList segs C :=
        mem_boundedFaceCells_iff.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hF₂).2)
      simp only [φ, h1, h2, ↓reduceDIte] at hφ
      have hop1 : compRegion segs hx hy h1.choose ∈ boundedOpenFaces segs :=
        (boundedOpenFaces_eq_image_compRegion hval hx hy).symm ▸ ⟨h1.choose, h1.choose_spec.1, rfl⟩
      have hop2 : compRegion segs hx hy h2.choose ∈ boundedOpenFaces segs :=
        (boundedOpenFaces_eq_image_compRegion hval hx hy).symm ▸ ⟨h2.choose, h2.choose_spec.1, rfl⟩
      have hreg_eq : compRegion segs hx hy h1.choose = compRegion segs hx hy h2.choose :=
        closure_injOn_boundedOpenFaces segs hop1 hop2 hφ
      obtain ⟨u, hu⟩ := h1.choose.nonempty_supp
      have hu_ne : u ≠ none := fun h =>
        h1.choose_spec.1 (by rw [← (h1.choose.mem_supp_iff u).mp hu, h])
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hu_ne
      have hpt1 : cellCenter segs c ∈ compRegion segs hx hy h1.choose := by
        rw [mem_compRegion_iff]
        have hopen := cellCenter_mem_openCell c
        have hnotarr : cellCenter segs c ∉ arrangement segs :=
          Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hopen
        have hcl : cellCenter segs c ∈ closedCell segs c :=
          ⟨⟨hopen.1.1.le, hopen.1.2.le⟩, ⟨hopen.2.1.le, hopen.2.2.le⟩⟩
        have hreach := reachable_of_closedCell_mem hval hx hy hnotarr hcl
        exact ⟨hnotarr, by rwa [SimpleGraph.ConnectedComponent.eq.mpr hreach]⟩
      have hpt2 : cellCenter segs c ∈ compRegion segs hx hy h2.choose := hreg_eq ▸ hpt1
      have hmem1 := ((mem_compRegion_iff (segs := segs) (hx := hx) (hy := hy)).mp hpt1).2
      have hmem2 := ((mem_compRegion_iff (segs := segs) (hx := hx) (hy := hy)).mp hpt2).2
      have hCeq : h1.choose = h2.choose :=
        hmem1.symm.trans hmem2
      rw [h1.choose_spec.2, h2.choose_spec.2, hCeq]
    have himg_sub : φ '' (S₀ : Set (List (ℕ × ℕ))) ⊆
        {f ∈ boundedFaces segs | realPoint v ∈ f} := by
      rintro _ ⟨F, hF, rfl⟩
      have hF_bf : F ∈ boundedFaceCells segs := List.mem_toFinset.mp (Finset.mem_inter.mp hF).2
      have hF_st : vertexStabsFaceCells segs v F = true :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hF).1).2
      have h1 : ∃ C : (gridGraph segs).ConnectedComponent,
          C ≠ (gridGraph segs).connectedComponentMk none ∧ F = compCellList segs C :=
        mem_boundedFaceCells_iff.mp hF_bf
      simp only [φ, h1, ↓reduceDIte]
      refine ⟨(boundedFaces_eq_image_comp hval hx hy).symm ▸ ⟨h1.choose, h1.choose_spec.1, rfl⟩, ?_⟩
      rw [← vertexStabsFaceCells_compCellList_iff hval hx hy h1.choose_spec.1 v, ← h1.choose_spec.2]
      exact hF_st
    have hfin : {f ∈ boundedFaces segs | realPoint v ∈ f}.Finite :=
      (boundedFaces_finite hval).subset fun _ hf => hf.1
    have hcard_img : (S₀.image φ).card = S₀.card := Finset.card_image_of_injOn hinj
    have hcoe_img : ((S₀.image φ : Finset (Set (ℝ × ℝ))) : Set (Set (ℝ × ℝ))) =
        φ '' (S₀ : Set (List (ℕ × ℕ))) := Finset.coe_image
    calc S₀.card = (S₀.image φ).card := hcard_img.symm
      _ = ((S₀.image φ : Finset (Set (ℝ × ℝ))) : Set (Set (ℝ × ℝ))).ncard :=
        (Set.ncard_coe_finset _).symm
      _ = (φ '' (S₀ : Set (List (ℕ × ℕ)))).ncard := by rw [hcoe_img]
      _ ≤ {f ∈ boundedFaces segs | realPoint v ∈ f}.ncard := Set.ncard_le_ncard himg_sub hfin
      _ ≤ 4 := card_faces_at_point_le_four hval (realPoint v)

/-- Exact value of the fourth harmonic number $H_4 = 1 + 1/2 + 1/3 + 1/4 = 25/12$. -/
theorem harmonic_four_eq : harmonic 4 = 25 / 12 := by
  simp only [harmonic_succ, harmonic_zero]
  norm_num

/-- Section 2.2 (sharp $H_4 = 25/12$ greedy approximation): on every valid subdivision `segs`,
`greedyStabbing segs` stabs all bounded faces of `segs` and satisfies
`12 * (greedyStabbing segs).length ≤ 25 * S.card` (equivalently
`((greedyStabbing segs).length : ℝ) ≤ (harmonic 4 : ℝ) * S.card`) against every real-plane
stabbing set `S : Finset (ℝ × ℝ)`. -/
theorem greedyStabbing_approx_harmonic_four {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (S : Finset (ℝ × ℝ))
    (hS : IsStabbingSet (boundedFaces segs) S) :
    12 * (greedyStabbing segs).length ≤ 25 * S.card := by
  obtain ⟨V, hVsub, hVcard, hVstab⟩ := exists_optimal_vertex_stabbing hval hS
  rw [greedyStabbing_eq_setCover_greedy hval]
  by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
  · have hbf : boundedFaceCells segs = [] := boundedFaceCells_eq_nil_of_degenerate hdeg
    simp [hbf, greedy, greedyLoop]
  · push Not at hdeg
    have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
    have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
    have hcov : ∀ F ∈ (boundedFaceCells segs).toFinset, ∃ v ∈ V, F ∈ faceCoverSet segs v := by
      intro F hF
      have hF' : F ∈ boundedFaceCells segs := List.mem_toFinset.mp hF
      obtain ⟨C, hCne, rfl⟩ := mem_boundedFaceCells_iff.mp hF'
      have hf : closure (compRegion segs hx hy C) ∈ boundedFaces segs :=
        (boundedFaces_eq_image_comp hval hx hy).symm ▸ ⟨C, hCne, rfl⟩
      obtain ⟨p, hp_img, hp_f⟩ := hVstab _ hf
      obtain ⟨v, hvV, rfl⟩ := Finset.mem_image.mp hp_img
      exact ⟨v, hvV, Finset.mem_filter.mpr
        ⟨hF, (vertexStabsFaceCells_compCellList_iff hval hx hy hCne v).mpr hp_f⟩⟩
    have hbound := sum_greedy_le_harmonic_mul (𝕜 := ℚ)
      (S := faceCoverSet segs) (w := fun _ => (1 : ℚ))
      (J := subdivisionUniqueVertices segs) (U := (boundedFaceCells segs).toFinset)
      (C := V) (d := 4)
      (fun _ _ => zero_le_one)
      (fun v hv => (mem_subdivisionUniqueVertices_iff segs v).mpr (hVsub hv))
      hcov
      (fun v _ => faceCoverSet_card_le_four hval v)
    simp only [List.map_const', List.sum_replicate, mul_one,
      Finset.sum_const, nsmul_eq_mul, harmonic_four_eq] at hbound
    have hq : ((12 * (greedy (faceCoverSet segs) (fun _ => (1 : ℚ))
        (subdivisionUniqueVertices segs) (boundedFaceCells segs).toFinset).length : ℕ) : ℚ) ≤
        ((25 * V.card : ℕ) : ℚ) := by
      push_cast
      linarith
    have hnat : 12 * (greedy (faceCoverSet segs) (fun _ => (1 : ℚ))
        (subdivisionUniqueVertices segs) (boundedFaceCells segs).toFinset).length ≤
        25 * V.card := by
      exact_mod_cast hq
    exact hnat.trans (Nat.mul_le_mul_left 25 hVcard)

/-! ### 3. Section 2.2 Formalization Note: `2.083 < H_4 = 25/12` and Tight Greedy Witness -/

/-- Exact arithmetic refutation of the `2.083` truncation of $H_4 = 25/12 = 2.08\overline{3}$
stated in Section 2.2 (`main.tex:287-291`). -/
theorem harmonic_four_gt_2083 : (2083 : ℚ) / 1000 < harmonic 4 := by
  rw [harmonic_four_eq]
  norm_num

/-- Set family for the tight 48-element / 12-OPT Set Cover instance with sets of size at most `4`:
* indices `0..2`: 3 spoiler sets of size `4` partitioning column `0` (`{4r}`),
* indices `3..6`: 4 spoiler sets of size `3` partitioning column `1` (`{4r+1}`),
* indices `7..12`: 6 spoiler sets of size `2` partitioning column `2` (`{4r+2}`),
* indices `13..24`: 12 spoiler sets of size `1` partitioning column `3` (`{4r+3}`),
* indices `25..36`: 12 optimal sets of size `4` partitioning the 12 rows `{4r, 4r+1, 4r+2, 4r+3}`.
-/
private def tightFourSet (i : Fin 37) : Finset (Fin 48) :=
  Finset.univ.filter fun x : Fin 48 =>
    if i.1 < 3 then
      x.1 % 4 = 0 ∧ 4 * i.1 ≤ x.1 / 4 ∧ x.1 / 4 < 4 * i.1 + 4
    else if i.1 < 7 then
      let k := i.1 - 3
      x.1 % 4 = 1 ∧ 3 * k ≤ x.1 / 4 ∧ x.1 / 4 < 3 * k + 3
    else if i.1 < 13 then
      let k := i.1 - 7
      x.1 % 4 = 2 ∧ 2 * k ≤ x.1 / 4 ∧ x.1 / 4 < 2 * k + 2
    else if i.1 < 25 then
      let k := i.1 - 13
      x.1 % 4 = 3 ∧ x.1 / 4 = k
    else
      x.1 / 4 = i.1 - 25

private def tightFourRem (j : ℕ) : Finset (Fin 48) :=
  Finset.univ.filter fun x : Fin 48 =>
    if j ≤ 3 then
      (x.1 % 4 = 0 ∧ 4 * j ≤ x.1 / 4) ∨ 1 ≤ x.1 % 4
    else if j ≤ 7 then
      (x.1 % 4 = 1 ∧ 3 * (j - 3) ≤ x.1 / 4) ∨ 2 ≤ x.1 % 4
    else if j ≤ 13 then
      (x.1 % 4 = 2 ∧ 2 * (j - 7) ≤ x.1 / 4) ∨ 3 ≤ x.1 % 4
    else
      x.1 % 4 = 3 ∧ j - 13 ≤ x.1 / 4

private def tightFourPhase (j : ℕ) : ℕ :=
  if j < 3 then 4 else if j < 7 then 3 else if j < 13 then 2 else 1

private lemma tightFourSet_card_le_four (i : Fin 37) : (tightFourSet i).card ≤ 4 := by
  let f : Fin 48 → Fin 4 := fun x =>
    ⟨(if i.1 < 3 then x.1 / 4 - 4 * i.1
      else if i.1 < 7 then x.1 / 4 - 3 * (i.1 - 3)
      else if i.1 < 13 then x.1 / 4 - 2 * (i.1 - 7)
      else if i.1 < 25 then 0
      else x.1 % 4) % 4, Nat.mod_lt _ (by decide)⟩
  have hinj : Set.InjOn f (tightFourSet i : Set (Fin 48)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, tightFourSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hval := congrArg Fin.val hxy
    simp only [f] at hval
    apply Fin.ext
    split_ifs at hx hy hval <;> omega
  calc (tightFourSet i).card = ((tightFourSet i).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 4 := Fintype.card_fin 4

private lemma tightFourRem_zero : tightFourRem 0 = Finset.univ := by
  ext x; simp only [tightFourRem, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  split_ifs <;> omega

private lemma tightFourRem_25 : tightFourRem 25 = ∅ := by
  ext x; simp only [tightFourRem, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  split_ifs <;> omega

private lemma tightFourRem_sdiff (j : ℕ) (hj : j < 25) :
    tightFourRem j \ tightFourSet ⟨j, by omega⟩ = tightFourRem (j + 1) := by
  ext x
  simp only [Finset.mem_sdiff, tightFourRem, tightFourSet, Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs <;> omega

private lemma tightFour_target_card (j : ℕ) (hj : j < 25) :
    tightFourPhase j ≤ (tightFourSet ⟨j, by omega⟩ ∩ tightFourRem j).card := by
  let g : Fin (tightFourPhase j) → Fin 48 := fun t =>
    ⟨if j < 3 then 4 * (4 * j + t.1)
     else if j < 7 then 4 * (3 * (j - 3) + t.1) + 1
     else if j < 13 then 4 * (2 * (j - 7) + t.1) + 2
     else 4 * (j - 13) + 3, by
       have ht := t.isLt; dsimp only [tightFourPhase] at ht; split_ifs at ht ⊢ <;> omega⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [tightFourPhase] at ha hb
    have hval :
        (if j < 3 then 4 * (4 * j + a.1)
         else if j < 7 then 4 * (3 * (j - 3) + a.1) + 1
         else if j < 13 then 4 * (2 * (j - 7) + a.1) + 2
         else 4 * (j - 13) + 3) =
        (if j < 3 then 4 * (4 * j + b.1)
         else if j < 7 then 4 * (3 * (j - 3) + b.1) + 1
         else if j < 13 then 4 * (2 * (j - 7) + b.1) + 2
         else 4 * (j - 13) + 3) := congrArg Fin.val hab
    apply Fin.ext
    by_cases h1 : j < 3
    · simp only [h1, ↓reduceIte] at ha hb hval; omega
    · by_cases h2 : j < 7
      · simp only [h1, h2, ↓reduceIte] at ha hb hval; omega
      · by_cases h3 : j < 13
        · simp only [h1, h2, h3, ↓reduceIte] at ha hb hval; omega
        · simp only [h1, h2, h3, ↓reduceIte] at ha hb hval; omega
  have hsub : Finset.univ.image g ⊆ tightFourSet ⟨j, by omega⟩ ∩ tightFourRem j := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    have ht := t.isLt
    dsimp only [tightFourPhase] at ht
    simp only [Finset.mem_inter, tightFourSet, tightFourRem, Finset.mem_filter, Finset.mem_univ,
      true_and, g]
    split_ifs at ht ⊢ <;> omega
  calc tightFourPhase j = (Finset.univ : Finset (Fin (tightFourPhase j))).card :=
        (Fintype.card_fin _).symm
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (tightFourSet ⟨j, by omega⟩ ∩ tightFourRem j).card := Finset.card_le_card hsub

private lemma tightFour_inter_card_le (j : ℕ) (hj : j < 25) (i : Fin 37) :
    (tightFourSet i ∩ tightFourRem j).card ≤ tightFourPhase j ∧
      (i.1 < j → (tightFourSet i ∩ tightFourRem j).card = 0) := by
  have hzero : i.1 < j → (tightFourSet i ∩ tightFourRem j).card = 0 := by
    intro hilt
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_inter, tightFourSet, tightFourRem, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    split_ifs at hx <;> omega
  refine ⟨?_, hzero⟩
  by_cases hilt : i.1 < j
  · rw [hzero hilt]; exact Nat.zero_le _
  · let f : Fin 48 → ℕ := fun x =>
      if i.1 < 3 then x.1 / 4 - 4 * i.1
      else if i.1 < 7 then x.1 / 4 - 3 * (i.1 - 3)
      else if i.1 < 13 then x.1 / 4 - 2 * (i.1 - 7)
      else if i.1 < 25 then 0
      else x.1 % 4 - (4 - tightFourPhase j)
    have hinj : Set.InjOn f
        ((tightFourSet i ∩ tightFourRem j : Finset (Fin 48)) : Set (Fin 48)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_inter, tightFourSet, tightFourRem, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx hy
      dsimp only [f, tightFourPhase] at hxy
      apply Fin.ext
      split_ifs at hx hy hxy <;> omega
    have hsub : (tightFourSet i ∩ tightFourRem j).image f ⊆ Finset.range (tightFourPhase j) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      simp only [Finset.mem_inter, tightFourSet, tightFourRem, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      rw [Finset.mem_range]
      dsimp only [f, tightFourPhase]
      split_ifs at hx ⊢ <;> omega
    calc (tightFourSet i ∩ tightFourRem j).card
        = ((tightFourSet i ∩ tightFourRem j).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (tightFourPhase j)).card := Finset.card_le_card hsub
      _ = tightFourPhase j := Finset.card_range _

private lemma tightFour_bestSet (j : ℕ) (hj : j < 25) :
    bestSet tightFourSet (fun _ => (1 : ℚ)) (List.finRange 37) (tightFourRem j) =
      some ⟨j, by omega⟩ := by
  let J := List.finRange 37
  let R := tightFourRem j
  let target : Fin 37 := ⟨j, by omega⟩
  have ht_ge : tightFourPhase j ≤ (tightFourSet target ∩ R).card := tightFour_target_card j hj
  have hphase_pos : 0 < tightFourPhase j := by dsimp [tightFourPhase]; split_ifs <;> omega
  have htarget_pos : 0 < (tightFourSet target ∩ R).card := lt_of_lt_of_le hphase_pos ht_ge
  let J' := J.filter fun i => decide ((tightFourSet i ∩ R).Nonempty)
  have ht_mem : target ∈ J' := by
    simp only [J', J, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact Finset.card_pos.mp htarget_pos
  rw [bestSet, List.argmin_eq_some_iff]
  refine ⟨ht_mem, ?_, ?_⟩
  · intro i hi
    have hi_pos : 0 < (tightFourSet i ∩ R).card :=
      (of_decide_eq_true (List.mem_filter.mp hi).2).card_pos
    simp only [costPerUncovered, one_div]
    have h1 : (0 : ℚ) < ((tightFourSet i ∩ R).card : ℚ) := by exact_mod_cast hi_pos
    have h2 : (0 : ℚ) < ((tightFourSet target ∩ R).card : ℚ) := by exact_mod_cast htarget_pos
    rw [inv_le_inv₀ h2 h1]
    exact_mod_cast (tightFour_inter_card_le j hj i).1.trans ht_ge
  · intro i hi _
    have hi_ne0 : (tightFourSet i ∩ R).card ≠ 0 :=
      Nat.ne_of_gt (of_decide_eq_true (List.mem_filter.mp hi).2).card_pos
    have hge : target.1 ≤ i.1 := by
      by_contra hlt; push Not at hlt
      exact hi_ne0 ((tightFour_inter_card_le j hj i).2 hlt)
    have hpw : J'.Pairwise (· < ·) := (List.pairwise_lt_finRange 37).filter _
    have hle_fin : target ≤ i := hge
    rcases eq_or_lt_of_le hle_fin with rfl | hlt_fin
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      have hlen_i : J'.idxOf i < J'.length := List.idxOf_lt_length_iff.mpr hi
      have hlen_t : J'.idxOf target < J'.length := List.idxOf_lt_length_iff.mpr ht_mem
      have hrel := List.pairwise_iff_getElem.mp hpw (J'.idxOf i) (J'.idxOf target) hlen_i hlen_t hgt
      rw [List.getElem_idxOf, List.getElem_idxOf] at hrel
      exact lt_asymm hlt_fin hrel

/-- Tight $H_4 = 25/12$ counterexample to the literal `2.083` greedy Set Cover bound: there exists
a 48-element Set Cover instance with all sets of size at most `4` and an optimal cover of size `12`
on which `Cslib.Algorithms.Lean.SetCover.greedy` chooses `25` sets (`25 / 12 > 2.083`). -/
theorem greedy_setCover_four_attains_25_div_12 :
    ∃ (S : Fin 37 → Finset (Fin 48)) (J : List (Fin 37)) (C : Finset (Fin 37)),
      (∀ i, (S i).card ≤ 4) ∧
      C.card = 12 ∧
      (∀ i ∈ C, i ∈ J) ∧
      (∀ x : Fin 48, ∃ i ∈ C, x ∈ S i) ∧
      (greedy S (fun _ => (1 : ℚ)) J Finset.univ).length = 25 ∧
      2083 * C.card < 1000 * (greedy S (fun _ => (1 : ℚ)) J Finset.univ).length := by
  let C : Finset (Fin 37) := Finset.univ.filter fun i : Fin 37 => 25 ≤ i.1
  have hCcard : C.card = 12 := by decide
  have hCcov : ∀ x : Fin 48, ∃ i ∈ C, x ∈ tightFourSet i := by
    intro x
    refine ⟨⟨x.1 / 4 + 25, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    simp only [tightFourSet, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hloop : ∀ m : ℕ, m ≤ 25 →
      (greedyLoop tightFourSet (fun _ => (1 : ℚ)) (List.finRange 37)
        (23 + m) (tightFourRem (25 - m))).length = m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero, tightFourRem_25]
      rw [show (23 : ℕ) = 22 + 1 from rfl, greedyLoop]
      have hnone : bestSet tightFourSet (fun _ => (1 : ℚ)) (List.finRange 37) ∅ = none :=
        bestSet_eq_none_iff.mpr fun _ _ => by simp
      rw [hnone]; rfl
    | succ m ih =>
      intro hm
      have hlt : 25 - (m + 1) < 25 := by omega
      have hstep : 25 - (m + 1) + 1 = 25 - m := by omega
      rw [show 23 + (m + 1) = (23 + m) + 1 from by omega, greedyLoop,
        tightFour_bestSet _ hlt]
      dsimp only
      rw [tightFourRem_sdiff _ hlt, hstep]
      simp [ih (by omega)]
  have hglen : (greedy tightFourSet (fun _ => (1 : ℚ)) (List.finRange 37) Finset.univ).length =
      25 := by
    rw [greedy, Finset.card_univ, Fintype.card_fin]
    simpa [← tightFourRem_zero] using hloop 25 le_rfl
  refine ⟨tightFourSet, List.finRange 37, C, tightFourSet_card_le_four, hCcard,
    fun i _ => List.mem_finRange i, hCcov, hglen, by omega⟩

/-! ### 4. Section 2.3: Polynomial-Time `k`-Level Local Search and PTAS -/

/-- All candidate vertex routes obtained from `X` by removing at most `k` vertices and inserting at
most `k - 1` subdivision vertices. -/
@[expose] def localSearchCandidates (k : ℕ) (segs : SubdivisionInput) (X : Route) : List Route :=
  let V := subdivisionUniqueVertices segs
  (X.listsUpTo k).flatMap fun X' =>
    (V.listsUpTo (k - 1)).map fun Y =>
      ((X.filter fun v => !X'.contains v) ++ Y).eraseDupsBy (fun a b => decide (a = b))

/-- One step of `k`-level local search: pick the first strictly smaller feasible candidate route,
or return `X` unchanged if none exists. -/
@[expose] def localSearchStep (k : ℕ) (segs : SubdivisionInput) (X : Route) : Route :=
  ((localSearchCandidates k segs X).find? fun C =>
    decide (C.length < X.length) && checkVertexStabbingRoute segs C).getD X

/-- Polynomial-time `k`-level local search algorithm for `Stabbing-Subdivision` (Section 2.3). -/
@[expose] def localSearchStabbing (k : ℕ) (segs : SubdivisionInput) : Route :=
  if decide (IsValidSubdivision segs) then
    (localSearchStep k segs)^[(subdivisionUniqueVertices segs).length]
      (subdivisionUniqueVertices segs)
  else
    []

/-- `localSearchCandidates k` is computable in polynomial time for any fixed `k : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_localSearchCandidates (k : ℕ) :
    ComputableInPolyTime
      (fun p : SubdivisionInput × Route => localSearchCandidates k p.1 p.2)
      (encPair encSubdivision encRoute) (encList encRoute) := by
  let E := encPair encSubdivision encRoute
  dsimp only [localSearchCandidates]
  have hXk : ComputableInPolyTime (fun p : SubdivisionInput × Route => p.2.listsUpTo k)
      E (encList encRoute) :=
    (ComputableInPolyTime.snd encSubdivision encRoute).listsUpTo k
  apply ComputableInPolyTime.flatMapWithInput hXk
  let E1 := encPair E encRoute
  have hVk : ComputableInPolyTime
      (fun q : (SubdivisionInput × Route) × Route =>
        (subdivisionUniqueVertices q.1.1).listsUpTo (k - 1))
      E1 (encList encRoute) :=
    (computableInPolyTime_subdivisionUniqueVertices.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).listsUpTo (k - 1)
  apply ComputableInPolyTime.mapWithInput hVk
  let E2 := encPair E1 encRoute
  have hX : ComputableInPolyTime (fun r : ((SubdivisionInput × Route) × Route) × Route => r.1.1.2)
      E2 encRoute :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX' : ComputableInPolyTime (fun r : ((SubdivisionInput × Route) × Route) × Route => r.1.2)
      E2 encRoute :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hY : ComputableInPolyTime (fun r : ((SubdivisionInput × Route) × Route) × Route => r.2)
      E2 encRoute :=
    ComputableInPolyTime.snd _ _
  have hdiff : ComputableInPolyTime
      (fun r : ((SubdivisionInput × Route) × Route) × Route =>
        r.1.1.2.filter fun v => !r.1.2.contains v)
      E2 encRoute := by
    apply ComputableInPolyTime.filterWithInput hX
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.contains
      (hX'.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
  have happ : ComputableInPolyTime
      (fun r : ((SubdivisionInput × Route) × Route) × Route =>
        (r.1.1.2.filter fun v => !r.1.2.contains v) ++ r.2)
      E2 encRoute :=
    (ComputableInPolyTime.listAppend encPoint).comp (hdiff.prod hY)
  apply ComputableInPolyTime.eraseDupsByWithInput happ
  have ha : ComputableInPolyTime
      (fun s : ((((SubdivisionInput × Route) × Route) × Route) × Point) × Point => s.1.2)
      (encPair (encPair E2 encPoint) encPoint) encPoint :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime
      (fun s : ((((SubdivisionInput × Route) × Route) × Route) × Point) × Point => s.2)
      (encPair (encPair E2 encPoint) encPoint) encPoint :=
    ComputableInPolyTime.snd _ _
  exact ha.decide_eq' hb

/-- `localSearchStep k` is computable in polynomial time for any fixed `k : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_localSearchStep (k : ℕ) :
    ComputableInPolyTime
      (fun p : SubdivisionInput × Route => localSearchStep k p.1 p.2)
      (encPair encSubdivision encRoute) encRoute := by
  let E := encPair encSubdivision encRoute
  dsimp only [localSearchStep]
  apply ComputableInPolyTime.optionGetDWithInput _ (ComputableInPolyTime.snd _ _)
  apply ComputableInPolyTime.findWithInput (computableInPolyTime_localSearchCandidates k)
  let E1 := encPair E encRoute
  have hsegs : ComputableInPolyTime (fun q : (SubdivisionInput × Route) × Route => q.1.1)
      E1 encSubdivision :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hX : ComputableInPolyTime (fun q : (SubdivisionInput × Route) × Route => q.1.2)
      E1 encRoute :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hC : ComputableInPolyTime (fun q : (SubdivisionInput × Route) × Route => q.2)
      E1 encRoute :=
    ComputableInPolyTime.snd _ _
  have hlt : ComputableInPolyTime
      (fun q : (SubdivisionInput × Route) × Route => decide (q.2.length < q.1.2.length))
      E1 encBool :=
    ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length_list encPoint).comp hC)
      ((ComputableInPolyTime.length_list encPoint).comp hX)
  have hchk : ComputableInPolyTime
      (fun q : (SubdivisionInput × Route) × Route => checkVertexStabbingRoute q.1.1 q.2)
      E1 encBool :=
    computableInPolyTime_checkVertexStabbingRoute.comp (hsegs.prod hC)
  exact hlt.bool_and' hchk

private lemma localSearchStep_preserves_feasible (k : ℕ) {segs : SubdivisionInput} {X : Route}
    (hX : IsVertexStabbingRoute segs X) :
    IsVertexStabbingRoute segs (localSearchStep k segs X) ∧
      (localSearchStep k segs X = X ∨ (localSearchStep k segs X).length < X.length) := by
  unfold localSearchStep
  rcases hfind : (localSearchCandidates k segs X).find? (fun C =>
      decide (C.length < X.length) && checkVertexStabbingRoute segs C) with _ | C
  · rw [hfind]; exact ⟨hX, Or.inl rfl⟩
  · have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, checkVertexStabbingRoute_eq_true_iff] at hpred
    rw [hfind]; exact ⟨hpred.2, Or.inr hpred.1⟩

private lemma subdivisionUniqueVertices_feasible (segs : SubdivisionInput)
    (hval : IsValidSubdivision segs) :
    IsVertexStabbingRoute segs (subdivisionUniqueVertices segs) := by
  refine ⟨nodup_subdivisionUniqueVertices segs,
    fun v hv => (mem_subdivisionUniqueVertices_iff segs v).mp hv, fun _ f hf => ?_⟩
  by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
  · have hemp : boundedFaces segs = ∅ :=
      boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)
    rw [hemp] at hf; exact False.elim hf
  · push Not at hdeg
    have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
    have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
    rw [boundedFaces_eq_image_comp hval hx hy] at hf
    obtain ⟨C, hCne, rfl⟩ := hf
    obtain ⟨v, hv, hvC⟩ := exists_vertex_in_bounded_comp hval hx hy hCne
    exact ⟨realPoint v, Finset.mem_image_of_mem _
      (List.mem_toFinset.mpr ((mem_subdivisionUniqueVertices_iff segs v).mpr hv)), hvC⟩

private lemma localSearchStep_iterate_feasible (k : ℕ) {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (i : ℕ) :
    IsVertexStabbingRoute segs
      ((localSearchStep k segs)^[i] (subdivisionUniqueVertices segs)) := by
  induction i with
  | zero => exact subdivisionUniqueVertices_feasible segs hval
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (localSearchStep_preserves_feasible k ih).1

/-- `localSearchStabbing k` is computable in polynomial time for any fixed `k : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_localSearchStabbing (k : ℕ) :
    ComputableInPolyTime (localSearchStabbing k) encSubdivision encRoute := by
  unfold localSearchStabbing
  apply ComputableInPolyTime.ite computableInPolyTime_isValidSubdivision
  · have hcount : ComputableInPolyTime (fun segs => (subdivisionUniqueVertices segs).length)
        encSubdivision encUnary :=
      (ComputableInPolyTime.length_list encPoint).comp
        computableInPolyTime_subdivisionUniqueVertices
    let LV : SubdivisionInput → ℕ :=
      fun segs => (encList encPoint (subdivisionVertexList segs)).length
    have hLV : ComputableInPolyTime LV encSubdivision encUnary :=
      (ComputableInPolyTime.encoding_length _).comp computableInPolyTime_subdivisionVertexList
    let B : SubdivisionInput → ℕ := fun segs => LV segs * (2 * LV segs + 1)
    have hB : PolyBounded (fun segs => (encSubdivision segs).length) B :=
      (by fun_prop : ComputableInPolyTime B encSubdivision encUnary).polyBounded
    have hiter : ComputableInPolyTime
        (fun segs => (localSearchStep k segs)^[(subdivisionUniqueVertices segs).length]
          (subdivisionUniqueVertices segs))
        encSubdivision encRoute := by
      apply ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount
        computableInPolyTime_subdivisionUniqueVertices (computableInPolyTime_localSearchStep k) hB
      intro segs i _
      have hinv : ∀ t,
          ((localSearchStep k segs)^[t] (subdivisionUniqueVertices segs)).Nodup ∧
          ∀ v ∈ (localSearchStep k segs)^[t] (subdivisionUniqueVertices segs),
            v ∈ subdivisionVertices segs := by
        intro t
        induction t with
        | zero =>
          exact ⟨nodup_subdivisionUniqueVertices segs,
            fun v hv => (mem_subdivisionUniqueVertices_iff segs v).mp hv⟩
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          set X := (localSearchStep k segs)^[t] (subdivisionUniqueVertices segs)
          dsimp only [localSearchStep]
          rcases hfind : (localSearchCandidates k segs X).find? (fun C =>
              decide (C.length < X.length) && checkVertexStabbingRoute segs C) with _ | C
          · rw [hfind]; exact iht
          · have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, checkVertexStabbingRoute_eq_true_iff] at hpred
            rw [hfind]; exact ⟨hpred.2.1, hpred.2.2.1⟩
      exact route_encLength_bound_of_nodup_sub (hinv i).1 (hinv i).2
    exact hiter
  · exact ComputableInPolyTime.const ([] : Route)

/-- `localSearchStabbing k` always outputs a feasible solution to `stabbingOptProblem`. -/
theorem localSearchStabbing_feasible (k : ℕ) (segs : SubdivisionInput) :
    stabbingOptProblem.Feasible segs (localSearchStabbing k segs) := by
  rw [stabbingOptProblem_feasible]
  by_cases hval : IsValidSubdivision segs
  · simp only [localSearchStabbing, hval, decide_true, ↓reduceIte]
    exact localSearchStep_iterate_feasible k hval _
  · simp only [localSearchStabbing, hval, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨List.nodup_nil, fun _ h => by simp at h, fun hv => absurd hv hval⟩

private lemma iterate_fixed_of_decreasing {f : Route → Route}
    (hf : ∀ X, f X = X ∨ (f X).length < X.length) :
    ∀ (t : ℕ) (X : Route), X.length ≤ t → f (f^[t] X) = f^[t] X := by
  intro t
  induction t with
  | zero =>
    intro X hlen
    rcases hf X with heq | hlt
    · exact heq
    · omega
  | succ t ih =>
    intro X hlen
    rcases hf X with heq | hlt
    · have hfix : ∀ n, f^[n] X = X := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn, heq]
      rw [hfix (t + 1), heq]
    · rw [Function.iterate_succ_apply]
      exact ih (f X) (by omega)

/-- On every valid subdivision, the vertex set returned by `localSearchStabbing k` is a `k`-local
optimum for the range space `(subdivisionVertices segs, faceVertexRange '' boundedFaces segs)`. -/
theorem localSearchStabbing_isKLocalOptimum {k : ℕ} {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) :
    IsKLocalOptimum (subdivisionVertices segs : Set Point)
      (faceVertexRange '' boundedFaces segs) k (localSearchStabbing k segs).toFinset := by
  set X : Route := localSearchStabbing k segs
  have hX_def : X = (localSearchStep k segs)^[(subdivisionUniqueVertices segs).length]
      (subdivisionUniqueVertices segs) := by
    simp [X, localSearchStabbing, hval]
  have hfeas : IsVertexStabbingRoute segs X :=
    (stabbingOptProblem_feasible segs X).mp (localSearchStabbing_feasible k segs)
  have hdec : ∀ R : Route, localSearchStep k segs R = R ∨
      (localSearchStep k segs R).length < R.length := by
    intro R
    unfold localSearchStep
    rcases hfind : (localSearchCandidates k segs R).find? (fun C =>
        decide (C.length < R.length) && checkVertexStabbingRoute segs C) with _ | C
    · rw [hfind]; exact Or.inl rfl
    · have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      rw [hfind]; exact Or.inr hpred.1
  have hfix : localSearchStep k segs X = X := by
    rw [hX_def]
    exact iterate_fixed_of_decreasing hdec _ _ le_rfl
  have hhit_X : IsHittingSet (faceVertexRange '' boundedFaces segs) X.toFinset := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨p, hp_img, hpf⟩ := hfeas.2.2 hval f hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp_img
    exact ⟨v, hv, hpf⟩
  refine ⟨fun v hv => hfeas.2.1 v (List.mem_toFinset.mp hv), hhit_X, ?_⟩
  intro X' Y hX'sub hYV hYlt hX'le hhit'
  let X'l : Route := X'.toList
  let Yl : Route := Y.toList
  have hX'l_mem : X'l ∈ X.listsUpTo k := by
    rw [List.mem_listsUpTo]
    refine ⟨by rw [Finset.length_toList]; exact hX'le, fun v hv => ?_⟩
    exact List.mem_toFinset.mp (hX'sub (Finset.mem_toList.mp hv))
  have hYl_mem : Yl ∈ (subdivisionUniqueVertices segs).listsUpTo (k - 1) := by
    rw [List.mem_listsUpTo]
    refine ⟨by rw [Finset.length_toList]; omega, fun v hv => ?_⟩
    exact (mem_subdivisionUniqueVertices_iff segs v).mpr (hYV v (Finset.mem_toList.mp hv))
  let C : Route :=
    ((X.filter fun v => !X'l.contains v) ++ Yl).eraseDupsBy (fun a b => decide (a = b))
  have hC_mem : C ∈ localSearchCandidates k segs X := by
    unfold localSearchCandidates
    rw [List.mem_flatMap]
    exact ⟨X'l, hX'l_mem, List.mem_map.mpr ⟨Yl, hYl_mem, rfl⟩⟩
  have hC_finset : C.toFinset = (X.toFinset \ X') ∪ Y := by
    ext v
    simp only [C, X'l, Yl, List.mem_toFinset, List.mem_eraseDupsBy_eq, List.mem_append,
      List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      Finset.mem_toList, Finset.mem_union, Finset.mem_sdiff]
  have hC_nd : C.Nodup := List.nodup_eraseDupsBy_eq _
  have hC_len : C.length < X.length := by
    rw [← List.toFinset_card_of_nodup hC_nd, ← List.toFinset_card_of_nodup hfeas.1, hC_finset]
    have hcard_u : ((X.toFinset \ X') ∪ Y).card ≤ (X.toFinset \ X').card + Y.card :=
      Finset.card_union_le _ _
    have hcard_sdiff : (X.toFinset \ X').card = X.toFinset.card - X'.card :=
      Finset.card_sdiff_of_subset hX'sub
    have hcard_le : X'.card ≤ X.toFinset.card := Finset.card_le_card hX'sub
    omega
  have hC_feas : IsVertexStabbingRoute segs C := by
    refine ⟨hC_nd, fun v hv => ?_, fun _ f hf => ?_⟩
    · have hv' : v ∈ (X.toFinset \ X') ∪ Y := by rw [← hC_finset]; exact List.mem_toFinset.mpr hv
      rcases Finset.mem_union.mp hv' with hv1 | hv2
      · exact hfeas.2.1 v (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv1).1)
      · exact hYV v hv2
    · obtain ⟨v, hv, hvf⟩ := hhit' _ ⟨f, hf, rfl⟩
      rw [← hC_finset] at hv
      exact ⟨realPoint v, Finset.mem_image_of_mem _ hv, hvf⟩
  have hC_pred : (decide (C.length < X.length) && checkVertexStabbingRoute segs C) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, checkVertexStabbingRoute_eq_true_iff]
    exact ⟨hC_len, hC_feas⟩
  rcases hfind : (localSearchCandidates k segs X).find? (fun D =>
      decide (D.length < X.length) && checkVertexStabbingRoute segs D) with _ | D
  · have hnone := List.find?_eq_none.mp hfind C hC_mem
    simp [hC_pred] at hnone
  · have hD_lt : D.length < X.length := by
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact hpred.1
    have hstep_eq : localSearchStep k segs X = D := by
      unfold localSearchStep; rw [hfind]; rfl
    rw [hfix] at hstep_eq
    rw [hstep_eq] at hD_lt
    exact Nat.lt_irrefl _ hD_lt

/-- Explicit local-search level achieving approximation factor `1 + 1 / m`. -/
@[expose] def ptasLevel (m : ℕ) : ℕ :=
  max planarLocalSearchThreshold ((1280 * m) ^ 2 + 1)

private lemma localSearchStabbing_approx_nat {m : ℕ} (hm : 0 < m) (segs : SubdivisionInput) :
    stabbingOptProblem.IsApproximate m segs (localSearchStabbing (ptasLevel m) segs) := by
  refine ⟨localSearchStabbing_feasible (ptasLevel m) segs, fun other hother => ?_⟩
  simp only [stabbingOptProblem_goal, stabbingOptProblem_value]
  rw [stabbingOptProblem_feasible] at hother
  by_cases hval : IsValidSubdivision segs
  · set k := ptasLevel m
    have hk_ge : planarLocalSearchThreshold ≤ k := le_max_left _ _
    have hk_m : (1280 * m) ^ 2 < k := Nat.lt_of_succ_le (le_max_right _ _)
    have hloc := localSearchStabbing_isKLocalOptimum (k := k) hval
    have hRhit : IsHittingSet (faceVertexRange '' boundedFaces segs) other.toFinset := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨p, hp_img, hpf⟩ := hother.2.2 hval f hf
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp_img
      exact ⟨v, hv, hpf⟩
    have hreal := kLocalOptimum_card_le_of_subdivision hval hk_ge
      (fun v hv => hother.2.1 v (List.mem_toFinset.mp hv)) hRhit hloc
    have hB_feas : IsVertexStabbingRoute segs (localSearchStabbing k segs) :=
      (stabbingOptProblem_feasible segs _).mp (localSearchStabbing_feasible k segs)
    have hB_eq : (localSearchStabbing k segs).toFinset.card =
        (localSearchStabbing k segs).length :=
      List.toFinset_card_of_nodup hB_feas.1
    have hR_eq : other.toFinset.card = other.length := List.toFinset_card_of_nodup hother.1
    rw [hB_eq, hR_eq] at hreal
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsq : ((1280 * m : ℕ) : ℝ) < Real.sqrt (k : ℝ) := by
      have hk_cast : ((1280 * m : ℕ) : ℝ) ^ 2 < (k : ℝ) := by exact_mod_cast hk_m
      have hsqrt := Real.sqrt_lt_sqrt (by positivity) hk_cast
      rwa [Real.sqrt_sq (by positivity)] at hsqrt
    have hratio : planarLocalSearchConst / Real.sqrt (k : ℝ) ≤ 1 / (m : ℝ) := by
      rw [planarLocalSearchConst_eq]
      have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := lt_of_le_of_lt (by positivity) hsq
      rw [div_le_div_iff₀ hsqrt_pos hm_pos]
      have hmul : (1280 : ℝ) * (m : ℝ) < Real.sqrt (k : ℝ) := by
        simpa [Nat.cast_mul] using hsq
      linarith
    have hbound_real : ((localSearchStabbing k segs).length : ℝ) ≤
        (1 + 1 / (m : ℝ)) * (other.length : ℝ) := by
      have hle : (1 + planarLocalSearchConst / Real.sqrt (k : ℝ)) * (other.length : ℝ) ≤
          (1 + 1 / (m : ℝ)) * (other.length : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact hreal.trans hle
    have hmul_real : (m : ℝ) * ((localSearchStabbing k segs).length : ℝ) ≤
        ((m : ℝ) + 1) * (other.length : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hbound_real hm_pos.le
      have hid : (m : ℝ) * (1 + 1 / (m : ℝ)) = (m : ℝ) + 1 := by field_simp
      rw [← mul_assoc, hid] at h
      exact h
    exact_mod_cast hmul_real
  · simp [localSearchStabbing, hval]

/-- **Section 2.3 (PTAS for `Stabbing-Subdivision`)**: `stabbingOptProblem` admits a polynomial-time
approximation scheme (`NPOptimizationProblem.PTAS`). -/
theorem stabbingSubdivision_ptas : stabbingOptProblem.PTAS := by
  intro m hm
  exact ⟨localSearchStabbing (ptasLevel m),
    computableInPolyTime_localSearchStabbing (ptasLevel m),
    localSearchStabbing_approx_nat hm⟩

/-- Real-plane PTAS for `Stabbing-Subdivision` (Section 2.3): for every `ε > 0`, there is a
polynomial-time algorithm outputting a duplicate-free list of subdivision vertices that stabs all
bounded faces of every valid rectilinear subdivision `segs` and uses at most `(1 + ε) * S.card`
points compared to every real-plane stabbing set `S : Finset (ℝ × ℝ)`. -/
theorem stabbingSubdivision_ptas_real :
    ∀ ε : ℝ, 0 < ε →
      ∃ solve : SubdivisionInput → Route,
        ComputableInPolyTime solve encSubdivision encRoute ∧
        ∀ segs : SubdivisionInput, IsValidSubdivision segs →
          IsStabbingSet (boundedFaces segs) ((solve segs).toFinset.image realPoint) ∧
          ∀ S : Finset (ℝ × ℝ), IsStabbingSet (boundedFaces segs) S →
            ((solve segs).length : ℝ) ≤ (1 + ε) * (S.card : ℝ) := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 0 < m := by
    have hpos : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    have hm_r : (0 : ℝ) < (m : ℝ) := hpos.trans hm
    exact_mod_cast hm_r
  obtain ⟨solve, hpoly, happrox⟩ := stabbingSubdivision_ptas m hm_pos
  refine ⟨solve, hpoly, fun segs hval => ?_⟩
  obtain ⟨hstab, hnat⟩ := stabbingOptProblem_isApproximate_real hval (happrox segs)
  refine ⟨hstab, fun S hS => ?_⟩
  have h1 : (m : ℝ) * ((solve segs).length : ℝ) ≤ ((m : ℝ) + 1) * (S.card : ℝ) := by
    exact_mod_cast hnat S hS
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hdiv : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_r]
    have h := (div_lt_iff₀ hε).mp hm
    linarith
  have h2 : ((solve segs).length : ℝ) ≤ (1 + 1 / (m : ℝ)) * (S.card : ℝ) := by
    rw [show (1 : ℝ) + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by field_simp]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_r]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- **Theorem 2 (Section 2.2, literal `2.083`-factor approximation)**: there is a polynomial-time
algorithm computing a vertex stabbing set of all bounded faces of any valid rectilinear subdivision
with approximation ratio at most `2.083` (`2083 / 1000`, achieved here with ratio `2 ≤ 2.083` via
Section 2.3 local search; the Section 2.2 greedy Set Cover algorithm achieves exact ratio
`H_4 = 25/12 = 2.0833...`, proved in `greedyStabbing_approx_harmonic_four`). -/
theorem thm_stabbing_2083_approx :
    ∃ solve : SubdivisionInput → Route,
      ComputableInPolyTime solve encSubdivision encRoute ∧
      ∀ segs : SubdivisionInput, IsValidSubdivision segs →
        IsStabbingSet (boundedFaces segs) ((solve segs).toFinset.image realPoint) ∧
        ∀ S : Finset (ℝ × ℝ), IsStabbingSet (boundedFaces segs) S →
          1000 * (solve segs).length ≤ 2083 * S.card := by
  obtain ⟨solve, hpoly, happrox⟩ := stabbingSubdivision_ptas 1 Nat.zero_lt_one
  refine ⟨solve, hpoly, fun segs hval => ?_⟩
  obtain ⟨hstab, hnat⟩ := stabbingOptProblem_isApproximate_real hval (happrox segs)
  refine ⟨hstab, fun S hS => ?_⟩
  have h2 := hnat S hS
  omega

end Papers.arxiv_1809_07214

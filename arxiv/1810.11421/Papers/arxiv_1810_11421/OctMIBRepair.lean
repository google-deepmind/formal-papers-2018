module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Blair D. Sullivan, Andrew van
   der Poel, "Mining Maximal Induced Bicliques using Odd Cycle Transversals", arXiv:1810.11421,
   https://arxiv.org/abs/1810.11421. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11421.OctMIBCounterexample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity-Preserving Repair of `OCT-MIB` (`octmibRepaired`)

`OctMIBComplete.lean` proves that literal `OCT-MIB` (`octmib`) enumerates every maximal induced
biclique `(A, B)` of `G` except possibly those contained entirely inside the odd cycle transversal
`O` (`A ⊆ D.O ∧ B ⊆ D.O`), and `OctMIBCounterexample.lean` proves that literal `OCT-MIB` can indeed
omit such an `O`-internal maximal induced biclique across **all** vertex orderings.

This module formalizes the minimal complexity-preserving repair `octmibRepaired`: for each maximal
independent set `S` of `O`, alongside the standard `OCT-MIB` worklist `octRunForMIS`, we run `MCB`
on the bipartite-like crossing subproblem `(S, O \ S)` and filter the output for global maximality
in `G`.

## Main definitions

- `Papers.arxiv_1810_11421.octFilterGlobalMax`: globally filters candidate induced bicliques for
  maximal induced biclique status in `G`, charging `costCheck` ticks per candidate.
- `Papers.arxiv_1810_11421.octInternalPhase`: runs `mcbRun` on `(S, O \ S)` followed by
  `octFilterGlobalMax`.
- `Papers.arxiv_1810_11421.octRunAllInternal`: runs `octInternalPhase` across all maximal
  independent sets `S` of `O`.
- `Papers.arxiv_1810_11421.octmibRepaired`: repaired `OCT-MIB` combining the bipartite phase,
  the literal `OCT-MIB` worklist across all MISs of `O`, and `octRunAllInternal`.

## Main results

- `Papers.arxiv_1810_11421.octmibRepaired_correct`: exact soundness and completeness of
  `octmibRepaired` for **all** maximal induced bicliques of `G` (repairing Theorem
  `thm:octmibcorrect`).
- `Papers.arxiv_1810_11421.octmibRepaired_space_bound`: `peakBlueprints ≤ 2 * mibCount G`
  (`O(M * n)` space, matching Theorem `thm:octmibcomplexity`).
- `Papers.arxiv_1810_11421.octmibRepaired_time_bound`:
  `time ≤ 26 * M * m * n * (n_O + 1)^2 * I_O` with `I_O ≤ 3^(n_O / 3)`
  (`O(M * m * n * n_O^2 * I_O)` time, matching Theorem `thm:octmibcomplexity`).
- `Papers.arxiv_1810_11421.octmibRepaired_finds_counterexample`: `octmibRepaired` recovers
  `s(octCex24A, octCex24B)` on `octCex24Graph` for all orderings.
- `Papers.arxiv_1810_11421.octmibRepaired_nonvacuity_witness`: joint non-vacuity witness on
  `octCex24Graph`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section OctMIBRepairDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Filter a list of induced biclique pairs `(A, B)` to those that are globally maximal in `G`,
charging `costCheck` ticks per candidate. -/
def octFilterGlobalMax (G : SimpleGraph V) [DecidableRel G.Adj] (costCheck : ℕ) :
    List (Finset V × Finset V) → TimeM ℕ (List (Finset V × Finset V))
  | [] => pure []
  | p :: ps => do
    TimeM.tick costCheck
    let rest ← octFilterGlobalMax G costCheck ps
    let ok : Bool :=
      decide ((∀ v : V, v ∉ p.1 → ¬(v ∈ indepFrom G p.1 ∧ v ∈ commonNeigh G p.2)) ∧
        (∀ v : V, v ∉ p.2 → ¬(v ∈ indepFrom G p.2 ∧ v ∈ commonNeigh G p.1)))
    pure (if ok then p :: rest else rest)

/-- For a single maximal independent set `S` of `O` (listed in `xs`), run `MCB` on `(S, O \ S)`
and retain all globally maximal induced bicliques of `G`. -/
def octInternalPhase (G : SimpleGraph V) [DecidableRel G.Adj]
    (costStep costExp costCheck : ℕ) (os xs : List V) : TimeM ℕ (OctMIBResult V) := do
  let ys := os.filter fun u ↦ decide (u ∉ xs.toFinset)
  let mcbRes ← mcbRun G costStep costExp xs ys
  let mibs ← octFilterGlobalMax G costCheck mcbRes.mcbs
  pure ⟨mibs, mcbRes.peakBlueprints, mcbRes.totalExpansions⟩

/-- Run `octInternalPhase` across a list of maximal independent sets of `O`. -/
def octRunAllInternal (G : SimpleGraph V) [DecidableRel G.Adj]
    (costStep costExp costCheck : ℕ) (os : List V) (ordS : Finset V → List V) :
    List (Finset V) → TimeM ℕ (OctMIBResult V)
  | [] => pure ⟨[], 0, 0⟩
  | S :: Ss => do
    let r1 ← octInternalPhase G costStep costExp costCheck os (ordS S)
    let r2 ← octRunAllInternal G costStep costExp costCheck os ordS Ss
    pure ⟨r1.mibs ++ r2.mibs, max r1.peakBlueprints r2.peakBlueprints,
      r1.totalExpansions + r2.totalExpansions⟩

/-- Complexity-preserving repaired `OCT-MIB`: runs the bipartite phase, enumerates all MISs of
`O` once via Tsukiyama's algorithm, runs the literal `OCT-MIB` worklist across all MISs of `O`,
and additionally runs `octInternalPhase` on `(S, O \ S)` for each MIS `S` of `O`. -/
def octmibRepaired (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    (ls rs os : List V) (ordS : Finset V → List V) : TimeM ℕ (OctMIBResult V) := do
  let bip ← octBipartitePhase G D costStep costExp costCheck ls rs
  let misList ← tsukiyamaMIS G costStep os
  let octRes ← octRunAllMIS G D costStep costExp ls rs os ordS misList
  let intRes ← octRunAllInternal G costStep costExp costCheck os ordS misList
  pure ⟨bip.mibs ++ octRes.mibs ++ intRes.mibs,
    max (max bip.peakBlueprints octRes.peakBlueprints) intRes.peakBlueprints,
    bip.totalExpansions + octRes.totalExpansions + intRes.totalExpansions⟩

/-- Output decomposition of `octmibRepaired` in terms of `octmib` and `octRunAllInternal`. -/
theorem octmibRepaired_mibs (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs os : List V) (ordS : Finset V → List V) :
    (octmibRepaired G D costStep costExp costCheck ls rs os ordS).ret.mibs =
      (octmib G D costStep costExp costCheck ls rs os ordS).ret.mibs ++
        (octRunAllInternal G costStep costExp costCheck os ordS
          (tsukiyamaMIS G costStep os).ret).ret.mibs := by
  rw [octmib_ret]
  dsimp [octmibRepaired]

/-- Peak blueprint decomposition of `octmibRepaired` in terms of `octmib` and
`octRunAllInternal`. -/
theorem octmibRepaired_peakBlueprints (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    (ls rs os : List V) (ordS : Finset V → List V) :
    (octmibRepaired G D costStep costExp costCheck ls rs os ordS).ret.peakBlueprints =
      max (octmib G D costStep costExp costCheck ls rs os ordS).ret.peakBlueprints
        (octRunAllInternal G costStep costExp costCheck os ordS
          (tsukiyamaMIS G costStep os).ret).ret.peakBlueprints := by
  rw [octmib_ret]
  dsimp [octmibRepaired]

/-- Time decomposition of `octmibRepaired` in terms of `octmib` and `octRunAllInternal`. -/
theorem octmibRepaired_time (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs os : List V) (ordS : Finset V → List V) :
    (octmibRepaired G D costStep costExp costCheck ls rs os ordS).time =
      (octmib G D costStep costExp costCheck ls rs os ordS).time +
        (octRunAllInternal G costStep costExp costCheck os ordS
          (tsukiyamaMIS G costStep os).ret).time := by
  rw [octmib_time]
  dsimp [octmibRepaired]
  ring

end OctMIBRepairDefs

section OctMIBRepairProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem octFilterGlobalMax_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (costCheck : ℕ) (ps : List (Finset V × Finset V)) :
    (∀ q, q ∈ (octFilterGlobalMax G costCheck ps).ret ↔
      q ∈ ps ∧
        (∀ v : V, v ∉ q.1 → ¬(v ∈ indepFrom G q.1 ∧ v ∈ commonNeigh G q.2)) ∧
        (∀ v : V, v ∉ q.2 → ¬(v ∈ indepFrom G q.2 ∧ v ∈ commonNeigh G q.1))) ∧
    (octFilterGlobalMax G costCheck ps).time = ps.length * costCheck := by
  induction ps with
  | nil => simp [octFilterGlobalMax]
  | cons p ps ih =>
    dsimp [octFilterGlobalMax]
    constructor
    · intro q
      by_cases hok :
          (∀ v : V, v ∉ p.1 → ¬(v ∈ indepFrom G p.1 ∧ v ∈ commonNeigh G p.2)) ∧
          (∀ v : V, v ∉ p.2 → ¬(v ∈ indepFrom G p.2 ∧ v ∈ commonNeigh G p.1))
      · simp only [decide_eq_true hok, ↓reduceIte, List.mem_cons, ih.1 q]
        constructor
        · rintro (rfl | ⟨hq, h1, h2⟩)
          · exact ⟨Or.inl rfl, hok.1, hok.2⟩
          · exact ⟨Or.inr hq, h1, h2⟩
        · rintro ⟨rfl | hq, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, h1, h2⟩
      · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih.1 q]
        constructor
        · rintro ⟨hq, h1, h2⟩
          exact ⟨Or.inr hq, h1, h2⟩
        · rintro ⟨rfl | hq, h1, h2⟩
          · exact absurd ⟨h1, h2⟩ hok
          · exact ⟨hq, h1, h2⟩
    · rw [ih.2]
      ring

private theorem octInternalPhase_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    {os xs : List V} (hos : os.Nodup) (hosEq : os.toFinset = D.O)
    (hxs : xs.Nodup) (hSsub : xs.toFinset ⊆ D.O) (hSind : G.IsIndepSet (xs.toFinset : Set V)) :
    let res := octInternalPhase G costStep costExp costCheck os xs
    (∀ p ∈ res.ret.mibs, IsMaximalInducedBiclique G p.1 p.2) ∧
    (∀ A B : Finset V, IsMaximalInducedBiclique G A B → A ⊆ xs.toFinset → B ⊆ D.O →
      (A, B) ∈ res.ret.mibs) ∧
    res.ret.peakBlueprints ≤ 2 * mibCount G ∧
    res.time ≤ 2 * mibCount G * D.O.card * (D.O.card * (costStep + 1) + costExp) +
      2 * mibCount G * costCheck := by
  dsimp [octInternalPhase]
  set ys := os.filter fun u ↦ decide (u ∉ xs.toFinset)
  have hys_nd : ys.Nodup := hos.filter _
  have hys_fin : ys.toFinset = D.O \ xs.toFinset := by
    ext u
    simp only [ys, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
      ← hosEq]
  have hxs_len : xs.length ≤ D.O.card := by
    rw [← List.toFinset_card_of_nodup hxs]
    exact Finset.card_le_card hSsub
  have hys_len : ys.length ≤ D.O.card := by
    rw [← List.toFinset_card_of_nodup hys_nd, hys_fin]
    exact Finset.card_le_card Finset.sdiff_subset
  have hmcb_mem := mcbRun_mem_iff costStep costExp hxs hys_nd hSind
  have hmcb_len := mcbRun_length costStep costExp hxs hys_nd hSind
  have hmcb_peak := mcbRun_peakBlueprints_le costStep costExp hxs hys_nd hSind
  have hmcb_time := mcbRun_time_le costStep costExp hxs hys_nd hSind
  have hcnt : mcbCount G xs.toFinset ys.toFinset ≤ 2 * mibCount G := by
    rw [hys_fin]
    exact mcbCount_octInternal_le_two_mul_mibCount D hSind
  have hfilt := octFilterGlobalMax_spec G costCheck
    (mcbRun G costStep costExp xs ys).ret.mcbs
  refine ⟨fun p hp ↦ ?_, fun A B hM hAS hBO ↦ ?_, hmcb_peak.trans hcnt, ?_⟩
  · obtain ⟨hpMem, hmax1, hmax2⟩ := (hfilt.1 p).mp hp
    have hMCB := (hmcb_mem p).mp hpMem
    rw [isMaximalInducedBiclique_iff]
    exact ⟨hMCB.crossing.biclique,
      fun v hv hInd hCN ↦ hmax1 v hv ⟨hInd, hCN⟩,
      fun v hv hInd hCN ↦ hmax2 v hv ⟨hInd, hCN⟩⟩
  · obtain ⟨hbic, hMleft, hMright⟩ :=
      (isMaximalInducedBiclique_iff (G := G) (A := A) (B := B)).mp hM
    rw [hfilt.1 (A, B)]
    refine ⟨(hmcb_mem (A, B)).mpr ?_,
      fun v hv ⟨hInd, hCN⟩ ↦ hMleft v hv hInd hCN,
      fun v hv ⟨hInd, hCN⟩ ↦ hMright v hv hInd hCN⟩
    rw [isMaximalCrossingBiclique_iff hSind, hys_fin]
    refine ⟨hbic.left_nonempty, hbic.right_nonempty, ?_, ?_⟩
    · apply Finset.Subset.antisymm
      · exact Finset.subset_inter hAS fun a ha ↦
          mem_commonNeigh.mpr fun b hb ↦ hbic.complete a ha b hb
      · intro a ha
        obtain ⟨haS, haCN⟩ := Finset.mem_inter.mp ha
        by_contra haNotA
        have haInd : a ∈ indepFrom G A := mem_indepFrom.mpr fun x hx hadj ↦
          hSind haS (hAS hx) (G.ne_of_adj hadj) hadj
        exact hMleft a haNotA haInd haCN
    · refine ⟨fun b hb ↦ ?_, hbic.right_indep, fun u hu huNotB ↦ ?_⟩
      · obtain ⟨a₀, ha₀⟩ := hbic.left_nonempty
        have hbNotS : b ∉ xs.toFinset := fun hbS ↦ by
          have hadj := hbic.complete a₀ ha₀ b hb
          exact hSind (hAS ha₀) hbS (G.ne_of_adj hadj) hadj
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hBO hb, hbNotS⟩,
          mem_commonNeigh.mpr fun a ha ↦ (hbic.complete a ha b hb).symm⟩
      · by_contra hno
        push Not at hno
        have huInd : u ∈ indepFrom G B := mem_indepFrom.mpr hno
        exact hMright u huNotB huInd (Finset.mem_inter.mp hu).2
  · rw [hfilt.2, hmcb_len]
    have h1 : (mcbRun G costStep costExp xs ys).time ≤
        2 * mibCount G * D.O.card * (D.O.card * (costStep + 1) + costExp) :=
      hmcb_time.trans
        (Nat.mul_le_mul (Nat.mul_le_mul hcnt hxs_len)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hys_len) costExp))
    have h2 : mcbCount G xs.toFinset ys.toFinset * costCheck ≤ 2 * mibCount G * costCheck :=
      Nat.mul_le_mul_right costCheck hcnt
    omega

private theorem octRunAllInternal_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    {os : List V} (hos : os.Nodup) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∀ misList : List (Finset V), (∀ S ∈ misList, IsMaximalIndepIn G D.O S) →
      let res := octRunAllInternal G costStep costExp costCheck os ordS misList
      (∀ p ∈ res.ret.mibs, IsMaximalInducedBiclique G p.1 p.2) ∧
      (∀ S ∈ misList, ∀ A B : Finset V, IsMaximalInducedBiclique G A B →
        A ⊆ S → B ⊆ D.O → (A, B) ∈ res.ret.mibs) ∧
      res.ret.peakBlueprints ≤ 2 * mibCount G ∧
      res.time ≤ misList.length *
        (2 * mibCount G * D.O.card * (D.O.card * (costStep + 1) + costExp) +
          2 * mibCount G * costCheck) := by
  intro misList
  induction misList with
  | nil => intro _; simp [octRunAllInternal]
  | cons S Ss ih =>
    intro hmis
    have hSmis := hmis S List.mem_cons_self
    obtain ⟨hSnd, hSfin⟩ := hord S hSmis
    have hSsub : (ordS S).toFinset ⊆ D.O := by rw [hSfin]; exact hSmis.subset
    have hSind : G.IsIndepSet ((ordS S).toFinset : Set V) := by rw [hSfin]; exact hSmis.isIndep
    have hr1 := octInternalPhase_spec D costStep costExp costCheck hos hosEq hSnd hSsub hSind
    have hr2 := ih fun S' hS' ↦ hmis S' (List.mem_cons_of_mem S hS')
    dsimp [octRunAllInternal]
    refine ⟨fun p hp ↦ (List.mem_append.mp hp).elim (hr1.1 p) (hr2.1 p),
      fun S' hS' A B hM hAS' hBO ↦ ?_, max_le hr1.2.2.1 hr2.2.2.1, ?_⟩
    · rcases List.mem_cons.mp hS' with rfl | hS'r
      · exact List.mem_append_left _ (hr1.2.1 A B hM (by rw [hSfin]; exact hAS') hBO)
      · exact List.mem_append_right _ (hr2.2.1 S' hS'r A B hM hAS' hBO)
    · rw [Nat.add_mul, one_mul, add_comm]
      exact Nat.add_le_add hr2.2.2.2 hr1.2.2.2

/-! ### Headline theorems for `octmibRepaired` -/

/-- Soundness of `octmibRepaired`: every biclique emitted by `octmibRepaired` is a genuine
maximal induced biclique of `G`. -/
theorem octmibRepaired_sound {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∀ p ∈ (octmibRepaired G D costStep costExp costCheck ls rs os ordS).ret.mibs,
      IsMaximalInducedBiclique G p.1 p.2 := by
  have hsound := octmib_sound D costStep costExp costCheck hls hrs hos hlsEq hrsEq hosEq ordS hord
  have hmis_mem := tsukiyamaMIS_mem_iff G costStep hos
  have hint := octRunAllInternal_spec D costStep costExp costCheck hos hosEq ordS hord
    (tsukiyamaMIS G costStep os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [octmibRepaired_mibs]
  intro p hp
  exact (List.mem_append.mp hp).elim (hsound p) (hint.1 p)

/-- Completeness of `octmibRepaired`: every maximal induced biclique `(A, B)` of `G` is
enumerated by `octmibRepaired` (up to side orientation `s(A, B)`). -/
theorem octmibRepaired_complete {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S)
    {A B : Finset V} (hM : IsMaximalInducedBiclique G A B) :
    ∃ p ∈ (octmibRepaired G D costStep costExp costCheck ls rs os ordS).ret.mibs,
      s(p.1, p.2) = s(A, B) := by
  rw [octmibRepaired_mibs]
  by_cases hboth : A ⊆ D.O ∧ B ⊆ D.O
  · obtain ⟨hAO, hBO⟩ := hboth
    obtain ⟨S, hAS, hSmis⟩ := exists_isMaximalIndepIn_superset G hAO hM.biclique.left_indep
    have hmis_mem := tsukiyamaMIS_mem_iff G costStep hos
    have hSmem : S ∈ (tsukiyamaMIS G costStep os).ret := (hmis_mem S).mpr (hosEq ▸ hSmis)
    have hint := octRunAllInternal_spec D costStep costExp costCheck hos hosEq ordS hord
      (tsukiyamaMIS G costStep os).ret (fun S' hS' ↦ hosEq ▸ (hmis_mem S').mp hS')
    exact ⟨(A, B), List.mem_append_right _ (hint.2.1 S hSmem A B hM hAS hBO), rfl⟩
  · obtain ⟨p, hp, hsym⟩ := octmib_complete_of_not_both_subset_oct D costStep costExp costCheck
      hls hrs hos hlsEq hrsEq hosEq ordS hord hM hboth
    exact ⟨p, List.mem_append_left _ hp, hsym⟩

/-- **Repaired Theorem `thm:octmibcorrect`**: `octmibRepaired` enumerates `s(A, B)` if and only
if `(A, B)` is a maximal induced biclique of `G`. -/
theorem octmibRepaired_correct {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S)
    (A B : Finset V) :
    (∃ p ∈ (octmibRepaired G D costStep costExp costCheck ls rs os ordS).ret.mibs,
      s(p.1, p.2) = s(A, B)) ↔ IsMaximalInducedBiclique G A B := by
  constructor
  · rintro ⟨p, hp, hsym⟩
    have hMp := octmibRepaired_sound D costStep costExp costCheck hls hrs hos
      hlsEq hrsEq hosEq ordS hord p hp
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hMp
    · exact hMp.symm
  · exact octmibRepaired_complete D costStep costExp costCheck hls hrs hos
      hlsEq hrsEq hosEq ordS hord

/-- **Space complexity of `octmibRepaired`** (matching Theorem `thm:octmibcomplexity`):
`peakBlueprints ≤ 2 * mibCount G` (`O(M * n)` space). -/
theorem octmibRepaired_space_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    (octmibRepaired G D costStep costExp costCheck ls rs os ordS).ret.peakBlueprints ≤
      2 * mibCount G := by
  have hspace := octmib_space_bound D costStep costExp costCheck hls hrs hos
    hlsEq hrsEq hosEq ordS hord
  have hmis_mem := tsukiyamaMIS_mem_iff G costStep hos
  have hint := octRunAllInternal_spec D costStep costExp costCheck hos hosEq ordS hord
    (tsukiyamaMIS G costStep os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [octmibRepaired_peakBlueprints]
  exact max_le hspace hint.2.2.1

/-- **Time complexity of `octmibRepaired`** (matching Theorem `thm:octmibcomplexity`):
on any graph `G` without isolated vertices, setting Tsukiyama step, blueprint expansion, and
maximality check costs to `m = |E|`, `octmibRepaired` runs in
`≤ 26 * M * m * n * (n_O + 1)^2 * I_O` time (hence `O(M * m * n * n_O^2 * I_O)`), where
`I_O = (maximalIndepFinsetsIn G D.O).card ≤ 3^(n_O / 3)`. -/
theorem octmibRepaired_time_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (hnoIso : HasNoIsolates G)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    let m := G.edgeFinset.card
    let n := Fintype.card V
    let nO := D.O.card
    let M := mibCount G
    let IO := (maximalIndepFinsetsIn G D.O).card
    (octmibRepaired G D m m m ls rs os ordS).time ≤ 26 * M * m * n * (nO + 1) ^ 2 * IO ∧
    (IO : ℝ) ≤ (3 : ℝ) ^ ((nO : ℝ) / 3) := by
  have hoct := octmib_time_bound D hnoIso hls hrs hos hlsEq hrsEq hosEq ordS hord
  refine ⟨?_, hoct.2⟩
  set m := G.edgeFinset.card
  set n := Fintype.card V
  set nO := D.O.card
  set M := mibCount G
  set IO := (maximalIndepFinsetsIn G D.O).card
  have hmis_mem := tsukiyamaMIS_mem_iff G m hos
  have hmis_len := tsukiyamaMIS_length G m hos
  rw [hosEq] at hmis_len
  have hint := octRunAllInternal_spec D m m m hos hosEq ordS hord
    (tsukiyamaMIS G m os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [hmis_len] at hint
  rw [octmibRepaired_time]
  by_cases hn0 : n = 0
  · have hM0 : M = 0 := by
      have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      rw [show M = mibCount G from rfl, mibCount_eq_card, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ A B => exact hEmpty.false (mem_mibSet.mp he).biclique.left_nonempty.choose
    have hi0 : (octRunAllInternal G m m m os ordS (tsukiyamaMIS G m os).ret).time = 0 := by
      have := hint.2.2.2
      rw [show mibCount G = 0 from hM0] at this
      simp at this
      omega
    have ho0 : (octmib G D m m m ls rs os ordS).time = 0 := by
      have := hoct.1
      rw [show M = 0 from hM0] at this
      simp at this
      omega
    rw [ho0, hi0]
    simp
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_le_2m : n ≤ 2 * m := card_le_two_mul_edgeFinset_of_hasNoIsolates hnoIso
    have hm_pos : 1 ≤ m := by omega
    have hm1 : m + 1 ≤ 2 * m := by omega
    have hperMIS : 2 * M * nO * (nO * (m + 1) + m) + 2 * M * m ≤
        4 * M * m * n * (nO + 1) ^ 2 := by
      have h1 : 2 * M * nO * (nO * (m + 1) + m) ≤ (4 * nO ^ 2 + 2 * nO) * (M * m) :=
        calc 2 * M * nO * (nO * (m + 1) + m)
            ≤ 2 * M * nO * (nO * (2 * m) + m) :=
              Nat.mul_le_mul_left (2 * M * nO)
                (Nat.add_le_add_right (Nat.mul_le_mul_left nO hm1) m)
          _ = (4 * nO ^ 2 + 2 * nO) * (M * m) := by ring
      have h2 : (4 * nO ^ 2 + 2 * nO) * (M * m) + 2 * M * m =
          (4 * nO ^ 2 + 2 * nO + 2) * (M * m) := by ring
      have hpoly : 4 * nO ^ 2 + 2 * nO + 2 ≤ 4 * (nO + 1) ^ 2 := by nlinarith
      have h3 : (4 * nO ^ 2 + 2 * nO + 2) * (M * m) ≤ (4 * (nO + 1) ^ 2) * (M * m) :=
        Nat.mul_le_mul_right (M * m) hpoly
      have h4 : (4 * (nO + 1) ^ 2) * (M * m) ≤ (4 * (nO + 1) ^ 2) * (M * m * n) :=
        calc (4 * (nO + 1) ^ 2) * (M * m)
            = (4 * (nO + 1) ^ 2) * (M * m) * 1 := by ring
          _ ≤ (4 * (nO + 1) ^ 2) * (M * m) * n := Nat.mul_le_mul_left _ hn_pos
          _ = (4 * (nO + 1) ^ 2) * (M * m * n) := by ring
      have h5 : (4 * (nO + 1) ^ 2) * (M * m * n) = 4 * M * m * n * (nO + 1) ^ 2 := by ring
      linarith
    have hint_le : (octRunAllInternal G m m m os ordS (tsukiyamaMIS G m os).ret).time ≤
        4 * M * m * n * (nO + 1) ^ 2 * IO := by
      have htot := Nat.mul_le_mul_left IO hperMIS
      have hcomm : IO * (4 * M * m * n * (nO + 1) ^ 2) = 4 * M * m * n * (nO + 1) ^ 2 * IO := by
        ring
      exact hint.2.2.2.trans (hcomm ▸ htot)
    have hoct1 : (octmib G D m m m ls rs os ordS).time ≤ 22 * M * m * n * (nO + 1) ^ 2 * IO :=
      hoct.1
    linarith

/-- On the 24-vertex counterexample `octCex24Graph`, `octmibRepaired` recovers the maximal
induced biclique `s(octCex24A, octCex24B)` that literal `octmib` omits, for every valid ordering
`ordS` and list representation `ls, rs, os`. -/
theorem octmibRepaired_finds_counterexample (costStep costExp costCheck : ℕ)
    {ls rs os : List (Fin 24)} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = octCex24Decomp.L)
    (hrsEq : rs.toFinset = octCex24Decomp.R)
    (hosEq : os.toFinset = octCex24Decomp.O)
    (ordS : Finset (Fin 24) → List (Fin 24))
    (hord : ∀ S, IsMaximalIndepIn octCex24Graph octCex24Decomp.O S →
      (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∃ p ∈ (octmibRepaired octCex24Graph octCex24Decomp
        costStep costExp costCheck ls rs os ordS).ret.mibs,
      s(p.1, p.2) = s(octCex24A, octCex24B) :=
  octmibRepaired_complete octCex24Decomp costStep costExp costCheck hls hrs hos
    hlsEq hrsEq hosEq ordS hord octCex24_target_isMIB

/-- Joint non-vacuity witness for `octmib_not_complete_all_orders`, `octmibRepaired_correct`,
`octmibRepaired_space_bound`, and `octmibRepaired_time_bound` on the connected, non-bipartite,
isolate-free 24-vertex graph `octCex24Graph`: literal `octmib` omits `s(octCex24A, octCex24B)`
while `octmibRepaired` enumerates it. -/
theorem octmibRepaired_nonvacuity_witness :
    ∃ (ls rs os : List (Fin 24)) (ordS : Finset (Fin 24) → List (Fin 24)),
      HasNoIsolates octCex24Graph ∧
      octCex24Graph.Connected ∧
      (¬ ∃ (c : Fin 24 → Bool), ∀ u v, octCex24Graph.Adj u v → c u ≠ c v) ∧
      ls.Nodup ∧ rs.Nodup ∧ os.Nodup ∧
      ls.toFinset = octCex24Decomp.L ∧
      rs.toFinset = octCex24Decomp.R ∧
      os.toFinset = octCex24Decomp.O ∧
      (∀ S, IsMaximalIndepIn octCex24Graph octCex24Decomp.O S →
        (ordS S).Nodup ∧ (ordS S).toFinset = S) ∧
      (∀ p ∈ (octmib octCex24Graph octCex24Decomp
          octCex24Graph.edgeFinset.card octCex24Graph.edgeFinset.card
          octCex24Graph.edgeFinset.card ls rs os ordS).ret.mibs,
        s(p.1, p.2) ≠ s(octCex24A, octCex24B)) ∧
      (∃ p ∈ (octmibRepaired octCex24Graph octCex24Decomp
          octCex24Graph.edgeFinset.card octCex24Graph.edgeFinset.card
          octCex24Graph.edgeFinset.card ls rs os ordS).ret.mibs,
        s(p.1, p.2) = s(octCex24A, octCex24B)) := by
  let ls : List (Fin 24) := octCex24Decomp.L.toList
  let rs : List (Fin 24) := octCex24Decomp.R.toList
  let os : List (Fin 24) := octCex24Decomp.O.toList
  let ordS : Finset (Fin 24) → List (Fin 24) := fun S ↦ (Finset.univ.toList).filter (· ∈ S)
  have hls : ls.Nodup := Finset.nodup_toList _
  have hrs : rs.Nodup := Finset.nodup_toList _
  have hos : os.Nodup := Finset.nodup_toList _
  have hlsEq : ls.toFinset = octCex24Decomp.L := by ext x; simp [ls]
  have hrsEq : rs.toFinset = octCex24Decomp.R := by ext x; simp [rs]
  have hosEq : os.toFinset = octCex24Decomp.O := by ext x; simp [os]
  have hord : ∀ S, IsMaximalIndepIn octCex24Graph octCex24Decomp.O S →
      (ordS S).Nodup ∧ (ordS S).toFinset = S := fun S _ ↦
    ⟨(Finset.nodup_toList Finset.univ).filter _, by ext x; simp [ordS]⟩
  exact ⟨ls, rs, os, ordS, octCex24Graph_hasNoIsolates, octCex24Graph_connected,
    octCex24Graph_not_bipartite, hls, hrs, hos, hlsEq, hrsEq, hosEq, hord,
    octmib_not_complete_all_orders _ _ _ hls hrs hos hlsEq hrsEq hosEq ordS hord,
    octmibRepaired_finds_counterexample _ _ _ hls hrs hos hlsEq hrsEq hosEq ordS hord⟩

end OctMIBRepairProofs

end Papers.arxiv_1810_11421

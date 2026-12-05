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

public import Papers.arxiv_1810_11421.MCBDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Crossing Biclique Enumeration (`MCB`): Correctness and Complexity

This module proves Theorems `thm:mcb-correctness` and `thm:mcb-complexity`
(Appendix C, `app:mcb`, `main.tex:1008-1051`) of Kloster, Sullivan, and van der Poel
(`arXiv:1810.11421`) for the `mcbRun` algorithm defined in `Papers.arxiv_1810_11421.MCBDefs`.

## Main results

- `Papers.arxiv_1810_11421.card_mis_neighbor_le_mcbCount`: each neighborhood `Y ∩ N(v)` for
  `v ∈ X` has at most `mcbCount G X Y` maximal independent sets.
- `Papers.arxiv_1810_11421.mcbRun_mem_iff`: soundness and completeness (`thm:mcb-correctness`) —
  `(A, B)` is emitted iff `IsMaximalCrossingBiclique G X Y A B`.
- `Papers.arxiv_1810_11421.mcbRun_nodup`, `Papers.arxiv_1810_11421.mcbRun_length`: zero
  duplicates and exact output count `mcbCount G X Y`.
- `Papers.arxiv_1810_11421.mcbRun_peakBlueprints_le`: at every point in execution, at most
  `mcbCount G X Y` blueprints are stored across all bags (`O(M * n)` space, `thm:mcb-complexity`).
- `Papers.arxiv_1810_11421.mcbRun_totalExpansions_le`: at most `mcbCount G X Y * |X|` blueprint
  expansions occur across the entire run.
- `Papers.arxiv_1810_11421.mcbRun_time_le`: general `O(M * |X| * |Y| * m)` runtime bound
  (`thm:mcb-complexity`).
- `Papers.arxiv_1810_11421.mcbRun_time_le_indepPrefix`: refined runtime bound when `ys` begins
  with an independent prefix of length `p`, powering the `O(M * m * n * n_O)` analysis of
  `OCT-MIB`'s bipartite phase and initialization rounds 2 and 3.
- `Papers.arxiv_1810_11421.mcb_nonvacuity_witness`: non-degenerate joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section MCBProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Prefix-antichain preservation, worklist correctness, peak blueprints, and expansions -/

private theorem prefixAntichain_push_children {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (hxs : xs.Nodup) (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {Y : Finset V} {H : MCBBag V} {Trest : List (MCBBag V)} (hH : ValidMCBBag G xs Y H)
    (hanti : PrefixAntichain (H :: Trest)) (costExp : ℕ) :
    PrefixAntichain ((mcbExpandBagAux G costExp H.sI H.bps H.sW 0 H.sP).ret.1 ++ Trest) := by
  have hbag := mcbExpandBagAux_spec costExp hxs hXind hH 0 (Nat.zero_le _)
  simp only [List.drop_zero, List.take_zero, List.toFinset_nil, Finset.union_empty] at hbag
  have hanti_split := prefixAntichain_cons.mp hanti
  rw [prefixAntichain_append]
  refine ⟨hbag.2.1, hanti_split.2, fun C hC K hK ↦ ?_⟩
  obtain ⟨_, j, hj, _, hCsI, _⟩ := hbag.1 C hC
  have hHK := hanti_split.1 K hK
  rw [hCsI]
  constructor
  · intro hp
    exact hHK.1 ((List.prefix_append H.sI [H.sW[j]'hj]).trans hp)
  · intro hp
    rcases prefix_append_singleton_iff.mp hp with h1 | h2
    · exact hHK.2 h1
    · exact hHK.1 (h2 ▸ List.prefix_append H.sI [H.sW[j]'hj])

/-- Remaining expansion budget potential: pairs `((A, B), w) ∈ mcbFinset ×ˢ X` still covered by
some bag in `T` (meaning `H.sI <+: xs.filter (· ∈ A)` and `w ∈ H.sW`). -/
private def mcbBudget (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V) (Y : Finset V)
    (T : List (MCBBag V)) : Finset ((Finset V × Finset V) × V) :=
  (mcbFinset G xs.toFinset Y ×ˢ xs.toFinset).filter fun q ↦
    ∃ H ∈ T, H.sI <+: xs.filter (fun u ↦ decide (u ∈ q.1.1)) ∧ q.2 ∈ H.sW

/-- Strict coverage predicate: `A` is strictly covered by `T` iff some `H ∈ T` has `H.sI` a
strict prefix of `xs.filter (· ∈ A)`. -/
private def StrictlyCoveredBy (xs : List V) (T : List (MCBBag V)) (A : Finset V) : Prop :=
  ∃ H ∈ T, H.sI <+: xs.filter (fun u ↦ decide (u ∈ A)) ∧
    H.sI ≠ xs.filter (fun u ↦ decide (u ∈ A))

/-- Total blueprints stored in a valid prefix-antichain worklist `T` is at most `mcbCount G X Y`. -/
private theorem sum_bps_le_mcbCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (hxs : xs.Nodup) (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {Y : Finset V}
    {T : List (MCBBag V)} (hvalid : ∀ H ∈ T, ValidMCBBag G xs Y H) (hanti : PrefixAntichain T) :
    (T.map fun b ↦ b.bps.length).sum ≤ mcbCount G xs.toFinset Y := by
  let allPairs : List (MCBBag V × MCBBlueprint V) := T.flatMap fun H ↦ H.bps.map (H, ·)
  have hlen : allPairs.length = (T.map fun b ↦ b.bps.length).sum := by
    have haux : ∀ L : List (MCBBag V),
        (L.flatMap fun H ↦ H.bps.map (H, ·)).length = (L.map fun b ↦ b.bps.length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons H Ts ih => simp [ih]
    exact haux T
  let f : MCBBag V × MCBBlueprint V → Finset V × Finset V :=
    fun q ↦ (xs.toFinset ∩ commonNeigh G q.2.ccI, q.2.ccI)
  have hmap_nodup : (allPairs.map f).Nodup := by
    have haux : ∀ L : List (MCBBag V), (∀ H ∈ L, ValidMCBBag G xs Y H) → PrefixAntichain L →
        ((L.flatMap fun H ↦ H.bps.map (H, ·)).map f).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons H Ts ih =>
        intro hV hA
        have hVH := hV H List.mem_cons_self
        have hAs := List.pairwise_cons.mp hA
        simp only [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, ih (fun K hK ↦ hV K (List.mem_cons_of_mem H hK)) hAs.2, ?_⟩
        · have hnd := hVH.bps_nodup
          rw [List.map_map]
          have hinj :
              Function.Injective (fun B : Finset V ↦ (xs.toFinset ∩ commonNeigh G B, B)) :=
            fun _ _ h ↦ congrArg Prod.snd h
          have heq : (List.map (f ∘ fun x ↦ (H, x)) H.bps) =
              (H.bps.map (·.ccI)).map (fun B ↦ (xs.toFinset ∩ commonNeigh G B, B)) := by
            rw [List.map_map]; rfl
          rw [heq]
          exact hnd.map hinj
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx hy
          obtain ⟨⟨H₁, P₁⟩, h1, hf1⟩ := hx
          obtain ⟨⟨H₂, P₂⟩, h2, hf2⟩ := hy
          obtain ⟨P₁', hP₁', heq1⟩ := List.mem_map.mp h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
          obtain ⟨K, hK, h2'⟩ := List.mem_flatMap.mp h2
          obtain ⟨P₂', hP₂', heq2⟩ := List.mem_map.mp h2'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
          have hVK := hV K (List.mem_cons_of_mem H hK)
          have hccEq : P₁'.ccI = P₂'.ccI := congrArg Prod.snd (hf1.trans hf2.symm)
          have hcan1 := validMCBBag_bp_canonical hxs hXind hVH hP₁'
          have hcan2 := validMCBBag_bp_canonical hxs hXind hVK hP₂'
          rw [hccEq] at hcan1
          rcases prefix_or_prefix_of_prefix_same hcan1.2.2.1 hcan2.2.2.1 with h12 | h21
          · exact (hAs.1 K hK).1 h12
          · exact (hAs.1 K hK).2 h21
    exact haux T hvalid hanti
  have hsub : (allPairs.map f).toFinset ⊆ mcbFinset G xs.toFinset Y := by
    intro q hq
    obtain ⟨⟨H, P⟩, hHP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨H', hH', hmem'⟩ := List.mem_flatMap.mp hHP
    obtain ⟨P', hP', heq⟩ := List.mem_map.mp hmem'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (mem_mcbFinset hXind).mpr (validMCBBag_bp_canonical hxs hXind (hvalid H' hH') hP').1
  rw [← hlen, ← List.length_map f, ← List.toFinset_card_of_nodup hmap_nodup, mcbCount_eq_card]
  exact Finset.card_le_card hsub

/-- Helper relating `mcbBagIdx xs K` to `mcbBagIdx xs H + 1 + j` when `K.sI = H.sI ++ [H.sW[j]]`. -/
private lemma mcbBagIdx_child_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (hxs : xs.Nodup) {Y : Finset V} {H K : MCBBag V}
    (hVH : ValidMCBBag G xs Y H) (hVK : ValidMCBBag G xs Y K)
    {j : ℕ} (hj : j < H.sW.length) (hKsI : K.sI = H.sI ++ [H.sW[j]'hj]) :
    mcbBagIdx xs K = mcbBagIdx xs H + 1 + j := by
  have hidxj : mcbBagIdx xs H + 1 + j < xs.length := by
    rw [hVH.sW_eq, List.length_drop] at hj; omega
  have hw_eq : H.sW[j]'hj = xs[mcbBagIdx xs H + 1 + j]'hidxj := by
    simp only [hVH.sW_eq, List.getElem_drop]
  have hm : xs[mcbBagIdx xs K]'hVK.idx_lt ∈ H.sI ++ [H.sW[j]'hj] :=
    hKsI ▸ hVK.last_mem hVK.idx_lt
  rcases List.mem_append.mp hm with h1 | h2
  · exfalso
    have hsub := hVH.sI_sub (List.mem_toFinset.mpr h1)
    have hlt : mcbBagIdx xs K < mcbBagIdx xs H + 1 := by
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hsub)
      have htlt : t < mcbBagIdx xs H + 1 := by rw [List.length_take] at ht; omega
      have hget : (xs.take (mcbBagIdx xs H + 1))[t] = xs[t]'(by omega) := List.getElem_take
      rw [hget] at heq
      have := (List.Nodup.getElem_inj_iff hxs).mp heq
      omega
    have hw_in : H.sW[j]'hj ∈ (xs.take (mcbBagIdx xs K + 1)).toFinset :=
      hVK.sI_sub (List.mem_toFinset.mpr (hKsI ▸ List.mem_append_right _ List.mem_cons_self))
    rw [hw_eq] at hw_in
    obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw_in)
    have htlt : t < mcbBagIdx xs K + 1 := by rw [List.length_take] at ht; omega
    have hget : (xs.take (mcbBagIdx xs K + 1))[t] = xs[t]'(by omega) := List.getElem_take
    rw [hget] at heq
    have := (List.Nodup.getElem_inj_iff hxs).mp heq
    omega
  · have hlast := List.mem_singleton.mp h2
    rw [hw_eq] at hlast
    exact (List.Nodup.getElem_inj_iff hxs).mp hlast

/-- Master worklist theorem for `mcbWorklist`: proves exact output membership, duplicate-freedom,
peak blueprints `≤ mcbCount`, and total expansions `≤ #(mcbBudget T)`. -/
private theorem mcbWorklist_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {xs : List V} (hxs : xs.Nodup) (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {Y : Finset V} :
    ∀ (W : ℕ) (T : List (MCBBag V)), (T.map fun b ↦ 2 ^ b.sW.length).sum ≤ W →
      (∀ H ∈ T, ValidMCBBag G xs Y H) →
      PrefixAntichain T →
      let res := (mcbWorklist G costExp T).ret
      (∀ p, p ∈ res.mcbs ↔
        IsMaximalCrossingBiclique G xs.toFinset Y p.1 p.2 ∧ StrictlyCoveredBy xs T p.1) ∧
      res.mcbs.Nodup ∧
      res.peakBlueprints ≤ mcbCount G xs.toFinset Y ∧
      res.totalExpansions ≤ (mcbBudget G xs Y T).card := by
  intro W
  induction W with
  | zero =>
    intro T hW _ _
    cases T with
    | nil =>
      rw [mcbWorklist_nil]
      simp [StrictlyCoveredBy]
    | cons H Trest =>
      exfalso
      simp only [List.map_cons, List.sum_cons] at hW
      have hpos : 0 < 2 ^ H.sW.length := Nat.pos_of_ne_zero (by positivity)
      omega
  | succ W ih =>
    intro T hW hvalid hanti
    cases T with
    | nil =>
      rw [mcbWorklist_nil]
      simp [StrictlyCoveredBy]
    | cons H Trest =>
      have hVH := hvalid H List.mem_cons_self
      have hVTrest : ∀ K ∈ Trest, ValidMCBBag G xs Y K := fun K hK ↦
        hvalid K (List.mem_cons_of_mem H hK)
      have hpartH := validMCBBag_partition hxs hVH
      have hbag := mcbExpandBagAux_spec costExp hxs hXind hVH 0 (Nat.zero_le _)
      simp only [List.drop_zero, List.take_zero, List.toFinset_nil, Finset.union_empty] at hbag
      set expRes := (mcbExpandBagAux G costExp H.sI H.bps H.sW 0 H.sP).ret
      set T' := expRes.1 ++ Trest
      have hW' : (T'.map fun b ↦ 2 ^ b.sW.length).sum ≤ W := by
        have hlt : (expRes.1.map fun b ↦ 2 ^ b.sW.length).sum < 2 ^ H.sW.length :=
          mcbExpandBagAux_weight_lt G costExp H.sI H.bps H.sW 0 H.sP
        simp only [T', List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons] at hW
        omega
      have hVT' : ∀ K ∈ T', ValidMCBBag G xs Y K := by
        intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact (hbag.1 K h1).1
        · exact hVTrest K h2
      have hanti' : PrefixAntichain T' :=
        prefixAntichain_push_children hxs hXind hVH hanti costExp
      have hrec := ih T' hW' hVT' hanti'
      have hstep : (mcbWorklist G costExp (H :: Trest)).ret =
          ⟨expRes.2.1 ++ (mcbWorklist G costExp T').ret.mcbs,
           max (((H :: Trest).map fun b ↦ b.bps.length).sum)
             (mcbWorklist G costExp T').ret.peakBlueprints,
           expRes.2.2 + (mcbWorklist G costExp T').ret.totalExpansions⟩ := by
        rw [mcbWorklist_cons]
      dsimp only
      rw [hstep]
      have hanti_split := List.pairwise_cons.mp hanti
      have hstrict_split : ∀ p : Finset V × Finset V,
          IsMaximalCrossingBiclique G xs.toFinset Y p.1 p.2 →
          ((H.sI <+: xs.filter (fun u ↦ decide (u ∈ p.1)) ∧
            H.sI ≠ xs.filter (fun u ↦ decide (u ∈ p.1))) ↔
          (∃ j, ∃ hj : j < H.sW.length,
              xs.filter (fun u ↦ decide (u ∈ p.1)) = H.sI ++ [H.sW[j]'hj]) ∨
            StrictlyCoveredBy xs expRes.1 p.1) := by
        intro p hM
        constructor
        · rintro ⟨hpref, hne⟩
          have htake_filt :
              (xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ p.1)) = H.sI := by
            have h1 : (xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ p.1)) <+:
                xs.filter (fun u ↦ decide (u ∈ p.1)) := by
              conv_rhs => rw [← List.take_append_drop (mcbBagIdx xs H + 1) xs, List.filter_append]
              exact List.prefix_append _ _
            have hlast_in : xs[mcbBagIdx xs H]'hVH.idx_lt ∈ p.1 := by
              have hm : xs[mcbBagIdx xs H]'hVH.idx_lt ∈ xs.filter (fun u ↦ decide (u ∈ p.1)) :=
                hpref.subset (hVH.last_mem hVH.idx_lt)
              exact of_decide_eq_true (List.mem_filter.mp hm).2
            have hsub1 : ∀ u ∈ H.sI,
                u ∈ (xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ p.1)) := by
              intro u hu
              refine List.mem_filter.mpr
                ⟨List.mem_toFinset.mp (hVH.sI_sub (List.mem_toFinset.mpr hu)),
                 (List.mem_filter.mp (hpref.subset hu)).2⟩
            rcases prefix_or_prefix_of_prefix_same hpref h1 with hle | hge
            · obtain ⟨t, ht⟩ := hle
              cases t with
              | nil => simpa using ht.symm
              | cons a as =>
                exfalso
                have hnd :
                    ((xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ p.1))).Nodup :=
                  hxs.take.filter _
                have htk_eq : xs.take (mcbBagIdx xs H + 1) =
                    xs.take (mcbBagIdx xs H) ++ [xs[mcbBagIdx xs H]'hVH.idx_lt] := by
                  rw [List.take_add_one, List.getElem?_eq_getElem hVH.idx_lt, Option.toList_some]
                have hlast_eq : (xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ p.1)) =
                    (xs.take (mcbBagIdx xs H)).filter (fun u ↦ decide (u ∈ p.1)) ++
                      [xs[mcbBagIdx xs H]'hVH.idx_lt] := by
                  rw [htk_eq, List.filter_append, List.filter_cons, decide_eq_true hlast_in]; rfl
                have hlast_mem_t : xs[mcbBagIdx xs H]'hVH.idx_lt ∈ H.sI :=
                  hVH.last_mem hVH.idx_lt
                have hglast : (H.sI ++ a :: as).getLast (by simp) =
                    xs[mcbBagIdx xs H]'hVH.idx_lt := by
                  simp only [ht, hlast_eq, List.getLast_append_singleton]
                have hmem_aas : xs[mcbBagIdx xs H]'hVH.idx_lt ∈ a :: as := by
                  rw [← hglast, List.getLast_append_of_ne_nil _ (List.cons_ne_nil a as)]
                  exact List.getLast_mem (List.cons_ne_nil a as)
                rw [← ht, List.nodup_append] at hnd
                exact hnd.2.2 _ hlast_mem_t _ hmem_aas rfl
            · obtain ⟨t, ht⟩ := hge
              cases t with
              | nil => simpa using ht
              | cons a as =>
                exfalso
                have ha_in_sI : a ∈ H.sI := ht ▸ List.mem_append_right _ List.mem_cons_self
                have ha_in_tk := hsub1 a ha_in_sI
                have hnd := hpartH.2.2.2.2.2.2.1
                rw [← ht, List.nodup_append] at hnd
                exact hnd.2.2 a ha_in_tk a List.mem_cons_self rfl
          have hfilt_split : xs.filter (fun u ↦ decide (u ∈ p.1)) =
              H.sI ++ H.sW.filter (fun u ↦ decide (u ∈ p.1)) := by
            conv_lhs => rw [← List.take_append_drop (mcbBagIdx xs H + 1) xs]
            rw [List.filter_append, htake_filt, ← hVH.sW_eq]
          have hWfilt_ne : H.sW.filter (fun u ↦ decide (u ∈ p.1)) ≠ [] := by
            intro he; rw [he, List.append_nil] at hfilt_split; exact hne hfilt_split.symm
          have hex_find : ∃ j, H.sW.findIdx? (fun u ↦ decide (u ∈ p.1)) = some j := by
            cases hf : H.sW.findIdx? (fun u ↦ decide (u ∈ p.1)) with
            | some j => exact ⟨j, rfl⟩
            | none =>
              exfalso
              have hall := (findIdx?_eq_none_iff _ H.sW).mp hf
              exact hWfilt_ne (List.filter_eq_nil_iff.mpr fun x hx ↦ by rw [hall x hx]; decide)
          obtain ⟨j, hjf⟩ := hex_find
          obtain ⟨hj, hcons⟩ := filter_eq_cons_of_findIdx?_eq_some _ hjf
          have hj_props := (findIdx?_eq_some_iff _ H.sW j).mp hjf
          set restW := (H.sW.drop (j + 1)).filter (fun u ↦ decide (u ∈ p.1))
          have hfull : xs.filter (fun u ↦ decide (u ∈ p.1)) = H.sI ++ H.sW[j]'hj :: restW := by
            rw [hfilt_split, hcons]
          cases hrest : restW with
          | nil =>
            left
            exact ⟨j, hj, by rw [hfull, hrest]⟩
          | cons z zs =>
            right
            have hsub_A : (H.sI ++ [H.sW[j]'hj]).toFinset ⊆ p.1 := by
              intro u hu
              have hm : u ∈ xs.filter (fun x ↦ decide (x ∈ p.1)) := by
                rw [hfull]
                simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hu
                rcases hu with hu1 | rfl
                · exact List.mem_append_left _ hu1
                · exact List.mem_append_right _ List.mem_cons_self
              exact of_decide_eq_true (List.mem_filter.mp hm).2
            have hp2_sub : p.2 ⊆ Y ∩ commonNeigh G (H.sI ++ [H.sW[j]'hj]).toFinset :=
              Finset.subset_inter hM.crossing.right_subset
                (fun b hb ↦ mem_commonNeigh.mpr fun a ha ↦
                  (hM.crossing.biclique.complete a (hsub_A ha) b hb).symm)
            obtain ⟨I, hp2I, hImis⟩ :=
              exists_isMaximalIndepIn_superset G hp2_sub hM.crossing.biclique.right_indep
            have hAchar := ((isMaximalCrossingBiclique_iff hXind).mp hM).2.2.1
            have hnoP' : ∀ x ∈ H.sP ∪ (H.sW.take j).toFinset, x ∉ commonNeigh G I := by
              intro x hx hCN
              have hCNp2 : x ∈ commonNeigh G p.2 := commonNeigh_anti hp2I hCN
              have hxX : x ∈ xs.toFinset := by
                rcases Finset.mem_union.mp hx with hxP | hxW
                · exact hpartH.2.2.1 hxP
                · exact hpartH.2.1 (List.mem_toFinset.mpr
                    (List.mem_of_mem_take (List.mem_toFinset.mp hxW)))
              have hxA : x ∈ p.1 := hAchar.symm ▸ Finset.mem_inter.mpr ⟨hxX, hCNp2⟩
              rcases Finset.mem_union.mp hx with hxP | hxW
              · have hx_in :
                    x ∈ (xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ p.1)) :=
                  List.mem_filter.mpr
                    ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp (hVH.sP_eq ▸ hxP)).1,
                     decide_eq_true hxA⟩
                rw [htake_filt] at hx_in
                exact (Finset.mem_sdiff.mp (hVH.sP_eq ▸ hxP)).2 (List.mem_toFinset.mpr hx_in)
              · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxW)
                have htlt : t < j := by rw [List.length_take] at ht; omega
                have hget : (H.sW.take j)[t] = H.sW[t]'(htlt.trans hj) := List.getElem_take
                rw [hget] at hxA
                have hfalse := hj_props.2.2 t htlt
                rw [decide_eq_true hxA] at hfalse
                simp at hfalse
            obtain ⟨C, hC, hCsI, _, _, _⟩ :=
              hbag.2.2.2.1 j hj (Nat.zero_le _) I (hM.crossing.biclique.right_nonempty.mono hp2I)
                hImis hnoP'
            refine ⟨C, hC, ?_, ?_⟩
            · rw [hCsI, hfull, hrest]
              exact ⟨z :: zs, by rw [List.append_assoc]; rfl⟩
            · rw [hCsI, hfull, hrest]
              intro heq
              have := congrArg List.length heq
              simp at this
        · rintro (⟨j, hj, hfilt⟩ | ⟨C, hC, hprefC, _⟩)
          · exact ⟨⟨[H.sW[j]'hj], hfilt.symm⟩,
              fun heq ↦ by have := congrArg List.length (heq.trans hfilt); simp at this⟩
          · obtain ⟨hprefH, hneH⟩ := hbag.2.2.1 C hC
            refine ⟨hprefH.trans hprefC, fun heq ↦ ?_⟩
            have hlen1 : H.sI.length < C.sI.length := by
              obtain ⟨t, ht⟩ := hprefH
              cases t with
              | nil => exact absurd (by simpa using ht) hneH
              | cons _ _ => rw [← ht]; simp
            have hlen2 : C.sI.length ≤ (xs.filter (fun u ↦ decide (u ∈ p.1))).length :=
              hprefC.length_le
            rw [← heq] at hlen2
            omega
      refine ⟨fun p ↦ ?_, ?_, ?_, ?_⟩
      · rw [List.mem_append, hbag.2.2.2.2.1 p, hrec.1 p]
        simp only [Nat.zero_le, true_and]
        constructor
        · rintro (⟨hM, j, hj, hfilt⟩ | ⟨hM, hcov⟩)
          · refine ⟨hM, H, List.mem_cons_self, ?_⟩
            exact (hstrict_split p hM).mpr (Or.inl ⟨j, hj, hfilt⟩)
          · obtain ⟨K, hKT', hprefK, hneK⟩ := hcov
            rcases List.mem_append.mp hKT' with hKC | hKTr
            · exact ⟨hM, H, List.mem_cons_self,
                (hstrict_split p hM).mpr (Or.inr ⟨K, hKC, hprefK, hneK⟩)⟩
            · exact ⟨hM, K, List.mem_cons_of_mem H hKTr, hprefK, hneK⟩
        · rintro ⟨hM, K, hKT, hprefK, hneK⟩
          rcases List.mem_cons.mp hKT with rfl | hKTr
          · rcases (hstrict_split p hM).mp ⟨hprefK, hneK⟩ with h1 | ⟨C, hC, hprefC, hneC⟩
            · exact Or.inl ⟨hM, h1⟩
            · exact Or.inr ⟨hM, C, List.mem_append_left Trest hC, hprefC, hneC⟩
          · exact Or.inr ⟨hM, K, List.mem_append_right expRes.1 hKTr, hprefK, hneK⟩
      · rw [List.nodup_append]
        refine ⟨hbag.2.2.2.2.2.1, hrec.2.1, fun p hp1 q hq2 hpq ↦ ?_⟩
        subst hpq
        obtain ⟨_, j, hj, _, hfilt⟩ := (hbag.2.2.2.2.1 p).mp hp1
        obtain ⟨_, K, hKT', hprefK, hneK⟩ := (hrec.1 p).mp hq2
        rcases List.mem_append.mp hKT' with hKC | hKTr
        · obtain ⟨_, _, _, _, hKsI, _⟩ := hbag.1 K hKC
          have hlen1 : K.sI.length = (xs.filter (fun u ↦ decide (u ∈ p.1))).length := by
            rw [hKsI, hfilt]; simp
          obtain ⟨t, ht⟩ := hprefK
          cases t with
          | nil => exact hneK (by simpa using ht)
          | cons _ _ => have := congrArg List.length ht; simp at this; omega
        · have hprefH : H.sI <+: xs.filter (fun u ↦ decide (u ∈ p.1)) :=
            ⟨[H.sW[j]'hj], hfilt.symm⟩
          rcases prefix_or_prefix_of_prefix_same hprefH hprefK with h1 | h2
          · exact (hanti_split.1 K hKTr).1 h1
          · exact (hanti_split.1 K hKTr).2 h2
      · exact max_le (sum_bps_le_mcbCount hxs hXind hvalid hanti) hrec.2.2.1
      · let spent : Finset ((Finset V × Finset V) × V) :=
          (Finset.range H.sW.length).biUnion fun j ↦
            if hj : j < H.sW.length then
              ((H.bps.filter fun P ↦
                match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).toFinset).image
                fun P ↦ ((xs.toFinset ∩ commonNeigh G P.ccI, P.ccI), H.sW[j]'hj)
            else ∅
        have hspent_card : spent.card = expRes.2.2 := by
          rw [hbag.2.2.2.2.2.2, Nat.Ico_zero_eq_range]
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjlt : j < H.sW.length := Finset.mem_range.mp hj
            simp only [hjlt, ↓reduceDIte]
            rw [Finset.card_image_of_injOn]
            · exact List.toFinset_card_of_nodup ((hVH.bps_nodup.of_map _).filter _)
            · intro P₁ hP₁f P₂ hP₂f heq
              have hcc : P₁.ccI = P₂.ccI := congrArg (fun q ↦ q.1.2) heq
              have hP₁ : P₁ ∈ H.bps := (List.mem_filter.mp (List.mem_toFinset.mp hP₁f)).1
              have hP₂ : P₂ ∈ H.bps := (List.mem_filter.mp (List.mem_toFinset.mp hP₂f)).1
              have h1 := hVH.bps_fields P₁ hP₁
              have h2 := hVH.bps_fields P₂ hP₂
              ext <;> simp [hcc, h1.1, h2.1, h1.2, h2.2]
          · intro j₁ hj₁ j₂ hj₂ hne
            have h1lt : j₁ < H.sW.length := Finset.mem_range.mp hj₁
            have h2lt : j₂ < H.sW.length := Finset.mem_range.mp hj₂
            simp only [h1lt, h2lt, ↓reduceDIte, Finset.disjoint_left, Finset.mem_image]
            rintro q ⟨P₁, _, rfl⟩ ⟨P₂, _, heq⟩
            have hwEq : H.sW[j₂]'h2lt = H.sW[j₁]'h1lt := congrArg Prod.snd heq
            exact hne ((List.Nodup.getElem_inj_iff hpartH.2.2.2.2.2.2.2).mp hwEq).symm
        have hspent_sub : spent ⊆ mcbBudget G xs Y (H :: Trest) := by
          intro q hq
          obtain ⟨j, hj, hq'⟩ := Finset.mem_biUnion.mp hq
          have hjlt : j < H.sW.length := Finset.mem_range.mp hj
          simp only [hjlt, ↓reduceDIte, Finset.mem_image, List.mem_toFinset,
            List.mem_filter] at hq'
          obtain ⟨P, ⟨hP, _⟩, rfl⟩ := hq'
          have hcan := validMCBBag_bp_canonical hxs hXind hVH hP
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem_mcbFinset hXind).mpr hcan.1,
            hpartH.2.1 (List.mem_toFinset.mpr (List.getElem_mem hjlt))⟩,
            H, List.mem_cons_self, hcan.2.2.1, List.getElem_mem hjlt⟩
        have hT'_sub : mcbBudget G xs Y T' ⊆ mcbBudget G xs Y (H :: Trest) := by
          intro q hq
          obtain ⟨hprod, K, hKT', hprefK, hqW⟩ := Finset.mem_filter.mp hq
          refine Finset.mem_filter.mpr ⟨hprod, ?_⟩
          rcases List.mem_append.mp hKT' with hKC | hKTr
          · obtain ⟨hVK, j, hj, _, hKsI, _⟩ := hbag.1 K hKC
            have hprefH : H.sI <+: xs.filter (fun u ↦ decide (u ∈ q.1.1)) :=
              (hbag.2.2.1 K hKC).1.trans hprefK
            have hKidx := mcbBagIdx_child_eq hxs hVH hVK hj hKsI
            have hWsub : K.sW ⊆ H.sW := by
              rw [hVK.sW_eq, hKidx, hVH.sW_eq]
              intro u hu
              obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
              rw [List.getElem_drop]
              have hlen : (j + 1) + t < (xs.drop (mcbBagIdx xs H + 1)).length := by
                rw [List.length_drop] at ht ⊢; omega
              have hget : (xs.drop (mcbBagIdx xs H + 1))[(j + 1) + t]'hlen =
                  xs[mcbBagIdx xs H + 1 + j + 1 + t]'(by rw [List.length_drop] at ht; omega) := by
                rw [List.getElem_drop]; congr 1; omega
              exact hget ▸ List.getElem_mem hlen
            exact ⟨H, List.mem_cons_self, hprefH, hWsub hqW⟩
          · exact ⟨K, List.mem_cons_of_mem H hKTr, hprefK, hqW⟩
        have hdisj_sp : Disjoint spent (mcbBudget G xs Y T') := by
          rw [Finset.disjoint_left]
          intro q hqS hqT'
          obtain ⟨j, hj, hq'⟩ := Finset.mem_biUnion.mp hqS
          have hjlt : j < H.sW.length := Finset.mem_range.mp hj
          simp only [hjlt, ↓reduceDIte, Finset.mem_image, List.mem_toFinset,
            List.mem_filter] at hq'
          obtain ⟨P, ⟨hP, hnoskip⟩, rfl⟩ := hq'
          obtain ⟨_, K, hKT', hprefK, hwK⟩ := Finset.mem_filter.mp hqT'
          have hcan := validMCBBag_bp_canonical hxs hXind hVH hP
          rcases List.mem_append.mp hKT' with hKC | hKTr
          · obtain ⟨hVK, j', hj', _, hKsI, _⟩ := hbag.1 K hKC
            cases hnx : P.nextIdx with
            | none =>
              have hAeq := hcan.2.2.2.1.mp hnx
              have hfilt_eq :
                  xs.filter (fun u ↦ decide (u ∈ xs.toFinset ∩ commonNeigh G P.ccI)) = H.sI := by
                rw [hcan.2.1]
                have hnil :
                    H.sW.filter (fun u ↦ decide (u ∈ xs.toFinset ∩ commonNeigh G P.ccI)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro u hu
                  rw [decide_eq_true_eq, ← hAeq]
                  exact Finset.disjoint_right.mp hpartH.2.2.2.2.1 (List.mem_toFinset.mpr hu)
                rw [hnil, List.append_nil]
              rw [hfilt_eq, hKsI] at hprefK
              have := hprefK.length_le
              simp at this
            | some j₀ =>
              rw [hnx] at hnoskip
              have hj_le_j₀ : j ≤ j₀ := of_decide_eq_true hnoskip
              obtain ⟨hj₀, hcons⟩ := hcan.2.2.2.2 j₀ hnx
              rw [hcons, hKsI] at hprefK
              have hhead : [H.sW[j']'hj'] <+: H.sW[j₀]'hj₀ ::
                  (H.sW.drop (j₀ + 1)).filter
                    (fun u ↦ decide (u ∈ xs.toFinset ∩ commonNeigh G P.ccI)) :=
                (List.prefix_append_right_inj H.sI).mp hprefK
              obtain ⟨t, ht⟩ := hhead
              simp only [List.singleton_append, List.cons.injEq] at ht
              have hj'eq : j' = j₀ := (List.Nodup.getElem_inj_iff hpartH.2.2.2.2.2.2.2).mp ht.1
              have hKidx := mcbBagIdx_child_eq hxs hVH hVK hj' hKsI
              have hKw : K.sW = H.sW.drop (j₀ + 1) := by
                rw [hVK.sW_eq, hKidx, hj'eq, hVH.sW_eq, List.drop_drop]
                congr 1
              rw [hKw] at hwK
              obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hwK
              rw [List.getElem_drop] at heq
              have := (List.Nodup.getElem_inj_iff hpartH.2.2.2.2.2.2.2).mp heq
              omega
          · rcases prefix_or_prefix_of_prefix_same hcan.2.2.1 hprefK with h1 | h2
            · exact (hanti_split.1 K hKTr).1 h1
            · exact (hanti_split.1 K hKTr).2 h2
        have hsum_le : spent.card + (mcbBudget G xs Y T').card ≤
            (mcbBudget G xs Y (H :: Trest)).card := by
          rw [← Finset.card_union_of_disjoint hdisj_sp]
          exact Finset.card_le_card (Finset.union_subset hspent_sub hT'_sub)
        have hrec_exp := hrec.2.2.2
        dsimp only
        omega

/-! ### Initialization phase specification and time bounds -/

/-- For any vertex `v ∈ X` with at least one neighbor in `Y`, the number of MISs of `G[Y ∩ N(v)]`
is at most `mcbCount G X Y`. -/
theorem card_mis_neighbor_le_mcbCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hXind : G.IsIndepSet (X : Set V)) {v : V} (hvX : v ∈ X)
    (hne : (Y ∩ G.neighborFinset v).Nonempty) :
    (maximalIndepFinsetsIn G (Y ∩ G.neighborFinset v)).card ≤ mcbCount G X Y := by
  rw [mcbCount_eq_card]
  refine Finset.card_le_card_of_injOn (fun I ↦ (X ∩ commonNeigh G I, I)) ?_ ?_
  · intro I hI
    have hImis := (mem_maximalIndepFinsetsIn (G := G)).mp hI
    have hIne : I.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      obtain ⟨y, hy⟩ := hne
      obtain ⟨u, huI, _⟩ := hImis.exists_adj y hy (he ▸ Finset.notMem_empty y)
      exact Finset.notMem_empty u (he ▸ huI)
    have hvA : v ∈ X ∩ commonNeigh G I :=
      Finset.mem_inter.mpr ⟨hvX, mem_commonNeigh.mpr fun y hy ↦
        (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp (hImis.subset hy)).2⟩
    dsimp only
    rw [Finset.mem_coe, mem_mcbFinset hXind, isMaximalCrossingBiclique_iff hXind]
    refine ⟨⟨v, hvA⟩, hIne, rfl, ?_, hImis.isIndep, ?_⟩
    · intro b hb
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hImis.subset hb)).1,
        mem_commonNeigh.mpr fun a ha ↦
          (mem_commonNeigh.mp (Finset.mem_inter.mp ha).2 b hb).symm⟩
    · intro y hy hyNot
      have hyv : y ∈ G.neighborFinset v :=
        (G.mem_neighborFinset v y).mpr (mem_commonNeigh.mp (Finset.mem_inter.mp hy).2 v hvA).symm
      exact hImis.exists_adj y (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyv⟩) hyNot
  · intro I₁ _ I₂ _ heq
    exact congrArg Prod.snd heq

private theorem mcbInitAux_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costStep : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {p : ℕ} (hp : p ≤ ys.length) (hpind : G.IsIndepSet ((ys.take p).toFinset : Set V)) :
    ∀ (k : ℕ), k ≤ xs.length →
      let out := mcbInitAux G costStep ys (xs.drop k) (xs.take k).toFinset
      (∀ H ∈ out.ret.1, ValidMCBBag G xs ys.toFinset H ∧
        ∃ i, ∃ hi : i < xs.length, k ≤ i ∧ H.sI = [xs[i]'hi] ∧ H.bps ≠ []) ∧
      PrefixAntichain out.ret.1 ∧
      (∀ (i : ℕ) (hi : i < xs.length), k ≤ i →
        ∀ I : Finset V, I.Nonempty →
          IsMaximalIndepIn G (ys.toFinset ∩ commonNeigh G {xs[i]'hi}) I →
          (∀ x ∈ (xs.take i).toFinset, x ∉ commonNeigh G I) →
          ∃ H ∈ out.ret.1, H.sI = [xs[i]'hi] ∧ ∃ P ∈ H.bps, P.ccI = I) ∧
      (∀ q, q ∈ out.ret.2 ↔
        IsMaximalCrossingBiclique G xs.toFinset ys.toFinset q.1 q.2 ∧
        ∃ i, ∃ hi : i < xs.length, k ≤ i ∧
          xs.filter (fun u ↦ decide (u ∈ q.1)) = [xs[i]'hi]) ∧
      out.ret.2.Nodup ∧
      out.time ≤ (xs.length - k) *
        (ys.length * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset) ∧
      out.time ≤ (xs.length - k) *
        (p + (ys.length - p) * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset) := by
  intro k hk
  have haux : ∀ d : ℕ, ∀ k : ℕ, xs.length - k = d → k ≤ xs.length →
      let out := mcbInitAux G costStep ys (xs.drop k) (xs.take k).toFinset
      (∀ H ∈ out.ret.1, ValidMCBBag G xs ys.toFinset H ∧
        ∃ i, ∃ hi : i < xs.length, k ≤ i ∧ H.sI = [xs[i]'hi] ∧ H.bps ≠ []) ∧
      PrefixAntichain out.ret.1 ∧
      (∀ (i : ℕ) (hi : i < xs.length), k ≤ i →
        ∀ I : Finset V, I.Nonempty →
          IsMaximalIndepIn G (ys.toFinset ∩ commonNeigh G {xs[i]'hi}) I →
          (∀ x ∈ (xs.take i).toFinset, x ∉ commonNeigh G I) →
          ∃ H ∈ out.ret.1, H.sI = [xs[i]'hi] ∧ ∃ P ∈ H.bps, P.ccI = I) ∧
      (∀ q, q ∈ out.ret.2 ↔
        IsMaximalCrossingBiclique G xs.toFinset ys.toFinset q.1 q.2 ∧
        ∃ i, ∃ hi : i < xs.length, k ≤ i ∧
          xs.filter (fun u ↦ decide (u ∈ q.1)) = [xs[i]'hi]) ∧
      out.ret.2.Nodup ∧
      out.time ≤ (xs.length - k) *
        (ys.length * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset) ∧
      out.time ≤ (xs.length - k) *
        (p + (ys.length - p) * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk
      have hkeq : k = xs.length := by omega
      subst hkeq
      dsimp only
      rw [List.drop_length, mcbInitAux_nil]
      simp only [TimeM.ret_pure, TimeM.time_pure, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, prefixAntichain_nil, List.nodup_nil, Nat.zero_le,
        true_and, and_true, false_iff, not_and, not_exists]
      refine ⟨fun i hi hge ↦ by omega, fun q _ i hi hge ↦ by omega⟩
    | succ d ih =>
      intro k hd hk
      have hklt : k < xs.length := by omega
      set v := xs[k]'hklt
      set vs := xs.drop (k + 1)
      set sPcur := (xs.take k).toFinset
      have hdrop : xs.drop k = v :: vs := List.drop_eq_getElem_cons hklt
      have hins : insert v sPcur = (xs.take (k + 1)).toFinset := by
        ext x
        simp only [sPcur, List.mem_toFinset, Finset.mem_insert, List.take_add_one,
          List.getElem?_eq_getElem hklt, Option.toList_some, List.mem_append, List.mem_singleton]
        tauto
      have hrec := ih (k + 1) (by omega) (by omega)
      set neighY := ys.filter fun y ↦ decide (G.Adj v y)
      have hneigh_nd : neighY.Nodup := hys.filter _
      have hneigh_set : neighY.toFinset = ys.toFinset ∩ commonNeigh G {v} := by
        ext y
        simp only [neighY, List.mem_toFinset, List.mem_filter, Finset.mem_inter,
          mem_commonNeigh, Finset.mem_singleton, decide_eq_true_eq]
        exact ⟨fun ⟨hy, hvy⟩ ↦ ⟨hy, fun _ hu ↦ hu ▸ hvy.symm⟩,
          fun ⟨hy, hall⟩ ↦ ⟨hy, (hall v rfl).symm⟩⟩
      have hneigh_set' : neighY.toFinset = ys.toFinset ∩ G.neighborFinset v := by
        rw [hneigh_set, commonNeigh_singleton]
      set misRun := tsukiyamaMIS G costStep neighY
      have hmis_mem := tsukiyamaMIS_mem_iff G costStep hneigh_nd
      have hmis_nd := tsukiyamaMIS_nodup G costStep hneigh_nd
      set fRes := mcbFilterInit G v vs sPcur neighY.toFinset misRun.ret
      have hfSpec := mcbFilterInit_spec (G := G) v vs sPcur neighY.toFinset misRun.ret hmis_nd
      set H0 : MCBBag V := ⟨[v], vs, sPcur, fRes.1⟩
      have hH0_idx : mcbBagIdx xs H0 = k := mcbBagIdx_eq_of_sW_drop hklt rfl
      have hVH0 : fRes.1 ≠ [] → ValidMCBBag G xs ys.toFinset H0 := by
        intro _
        have hv_not_tk : v ∉ (xs.take k).toFinset := by
          intro hm
          obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
          have htlt : t < k := by rw [List.length_take] at ht; omega
          have hget : (xs.take k)[t] = xs[t]'(htlt.trans hklt) := List.getElem_take
          rw [hget] at heq
          have := (List.Nodup.getElem_inj_iff hxs).mp heq
          omega
        refine {
          sI_ne := List.cons_ne_nil v []
          sW_lt := by dsimp [H0, vs]; rw [List.length_drop]; omega
          sW_eq := by rw [hH0_idx]
          sI_sub := by
            rw [hH0_idx, ← hins]
            intro x hx
            simp only [H0, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_insert, Finset.notMem_empty, or_false] at hx
            rw [hx]; exact Finset.mem_insert_self v sPcur
          last_mem := fun hlt ↦ by
            have heq : xs[mcbBagIdx xs H0]'hlt = v := by congr 1
            rw [heq]; exact List.mem_cons_self
          sI_eq_filter := by
            rw [hH0_idx]
            have htk : xs.take (k + 1) = xs.take k ++ [v] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some]
            rw [htk, List.filter_append]
            have h1 : (xs.take k).filter (fun u ↦ decide (u ∈ ([v] : List V).toFinset)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro u hu
              rw [decide_eq_true_eq]
              simp only [List.toFinset_cons, List.toFinset_nil,
                Finset.mem_insert, Finset.notMem_empty, or_false]
              exact fun h ↦ hv_not_tk (h ▸ List.mem_toFinset.mpr hu)
            rw [h1, List.nil_append]
            simp [H0]
          sP_eq := by
            rw [hH0_idx, ← hins]
            ext x
            simp only [H0, sPcur, Finset.mem_sdiff, Finset.mem_insert, List.toFinset_cons,
              List.toFinset_nil, Finset.notMem_empty, or_false]
            exact ⟨fun hx ↦ ⟨Or.inr hx, fun h ↦ hv_not_tk (h ▸ hx)⟩,
              fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
          bps_nodup := hfSpec.2.2.1
          bps_fields := fun P hP ↦ by
            obtain ⟨_, _, _, hO, hnx⟩ := hfSpec.1 P hP
            refine ⟨?_, hnx⟩
            rw [hO, hneigh_set]
            simp [H0]
          bps_iff := fun I ↦ by
            have hsing : H0.sI.toFinset = {v} := by ext x; simp [H0]
            rw [hsing, ← hneigh_set]
            constructor
            · rintro ⟨P, hP, rfl⟩
              obtain ⟨hmem, hne, hnoP, _, _⟩ := hfSpec.1 P hP
              exact ⟨hne, (hmis_mem P.ccI).mp hmem, hnoP⟩
            · rintro ⟨hne, hmis, hnoP⟩
              exact hfSpec.2.1 I ((hmis_mem I).mpr hmis) hne hnoP
        }
      have hfOut_iff : ∀ q, q ∈ fRes.2 ↔
          IsMaximalCrossingBiclique G xs.toFinset ys.toFinset q.1 q.2 ∧
          xs.filter (fun u ↦ decide (u ∈ q.1)) = [v] := by
        intro q
        rw [hfSpec.2.2.2.1 q]
        constructor
        · rintro ⟨P, hP, hnx, rfl⟩
          have hV0 := hVH0 (List.ne_nil_of_mem hP)
          have hcan := validMCBBag_bp_canonical hxs hXind hV0 hP
          have hAeq : xs.toFinset ∩ commonNeigh G P.ccI = {v} := by
            have := hcan.2.2.2.1.mp hnx
            simpa [H0] using this.symm
          refine ⟨hAeq ▸ hcan.1, ?_⟩
          have hnil :
              vs.filter (fun u ↦ decide (u ∈ xs.toFinset ∩ commonNeigh G P.ccI)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro u hu
            rw [decide_eq_true_eq, hAeq]
            have hdisjW := (validMCBBag_partition hxs hV0).2.2.2.2.1
            simpa [H0] using Finset.disjoint_right.mp hdisjW (List.mem_toFinset.mpr hu)
          rw [← hAeq, hcan.2.1, hnil, List.append_nil]
        · rintro ⟨hM, hfilt⟩
          obtain ⟨_, hBne, hAchar, hBmis0⟩ := (isMaximalCrossingBiclique_iff hXind).mp hM
          have hAeq : q.1 = {v} := by
            ext u
            have h1 : u ∈ q.1 ↔ u ∈ xs.filter (fun x ↦ decide (x ∈ q.1)) := by
              rw [List.mem_filter, List.mem_toFinset.symm]
              exact ⟨fun hu ↦ ⟨(hAchar ▸ Finset.inter_subset_left) hu, decide_eq_true hu⟩,
                fun ⟨_, h⟩ ↦ of_decide_eq_true h⟩
            rw [h1, hfilt, List.mem_singleton, Finset.mem_singleton]
          have hBmis : IsMaximalIndepIn G neighY.toFinset q.2 := by
            rw [hneigh_set, ← hAeq]; exact hBmis0
          have hnoP : ∀ x ∈ sPcur, x ∉ commonNeigh G q.2 := by
            intro x hx hCN
            have hxX : x ∈ xs.toFinset :=
              List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
            have hxA : x ∈ q.1 := hAchar.symm ▸ Finset.mem_inter.mpr ⟨hxX, hCN⟩
            rw [hAeq, Finset.mem_singleton] at hxA
            subst hxA
            obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
            have htlt : t < k := by rw [List.length_take] at ht; omega
            have hget : (xs.take k)[t] = xs[t]'(htlt.trans hklt) := List.getElem_take
            rw [hget] at heq
            have := (List.Nodup.getElem_inj_iff hxs).mp heq
            omega
          obtain ⟨P, hP, hPcc⟩ := hfSpec.2.1 q.2 ((hmis_mem q.2).mpr hBmis) hBne hnoP
          have hV0 := hVH0 (List.ne_nil_of_mem hP)
          have hcan := validMCBBag_bp_canonical hxs hXind hV0 hP
          have hnx : P.nextIdx = none :=
            hcan.2.2.2.1.mpr (by rw [hPcc, ← hAchar, hAeq]; simp [H0])
          exact ⟨P, hP, hnx, Prod.ext hAeq hPcc.symm⟩
      have hmis_time_gen : misRun.time ≤
          ys.length * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset := by
        by_cases hne : neighY = []
        · have ht : misRun.time ≤ neighY.length * (costStep + 1) *
              (maximalIndepFinsetsIn G neighY.toFinset).card :=
            tsukiyamaMIS_time_le G costStep hneigh_nd
          rw [hne] at ht
          simp only [List.length_nil, zero_mul] at ht
          omega
        · have hsetNe : (ys.toFinset ∩ G.neighborFinset v).Nonempty := by
            rw [← hneigh_set']
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil neighY hne
            exact ⟨y, List.mem_toFinset.mpr hy⟩
          have hcard := card_mis_neighbor_le_mcbCount hXind
            (List.mem_toFinset.mpr (List.getElem_mem hklt)) hsetNe
          have ht : misRun.time ≤ neighY.length * (costStep + 1) *
              (maximalIndepFinsetsIn G neighY.toFinset).card :=
            tsukiyamaMIS_time_le G costStep hneigh_nd
          have hlen : neighY.length ≤ ys.length := List.length_filter_le _ _
          rw [hneigh_set'] at ht
          exact ht.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hlen) hcard)
      have hmis_time_pref : misRun.time ≤
          p + (ys.length - p) * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset := by
        by_cases hne : neighY = []
        · have ht : misRun.time ≤ neighY.length * (costStep + 1) *
              (maximalIndepFinsetsIn G neighY.toFinset).card :=
            tsukiyamaMIS_time_le G costStep hneigh_nd
          rw [hne] at ht
          simp only [List.length_nil, zero_mul] at ht
          omega
        · have hsetNe : (ys.toFinset ∩ G.neighborFinset v).Nonempty := by
            rw [← hneigh_set']
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil neighY hne
            exact ⟨y, List.mem_toFinset.mpr hy⟩
          have hcard := card_mis_neighbor_le_mcbCount hXind
            (List.mem_toFinset.mpr (List.getElem_mem hklt)) hsetNe
          let q : V → Bool := fun y ↦ decide (G.Adj v y)
          have hsplit : neighY = (ys.take p).filter q ++ (ys.drop p).filter q := by
            dsimp [neighY, q]
            conv_lhs => rw [← List.take_append_drop p ys]
            rw [List.filter_append]
          set p' := ((ys.take p).filter q).length
          have hp'_le : p' ≤ neighY.length := by rw [hsplit, List.length_append]; omega
          have hp'_le_p : p' ≤ p :=
            (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
          have hsub_le : neighY.length - p' ≤ ys.length - p := by
            rw [hsplit, List.length_append, Nat.add_sub_cancel_left]
            exact (List.length_filter_le _ _).trans (by rw [List.length_drop])
          have htake_eq : neighY.take p' = (ys.take p).filter q := by
            rw [hsplit, List.take_left]
          have hp'ind : G.IsIndepSet ((neighY.take p').toFinset : Set V) := by
            rw [htake_eq]
            refine hpind.mono (Finset.coe_subset.mpr fun u hu ↦ ?_)
            exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hu)).1
          have ht : misRun.time ≤ p' + (neighY.length - p') * (costStep + 1) *
              (maximalIndepFinsetsIn G neighY.toFinset).card :=
            tsukiyamaMIS_time_le_indepPrefix G costStep hneigh_nd hp'_le hp'ind
          rw [hneigh_set'] at ht
          exact ht.trans
            (Nat.add_le_add hp'_le_p (Nat.mul_le_mul (Nat.mul_le_mul_right _ hsub_le) hcard))
      set recOut := mcbInitAux G costStep ys (xs.drop (k + 1)) (xs.take (k + 1)).toFinset
      have hstep_ret : (mcbInitAux G costStep ys (xs.drop k) (xs.take k).toFinset).ret =
          (if fRes.1.isEmpty then recOut.ret.1 else H0 :: recOut.ret.1,
           fRes.2 ++ recOut.ret.2) := by
        rw [hdrop, mcbInitAux_cons, hins]
        simp only [TimeM.ret_bind, TimeM.ret_pure, misRun, fRes, H0, recOut, neighY, vs, sPcur]
      have hstep_time : (mcbInitAux G costStep ys (xs.drop k) (xs.take k).toFinset).time =
          misRun.time + recOut.time := by
        rw [hdrop, mcbInitAux_cons, hins]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, misRun, recOut, neighY, vs]
      dsimp only
      rw [hstep_ret, hstep_time]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro H hH
        by_cases hemp : fRes.1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hH
          obtain ⟨hV, i, hi, hle, hsI, hne⟩ := hrec.1 H hH
          exact ⟨hV, i, hi, by omega, hsI, hne⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hH
          have hfne : fRes.1 ≠ [] := fun h ↦ by simp [h] at hemp
          rcases hH with rfl | hH2
          · exact ⟨hVH0 hfne, k, hklt, le_rfl, rfl, hfne⟩
          · obtain ⟨hV, i, hi, hle, hsI, hne⟩ := hrec.1 H hH2
            exact ⟨hV, i, hi, by omega, hsI, hne⟩
      · by_cases hemp : fRes.1.isEmpty = true
        · simp only [hemp, ↓reduceIte]; exact hrec.2.1
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, prefixAntichain_cons]
          refine ⟨fun K hK ↦ ?_, hrec.2.1⟩
          obtain ⟨_, i, hi, hle, hKsI, _⟩ := hrec.1 K hK
          have hne : v ≠ xs[i]'hi := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hxs).mp h; omega
          rw [hKsI]
          constructor
          · rintro ⟨t, ht⟩; simp only [H0, List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1
          · rintro ⟨t, ht⟩; simp only [H0, List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1.symm
      · intro i hi hle I hIne hImis hnoP
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [← hneigh_set] at hImis
          obtain ⟨P, hP, hPcc⟩ := hfSpec.2.1 I ((hmis_mem I).mpr hImis) hIne hnoP
          have hemp : fRes.1.isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hP)
          simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          exact ⟨H0, List.mem_cons_self, rfl, P, hP, hPcc⟩
        · obtain ⟨H, hH, hHsI, P, hP, hPcc⟩ := hrec.2.2.1 i hi hlt I hIne hImis hnoP
          by_cases hemp : fRes.1.isEmpty = true
          · simp only [hemp, ↓reduceIte]; exact ⟨H, hH, hHsI, P, hP, hPcc⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            exact ⟨H, List.mem_cons_of_mem H0 hH, hHsI, P, hP, hPcc⟩
      · intro q
        rw [List.mem_append, hfOut_iff q, hrec.2.2.2.1 q]
        constructor
        · rintro (⟨hM, hfilt⟩ | ⟨hM, i, hi, hle, hfilt⟩)
          · exact ⟨hM, k, hklt, le_rfl, hfilt⟩
          · exact ⟨hM, i, hi, by omega, hfilt⟩
        · rintro ⟨hM, i, hi, hle, hfilt⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl ⟨hM, hfilt⟩
          · exact Or.inr ⟨hM, i, hi, hlt, hfilt⟩
      · rw [List.nodup_append]
        refine ⟨hfSpec.2.2.2.2, hrec.2.2.2.2.1, fun q hq1 r hr2 hqr ↦ ?_⟩
        subst hqr
        have h1 := ((hfOut_iff q).mp hq1).2
        obtain ⟨_, i, hi, hlt, h2⟩ := (hrec.2.2.2.1 q).mp hr2
        have hveq : v = xs[i]'hi := by simpa using h1.symm.trans h2
        have := (List.Nodup.getElem_inj_iff hxs).mp hveq
        omega
      · have hsub : xs.length - k = 1 + (xs.length - (k + 1)) := by omega
        rw [hsub, Nat.add_mul, one_mul]
        exact Nat.add_le_add hmis_time_gen hrec.2.2.2.2.2.1
      · have hsub : xs.length - k = 1 + (xs.length - (k + 1)) := by omega
        rw [hsub, Nat.add_mul, one_mul]
        exact Nat.add_le_add hmis_time_pref hrec.2.2.2.2.2.2
  exact haux (xs.length - k) k rfl hk

/-! ### Headline theorems for `MCB` (`thm:mcb-correctness` and `thm:mcb-complexity`) -/

private theorem mcbRun_full_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {p : ℕ} (hp : p ≤ ys.length) (hpind : G.IsIndepSet ((ys.take p).toFinset : Set V)) :
    let out := mcbRun G costStep costExp xs ys
    (∀ q, q ∈ out.ret.mcbs ↔ IsMaximalCrossingBiclique G xs.toFinset ys.toFinset q.1 q.2) ∧
    out.ret.mcbs.Nodup ∧
    out.ret.peakBlueprints ≤ mcbCount G xs.toFinset ys.toFinset ∧
    out.ret.totalExpansions ≤ mcbCount G xs.toFinset ys.toFinset * xs.length ∧
    out.time ≤ mcbCount G xs.toFinset ys.toFinset * xs.length *
      (ys.length * (costStep + 1) + costExp) ∧
    out.time ≤ xs.length * p + mcbCount G xs.toFinset ys.toFinset * xs.length *
      ((ys.length - p) * (costStep + 1) + costExp) := by
  have hinit := mcbInitAux_spec costStep hxs hys hXind hp hpind 0 (Nat.zero_le _)
  simp only [List.drop_zero, List.take_zero, List.toFinset_nil, Nat.sub_zero, Nat.zero_le,
    true_and] at hinit
  set initOut := mcbInitAux G costStep ys xs ∅
  have hwork := mcbWorklist_spec costExp hxs hXind _ initOut.ret.1 le_rfl
    (fun H hH ↦ (hinit.1 H hH).1) hinit.2.1
  have hwork_time := mcbWorklist_time_eq G costExp _ initOut.ret.1 le_rfl
  have hbud : (mcbBudget G xs ys.toFinset initOut.ret.1).card ≤
      mcbCount G xs.toFinset ys.toFinset * xs.length := by
    calc (mcbBudget G xs ys.toFinset initOut.ret.1).card
        ≤ (mcbFinset G xs.toFinset ys.toFinset ×ˢ xs.toFinset).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = mcbCount G xs.toFinset ys.toFinset * xs.length := by
          rw [Finset.card_product, mcbCount_eq_card, List.toFinset_card_of_nodup hxs]
  have hexp_le : (mcbWorklist G costExp initOut.ret.1).ret.totalExpansions ≤
      mcbCount G xs.toFinset ys.toFinset * xs.length := hwork.2.2.2.trans hbud
  dsimp only
  rw [mcbRun_ret, mcbRun_time]
  refine ⟨fun q ↦ ?_, ?_, hwork.2.2.1, hexp_le, ?_, ?_⟩
  · rw [List.mem_append, hinit.2.2.2.1 q, hwork.1 q]
    constructor
    · rintro (⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM
    · intro hM
      obtain ⟨hAne, hBne, hAchar, _⟩ := (isMaximalCrossingBiclique_iff hXind).mp hM
      have hfilt_ne : xs.filter (fun u ↦ decide (u ∈ q.1)) ≠ [] := by
        obtain ⟨a, ha⟩ := hAne
        exact List.ne_nil_of_mem (List.mem_filter.mpr
          ⟨List.mem_toFinset.mp (hM.crossing.left_subset ha), decide_eq_true ha⟩)
      have hex_find : ∃ i, xs.findIdx? (fun u ↦ decide (u ∈ q.1)) = some i := by
        cases hf : xs.findIdx? (fun u ↦ decide (u ∈ q.1)) with
        | some i => exact ⟨i, rfl⟩
        | none =>
          exfalso
          have hall := (findIdx?_eq_none_iff _ xs).mp hf
          exact hfilt_ne (List.filter_eq_nil_iff.mpr fun x hx ↦ by rw [hall x hx]; decide)
      obtain ⟨i, hif⟩ := hex_find
      obtain ⟨hi, hcons⟩ := filter_eq_cons_of_findIdx?_eq_some _ hif
      have hi_props := (findIdx?_eq_some_iff _ xs i).mp hif
      cases htail : (xs.drop (i + 1)).filter (fun u ↦ decide (u ∈ q.1)) with
      | nil =>
        left
        exact ⟨hM, i, hi, by rw [hcons, htail]⟩
      | cons z zs =>
        right
        have hxi_mem : xs[i]'hi ∈ q.1 := of_decide_eq_true hi_props.2.1
        have hq2_sub : q.2 ⊆ ys.toFinset ∩ commonNeigh G {xs[i]'hi} :=
          Finset.subset_inter hM.crossing.right_subset
            (fun b hb ↦ mem_commonNeigh.mpr fun a ha ↦ by
              rw [Finset.mem_singleton.mp ha]
              exact (hM.crossing.biclique.complete _ hxi_mem b hb).symm)
        obtain ⟨I, hq2I, hImis⟩ :=
          exists_isMaximalIndepIn_superset G hq2_sub hM.crossing.biclique.right_indep
        have hnoP : ∀ x ∈ (xs.take i).toFinset, x ∉ commonNeigh G I := by
          intro x hx hCN
          have hCN2 := commonNeigh_anti hq2I hCN
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
          have htlt : t < i := by rw [List.length_take] at ht; omega
          have hget : (xs.take i)[t] = xs[t]'(htlt.trans hi) := List.getElem_take
          rw [hget] at hCN2
          have hxX : xs[t]'(htlt.trans hi) ∈ xs.toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem _)
          have hxA : xs[t]'(htlt.trans hi) ∈ q.1 :=
            hAchar.symm ▸ Finset.mem_inter.mpr ⟨hxX, hCN2⟩
          have hfalse := hi_props.2.2 t htlt
          rw [decide_eq_true hxA] at hfalse; simp at hfalse
        obtain ⟨H, hH, hHsI, _, _, _⟩ :=
          hinit.2.2.1 i hi trivial I (hBne.mono hq2I) hImis hnoP
        refine ⟨hM, H, hH, ?_, ?_⟩
        · rw [hHsI, hcons, htail]; exact ⟨z :: zs, rfl⟩
        · rw [hHsI, hcons, htail]; intro heq; have := congrArg List.length heq; simp at this
  · rw [List.nodup_append]
    refine ⟨hinit.2.2.2.2.1, hwork.2.1, fun q hq1 r hr2 hqr ↦ ?_⟩
    subst hqr
    obtain ⟨_, i, hi, hfilt⟩ := (hinit.2.2.2.1 q).mp hq1
    obtain ⟨_, H, hH, hprefH, hneH⟩ := (hwork.1 q).mp hr2
    obtain ⟨_, _, _, hHsI, _⟩ := hinit.1 H hH
    obtain ⟨t, ht⟩ := hprefH
    cases t with
    | nil => exact hneH (by simpa using ht)
    | cons _ _ =>
      have := congrArg List.length ht
      rw [hHsI, hfilt] at this
      simp at this
  · rw [hwork_time]
    have ht1 := hinit.2.2.2.2.2.1
    have ht2 := Nat.mul_le_mul_right costExp hexp_le
    calc initOut.time + (mcbWorklist G costExp initOut.ret.1).ret.totalExpansions * costExp
        ≤ xs.length * (ys.length * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset) +
            mcbCount G xs.toFinset ys.toFinset * xs.length * costExp :=
          Nat.add_le_add ht1 ht2
      _ = mcbCount G xs.toFinset ys.toFinset * xs.length *
            (ys.length * (costStep + 1) + costExp) := by ring
  · rw [hwork_time]
    have ht1 := hinit.2.2.2.2.2.2
    have ht2 := Nat.mul_le_mul_right costExp hexp_le
    calc initOut.time + (mcbWorklist G costExp initOut.ret.1).ret.totalExpansions * costExp
        ≤ xs.length *
              (p + (ys.length - p) * (costStep + 1) * mcbCount G xs.toFinset ys.toFinset) +
            mcbCount G xs.toFinset ys.toFinset * xs.length * costExp :=
          Nat.add_le_add ht1 ht2
      _ = xs.length * p + mcbCount G xs.toFinset ys.toFinset * xs.length *
            ((ys.length - p) * (costStep + 1) + costExp) := by ring

/-- Theorem `thm:mcb-correctness` (`main.tex:1008-1022`): `mcbRun` outputs `(A, B)` if and only if
`A × B` is a maximal crossing biclique of `(G, X, Y)`. -/
theorem mcbRun_mem_iff {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V))
    (q : Finset V × Finset V) :
    q ∈ (mcbRun G costStep costExp xs ys).ret.mcbs ↔
      IsMaximalCrossingBiclique G xs.toFinset ys.toFinset q.1 q.2 :=
  (mcbRun_full_spec costStep costExp hxs hys hXind (Nat.zero_le _) (by simp)).1 q

/-- `mcbRun` produces no duplicate maximal crossing bicliques. -/
theorem mcbRun_nodup {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V)) :
    (mcbRun G costStep costExp xs ys).ret.mcbs.Nodup :=
  (mcbRun_full_spec costStep costExp hxs hys hXind (Nat.zero_le _) (by simp)).2.1

/-- The number of bicliques output by `mcbRun` equals `mcbCount G X Y`. -/
theorem mcbRun_length {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V)) :
    (mcbRun G costStep costExp xs ys).ret.mcbs.length = mcbCount G xs.toFinset ys.toFinset := by
  rw [← List.toFinset_card_of_nodup (mcbRun_nodup costStep costExp hxs hys hXind),
    mcbCount_eq_card]
  congr 1
  ext q
  rw [List.mem_toFinset, mcbRun_mem_iff costStep costExp hxs hys hXind q, mem_mcbFinset hXind]

/-- Space complexity of `MCB` (`thm:mcb-complexity`, `main.tex:1037, 1050`): at most
`mcbCount G X Y` blueprints are simultaneously stored across all bags (`O(M * n)` space). -/
theorem mcbRun_peakBlueprints_le {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V)) :
    (mcbRun G costStep costExp xs ys).ret.peakBlueprints ≤ mcbCount G xs.toFinset ys.toFinset :=
  (mcbRun_full_spec costStep costExp hxs hys hXind (Nat.zero_le _) (by simp)).2.2.1

/-- Total non-pruned blueprint expansions in `MCB` is at most `mcbCount G X Y * |X|`. -/
theorem mcbRun_totalExpansions_le {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V)) :
    (mcbRun G costStep costExp xs ys).ret.totalExpansions ≤
      mcbCount G xs.toFinset ys.toFinset * xs.length :=
  (mcbRun_full_spec costStep costExp hxs hys hXind (Nat.zero_le _) (by simp)).2.2.2.1

/-- Time complexity of `MCB` (`thm:mcb-complexity`, `main.tex:1036`):
`time ≤ M * |X| * (|Y| * (costStep + 1) + costExp)`, giving `O(M * |X| * |Y| * m)` when
`costStep = costExp = m`. -/
theorem mcbRun_time_le {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V)) :
    (mcbRun G costStep costExp xs ys).time ≤
      mcbCount G xs.toFinset ys.toFinset * xs.length * (ys.length * (costStep + 1) + costExp) :=
  (mcbRun_full_spec costStep costExp hxs hys hXind (Nat.zero_le _) (by simp)).2.2.2.2.1

/-- Refined time complexity of `MCB` when `ys` starts with an independent prefix of length `p`
(`main.tex:953-954`):
`time ≤ |X| * p + M * |X| * ((|Y| - p) * (costStep + 1) + costExp)`. -/
theorem mcbRun_time_le_indepPrefix {G : SimpleGraph V} [DecidableRel G.Adj] (costStep costExp : ℕ)
    {xs ys : List V} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {p : ℕ} (hp : p ≤ ys.length) (hpind : G.IsIndepSet ((ys.take p).toFinset : Set V)) :
    (mcbRun G costStep costExp xs ys).time ≤
      xs.length * p + mcbCount G xs.toFinset ys.toFinset * xs.length *
        ((ys.length - p) * (costStep + 1) + costExp) :=
  (mcbRun_full_spec costStep costExp hxs hys hXind hp hpind).2.2.2.2.2

private def mcbWitnessAdj (u v : Fin 5) : Bool :=
  match u.1, v.1 with
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

private def mcbWitnessGraph : SimpleGraph (Fin 5) where
  Adj u v := mcbWitnessAdj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private local instance instDecidableRelMcbWitnessGraph : DecidableRel mcbWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (mcbWitnessAdj u v = true))

/-- Non-vacuity witness for `MCB` on a non-degenerate non-bipartite 5-vertex graph (a triangle on
`Y = {2, 3, 4}` joined to an independent set `X = {0, 1}`). -/
theorem mcb_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (xs ys : List (Fin 5)),
      xs.Nodup ∧ ys.Nodup ∧ G.IsIndepSet (xs.toFinset : Set (Fin 5)) ∧
      Disjoint xs.toFinset ys.toFinset ∧
      2 ≤ mcbCount G xs.toFinset ys.toFinset ∧
      (mcbRun G 5 5 xs ys).ret.mcbs.length = mcbCount G xs.toFinset ys.toFinset := by
  let xs : List (Fin 5) := [0, 1]
  let ys : List (Fin 5) := [2, 3, 4]
  have hxs : xs.Nodup := by decide
  have hys : ys.Nodup := by decide
  have hXind : mcbWitnessGraph.IsIndepSet (xs.toFinset : Set (Fin 5)) := by
    intro a ha b hb _ hadj
    have ha' : a = 0 ∨ a = 1 := by simpa [xs] using ha
    have hb' : b = 0 ∨ b = 1 := by simpa [xs] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> exact absurd hadj (by decide)
  have hdisj : Disjoint xs.toFinset ys.toFinset := by decide
  have hM1 : IsMaximalCrossingBiclique mcbWitnessGraph xs.toFinset ys.toFinset {0} {2} := by
    rw [isMaximalCrossingBiclique_iff hXind]
    refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro x hx y hy hxy _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact hxy (hx.trans hy.symm)
  have hM2 : IsMaximalCrossingBiclique mcbWitnessGraph xs.toFinset ys.toFinset {0, 1} {3} := by
    rw [isMaximalCrossingBiclique_iff hXind]
    refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro x hx y hy hxy _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact hxy (hx.trans hy.symm)
  have h2 : 2 ≤ mcbCount mcbWitnessGraph xs.toFinset ys.toFinset := by
    rw [mcbCount_eq_card]
    have hsub : ({({0}, {2}), ({0, 1}, {3})} : Finset (Finset (Fin 5) × Finset (Fin 5))) ⊆
        mcbFinset mcbWitnessGraph xs.toFinset ys.toFinset := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact (mem_mcbFinset hXind).mpr hM1
      · rw [Finset.mem_singleton.mp hp']; exact (mem_mcbFinset hXind).mpr hM2
    calc 2 = ({({0}, {2}), ({0, 1}, {3})} : Finset (Finset (Fin 5) × Finset (Fin 5))).card := by
            decide
      _ ≤ (mcbFinset mcbWitnessGraph xs.toFinset ys.toFinset).card := Finset.card_le_card hsub
  exact ⟨mcbWitnessGraph, inferInstance, xs, ys, hxs, hys, hXind, hdisj, h2,
    mcbRun_length 5 5 hxs hys hXind⟩

end MCBProofs

end Papers.arxiv_1810_11421

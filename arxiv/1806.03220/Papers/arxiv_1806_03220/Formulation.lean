module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Akang Wang,
   Chrysanthos E. Gounaris, "A Scenario Decomposition Algorithm for Strategic Time Window
   Assignment Vehicle Routing Problems", arXiv:1806.03220v2, https://arxiv.org/abs/1806.03220,
   DOI: https://doi.org/10.1016/j.trb.2018.09.008. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_03220.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Problem Formulation, Discrete Preprocessing, and ConVRP Equivalence

This module formalizes the structural formulation results of Sections 1, 3, and 4 of Subramanyam,
Wang, and Gounaris (`arXiv:1806.03220v2`, *Transportation Research Part B: Methodological*
117:296–317, 2018), all under standard Lean axioms:

1. **Discrete time window preprocessing** (`paper.tex:164-166`, Footnotes 1 and 2): elimination of
   dominated (contained) candidate windows, existence and uniqueness of the strictly increasing
   endpoint ordering yielding a valid `TimeWindowSet.discrete`, preservation of feasible route-set
   families and TWAVRP optimal value under dominated-window removal, and exogenous-bound shifting
   via interval clipping.
2. **Conceptual vs. joint TWAVRP formulations and attainment** (`paper.tex:224-238`,
   Eqs. (3)–(4)):
   exact equality `TwavrpProblem.conceptualOptVal = TwavrpProblem.optVal` and attainment of the
   TWAVRP optimal value whenever feasible (even with continuous time window sets).
3. **Continuous TWAVRP and arrival-time ConVRP equivalence** (`paper.tex:107-109, 243`):
   exact characterization of continuously assignable route-set families by arrival-time
   consistency and equality `TwavrpProblem.optVal = TwavrpProblem.convrpOptVal`.

## Main declarations

- `IsRawDiscreteValid`, `nonDominated`, `removeDominated`, `exists_nonDominated_ge`.
- `exists_strictMono_list_of_nonDominated`, `TimeWindowSet.ofRawFinset`,
  `TimeWindowSet.ofRawDiscrete`.
- `exists_raw_feasibleRouteSets_iff_nonDominated`, `TwavrpProblem.rawOptVal`,
  `TwavrpProblem.rawOptVal_eq_optVal`.
- `TimeWindowSet.discrete_exogWindow_bounds`, `clipWindow`, `arrivalTimeSet_clipWindow`,
  `exists_clipped_feasible_iff_exog_inter`.
- `TwavrpProblem.conceptualOptVal_eq_optVal`,
  `TwavrpProblem.exists_optimal_solution_of_feasible`, `TwavrpProblem.optVal_ne_top_iff`.
- `IsArrivalTimeConsistent`, `TwavrpProblem.convrpOptVal`,
  `exists_feasibleAssignment_iff_arrivalTimeConsistent`,
  `TwavrpProblem.optVal_eq_convrpOptVal`.

## Source correspondence

- `paper.tex` (lines 103–115, 156–248; Sections 1, 3, 3.2, and 4).

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for statement notes in later
sections.
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

/-! ### Discrete Time Window Preprocessing and Strict Ordering -/

/-- Validity predicate for a raw list of candidate discrete time windows: at least one candidate
window must be provided. -/
def IsRawDiscreteValid (raw : List (NonemptyInterval ℝ)) : Prop :=
  raw ≠ []

@[simp]
theorem isRawDiscreteValid_iff (raw : List (NonemptyInterval ℝ)) :
    IsRawDiscreteValid raw ↔ raw ≠ [] := Iff.rfl

/-- Inclusion-maximal (non-dominated) subset of a finite set of candidate time windows: windows
that are not properly contained in any other candidate window of `S`. -/
noncomputable def nonDominated (S : Finset (NonemptyInterval ℝ)) :
    Finset (NonemptyInterval ℝ) :=
  @Finset.filter _ (fun I ↦ ∀ J ∈ S, I ≤ J → I = J) (Classical.decPred _) S

@[simp]
theorem mem_nonDominated_iff {S : Finset (NonemptyInterval ℝ)} {I : NonemptyInterval ℝ} :
    I ∈ nonDominated S ↔ I ∈ S ∧ ∀ J ∈ S, I ≤ J → I = J := by
  simp [nonDominated]

theorem nonDominated_subset (S : Finset (NonemptyInterval ℝ)) :
    nonDominated S ⊆ S := fun _ hI ↦ (mem_nonDominated_iff.mp hI).1

theorem nonDominated_pairwise_not_le {S : Finset (NonemptyInterval ℝ)} :
    ∀ I ∈ nonDominated S, ∀ J ∈ nonDominated S, I ≤ J → I = J :=
  fun _ hI J hJ hle ↦ (mem_nonDominated_iff.mp hI).2 J (nonDominated_subset S hJ) hle

/-- Non-dominated candidate time windows retained from a raw candidate list. -/
noncomputable def removeDominated (raw : List (NonemptyInterval ℝ)) :
    Finset (NonemptyInterval ℝ) :=
  nonDominated (@List.toFinset _ (Classical.decEq _) raw)

@[simp]
theorem mem_removeDominated_iff {raw : List (NonemptyInterval ℝ)} {I : NonemptyInterval ℝ} :
    I ∈ removeDominated raw ↔ I ∈ raw ∧ ∀ J ∈ raw, I ≤ J → I = J := by
  simp [removeDominated]

/-- Every interval in a finite set of candidate windows is contained in some non-dominated
interval of that set. -/
theorem exists_nonDominated_ge {S : Finset (NonemptyInterval ℝ)} {I : NonemptyInterval ℝ}
    (hI : I ∈ S) : ∃ J ∈ nonDominated S, I ≤ J := by
  let T : Finset (NonemptyInterval ℝ) :=
    @Finset.filter _ (fun K ↦ I ≤ K) (Classical.decPred _) S
  have hT_ne : T.Nonempty := ⟨I, by simp [T, hI]⟩
  obtain ⟨J, hJT, hJmax⟩ := Finset.exists_max_image T (fun K ↦ K.length) hT_ne
  have hJT' : J ∈ S ∧ I ≤ J := by simpa [T] using hJT
  refine ⟨J, mem_nonDominated_iff.mpr ⟨hJT'.1, fun K hKS hJK ↦ ?_⟩, hJT'.2⟩
  have hKT : K ∈ T := by simp [T, hKS, le_trans hJT'.2 hJK]
  have hlen : K.snd - K.fst ≤ J.snd - J.fst := hJmax K hKT
  have hle' : K.fst ≤ J.fst ∧ J.snd ≤ K.snd := NonemptyInterval.le_def.mp hJK
  exact NonemptyInterval.ext (Prod.ext (by linarith) (by linarith))

theorem nonDominated_nonempty {S : Finset (NonemptyInterval ℝ)} (hS : S.Nonempty) :
    (nonDominated S).Nonempty := by
  obtain ⟨I, hI⟩ := hS
  obtain ⟨J, hJ, _⟩ := exists_nonDominated_ge hI
  exact ⟨J, hJ⟩

theorem exists_removeDominated_ge {raw : List (NonemptyInterval ℝ)} {I : NonemptyInterval ℝ}
    (hI : I ∈ raw) : ∃ J ∈ removeDominated raw, I ≤ J := by
  have hI' : I ∈ @List.toFinset _ (Classical.decEq _) raw := by simp [hI]
  exact exists_nonDominated_ge hI'

theorem removeDominated_nonempty {raw : List (NonemptyInterval ℝ)}
    (hraw : IsRawDiscreteValid raw) : (removeDominated raw).Nonempty := by
  obtain ⟨I, hI⟩ := List.exists_mem_of_ne_nil raw hraw
  obtain ⟨J, hJ, _⟩ := exists_removeDominated_ge hI
  exact ⟨J, hJ⟩

private theorem fst_eq_imp_eq_of_nonDominated {M : Finset (NonemptyInterval ℝ)}
    (hnd : ∀ I ∈ M, ∀ J ∈ M, I ≤ J → I = J) {I J : NonemptyInterval ℝ}
    (hI : I ∈ M) (hJ : J ∈ M) (hfst : I.fst = J.fst) : I = J := by
  rcases le_total I.snd J.snd with hsnd | hsnd
  · exact hnd I hI J hJ (NonemptyInterval.le_def.mpr ⟨hfst.ge, hsnd⟩)
  · exact (hnd J hJ I hI (NonemptyInterval.le_def.mpr ⟨hfst.le, hsnd⟩)).symm

private theorem fst_lt_imp_snd_lt_of_nonDominated {M : Finset (NonemptyInterval ℝ)}
    (hnd : ∀ I ∈ M, ∀ J ∈ M, I ≤ J → I = J) {I J : NonemptyInterval ℝ}
    (hI : I ∈ M) (hJ : J ∈ M) (hfst : I.fst < J.fst) : I.snd < J.snd := by
  by_contra h
  have hsnd : J.snd ≤ I.snd := le_of_not_gt h
  have hJI : J ≤ I := NonemptyInterval.le_def.mpr ⟨hfst.le, hsnd⟩
  have hEq : J = I := hnd J hJ I hI hJI
  exact hfst.ne (congrArg (fun K : NonemptyInterval ℝ ↦ K.fst) hEq.symm)

private theorem eq_of_mem_iff_pairwise_fst :
    ∀ {ws₁ ws₂ : List (NonemptyInterval ℝ)},
      (∀ I, I ∈ ws₁ ↔ I ∈ ws₂) →
      ws₁.Pairwise (fun I J ↦ I.fst < J.fst) →
      ws₂.Pairwise (fun I J ↦ I.fst < J.fst) →
      ws₁ = ws₂
  | [], [], _, _, _ => rfl
  | [], b :: _, hmem, _, _ => by
    have : b ∈ ([] : List (NonemptyInterval ℝ)) := (hmem b).mpr List.mem_cons_self
    cases this
  | a :: _, [], hmem, _, _ => by
    have : a ∈ ([] : List (NonemptyInterval ℝ)) := (hmem a).mp List.mem_cons_self
    cases this
  | a :: tl₁, b :: tl₂, hmem, hf₁, hf₂ => by
    have ha_mem : a ∈ b :: tl₂ := (hmem a).mp List.mem_cons_self
    have hb_mem : b ∈ a :: tl₁ := (hmem b).mpr List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.mp ha_mem with rfl | ha_tl₂
      · rfl
      · rcases List.mem_cons.mp hb_mem with rfl | hb_tl₁
        · rfl
        · have h1 : b.fst < a.fst := (List.pairwise_cons.mp hf₂).1 a ha_tl₂
          have h2 : a.fst < b.fst := (List.pairwise_cons.mp hf₁).1 b hb_tl₁
          linarith
    subst hab
    have htl_mem : ∀ I, I ∈ tl₁ ↔ I ∈ tl₂ := fun I ↦ by
      have ha₁ : a ∉ tl₁ := fun h ↦ ((List.pairwise_cons.mp hf₁).1 a h).ne rfl
      have ha₂ : a ∉ tl₂ := fun h ↦ ((List.pairwise_cons.mp hf₂).1 a h).ne rfl
      have h := hmem I
      simp only [List.mem_cons] at h
      constructor
      · intro hI
        exact (h.mp (Or.inr hI)).resolve_left fun heq ↦ ha₁ (heq ▸ hI)
      · intro hI
        exact (h.mpr (Or.inr hI)).resolve_left fun heq ↦ ha₂ (heq ▸ hI)
    exact congrArg (a :: ·) (eq_of_mem_iff_pairwise_fst htl_mem
      (List.pairwise_cons.mp hf₁).2 (List.pairwise_cons.mp hf₂).2)

private theorem exists_strictMono_list_aux :
    ∀ n : ℕ, ∀ M : Finset (NonemptyInterval ℝ), M.card = n →
      (∀ I ∈ M, ∀ J ∈ M, I ≤ J → I = J) →
      ∃ ws : List (NonemptyInterval ℝ),
        (∀ I, I ∈ ws ↔ I ∈ M) ∧
        ws.Pairwise (fun I J ↦ I.fst < J.fst) ∧
        ws.Pairwise (fun I J ↦ I.snd < J.snd)
  | 0, M, hcard, _ => by
    have hM : M = ∅ := Finset.card_eq_zero.mp hcard
    subst hM
    exact ⟨[], by simp, List.Pairwise.nil, List.Pairwise.nil⟩
  | n + 1, M, hcard, hnd => by
    classical
    have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haM, hamin⟩ := Finset.exists_max_image M (fun I ↦ -I.fst) hM_ne
    let M' : Finset (NonemptyInterval ℝ) := M.erase a
    have hcard' : M'.card = n := by
      change (M.erase a).card = n
      rw [Finset.card_erase_of_mem haM, hcard]
      rfl
    have hnd' : ∀ I ∈ M', ∀ J ∈ M', I ≤ J → I = J :=
      fun I hI J hJ hle ↦ hnd I (Finset.mem_of_mem_erase hI) J (Finset.mem_of_mem_erase hJ) hle
    obtain ⟨tl, htl_mem, htl_fst, htl_snd⟩ := exists_strictMono_list_aux n M' hcard' hnd'
    have hlt_fst : ∀ J ∈ tl, a.fst < J.fst := by
      intro J hJ
      have hJ' : J ∈ M' := (htl_mem J).mp hJ
      have hJM : J ∈ M := Finset.mem_of_mem_erase hJ'
      have hne : J ≠ a := (Finset.mem_erase.mp hJ').1
      have hle : a.fst ≤ J.fst := by linarith [hamin J hJM]
      have hne_fst : a.fst ≠ J.fst := fun heq ↦
        hne (fst_eq_imp_eq_of_nonDominated hnd haM hJM heq).symm
      exact lt_of_le_of_ne hle hne_fst
    refine ⟨a :: tl, fun I ↦ ?_, List.pairwise_cons.mpr ⟨hlt_fst, htl_fst⟩,
      List.pairwise_cons.mpr ⟨fun J hJ ↦ ?_, htl_snd⟩⟩
    · rw [List.mem_cons, htl_mem]
      constructor
      · rintro (rfl | hI)
        · exact haM
        · exact Finset.mem_of_mem_erase hI
      · intro hI
        by_cases hIa : I = a
        · exact Or.inl hIa
        · exact Or.inr (Finset.mem_erase.mpr ⟨hIa, hI⟩)
    · exact fst_lt_imp_snd_lt_of_nonDominated hnd haM
        (Finset.mem_of_mem_erase ((htl_mem J).mp hJ)) (hlt_fst J hJ)

/-- Every nonempty finite set of pairwise non-contained intervals admits a unique listing whose
lower endpoints and upper endpoints are both strictly increasing. -/
theorem exists_strictMono_list_of_nonDominated {M : Finset (NonemptyInterval ℝ)}
    (hM : M.Nonempty) (hnd : ∀ I ∈ M, ∀ J ∈ M, I ≤ J → I = J) :
    ∃! ws : List (NonemptyInterval ℝ),
      ws ≠ [] ∧ (∀ I, I ∈ ws ↔ I ∈ M) ∧
      ws.Pairwise (fun I J ↦ I.fst < J.fst) ∧
      ws.Pairwise (fun I J ↦ I.snd < J.snd) := by
  obtain ⟨ws, hmem, hfst, hsnd⟩ := exists_strictMono_list_aux M.card M rfl hnd
  have hne : ws ≠ [] := by
    obtain ⟨I, hI⟩ := hM
    intro hnil
    subst hnil
    exact List.not_mem_nil ((hmem I).mpr hI)
  refine ⟨ws, ⟨hne, hmem, hfst, hsnd⟩, ?_⟩
  rintro ws' ⟨_, hmem', hfst', _⟩
  exact eq_of_mem_iff_pairwise_fst (fun I ↦ (hmem' I).trans (hmem I).symm) hfst' hfst

/-- Canonical discrete `TimeWindowSet` constructed from a nonempty finite set of raw candidate
windows by removing dominated intervals and ordering the surviving windows strictly. -/
noncomputable def TimeWindowSet.ofRawFinset (S : Finset (NonemptyInterval ℝ))
    (hS : S.Nonempty) : TimeWindowSet :=
  let h := exists_strictMono_list_of_nonDominated (nonDominated_nonempty hS)
    nonDominated_pairwise_not_le
  TimeWindowSet.discrete h.choose h.choose_spec.1.1 h.choose_spec.1.2.2.1
    h.choose_spec.1.2.2.2

@[simp]
theorem TimeWindowSet.mem_ofRawFinset_iff {S : Finset (NonemptyInterval ℝ)} (hS : S.Nonempty)
    {I : NonemptyInterval ℝ} :
    I ∈ TimeWindowSet.ofRawFinset S hS ↔ I ∈ nonDominated S := by
  unfold TimeWindowSet.ofRawFinset
  exact (exists_strictMono_list_of_nonDominated (nonDominated_nonempty hS)
    nonDominated_pairwise_not_le).choose_spec.1.2.1 I

/-- Canonical discrete `TimeWindowSet` constructed from a valid raw candidate list. -/
noncomputable def TimeWindowSet.ofRawDiscrete (raw : List (NonemptyInterval ℝ))
    (hraw : IsRawDiscreteValid raw) : TimeWindowSet :=
  TimeWindowSet.ofRawFinset (@List.toFinset _ (Classical.decEq _) raw) (by
    obtain ⟨I, hI⟩ := List.exists_mem_of_ne_nil raw hraw
    exact ⟨I, by simp [hI]⟩)

@[simp]
theorem TimeWindowSet.mem_ofRawDiscrete_iff {raw : List (NonemptyInterval ℝ)}
    (hraw : IsRawDiscreteValid raw) {I : NonemptyInterval ℝ} :
    I ∈ TimeWindowSet.ofRawDiscrete raw hraw ↔ I ∈ removeDominated raw := by
  simp [TimeWindowSet.ofRawDiscrete, removeDominated]

/-- Replacing every customer's raw finite candidate window set by its non-dominated subset
preserves the exact collection of achievable scenario route-set families. -/
theorem exists_raw_feasibleRouteSets_iff_nonDominated {C S : Type*} [Fintype S]
    (raw : C → Finset (NonemptyInterval ℝ)) (P : TwavrpProblem C S)
    (hwin : ∀ i I, I ∈ P.windows i ↔ I ∈ nonDominated (raw i))
    (R : S → List (List C)) :
    (∃ τ : C → NonemptyInterval ℝ,
      (∀ i, τ i ∈ raw i) ∧ ∀ s, R s ∈ feasibleRouteSets (P.scenarios s) τ) ↔
    ∃ τ : C → NonemptyInterval ℝ, P.IsFeasibleSolution τ R := by
  constructor
  · rintro ⟨τ, hτ, hR⟩
    have hex : ∀ i, ∃ J ∈ nonDominated (raw i), τ i ≤ J :=
      fun i ↦ exists_nonDominated_ge (hτ i)
    let τ' : C → NonemptyInterval ℝ := fun i ↦ (hex i).choose
    have hτ'_mem : ∀ i, τ' i ∈ P.windows i :=
      fun i ↦ (hwin i (τ' i)).mpr (hex i).choose_spec.1
    have hle : τ ≤ τ' := fun i ↦ (hex i).choose_spec.2
    exact ⟨τ', hτ'_mem, fun s ↦ feasibleRouteSets_mono (P.scenarios s) hle (hR s)⟩
  · rintro ⟨τ, hτ, hR⟩
    exact ⟨τ, fun i ↦ nonDominated_subset (raw i) ((hwin i (τ i)).mp (hτ i)), hR⟩

/-- TWAVRP optimal value over raw (possibly dominated) finite candidate time window sets. -/
noncomputable def TwavrpProblem.rawOptVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (raw : C → Finset (NonemptyInterval ℝ)) : EReal :=
  sInf { v : EReal | ∃ τ R, (∀ i, τ i ∈ raw i) ∧
    (∀ s, R s ∈ feasibleRouteSets (P.scenarios s) τ) ∧
    v = (expectedRoutingCost P R : EReal) }

/-- Removing dominated candidate time windows for every customer preserves the TWAVRP optimal
objective value. -/
theorem TwavrpProblem.rawOptVal_eq_optVal {C S : Type*} [Fintype S]
    (raw : C → Finset (NonemptyInterval ℝ)) (P : TwavrpProblem C S)
    (hwin : ∀ i I, I ∈ P.windows i ↔ I ∈ nonDominated (raw i)) :
    P.rawOptVal raw = P.optVal := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨τ, R, hsol, rfl⟩
    obtain ⟨τ', hτ', hR'⟩ :=
      (exists_raw_feasibleRouteSets_iff_nonDominated raw P hwin R).mpr ⟨τ, hsol⟩
    exact sInf_le ⟨τ', R, hτ', hR', rfl⟩
  · rintro _ ⟨τ, R, hτ, hR, rfl⟩
    obtain ⟨τ', hsol⟩ :=
      (exists_raw_feasibleRouteSets_iff_nonDominated raw P hwin R).mp ⟨τ, hτ, hR⟩
    exact P.optVal_le_of_feasible hsol

/-! ### Exogenous-Bound Shifting for Discrete Candidate Windows -/

/-- For a discrete time window set, the exogenous lower endpoint equals the first candidate's
lower endpoint and attains the minimum over all candidates, while the exogenous upper endpoint
equals the last candidate's upper endpoint and attains the maximum over all candidates. -/
theorem TimeWindowSet.discrete_exogWindow_bounds {ws : List (NonemptyInterval ℝ)}
    (hne : ws ≠ []) (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    let tw := TimeWindowSet.discrete ws hne hf hs
    tw.exogWindow.fst = (ws.head hne).fst ∧
    tw.exogWindow.snd = (ws.getLast hne).snd ∧
    (∀ I ∈ tw, tw.exogWindow.fst ≤ I.fst ∧ I.snd ≤ tw.exogWindow.snd) ∧
    (∃ I ∈ tw, I.fst = tw.exogWindow.fst) ∧
    (∃ I ∈ tw, I.snd = tw.exogWindow.snd) := by
  refine ⟨rfl, rfl, ?_, ⟨ws.head hne, List.head_mem hne, rfl⟩,
    ⟨ws.getLast hne, List.getLast_mem hne, rfl⟩⟩
  intro I hI
  exact NonemptyInterval.le_def.mp (TimeWindowSet.le_exogWindow_of_mem hI)

/-- Intersection of a candidate interval `I` with an overlapping exogenous time window `E`,
shifting `I.fst` forward to `E.fst` when `I.fst < E.fst` and `I.snd` backward to `E.snd`
when `E.snd < I.snd`. -/
def clipWindow (E I : NonemptyInterval ℝ) (h : max E.fst I.fst ≤ min E.snd I.snd) :
    NonemptyInterval ℝ :=
  ⟨(max E.fst I.fst, min E.snd I.snd), h⟩

@[simp]
theorem clipWindow_fst (E I : NonemptyInterval ℝ) (h : max E.fst I.fst ≤ min E.snd I.snd) :
    (clipWindow E I h).fst = max E.fst I.fst := rfl

@[simp]
theorem clipWindow_snd (E I : NonemptyInterval ℝ) (h : max E.fst I.fst ≤ min E.snd I.snd) :
    (clipWindow E I h).snd = min E.snd I.snd := rfl

@[simp]
theorem mem_clipWindow_iff (E I : NonemptyInterval ℝ) (h : max E.fst I.fst ≤ min E.snd I.snd)
    (x : ℝ) : x ∈ clipWindow E I h ↔ x ∈ E ∧ x ∈ I := by
  change max E.fst I.fst ≤ x ∧ x ≤ min E.snd I.snd ↔
    (E.fst ≤ x ∧ x ≤ E.snd) ∧ (I.fst ≤ x ∧ x ≤ I.snd)
  simp only [max_le_iff, le_min_iff]
  tauto

theorem clipWindow_le_left (E I : NonemptyInterval ℝ) (h : max E.fst I.fst ≤ min E.snd I.snd) :
    clipWindow E I h ≤ E :=
  NonemptyInterval.le_def.mpr ⟨le_max_left _ _, min_le_left _ _⟩

theorem clipWindow_le_right (E I : NonemptyInterval ℝ) (h : max E.fst I.fst ≤ min E.snd I.snd) :
    clipWindow E I h ≤ I :=
  NonemptyInterval.le_def.mpr ⟨le_max_right _ _, min_le_right _ _⟩

/-- Intersecting each customer's candidate time window with an overlapping exogenous bound `E i`
yields the exact same arrival-time feasible set as enforcing both `τ` and `E`. -/
theorem arrivalTimeSet_clipWindow {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (E τ : C → NonemptyInterval ℝ)
    (hover : ∀ i, max (E i).fst (τ i).fst ≤ min (E i).snd (τ i).snd) :
    arrivalTimeSet θ R (fun i ↦ clipWindow (E i) (τ i) (hover i)) =
      arrivalTimeSet θ R τ ∩ { a : C → ℝ | ∀ i, a i ∈ E i } := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_arrivalTimeSet_iff, mem_clipWindow_iff]
  constructor
  · rintro ⟨h0, hclip, hroute⟩
    exact ⟨⟨h0, fun i ↦ (hclip i).2, hroute⟩, fun i ↦ (hclip i).1⟩
  · rintro ⟨⟨h0, hτ, hroute⟩, hE⟩
    exact ⟨h0, fun i ↦ ⟨hE i, hτ i⟩, hroute⟩

/-- If a candidate window `τ i` does not overlap the exogenous bound `E i` for some customer `i`,
then no arrival-time vector satisfies both `τ` and `E`. -/
theorem arrivalTimeSet_inter_exog_eq_empty_of_disjoint {C : Type*} (θ : RoutingNetwork C)
    (R : List (List C)) (E τ : C → NonemptyInterval ℝ) {i : C}
    (hdisj : ¬ max (E i).fst (τ i).fst ≤ min (E i).snd (τ i).snd) :
    arrivalTimeSet θ R τ ∩ { a : C → ℝ | ∀ j, a j ∈ E j } = ∅ := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    mem_arrivalTimeSet_iff]
  rintro ⟨⟨_, hτ, _⟩, hE⟩
  have hE' : (E i).fst ≤ a i ∧ a i ≤ (E i).snd := hE i
  have hτ' : (τ i).fst ≤ a i ∧ a i ≤ (τ i).snd := hτ i
  exact hdisj (le_trans (max_le hE'.1 hτ'.1) (le_min hE'.2 hτ'.2))

/-- Clipping every candidate window in a finite set `raw` to an exogenous window `E` (retaining
overlapping windows), discarding dominated clipped windows, and shifting `E` to the resulting
`exogWindow` preserves the union of achievable arrival times. -/
theorem exists_clipped_feasible_iff_exog_inter {E : NonemptyInterval ℝ}
    {raw clipped : Finset (NonemptyInterval ℝ)} (hclip_ne : clipped.Nonempty)
    (hclip : ∀ J, J ∈ clipped ↔ ∃ (I : NonemptyInterval ℝ) (_ : I ∈ raw)
      (h : max E.fst I.fst ≤ min E.snd I.snd), J = clipWindow E I h) :
    let tw := TimeWindowSet.ofRawFinset clipped hclip_ne
    tw.exogWindow ≤ E ∧
    ∀ x : ℝ, (∃ I ∈ raw, x ∈ E ∧ x ∈ I) ↔ (∃ J ∈ tw, x ∈ J) := by
  intro tw
  have hle_E : ∀ J ∈ tw, J ≤ E := by
    intro J hJ
    have hJ' : J ∈ clipped :=
      nonDominated_subset clipped ((TimeWindowSet.mem_ofRawFinset_iff hclip_ne).mp hJ)
    rcases (hclip J).mp hJ' with ⟨I, _, h, rfl⟩
    exact clipWindow_le_left E I h
  constructor
  · let h := exists_strictMono_list_of_nonDominated (nonDominated_nonempty hclip_ne)
      nonDominated_pairwise_not_le
    have hhead : h.choose.head h.choose_spec.1.1 ∈ tw := List.head_mem h.choose_spec.1.1
    have hlast : h.choose.getLast h.choose_spec.1.1 ∈ tw := List.getLast_mem h.choose_spec.1.1
    exact NonemptyInterval.le_def.mpr
      ⟨(NonemptyInterval.le_def.mp (hle_E _ hhead)).1,
       (NonemptyInterval.le_def.mp (hle_E _ hlast)).2⟩
  · intro x
    constructor
    · rintro ⟨I, hI, hxE, hxI⟩
      have hover : max E.fst I.fst ≤ min E.snd I.snd := by
        have hE' : E.fst ≤ x ∧ x ≤ E.snd := hxE
        have hI' : I.fst ≤ x ∧ x ≤ I.snd := hxI
        exact le_trans (max_le hE'.1 hI'.1) (le_min hE'.2 hI'.2)
      have hc : clipWindow E I hover ∈ clipped := (hclip _).mpr ⟨I, hI, hover, rfl⟩
      obtain ⟨J, hJnd, hle⟩ := exists_nonDominated_ge hc
      refine ⟨J, (TimeWindowSet.mem_ofRawFinset_iff hclip_ne).mpr hJnd, ?_⟩
      exact (NonemptyInterval.coe_subset_coe.mpr hle)
        ((mem_clipWindow_iff E I hover x).mpr ⟨hxE, hxI⟩)
    · rintro ⟨J, hJ, hxJ⟩
      have hJ' : J ∈ clipped :=
        nonDominated_subset clipped ((TimeWindowSet.mem_ofRawFinset_iff hclip_ne).mp hJ)
      rcases (hclip J).mp hJ' with ⟨I, hI, hover, rfl⟩
      exact ⟨I, hI, (mem_clipWindow_iff E I hover x).mp hxJ⟩

/-! ### Equivalence of Conceptual and Joint TWAVRP Formulations and Attainment -/

private theorem ereal_coe_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : EReal) = ∑ i ∈ t, (f i : EReal) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem ereal_finset_sum_nonneg {ι : Type*} (t : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ t, 0 ≤ f i) : 0 ≤ ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem ereal_finset_sum_le_sum {ι : Type*} (t : Finset ι) {f g : ι → EReal}
    (h : ∀ i ∈ t, f i ≤ g i) : ∑ i ∈ t, f i ≤ ∑ i ∈ t, g i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem ereal_finset_sum_eq_top_of_mem_top {ι : Type*} (t : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ t, 0 ≤ f i) {i₀ : ι} (hi₀ : i₀ ∈ t) (htop : f i₀ = ⊤) :
    ∑ i ∈ t, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase t f hi₀, htop]
  have hrest_nonneg : 0 ≤ ∑ i ∈ t.erase i₀, f i :=
    ereal_finset_sum_nonneg (t.erase i₀) fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  have hne_bot : ∑ i ∈ t.erase i₀, f i ≠ ⊥ := by
    intro hbot
    rw [hbot] at hrest_nonneg
    exact not_le_of_gt (EReal.bot_lt_coe 0) hrest_nonneg
  exact EReal.top_add_of_ne_bot hne_bot

private theorem ereal_coe_mul_le_coe_mul {c : ℝ} (hc : 0 < c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  cases x with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hc]
    exact bot_le
  | top =>
    have hy : y = ⊤ := top_unique hxy
    subst hy
    exact le_rfl
  | coe a =>
    cases y with
    | bot => exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe a))
    | top =>
      rw [EReal.coe_mul_top_of_pos hc]
      exact le_top
    | coe b =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) hc.le

private theorem coe_expectedRoutingCost {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) :
    (expectedRoutingCost P R : EReal) =
      ∑ s : S, (P.prob s : EReal) * (routeSetCost (P.scenarios s) (R s) : EReal) :=
  (ereal_coe_finset_sum Finset.univ
    (fun s ↦ P.prob s * routeSetCost (P.scenarios s) (R s))).trans
    (Finset.sum_congr rfl fun _ _ ↦ EReal.coe_mul _ _)

/-- The conceptual two-stage optimal value is always bounded above by the joint optimal value. -/
theorem TwavrpProblem.conceptualOptVal_le_optVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) : P.conceptualOptVal ≤ P.optVal := by
  apply le_sInf
  rintro _ ⟨τ, R, hsol, rfl⟩
  have hmem : (∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ) ∈
      { v : EReal | ∃ τ', P.IsFeasibleAssignment τ' ∧
        v = ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ' } :=
    ⟨τ, hsol.1, rfl⟩
  refine le_trans (sInf_le hmem) ?_
  rw [coe_expectedRoutingCost]
  exact ereal_finset_sum_le_sum Finset.univ fun s _ ↦
    ereal_coe_mul_le_coe_mul (P.prob_pos s) (vrptwOptVal_le_of_mem (hsol.2 s))

/-- Equivalence of the conceptual two-stage stochastic TWAVRP formulation and the joint
deterministic-equivalent TWAVRP formulation for finite customer and scenario sets. -/
theorem TwavrpProblem.conceptualOptVal_eq_optVal {C S : Type*} [Finite C] [Fintype S]
    (P : TwavrpProblem C S) : P.conceptualOptVal = P.optVal := by
  refine le_antisymm P.conceptualOptVal_le_optVal ?_
  apply le_sInf
  rintro _ ⟨τ, hτ, rfl⟩
  by_cases hall : ∀ s : S, (feasibleRouteSets (P.scenarios s) τ).Nonempty
  · have hopt : ∀ s : S, ∃ r ∈ feasibleRouteSets (P.scenarios s) τ,
        vrptwOptVal (P.scenarios s) τ = (routeSetCost (P.scenarios s) r : EReal) :=
      fun s ↦ exists_optimal_routeSet (P.scenarios s) τ (hall s)
    let R : S → List (List C) := fun s ↦ (hopt s).choose
    have hsol : P.IsFeasibleSolution τ R := ⟨hτ, fun s ↦ (hopt s).choose_spec.1⟩
    have hEq : (∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ) =
        (expectedRoutingCost P R : EReal) := by
      rw [coe_expectedRoutingCost]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [(hopt s).choose_spec.2]
    rw [hEq]
    exact P.optVal_le_of_feasible hsol
  · push Not at hall
    rcases hall with ⟨s₀, hs₀⟩
    have htop : (P.prob s₀ : EReal) * vrptwOptVal (P.scenarios s₀) τ = ⊤ := by
      rw [vrptwOptVal_eq_top_of_empty hs₀, EReal.coe_mul_top_of_pos (P.prob_pos s₀)]
    have hnonneg : ∀ s ∈ (Finset.univ : Finset S),
        0 ≤ (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ := fun s _ ↦
      EReal.mul_nonneg (EReal.coe_nonneg.mpr (P.prob_pos s).le) (vrptwOptVal_nonneg _ _)
    rw [ereal_finset_sum_eq_top_of_mem_top Finset.univ hnonneg (Finset.mem_univ s₀) htop]
    exact le_top

/-- For finite customer and scenario sets, the collection of scenario route-set families
participating in feasible TWAVRP solutions is finite. -/
theorem TwavrpProblem.finite_feasibleRouteSetFamilies {C S : Type*} [Finite C] [Fintype S]
    (P : TwavrpProblem C S) :
    { R : S → List (List C) | ∃ τ, P.IsFeasibleSolution τ R }.Finite := by
  have hpi : { R : S → List (List C) | ∀ s, IsRouteSetFor (P.scenarios s) (R s) }.Finite :=
    Set.Finite.pi' fun s ↦ finite_isRouteSetFor (P.scenarios s)
  exact hpi.subset fun R ⟨_, hsol⟩ s ↦ (hsol.2 s).1

/-- Attainment of the TWAVRP optimal objective value: whenever a feasible solution exists,
`P.optVal` is attained by an optimal feasible solution `(τ⋆, R⋆)`, even when feasible time
window sets are continuous. -/
theorem TwavrpProblem.exists_optimal_solution_of_feasible {C S : Type*} [Finite C] [Fintype S]
    (P : TwavrpProblem C S) (hfeas : ∃ τ R, P.IsFeasibleSolution τ R) :
    ∃ τ R, P.IsFeasibleSolution τ R ∧ P.optVal = (expectedRoutingCost P R : EReal) := by
  let F : Set (S → List (List C)) := { R | ∃ τ, P.IsFeasibleSolution τ R }
  have hF_fin : F.Finite := P.finite_feasibleRouteSetFamilies
  let V : Set EReal := (fun R ↦ (expectedRoutingCost P R : EReal)) '' F
  have hV_fin : V.Finite := hF_fin.image _
  have hV_ne : V.Nonempty := by
    rcases hfeas with ⟨τ, R, hsol⟩
    exact ⟨(expectedRoutingCost P R : EReal), R, ⟨τ, hsol⟩, rfl⟩
  let s := hV_fin.toFinset
  have hs : s.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
  have hmin_mem : s.min' hs ∈ V := hV_fin.mem_toFinset.mp (Finset.min'_mem s hs)
  rcases hmin_mem with ⟨R, ⟨τ, hsol⟩, hReq⟩
  refine ⟨τ, R, hsol, le_antisymm (P.optVal_le_of_feasible hsol) ?_⟩
  apply le_sInf
  rintro v ⟨τ', R', hsol', rfl⟩
  have hvV : (expectedRoutingCost P R' : EReal) ∈ V := ⟨R', ⟨τ', hsol'⟩, rfl⟩
  exact hReq.le.trans (Finset.min'_le s _ (hV_fin.mem_toFinset.mpr hvV))

/-- A TWAVRP instance has finite optimal value if and only if it admits a feasible solution. -/
theorem TwavrpProblem.optVal_ne_top_iff {C S : Type*} [Finite C] [Fintype S]
    (P : TwavrpProblem C S) :
    P.optVal ≠ ⊤ ↔ ∃ τ R, P.IsFeasibleSolution τ R := by
  constructor
  · intro hne
    by_contra hnot
    apply hne
    refine top_unique (le_sInf ?_)
    rintro _ ⟨τ, R, hsol, _⟩
    exact (hnot ⟨τ, R, hsol⟩).elim
  · intro hfeas
    obtain ⟨_, R, _, hEq⟩ := P.exists_optimal_solution_of_feasible hfeas
    rw [hEq]
    exact EReal.coe_ne_top _

/-- Whenever a TWAVRP instance is feasible, the conceptual optimal value is attained by a
feasible endogenous time window assignment. -/
theorem TwavrpProblem.exists_optimal_assignment_of_feasible {C S : Type*} [Finite C] [Fintype S]
    (P : TwavrpProblem C S) (hfeas : ∃ τ R, P.IsFeasibleSolution τ R) :
    ∃ τ, P.IsFeasibleAssignment τ ∧
      P.conceptualOptVal = ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ := by
  obtain ⟨τ, R, hsol, hopt⟩ := P.exists_optimal_solution_of_feasible hfeas
  refine ⟨τ, hsol.1, le_antisymm (sInf_le ⟨τ, hsol.1, rfl⟩) ?_⟩
  rw [P.conceptualOptVal_eq_optVal, hopt, coe_expectedRoutingCost]
  exact ereal_finset_sum_le_sum Finset.univ fun s _ ↦
    ereal_coe_mul_le_coe_mul (P.prob_pos s) (vrptwOptVal_le_of_mem (hsol.2 s))

/-! ### Equivalence of Continuous TWAVRP and Arrival-Time ConVRP -/

/-- Arrival-time consistency predicate for a scenario family of route sets: there exist scenario
arrival-time vectors feasible under the exogenous time windows whose pairwise arrival-time
differential at each customer `i` does not exceed `(P.windows i).maxWidth`. -/
def IsArrivalTimeConsistent {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) : Prop :=
  ∃ a : S → C → ℝ,
    (∀ s, a s ∈ arrivalTimeSet (P.scenarios s) (R s) P.exogWindows) ∧
    ∀ i s₁ s₂, a s₁ i - a s₂ i ≤ (P.windows i).maxWidth

theorem isArrivalTimeConsistent_iff {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) :
    IsArrivalTimeConsistent P R ↔
      ∃ a : S → C → ℝ,
        (∀ s, a s ∈ arrivalTimeSet (P.scenarios s) (R s) P.exogWindows) ∧
        ∀ i s₁ s₂, a s₁ i - a s₂ i ≤ (P.windows i).maxWidth := Iff.rfl

/-- Optimal objective value of the arrival-time Consistent Vehicle Routing Problem (ConVRP)
associated with a TWAVRP instance, in `EReal` (`⊤` when infeasible). -/
noncomputable def TwavrpProblem.convrpOptVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) : EReal :=
  sInf { v : EReal | ∃ R, (∀ s, IsRouteSetFor (P.scenarios s) (R s)) ∧
    IsArrivalTimeConsistent P R ∧ v = (expectedRoutingCost P R : EReal) }

theorem TwavrpProblem.convrpOptVal_le_of_consistent {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) {R : S → List (List C)}
    (hR : ∀ s, IsRouteSetFor (P.scenarios s) (R s)) (hcons : IsArrivalTimeConsistent P R) :
    P.convrpOptVal ≤ (expectedRoutingCost P R : EReal) :=
  sInf_le ⟨R, hR, hcons, rfl⟩

/-- Every feasible TWAVRP solution yields an arrival-time consistent route-set family (for both
continuous and discrete time window sets). -/
theorem TwavrpProblem.isArrivalTimeConsistent_of_isFeasibleSolution {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) {τ : C → NonemptyInterval ℝ} {R : S → List (List C)}
    (h : P.IsFeasibleSolution τ R) : IsArrivalTimeConsistent P R := by
  have hex : ∀ s : S, ∃ a, a ∈ arrivalTimeSet (P.scenarios s) (R s) τ :=
    fun s ↦ (h.2 s).2
  let a : S → C → ℝ := fun s ↦ (hex s).choose
  have ha : ∀ s, a s ∈ arrivalTimeSet (P.scenarios s) (R s) τ :=
    fun s ↦ (hex s).choose_spec
  refine ⟨a, fun s ↦ arrivalTimeSet_mono (P.scenarios s) (R s)
    (P.le_exogWindows_of_feasible h.1) (ha s), fun i s₁ s₂ ↦ ?_⟩
  have h1 : a s₁ i ≤ (τ i).snd := ((ha s₁).2.1 i).2
  have h2 : (τ i).fst ≤ a s₂ i := ((ha s₂).2.1 i).1
  have hlen : (τ i).snd - (τ i).fst ≤ (P.windows i).maxWidth :=
    TimeWindowSet.length_le_maxWidth (h.1 i)
  linarith

/-- The arrival-time ConVRP optimal value is always a lower bound on the TWAVRP optimal value. -/
theorem TwavrpProblem.convrpOptVal_le_optVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) : P.convrpOptVal ≤ P.optVal := by
  apply le_sInf
  rintro _ ⟨τ, R, hsol, rfl⟩
  exact P.convrpOptVal_le_of_consistent (fun s ↦ (hsol.2 s).1)
    (P.isArrivalTimeConsistent_of_isFeasibleSolution hsol)

/-- In the continuous setting, a route-set family admits a feasible endogenous time window
assignment if and only if it is arrival-time consistent with respect to the exogenous time
windows and maximum window widths. -/
theorem exists_feasibleAssignment_iff_arrivalTimeConsistent {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (hcont : ∀ i, (P.windows i).IsContinuous)
    {R : S → List (List C)} (hR : ∀ s, IsRouteSetFor (P.scenarios s) (R s)) :
    (∃ τ, P.IsFeasibleSolution τ R) ↔ IsArrivalTimeConsistent P R := by
  constructor
  · rintro ⟨τ, hsol⟩
    exact P.isArrivalTimeConsistent_of_isFeasibleSolution hsol
  · rintro ⟨a, ha, hdiff⟩
    have hS_ne : (Finset.univ : Finset S).Nonempty := by
      obtain ⟨s₀⟩ := P.nonempty_scenarios
      exact ⟨s₀, Finset.mem_univ s₀⟩
    have hex : ∀ i : C, ∃ I ∈ P.windows i, ∀ s : S, a s i ∈ I := by
      intro i
      have hci : (P.windows i).IsContinuous := hcont i
      cases hwi : P.windows i with
      | discrete ws hne hf hs =>
        rw [hwi] at hci
        exact False.elim hci
      | continuous exog w hw hle =>
        obtain ⟨s_min, _, hs_min⟩ :=
          Finset.exists_max_image (Finset.univ : Finset S) (fun s ↦ -a s i) hS_ne
        let y : ℝ := min (a s_min i) (exog.snd - w)
        let I : NonemptyInterval ℝ := ⟨(y, y + w), by linarith⟩
        have ha_exog : ∀ s : S, exog.fst ≤ a s i ∧ a s i ≤ exog.snd := by
          intro s
          have hmem : a s i ∈ P.exogWindows i := (ha s).2.1 i
          rw [TwavrpProblem.exogWindows_apply, hwi, TimeWindowSet.exogWindow_continuous] at hmem
          exact hmem
        have hI_mem : I ∈ TimeWindowSet.continuous exog w hw hle := by
          rw [TimeWindowSet.mem_continuous_iff_exists]
          have hlen : w ≤ exog.snd - exog.fst := hle
          exact ⟨y, le_min (ha_exog s_min).1 (by linarith), min_le_right _ _, rfl, rfl⟩
        refine ⟨I, hI_mem, fun s ↦ ?_⟩
        have hmin_le : a s_min i ≤ a s i := by linarith [hs_min s (Finset.mem_univ s)]
        have hdiff_s : a s i - a s_min i ≤ w := by
          have hd := hdiff i s s_min
          rw [hwi, TimeWindowSet.maxWidth_continuous] at hd
          exact hd
        have hupper : a s i ≤ y + w := by
          rcases min_cases (a s_min i) (exog.snd - w) with ⟨hy, _⟩ | ⟨hy, _⟩
          · dsimp only [y]
            linarith
          · dsimp only [y]
            linarith [(ha_exog s).2]
        exact ⟨le_trans (min_le_left _ _) hmin_le, hupper⟩
    let τ : C → NonemptyInterval ℝ := fun i ↦ (hex i).choose
    refine ⟨τ, fun i ↦ (hex i).choose_spec.1, fun s ↦ ⟨hR s, a s, ?_⟩⟩
    exact ⟨(ha s).1, fun i ↦ (hex i).choose_spec.2 s, (ha s).2.2⟩

/-- Equivalence of continuous TWAVRP and arrival-time ConVRP optimal objective values. -/
theorem TwavrpProblem.optVal_eq_convrpOptVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (hcont : ∀ i, (P.windows i).IsContinuous) :
    P.optVal = P.convrpOptVal := by
  refine le_antisymm (le_sInf ?_) P.convrpOptVal_le_optVal
  rintro _ ⟨R, hR, hcons, rfl⟩
  obtain ⟨τ, hsol⟩ :=
    (exists_feasibleAssignment_iff_arrivalTimeConsistent P hcont hR).mpr hcons
  exact P.optVal_le_of_feasible hsol

end Papers.arxiv_1806_03220

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02160.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Generic Frontier-Based Search Builders and Diagram Stepping (`arXiv:1804.02160`)

This module implements the generic breadth-first frontier-based search (`FBS`) constructions
of Section 2.4 (`main.tex:177-226`) for both ZDDs (`fbsBuildZDD`) and TDDs (`fbsBuildTDD`) with
automatic node merging by configuration state, together with deterministic single-level stepping
(`zddStep`, `zddRunFrom`, `tddStep`, `tddRunFrom`) for arbitrary ZDDs and TDDs.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

universe u

/-! ### Generic BFS Frontier-Based Search for ZDDs (`Sec. 2.4`) -/

section FBSZDD

variable {m : ℕ} {S : Type u} [DecidableEq S]

/-- The set of reachable states at level `k` (`0 ≤ k ≤ m`) in breadth-first ZDD frontier-based
search with node merging (`Sec. 2.4`, `main.tex:189-214`). -/
def fbsLevelZDD (init : S) (step : Fin m → S → Bool → Option S) : ℕ → Finset S
  | 0 => {init}
  | k + 1 =>
    if h : k < m then
      (fbsLevelZDD init step k).biUnion fun s ↦
        (match step ⟨k, h⟩ s false with | none => ∅ | some s' => {s'}) ∪
        (match step ⟨k, h⟩ s true with | none => ∅ | some s' => {s'})
    else ∅

theorem mem_fbsLevelZDD_zero (init : S) (step : Fin m → S → Bool → Option S) :
    init ∈ fbsLevelZDD init step 0 := by
  simp [fbsLevelZDD]

theorem fbsLevelZDD_zero (init : S) (step : Fin m → S → Bool → Option S) :
    fbsLevelZDD init step 0 = {init} := by rfl

theorem mem_fbsLevelZDD_succ_iff {init : S} {step : Fin m → S → Bool → Option S}
    {k : ℕ} (hk : k < m) {s' : S} :
    s' ∈ fbsLevelZDD init step (k + 1) ↔
      ∃ s ∈ fbsLevelZDD init step k, ∃ b : Bool, step ⟨k, hk⟩ s b = some s' := by
  rw [fbsLevelZDD]
  simp only [hk, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨s, hs, h0 | h1⟩
    · cases h : step ⟨k, hk⟩ s false with
      | none => simp [h] at h0
      | some t =>
        simp only [h, Finset.mem_singleton] at h0
        exact ⟨s, hs, false, h0 ▸ h⟩
    · cases h : step ⟨k, hk⟩ s true with
      | none => simp [h] at h1
      | some t =>
        simp only [h, Finset.mem_singleton] at h1
        exact ⟨s, hs, true, h1 ▸ h⟩
  · rintro ⟨s, hs, b, hb⟩
    refine ⟨s, hs, ?_⟩
    cases b
    · left; simp [hb]
    · right; simp [hb]

theorem mem_fbsLevelZDD_succ {init : S} {step : Fin m → S → Bool → Option S}
    {i : Fin m} {s s' : S} {b : Bool}
    (hs : s ∈ fbsLevelZDD init step i.1) (hstep : step i s b = some s') :
    s' ∈ fbsLevelZDD init step (i.1 + 1) := by
  rw [fbsLevelZDD]
  split_ifs with h
  · refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
    cases b
    · exact Finset.mem_union_left _ (by simp [hstep])
    · exact Finset.mem_union_right _ (by simp [hstep])
  · exact absurd i.2 h

/-- Inductive invariant preservation for `fbsLevelZDD`. -/
theorem fbsLevelZDD_invariant {init : S} {step : Fin m → S → Bool → Option S}
    (Inv : ℕ → S → Prop) (hinit : Inv 0 init)
    (hstep : ∀ (i : Fin m) (s : S) (b : Bool) (s' : S),
      Inv i.1 s → step i s b = some s' → Inv (i.1 + 1) s') :
    ∀ k s, s ∈ fbsLevelZDD init step k → Inv k s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [fbsLevelZDD, Finset.mem_singleton] at hs
    exact hs ▸ hinit
  | succ k ih =>
    intro s hs
    rw [fbsLevelZDD] at hs
    split_ifs at hs with hk
    · rcases Finset.mem_biUnion.mp hs with ⟨s₀, hs₀, hmem⟩
      have hInv0 : Inv k s₀ := ih s₀ hs₀
      rcases Finset.mem_union.mp hmem with h0 | h1
      · cases h : step ⟨k, hk⟩ s₀ false with
        | none => simp [h] at h0
        | some t =>
          simp only [h, Finset.mem_singleton] at h0
          exact h0 ▸ hstep ⟨k, hk⟩ s₀ false t hInv0 h
      · cases h : step ⟨k, hk⟩ s₀ true with
        | none => simp [h] at h1
        | some t =>
          simp only [h, Finset.mem_singleton] at h1
          exact h1 ▸ hstep ⟨k, hk⟩ s₀ true t hInv0 h
    · exact absurd hs (Finset.notMem_empty s)

/-- Sequential execution of `step` from level `k` and state `s` along the indicator of `A`. -/
def fbsRunZDDFrom (step : Fin m → S → Bool → Option S)
    (k : ℕ) (s : S) (A : Finset (Fin m)) : Option S :=
  if h : k < m then
    match step ⟨k, h⟩ s (decide (⟨k, h⟩ ∈ A)) with
    | none => none
    | some s' => fbsRunZDDFrom step (k + 1) s' A
  else some s
termination_by m - k

omit [DecidableEq S] in
theorem fbsRunZDDFrom_of_lt (step : Fin m → S → Bool → Option S)
    {k : ℕ} (hk : k < m) (s : S) (A : Finset (Fin m)) :
    fbsRunZDDFrom step k s A =
      match step ⟨k, hk⟩ s (decide (⟨k, hk⟩ ∈ A)) with
      | none => none
      | some s' => fbsRunZDDFrom step (k + 1) s' A := by
  rw [fbsRunZDDFrom]
  simp only [hk, ↓reduceDIte]
  rfl

omit [DecidableEq S] in
theorem fbsRunZDDFrom_of_ge (step : Fin m → S → Bool → Option S)
    {k : ℕ} (hk : ¬ k < m) (s : S) (A : Finset (Fin m)) :
    fbsRunZDDFrom step k s A = some s := by
  rw [fbsRunZDDFrom]
  simp only [hk, ↓reduceDIte]

/-- Node type of the ZDD constructed by `fbsBuildZDD`. -/
abbrev FBSZDDNode (init : S) (step : Fin m → S → Bool → Option S) : Type u :=
  Σ i : Fin m, {s : S // s ∈ fbsLevelZDD init step i.1}

/-- Transition target of a node in `fbsBuildZDD`. -/
@[expose] def fbsZDDChild (init : S) (step : Fin m → S → Bool → Option S)
    (α : FBSZDDNode init step) (b : Bool) : DDNode (FBSZDDNode init step) :=
  match h : step α.1 α.2.1 b with
  | none => .bot
  | some s' =>
    if hlt : α.1.1 + 1 < m then
      .nonTerm ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelZDD_succ α.2.2 h⟩⟩
    else .top

theorem fbsZDDChild_lt (init : S) (step : Fin m → S → Bool → Option S)
    (α : FBSZDDNode init step) (b : Bool) :
    (α.1 : WithTop (Fin m)) < fullLabel Sigma.fst (fbsZDDChild init step α b) := by
  unfold fbsZDDChild
  split
  · simp
  · split_ifs with hlt
    · rw [fullLabel_nonTerm, WithTop.coe_lt_coe]
      exact Fin.lt_def.mpr (Nat.lt_succ_self α.1.1)
    · simp

/-- Construct the ZDD generated by breadth-first frontier-based search (`Sec. 2.4`,
`main.tex:189-214`) with automatic node merging by configuration state. -/
@[expose] def fbsBuildZDD (init : S) (step : Fin m → S → Bool → Option S) (acceptEmpty : Bool) :
    ZDD.{u} m where
  Node := FBSZDDNode init step
  fintypeNode := inferInstance
  decEqNode := inferInstance
  label := Sigma.fst
  lo α := fbsZDDChild init step α false
  hi α := fbsZDDChild init step α true
  root :=
    if h : 0 < m then
      .nonTerm ⟨⟨0, h⟩, ⟨init, mem_fbsLevelZDD_zero init step⟩⟩
    else if acceptEmpty then .top else .bot
  lo_lt α := fbsZDDChild_lt init step α false
  hi_lt α := fbsZDDChild_lt init step α true

private theorem fbsBuildZDD_lo_of_none {init : S} {step : Fin m → S → Bool → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildZDD init step acceptEmpty).Node}
    (h : step α.1 α.2.1 false = none) :
    (fbsBuildZDD init step acceptEmpty).lo α = .bot := by
  change fbsZDDChild init step α false = .bot
  unfold fbsZDDChild
  split
  · rfl
  · rename_i s' hs'; rw [h] at hs'; cases hs'

private theorem fbsBuildZDD_hi_of_none {init : S} {step : Fin m → S → Bool → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildZDD init step acceptEmpty).Node}
    (h : step α.1 α.2.1 true = none) :
    (fbsBuildZDD init step acceptEmpty).hi α = .bot := by
  change fbsZDDChild init step α true = .bot
  unfold fbsZDDChild
  split
  · rfl
  · rename_i s' hs'; rw [h] at hs'; cases hs'

private theorem fbsBuildZDD_lo_of_some {init : S} {step : Fin m → S → Bool → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildZDD init step acceptEmpty).Node} {s' : S}
    (h : step α.1 α.2.1 false = some s') :
    (fbsBuildZDD init step acceptEmpty).lo α =
      if hlt : α.1.1 + 1 < m then
        .nonTerm (⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelZDD_succ α.2.2 h⟩⟩ :
          (fbsBuildZDD init step acceptEmpty).Node)
      else .top := by
  change fbsZDDChild init step α false = _
  unfold fbsZDDChild
  split
  · rename_i hs'; rw [h] at hs'; cases hs'
  · rename_i s'' hs'
    rw [h] at hs'; injection hs' with heq; subst heq; rfl

private theorem fbsBuildZDD_hi_of_some {init : S} {step : Fin m → S → Bool → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildZDD init step acceptEmpty).Node} {s' : S}
    (h : step α.1 α.2.1 true = some s') :
    (fbsBuildZDD init step acceptEmpty).hi α =
      if hlt : α.1.1 + 1 < m then
        .nonTerm (⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelZDD_succ α.2.2 h⟩⟩ :
          (fbsBuildZDD init step acceptEmpty).Node)
      else .top := by
  change fbsZDDChild init step α true = _
  unfold fbsZDDChild
  split
  · rename_i hs'; rw [h] at hs'; cases hs'
  · rename_i s'' hs'
    rw [h] at hs'; injection hs' with heq; subst heq; rfl

private theorem fbsRunZDDFrom_erase {T : Type u} (step : Fin m → T → Bool → Option T)
    (i : Fin m) (A : Finset (Fin m)) :
    ∀ k, i.1 + 1 ≤ k → ∀ t : T,
      fbsRunZDDFrom step k t (A.erase i) = fbsRunZDDFrom step k t A := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ihd =>
    intro hk t
    rw [fbsRunZDDFrom, fbsRunZDDFrom]
    split_ifs with hkm
    · have hne : (⟨k, hkm⟩ : Fin m) ≠ i := by
        intro heq
        have hv : k = i.1 := congrArg Fin.val heq
        omega
      have hmem : (⟨k, hkm⟩ : Fin m) ∈ A.erase i ↔ (⟨k, hkm⟩ : Fin m) ∈ A := by
        simp [Finset.mem_erase, hne]
      simp only [hmem]
      cases step ⟨k, hkm⟩ t (decide (⟨k, hkm⟩ ∈ A)) with
      | none => rfl
      | some t' => exact ihd (m - (k + 1)) (by omega) (k + 1) rfl (by omega) t'
    · rfl

private theorem fbsBuildZDD_acceptPath_iff (init : S) (step : Fin m → S → Bool → Option S)
    (acceptEmpty : Bool) :
    ∀ (r : ℕ) (α : (fbsBuildZDD init step acceptEmpty).Node) (_ : m - α.1.1 = r)
      (A : Finset (Fin m)), (∀ j ∈ A, α.1.1 ≤ j.1) →
      ((fbsBuildZDD init step acceptEmpty).AcceptPath (.nonTerm α) A ↔
        (fbsRunZDDFrom step α.1.1 α.2.1 A).isSome) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro α hs A hA
    rw [ZDD.acceptPath_nonTerm_iff, fbsRunZDDFrom]
    have hlab : (fbsBuildZDD init step acceptEmpty).label α = α.1 := rfl
    rw [hlab]
    split_ifs with hi_lt
    · by_cases hiA : α.1 ∈ A
      · simp only [hiA, not_true_eq_false, false_and, true_and, false_or, decide_true]
        cases hstep : step α.1 α.2.1 true with
        | none =>
          rw [fbsBuildZDD_hi_of_none hstep]
          simp [ZDD.acceptPath_bot_iff]
        | some s' =>
          rw [fbsBuildZDD_hi_of_some hstep]
          dsimp only
          split_ifs with hlt
          · have hA' : ∀ j ∈ A.erase α.1, α.1.1 + 1 ≤ j.1 := by
              intro j hj
              have hne : j ≠ α.1 := (Finset.mem_erase.mp hj).1
              have hle : α.1.1 ≤ j.1 := hA j (Finset.mem_of_mem_erase hj)
              have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
              omega
            rw [← fbsRunZDDFrom_erase step α.1 A (α.1.1 + 1) le_rfl s']
            let β : (fbsBuildZDD init step acceptEmpty).Node :=
              ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelZDD_succ α.2.2 hstep⟩⟩
            exact ih (m - (α.1.1 + 1)) (by omega) β rfl (A.erase α.1) hA'
          · rw [ZDD.acceptPath_top_iff, fbsRunZDDFrom]
            simp only [hlt, ↓reduceDIte, Option.isSome_some, iff_true]
            ext j
            simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
            intro hne hjA
            have hle := hA j hjA
            have hjlt := j.2
            have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
            omega
      · simp only [hiA, not_false_eq_true, true_and, false_and, or_false, decide_false]
        cases hstep : step α.1 α.2.1 false with
        | none =>
          rw [fbsBuildZDD_lo_of_none hstep]
          simp [ZDD.acceptPath_bot_iff]
        | some s' =>
          rw [fbsBuildZDD_lo_of_some hstep]
          dsimp only
          split_ifs with hlt
          · have hA' : ∀ j ∈ A, α.1.1 + 1 ≤ j.1 := by
              intro j hj
              have hle := hA j hj
              have hne : j ≠ α.1 := fun h ↦ hiA (h ▸ hj)
              have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
              omega
            let β : (fbsBuildZDD init step acceptEmpty).Node :=
              ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelZDD_succ α.2.2 hstep⟩⟩
            exact ih (m - (α.1.1 + 1)) (by omega) β rfl A hA'
          · rw [ZDD.acceptPath_top_iff, fbsRunZDDFrom]
            simp only [hlt, ↓reduceDIte, Option.isSome_some, iff_true]
            ext j
            simp only [Finset.notMem_empty, iff_false]
            intro hjA
            have hle := hA j hjA
            have hjlt := j.2
            have hne : j ≠ α.1 := fun h ↦ hiA (h ▸ hjA)
            have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
            omega
    · exact absurd α.1.2 hi_lt

/-- Exact family characterization of `fbsBuildZDD` (`Sec. 2.4`). -/
theorem fbsBuildZDD_mem_family_iff (init : S) (step : Fin m → S → Bool → Option S)
    (acceptEmpty : Bool) (A : Finset (Fin m)) :
    A ∈ (fbsBuildZDD init step acceptEmpty).family ↔
      if 0 < m then (fbsRunZDDFrom step 0 init A).isSome else acceptEmpty = true := by
  rw [ZDD.mem_family_iff]
  change (fbsBuildZDD init step acceptEmpty).AcceptPath
    (if h : 0 < m then
      .nonTerm ⟨⟨0, h⟩, ⟨init, mem_fbsLevelZDD_zero init step⟩⟩
    else if acceptEmpty then .top else .bot) A ↔ _
  split_ifs with hm hacc
  · let α₀ : (fbsBuildZDD init step acceptEmpty).Node :=
      ⟨⟨0, hm⟩, ⟨init, mem_fbsLevelZDD_zero init step⟩⟩
    exact fbsBuildZDD_acceptPath_iff init step acceptEmpty m α₀ rfl A (fun _ _ ↦ Nat.zero_le _)
  · rw [ZDD.acceptPath_top_iff]
    have hAe : A = ∅ := by
      ext j
      exact absurd j.2 (by omega)
    simp [hAe, hacc]
  · rw [ZDD.acceptPath_bot_iff]
    simp [hacc]

/-- Level-node cardinality of `fbsBuildZDD` equals `(fbsLevelZDD init step i.1).card`. -/
theorem fbsBuildZDD_card_levelNodes (init : S) (step : Fin m → S → Bool → Option S)
    (acceptEmpty : Bool) (i : Fin m) :
    ((fbsBuildZDD init step acceptEmpty).levelNodes i).card =
      (fbsLevelZDD init step i.1).card := by
  have heq :
      ((fbsBuildZDD init step acceptEmpty).levelNodes i).card =
      Fintype.card {s : S // s ∈ fbsLevelZDD init step i.1} := by
    refine Finset.card_bij
      (fun (α : FBSZDDNode init step)
          (hα : α ∈ (fbsBuildZDD init step acceptEmpty).levelNodes i) ↦
        (⟨α.2.1, by
          have hl : α.1 = i := ZDD.mem_levelNodes.mp hα
          exact hl ▸ α.2.2⟩ : {s : S // s ∈ fbsLevelZDD init step i.1}))
      (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_
    · intro α₁ h₁ α₂ h₂ heq
      have hl₁ : α₁.1 = i := ZDD.mem_levelNodes.mp h₁
      have hl₂ : α₂.1 = i := ZDD.mem_levelNodes.mp h₂
      cases α₁ with | mk i₁ s₁ =>
      cases α₂ with | mk i₂ s₂ =>
      dsimp only at hl₁ hl₂ heq
      subst hl₁; subst hl₂
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Subtype.val heq)))
    · intro s _
      exact ⟨⟨i, s⟩, ZDD.mem_levelNodes.mpr rfl, rfl⟩
  rw [heq, Fintype.card_coe]

/-- Width upper bound for `fbsBuildZDD`. -/
theorem fbsBuildZDD_width_le (init : S) (step : Fin m → S → Bool → Option S)
    (acceptEmpty : Bool) {B : ℕ}
    (hB : ∀ i : Fin m, (fbsLevelZDD init step i.1).card ≤ B) :
    (fbsBuildZDD init step acceptEmpty).width ≤ B := by
  rw [ZDD.width_le_iff]
  intro i
  rw [fbsBuildZDD_card_levelNodes]
  exact hB i

/-- Leveled root property of `fbsBuildZDD`. -/
theorem fbsBuildZDD_root_label (init : S) (step : Fin m → S → Bool → Option S)
    (acceptEmpty : Bool) (h : 0 < m) (α : (fbsBuildZDD init step acceptEmpty).Node)
    (hroot : (fbsBuildZDD init step acceptEmpty).root = .nonTerm α) :
    (fbsBuildZDD init step acceptEmpty).label α = ⟨0, h⟩ := by
  change (if h' : 0 < m then
    DDNode.nonTerm ⟨⟨0, h'⟩, ⟨init, mem_fbsLevelZDD_zero init step⟩⟩
    else if acceptEmpty then .top else .bot) = .nonTerm α at hroot
  simp only [h, ↓reduceDIte] at hroot
  injection hroot with hα
  subst hα; rfl

/-- Leveled arc property of `fbsBuildZDD`. -/
theorem fbsBuildZDD_child_label (init : S) (step : Fin m → S → Bool → Option S)
    (acceptEmpty : Bool) (α β : (fbsBuildZDD init step acceptEmpty).Node)
    (hch : (fbsBuildZDD init step acceptEmpty).lo α = .nonTerm β ∨
           (fbsBuildZDD init step acceptEmpty).hi α = .nonTerm β) :
    ((fbsBuildZDD init step acceptEmpty).label β).1 =
      ((fbsBuildZDD init step acceptEmpty).label α).1 + 1 := by
  rcases hch with h | h <;>
  · change fbsZDDChild init step α _ = .nonTerm β at h
    unfold fbsZDDChild at h
    split at h
    · cases h
    · split_ifs at h with hlt
      injection h with hβ; subst hβ; rfl

end FBSZDD

/-! ### Generic BFS Frontier-Based Search for TDDs (`Sec. 2.4, 3.3`) -/

section FBSTDD

variable {m : ℕ} {S : Type u} [DecidableEq S]

/-- The set of reachable states at level `k` (`0 ≤ k ≤ m`) in breadth-first TDD frontier-based
search with node merging (`Sec. 2.4, 3.3`). -/
def fbsLevelTDD (init : S) (step : Fin m → S → EdgeSign → Option S) : ℕ → Finset S
  | 0 => {init}
  | k + 1 =>
    if h : k < m then
      (fbsLevelTDD init step k).biUnion fun s ↦
        (match step ⟨k, h⟩ s .zero with | none => ∅ | some s' => {s'}) ∪
        (match step ⟨k, h⟩ s .pos with | none => ∅ | some s' => {s'}) ∪
        (match step ⟨k, h⟩ s .neg with | none => ∅ | some s' => {s'})
    else ∅

theorem mem_fbsLevelTDD_zero (init : S) (step : Fin m → S → EdgeSign → Option S) :
    init ∈ fbsLevelTDD init step 0 := by
  simp [fbsLevelTDD]

theorem fbsLevelTDD_zero (init : S) (step : Fin m → S → EdgeSign → Option S) :
    fbsLevelTDD init step 0 = {init} := by rfl

theorem mem_fbsLevelTDD_succ_iff {init : S} {step : Fin m → S → EdgeSign → Option S}
    {k : ℕ} (hk : k < m) {s' : S} :
    s' ∈ fbsLevelTDD init step (k + 1) ↔
      ∃ s ∈ fbsLevelTDD init step k, ∃ sg : EdgeSign, step ⟨k, hk⟩ s sg = some s' := by
  rw [fbsLevelTDD]
  simp only [hk, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨s, hs, (h0 | h1) | h2⟩
    · cases h : step ⟨k, hk⟩ s .zero with
      | none => simp [h] at h0
      | some t => simp only [h, Finset.mem_singleton] at h0; exact ⟨s, hs, .zero, h0 ▸ h⟩
    · cases h : step ⟨k, hk⟩ s .pos with
      | none => simp [h] at h1
      | some t => simp only [h, Finset.mem_singleton] at h1; exact ⟨s, hs, .pos, h1 ▸ h⟩
    · cases h : step ⟨k, hk⟩ s .neg with
      | none => simp [h] at h2
      | some t => simp only [h, Finset.mem_singleton] at h2; exact ⟨s, hs, .neg, h2 ▸ h⟩
  · rintro ⟨s, hs, sg, hsg⟩
    refine ⟨s, hs, ?_⟩
    cases sg
    · left; left; simp [hsg]
    · left; right; simp [hsg]
    · right; simp [hsg]

theorem mem_fbsLevelTDD_succ {init : S} {step : Fin m → S → EdgeSign → Option S}
    {i : Fin m} {s s' : S} {sg : EdgeSign}
    (hs : s ∈ fbsLevelTDD init step i.1) (hstep : step i s sg = some s') :
    s' ∈ fbsLevelTDD init step (i.1 + 1) := by
  rw [fbsLevelTDD]
  split_ifs with h
  · refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
    cases sg
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hstep]))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hstep]))
    · exact Finset.mem_union_right _ (by simp [hstep])
  · exact absurd i.2 h

/-- Inductive invariant preservation for `fbsLevelTDD`. -/
theorem fbsLevelTDD_invariant {init : S} {step : Fin m → S → EdgeSign → Option S}
    (Inv : ℕ → S → Prop) (hinit : Inv 0 init)
    (hstep : ∀ (i : Fin m) (s : S) (sg : EdgeSign) (s' : S),
      Inv i.1 s → step i s sg = some s' → Inv (i.1 + 1) s') :
    ∀ k s, s ∈ fbsLevelTDD init step k → Inv k s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [fbsLevelTDD, Finset.mem_singleton] at hs
    exact hs ▸ hinit
  | succ k ih =>
    intro s hs
    rw [fbsLevelTDD] at hs
    split_ifs at hs with hk
    · rcases Finset.mem_biUnion.mp hs with ⟨s₀, hs₀, hmem⟩
      have hInv0 : Inv k s₀ := ih s₀ hs₀
      rcases Finset.mem_union.mp hmem with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · cases h : step ⟨k, hk⟩ s₀ .zero with
          | none => simp [h] at h0
          | some t =>
            simp only [h, Finset.mem_singleton] at h0
            exact h0 ▸ hstep ⟨k, hk⟩ s₀ .zero t hInv0 h
        · cases h : step ⟨k, hk⟩ s₀ .pos with
          | none => simp [h] at h1
          | some t =>
            simp only [h, Finset.mem_singleton] at h1
            exact h1 ▸ hstep ⟨k, hk⟩ s₀ .pos t hInv0 h
      · cases h : step ⟨k, hk⟩ s₀ .neg with
        | none => simp [h] at h2
        | some t =>
          simp only [h, Finset.mem_singleton] at h2
          exact h2 ▸ hstep ⟨k, hk⟩ s₀ .neg t hInv0 h
    · exact absurd hs (Finset.notMem_empty s)

/-- Sequential execution of ternary `step` from level `k` and state `s` along `T.signOf`. -/
def fbsRunTDDFrom (step : Fin m → S → EdgeSign → Option S)
    (k : ℕ) (s : S) (T : SignedSet (Fin m)) : Option S :=
  if h : k < m then
    match step ⟨k, h⟩ s (T.signOf ⟨k, h⟩) with
    | none => none
    | some s' => fbsRunTDDFrom step (k + 1) s' T
  else some s
termination_by m - k

omit [DecidableEq S] in
theorem fbsRunTDDFrom_of_lt (step : Fin m → S → EdgeSign → Option S)
    {k : ℕ} (hk : k < m) (s : S) (T : SignedSet (Fin m)) :
    fbsRunTDDFrom step k s T =
      match step ⟨k, hk⟩ s (T.signOf ⟨k, hk⟩) with
      | none => none
      | some s' => fbsRunTDDFrom step (k + 1) s' T := by
  rw [fbsRunTDDFrom]
  simp only [hk, ↓reduceDIte]
  rfl

omit [DecidableEq S] in
theorem fbsRunTDDFrom_of_ge (step : Fin m → S → EdgeSign → Option S)
    {k : ℕ} (hk : ¬ k < m) (s : S) (T : SignedSet (Fin m)) :
    fbsRunTDDFrom step k s T = some s := by
  rw [fbsRunTDDFrom]
  simp only [hk, ↓reduceDIte]

/-- Node type of the TDD constructed by `fbsBuildTDD`. -/
abbrev FBSTDDNode (init : S) (step : Fin m → S → EdgeSign → Option S) : Type u :=
  Σ i : Fin m, {s : S // s ∈ fbsLevelTDD init step i.1}

/-- Transition target of a node in `fbsBuildTDD`. -/
@[expose] def fbsTDDChild (init : S) (step : Fin m → S → EdgeSign → Option S)
    (α : FBSTDDNode init step) (sg : EdgeSign) : DDNode (FBSTDDNode init step) :=
  match h : step α.1 α.2.1 sg with
  | none => .bot
  | some s' =>
    if hlt : α.1.1 + 1 < m then
      .nonTerm ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 h⟩⟩
    else .top

theorem fbsTDDChild_lt (init : S) (step : Fin m → S → EdgeSign → Option S)
    (α : FBSTDDNode init step) (sg : EdgeSign) :
    (α.1 : WithTop (Fin m)) < fullLabel Sigma.fst (fbsTDDChild init step α sg) := by
  unfold fbsTDDChild
  split
  · simp
  · split_ifs with hlt
    · rw [fullLabel_nonTerm, WithTop.coe_lt_coe]
      exact Fin.lt_def.mpr (Nat.lt_succ_self α.1.1)
    · simp

/-- Construct the TDD generated by breadth-first frontier-based search (`Sec. 2.4, 3.3`)
with automatic node merging by configuration state. -/
@[expose] def fbsBuildTDD (init : S) (step : Fin m → S → EdgeSign → Option S) (acceptEmpty : Bool) :
    TDD.{u} m where
  Node := FBSTDDNode init step
  fintypeNode := inferInstance
  decEqNode := inferInstance
  label := Sigma.fst
  zeroChild α := fbsTDDChild init step α .zero
  posChild α := fbsTDDChild init step α .pos
  negChild α := fbsTDDChild init step α .neg
  root :=
    if h : 0 < m then
      .nonTerm ⟨⟨0, h⟩, ⟨init, mem_fbsLevelTDD_zero init step⟩⟩
    else if acceptEmpty then .top else .bot
  zero_lt α := fbsTDDChild_lt init step α .zero
  pos_lt α := fbsTDDChild_lt init step α .pos
  neg_lt α := fbsTDDChild_lt init step α .neg

private theorem fbsBuildTDD_zero_of_none {init : S} {step : Fin m → S → EdgeSign → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildTDD init step acceptEmpty).Node}
    (h : step α.1 α.2.1 .zero = none) :
    (fbsBuildTDD init step acceptEmpty).zeroChild α = .bot := by
  change fbsTDDChild init step α .zero = .bot
  unfold fbsTDDChild; split
  · rfl
  · rename_i s' hs'; rw [h] at hs'; cases hs'

private theorem fbsBuildTDD_pos_of_none {init : S} {step : Fin m → S → EdgeSign → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildTDD init step acceptEmpty).Node}
    (h : step α.1 α.2.1 .pos = none) :
    (fbsBuildTDD init step acceptEmpty).posChild α = .bot := by
  change fbsTDDChild init step α .pos = .bot
  unfold fbsTDDChild; split
  · rfl
  · rename_i s' hs'; rw [h] at hs'; cases hs'

private theorem fbsBuildTDD_neg_of_none {init : S} {step : Fin m → S → EdgeSign → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildTDD init step acceptEmpty).Node}
    (h : step α.1 α.2.1 .neg = none) :
    (fbsBuildTDD init step acceptEmpty).negChild α = .bot := by
  change fbsTDDChild init step α .neg = .bot
  unfold fbsTDDChild; split
  · rfl
  · rename_i s' hs'; rw [h] at hs'; cases hs'

private theorem fbsBuildTDD_zero_of_some {init : S} {step : Fin m → S → EdgeSign → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildTDD init step acceptEmpty).Node} {s' : S}
    (h : step α.1 α.2.1 .zero = some s') :
    (fbsBuildTDD init step acceptEmpty).zeroChild α =
      if hlt : α.1.1 + 1 < m then
        .nonTerm (⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 h⟩⟩ :
          (fbsBuildTDD init step acceptEmpty).Node)
      else .top := by
  change fbsTDDChild init step α .zero = _
  unfold fbsTDDChild; split
  · rename_i hs'; rw [h] at hs'; cases hs'
  · rename_i s'' hs'; rw [h] at hs'; injection hs' with heq; subst heq; rfl

private theorem fbsBuildTDD_pos_of_some {init : S} {step : Fin m → S → EdgeSign → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildTDD init step acceptEmpty).Node} {s' : S}
    (h : step α.1 α.2.1 .pos = some s') :
    (fbsBuildTDD init step acceptEmpty).posChild α =
      if hlt : α.1.1 + 1 < m then
        .nonTerm (⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 h⟩⟩ :
          (fbsBuildTDD init step acceptEmpty).Node)
      else .top := by
  change fbsTDDChild init step α .pos = _
  unfold fbsTDDChild; split
  · rename_i hs'; rw [h] at hs'; cases hs'
  · rename_i s'' hs'; rw [h] at hs'; injection hs' with heq; subst heq; rfl

private theorem fbsBuildTDD_neg_of_some {init : S} {step : Fin m → S → EdgeSign → Option S}
    {acceptEmpty : Bool} {α : (fbsBuildTDD init step acceptEmpty).Node} {s' : S}
    (h : step α.1 α.2.1 .neg = some s') :
    (fbsBuildTDD init step acceptEmpty).negChild α =
      if hlt : α.1.1 + 1 < m then
        .nonTerm (⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 h⟩⟩ :
          (fbsBuildTDD init step acceptEmpty).Node)
      else .top := by
  change fbsTDDChild init step α .neg = _
  unfold fbsTDDChild; split
  · rename_i hs'; rw [h] at hs'; cases hs'
  · rename_i s'' hs'; rw [h] at hs'; injection hs' with heq; subst heq; rfl

private theorem fbsRunTDDFrom_erase {T : Type u} (step : Fin m → T → EdgeSign → Option T)
    (i : Fin m) (X : SignedSet (Fin m)) :
    ∀ k, i.1 + 1 ≤ k → ∀ t : T,
      fbsRunTDDFrom step k t (X.erase i) = fbsRunTDDFrom step k t X := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ihd =>
    intro hk t
    rw [fbsRunTDDFrom, fbsRunTDDFrom]
    split_ifs with hkm
    · have hne : (⟨k, hkm⟩ : Fin m) ≠ i := by
        intro heq
        have hv : k = i.1 := congrArg Fin.val heq
        omega
      have hsign : (X.erase i).signOf ⟨k, hkm⟩ = X.signOf ⟨k, hkm⟩ := by
        cases h : X.signOf ⟨k, hkm⟩
        · exact SignedSet.signOf_eq_zero.mpr (by
            have := SignedSet.signOf_eq_zero.mp h
            simp only [SignedSet.mem_abs, SignedSet.pos_erase, SignedSet.neg_erase,
              Finset.mem_erase, ne_eq, hne, not_false_eq_true, true_and]
            simpa [SignedSet.mem_abs] using this)
        · exact SignedSet.signOf_eq_pos.mpr (by
            have := SignedSet.signOf_eq_pos.mp h; simp [hne, this])
        · exact SignedSet.signOf_eq_neg.mpr (by
            have := SignedSet.signOf_eq_neg.mp h; simp [hne, this])
      rw [hsign]
      cases step ⟨k, hkm⟩ t (X.signOf ⟨k, hkm⟩) with
      | none => rfl
      | some t' => exact ihd (m - (k + 1)) (by omega) (k + 1) rfl (by omega) t'
    · rfl

private theorem fbsBuildTDD_acceptPath_iff (init : S) (step : Fin m → S → EdgeSign → Option S)
    (acceptEmpty : Bool) :
    ∀ (r : ℕ) (α : (fbsBuildTDD init step acceptEmpty).Node) (_ : m - α.1.1 = r)
      (X : SignedSet (Fin m)), (∀ j ∈ X.abs, α.1.1 ≤ j.1) →
      ((fbsBuildTDD init step acceptEmpty).AcceptPath (.nonTerm α) X ↔
        (fbsRunTDDFrom step α.1.1 α.2.1 X).isSome) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro α hs X hX
    rw [TDD.acceptPath_nonTerm_iff, fbsRunTDDFrom]
    have hlab : (fbsBuildTDD init step acceptEmpty).label α = α.1 := rfl
    rw [hlab]
    split_ifs with hi_lt
    · have hX_erase_ge : ∀ j ∈ (X.erase α.1).abs, α.1.1 + 1 ≤ j.1 := by
        intro j hj
        rw [SignedSet.mem_abs, SignedSet.pos_erase, SignedSet.neg_erase,
          Finset.mem_erase, Finset.mem_erase] at hj
        rcases hj with ⟨hne, hjp⟩ | ⟨hne, hjn⟩
        · have hle := hX j (SignedSet.mem_abs.mpr (Or.inl hjp))
          have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
          omega
        · have hle := hX j (SignedSet.mem_abs.mpr (Or.inr hjn))
          have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
          omega
      have hX_erase_empty : ¬(α.1.1 + 1 < m) → X.erase α.1 = ∅ := by
        intro hnot
        ext j
        · simp only [SignedSet.pos_erase, Finset.mem_erase, SignedSet.pos_empty,
            Finset.notMem_empty, iff_false, not_and]
          intro hne hjp
          have hle := hX j (SignedSet.mem_abs.mpr (Or.inl hjp))
          have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
          have := j.2; omega
        · simp only [SignedSet.neg_erase, Finset.mem_erase, SignedSet.neg_empty,
            Finset.notMem_empty, iff_false, not_and]
          intro hne hjn
          have hle := hX j (SignedSet.mem_abs.mpr (Or.inr hjn))
          have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
          have := j.2; omega
      cases hsg : X.signOf α.1 with
      | zero =>
        have hnotabs : α.1 ∉ X.abs := SignedSet.signOf_eq_zero.mp hsg
        have hnotp : α.1 ∉ X.pos := fun h ↦ hnotabs (SignedSet.mem_abs.mpr (Or.inl h))
        have hnotn : α.1 ∉ X.neg := fun h ↦ hnotabs (SignedSet.mem_abs.mpr (Or.inr h))
        simp only [hnotabs, hnotp, hnotn, not_false_eq_true, true_and, false_and, or_false]
        cases hstep : step α.1 α.2.1 .zero with
        | none =>
          rw [fbsBuildTDD_zero_of_none hstep]
          simp [TDD.acceptPath_bot_iff]
        | some s' =>
          rw [fbsBuildTDD_zero_of_some hstep]
          dsimp only
          split_ifs with hlt
          · have hX' : ∀ j ∈ X.abs, α.1.1 + 1 ≤ j.1 := by
              intro j hj
              have hle := hX j hj
              have hne : j ≠ α.1 := fun h ↦ hnotabs (h ▸ hj)
              have hval : j.1 ≠ α.1.1 := fun h ↦ hne (Fin.ext h)
              omega
            let β : (fbsBuildTDD init step acceptEmpty).Node :=
              ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 hstep⟩⟩
            exact ih (m - (α.1.1 + 1)) (by omega) β rfl X hX'
          · rw [TDD.acceptPath_top_iff, fbsRunTDDFrom]
            simp only [hlt, ↓reduceDIte, Option.isSome_some, iff_true]
            have heq : X = X.erase α.1 := by
              ext j
              · simp [Finset.erase_eq_of_notMem hnotp]
              · simp [Finset.erase_eq_of_notMem hnotn]
            rw [heq]
            exact hX_erase_empty hlt
      | pos =>
        have hp : α.1 ∈ X.pos := SignedSet.signOf_eq_pos.mp hsg
        have habs : α.1 ∈ X.abs := SignedSet.mem_abs.mpr (Or.inl hp)
        have hnotn : α.1 ∉ X.neg := Finset.disjoint_left.mp X.disjoint_pos_neg hp
        simp only [habs, hp, hnotn, not_true_eq_false, false_and, true_and, false_or, or_false]
        cases hstep : step α.1 α.2.1 .pos with
        | none =>
          rw [fbsBuildTDD_pos_of_none hstep]
          simp [TDD.acceptPath_bot_iff]
        | some s' =>
          rw [fbsBuildTDD_pos_of_some hstep]
          dsimp only
          split_ifs with hlt
          · rw [← fbsRunTDDFrom_erase step α.1 X (α.1.1 + 1) le_rfl s']
            let β : (fbsBuildTDD init step acceptEmpty).Node :=
              ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 hstep⟩⟩
            exact ih (m - (α.1.1 + 1)) (by omega) β rfl (X.erase α.1) hX_erase_ge
          · rw [TDD.acceptPath_top_iff, fbsRunTDDFrom]
            simp [hlt, hX_erase_empty hlt]
      | neg =>
        have hn : α.1 ∈ X.neg := SignedSet.signOf_eq_neg.mp hsg
        have habs : α.1 ∈ X.abs := SignedSet.mem_abs.mpr (Or.inr hn)
        have hnotp : α.1 ∉ X.pos := Finset.disjoint_right.mp X.disjoint_pos_neg hn
        simp only [habs, hn, hnotp, not_true_eq_false, false_and, true_and, false_or]
        cases hstep : step α.1 α.2.1 .neg with
        | none =>
          rw [fbsBuildTDD_neg_of_none hstep]
          simp [TDD.acceptPath_bot_iff]
        | some s' =>
          rw [fbsBuildTDD_neg_of_some hstep]
          dsimp only
          split_ifs with hlt
          · rw [← fbsRunTDDFrom_erase step α.1 X (α.1.1 + 1) le_rfl s']
            let β : (fbsBuildTDD init step acceptEmpty).Node :=
              ⟨⟨α.1.1 + 1, hlt⟩, ⟨s', mem_fbsLevelTDD_succ α.2.2 hstep⟩⟩
            exact ih (m - (α.1.1 + 1)) (by omega) β rfl (X.erase α.1) hX_erase_ge
          · rw [TDD.acceptPath_top_iff, fbsRunTDDFrom]
            simp [hlt, hX_erase_empty hlt]
    · exact absurd α.1.2 hi_lt

/-- Exact signed-family characterization of `fbsBuildTDD` (`Sec. 2.4, 3.3`). -/
theorem fbsBuildTDD_mem_family_iff (init : S) (step : Fin m → S → EdgeSign → Option S)
    (acceptEmpty : Bool) (X : SignedSet (Fin m)) :
    X ∈ (fbsBuildTDD init step acceptEmpty).family ↔
      if 0 < m then (fbsRunTDDFrom step 0 init X).isSome else acceptEmpty = true := by
  rw [TDD.mem_family_iff]
  change (fbsBuildTDD init step acceptEmpty).AcceptPath
    (if h : 0 < m then
      .nonTerm ⟨⟨0, h⟩, ⟨init, mem_fbsLevelTDD_zero init step⟩⟩
    else if acceptEmpty then .top else .bot) X ↔ _
  split_ifs with hm hacc
  · let α₀ : (fbsBuildTDD init step acceptEmpty).Node :=
      ⟨⟨0, hm⟩, ⟨init, mem_fbsLevelTDD_zero init step⟩⟩
    exact fbsBuildTDD_acceptPath_iff init step acceptEmpty m α₀ rfl X (fun _ _ ↦ Nat.zero_le _)
  · rw [TDD.acceptPath_top_iff]
    have hXe : X = ∅ := by
      ext j
      · exact absurd j.2 (by omega)
      · exact absurd j.2 (by omega)
    simp [hXe, hacc]
  · rw [TDD.acceptPath_bot_iff]
    simp [hacc]

/-- Level-node cardinality of `fbsBuildTDD` equals `(fbsLevelTDD init step i.1).card`. -/
theorem fbsBuildTDD_card_levelNodes (init : S) (step : Fin m → S → EdgeSign → Option S)
    (acceptEmpty : Bool) (i : Fin m) :
    ((fbsBuildTDD init step acceptEmpty).levelNodes i).card =
      (fbsLevelTDD init step i.1).card := by
  have heq :
      ((fbsBuildTDD init step acceptEmpty).levelNodes i).card =
      Fintype.card {s : S // s ∈ fbsLevelTDD init step i.1} := by
    refine Finset.card_bij
      (fun (α : FBSTDDNode init step)
          (hα : α ∈ (fbsBuildTDD init step acceptEmpty).levelNodes i) ↦
        (⟨α.2.1, by
          have hl : α.1 = i := TDD.mem_levelNodes.mp hα
          exact hl ▸ α.2.2⟩ : {s : S // s ∈ fbsLevelTDD init step i.1}))
      (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_
    · intro α₁ h₁ α₂ h₂ heq
      have hl₁ : α₁.1 = i := TDD.mem_levelNodes.mp h₁
      have hl₂ : α₂.1 = i := TDD.mem_levelNodes.mp h₂
      cases α₁ with | mk i₁ s₁ =>
      cases α₂ with | mk i₂ s₂ =>
      dsimp only at hl₁ hl₂ heq
      subst hl₁; subst hl₂
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Subtype.val heq)))
    · intro s _
      exact ⟨⟨i, s⟩, TDD.mem_levelNodes.mpr rfl, rfl⟩
  rw [heq, Fintype.card_coe]

/-- Width upper bound for `fbsBuildTDD`. -/
theorem fbsBuildTDD_width_le (init : S) (step : Fin m → S → EdgeSign → Option S)
    (acceptEmpty : Bool) {B : ℕ}
    (hB : ∀ i : Fin m, (fbsLevelTDD init step i.1).card ≤ B) :
    (fbsBuildTDD init step acceptEmpty).width ≤ B := by
  rw [TDD.width_le_iff]
  intro i
  rw [fbsBuildTDD_card_levelNodes]
  exact hB i

/-- Leveled root property of `fbsBuildTDD`. -/
theorem fbsBuildTDD_root_label (init : S) (step : Fin m → S → EdgeSign → Option S)
    (acceptEmpty : Bool) (h : 0 < m) (α : (fbsBuildTDD init step acceptEmpty).Node)
    (hroot : (fbsBuildTDD init step acceptEmpty).root = .nonTerm α) :
    (fbsBuildTDD init step acceptEmpty).label α = ⟨0, h⟩ := by
  change (if h' : 0 < m then
    DDNode.nonTerm ⟨⟨0, h'⟩, ⟨init, mem_fbsLevelTDD_zero init step⟩⟩
    else if acceptEmpty then .top else .bot) = .nonTerm α at hroot
  simp only [h, ↓reduceDIte] at hroot
  injection hroot with hα
  subst hα; rfl

/-- Leveled arc property of `fbsBuildTDD`. -/
theorem fbsBuildTDD_child_label (init : S) (step : Fin m → S → EdgeSign → Option S)
    (acceptEmpty : Bool) (α β : (fbsBuildTDD init step acceptEmpty).Node)
    (hch : (fbsBuildTDD init step acceptEmpty).zeroChild α = .nonTerm β ∨
           (fbsBuildTDD init step acceptEmpty).posChild α = .nonTerm β ∨
           (fbsBuildTDD init step acceptEmpty).negChild α = .nonTerm β) :
    ((fbsBuildTDD init step acceptEmpty).label β).1 =
      ((fbsBuildTDD init step acceptEmpty).label α).1 + 1 := by
  rcases hch with h | h | h <;>
  · change fbsTDDChild init step α _ = .nonTerm β at h
    unfold fbsTDDChild at h
    split at h
    · cases h
    · split_ifs at h with hlt
      injection h with hβ; subst hβ; rfl

end FBSTDD

/-! ### Deterministic Stepping Semantics for Arbitrary ZDDs and TDDs -/

section Stepping

variable {m : ℕ}

/-- Single-level step of a ZDD `Z` at variable `i` on bit `b` (zero-suppressing when
`fullLabel u > i`). -/
def zddStep (Z : ZDD.{u} m) (i : Fin m) (u : DDNode Z.Node) (b : Bool) : DDNode Z.Node :=
  match u with
  | .nonTerm α =>
    if Z.label α = i then
      if b then Z.hi α else Z.lo α
    else
      if b then .bot else .nonTerm α
  | .top => if b then .bot else .top
  | .bot => .bot

@[simp]
theorem zddStep_bot (Z : ZDD.{u} m) (i : Fin m) (b : Bool) :
    zddStep Z i .bot b = .bot := by rfl

@[simp]
theorem zddStep_top (Z : ZDD.{u} m) (i : Fin m) (b : Bool) :
    zddStep Z i .top b = if b then .bot else .top := by rfl

theorem zddStep_nonTerm (Z : ZDD.{u} m) (i : Fin m) (α : Z.Node) (b : Bool) :
    zddStep Z i (.nonTerm α) b =
      if Z.label α = i then (if b then Z.hi α else Z.lo α)
      else (if b then .bot else .nonTerm α) := by rfl

/-- Label-lower-bound invariant for `zddStep`. -/
def ZDDNodeAtLeast (Z : ZDD.{u} m) (k : ℕ) : DDNode Z.Node → Prop
  | .bot => True
  | .top => True
  | .nonTerm α => k ≤ (Z.label α).1

@[simp]
theorem zddNodeAtLeast_bot (Z : ZDD.{u} m) (k : ℕ) : ZDDNodeAtLeast Z k .bot := by trivial

@[simp]
theorem zddNodeAtLeast_top (Z : ZDD.{u} m) (k : ℕ) : ZDDNodeAtLeast Z k .top := by trivial

theorem zddNodeAtLeast_nonTerm_iff (Z : ZDD.{u} m) (k : ℕ) (α : Z.Node) :
    ZDDNodeAtLeast Z k (.nonTerm α) ↔ k ≤ (Z.label α).1 := by rfl

theorem zddNodeAtLeast_zero (Z : ZDD.{u} m) (u : DDNode Z.Node) : ZDDNodeAtLeast Z 0 u := by
  cases u <;> simp [ZDDNodeAtLeast]

theorem zddNodeAtLeast_step (Z : ZDD.{u} m) {i : Fin m} {u : DDNode Z.Node} {b : Bool}
    (hu : ZDDNodeAtLeast Z i.1 u) :
    ZDDNodeAtLeast Z (i.1 + 1) (zddStep Z i u b) := by
  cases u with
  | bot => simp [zddStep, ZDDNodeAtLeast]
  | top => cases b <;> simp [zddStep, ZDDNodeAtLeast]
  | nonTerm α =>
    simp only [zddStep]
    split_ifs with heq hb hb'
    · have hlt := Z.hi_lt α
      cases h : Z.hi α with
      | bot => trivial
      | top => trivial
      | nonTerm β =>
        rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
        have h1 : (Z.label α).1 < (Z.label β).1 := hlt
        have h2 : (Z.label α).1 = i.1 := congrArg Fin.val heq
        simp only [ZDDNodeAtLeast]; omega
    · have hlt := Z.lo_lt α
      cases h : Z.lo α with
      | bot => trivial
      | top => trivial
      | nonTerm β =>
        rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
        have h1 : (Z.label α).1 < (Z.label β).1 := hlt
        have h2 : (Z.label α).1 = i.1 := congrArg Fin.val heq
        simp only [ZDDNodeAtLeast]; omega
    · trivial
    · simp only [ZDDNodeAtLeast] at hu ⊢
      have hne : (Z.label α).1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
      omega

/-- Multi-step deterministic execution of `zddStep` from level `k` to `m`. -/
def zddRunFrom (Z : ZDD.{u} m) (k : ℕ) (u : DDNode Z.Node) (A : Finset (Fin m)) :
    DDNode Z.Node :=
  if h : k < m then
    zddRunFrom Z (k + 1) (zddStep Z ⟨k, h⟩ u (decide (⟨k, h⟩ ∈ A))) A
  else u
termination_by m - k

theorem zddRunFrom_of_lt (Z : ZDD.{u} m) {k : ℕ} (hk : k < m) (u : DDNode Z.Node)
    (A : Finset (Fin m)) :
    zddRunFrom Z k u A =
      zddRunFrom Z (k + 1) (zddStep Z ⟨k, hk⟩ u (decide (⟨k, hk⟩ ∈ A))) A := by
  rw [zddRunFrom]
  simp only [hk, ↓reduceDIte]

theorem zddRunFrom_of_ge (Z : ZDD.{u} m) {k : ℕ} (hk : ¬ k < m) (u : DDNode Z.Node)
    (A : Finset (Fin m)) :
    zddRunFrom Z k u A = u := by
  rw [zddRunFrom]
  simp only [hk, ↓reduceDIte]

theorem zddRunFrom_bot (Z : ZDD.{u} m) (A : Finset (Fin m)) :
    ∀ k, zddRunFrom Z k .bot A = .bot := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rw [zddRunFrom]
    split_ifs with hkm
    · simp only [zddStep]
      exact ih (m - (k + 1)) (by omega) (k + 1) rfl
    · rfl

private theorem zddRunFrom_erase (Z : ZDD.{u} m) (i : Fin m) (A : Finset (Fin m)) :
    ∀ k, i.1 + 1 ≤ k → ∀ u, zddRunFrom Z k u (A.erase i) = zddRunFrom Z k u A := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    intro hk u
    rw [zddRunFrom, zddRunFrom]
    split_ifs with hkm
    · have hne : (⟨k, hkm⟩ : Fin m) ≠ i := fun h ↦ by
        have hv : k = i.1 := congrArg Fin.val h; omega
      have hmem : (⟨k, hkm⟩ : Fin m) ∈ A.erase i ↔ (⟨k, hkm⟩ : Fin m) ∈ A := by
        simp [Finset.mem_erase, hne]
      simp only [hmem]
      exact ih (m - (k + 1)) (by omega) (k + 1) rfl (by omega) _
    · rfl

/-- `zddRunFrom` reaches `.top` iff `Z.AcceptPath u A`. -/
theorem zddRunFrom_eq_top_iff (Z : ZDD.{u} m) :
    ∀ (r : ℕ) (k : ℕ) (_ : m - k = r) (u : DDNode Z.Node) (A : Finset (Fin m)),
      ZDDNodeAtLeast Z k u → (∀ j ∈ A, k ≤ j.1) →
      (zddRunFrom Z k u A = .top ↔ Z.AcceptPath u A) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr u A hu hA
    rw [zddRunFrom]
    split_ifs with hk
    · set i : Fin m := ⟨k, hk⟩
      have hu' : ZDDNodeAtLeast Z (k + 1) (zddStep Z i u (decide (i ∈ A))) :=
        zddNodeAtLeast_step Z hu
      by_cases hiA : i ∈ A
      · simp only [hiA, decide_true] at hu' ⊢
        have hA' : ∀ j ∈ A.erase i, k + 1 ≤ j.1 := by
          intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hle := hA j (Finset.mem_of_mem_erase hj)
          have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        rw [← zddRunFrom_erase Z i A (k + 1) le_rfl]
        rw [ih (m - (k + 1)) (by omega) (k + 1) rfl _ (A.erase i) hu' hA']
        cases u with
        | bot => simp [zddStep, ZDD.acceptPath_bot_iff]
        | top =>
          simp only [zddStep, ↓reduceIte, ZDD.acceptPath_bot_iff, ZDD.acceptPath_top_iff,
            false_iff]
          intro hAe
          exact Finset.notMem_empty i (hAe ▸ hiA)
        | nonTerm α =>
          simp only [zddStep, ↓reduceIte]
          split_ifs with hlab
          · rw [ZDD.acceptPath_nonTerm_iff, hlab]
            simp [hiA]
          · rw [ZDD.acceptPath_bot_iff, false_iff]
            intro hacc
            have hle := Z.label_le_of_acceptPath hacc i hiA
            rw [fullLabel_nonTerm, WithTop.coe_le_coe] at hle
            have h1 : (Z.label α).1 ≤ k := hle
            have h2 : k ≤ (Z.label α).1 := hu
            exact hlab (Fin.ext (le_antisymm h1 h2))
      · simp only [hiA, decide_false] at hu' ⊢
        have hA' : ∀ j ∈ A, k + 1 ≤ j.1 := by
          intro j hj
          have hle := hA j hj
          have hne : j ≠ i := fun h ↦ hiA (h ▸ hj)
          have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        rw [ih (m - (k + 1)) (by omega) (k + 1) rfl _ A hu' hA']
        cases u with
        | bot => simp [zddStep, ZDD.acceptPath_bot_iff]
        | top => simp [zddStep]
        | nonTerm α =>
          simp only [zddStep, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hlab
          · rw [ZDD.acceptPath_nonTerm_iff, hlab]
            simp [hiA]
          · rfl
    · have hAe : A = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        have := hA j hj
        have := j.2; omega
      cases u with
      | bot => simp [ZDD.acceptPath_bot_iff]
      | top => simp [ZDD.acceptPath_top_iff, hAe]
      | nonTerm α =>
        simp only [ZDDNodeAtLeast] at hu
        have := (Z.label α).2; omega

/-- Root-level characterization of `zddRunFrom`. -/
theorem zddRunFrom_root_eq_top_iff (Z : ZDD.{u} m) (A : Finset (Fin m)) :
    zddRunFrom Z 0 Z.root A = .top ↔ A ∈ Z.family := by
  rw [ZDD.mem_family_iff]
  have hu : ZDDNodeAtLeast Z 0 Z.root := by
    cases Z.root <;> simp [ZDDNodeAtLeast]
  exact zddRunFrom_eq_top_iff Z m 0 rfl Z.root A hu (fun _ _ ↦ Nat.zero_le _)

/-- Single-level step of a TDD `T` at variable `i` on sign `sg` (zero-suppressing when
`fullLabel u > i`). -/
def tddStep (T : TDD.{u} m) (i : Fin m) (u : DDNode T.Node) (sg : EdgeSign) : DDNode T.Node :=
  match u with
  | .nonTerm α =>
    if T.label α = i then
      match sg with
      | .zero => T.zeroChild α
      | .pos => T.posChild α
      | .neg => T.negChild α
    else
      match sg with
      | .zero => .nonTerm α
      | .pos => .bot
      | .neg => .bot
  | .top =>
    match sg with
    | .zero => .top
    | .pos => .bot
    | .neg => .bot
  | .bot => .bot

@[simp]
theorem tddStep_bot (T : TDD.{u} m) (i : Fin m) (sg : EdgeSign) :
    tddStep T i .bot sg = .bot := by rfl

@[simp]
theorem tddStep_top (T : TDD.{u} m) (i : Fin m) (sg : EdgeSign) :
    tddStep T i .top sg = match sg with | .zero => .top | .pos => .bot | .neg => .bot := by rfl

theorem tddStep_nonTerm (T : TDD.{u} m) (i : Fin m) (α : T.Node) (sg : EdgeSign) :
    tddStep T i (.nonTerm α) sg =
      if T.label α = i then
        match sg with | .zero => T.zeroChild α | .pos => T.posChild α | .neg => T.negChild α
      else
        match sg with | .zero => .nonTerm α | .pos => .bot | .neg => .bot := by rfl

/-- Label-lower-bound invariant for `tddStep`. -/
def TDDNodeAtLeast (T : TDD.{u} m) (k : ℕ) : DDNode T.Node → Prop
  | .bot => True
  | .top => True
  | .nonTerm α => k ≤ (T.label α).1

@[simp]
theorem tddNodeAtLeast_bot (T : TDD.{u} m) (k : ℕ) : TDDNodeAtLeast T k .bot := by trivial

@[simp]
theorem tddNodeAtLeast_top (T : TDD.{u} m) (k : ℕ) : TDDNodeAtLeast T k .top := by trivial

theorem tddNodeAtLeast_nonTerm_iff (T : TDD.{u} m) (k : ℕ) (α : T.Node) :
    TDDNodeAtLeast T k (.nonTerm α) ↔ k ≤ (T.label α).1 := by rfl

theorem tddNodeAtLeast_zero (T : TDD.{u} m) (u : DDNode T.Node) : TDDNodeAtLeast T 0 u := by
  cases u <;> simp [TDDNodeAtLeast]

theorem tddNodeAtLeast_step (T : TDD.{u} m) {i : Fin m} {u : DDNode T.Node} {sg : EdgeSign}
    (hu : TDDNodeAtLeast T i.1 u) :
    TDDNodeAtLeast T (i.1 + 1) (tddStep T i u sg) := by
  cases u with
  | bot => simp [tddStep, TDDNodeAtLeast]
  | top => cases sg <;> simp [tddStep, TDDNodeAtLeast]
  | nonTerm α =>
    simp only [tddStep]
    split_ifs with heq
    · cases sg
      · have hlt := T.zero_lt α
        cases h : T.zeroChild α with
        | bot => trivial
        | top => trivial
        | nonTerm β =>
          rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
          have h1 : (T.label α).1 < (T.label β).1 := hlt
          have h2 : (T.label α).1 = i.1 := congrArg Fin.val heq
          simp only [TDDNodeAtLeast]; omega
      · have hlt := T.pos_lt α
        cases h : T.posChild α with
        | bot => trivial
        | top => trivial
        | nonTerm β =>
          rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
          have h1 : (T.label α).1 < (T.label β).1 := hlt
          have h2 : (T.label α).1 = i.1 := congrArg Fin.val heq
          simp only [TDDNodeAtLeast]; omega
      · have hlt := T.neg_lt α
        cases h : T.negChild α with
        | bot => trivial
        | top => trivial
        | nonTerm β =>
          rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
          have h1 : (T.label α).1 < (T.label β).1 := hlt
          have h2 : (T.label α).1 = i.1 := congrArg Fin.val heq
          simp only [TDDNodeAtLeast]; omega
    · cases sg
      · simp only [TDDNodeAtLeast] at hu ⊢
        have hne : (T.label α).1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
        omega
      · trivial
      · trivial

/-- Multi-step deterministic execution of `tddStep` from level `k` to `m`. -/
def tddRunFrom (T : TDD.{u} m) (k : ℕ) (u : DDNode T.Node) (S : SignedSet (Fin m)) :
    DDNode T.Node :=
  if h : k < m then
    tddRunFrom T (k + 1) (tddStep T ⟨k, h⟩ u (S.signOf ⟨k, h⟩)) S
  else u
termination_by m - k

theorem tddRunFrom_of_lt (T : TDD.{u} m) {k : ℕ} (hk : k < m) (u : DDNode T.Node)
    (S : SignedSet (Fin m)) :
    tddRunFrom T k u S =
      tddRunFrom T (k + 1) (tddStep T ⟨k, hk⟩ u (S.signOf ⟨k, hk⟩)) S := by
  rw [tddRunFrom]
  simp only [hk, ↓reduceDIte]

theorem tddRunFrom_of_ge (T : TDD.{u} m) {k : ℕ} (hk : ¬ k < m) (u : DDNode T.Node)
    (S : SignedSet (Fin m)) :
    tddRunFrom T k u S = u := by
  rw [tddRunFrom]
  simp only [hk, ↓reduceDIte]

theorem tddRunFrom_bot (T : TDD.{u} m) (S : SignedSet (Fin m)) :
    ∀ k, tddRunFrom T k .bot S = .bot := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rw [tddRunFrom]
    split_ifs with hkm
    · simp only [tddStep]
      exact ih (m - (k + 1)) (by omega) (k + 1) rfl
    · rfl

private theorem tddRunFrom_erase (T : TDD.{u} m) (i : Fin m) (S : SignedSet (Fin m)) :
    ∀ k, i.1 + 1 ≤ k → ∀ u, tddRunFrom T k u (S.erase i) = tddRunFrom T k u S := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    intro hk u
    rw [tddRunFrom, tddRunFrom]
    split_ifs with hkm
    · have hne : (⟨k, hkm⟩ : Fin m) ≠ i := fun h ↦ by
        have hv : k = i.1 := congrArg Fin.val h; omega
      have hsign : (S.erase i).signOf ⟨k, hkm⟩ = S.signOf ⟨k, hkm⟩ := by
        cases h : S.signOf ⟨k, hkm⟩
        · exact SignedSet.signOf_eq_zero.mpr (by
            have := SignedSet.signOf_eq_zero.mp h
            simp only [SignedSet.mem_abs, SignedSet.pos_erase, SignedSet.neg_erase,
              Finset.mem_erase, ne_eq, hne, not_false_eq_true, true_and]
            simpa [SignedSet.mem_abs] using this)
        · exact SignedSet.signOf_eq_pos.mpr (by
            have := SignedSet.signOf_eq_pos.mp h; simp [hne, this])
        · exact SignedSet.signOf_eq_neg.mpr (by
            have := SignedSet.signOf_eq_neg.mp h; simp [hne, this])
      rw [hsign]
      exact ih (m - (k + 1)) (by omega) (k + 1) rfl (by omega) _
    · rfl

/-- `tddRunFrom` reaches `.top` iff `T.AcceptPath u S`. -/
theorem tddRunFrom_eq_top_iff (T : TDD.{u} m) :
    ∀ (r : ℕ) (k : ℕ) (_ : m - k = r) (u : DDNode T.Node) (S : SignedSet (Fin m)),
      TDDNodeAtLeast T k u → (∀ j ∈ S.abs, k ≤ j.1) →
      (tddRunFrom T k u S = .top ↔ T.AcceptPath u S) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr u S hu hS
    rw [tddRunFrom]
    split_ifs with hk
    · set i : Fin m := ⟨k, hk⟩
      have hu' : TDDNodeAtLeast T (k + 1) (tddStep T i u (S.signOf i)) :=
        tddNodeAtLeast_step T hu
      have hS_erase_ge : ∀ j ∈ (S.erase i).abs, k + 1 ≤ j.1 := by
        intro j hj
        rw [SignedSet.mem_abs, SignedSet.pos_erase, SignedSet.neg_erase,
          Finset.mem_erase, Finset.mem_erase] at hj
        rcases hj with ⟨hne, hjp⟩ | ⟨hne, hjn⟩
        · have hle := hS j (SignedSet.mem_abs.mpr (Or.inl hjp))
          have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        · have hle := hS j (SignedSet.mem_abs.mpr (Or.inr hjn))
          have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
      cases hsg : S.signOf i with
      | zero =>
        rw [hsg] at hu'
        have hnotabs : i ∉ S.abs := SignedSet.signOf_eq_zero.mp hsg
        have hS' : ∀ j ∈ S.abs, k + 1 ≤ j.1 := by
          intro j hj
          have hle := hS j hj
          have hne : j ≠ i := fun h ↦ hnotabs (h ▸ hj)
          have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        rw [ih (m - (k + 1)) (by omega) (k + 1) rfl _ S hu' hS']
        cases u with
        | bot => simp [tddStep, TDD.acceptPath_bot_iff]
        | top => simp [tddStep]
        | nonTerm α =>
          simp only [tddStep]
          split_ifs with hlab
          · rw [TDD.acceptPath_nonTerm_iff, hlab]
            have hnotp : i ∉ S.pos := fun h ↦ hnotabs (SignedSet.mem_abs.mpr (Or.inl h))
            have hnotn : i ∉ S.neg := fun h ↦ hnotabs (SignedSet.mem_abs.mpr (Or.inr h))
            simp [hnotabs, hnotp, hnotn]
          · rfl
      | pos =>
        rw [hsg] at hu'
        have hp : i ∈ S.pos := SignedSet.signOf_eq_pos.mp hsg
        have habs : i ∈ S.abs := SignedSet.mem_abs.mpr (Or.inl hp)
        have hnotn : i ∉ S.neg := Finset.disjoint_left.mp S.disjoint_pos_neg hp
        rw [← tddRunFrom_erase T i S (k + 1) le_rfl]
        rw [ih (m - (k + 1)) (by omega) (k + 1) rfl _ (S.erase i) hu' hS_erase_ge]
        cases u with
        | bot => simp [tddStep, TDD.acceptPath_bot_iff]
        | top =>
          simp only [tddStep, TDD.acceptPath_bot_iff, TDD.acceptPath_top_iff, false_iff]
          intro hSe
          exact Finset.notMem_empty i (by rw [← SignedSet.pos_empty, ← hSe]; exact hp)
        | nonTerm α =>
          simp only [tddStep]
          split_ifs with hlab
          · rw [TDD.acceptPath_nonTerm_iff, hlab]
            simp [hp, habs, hnotn]
          · rw [TDD.acceptPath_bot_iff, false_iff]
            intro hacc
            have hle := T.label_le_of_acceptPath hacc i habs
            rw [fullLabel_nonTerm, WithTop.coe_le_coe] at hle
            have h1 : (T.label α).1 ≤ k := hle
            have h2 : k ≤ (T.label α).1 := hu
            exact hlab (Fin.ext (le_antisymm h1 h2))
      | neg =>
        rw [hsg] at hu'
        have hn : i ∈ S.neg := SignedSet.signOf_eq_neg.mp hsg
        have habs : i ∈ S.abs := SignedSet.mem_abs.mpr (Or.inr hn)
        have hnotp : i ∉ S.pos := Finset.disjoint_right.mp S.disjoint_pos_neg hn
        rw [← tddRunFrom_erase T i S (k + 1) le_rfl]
        rw [ih (m - (k + 1)) (by omega) (k + 1) rfl _ (S.erase i) hu' hS_erase_ge]
        cases u with
        | bot => simp [tddStep, TDD.acceptPath_bot_iff]
        | top =>
          simp only [tddStep, TDD.acceptPath_bot_iff, TDD.acceptPath_top_iff, false_iff]
          intro hSe
          exact Finset.notMem_empty i (by rw [← SignedSet.neg_empty, ← hSe]; exact hn)
        | nonTerm α =>
          simp only [tddStep]
          split_ifs with hlab
          · rw [TDD.acceptPath_nonTerm_iff, hlab]
            simp [hn, habs, hnotp]
          · rw [TDD.acceptPath_bot_iff, false_iff]
            intro hacc
            have hle := T.label_le_of_acceptPath hacc i habs
            rw [fullLabel_nonTerm, WithTop.coe_le_coe] at hle
            have h1 : (T.label α).1 ≤ k := hle
            have h2 : k ≤ (T.label α).1 := hu
            exact hlab (Fin.ext (le_antisymm h1 h2))
    · have hSe : S = ∅ := by
        ext j
        · simp only [SignedSet.pos_empty, Finset.notMem_empty, iff_false]
          intro hj
          have := hS j (SignedSet.mem_abs.mpr (Or.inl hj))
          have := j.2; omega
        · simp only [SignedSet.neg_empty, Finset.notMem_empty, iff_false]
          intro hj
          have := hS j (SignedSet.mem_abs.mpr (Or.inr hj))
          have := j.2; omega
      cases u with
      | bot => simp [TDD.acceptPath_bot_iff]
      | top => simp [TDD.acceptPath_top_iff, hSe]
      | nonTerm α =>
        simp only [TDDNodeAtLeast] at hu
        have := (T.label α).2; omega

/-- Root-level characterization of `tddRunFrom`. -/
theorem tddRunFrom_root_eq_top_iff (T : TDD.{u} m) (S : SignedSet (Fin m)) :
    tddRunFrom T 0 T.root S = .top ↔ S ∈ T.family := by
  rw [TDD.mem_family_iff]
  have hu : TDDNodeAtLeast T 0 T.root := by
    cases T.root <;> simp [TDDNodeAtLeast]
  exact tddRunFrom_eq_top_iff T m 0 rfl T.root S hu (fun _ _ ↦ Nat.zero_le _)

end Stepping

end Papers.arxiv_1804_02160

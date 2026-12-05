module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Bartek Klin, "A
   non-regular language of infinite trees that is recognizable by a sort-wise finite algebra",
   arXiv:1804.06667, https://arxiv.org/abs/1804.06667, DOI:
   https://doi.org/10.23638/LMCS-15(4:11)2019. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06667.Trees
import Mathlib.Data.List.Basic
import Mathlib.Data.Option.Basic

/-!
# Flattening (`Clone.mu`) and Monad Laws for the $\omega$-Clone Monad

Defines flattening of composite terms `PreTerm (Clone S) n → PreTerm S n` and
`Clone.mu : Clone (Clone S) → Clone S` via step-by-step path tracing (`FlatPos`, `flatPos`),
matching Remark `rem:flat` of Bojańczyk and Klin (`arXiv:1804.06667`, Section 3). Proves
node reachability, subtree decomposition of flattened terms, and all monad laws for `Clone`.

## Main definitions

* `FlatPos` : position inside a flattened term (`inside v w` or `portLeaf v i`).
* `PreTerm.flatPos`, `PreTerm.flatten` : path tracing and flattening of pre-terms.
* `Clone.mu` : flattening operation $\mu_S : \mathsf{C}(\mathsf{C} S) \to \mathsf{C} S$.

## Main results

* `PreTerm.flatPos_reach_node` : every node `v` of `t` is reachable in `t.flatten`.
* `PreTerm.flatten_subtree_of_inside_nil`, `PreTerm.flatten_subtree_of_portLeaf`,
  `PreTerm.flatten_subtree_of_portFree_in_label`,
  `PreTerm.flatten_subtree_of_hasPort_in_label` : subtree structure of `t.flatten`.
* `Clone.map_mu`, `Clone.mu_eta`, `Clone.mu_map_eta`, `Clone.mu_mu` : naturality, unit laws,
  and associativity of flattening.
-/

public section

namespace Papers.arxiv_1804_06667

universe u v

/-- Position inside a flattened term `t : PreTerm (Clone S) n`, matching Remark `rem:flat`:
either at a non-port node `w` inside the term labeling a non-port node `v` of `t`, or at a
port leaf `v` of `t`. -/
inductive FlatPos (n : ℕ) : Type
  /-- At non-port node `w` inside the label of non-port node `v` of `t`. -/
  | inside (v : List ℕ) (w : List ℕ) : FlatPos n
  /-- At port leaf `v` of `t` with port `i`. -/
  | portLeaf (v : List ℕ) (i : Fin n) : FlatPos n
  deriving DecidableEq

namespace PreTerm

variable {S : ℕ → Type u} {T : ℕ → Type v} {n : ℕ}

/-- Initial flattening position at the root of `t : PreTerm (Clone S) n`. -/
def flatInit (t : PreTerm (Clone S) n) : Option (FlatPos n) :=
  match t.label [] with
  | some ⟨_, .sym _⟩ => some (.inside [] [])
  | some ⟨0, .port i⟩ => some (.portLeaf [] i)
  | none => none

/-- Single-direction transition in the flattening of `t : PreTerm (Clone S) n`. -/
def flatStep (t : PreTerm (Clone S) n) (pos : FlatPos n) (d : ℕ) : Option (FlatPos n) :=
  match pos with
  | .portLeaf _ _ => none
  | .inside v w =>
    match t.label v with
    | some ⟨_, .sym s⟩ =>
      match s.tree.label (w ++ [d]) with
      | none => none
      | some ⟨_, .sym _⟩ => some (.inside v (w ++ [d]))
      | some ⟨0, .port j⟩ =>
        match t.label (v ++ [j.1]) with
        | some ⟨_, .sym _⟩ => some (.inside (v ++ [j.1]) [])
        | some ⟨0, .port i⟩ => some (.portLeaf (v ++ [j.1]) i)
        | none => none
    | _ => none

/-- Helper for appending a single element to `List.foldlM` in the `Option` monad. -/
private theorem foldlM_append_singleton_opt {α β : Type*} (f : α → β → Option α)
    (xs : List β) (d : β) (p : α) :
    (xs ++ [d]).foldlM f p = (xs.foldlM f p).bind (fun q ↦ f q d) := by
  rw [List.foldlM_append]
  cases xs.foldlM f p with
  | none => rfl
  | some q => simp [List.foldlM_cons]

/-- Trace a path `u : List ℕ` into the flattening of `t : PreTerm (Clone S) n`. -/
def flatPos (t : PreTerm (Clone S) n) (u : List ℕ) : Option (FlatPos n) :=
  (flatInit t).bind (fun p ↦ u.foldlM (flatStep t) p)

/-- Read the `PortSym S n` label at a flattening position. -/
def flatRead (t : PreTerm (Clone S) n) : FlatPos n → Option (Σ k : ℕ, PortSym S n k)
  | .portLeaf _ i => some ⟨0, .port i⟩
  | .inside v w =>
    match t.label v with
    | some ⟨_, .sym s⟩ =>
      match s.tree.label w with
      | some ⟨r, .sym σ⟩ => some ⟨r, .sym σ⟩
      | _ => none
    | _ => none

/-- Validity invariant for a `FlatPos n` relative to `t : PreTerm (Clone S) n`. -/
def FlatPosValid (t : PreTerm (Clone S) n) : FlatPos n → Prop
  | .portLeaf v i => t.label v = some ⟨0, .port i⟩
  | .inside v w =>
    ∃ (k : ℕ) (s : Clone S k) (r : ℕ) (σ : S r),
      t.label v = some ⟨k, .sym s⟩ ∧ s.tree.label w = some ⟨r, .sym σ⟩

/-- Characterization of `FlatPosValid` on a port leaf. -/
theorem flatPosValid_portLeaf_iff (t : PreTerm (Clone S) n) (v : List ℕ) (i : Fin n) :
    FlatPosValid t (.portLeaf v i) ↔ t.label v = some ⟨0, .port i⟩ := by
  unfold FlatPosValid
  rfl

/-- Characterization of `FlatPosValid` on an interior position. -/
theorem flatPosValid_inside_iff (t : PreTerm (Clone S) n) (v w : List ℕ) :
    FlatPosValid t (.inside v w) ↔
      ∃ (k : ℕ) (s : Clone S k) (r : ℕ) (σ : S r),
        t.label v = some ⟨k, .sym s⟩ ∧ s.tree.label w = some ⟨r, .sym σ⟩ := by
  unfold FlatPosValid
  rfl

/-- `flatInit` when the root of `t` is a non-port symbol `s`. -/
theorem flatInit_of_sym {t : PreTerm (Clone S) n} {k : ℕ} {s : Clone S k}
    (h : t.label [] = some ⟨k, .sym s⟩) : flatInit t = some (.inside [] []) := by
  unfold flatInit
  rw [h]

/-- `flatInit` when the root of `t` is a port leaf. -/
theorem flatInit_of_port {t : PreTerm (Clone S) n} {i : Fin n}
    (h : t.label [] = some ⟨0, .port i⟩) : flatInit t = some (.portLeaf [] i) := by
  unfold flatInit
  rw [h]

/-- `flatStep` from a port leaf always returns `none`. -/
@[simp]
theorem flatStep_portLeaf (t : PreTerm (Clone S) n) (v : List ℕ) (i : Fin n) (d : ℕ) :
    flatStep t (.portLeaf v i) d = none := by
  unfold flatStep
  rfl

/-- `flatStep` staying inside a non-port child of `s`. -/
theorem flatStep_inside_sym {t : PreTerm (Clone S) n} {v w : List ℕ} {d k r : ℕ}
    {s : Clone S k} {σ : S r}
    (hv : t.label v = some ⟨k, .sym s⟩) (hwd : s.tree.label (w ++ [d]) = some ⟨r, .sym σ⟩) :
    flatStep t (.inside v w) d = some (.inside v (w ++ [d])) := by
  simp [flatStep, hv, hwd]

/-- `flatStep` jumping through a port leaf of `s` to a non-port child of `t`. -/
theorem flatStep_inside_port_sym {t : PreTerm (Clone S) n} {v w : List ℕ} {d k k' : ℕ}
    {s : Clone S k} {j : Fin k} {s' : Clone S k'}
    (hv : t.label v = some ⟨k, .sym s⟩) (hwd : s.tree.label (w ++ [d]) = some ⟨0, .port j⟩)
    (hvj : t.label (v ++ [j.1]) = some ⟨k', .sym s'⟩) :
    flatStep t (.inside v w) d = some (.inside (v ++ [j.1]) []) := by
  simp [flatStep, hv, hwd, hvj]

/-- `flatStep` jumping through a port leaf of `s` to a port leaf of `t`. -/
theorem flatStep_inside_port_port {t : PreTerm (Clone S) n} {v w : List ℕ} {d k : ℕ}
    {s : Clone S k} {j : Fin k} {i : Fin n}
    (hv : t.label v = some ⟨k, .sym s⟩) (hwd : s.tree.label (w ++ [d]) = some ⟨0, .port j⟩)
    (hvj : t.label (v ++ [j.1]) = some ⟨0, .port i⟩) :
    flatStep t (.inside v w) d = some (.portLeaf (v ++ [j.1]) i) := by
  simp [flatStep, hv, hwd, hvj]

/-- `flatRead` at a port leaf. -/
@[simp]
theorem flatRead_portLeaf (t : PreTerm (Clone S) n) (v : List ℕ) (i : Fin n) :
    flatRead t (.portLeaf v i) = some ⟨0, .port i⟩ := by
  unfold flatRead
  rfl

/-- `flatRead` at an interior non-port node. -/
theorem flatRead_inside_sym {t : PreTerm (Clone S) n} {v w : List ℕ} {k r : ℕ}
    {s : Clone S k} {σ : S r}
    (hv : t.label v = some ⟨k, .sym s⟩) (hw : s.tree.label w = some ⟨r, .sym σ⟩) :
    flatRead t (.inside v w) = some ⟨r, .sym σ⟩ := by
  simp [flatRead, hv, hw]

/-- `flatPos` on the empty path is `flatInit`. -/
@[simp]
theorem flatPos_nil (t : PreTerm (Clone S) n) : flatPos t [] = flatInit t := by
  unfold flatPos
  cases flatInit t <;> rfl

/-- `flatPos` decomposes along path concatenation. -/
theorem flatPos_append (t : PreTerm (Clone S) n) (u₁ u₂ : List ℕ) :
    flatPos t (u₁ ++ u₂) = (flatPos t u₁).bind (fun p ↦ u₂.foldlM (flatStep t) p) := by
  unfold flatPos
  cases h : flatInit t with
  | none => rfl
  | some p =>
    simp only [Option.bind_some, List.foldlM_append]
    rfl

/-- Single-step recurrence for `flatPos`. -/
theorem flatPos_append_singleton (t : PreTerm (Clone S) n) (u : List ℕ) (d : ℕ) :
    flatPos t (u ++ [d]) = (flatPos t u).bind (fun p ↦ flatStep t p d) := by
  rw [flatPos_append]
  cases flatPos t u <;> simp

/-- `flatInit t` is always `some` and valid. -/
theorem flatInit_exists_valid (t : PreTerm (Clone S) n) :
    ∃ p, flatInit t = some p ∧ FlatPosValid t p := by
  have hr := (t.isNode_iff_exists []).mp t.isNode_nil
  rcases hr with ⟨k, s, hs⟩
  cases s with
  | port i =>
    exact ⟨.portLeaf [] i, by simp [flatInit, hs], hs⟩
  | sym s =>
    rcases s.root_label_exists_sym with ⟨r, σ, hσ⟩
    exact ⟨.inside [] [], by simp [flatInit, hs], k, s, r, σ, hs, hσ⟩

/-- `flatStep` preserves `FlatPosValid`. -/
theorem flatStep_valid {t : PreTerm (Clone S) n} {p q : FlatPos n} {d : ℕ}
    (hp : FlatPosValid t p) (hstep : flatStep t p d = some q) : FlatPosValid t q := by
  cases p with
  | portLeaf v i => simp [flatStep] at hstep
  | inside v w =>
    rcases hp with ⟨k, s, r, σ, hv, hw⟩
    simp only [flatStep, hv] at hstep
    cases hwd : s.tree.label (w ++ [d]) with
    | none => simp [hwd] at hstep
    | some x =>
      rcases x with ⟨r', sym'⟩
      cases sym' with
      | sym σ' =>
        simp only [hwd, Option.some.injEq] at hstep
        subst hstep
        exact ⟨k, s, r', σ', hv, hwd⟩
      | port j =>
        simp only [hwd] at hstep
        cases hvj : t.label (v ++ [j.1]) with
        | none => simp [hvj] at hstep
        | some y =>
          rcases y with ⟨k', s'⟩
          cases s' with
          | port i =>
            simp only [hvj, Option.some.injEq] at hstep
            subst hstep
            exact hvj
          | sym s' =>
            simp only [hvj, Option.some.injEq] at hstep
            subst hstep
            rcases s'.root_label_exists_sym with ⟨r'', σ'', hσ''⟩
            exact ⟨k', s', r'', σ'', hvj, hσ''⟩

/-- Every position reached by `flatPos` is valid. -/
theorem flatPos_valid {t : PreTerm (Clone S) n} {u : List ℕ} {p : FlatPos n}
    (h : flatPos t u = some p) : FlatPosValid t p := by
  induction u using List.reverseRecOn generalizing p with
  | nil =>
    rw [flatPos_nil] at h
    rcases flatInit_exists_valid t with ⟨p₀, hp₀, hv₀⟩
    rw [hp₀] at h
    injection h with heq
    exact heq ▸ hv₀
  | append_singleton xs x ih =>
    rw [flatPos_append_singleton] at h
    cases hxs : flatPos t xs with
    | none => simp [hxs] at h
    | some q =>
      simp only [hxs, Option.bind_some] at h
      exact flatStep_valid (ih hxs) h

/-- A valid position always reads to `some`. -/
theorem flatRead_isSome_of_valid {t : PreTerm (Clone S) n} {p : FlatPos n}
    (hp : FlatPosValid t p) : (flatRead t p).isSome = true := by
  cases p with
  | portLeaf v i => rfl
  | inside v w =>
    rcases hp with ⟨k, s, r, σ, hv, hw⟩
    simp [flatRead, hv, hw]

/-- `flatStep` succeeds iff `flatRead` has rank strictly greater than `d`. -/
theorem flatStep_isSome_iff {t : PreTerm (Clone S) n} {p : FlatPos n} (hp : FlatPosValid t p)
    (d : ℕ) :
    (flatStep t p d).isSome = true ↔
      ∃ (r : ℕ) (sym : PortSym S n r), flatRead t p = some ⟨r, sym⟩ ∧ d < r := by
  cases p with
  | portLeaf v i =>
    simp only [flatStep, Option.isSome_none, Bool.false_eq_true, flatRead, Option.some.injEq,
      false_iff, not_exists, not_and]
    intro r sym h hlt
    cases h
    exact Nat.not_lt_zero d hlt
  | inside v w =>
    rcases hp with ⟨k, s, r, σ, hv, hw⟩
    have hread : flatRead t (.inside v w) = some ⟨r, .sym σ⟩ := by simp [flatRead, hv, hw]
    rw [hread]
    constructor
    · intro hstep
      simp only [flatStep, hv] at hstep
      have hsnode : s.tree.IsNode (w ++ [d]) := by
        rw [RankedTree.isNode_iff_isSome]
        cases hwd : s.tree.label (w ++ [d]) with
        | none => simp [hwd] at hstep
        | some _ => rfl
      rw [RankedTree.isNode_append_singleton_iff] at hsnode
      rcases hsnode with ⟨r', sym', hw', hlt⟩
      rw [hw] at hw'
      injection hw' with hp'
      cases hp'
      exact ⟨r, .sym σ, rfl, hlt⟩
    · rintro ⟨r', sym', h, hlt⟩
      injection h with hp'
      cases hp'
      have hsnode : s.tree.IsNode (w ++ [d]) :=
        (RankedTree.isNode_append_singleton_iff s.tree w d).mpr ⟨r, .sym σ, hw, hlt⟩
      rcases (s.tree.isNode_iff_exists (w ++ [d])).mp hsnode with ⟨r'', sym'', hwd⟩
      simp only [flatStep, hv, hwd]
      cases sym'' with
      | sym _ => rfl
      | port j =>
        have hvj : t.IsNode (v ++ [j.1]) :=
          (t.isNode_append_singleton_iff v j.1).mpr ⟨k, .sym s, hv, j.2⟩
        rcases (t.isNode_iff_exists (v ++ [j.1])).mp hvj with ⟨k', s', h'⟩
        simp only [h']
        cases s' <;> rfl

/-- Flattening of a pre-term `t : PreTerm (Clone S) n` into `PreTerm S n`. -/
def flatten (t : PreTerm (Clone S) n) : PreTerm S n where
  label u := (flatPos t u).bind (flatRead t)
  root_isSome := by
    rw [flatPos_nil]
    rcases flatInit_exists_valid t with ⟨p, hp, hv⟩
    rw [hp, Option.bind_some]
    exact flatRead_isSome_of_valid hv
  children_iff u d := by
    rw [flatPos_append_singleton]
    cases hu : flatPos t u with
    | none => simp
    | some p =>
      have hv := flatPos_valid hu
      simp only [Option.bind_some]
      constructor
      · intro h
        have hstep : (flatStep t p d).isSome = true := by
          cases hs : flatStep t p d with
          | none => simp [hs] at h
          | some _ => rfl
        exact (flatStep_isSome_iff hv d).mp hstep
      · intro h
        have hstep := (flatStep_isSome_iff hv d).mpr h
        rcases Option.isSome_iff_exists.mp hstep with ⟨q, hq⟩
        rw [hq, Option.bind_some]
        exact flatRead_isSome_of_valid (flatStep_valid hv hq)

/-- Label lookup in `flatten t`. -/
theorem flatten_label (t : PreTerm (Clone S) n) (u : List ℕ) :
    (flatten t).label u = (flatPos t u).bind (flatRead t) := by
  unfold flatten
  rfl

/-- `u` is a node of `flatten t` iff `flatPos t u` is `some`. -/
theorem flatten_isNode_iff (t : PreTerm (Clone S) n) (u : List ℕ) :
    (flatten t).IsNode u ↔ (flatPos t u).isSome = true := by
  rw [RankedTree.isNode_iff_isSome, flatten_label]
  cases hu : flatPos t u with
  | none => simp
  | some p => simp [flatRead_isSome_of_valid (flatPos_valid hu)]

/-- Port leaves of `flatten t` correspond precisely to `FlatPos.portLeaf` positions. -/
theorem flatten_label_port_iff (t : PreTerm (Clone S) n) (u : List ℕ) (i : Fin n) :
    (flatten t).label u = some ⟨0, .port i⟩ ↔ ∃ v, flatPos t u = some (.portLeaf v i) := by
  rw [flatten_label]
  cases hu : flatPos t u with
  | none => simp
  | some p =>
    cases p with
    | portLeaf v j => simp [flatRead]
    | inside v w =>
      rcases flatPos_valid hu with ⟨k, s, r, σ, hv, hw⟩
      simp only [Option.bind_some, flatRead, hv, hw, Option.some.injEq, Sigma.mk.inj_iff,
        reduceCtorEq, exists_false, iff_false]
      rintro ⟨rfl, h⟩
      cases h

/-- Walking strictly inside non-port nodes of `s` keeps `flatPos` at `v`. -/
theorem foldlM_flatStep_inside {t : PreTerm (Clone S) n} {v w z : List ℕ}
    {k : ℕ} {s : Clone S k} (hv : t.label v = some ⟨k, .sym s⟩)
    {r : ℕ} {σ : S r} (hzw : s.tree.label (w ++ z) = some ⟨r, .sym σ⟩) :
    z.foldlM (flatStep t) (.inside v w) = some (.inside v (w ++ z)) := by
  induction z using List.reverseRecOn generalizing r σ with
  | nil => simp
  | append_singleton zs d ih =>
    have hpre : s.tree.IsNode (w ++ zs) := by
      apply RankedTree.isNode_of_append_singleton (i := d)
      rw [RankedTree.isNode_iff_exists]
      exact ⟨r, .sym σ, by simpa [List.append_assoc] using hzw⟩
    rcases (s.tree.isNode_iff_exists (w ++ zs)).mp hpre with ⟨r', sym', hzs⟩
    cases sym' with
    | port j =>
      have hnone := RankedTree.label_append_cons_of_rank_zero hzs d []
      rw [← List.append_assoc] at hzw
      rw [hzw] at hnone
      cases hnone
    | sym σ' =>
      rw [foldlM_append_singleton_opt, ih hzs, Option.bind_some]
      simp only [flatStep, hv, List.append_assoc, hzw]

/-- Walking from `(.inside v w)` to a port leaf `w ++ z` (with port `j`) of `s` jumps to
`v ++ [j.1]` in `t`. -/
theorem foldlM_flatStep_to_port {t : PreTerm (Clone S) n} {v w z : List ℕ}
    {k : ℕ} {s : Clone S k} (hv : t.label v = some ⟨k, .sym s⟩)
    {j : Fin k} (hport : s.tree.label (w ++ z) = some ⟨0, .port j⟩) (hz : z ≠ []) :
    z.foldlM (flatStep t) (.inside v w) =
      match t.label (v ++ [j.1]) with
      | some ⟨_, .sym _⟩ => some (.inside (v ++ [j.1]) [])
      | some ⟨0, .port i⟩ => some (.portLeaf (v ++ [j.1]) i)
      | none => none := by
  induction z using List.reverseRecOn with
  | nil => exact absurd rfl hz
  | append_singleton zs d _ =>
    have hpre : s.tree.IsNode (w ++ zs) := by
      apply RankedTree.isNode_of_append_singleton (i := d)
      rw [RankedTree.isNode_iff_exists]
      exact ⟨0, .port j, by simpa [List.append_assoc] using hport⟩
    rcases (s.tree.isNode_iff_exists (w ++ zs)).mp hpre with ⟨r', sym', hzs⟩
    cases sym' with
    | port j' =>
      have hnone := RankedTree.label_append_cons_of_rank_zero hzs d []
      rw [← List.append_assoc] at hport
      rw [hport] at hnone
      cases hnone
    | sym σ' =>
      rw [foldlM_append_singleton_opt, foldlM_flatStep_inside hv hzs, Option.bind_some]
      simp only [flatStep, hv, List.append_assoc, hport]
      rfl

/-- Every node `v` of `t : PreTerm (Clone S) n` is reachable as a macro-node in `flatten t`. -/
theorem flatPos_reach_node (t : PreTerm (Clone S) n) (v : List ℕ) (hv : t.IsNode v) :
    ∃ u : List ℕ,
      match t.label v with
      | some ⟨_, .sym _⟩ => flatPos t u = some (.inside v [])
      | some ⟨0, .port i⟩ => flatPos t u = some (.portLeaf v i)
      | none => False := by
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨[], ?_⟩
    rw [flatPos_nil]
    rcases (t.isNode_iff_exists []).mp hv with ⟨k, s, hs⟩
    rw [hs]
    cases s <;> simp [flatInit, hs]
  | append_singleton vs j ih =>
    have hvs : t.IsNode vs := RankedTree.isNode_of_append_singleton hv
    rcases (t.isNode_append_singleton_iff vs j).mp hv with ⟨k, s, hlabel_vs, hj⟩
    cases s with
    | port i => exact absurd hj (Nat.not_lt_zero j)
    | sym s =>
      rcases ih hvs with ⟨u₀, hu₀⟩
      rw [hlabel_vs] at hu₀
      rcases (allPortsUsed_iff s.tree).mp s.allPortsUsed ⟨j, hj⟩ with ⟨w, hw⟩
      have hw_ne : w ≠ [] := by
        intro hnil
        subst hnil
        exact (rootNotPort_iff s.tree).mp s.root_not_port ⟨j, hj⟩ hw
      refine ⟨u₀ ++ w, ?_⟩
      rw [flatPos_append, hu₀, Option.bind_some]
      have hjump := foldlM_flatStep_to_port (w := []) hlabel_vs (by simpa using hw) hw_ne
      rw [hjump]
      rcases (t.isNode_iff_exists (vs ++ [j])).mp hv with ⟨k', s', hs'⟩
      rw [hs']
      cases s' <;> rfl

/-- Shifting the first coordinate of a `FlatPos` by `v ++ ·`. -/
private def shiftFlatPos (v : List ℕ) : FlatPos n → FlatPos n
  | .inside r w => .inside (v ++ r) w
  | .portLeaf r i => .portLeaf (v ++ r) i

/-- `flatStep` in `t.subtree v hv` commutes with `shiftFlatPos v`. -/
private theorem flatStep_subtree (t : PreTerm (Clone S) n) (v : List ℕ) (hv : t.IsNode v)
    (p : FlatPos n) (d : ℕ) :
    flatStep t (shiftFlatPos v p) d = (flatStep (t.subtree v hv) p d).map (shiftFlatPos v) := by
  cases p with
  | portLeaf r i => rfl
  | inside r w =>
    simp only [shiftFlatPos, flatStep, RankedTree.subtree_label]
    cases h : t.label (v ++ r) with
    | none => rfl
    | some x =>
      rcases x with ⟨k, s⟩
      cases s with
      | port i => rfl
      | sym s =>
        cases hw : s.tree.label (w ++ [d]) with
        | none => simp [hw]
        | some y =>
          rcases y with ⟨r', sym'⟩
          cases sym' with
          | sym σ' => simp [hw, shiftFlatPos]
          | port j =>
            simp only [hw, List.append_assoc]
            cases hj : t.label (v ++ (r ++ [j.1])) with
            | none => simp
            | some z =>
              rcases z with ⟨k', s'⟩
              cases s' <;> simp [shiftFlatPos]

/-- Folding `flatStep` in `t.subtree v hv` commutes with `shiftFlatPos v`. -/
private theorem foldlM_flatStep_subtree (t : PreTerm (Clone S) n) (v : List ℕ) (hv : t.IsNode v)
    (p : FlatPos n) (z : List ℕ) :
    z.foldlM (flatStep t) (shiftFlatPos v p) =
      (z.foldlM (flatStep (t.subtree v hv)) p).map (shiftFlatPos v) := by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton zs d ih =>
    rw [foldlM_append_singleton_opt, foldlM_append_singleton_opt, ih]
    cases h : zs.foldlM (flatStep (t.subtree v hv)) p with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      exact flatStep_subtree t v hv q d

/-- Reading at a shifted position in `t` equals reading in `t.subtree v hv`. -/
private theorem flatRead_shiftFlatPos (t : PreTerm (Clone S) n) (v : List ℕ) (hv : t.IsNode v)
    (p : FlatPos n) :
    flatRead t (shiftFlatPos v p) = flatRead (t.subtree v hv) p := by
  cases p <;> simp [shiftFlatPos, flatRead]

/-- If `flatPos t u = some (.inside v [])`, then the subtree of `flatten t` at `u` is
`flatten (t.subtree v hv)`. -/
theorem flatten_subtree_of_inside_nil {t : PreTerm (Clone S) n} {u v : List ℕ}
    (hu_pos : flatPos t u = some (.inside v [])) (hu : (flatten t).IsNode u) (hv : t.IsNode v) :
    (flatten t).subtree u hu = flatten (t.subtree v hv) := by
  apply RankedTree.ext
  funext z
  rw [RankedTree.subtree_label, flatten_label, flatten_label, flatPos_append, hu_pos,
    Option.bind_some]
  rcases flatPos_valid hu_pos with ⟨k, s, r, σ, htv, _⟩
  have hinit : flatInit (t.subtree v hv) = some (.inside [] []) := by
    simp [flatInit, htv]
  unfold flatPos
  rw [hinit, Option.bind_some]
  have hshift : FlatPos.inside (n := n) v [] = shiftFlatPos v (.inside [] []) := by
    simp [shiftFlatPos]
  rw [hshift, foldlM_flatStep_subtree t v hv]
  cases z.foldlM (flatStep (t.subtree v hv)) (.inside [] []) with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some]
    exact flatRead_shiftFlatPos t v hv q

/-- If `flatPos t u = some (.portLeaf v i)`, then the subtree of `flatten t` at `u` is
`flatten (t.subtree v hv)` (the single port `i`). -/
theorem flatten_subtree_of_portLeaf {t : PreTerm (Clone S) n} {u v : List ℕ} {i : Fin n}
    (hu_pos : flatPos t u = some (.portLeaf v i)) (hu : (flatten t).IsNode u) (hv : t.IsNode v) :
    (flatten t).subtree u hu = flatten (t.subtree v hv) := by
  have htv : t.label v = some ⟨0, .port i⟩ := flatPos_valid hu_pos
  have h1 : ((flatten t).subtree u hu).label [] = some ⟨0, .port i⟩ := by
    simp [flatten_label, hu_pos, flatRead]
  have h2 : (flatten (t.subtree v hv)).label [] = some ⟨0, .port i⟩ := by
    simp [flatten_label, flatPos_nil, flatInit, htv, flatRead]
  rw [eq_singlePort_of_root_port h1, eq_singlePort_of_root_port h2]

/-- If `flatPos t u = some (.inside v w)` where `(s.tree.subtree w hw)` has no ports, then
`(flatten t).subtree u hu` has no ports and converts to the exact same `RankedTree S`. -/
theorem flatten_subtree_of_portFree_in_label {t : PreTerm (Clone S) n} {u v w : List ℕ}
    {k : ℕ} {s : Clone S k} (hu_pos : flatPos t u = some (.inside v w))
    (hu : (flatten t).IsNode u) (hv : t.label v = some ⟨k, .sym s⟩)
    (hw : s.tree.IsNode w) (hno : ¬ HasPort (s.tree.subtree w hw)) :
    ∃ hno' : ¬ HasPort ((flatten t).subtree u hu),
      toRankedTree ((flatten t).subtree u hu) hno' = toRankedTree (s.tree.subtree w hw) hno := by
  have hstep_all : ∀ z : List ℕ,
      ((flatten t).subtree u hu).label z =
        match s.tree.label (w ++ z) with
        | some ⟨r, .sym σ⟩ => some ⟨r, .sym σ⟩
        | _ => none := by
    intro z
    rw [RankedTree.subtree_label, flatten_label, flatPos_append, hu_pos, Option.bind_some]
    cases hz : s.tree.label (w ++ z) with
    | none =>
      have hnone : z.foldlM (flatStep t) (.inside v w) = none := by
        induction z using List.reverseRecOn with
        | nil =>
          rcases flatPos_valid hu_pos with ⟨k', s', r, σ, hv', hw'⟩
          rw [hv] at hv'
          injection hv' with hp'
          cases hp'
          simp only [List.append_nil] at hz
          rw [hw'] at hz
          cases hz
        | append_singleton zs d ih =>
          rw [foldlM_append_singleton_opt]
          cases hzs : s.tree.label (w ++ zs) with
          | none =>
            rw [ih hzs]
            rfl
          | some x =>
            rcases x with ⟨r', sym'⟩
            cases sym' with
            | port j =>
              exact False.elim (hno ((hasPort_iff _).mpr
                ⟨zs, j, by rw [RankedTree.subtree_label]; exact hzs⟩))
            | sym σ' =>
              rw [foldlM_flatStep_inside hv hzs, Option.bind_some]
              simp only [flatStep, hv, List.append_assoc, hz]
      rw [hnone]
      rfl
    | some x =>
      rcases x with ⟨r, sym⟩
      cases sym with
      | port j =>
        exact False.elim (hno ((hasPort_iff _).mpr
          ⟨z, j, by rw [RankedTree.subtree_label]; exact hz⟩))
      | sym σ =>
        rw [foldlM_flatStep_inside hv hz]
        simp [flatRead, hv, hz]
  have hno' : ¬ HasPort ((flatten t).subtree u hu) := by
    rw [hasPort_iff]
    rintro ⟨z, i, hz⟩
    rw [hstep_all z] at hz
    cases hs : s.tree.label (w ++ z) with
    | none => simp [hs] at hz
    | some x =>
      rcases x with ⟨r, sym⟩
      cases sym with
      | port _ => simp [hs] at hz
      | sym σ =>
        simp only [hs, Option.some.injEq, Sigma.mk.inj_iff] at hz
        rcases hz with ⟨rfl, h⟩
        cases h
  refine ⟨hno', ?_⟩
  apply RankedTree.ext
  funext z
  cases hs : s.tree.label (w ++ z) with
  | none =>
    have h1 : ((flatten t).subtree u hu).label z = none := by rw [hstep_all z, hs]
    have hL : (toRankedTree ((flatten t).subtree u hu) hno').label z = none := by
      cases h2 : (toRankedTree ((flatten t).subtree u hu) hno').label z with
      | none => rfl
      | some x =>
        rcases x with ⟨r, σ⟩
        have h3 := (toRankedTree_label_eq hno' z).mp h2
        rw [h1] at h3
        cases h3
    have hR : (toRankedTree (s.tree.subtree w hw) hno).label z = none := by
      cases h2 : (toRankedTree (s.tree.subtree w hw) hno).label z with
      | none => rfl
      | some x =>
        rcases x with ⟨r, σ⟩
        have h3 := (toRankedTree_label_eq hno z).mp h2
        rw [RankedTree.subtree_label, hs] at h3
        cases h3
    rw [hL, hR]
  | some x =>
    rcases x with ⟨r, sym⟩
    cases sym with
    | port j =>
      exact False.elim (hno ((hasPort_iff _).mpr
        ⟨z, j, by rw [RankedTree.subtree_label]; exact hs⟩))
    | sym σ =>
      have h1 : ((flatten t).subtree u hu).label z = some ⟨r, .sym σ⟩ := by rw [hstep_all z, hs]
      rw [(toRankedTree_label_eq hno' z).mpr h1]
      rw [(toRankedTree_label_eq hno z).mpr (by rw [RankedTree.subtree_label]; exact hs)]

/-- If `flatPos t u = some (.inside v w)` and `(s.tree.subtree w hw)` contains a port `j` at
relative path `w'`, then `w' ≠ []` and
`((flatten t).subtree u hu).subtree w' = flatten (t.subtree (v ++ [j.1]))`. -/
theorem flatten_subtree_of_hasPort_in_label {t : PreTerm (Clone S) n} {u v w w' : List ℕ}
    {k : ℕ} {s : Clone S k} {j : Fin k}
    (hu_pos : flatPos t u = some (.inside v w)) (hu : (flatten t).IsNode u)
    (hv : t.label v = some ⟨k, .sym s⟩) (hport : s.tree.label (w ++ w') = some ⟨0, .port j⟩) :
    w' ≠ [] ∧
    ∃ (hw' : ((flatten t).subtree u hu).IsNode w') (hvj : t.IsNode (v ++ [j.1])),
      ((flatten t).subtree u hu).subtree w' hw' = flatten (t.subtree (v ++ [j.1]) hvj) := by
  have hw'_ne : w' ≠ [] := by
    intro hnil
    subst hnil
    rcases flatPos_valid hu_pos with ⟨k', s', r, σ, hv', hw'⟩
    rw [hv] at hv'
    injection hv' with hp'
    cases hp'
    simp only [List.append_nil] at hport
    rw [hw'] at hport
    cases hport
  have hvj : t.IsNode (v ++ [j.1]) :=
    (t.isNode_append_singleton_iff v j.1).mpr ⟨k, .sym s, hv, j.2⟩
  have hjump : flatPos t (u ++ w') =
      match t.label (v ++ [j.1]) with
      | some ⟨_, .sym _⟩ => some (.inside (v ++ [j.1]) [])
      | some ⟨0, .port i⟩ => some (.portLeaf (v ++ [j.1]) i)
      | none => none := by
    rw [flatPos_append, hu_pos, Option.bind_some]
    exact foldlM_flatStep_to_port hv hport hw'_ne
  rcases (t.isNode_iff_exists (v ++ [j.1])).mp hvj with ⟨k', s', hs'⟩
  rw [hs'] at hjump
  cases s' with
  | port i =>
    have hw' : ((flatten t).subtree u hu).IsNode w' := by
      rw [RankedTree.subtree_isNode_iff, flatten_isNode_iff, hjump]
      rfl
    refine ⟨hw'_ne, hw', hvj, ?_⟩
    rw [RankedTree.subtree_subtree]
    exact flatten_subtree_of_portLeaf hjump ((RankedTree.subtree_isNode_iff _ _ _ _).mp hw') hvj
  | sym s' =>
    have hw' : ((flatten t).subtree u hu).IsNode w' := by
      rw [RankedTree.subtree_isNode_iff, flatten_isNode_iff, hjump]
      simp
    refine ⟨hw'_ne, hw', hvj, ?_⟩
    rw [RankedTree.subtree_subtree]
    exact flatten_subtree_of_inside_nil hjump
      ((RankedTree.subtree_isNode_iff _ _ _ _).mp hw') hvj

/-- Naturality of `flatPos` with respect to `Clone.map f`. -/
private theorem flatPos_map (f : RankedFun S T) (t : PreTerm (Clone S) n) (u : List ℕ) :
    flatPos (PreTerm.map (Clone.map f) n t) u = flatPos t u := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [flatPos_nil, flatPos_nil]
    unfold flatInit
    rw [PreTerm.map_label]
    cases h : t.label [] with
    | none => rfl
    | some x =>
      rcases x with ⟨k, s⟩
      cases s <;> simp
  | append_singleton xs d ih =>
    rw [flatPos_append_singleton, flatPos_append_singleton, ih]
    cases hxs : flatPos t xs with
    | none => rfl
    | some p =>
      simp only [Option.bind_some]
      cases p with
      | portLeaf v i => rfl
      | inside v w =>
        simp only [flatStep, PreTerm.map_label]
        cases hv : t.label v with
        | none => rfl
        | some x =>
          rcases x with ⟨k, s⟩
          cases s with
          | port i => simp
          | sym s =>
            simp only [Option.map_some, PortSym.map_sym, Clone.map_tree, PreTerm.map_label]
            cases hw : s.tree.label (w ++ [d]) with
            | none => rfl
            | some y =>
              rcases y with ⟨r, sym⟩
              cases sym with
              | sym σ => simp
              | port j =>
                simp only [Option.map_some, PortSym.map_port]
                cases hvj : t.label (v ++ [j.1]) with
                | none => rfl
                | some z =>
                  rcases z with ⟨k', s'⟩
                  cases s' <;> simp

/-- Naturality of flattening for pre-terms:
`flatten (PreTerm.map (Clone.map f) n t) = PreTerm.map f n (flatten t)`. -/
theorem flatten_map (f : RankedFun S T) (t : PreTerm (Clone S) n) :
    flatten (PreTerm.map (Clone.map f) n t) = PreTerm.map f n (flatten t) := by
  apply RankedTree.ext
  funext u
  rw [flatten_label, PreTerm.map_label, flatten_label, flatPos_map]
  cases hu : flatPos t u with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    cases p with
    | portLeaf v i => simp [flatRead]
    | inside v w =>
      simp only [flatRead, PreTerm.map_label]
      cases hv : t.label v with
      | none => rfl
      | some x =>
        rcases x with ⟨k, s⟩
        cases s with
        | port i => simp
        | sym s =>
          simp only [Option.map_some, PortSym.map_sym, Clone.map_tree, PreTerm.map_label]
          cases hw : s.tree.label w with
          | none => rfl
          | some y =>
            rcases y with ⟨r, sym⟩
            cases sym <;> simp

/-- Right unit law at the pre-term level: `flatten (PreTerm.map Clone.eta n t) = t`. -/
theorem flatten_map_eta (t : PreTerm S n) :
    flatten (PreTerm.map Clone.eta n t) = t := by
  have hpos : ∀ u : List ℕ,
      flatPos (PreTerm.map Clone.eta n t) u =
        match t.label u with
        | none => none
        | some ⟨0, .port i⟩ => some (.portLeaf u i)
        | some ⟨_, .sym _⟩ => some (.inside u []) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      rw [flatPos_nil]
      simp only [flatInit, PreTerm.map_label]
      cases h : t.label [] with
      | none => rfl
      | some x =>
        rcases x with ⟨k, s⟩
        cases s <;> simp
    | append_singleton xs d ih =>
      rw [flatPos_append_singleton, ih]
      cases hxs : t.label xs with
      | none =>
        have hnone : t.label (xs ++ [d]) = none := by
          cases h2 : t.label (xs ++ [d]) with
          | none => rfl
          | some _ =>
            have hnode : t.IsNode xs :=
              RankedTree.isNode_of_append_singleton (i := d)
                (RankedTree.isNode_of_label_eq_some h2)
            exact absurd hnode (RankedTree.not_isNode_of_label_eq_none hxs)
        simp [hnone]
      | some x =>
        rcases x with ⟨k, s⟩
        cases s with
        | port i =>
          have hnone : t.label (xs ++ [d]) = none :=
            RankedTree.label_append_cons_of_rank_zero hxs d []
          simp [flatStep, hnone]
        | sym σ =>
          simp only [Option.bind_some, flatStep, PreTerm.map_label, hxs,
            Option.map_some, PortSym.map_sym, List.nil_append, Clone.eta_label_singleton]
          split_ifs with hd
          · cases hxd : t.label (xs ++ [d]) with
            | none => simp [hxd]
            | some y =>
              rcases y with ⟨k', s'⟩
              cases s' <;> simp [hxd]
          · have hnone : t.label (xs ++ [d]) = none := by
              cases h2 : t.label (xs ++ [d]) with
              | none => rfl
              | some _ =>
                have hxd_node : t.IsNode (xs ++ [d]) := RankedTree.isNode_of_label_eq_some h2
                rcases (t.isNode_append_singleton_iff xs d).mp hxd_node with ⟨k', s', h', hlt⟩
                rw [hxs] at h'
                injection h' with hp'
                cases hp'
                exact absurd hlt hd
            simp [hnone]
  apply RankedTree.ext
  funext u
  rw [flatten_label, hpos u]
  cases hu : t.label u with
  | none => rfl
  | some x =>
    rcases x with ⟨k, s⟩
    cases s with
    | port i => rfl
    | sym σ => simp [flatRead, hu]

/-- Left unit law for flattening `(Clone.eta n t).tree`. -/
theorem flatten_eta_tree (t : Clone S n) :
    flatten (Clone.eta n t).tree = t.tree := by
  have hpos : ∀ u : List ℕ,
      flatPos (Clone.eta n t).tree u =
        match t.tree.label u with
        | none => none
        | some ⟨0, .port i⟩ => some (.portLeaf [i.1] i)
        | some ⟨_, .sym _⟩ => some (.inside [] u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      rw [flatPos_nil]
      rcases t.root_label_exists_sym with ⟨k, σ, hσ⟩
      simp [flatInit, hσ]
    | append_singleton xs d ih =>
      rw [flatPos_append_singleton, ih]
      cases hxs : t.tree.label xs with
      | none =>
        have hnone : t.tree.label (xs ++ [d]) = none := by
          cases h2 : t.tree.label (xs ++ [d]) with
          | none => rfl
          | some _ =>
            have hnode : t.tree.IsNode xs :=
              RankedTree.isNode_of_append_singleton (i := d)
                (RankedTree.isNode_of_label_eq_some h2)
            exact absurd hnode (RankedTree.not_isNode_of_label_eq_none hxs)
        simp [hnone]
      | some x =>
        rcases x with ⟨k, s⟩
        cases s with
        | port i =>
          have hnone : t.tree.label (xs ++ [d]) = none :=
            RankedTree.label_append_cons_of_rank_zero hxs d []
          simp [flatStep, hnone]
        | sym σ =>
          simp only [Option.bind_some, flatStep, Clone.eta_label_nil]
          cases hxd : t.tree.label (xs ++ [d]) with
          | none => rfl
          | some y =>
            rcases y with ⟨k', s'⟩
            cases s' with
            | sym σ' => simp
            | port j => simp [j.2]
  apply RankedTree.ext
  funext u
  rw [flatten_label, hpos u]
  cases hu : t.tree.label u with
  | none => rfl
  | some x =>
    rcases x with ⟨k, s⟩
    cases s with
    | port i => rfl
    | sym σ => simp [flatRead, hu]

end PreTerm

namespace Clone

variable {S : ℕ → Type u} {T : ℕ → Type v}

/-- Flattening `μ_S : C (C S) → C S` of the $\omega$-clone monad. -/
def mu : RankedFun (Clone (Clone S)) (Clone S) :=
  fun n t ↦
    { tree := PreTerm.flatten t.tree
      allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun i ↦ by
        rcases (PreTerm.allPortsUsed_iff _).mp t.allPortsUsed i with ⟨v, hv⟩
        have hv_node : t.tree.IsNode v := RankedTree.isNode_of_label_eq_some hv
        rcases PreTerm.flatPos_reach_node t.tree v hv_node with ⟨u, hu⟩
        rw [hv] at hu
        exact ⟨u, (PreTerm.flatten_label_port_iff t.tree u i).mpr ⟨v, hu⟩⟩
      root_not_port := (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ by
        rw [PreTerm.flatten_label_port_iff] at hi
        rcases hi with ⟨v, hv⟩
        rw [PreTerm.flatPos_nil] at hv
        rcases t.root_label_exists_sym with ⟨k, s, hs⟩
        simp [PreTerm.flatInit, hs] at hv }

/-- The underlying pre-term of `Clone.mu n t` is `PreTerm.flatten t.tree`. -/
@[simp]
theorem mu_tree (n : ℕ) (t : Clone (Clone S) n) :
    (Clone.mu n t).tree = PreTerm.flatten t.tree := by
  unfold mu
  rfl

/-- Naturality of flattening `μ`: `C f (μ t) = μ (C (C f) t)`. -/
theorem map_mu (f : RankedFun S T) (n : ℕ) (t : Clone (Clone S) n) :
    Clone.map f n (Clone.mu n t) = Clone.mu n (Clone.map (Clone.map f) n t) := by
  apply Clone.ext
  rw [map_tree, mu_tree, mu_tree, map_tree, PreTerm.flatten_map]

/-- Left unit law: `μ (η t) = t`. -/
@[simp]
theorem mu_eta (n : ℕ) (t : Clone S n) : Clone.mu n (Clone.eta n t) = t := by
  apply Clone.ext
  rw [mu_tree, PreTerm.flatten_eta_tree]

/-- Right unit law: `μ (C η t) = t`. -/
@[simp]
theorem mu_map_eta (n : ℕ) (t : Clone S n) :
    Clone.mu n (Clone.map Clone.eta n t) = t := by
  apply Clone.ext
  rw [mu_tree, map_tree, PreTerm.flatten_map_eta]

/-- Associativity correspondence between `flatPos (flatten t)` and `flatPos (map mu t)`. -/
private theorem flatPos_flatten_assoc {n : ℕ} (t : PreTerm (Clone (Clone S)) n) (u : List ℕ) :
    (PreTerm.flatPos (PreTerm.flatten t) u = none ∧
        PreTerm.flatPos (PreTerm.map Clone.mu n t) u = none) ∨
    (∃ (u_mid v : List ℕ) (i : Fin n),
        PreTerm.flatPos (PreTerm.flatten t) u = some (.portLeaf u_mid i) ∧
        PreTerm.flatPos t u_mid = some (.portLeaf v i) ∧
        PreTerm.flatPos (PreTerm.map Clone.mu n t) u = some (.portLeaf v i)) ∨
    (∃ (u_mid v w z x : List ℕ) (k : ℕ) (R : Clone (Clone S) k),
        t.label v = some ⟨k, .sym R⟩ ∧
        PreTerm.flatPos (PreTerm.flatten t) u = some (.inside u_mid x) ∧
        PreTerm.flatPos t u_mid = some (.inside v w) ∧
        PreTerm.flatPos (PreTerm.map Clone.mu n t) u = some (.inside v z) ∧
        PreTerm.flatPos R.tree z = some (.inside w x)) := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [PreTerm.flatPos_nil, PreTerm.flatPos_nil]
    rcases (t.isNode_iff_exists []).mp t.isNode_nil with ⟨k, s, hs⟩
    cases s with
    | port i =>
      right; left
      refine ⟨[], [], i, ?_, ?_, ?_⟩
      · simp [PreTerm.flatInit, PreTerm.flatten_label, hs, PreTerm.flatRead]
      · simp [PreTerm.flatInit, hs]
      · simp [PreTerm.flatInit, hs]
    | sym R =>
      right; right
      rcases R.root_label_exists_sym with ⟨k', s', hs'⟩
      refine ⟨[], [], [], [], [], k, R, hs, ?_, ?_, ?_, ?_⟩
      · simp [PreTerm.flatInit, PreTerm.flatten_label, hs, PreTerm.flatRead, hs']
      · simp [PreTerm.flatInit, hs]
      · simp [PreTerm.flatInit, hs]
      · simp [PreTerm.flatInit, hs']
  | append_singleton xs d ih =>
    rw [PreTerm.flatPos_append_singleton, PreTerm.flatPos_append_singleton]
    rcases ih with ⟨hL, hR⟩ | ⟨u_mid, v, i, hL, hM, hR⟩ |
      ⟨u_mid, v, w, z, x, k, R, htv, hL, hM, hR, hS⟩
    · left; simp [hL, hR]
    · left; simp [hL, hR, PreTerm.flatStep]
    · simp only [hL, hR, Option.bind_some]
      rcases PreTerm.flatPos_valid hS with ⟨m, s, r, σ, hSw, hsx⟩
      have hflat_mid : (PreTerm.flatten t).label u_mid = some ⟨m, .sym s⟩ := by
        simp [PreTerm.flatten_label, hM, PreTerm.flatRead, htv, hSw]
      have hmap_v : (PreTerm.map Clone.mu n t).label v = some ⟨k, .sym (Clone.mu k R)⟩ := by
        simp [htv]
      have hSz_step :
          PreTerm.flatPos R.tree (z ++ [d]) = PreTerm.flatStep R.tree (.inside w x) d := by
        rw [PreTerm.flatPos_append_singleton, hS, Option.bind_some]
      simp only [PreTerm.flatStep, hflat_mid, hmap_v, mu_tree]
      cases hsxd : s.tree.label (x ++ [d]) with
      | none =>
        left
        have hnone : (PreTerm.flatten R.tree).label (z ++ [d]) = none := by
          rw [PreTerm.flatten_label, hSz_step]
          simp [PreTerm.flatStep, hSw, hsxd]
        simp [hnone]
      | some y =>
        rcases y with ⟨r', sym'⟩
        cases sym' with
        | sym σ' =>
          right; right
          have hSzd : PreTerm.flatPos R.tree (z ++ [d]) = some (.inside w (x ++ [d])) := by
            rw [hSz_step]
            simp [PreTerm.flatStep, hSw, hsxd]
          have hlbl : (PreTerm.flatten R.tree).label (z ++ [d]) = some ⟨r', .sym σ'⟩ := by
            rw [PreTerm.flatten_label, hSzd]
            simp [PreTerm.flatRead, hSw, hsxd]
          simp only [hlbl]
          exact ⟨u_mid, v, w, z ++ [d], x ++ [d], k, R, htv, rfl, hM, rfl, hSzd⟩
        | port j =>
          have hSwj_node : R.tree.IsNode (w ++ [j.1]) :=
            (R.tree.isNode_append_singleton_iff w j.1).mpr ⟨m, .sym s, hSw, j.2⟩
          rcases (R.tree.isNode_iff_exists (w ++ [j.1])).mp hSwj_node with ⟨m', swj, hSwj⟩
          have hmid_step : PreTerm.flatPos t (u_mid ++ [j.1]) =
              PreTerm.flatStep t (.inside v w) j.1 := by
            rw [PreTerm.flatPos_append_singleton, hM, Option.bind_some]
          cases swj with
          | sym s' =>
            right; right
            have hM' : PreTerm.flatPos t (u_mid ++ [j.1]) = some (.inside v (w ++ [j.1])) := by
              rw [hmid_step]
              simp [PreTerm.flatStep, htv, hSwj]
            have hflat_mid' : (PreTerm.flatten t).label (u_mid ++ [j.1]) = some ⟨m', .sym s'⟩ := by
              rw [PreTerm.flatten_label, hM']
              simp [PreTerm.flatRead, htv, hSwj]
            have hSzd : PreTerm.flatPos R.tree (z ++ [d]) = some (.inside (w ++ [j.1]) []) := by
              rw [hSz_step]
              simp [PreTerm.flatStep, hSw, hsxd, hSwj]
            rcases s'.root_label_exists_sym with ⟨r'', σ'', hσ''⟩
            have hlbl : (PreTerm.flatten R.tree).label (z ++ [d]) = some ⟨r'', .sym σ''⟩ := by
              rw [PreTerm.flatten_label, hSzd]
              simp [PreTerm.flatRead, hSwj, hσ'']
            simp only [hflat_mid', hlbl]
            exact ⟨u_mid ++ [j.1], v, w ++ [j.1], z ++ [d], [], k, R, htv, rfl, hM', rfl, hSzd⟩
          | port l =>
            have hSzd : PreTerm.flatPos R.tree (z ++ [d]) = some (.portLeaf (w ++ [j.1]) l) := by
              rw [hSz_step]
              simp [PreTerm.flatStep, hSw, hsxd, hSwj]
            have hlbl : (PreTerm.flatten R.tree).label (z ++ [d]) = some ⟨0, .port l⟩ := by
              rw [PreTerm.flatten_label, hSzd]
              rfl
            have htvl_node : t.IsNode (v ++ [l.1]) :=
              (t.isNode_append_singleton_iff v l.1).mpr ⟨k, .sym R, htv, l.2⟩
            rcases (t.isNode_iff_exists (v ++ [l.1])).mp htvl_node with ⟨k', tvl, htvl⟩
            cases tvl with
            | port i =>
              right; left
              have hM' : PreTerm.flatPos t (u_mid ++ [j.1]) = some (.portLeaf (v ++ [l.1]) i) := by
                rw [hmid_step]
                simp [PreTerm.flatStep, htv, hSwj, htvl]
              have hflat_mid' : (PreTerm.flatten t).label (u_mid ++ [j.1]) = some ⟨0, .port i⟩ := by
                rw [PreTerm.flatten_label, hM']
                rfl
              have hmap_vl : (PreTerm.map Clone.mu n t).label (v ++ [l.1]) = some ⟨0, .port i⟩ := by
                simp [htvl]
              simp only [hflat_mid', hlbl, hmap_vl]
              exact ⟨u_mid ++ [j.1], v ++ [l.1], i, rfl, hM', rfl⟩
            | sym R' =>
              right; right
              have hM' : PreTerm.flatPos t (u_mid ++ [j.1]) = some (.inside (v ++ [l.1]) []) := by
                rw [hmid_step]
                simp [PreTerm.flatStep, htv, hSwj, htvl]
              rcases R'.root_label_exists_sym with ⟨m'', s'', hs''⟩
              have hflat_mid' :
                  (PreTerm.flatten t).label (u_mid ++ [j.1]) = some ⟨m'', .sym s''⟩ := by
                rw [PreTerm.flatten_label, hM']
                simp [PreTerm.flatRead, htvl, hs'']
              have hmap_vl :
                  (PreTerm.map Clone.mu n t).label (v ++ [l.1]) =
                    some ⟨k', .sym (Clone.mu k' R')⟩ := by
                simp [htvl]
              have hR'_init : PreTerm.flatPos R'.tree [] = some (.inside [] []) := by
                simp [PreTerm.flatPos_nil, PreTerm.flatInit, hs'']
              simp only [hflat_mid', hlbl, hmap_vl]
              exact ⟨u_mid ++ [j.1], v ++ [l.1], [], [], [], k', R', htvl, rfl, hM', rfl, hR'_init⟩

/-- Associativity of flattening: `μ (μ t) = μ (C μ t)`. -/
theorem mu_mu (n : ℕ) (t : Clone (Clone (Clone S)) n) :
    Clone.mu n (Clone.mu n t) = Clone.mu n (Clone.map Clone.mu n t) := by
  apply Clone.ext
  apply RankedTree.ext
  funext u
  rw [mu_tree, mu_tree, mu_tree, map_tree, PreTerm.flatten_label, PreTerm.flatten_label]
  rcases flatPos_flatten_assoc t.tree u with
    ⟨hL, hR⟩ | ⟨u_mid, v, i, hL, _, hR⟩ | ⟨u_mid, v, w, z, x, k, R, htv, hL, hM, hR, hS⟩
  · rw [hL, hR]
    rfl
  · rw [hL, hR]
    rfl
  · rw [hL, hR]
    simp only [Option.bind_some, PreTerm.flatRead]
    rcases PreTerm.flatPos_valid hS with ⟨m, s, r, σ, hSw, hsx⟩
    have hflat_mid : (PreTerm.flatten t.tree).label u_mid = some ⟨m, .sym s⟩ := by
      simp [PreTerm.flatten_label, hM, PreTerm.flatRead, htv, hSw]
    have hmap_v : (PreTerm.map Clone.mu n t.tree).label v = some ⟨k, .sym (Clone.mu k R)⟩ := by
      simp [htv]
    have hSz : (Clone.mu k R).tree.label z = some ⟨r, .sym σ⟩ := by
      simp [mu_tree, PreTerm.flatten_label, hS, PreTerm.flatRead, hSw, hsx]
    rw [hflat_mid, hmap_v]
    simp only [hsx, hSz]

end Clone

end Papers.arxiv_1804_06667

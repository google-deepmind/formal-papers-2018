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

public import Papers.arxiv_1804_06667.ProfileGame
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Range

/-!
# Regular Tree Languages and Rank-Wise Finite $\omega$-Clones

Completes the proof of Theorem 1 (`thm:regular-algebra-languages`, Bojańczyk and Klin,
`arXiv:1804.06667`, Section 3): every regular tree language is recognized by a finitely generated,
rank-wise finite $\omega$-clone.

Using `compAccepts_of_mem_termProfile_mu` from `ProfileGame.lean` and the converse extraction of a
parity run on `Clone.mu n t` from a winning strategy in `compGame`, we prove `termProfile_mu_eq`
and construct the quotient profile $\omega$-clone `profileOmegaClone A hN`.

## Main definitions

* `ParityTreeAutomaton.ProfileCarrier` : the rank-`n` carrier of the profile $\omega$-clone.
* `ParityTreeAutomaton.profileOmegaClone` : the rank-wise finite, finitely generated profile
  $\omega$-clone of `A`.

## Main results

* `ParityTreeAutomaton.termProfile_mu_eq` : composition invariance of `termProfile`.
* `ParityTreeAutomaton.profileOmegaClone_rankWiseFinite` : `profileOmegaClone A hN` is rank-wise
  finite.
* `ParityTreeAutomaton.profileOmegaClone_isFinitelyGenerated` : `profileOmegaClone A hN` is
  finitely generated.
* `ParityTreeAutomaton.profileOmegaClone_recognizes` : `profileOmegaClone A hN` recognizes
  `A.language`.
* `regular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone` : Theorem 1
  (`thm:regular-algebra-languages`).
-/

public section

namespace Papers.arxiv_1804_06667

universe u

namespace ParityTreeAutomaton

variable {S : ℕ → Type u}

/-! #### Direction `(⇐)`: Winning strategy in `compGame` yields a parity run on `Clone.mu n t` -/

/-- State maintained while tracing a path `u` through `Clone.mu n t` using a winning strategy `τ`
in `compGame`. -/
private structure TraceState (A : ParityTreeAutomaton S) {N n : ℕ}
    (t : Clone (Clone S) n) : Type u where
  v : List ℕ
  w : List ℕ
  k : ℕ
  s : Clone S k
  hv : t.tree.label v = some ⟨k, .sym s⟩
  hist : List (CompVertex A N)
  q : A.State
  mCum : Fin N
  R : Set (A.State × Fin N × Fin k)
  run : A.TermRun s

/-- Result of tracing a path `u` through `Clone.mu n t`. -/
private inductive TraceResult (A : ParityTreeAutomaton S) {N n : ℕ}
    (t : Clone (Clone S) n) : Type u
  | inside (st : TraceState A (N := N) t) : TraceResult A t
  | portLeaf (v : List ℕ) (i : Fin n) (q : A.State) (mCum mStep : Fin N)
      (hist : List (CompVertex A N)) : TraceResult A t
  | outside : TraceResult A t

/-- Build a `TraceState` at macro-node `v` with label `s` from a conforming history `l_even`
ending at `.even v q mCum mStep`, given strategy `τ`. -/
private noncomputable def enterMacro (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : Clone (Clone S) n)
    (τ : List (CompVertex A N) → CompVertex A N)
    (v : List ℕ) (k : ℕ) (s : Clone S k) (hv : t.tree.label v = some ⟨k, .sym s⟩)
    (q : A.State) (mCum : Fin N) (l_even : List (CompVertex A N)) :
    TraceResult A (N := N) t := by
  classical
  exact if h : ∃ R : Set (A.State × Fin N × Fin k),
      τ l_even = .odd v q mCum k R ∧ (q, R) ∈ termProfile A hN k s then
    let R := Classical.choose h
    have hmem : (q, R) ∈ termProfile A hN k s := (Classical.choose_spec h).2
    let run := Classical.choose ((mem_termProfile_iff A hN k s q R).mp hmem)
    .inside
      { v := v
        w := []
        k := k
        s := s
        hv := hv
        hist := l_even ++ [τ l_even]
        q := q
        mCum := mCum
        R := R
        run := run }
  else .outside

private theorem enterMacro_of_exists (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : Clone (Clone S) n)
    (τ : List (CompVertex A N) → CompVertex A N)
    {v : List ℕ} {k : ℕ} {s : Clone S k} (hv : t.tree.label v = some ⟨k, .sym s⟩)
    {q : A.State} {mCum : Fin N} {l_even : List (CompVertex A N)}
    (hex : ∃ R : Set (A.State × Fin N × Fin k),
      τ l_even = .odd v q mCum k R ∧ (q, R) ∈ termProfile A hN k s) :
    ∃ st : TraceState A (N := N) t,
      enterMacro A hN t τ v k s hv q mCum l_even = .inside st ∧
      st.v = v ∧ st.w = [] ∧ st.k = k ∧
      HEq st.s s ∧
      st.hist = l_even ++ [τ l_even] ∧
      st.q = q ∧ st.mCum = mCum ∧
      τ l_even = .odd v q mCum st.k st.R ∧
      st.run.state [] = q ∧ st.run.IsParity ∧
      ∀ (u : List ℕ) (j : Fin st.k),
        st.s.tree.label u = some ⟨0, .port j⟩ →
        (st.run.state u, ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y)) u,
          maxPrioPath_lt (fun y ↦ hN (st.run.state y)) u⟩, j) ∈ st.R := by
  unfold enterMacro
  simp only [hex, ↓reduceDIte]
  set R := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hrun_spec := Classical.choose_spec ((mem_termProfile_iff A hN k s q R).mp hspec.2)
  exact ⟨_, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl, hspec.1, hrun_spec.1, hrun_spec.2.1,
    hrun_spec.2.2⟩

/-- Single-direction transition for `TraceResult`. -/
private noncomputable def traceStep (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : Clone (Clone S) n)
    (τ : List (CompVertex A N) → CompVertex A N)
    (res : TraceResult A (N := N) t) (d : ℕ) : TraceResult A (N := N) t :=
  match res with
  | .outside => .outside
  | .portLeaf _ _ _ _ _ _ => .outside
  | .inside st =>
    match st.s.tree.label (st.w ++ [d]) with
    | none => .outside
    | some ⟨_, .sym _⟩ => .inside { st with w := st.w ++ [d] }
    | some ⟨0, .port j⟩ =>
      let q' := st.run.state (st.w ++ [d])
      let m' : Fin N := ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y)) (st.w ++ [d]),
        maxPrioPath_lt (fun y ↦ hN (st.run.state y)) (st.w ++ [d])⟩
      let mCum' := finMax st.mCum m'
      let v' := st.v ++ [j.1]
      let l_even := st.hist ++ [.even v' q' mCum' m']
      match hv' : t.tree.label v' with
      | none => .outside
      | some ⟨0, .port i⟩ => .portLeaf v' i q' mCum' m' l_even
      | some ⟨k', .sym s'⟩ => enterMacro A hN t τ v' k' s' hv' q' mCum' l_even

/-- Conforming finite play predicate for Even's strategy `τ` in `G` starting from `v₀`. -/
private def IsConfPlay {V : Type u} (G : ParityGame V) (τ : List V → V) (v₀ : V)
    (l : List V) : Prop :=
  ∃ hne : l ≠ [],
    l.head hne = v₀ ∧
    (∀ (i : ℕ) (hi : i + 1 < l.length), G.edge l[i] l[i + 1]) ∧
    (∀ (i : ℕ) (hi : i + 1 < l.length), G.owner l[i] = .even → l[i + 1] = τ (l.take (i + 1)))

private theorem isConfPlay_singleton {V : Type u} (G : ParityGame V) (τ : List V → V) (v₀ : V) :
    IsConfPlay G τ v₀ [v₀] :=
  ⟨by simp, rfl, fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩

private theorem isConfPlay_append_even {V : Type u} {G : ParityGame V} {τ : List V → V} {v₀ : V}
    {l : List V} (hl : IsConfPlay G τ v₀ l)
    (hwin : G.IsHistWinningFrom .even τ v₀)
    (hown : ∀ hne : l ≠ [], G.owner (l.getLast hne) = .even) :
    IsConfPlay G τ v₀ (l ++ [τ l]) ∧
      ∀ hne : l ≠ [], G.edge (l.getLast hne) (τ l) := by
  rcases hl with ⟨hne, hhead, hchain, hconf⟩
  have hedge_last : G.edge (l.getLast hne) (τ l) :=
    ((ParityGame.isHistWinningFrom_iff _ _ _ _).mp hwin).1 l hne hhead hchain hconf (hown hne)
  refine ⟨⟨by simp, by simpa [List.head_append_of_ne_nil hne], ?_, ?_⟩, fun _ ↦ hedge_last⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < l.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact hchain i hlt
    · have hi_eq : i = l.length - 1 := by omega
      have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
      rw [List.getElem_append_left (by omega),
        List.getElem_append_right (by omega)]
      have hidx : i + 1 - l.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      have hlast : l[i]'(by omega) = l.getLast hne := by
        simp only [hi_eq, ← List.getLast_eq_getElem hne]
      rw [hlast]
      exact hedge_last
  · intro i hi hown_i
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < l.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt)] at hown_i
      rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hconf i hlt hown_i
    · have hi_eq : i + 1 = l.length := by omega
      rw [List.getElem_append_right (by omega),
        List.take_append_of_le_length (by omega)]
      simp only [List.getElem_singleton, hi_eq, List.take_length]

private theorem isConfPlay_append_odd {V : Type u} {G : ParityGame V} {τ : List V → V} {v₀ : V}
    {l : List V} (hl : IsConfPlay G τ v₀ l) {w : V}
    (hown : ∀ hne : l ≠ [], G.owner (l.getLast hne) = .odd)
    (hedge : ∀ hne : l ≠ [], G.edge (l.getLast hne) w) :
    IsConfPlay G τ v₀ (l ++ [w]) := by
  rcases hl with ⟨hne, hhead, hchain, hconf⟩
  refine ⟨by simp, by simpa [List.head_append_of_ne_nil hne], ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < l.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact hchain i hlt
    · have hi_eq : i = l.length - 1 := by omega
      have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - l.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      have hlast : l[i]'(by omega) = l.getLast hne := by
        simp only [hi_eq, ← List.getLast_eq_getElem hne]
      rw [hlast]
      exact hedge hne
  · intro i hi hown_i
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < l.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt)] at hown_i
      rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hconf i hlt hown_i
    · have hi_eq : i = l.length - 1 := by omega
      rw [List.getElem_append_left (by omega)] at hown_i
      have hlast : l[i]'(by omega) = l.getLast hne := by
        simp only [hi_eq, ← List.getLast_eq_getElem hne]
      rw [hlast, hown hne] at hown_i
      cases hown_i

private theorem mem_termProfile_mu_of_compAccepts (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : Clone (Clone S) n)
    (q₀ : A.State) (R_tgt : Set (A.State × Fin N × Fin n))
    (hacc : compAccepts A hN (Clone.map (termProfile A hN) n t) (q₀, R_tgt)) :
    (q₀, R_tgt) ∈ termProfile A hN n (Clone.mu n t) := by
  classical
  rcases (compAccepts_iff A hN _ _).mp hacc with ⟨τ, hwin⟩
  let T := Clone.map (termProfile A hN) n t
  let G := compGame A T R_tgt
  let v₀ : CompVertex A N := .even [] q₀ ⟨A.prio q₀, hN q₀⟩ ⟨A.prio q₀, hN q₀⟩
  have hroot := t.root_label_exists_sym
  let k₀ := Classical.choose hroot
  let s₀ := Classical.choose (Classical.choose_spec hroot)
  have hs₀ : t.tree.label [] = some ⟨k₀, .sym s₀⟩ :=
    Classical.choose_spec (Classical.choose_spec hroot)
  let initRes : TraceResult A (N := N) t :=
    enterMacro A hN t τ [] k₀ s₀ hs₀ q₀ ⟨A.prio q₀, hN q₀⟩ [v₀]
  let tracePos : List ℕ → TraceResult A (N := N) t :=
    fun u ↦ u.foldl (traceStep A hN t τ) initRes
  let stateOf : List ℕ → A.State := fun u ↦
    match tracePos u with
    | .inside st => st.run.state st.w
    | .portLeaf _ _ q _ _ _ => q
    | .outside => A.init
  -- Helper: from a valid `IsConfPlay` ending at `.even v q mCum mStep` where `t.tree.label v =
  -- some ⟨k, .sym s⟩`, `τ` chooses a legal `.odd v q mCum k R` with `(q, R) ∈ termProfile s`.
  have hlegal_even : ∀ (l : List (CompVertex A N)) (v : List ℕ) (k : ℕ) (s : Clone S k)
      (q : A.State) (mCum mStep : Fin N),
      IsConfPlay G τ v₀ l →
      (∀ hne : l ≠ [], l.getLast hne = .even v q mCum mStep) →
      t.tree.label v = some ⟨k, .sym s⟩ →
      ∃ R : Set (A.State × Fin N × Fin k),
        τ l = .odd v q mCum k R ∧ (q, R) ∈ termProfile A hN k s := by
    intro l v k s q mCum mStep hl hlast hv
    have hstep := isConfPlay_append_even hl hwin (fun hne ↦ by rw [hlast hne]; rfl)
    rcases hl with ⟨hne, _, _, _⟩
    have hedge := hstep.2 hne
    rw [hlast hne] at hedge
    cases hτ : τ l with
    | even _ _ _ _ => rw [hτ] at hedge; exact False.elim hedge
    | winEven =>
      rw [hτ] at hedge
      rcases hedge with ⟨i, hTi, _⟩
      dsimp only [T] at hTi
      rw [Clone.map_tree, PreTerm.map_label, hv] at hTi
      simp only [Option.map_some, PortSym.map_sym, Option.some.injEq, Sigma.mk.inj_iff] at hTi
      rcases hTi with ⟨rfl, h⟩
      cases h
    | odd v' q' mCum' k' R =>
      rw [hτ] at hedge
      rcases hedge with ⟨rfl, rfl, rfl, P, hTP, hqR⟩
      dsimp only [T] at hTP
      rw [Clone.map_tree, PreTerm.map_label, hv] at hTP
      simp only [Option.map_some, PortSym.map_sym, Option.some.injEq, Sigma.mk.inj_iff] at hTP
      rcases hTP with ⟨rfl, hP⟩
      cases hP
      exact ⟨R, rfl, hqR⟩
  -- Core invariant along every path `u : List ℕ` where `flatPos t.tree u = some p`.
  have hinv : ∀ u : List ℕ,
      match PreTerm.flatPos t.tree u with
      | none => True
      | some (.inside v w) =>
          ∃ st : TraceState A (N := N) t,
            tracePos u = .inside st ∧
            st.v = v ∧ st.w = w ∧
            w.length ≤ u.length ∧
            u = u.take (u.length - w.length) ++ w ∧
            IsConfPlay G τ v₀ st.hist ∧
            (∀ hne : st.hist ≠ [],
              st.hist.getLast hne = .odd st.v st.q st.mCum st.k st.R) ∧
            st.run.state [] = st.q ∧
            st.run.IsParity ∧
            (∀ (z : List ℕ) (j : Fin st.k),
              st.s.tree.label z = some ⟨0, .port j⟩ →
              (st.run.state z, ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y)) z,
                maxPrioPath_lt (fun y ↦ hN (st.run.state y)) z⟩, j) ∈ st.R) ∧
            st.mCum.1 = maxPrioPath (fun y ↦ A.prio (stateOf y)) (u.take (u.length - w.length)) ∧
            (∀ i ≤ w.length,
              stateOf (u.take (u.length - w.length) ++ w.take i) = st.run.state (w.take i))
      | some (.portLeaf v i) =>
          ∃ (q : A.State) (mCum mStep : Fin N) (l_even : List (CompVertex A N)),
            tracePos u = .portLeaf v i q mCum mStep l_even ∧
            IsConfPlay G τ v₀ l_even ∧
            (∀ hne : l_even ≠ [], l_even.getLast hne = .even v q mCum mStep) ∧
            stateOf u = q ∧
            mCum.1 = maxPrioPath (fun y ↦ A.prio (stateOf y)) u := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      rw [PreTerm.flatPos_nil, PreTerm.flatInit_of_sym hs₀]
      have hex₀ := hlegal_even [v₀] [] k₀ s₀ q₀ ⟨A.prio q₀, hN q₀⟩ ⟨A.prio q₀, hN q₀⟩
        (isConfPlay_singleton G τ v₀) (fun _ ↦ rfl) hs₀
      rcases enterMacro_of_exists A hN t τ hs₀ hex₀ with
        ⟨st, hst, hv_eq, hw_eq, hk_eq, _, hhist_eq, hq_eq, hm_eq, hτ_eq, hrun0, hpar_st, hport_st⟩
      have htp0 : tracePos [] = .inside st := hst
      have hconf0 : IsConfPlay G τ v₀ st.hist := by
        rw [hhist_eq]
        exact (isConfPlay_append_even (isConfPlay_singleton G τ v₀) hwin (fun _ ↦ rfl)).1
      refine ⟨st, htp0, hv_eq, hw_eq, by simp, by simp, hconf0, ?_, ?_,
        hpar_st, hport_st, ?_, ?_⟩
      · intro hne
        simp only [List.getLast_eq_getElem, hhist_eq]
        simp [hτ_eq, hv_eq, hq_eq, hm_eq]
      · rw [hq_eq]; exact hrun0
      · simp only [hw_eq, List.length_nil, Nat.sub_zero, List.take_nil, maxPrioPath_nil,
          stateOf, htp0, hrun0, hm_eq]
      · intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        simp [stateOf, htp0, hw_eq]
    | append_singleton xs d ih =>
      rw [PreTerm.flatPos_append_singleton]
      cases hxs : PreTerm.flatPos t.tree xs with
      | none => simp
      | some p =>
        rw [hxs] at ih
        simp only [Option.bind_some]
        cases p with
        | portLeaf v i =>
          rw [PreTerm.flatStep_portLeaf]
          trivial
        | inside v w =>
          rcases ih with ⟨st, htp_xs, rfl, rfl, hlen_w, hxs_eq, hconf_st, hlast_st, hrun0,
            hpar_st, hport_st, hmc_st, hpref_st⟩
          have htp_step : tracePos (xs ++ [d]) = traceStep A hN t τ (.inside st) d := by
            simp only [tracePos, List.foldl_append, List.foldl_cons, List.foldl_nil, htp_xs]
          cases hwd : st.s.tree.label (st.w ++ [d]) with
          | none =>
            have hstep_none : PreTerm.flatStep t.tree (.inside st.v st.w) d = none := by
              cases hs : PreTerm.flatStep t.tree (.inside st.v st.w) d with
              | none => rfl
              | some q =>
                have hv_pos :=
                  (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hxs)
                rcases hv_pos with ⟨k', s', r', σ', hv', hw'⟩
                rw [st.hv] at hv'
                injection hv' with hp
                cases hp
                have hsome : (PreTerm.flatStep t.tree (.inside st.v st.w) d).isSome = true := by
                  rw [hs]; rfl
                rcases (PreTerm.flatStep_isSome_iff (PreTerm.flatPos_valid hxs) d).mp hsome with
                  ⟨r'', sym'', hread, hdlt⟩
                rw [PreTerm.flatRead_inside_sym st.hv hw'] at hread
                injection hread with hp'
                cases hp'
                have hnode : st.s.tree.IsNode (st.w ++ [d]) :=
                  (st.s.tree.isNode_append_singleton_iff st.w d).mpr ⟨r', .sym σ', hw', hdlt⟩
                exact absurd hnode (RankedTree.not_isNode_of_label_eq_none hwd)
            rw [hstep_none]
            trivial
          | some symd =>
            rcases symd with ⟨r, sym⟩
            cases sym with
            | sym σ =>
              rw [PreTerm.flatStep_inside_sym st.hv hwd]
              -- Stay inside the same macro-node `st.v`.
              let st' : TraceState A (N := N) t := { st with w := st.w ++ [d] }
              have htp_eq : tracePos (xs ++ [d]) = .inside st' := by
                rw [htp_step]
                simp [traceStep, hwd, st']
              have hlen_w' : (st.w ++ [d]).length ≤ (xs ++ [d]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              have hstart_eq : (xs ++ [d]).take ((xs ++ [d]).length - (st.w ++ [d]).length) =
                  xs.take (xs.length - st.w.length) := by
                simp only [List.length_append, List.length_singleton,
                  Nat.add_sub_add_right]
                rw [List.take_append_of_le_length (Nat.sub_le _ _)]
              refine ⟨st', htp_eq, rfl, rfl, hlen_w', ?_, hconf_st, hlast_st, hrun0,
                hpar_st, hport_st, ?_, ?_⟩
              · rw [hstart_eq, ← List.append_assoc, ← hxs_eq]
              · rw [hstart_eq]
                exact hmc_st
              · intro i hi
                rw [hstart_eq]
                by_cases hlt : i ≤ st.w.length
                · rw [List.take_append_of_le_length hlt]
                  exact hpref_st i hlt
                · have hi_eq : i = (st.w ++ [d]).length := by
                    simp only [List.length_append, List.length_singleton] at hi ⊢; omega
                  rw [hi_eq, List.take_length, ← List.append_assoc, ← hxs_eq]
                  simp [stateOf, htp_eq, st']
            | port j =>
              -- Cross a port leaf of `st.s` to `v' = st.v ++ [j.1]`.
              let q' := st.run.state (st.w ++ [d])
              let m' : Fin N := ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y)) (st.w ++ [d]),
                maxPrioPath_lt (fun y ↦ hN (st.run.state y)) (st.w ++ [d])⟩
              let mCum' := finMax st.mCum m'
              let v' := st.v ++ [j.1]
              let l_even := st.hist ++ [.even v' q' mCum' m']
              have hmemR : (q', m', j) ∈ st.R := hport_st (st.w ++ [d]) j hwd
              have hconf_even : IsConfPlay G τ v₀ l_even :=
                isConfPlay_append_odd hconf_st
                  (fun hne ↦ by rw [hlast_st hne]; rfl)
                  (fun hne ↦ by
                    rw [hlast_st hne]
                    exact ⟨j, rfl, rfl, hmemR⟩)
              have hlast_even : ∀ hne : l_even ≠ [],
                  l_even.getLast hne = .even v' q' mCum' m' :=
                fun _ ↦ List.getLast_append_singleton _
              -- Show `mCum'.1 = maxPrioPath (A.prio ∘ stateOf) (xs ++ [d])` as soon as
              -- `stateOf (xs ++ [d]) = q'`.
              have hmCum'_eq : stateOf (xs ++ [d]) = q' →
                  mCum'.1 = maxPrioPath (fun y ↦ A.prio (stateOf y)) (xs ++ [d]) := by
                intro hst_end
                have hxs_d : xs ++ [d] = xs.take (xs.length - st.w.length) ++ (st.w ++ [d]) := by
                  rw [← List.append_assoc, ← hxs_eq]
                have hcongr : maxPrioPath (fun y ↦ A.prio (st.run.state y)) (st.w ++ [d]) =
                    maxPrioPath (fun y ↦ A.prio (stateOf
                      (xs.take (xs.length - st.w.length) ++ y))) (st.w ++ [d]) := by
                  apply maxPrioPath_congr
                  intro i hi
                  by_cases hle : i ≤ st.w.length
                  · rw [List.take_append_of_le_length hle, hpref_st i hle]
                  · have hi_eq : i = (st.w ++ [d]).length := by
                      simp only [List.length_append, List.length_singleton] at hi ⊢; omega
                    rw [hi_eq, List.take_length, ← hxs_d, hst_end]
                change max st.mCum.1 m'.1 = _
                rw [hmc_st, hxs_d, maxPrioPath_append]
                congr 1
              cases hv' : t.tree.label v' with
              | none =>
                have hv'node : t.tree.IsNode v' :=
                  (t.tree.isNode_append_singleton_iff st.v j.1).mpr ⟨st.k, .sym st.s, st.hv, j.2⟩
                exact absurd hv'node (RankedTree.not_isNode_of_label_eq_none hv')
              | some symv' =>
                rcases symv' with ⟨k', sv'⟩
                cases sv' with
                | port i =>
                  rw [PreTerm.flatStep_inside_port_port st.hv hwd hv']
                  have htp_eq : tracePos (xs ++ [d]) = .portLeaf v' i q' mCum' m' l_even := by
                    rw [htp_step]
                    unfold traceStep
                    simp only [hwd]
                    split
                    · rename_i hnone; rw [hv'] at hnone; cases hnone
                    · rename_i i' hpt
                      rw [hv'] at hpt
                      injection hpt with hp
                      cases hp
                      rfl
                    · rename_i k'' s'' hsym; rw [hv'] at hsym; cases hsym
                  have hst_end : stateOf (xs ++ [d]) = q' := by simp [stateOf, htp_eq]
                  exact ⟨q', mCum', m', l_even, htp_eq, hconf_even, hlast_even, hst_end,
                    hmCum'_eq hst_end⟩
                | sym s' =>
                  rw [PreTerm.flatStep_inside_port_sym st.hv hwd hv']
                  have hex' := hlegal_even l_even v' k' s' q' mCum' m' hconf_even hlast_even hv'
                  rcases enterMacro_of_exists A hN t τ hv' hex' with
                    ⟨st', hst', hv'_eq, hw'_eq, _, _, hhist'_eq, hq'_eq, hm'_eq, hτ'_eq,
                      hrun0', hpar', hport'⟩
                  have htp_eq : tracePos (xs ++ [d]) = .inside st' := by
                    rw [htp_step]
                    unfold traceStep
                    simp only [hwd]
                    split
                    · rename_i hnone; rw [hv'] at hnone; cases hnone
                    · rename_i i hpt; rw [hv'] at hpt; cases hpt
                    · rename_i k'' s'' hsym
                      rw [hv'] at hsym
                      injection hsym with hp
                      cases hp
                      exact hst'
                  have hst_end : stateOf (xs ++ [d]) = q' := by
                    simp [stateOf, htp_eq, hw'_eq, hrun0']
                  have hconf_st' : IsConfPlay G τ v₀ st'.hist := by
                    rw [hhist'_eq]
                    exact (isConfPlay_append_even hconf_even hwin
                      (fun hne ↦ by rw [hlast_even hne]; rfl)).1
                  refine ⟨st', htp_eq, hv'_eq, hw'_eq, by simp,
                    by simp, hconf_st', ?_, ?_, hpar', hport', ?_, ?_⟩
                  · intro hne
                    simp only [List.getLast_eq_getElem, hhist'_eq]
                    simp [hτ'_eq, hv'_eq, hq'_eq, hm'_eq]
                  · rw [hq'_eq]; exact hrun0'
                  · simp only [List.length_nil, Nat.sub_zero, List.take_length, hm'_eq]
                    exact hmCum'_eq hst_end
                  · intro i hi
                    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
                    subst hi0
                    simp only [List.length_nil, Nat.sub_zero, List.take_zero, List.append_nil,
                      List.take_length, hrun0']
                    exact hst_end
  -- Assemble the `TermRun A (Clone.mu n t)`.
  let ρ : A.TermRun (Clone.mu n t) :=
    { state := stateOf
      valid := fun u r σ hu ↦ by
        rw [Clone.mu_tree, PreTerm.flatten_label] at hu
        cases hpos : PreTerm.flatPos t.tree u with
        | none => simp [hpos] at hu
        | some p =>
          cases p with
          | portLeaf v i =>
            rw [hpos, Option.bind_some, PreTerm.flatRead_portLeaf] at hu
            cases hu
          | inside v w =>
            have hinvu := hinv u
            rw [hpos] at hinvu
            rcases hinvu with ⟨st, htp_u, rfl, rfl, _, _, _, _, _, _, _, _, _⟩
            rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hpos) with
              ⟨k', s', r', σ', hv', hw⟩
            rw [st.hv] at hv'
            injection hv' with hp_s
            cases hp_s
            rw [hpos, Option.bind_some, PreTerm.flatRead_inside_sym st.hv hw] at hu
            injection hu with hp_r
            cases hp_r
            have hval := st.run.valid st.w r σ hw
            have hstate_u : stateOf u = st.run.state st.w := by simp [stateOf, htp_u]
            have hstate_child :
                ∀ i : Fin r, stateOf (u ++ [i.1]) = st.run.state (st.w ++ [i.1]) := by
              intro i
              have hchild_node : st.s.tree.IsNode (st.w ++ [i.1]) :=
                (st.s.tree.isNode_append_singleton_iff st.w i.1).mpr ⟨r, .sym σ, hw, i.2⟩
              rcases (st.s.tree.isNode_iff_exists (st.w ++ [i.1])).mp hchild_node with
                ⟨r'', sym'', hwd⟩
              have htp_step : tracePos (u ++ [i.1]) = traceStep A hN t τ (.inside st) i.1 := by
                simp only [tracePos, List.foldl_append, List.foldl_cons, List.foldl_nil, htp_u]
              cases sym'' with
              | sym σ'' =>
                have htp_c : tracePos (u ++ [i.1]) = .inside { st with w := st.w ++ [i.1] } := by
                  rw [htp_step]; simp [traceStep, hwd]
                simp [stateOf, htp_c]
              | port j =>
                have hvj : t.tree.IsNode (st.v ++ [j.1]) :=
                  (t.tree.isNode_append_singleton_iff st.v j.1).mpr ⟨st.k, .sym st.s, st.hv, j.2⟩
                rcases (t.tree.isNode_iff_exists (st.v ++ [j.1])).mp hvj with ⟨k'', s'', hs'⟩
                cases s'' with
                | port a =>
                  have htp_c : tracePos (u ++ [i.1]) = .portLeaf (st.v ++ [j.1]) a
                      (st.run.state (st.w ++ [i.1]))
                      (finMax st.mCum ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y))
                        (st.w ++ [i.1]), maxPrioPath_lt (fun y ↦ hN (st.run.state y)) _⟩)
                      ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y)) (st.w ++ [i.1]),
                        maxPrioPath_lt (fun y ↦ hN (st.run.state y)) _⟩
                      (st.hist ++ [.even (st.v ++ [j.1]) (st.run.state (st.w ++ [i.1]))
                        (finMax st.mCum ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y))
                          (st.w ++ [i.1]), maxPrioPath_lt (fun y ↦ hN (st.run.state y)) _⟩)
                        ⟨maxPrioPath (fun y ↦ A.prio (st.run.state y)) (st.w ++ [i.1]),
                          maxPrioPath_lt (fun y ↦ hN (st.run.state y)) _⟩]) := by
                    rw [htp_step]
                    unfold traceStep
                    simp only [hwd]
                    split
                    · rename_i hnone; rw [hs'] at hnone; cases hnone
                    · rename_i a' hpt
                      rw [hs'] at hpt
                      injection hpt with hp
                      cases hp
                      rfl
                    · rename_i k''' s''' hsym; rw [hs'] at hsym; cases hsym
                  simp [stateOf, htp_c]
                | sym s'' =>
                  have hpos_c : PreTerm.flatPos t.tree (u ++ [i.1]) =
                      some (.inside (st.v ++ [j.1]) []) := by
                    rw [PreTerm.flatPos_append_singleton, hpos, Option.bind_some,
                      PreTerm.flatStep_inside_port_sym st.hv hwd hs']
                  have hinv_c := hinv (u ++ [i.1])
                  rw [hpos_c] at hinv_c
                  rcases hinv_c with ⟨st', htp_c, _, hw'_eq, _, _, _, _, hrun0', _, _, _, _⟩
                  have hq_c : st'.q = st.run.state (st.w ++ [i.1]) := by
                    rw [htp_step] at htp_c
                    unfold traceStep at htp_c
                    simp only [hwd] at htp_c
                    split at htp_c
                    · rename_i hnone; rw [hs'] at hnone; cases hnone
                    · rename_i a hpt; rw [hs'] at hpt; cases hpt
                    · rename_i k''' s''' hsym
                      unfold enterMacro at htp_c
                      split_ifs at htp_c with hex''
                      injection htp_c with hst_eq
                      rw [← hst_eq]
                  simp [stateOf, htp_c, hw'_eq, hrun0', hq_c]
            rw [hstate_u]
            convert hval using 1
            funext i
            exact hstate_child i }
  -- Verify root state, parity condition on all infinite branches, and port-leaf condition.
  rw [mem_termProfile_iff]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · -- Root state equals `q₀`.
    have hinv0 := hinv []
    rw [PreTerm.flatPos_nil, PreTerm.flatInit_of_sym hs₀] at hinv0
    rcases hinv0 with ⟨st, htp0, _, hw0, _, _, _, _, hrun0, _, _, _, _⟩
    have hq0 : st.q = q₀ := by
      have hex₀ := hlegal_even [v₀] [] k₀ s₀ q₀ ⟨A.prio q₀, hN q₀⟩ ⟨A.prio q₀, hN q₀⟩
        (isConfPlay_singleton G τ v₀) (fun _ ↦ rfl) hs₀
      rcases enterMacro_of_exists A hN t τ hs₀ hex₀ with
        ⟨st₀, hst₀, _, _, _, _, _, hq₀, _, _, _, _, _⟩
      have heq : tracePos [] = .inside st₀ := hst₀
      rw [htp0] at heq
      injection heq with hst_eq
      rw [hst_eq]
      exact hq₀
    change stateOf [] = q₀
    simp [stateOf, htp0, hw0, hrun0, hq0]
  · -- Parity condition on every infinite branch `b` of `Clone.mu n t`.
    rw [TermRun.isParity_iff]
    intro b hb
    -- Every prefix `branchPrefix b r` is an `.inside` position (since it has a child).
    have hpos_inside : ∀ r : ℕ, ∃ st : TraceState A (N := N) t,
        tracePos (RankedTree.branchPrefix b r) = .inside st ∧
        PreTerm.flatPos t.tree (RankedTree.branchPrefix b r) = some (.inside st.v st.w) ∧
        IsConfPlay G τ v₀ st.hist ∧
        (∀ hne : st.hist ≠ [], st.hist.getLast hne = .odd st.v st.q st.mCum st.k st.R) ∧
        st.run.IsParity ∧
        stateOf (RankedTree.branchPrefix b r) = st.run.state st.w := by
      intro r
      have hnode := (RankedTree.isInfBranch_iff _ _).mp hb r
      have hchild := (RankedTree.isInfBranch_iff _ _).mp hb (r + 1)
      rw [Clone.mu_tree, PreTerm.flatten_isNode_iff] at hnode hchild
      cases hp : PreTerm.flatPos t.tree (RankedTree.branchPrefix b r) with
      | none => simp [hp] at hnode
      | some p =>
        cases p with
        | portLeaf v i =>
          rw [RankedTree.branchPrefix_succ, PreTerm.flatPos_append_singleton, hp] at hchild
          simp [PreTerm.flatStep_portLeaf] at hchild
        | inside v w =>
          have hinvr := hinv (RankedTree.branchPrefix b r)
          rw [hp] at hinvr
          rcases hinvr with ⟨st, htp, rfl, rfl, _, _, hconf, hlast, _, hpar_st, _, _, _⟩
          exact ⟨st, htp, rfl, hconf, hlast, hpar_st, by simp [stateOf, htp]⟩
    let stOf : ℕ → TraceState A (N := N) t := fun r ↦ Classical.choose (hpos_inside r)
    have hstOf : ∀ r,
        tracePos (RankedTree.branchPrefix b r) = .inside (stOf r) ∧
        PreTerm.flatPos t.tree (RankedTree.branchPrefix b r) =
          some (.inside (stOf r).v (stOf r).w) ∧
        IsConfPlay G τ v₀ (stOf r).hist ∧
        (∀ hne : (stOf r).hist ≠ [],
          (stOf r).hist.getLast hne =
            .odd (stOf r).v (stOf r).q (stOf r).mCum (stOf r).k (stOf r).R) ∧
        (stOf r).run.IsParity ∧
        stateOf (RankedTree.branchPrefix b r) = (stOf r).run.state (stOf r).w :=
      fun r ↦ Classical.choose_spec (hpos_inside r)
    -- Step relation between `stOf r` and `stOf (r + 1)`: either stay inside (`hist` unchanged, `w`
    -- extends by `[b r]`) or jump (`hist` extends by 2 vertices `[.even ..., .odd ...]`, `w = []`).
    have hstep_rel : ∀ r : ℕ,
        (stOf (r + 1) = { stOf r with w := (stOf r).w ++ [b r] }) ∨
        (∃ (j : Fin (stOf r).k) (mStep' : Fin N),
          (stOf r).s.tree.label ((stOf r).w ++ [b r]) = some ⟨0, .port j⟩ ∧
          (stOf (r + 1)).w = [] ∧
          mStep'.1 = maxPrioPath (fun y ↦ A.prio ((stOf r).run.state y)) ((stOf r).w ++ [b r]) ∧
          (stOf (r + 1)).hist = (stOf r).hist ++
            [.even (stOf (r + 1)).v (stOf (r + 1)).q (stOf (r + 1)).mCum mStep',
             .odd (stOf (r + 1)).v (stOf (r + 1)).q (stOf (r + 1)).mCum (stOf (r + 1)).k
               (stOf (r + 1)).R]) := by
      intro r
      have htp_r := (hstOf r).1
      have htp_r1 := (hstOf (r + 1)).1
      rw [RankedTree.branchPrefix_succ] at htp_r1
      have hfold : tracePos (RankedTree.branchPrefix b r ++ [b r]) =
          traceStep A hN t τ (.inside (stOf r)) (b r) := by
        simp only [tracePos, List.foldl_append, List.foldl_cons, List.foldl_nil, htp_r]
      rw [hfold] at htp_r1
      unfold traceStep at htp_r1
      cases hwd : (stOf r).s.tree.label ((stOf r).w ++ [b r]) with
      | none => simp [hwd] at htp_r1
      | some symd =>
        rcases symd with ⟨k', sym'⟩
        cases sym' with
        | sym σ' =>
          simp only [hwd, TraceResult.inside.injEq] at htp_r1
          exact Or.inl htp_r1.symm
        | port j =>
          right
          simp only [hwd] at htp_r1
          split at htp_r1
          · cases htp_r1
          · cases htp_r1
          · rename_i k'' s'' hv'
            unfold enterMacro at htp_r1
            split_ifs at htp_r1 with hex'
            simp only [TraceResult.inside.injEq] at htp_r1
            have hspec := Classical.choose_spec hex'
            let m' : Fin N := ⟨maxPrioPath (fun y ↦ A.prio ((stOf r).run.state y))
              ((stOf r).w ++ [b r]), maxPrioPath_lt (fun y ↦ hN ((stOf r).run.state y)) _⟩
            refine ⟨j, m', rfl, ?_, rfl, ?_⟩
            · rw [← htp_r1]
            · rw [← htp_r1]
              dsimp only
              rw [List.append_assoc]
              congr 1
              simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
              exact ⟨rfl, hspec.1⟩
    -- Split into Case 1 (finitely many jumps) vs Case 2 (infinitely many jumps).
    by_cases hinf_jump : ∀ M : ℕ, ∃ r ≥ M, (stOf r).hist.length < (stOf (r + 1)).hist.length
    · -- Case 2: infinitely many jumps → infinite conforming play in `compGame`.
      have hhist_prefix : ∀ r₁ r₂, r₁ ≤ r₂ → (stOf r₁).hist <+: (stOf r₂).hist := by
        intro r₁ r₂ hle
        induction hle with
        | refl => exact List.prefix_refl _
        | step _ ih =>
          rcases hstep_rel _ with hstay | ⟨_, _, _, _, _, hjump⟩
          · rw [hstay]; exact ih
          · exact ih.trans ⟨_, hjump.symm⟩
      have hhist_unbdd : ∀ m : ℕ, ∃ r : ℕ, m < (stOf r).hist.length := by
        intro m
        induction m with
        | zero =>
          rcases (hstOf 0).2.2.1 with ⟨hne, _, _, _⟩
          exact ⟨0, List.length_pos_of_ne_nil hne⟩
        | succ m ih =>
          rcases ih with ⟨r₀, hr₀⟩
          rcases hinf_jump r₀ with ⟨r, hr, hlt⟩
          have hle : (stOf r₀).hist.length ≤ (stOf r).hist.length :=
            (hhist_prefix r₀ r hr).length_le
          exact ⟨r + 1, by omega⟩
      let f : ℕ → CompVertex A N := fun m ↦
        let r := Classical.choose (hhist_unbdd m)
        (stOf r).hist[m]'(Classical.choose_spec (hhist_unbdd m))
      have hf_eq : ∀ (r m : ℕ) (hm : m < (stOf r).hist.length),
          f m = (stOf r).hist[m]'hm := by
        intro r m hm
        dsimp only [f]
        set r₀ := Classical.choose (hhist_unbdd m)
        have hr₀ : m < (stOf r₀).hist.length := Classical.choose_spec (hhist_unbdd m)
        rcases le_total r₀ r with hle | hle
        · rcases hhist_prefix r₀ r hle with ⟨suf, hsuf⟩
          have hget : ((stOf r₀).hist ++ suf)[m]'(by rw [hsuf]; exact hm) =
              (stOf r₀).hist[m]'hr₀ := List.getElem_append_left hr₀
          simpa [hsuf] using hget.symm
        · rcases hhist_prefix r r₀ hle with ⟨suf, hsuf⟩
          have hget : ((stOf r).hist ++ suf)[m]'(by rw [hsuf]; exact hr₀) =
              (stOf r).hist[m]'hm := List.getElem_append_left hm
          simpa [hsuf] using hget
      -- Verify `f` is an infinite conforming play in `G` starting from `v₀`.
      have hf0 : f 0 = v₀ := by
        rcases (hstOf 0).2.2.1 with ⟨hne, hhead, _, _⟩
        rw [hf_eq 0 0 (List.length_pos_of_ne_nil hne), ← List.head_eq_getElem_zero hne, hhead]
      have hf_edge : ∀ m, G.edge (f m) (f (m + 1)) := by
        intro m
        rcases hhist_unbdd (m + 1) with ⟨r, hr⟩
        rw [hf_eq r m (Nat.lt_of_succ_lt hr), hf_eq r (m + 1) hr]
        rcases (hstOf r).2.2.1 with ⟨_, _, hchain, _⟩
        exact hchain m hr
      have hf_conf : ∀ m, G.owner (f m) = .even →
          f (m + 1) = τ (List.ofFn (fun i : Fin (m + 1) ↦ f i.1)) := by
        intro m hown
        rcases hhist_unbdd (m + 1) with ⟨r, hr⟩
        rw [hf_eq r m (Nat.lt_of_succ_lt hr)] at hown
        rw [hf_eq r (m + 1) hr]
        rcases (hstOf r).2.2.1 with ⟨_, _, _, hconf⟩
        have htake : List.ofFn (fun i : Fin (m + 1) ↦ f i.1) = (stOf r).hist.take (m + 1) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi₁ hi₂
            simp only [List.getElem_ofFn, List.getElem_take]
            exact hf_eq r i (by simp at hi₁; omega)
        rw [htake]
        exact hconf m hr hown
      have hf_win : ParitySeqWins .even (fun m ↦ G.prio (f m)) :=
        ((ParityGame.isHistWinningFrom_iff _ _ _ _).mp hwin).2 f hf0 hf_edge hf_conf
      -- Enumerate the jump times `0 = idx 0 < idx 1 < idx 2 < ...`.
      have hlen_even_init : (stOf 0).hist.length = 2 := by
        have hex₀ := hlegal_even [v₀] [] k₀ s₀ q₀ ⟨A.prio q₀, hN q₀⟩ ⟨A.prio q₀, hN q₀⟩
          (isConfPlay_singleton G τ v₀) (fun _ ↦ rfl) hs₀
        rcases enterMacro_of_exists A hN t τ hs₀ hex₀ with
          ⟨st₀, hst₀, _, _, _, _, hhist₀, _, _, _, _, _, _⟩
        have h0 := (hstOf 0).1
        rw [RankedTree.branchPrefix_zero] at h0
        have heq : tracePos [] = .inside st₀ := hst₀
        rw [h0] at heq
        injection heq with hst_eq
        rw [hst_eq, hhist₀]
        rfl
      have hlen_step : ∀ r, (stOf (r + 1)).hist.length = (stOf r).hist.length ∨
          (stOf (r + 1)).hist.length = (stOf r).hist.length + 2 := by
        intro r
        rcases hstep_rel r with hstay | ⟨_, _, _, _, _, hjump⟩
        · left; rw [hstay]
        · right; rw [hjump]; simp
      have hlen_even : ∀ r, Even (stOf r).hist.length := by
        intro r
        induction r with
        | zero => rw [hlen_even_init]; exact ⟨1, rfl⟩
        | succ r ih =>
          rcases hlen_step r with hsame | hadd
          · rwa [hsame]
          · rw [hadd]; rcases ih with ⟨c, hc⟩; exact ⟨c + 1, by omega⟩
      have hex_len : ∀ k : ℕ, ∃ r : ℕ, (stOf r).hist.length = 2 * k + 2 := by
        intro k
        induction k with
        | zero => exact ⟨0, hlen_even_init⟩
        | succ k ih =>
          rcases ih with ⟨r₀, hr₀⟩
          have hex_gt : ∃ r : ℕ, 2 * k + 2 < (stOf r).hist.length := by
            rcases hinf_jump r₀ with ⟨r, hr, hlt⟩
            have hle := (hhist_prefix r₀ r hr).length_le
            exact ⟨r + 1, by omega⟩
          let r₁ := Nat.find hex_gt
          have hr₁_gt : 2 * k + 2 < (stOf r₁).hist.length := Nat.find_spec hex_gt
          have hr₁_ne : r₁ ≠ 0 := by
            intro h0; rw [h0, hlen_even_init] at hr₁_gt; omega
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hr₁_ne
          have hr_lt : r < r₁ := by omega
          have hnot_r : ¬ (2 * k + 2 < (stOf r).hist.length) := Nat.find_min hex_gt hr_lt
          have hr_gt_succ : 2 * k + 2 < (stOf (r + 1)).hist.length := by
            rw [hr] at hr₁_gt
            exact hr₁_gt
          rcases hlen_even r with ⟨c, hc⟩
          rcases hlen_step r with hsame | hadd
          · omega
          · exact ⟨r + 1, by omega⟩
      let idx : ℕ → ℕ := fun k ↦ Nat.find (hex_len k)
      have hidx_len : ∀ k, (stOf (idx k)).hist.length = 2 * k + 2 :=
        fun k ↦ Nat.find_spec (hex_len k)
      have hidx0 : idx 0 = 0 := by
        have hle : idx 0 ≤ 0 := Nat.find_min' (hex_len 0) hlen_even_init
        omega
      have hidx_inc : ∀ k, idx k < idx (k + 1) := by
        intro k
        by_contra hnot
        have hle : idx (k + 1) ≤ idx k := by omega
        have hplen := (hhist_prefix (idx (k + 1)) (idx k) hle).length_le
        rw [hidx_len k, hidx_len (k + 1)] at hplen
        omega
      have hstay_between : ∀ k r, idx k ≤ r → r < idx (k + 1) →
          (stOf r).hist.length = 2 * k + 2 := by
        intro k r hr1 hr2
        have hge : 2 * k + 2 ≤ (stOf r).hist.length := by
          rw [← hidx_len k]
          exact (hhist_prefix (idx k) r hr1).length_le
        have hle : (stOf r).hist.length ≤ 2 * (k + 1) + 2 := by
          rw [← hidx_len (k + 1)]
          exact (hhist_prefix r (idx (k + 1)) (Nat.le_of_lt hr2)).length_le
        have hne : (stOf r).hist.length ≠ 2 * (k + 1) + 2 :=
          Nat.find_min (hex_len (k + 1)) hr2
        have heven : Even (stOf r).hist.length := by
          clear hr1 hr2 hge hle hne
          induction r with
          | zero => rw [hlen_even_init]; exact ⟨1, rfl⟩
          | succ r ih =>
            rcases hlen_step r with hsame | hadd
            · rwa [hsame]
            · rw [hadd]; rcases ih with ⟨c, hc⟩; exact ⟨c + 1, by omega⟩
        rcases heven with ⟨c, hc⟩
        omega
      -- Every step `idx k → idx (k + 1) - 1` stays inside `stOf (idx k)` and the final step
      -- `idx (k + 1) - 1 → idx (k + 1)` is a jump whose `mStep'` equals the segment max!
      have hseg_eq : ∀ k : ℕ,
          G.prio (f (2 * k + 2)) =
            (Finset.Icc (idx k) (idx (k + 1))).sup
              (fun r ↦ A.prio (stateOf (RankedTree.branchPrefix b r))) ∧
          G.prio (f (2 * k + 3)) = 0 := by
        intro k
        have hlt_k : idx k < idx (k + 1) := hidx_inc k
        let r_prev := idx (k + 1) - 1
        have hr_prev_succ : r_prev + 1 = idx (k + 1) := by omega
        have hr_prev_ge : idx k ≤ r_prev := by omega
        have hstay_all : ∀ j ≤ r_prev - idx k,
            stOf (idx k + j) = { stOf (idx k) with
              w := (stOf (idx k)).w ++
                (RankedTree.branchPrefix b (idx k + j)).drop (idx k) } := by
          intro j hj
          induction j with
          | zero =>
            have hdrop0 : (RankedTree.branchPrefix b (idx k + 0)).drop (idx k) = [] :=
              List.drop_eq_nil_of_le (le_of_eq (RankedTree.branchPrefix_length b (idx k)))
            rw [hdrop0, List.append_nil]
          | succ j ih =>
            have hle_j : j ≤ r_prev - idx k := by omega
            have hlt_step : idx k + j + 1 < idx (k + 1) := by omega
            have hlen_a := hstay_between k (idx k + j) (by omega) (by omega)
            have hlen_b := hstay_between k (idx k + j + 1) (by omega) hlt_step
            rcases hstep_rel (idx k + j) with hstay | ⟨_, _, _, _, _, hjump⟩
            · rw [show idx k + (j + 1) = idx k + j + 1 by omega, hstay, ih hle_j]
              dsimp only
              congr 1
              rw [RankedTree.branchPrefix_succ, List.drop_append_of_le_length
                (by rw [RankedTree.branchPrefix_length]; omega), List.append_assoc]
            · rw [hjump] at hlen_b
              simp [hlen_a] at hlen_b
        -- `(stOf (idx k)).w = []` for all `k` (`k = 0` by `enterMacro`; `k + 1` by jump).
        have hw_nil : (stOf (idx k)).w = [] := by
          cases k with
          | zero =>
            rw [hidx0]
            have hinv0 := hinv []
            rw [PreTerm.flatPos_nil, PreTerm.flatInit_of_sym hs₀] at hinv0
            rcases hinv0 with ⟨st, htp0, _, hw0, _, _, _, _, _, _, _, _, _⟩
            have h0 := (hstOf 0).1
            rw [RankedTree.branchPrefix_zero] at h0
            rw [h0] at htp0
            injection htp0 with heq
            rw [heq]; exact hw0
          | succ k' =>
            have hlt' : idx k' < idx (k' + 1) := hidx_inc k'
            let p' := idx (k' + 1) - 1
            have hp'_succ : p' + 1 = idx (k' + 1) := by omega
            have hlen_p' := hstay_between k' p' (by omega) (by omega)
            have hlen_n := hidx_len (k' + 1)
            rcases hstep_rel p' with hstay | ⟨_, _, _, hw0', _, _⟩
            · rw [hp'_succ] at hstay
              have hlen_eq : (stOf (idx (k' + 1))).hist.length = (stOf p').hist.length := by
                rw [hstay]
              omega
            · rw [hp'_succ] at hw0'
              exact hw0'
        have hr_prev_eq : idx k + (r_prev - idx k) = r_prev := by omega
        have hst_prev := hstay_all (r_prev - idx k) le_rfl
        rw [hr_prev_eq, hw_nil, List.nil_append] at hst_prev
        -- At `r_prev → idx (k + 1)`, a jump MUST occur.
        have hlen_p := hstay_between k r_prev hr_prev_ge (by omega)
        have hlen_n := hidx_len (k + 1)
        rcases hstep_rel r_prev with hstay | ⟨j, mStep', hport_p, _, hmStep', hjump⟩
        · rw [hr_prev_succ] at hstay
          have hlen_eq : (stOf (idx (k + 1))).hist.length = (stOf r_prev).hist.length := by
            rw [hstay]
          omega
        · rw [hr_prev_succ] at hjump
          have hf_even : f (2 * k + 2) =
              .even (stOf (idx (k + 1))).v (stOf (idx (k + 1))).q
                (stOf (idx (k + 1))).mCum mStep' := by
            rw [hf_eq (idx (k + 1)) (2 * k + 2) (by rw [hlen_n]; omega)]
            simp only [hjump]
            rw [List.getElem_append_right (by omega)]
            simp [hlen_p]
          have hf_odd : f (2 * k + 3) =
              .odd (stOf (idx (k + 1))).v (stOf (idx (k + 1))).q
                (stOf (idx (k + 1))).mCum (stOf (idx (k + 1))).k (stOf (idx (k + 1))).R := by
            rw [hf_eq (idx (k + 1)) (2 * k + 3) (by rw [hlen_n]; omega)]
            simp only [hjump]
            rw [List.getElem_append_right (by omega)]
            have hsub : 2 * k + 3 - (stOf r_prev).hist.length = 1 := by omega
            simp [hsub]
          refine ⟨?_, by rw [hf_odd]; rfl⟩
          rw [hf_even]
          change mStep'.1 = _
          rw [hmStep']
          let w_jump := (stOf r_prev).w ++ [b r_prev]
          have hw_jump_eq : w_jump = (RankedTree.branchPrefix b (idx (k + 1))).drop (idx k) := by
            dsimp only [w_jump]
            rw [hst_prev]
            dsimp only
            rw [← hr_prev_succ, RankedTree.branchPrefix_succ, List.drop_append_of_le_length
              (by rw [RankedTree.branchPrefix_length]; omega)]
          have hpref_split : RankedTree.branchPrefix b (idx (k + 1)) =
              RankedTree.branchPrefix b (idx k) ++ w_jump := by
            rw [hw_jump_eq]
            have htake : (RankedTree.branchPrefix b (idx (k + 1))).take (idx k) =
                RankedTree.branchPrefix b (idx k) := by
              apply List.ext_getElem
              · simp [RankedTree.branchPrefix_length]; omega
              · intro i hi₁ hi₂
                simp [RankedTree.branchPrefix_getElem]
            rw [← htake, List.take_append_drop]
          have hrun_prev_eq : ∀ y, (stOf r_prev).run.state y = (stOf (idx k)).run.state y := by
            intro y
            rw [hst_prev]
          have hcongr : maxPrioPath (fun y ↦ A.prio ((stOf r_prev).run.state y)) w_jump =
              maxPrioPath (fun y ↦ A.prio (stateOf (RankedTree.branchPrefix b (idx k) ++ y)))
                w_jump := by
            apply maxPrioPath_congr
            intro i hi
            have hwlen : w_jump.length = idx (k + 1) - idx k := by
              rw [hw_jump_eq, List.length_drop, RankedTree.branchPrefix_length]
            have htake_pref : RankedTree.branchPrefix b (idx k) ++ w_jump.take i =
                RankedTree.branchPrefix b (idx k + i) := by
              have h1 := congrArg (fun l ↦ l.take (idx k + i)) hpref_split
              have hl : (RankedTree.branchPrefix b (idx (k + 1))).take (idx k + i) =
                  RankedTree.branchPrefix b (idx k + i) := by
                apply List.ext_getElem
                · simp [RankedTree.branchPrefix_length]; omega
                · intro r hr₁ hr₂; simp [RankedTree.branchPrefix_getElem]
              have hr : (RankedTree.branchPrefix b (idx k) ++ w_jump).take (idx k + i) =
                  RankedTree.branchPrefix b (idx k) ++ w_jump.take i := by
                rw [List.take_append, RankedTree.branchPrefix_length, List.take_of_length_le
                  (by rw [RankedTree.branchPrefix_length]; omega), Nat.add_sub_cancel_left]
              rw [hl, hr] at h1
              exact h1.symm
            rw [htake_pref]
            by_cases hlt_i : i ≤ r_prev - idx k
            · have hst_i := hstay_all i hlt_i
              rw [hw_nil, List.nil_append] at hst_i
              have hst_val := (hstOf (idx k + i)).2.2.2.2.2
              rw [hst_i] at hst_val
              dsimp only at hst_val
              have hdrop_eq : (RankedTree.branchPrefix b (idx k + i)).drop (idx k) =
                  w_jump.take i := by
                rw [← htake_pref, List.drop_append_of_le_length
                  (le_of_eq (RankedTree.branchPrefix_length b (idx k)).symm),
                  List.drop_eq_nil_of_le (le_of_eq (RankedTree.branchPrefix_length b (idx k))),
                  List.nil_append]
              rw [hst_val, hdrop_eq, hrun_prev_eq]
            · have hi_eq : i = w_jump.length := by omega
              have hidx_add : idx k + i = idx (k + 1) := by omega
              rw [hidx_add, hi_eq, List.take_length]
              have htp_next := (hstOf (idx (k + 1))).1
              rw [← hr_prev_succ, RankedTree.branchPrefix_succ] at htp_next
              have hfold_n : tracePos (RankedTree.branchPrefix b r_prev ++ [b r_prev]) =
                  traceStep A hN t τ (.inside (stOf r_prev)) (b r_prev) := by
                simp only [tracePos, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  (hstOf r_prev).1]
              rw [hfold_n] at htp_next
              unfold traceStep at htp_next
              simp only [hport_p] at htp_next
              split at htp_next
              · cases htp_next
              · cases htp_next
              · rename_i k'' s'' hv''
                unfold enterMacro at htp_next
                split_ifs at htp_next with hex''
                injection htp_next with hst_eq
                have hspec := Classical.choose_spec hex''
                have hrun_spec := Classical.choose_spec
                  ((mem_termProfile_iff A hN k'' s'' _ _).mp hspec.2)
                have hval_n := (hstOf (idx (k + 1))).2.2.2.2.2
                rw [← hr_prev_succ] at hval_n
                rw [← hst_eq] at hval_n
                dsimp only at hval_n
                rw [hr_prev_succ] at hval_n
                rw [hval_n, hrun_spec.1]
          rw [hcongr]
          exact maxPrioPath_eq_sup_Icc (fun y ↦ A.prio (stateOf y)) b
            (Nat.le_of_lt hlt_k) hpref_split
      -- Transfer `hf_win` back through shift, zero-interleaving, and `segMax`!
      rw [paritySeqWins_iff] at hf_win ⊢
      rcases hf_win with ⟨m, hm, hev⟩
      refine ⟨m, ?_, hev⟩
      have hshift := (maxInfOften_shift_iff (fun r ↦ G.prio (f r)) 2 m).mpr hm
      let seg : ℕ → ℕ := fun k ↦ (Finset.Icc (idx k) (idx (k + 1))).sup
        (fun r ↦ A.prio (stateOf (RankedTree.branchPrefix b r)))
      have hseg_max : MaxInfOften seg m := by
        rw [← maxInfOften_interleave_zero_iff seg (fun r ↦ G.prio (f (r + 2)))
          (fun k ↦ (hseg_eq k).1) (fun k ↦ (hseg_eq k).2) m]
        exact hshift
      exact (maxInfOften_segMax_iff (fun r ↦ A.prio (stateOf (RankedTree.branchPrefix b r)))
        idx hidx_inc m).mp hseg_max
    · -- Case 1: only finitely many jumps → stays inside `stOf r₀` forever after `r₀`.
      push Not at hinf_jump
      rcases hinf_jump with ⟨r₀, hr₀⟩
      have hstay_from : ∀ m : ℕ,
          stOf (r₀ + m) = { stOf r₀ with
            w := (stOf r₀).w ++ RankedTree.branchPrefix (fun j ↦ b (r₀ + j)) m } := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hle : (stOf (r₀ + m + 1)).hist.length ≤ (stOf (r₀ + m)).hist.length :=
            hr₀ (r₀ + m) (by omega)
          rcases hstep_rel (r₀ + m) with hstay | ⟨_, _, _, _, _, hjump⟩
          · rw [show r₀ + (m + 1) = r₀ + m + 1 by omega, hstay, ih]
            dsimp only
            rw [RankedTree.branchPrefix_succ, List.append_assoc]
          · rw [hjump] at hle
            simp only [List.length_append, List.length_cons, List.length_nil] at hle
            omega
      let b_tail : ℕ → ℕ := fun j ↦ b (r₀ + j)
      let b_s : ℕ → ℕ := prependBranch (stOf r₀).w b_tail
      have hb_s_inf : (stOf r₀).s.tree.IsInfBranch b_s := by
        rw [RankedTree.isInfBranch_iff]
        intro m
        by_cases hle : m ≤ (stOf r₀).w.length
        · rw [branchPrefix_prependBranch_le (stOf r₀).w b_tail hle]
          have hpos0 := (hstOf r₀).2.1
          rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hpos0) with
            ⟨k', s', r', σ', hv', hw'⟩
          rw [(stOf r₀).hv] at hv'
          injection hv' with hp
          cases hp
          have hwnode : (stOf r₀).s.tree.IsNode (stOf r₀).w :=
            RankedTree.isNode_of_label_eq_some hw'
          have hsplit : (stOf r₀).w = (stOf r₀).w.take m ++ (stOf r₀).w.drop m :=
            (List.take_append_drop m _).symm
          rw [hsplit] at hwnode
          exact RankedTree.isNode_of_append hwnode
        · have hm : m = (stOf r₀).w.length + (m - (stOf r₀).w.length) := by omega
          rw [hm, branchPrefix_prependBranch_add]
          have hpos_m := (hstOf (r₀ + (m - (stOf r₀).w.length))).2.1
          rw [hstay_from (m - (stOf r₀).w.length)] at hpos_m
          rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hpos_m) with
            ⟨k', s', r', σ', hv', hw'⟩
          dsimp only at hv' hw'
          rw [(stOf r₀).hv] at hv'
          injection hv' with hp
          cases hp
          exact RankedTree.isNode_of_label_eq_some hw'
      have hwin_s := (TermRun.isParity_iff _).mp (hstOf r₀).2.2.2.2.1 b_s hb_s_inf
      rw [paritySeqWins_iff] at hwin_s ⊢
      rcases hwin_s with ⟨m, hm, hev⟩
      refine ⟨m, ?_, hev⟩
      have h1 := (maxInfOften_shift_iff
        (fun j ↦ A.prio ((stOf r₀).run.state (RankedTree.branchPrefix b_s j)))
        (stOf r₀).w.length m).mpr hm
      have h2 : (fun j ↦ A.prio ((stOf r₀).run.state
          (RankedTree.branchPrefix b_s (j + (stOf r₀).w.length)))) =
          fun j ↦ A.prio (stateOf (RankedTree.branchPrefix b (j + r₀))) := by
        funext j
        rw [Nat.add_comm j (stOf r₀).w.length, branchPrefix_prependBranch_add,
          Nat.add_comm j r₀]
        have hval := (hstOf (r₀ + j)).2.2.2.2.2
        rw [hstay_from j] at hval
        exact congrArg A.prio hval.symm
      rw [h2] at h1
      exact (maxInfOften_shift_iff
        (fun j ↦ A.prio (stateOf (RankedTree.branchPrefix b j))) r₀ m).mp h1
  · -- Port-leaf condition for `R_tgt`.
    intro u i hu
    rw [Clone.mu_tree, PreTerm.flatten_label_port_iff] at hu
    rcases hu with ⟨v, hpos⟩
    have hinvu := hinv u
    rw [hpos] at hinvu
    rcases hinvu with ⟨q, mCum, mStep, l_even, _, hconf, hlast, hst_u, hmc_u⟩
    have hstep := isConfPlay_append_even hconf hwin (fun hne ↦ by rw [hlast hne]; rfl)
    rcases hconf with ⟨hne, _, _, _⟩
    have hedge := hstep.2 hne
    rw [hlast hne] at hedge
    have hT_port : T.tree.label v = some ⟨0, .port i⟩ := by
      have hv_port : t.tree.label v = some ⟨0, .port i⟩ :=
        (PreTerm.flatPosValid_portLeaf_iff _ _ _).mp (PreTerm.flatPos_valid hpos)
      dsimp only [T]
      rw [Clone.map_tree, PreTerm.map_label, hv_port]
      simp
    cases hτ : τ l_even with
    | even _ _ _ _ => rw [hτ] at hedge; exact False.elim hedge
    | odd v' q' mCum' k' R' =>
      rw [hτ] at hedge
      rcases hedge with ⟨_, _, _, P, hTP, _⟩
      rw [hT_port] at hTP
      cases hTP
    | winEven =>
      rw [hτ] at hedge
      rcases hedge with ⟨i', hTi', hmemR⟩
      rw [hT_port] at hTi'
      injection hTi' with hp
      cases hp
      have hm_eq : mCum = ⟨maxPrioPath (fun y ↦ A.prio (stateOf y)) u,
          maxPrioPath_lt (fun y ↦ hN (stateOf y)) u⟩ := Fin.ext hmc_u
      change (stateOf u, ⟨maxPrioPath (fun y ↦ A.prio (stateOf y)) u, _⟩, i) ∈ R_tgt
      rwa [hst_u, ← hm_eq]

/-- Composition invariance of `termProfile`: the profile of `Clone.mu n t` is completely
determined by `Clone.map (termProfile A hN) n t` via `compAccepts`. -/
theorem termProfile_mu_eq (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : Clone (Clone S) n) :
    termProfile A hN n (Clone.mu n t) =
      { p : Profile A N n | compAccepts A hN (Clone.map (termProfile A hN) n t) p } := by
  ext ⟨q, R⟩
  simp only [Set.mem_ofPred_eq]
  exact ⟨compAccepts_of_mem_termProfile_mu A hN t q R,
    mem_termProfile_mu_of_compAccepts A hN t q R⟩

/-! ### The Profile $\omega$-Clone and Theorem 1 -/

/-- The rank-`n` carrier of the profile $\omega$-clone of `A`: the image of `termProfile A hN n`. -/
abbrev ProfileCarrier (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (n : ℕ) : Type u :=
  { P : Set (Profile A N n) // P ∈ Set.range (termProfile A hN n) }

/-- Canonical surjection from `Clone S` onto `ProfileCarrier A hN`. -/
def toProfileCarrier (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) : RankedFun (Clone S) (ProfileCarrier A hN) :=
  fun n t ↦ ⟨termProfile A hN n t, ⟨t, rfl⟩⟩

private theorem toProfileCarrier_surjective (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (n : ℕ) :
    Function.Surjective (toProfileCarrier A hN n) := by
  rintro ⟨P, ⟨t, rfl⟩⟩
  exact ⟨t, rfl⟩

/-- Product operation on `ProfileCarrier A hN` induced by `compAccepts`. -/
private noncomputable def profilePr (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) :
    RankedFun (Clone (ProfileCarrier A hN)) (ProfileCarrier A hN) :=
  fun n T ↦
    ⟨{ p : Profile A N n |
        compAccepts A hN (Clone.map (fun _ x ↦ x.1) n T) p }, by
      let lift : RankedFun (ProfileCarrier A hN) (Clone S) :=
        fun k x ↦ Classical.choose x.2
      let t : Clone (Clone S) n := Clone.map lift n T
      refine ⟨Clone.mu n t, ?_⟩
      rw [termProfile_mu_eq A hN t]
      have hmap : Clone.map (termProfile A hN) n t = Clone.map (fun _ x ↦ x.1) n T := by
        dsimp only [t]
        rw [Clone.map_comp]
        congr 1
        funext k x
        exact Classical.choose_spec x.2
      rw [hmap]⟩

private theorem profilePr_comm (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (n : ℕ) (t : Clone (Clone S) n) :
    profilePr A hN n (Clone.map (toProfileCarrier A hN) n t) =
      toProfileCarrier A hN n (Clone.mu n t) := by
  apply Subtype.ext
  dsimp only [profilePr, toProfileCarrier]
  rw [Clone.map_comp, termProfile_mu_eq A hN t]
  rfl

/-- The profile $\omega$-clone associated with a parity tree automaton `A` and priority bound
`hN`. -/
noncomputable def profileOmegaClone (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) : OmegaClone.{u} :=
  OmegaClone.ofSurj (freeOmegaClone S) (ProfileCarrier A hN)
    (toProfileCarrier A hN) (toProfileCarrier_surjective A hN)
    (profilePr A hN) (profilePr_comm A hN)

/-- The profile $\omega$-clone is rank-wise finite. -/
theorem profileOmegaClone_rankWiseFinite (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) :
    IsRankWiseFinite (profileOmegaClone A hN).carrier := by
  classical
  rw [isRankWiseFinite_iff]
  intro n
  have : Finite A.State := A.finite_state
  let _ : Fintype A.State := Fintype.ofFinite A.State
  let eInner : Set (A.State × Fin N × Fin n) ≃ (A.State × Fin N × Fin n → Prop) :=
    { toFun := fun s x ↦ x ∈ s
      invFun := fun p ↦ { x | p x }
      left_inv := fun s ↦ by ext x; rfl
      right_inv := fun p ↦ by funext x; rfl }
  let _ : Fintype (Set (A.State × Fin N × Fin n)) := Fintype.ofEquiv _ eInner.symm
  let eOuter : Set (Profile A N n) ≃ (Profile A N n → Prop) :=
    { toFun := fun s x ↦ x ∈ s
      invFun := fun p ↦ { x | p x }
      left_inv := fun s ↦ by ext x; rfl
      right_inv := fun p ↦ by funext x; rfl }
  let _ : Fintype (Set (Profile A N n)) := Fintype.ofEquiv _ eOuter.symm
  have : Finite (Set (Profile A N n)) := Finite.of_fintype (Set (Profile A N n))
  change Finite (ProfileCarrier A hN n)
  exact inferInstance

/-- The profile $\omega$-clone is finitely generated. -/
theorem profileOmegaClone_isFinitelyGenerated (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) :
    (profileOmegaClone A hN).IsFinitelyGenerated := by
  let hom : OmegaCloneHom (freeOmegaClone S) (profileOmegaClone A hN) :=
    { toFun := toProfileCarrier A hN
      map_pr := fun n t ↦ (profilePr_comm A hN n t).symm }
  exact OmegaClone.isFinitelyGenerated_of_surj_free A.finite_alphabet hom
    (toProfileCarrier_surjective A hN)

/-- The profile $\omega$-clone recognizes `A.language`. -/
theorem profileOmegaClone_recognizes (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) :
    (profileOmegaClone A hN).Recognizes A.language := by
  rw [OmegaClone.recognizes_iff]
  let hom : OmegaCloneHom (freeOmegaClone S) (profileOmegaClone A hN) :=
    { toFun := toProfileCarrier A hN
      map_pr := fun n t ↦ (profilePr_comm A hN n t).symm }
  let B₀ : Set ((profileOmegaClone A hN).carrier 0) :=
    { a | (A.init, (∅ : Set (A.State × Fin N × Fin 0))) ∈ a.1 }
  refine ⟨hom, B₀, fun t ↦ ?_⟩
  rw [mem_language_iff]
  exact (init_mem_termProfile_zero_iff A hN t).symm

end ParityTreeAutomaton

/-- **Theorem 1** (`thm:regular-algebra-languages`, `main.tex:270-272`): every regular tree
language is recognized by a finitely generated, rank-wise finite $\omega$-clone. -/
theorem regular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone
    {S : ℕ → Type u} {L : Set (RankedTree S)} (hreg : IsRegularTreeLanguage L) :
    ∃ A : OmegaClone.{u},
      IsRankWiseFinite A.carrier ∧ A.IsFinitelyGenerated ∧ A.Recognizes L := by
  rcases (isRegularTreeLanguage_iff L).mp hreg with ⟨Aut, rfl⟩
  rcases Aut.exists_prio_lt with ⟨N, hN⟩
  exact ⟨Aut.profileOmegaClone hN,
    Aut.profileOmegaClone_rankWiseFinite hN,
    Aut.profileOmegaClone_isFinitelyGenerated hN,
    Aut.profileOmegaClone_recognizes hN⟩

end Papers.arxiv_1804_06667

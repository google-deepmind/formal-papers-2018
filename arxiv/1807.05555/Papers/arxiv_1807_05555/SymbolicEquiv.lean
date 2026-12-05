module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.SymbolicAutomaton

/-!
# Semantic Equivalence of the Symbolic Automaton and LRm(1)

This module proves that evaluating the symbolic characteristic automaton constructed by
Algorithm 4 (`SymbolicAutomaton.lean`) under the least solution `symLeastSol` of its defining
equations yields the exact same lookahead sets and conflict-freeness as the merged LRm(1)-automaton
`lrm1Automaton` (§6, `main.tex` lines 1335–1342).

## Main results

- `mergeClass_lookahead_subset_evalSym`: every solution of `Eqs` covers the merged LRm(1)
  lookaheads.
- `evalSym_symLeastSol_subset_mergeClass`: for reduced grammars, the least solution of `Eqs` is
  contained in the merged LRm(1) lookaheads.
- `symbolic_lookahead_eq_lrm`: exact equality `evalSym (symLeastSol st) (lookaheadOf P core) =
  lookaheadOf (mergeClass g (prj P)) core`.
- `symbolic_isConflictFree_iff_isLALR1`: conflict-freeness of the symbolic LALR(1) parsing table
  coincides with `IsLALR1 g`.
-/

public section

namespace Papers.arxiv_1807_05555

section SymbolicEquiv

variable {T : Type*} [DecidableEq T]

/-- Evaluating a symbolic `closure₁`-closed state under any valuation `v` yields a
`closure₁`-closed set of ground LR(1)-items. -/
private theorem evalSymItemSet_closure1_closed (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {K : Finset (SymbolicItem T (Option g.NT) ℕ)} (hKval : prj K ⊆ allLR0Items (augment g))
    (v : ℕ → Finset (Lookahead T)) :
    let P := closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) K
    ∀ it ∈ evalSymItemSet v P, ∀ B β, it.core.after = Symbol.nonterminal B :: β →
      ∀ r ∈ (augment g).rules, r.input = B →
        (⟨B, [], r.output⟩ : LR0Item T (Option g.NT)) ∈ prj (evalSymItemSet v P) ∧
        firstWithLookaheadSet (augment g) Lookahead.terminal β it.lookahead ⊆
          lookaheadOf (evalSymItemSet v P) ⟨B, [], r.output⟩ := by
  intro P it hit B β ha r hr hB
  rcases mem_evalSymItemSet_iff.mp hit with ⟨s, hs, rfl⟩
  rcases closure1_closed (g := augment g) (Sum.inl ∘ Lookahead.terminal) hKval hs ha hr hB with
    ⟨Γ, hΓmem, hΓsub⟩
  refine ⟨by rw [prj_evalSymItemSet]; exact Finset.mem_image_of_mem _ hΓmem, ?_⟩
  rw [lookaheadOf_evalSymItemSet,
    lookaheadOf_eq_of_coreUnique (coreUnique_closure1 (augment g) _ K) hΓmem]
  intro e he
  rcases (mem_firstWithLookaheadSet_iff (augment g) Lookahead.terminal).mp he with ⟨d, hd, hfw⟩
  rcases (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mp hfw with
    ⟨a, ha_f, rfl⟩ | ⟨hnull, rfl⟩
  · rcases mem_evalSym_iff.mp hd with hground | ⟨x, hx, _⟩
    · refine mem_evalSym_iff.mpr (Or.inl (hΓsub ?_))
      exact (mem_firstWithLookaheadSet_iff (augment g) _).mpr ⟨Sum.inl d, hground,
        (mem_firstWithLookahead_iff (augment g) _).mpr (Or.inl ⟨a, ha_f, rfl⟩)⟩
    · refine mem_evalSym_iff.mpr (Or.inl (hΓsub ?_))
      exact (mem_firstWithLookaheadSet_iff (augment g) _).mpr ⟨Sum.inr x, hx,
        (mem_firstWithLookahead_iff (augment g) _).mpr (Or.inl ⟨a, ha_f, rfl⟩)⟩
  · rcases mem_evalSym_iff.mp hd with hground | ⟨x, hx, hdx⟩
    · refine mem_evalSym_iff.mpr (Or.inl (hΓsub ?_))
      exact (mem_firstWithLookaheadSet_iff (augment g) _).mpr ⟨Sum.inl e, hground,
        (mem_firstWithLookahead_iff (augment g) _).mpr (Or.inr ⟨hnull, rfl⟩)⟩
    · refine mem_evalSym_iff.mpr (Or.inr ⟨x, hΓsub ?_, hdx⟩)
      exact (mem_firstWithLookaheadSet_iff (augment g) _).mpr ⟨Sum.inr x, hx,
        (mem_firstWithLookahead_iff (augment g) _).mpr (Or.inr ⟨hnull, rfl⟩)⟩

/-- Direction 1 (`M ⊆ S`): for ANY solution `v` of `st.eqs`, evaluating symbolic lookaheads in a
state `P ∈ st.states` covers the merged LRm(1) lookahead set of `prj P`. -/
theorem mergeClass_lookahead_subset_evalSym (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder)
    {v : ℕ → Finset (Lookahead T)}
    (hv : IsSymSolution (List.range (buildSymbolic g symOrder itemOrder).nextVar)
      (buildSymbolic g symOrder itemOrder).eqs v)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)}
    (hP : P ∈ (buildSymbolic g symOrder itemOrder).states)
    (core : LR0Item T (Option g.NT)) :
    lookaheadOf (mergeClass g (prj P)) core ⊆ evalSym v (lookaheadOf P core) := by
  set st := buildSymbolic g symOrder itemOrder
  rcases buildSymbolic_spec g hsym_cov hitem_nd hitem_cov with
    ⟨hinv, _, hstates_eq, hstep_prj, hstep_eqs⟩
  change SymInv g st at hinv
  change ∀ P ∈ st.states, ∀ Y, (symStep st P Y).map prj = lr0Step g (prj P) Y at hstep_prj
  change ∀ P ∈ st.states, ∀ Y Q, symStep st P Y = some Q →
    Q ∈ st.states ∧ ∀ x < st.nextVar, st.varState x = prj Q →
      lookaheadOf (gotoKernel P Y) (st.varCore x) ⊆ st.eqs x at hstep_eqs
  have hpath : ∀ γ L, (lr1Automaton g).eval γ = some L →
      ∃ Q ∈ st.states, prj Q = prj L ∧
        ∀ c, lookaheadOf L c ⊆ evalSym v (lookaheadOf Q c) := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil =>
      intro L hL
      rw [CharacteristicAutomaton.eval_nil, lr1Automaton_initial, Option.some.injEq] at hL
      subst hL
      have hP0_mem : initSymP0 g ∈ st.states := by
        rcases List.getElem?_eq_some_iff.mp hinv.states_init with ⟨h0, hget⟩
        exact hget ▸ List.getElem_mem h0
      have hP0_prj : prj (initSymP0 g) = lr0Init g := by
        rw [initSymP0_eq, prj_closure1 (g := augment g)]; congr 1
      have hL0_prj : prj (lr1Init g) = lr0Init g := by
        rw [lr1Init_eq, prj_closure1 (g := augment g)]; congr 1
      refine ⟨initSymP0 g, hP0_mem, hP0_prj.trans hL0_prj.symm, ?_⟩
      have hKval : prj (kernel g (initSymP0 g)) ⊆ allLR0Items (augment g) := by
        rw [prj_kernel_eq]
        intro c hc
        exact lr0Automaton_state_subset_all g (hinv.states_lr0 _ hP0_mem)
          (Finset.mem_filter.mp hc).1
      have hmin := closure1_minimal (g := augment g) Lookahead.terminal
        (P := {⟨initialItem0 g, {Lookahead.eof}⟩})
        (Q := evalSymItemSet v (initSymP0 g))
        (fun it hit ↦ by
          simp only [Finset.mem_singleton] at hit; subst hit
          refine ⟨?_, ?_⟩
          · rw [prj_evalSymItemSet, hP0_prj]
            exact subset_closure0 (augment g) {initialItem0 g} (Finset.mem_singleton_self _)
          · rw [lookaheadOf_evalSymItemSet]
            intro d hd
            simp only [Finset.mem_singleton] at hd; subst hd
            have heof_v0 : Lookahead.eof ∈ v 0 :=
              isSymSolution_iff.mp hv 0 (List.mem_range.mpr hinv.var0_pos)
                (mem_evalSym_iff.mpr (Or.inl hinv.var0_eof))
            refine mem_evalSym_iff.mpr (Or.inr ⟨0, ?_, heof_v0⟩)
            rw [initSymP0_eq, mem_lookaheadOf_closure1_iff (g := augment g)]
            apply itemsToPairs_subset_closure1Pairs (g := augment g)
            exact mem_itemsToPairs_iff.mpr ⟨_, Finset.mem_singleton_self _, rfl,
              Finset.mem_singleton_self _⟩)
        (by
          have hcl := evalSymItemSet_closure1_closed g hKval v
          rw [← (hinv.states_closed _ hP0_mem).2] at hcl
          exact hcl)
      intro c
      have := hmin.2 c
      rwa [lookaheadOf_evalSymItemSet] at this
    | append_singleton γ₁ Y ih =>
      intro L hL
      rw [CharacteristicAutomaton.eval_append_singleton, lr1Automaton_step] at hL
      cases hmid : (lr1Automaton g).eval γ₁ with
      | none => simp [hmid] at hL
      | some L₁ =>
        simp only [hmid, Option.bind_some] at hL
        rcases ih L₁ hmid with ⟨Q₁, hQ₁mem, hQ₁prj, hQ₁la⟩
        have hstep_prj' := hstep_prj Q₁ hQ₁mem Y
        have hlr1_prj := lr1Step_prj g L₁ Y
        rw [hL, Option.map_some, ← hQ₁prj] at hlr1_prj
        rw [← hlr1_prj] at hstep_prj'
        cases hstY : symStep st Q₁ Y with
        | none => simp [hstY] at hstep_prj'
        | some Q =>
          simp only [hstY, Option.map_some, Option.some.injEq] at hstep_prj'
          rcases hstep_eqs Q₁ hQ₁mem Y Q hstY with ⟨hQmem, hQeqs⟩
          refine ⟨Q, hQmem, hstep_prj', ?_⟩
          rw [lr1Step_eq] at hL
          split_ifs at hL with hne
          simp only [Option.some.injEq] at hL
          subst hL
          have hKval : prj (kernel g Q) ⊆ allLR0Items (augment g) := by
            rw [prj_kernel_eq]
            intro c hc
            exact lr0Automaton_state_subset_all g (hinv.states_lr0 Q hQmem)
              (Finset.mem_filter.mp hc).1
          have hmin := closure1_minimal (g := augment g) Lookahead.terminal
            (P := gotoKernel L₁ Y)
            (Q := evalSymItemSet v Q)
            (fun it hit ↦ by
              have hc_Q : it.core ∈ prj (kernel g Q) := by
                rw [prj_kernel_eq, hstep_prj', prj_closure1 (g := augment g), prj_gotoKernel]
                have hL1_all : prj L₁ ⊆ allLR0Items (augment g) :=
                  lr0Automaton_state_subset_all g (hQ₁prj ▸ hinv.states_lr0 Q₁ hQ₁mem)
                rw [kernel0_closure0_eq g (fun c hc ↦ gotoKernel0_all_kernel g (prj L₁) Y hc)
                  (gotoKernel0_subset_allLR0Items (augment g) hL1_all Y)]
                rw [← prj_gotoKernel]
                exact Finset.mem_image_of_mem _ hit
              rcases Finset.mem_image.mp hc_Q with ⟨k, hk_ker, hk_core⟩
              rcases hinv.ker_var Q hQmem k hk_ker with ⟨x, hxlt, hvsx, hvcx, hlax⟩
              have hvcx_eq : st.varCore x = it.core := hvcx.trans hk_core
              refine ⟨?_, ?_⟩
              · rw [prj_evalSymItemSet, ← hk_core]
                exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hk_ker).1
              · rw [lookaheadOf_evalSymItemSet]
                intro d hd
                rcases mem_gotoKernel_iff.mp hit with ⟨α, hmemL₁, hbef⟩
                have hd₁ : d ∈ lookaheadOf L₁ ⟨it.core.lhs, α, Y :: it.core.after⟩ :=
                  mem_lookaheadOf_iff.mpr ⟨_, hmemL₁, rfl, hd⟩
                have hd_Q₁ : d ∈ evalSym v (lookaheadOf Q₁ ⟨it.core.lhs, α, Y :: it.core.after⟩) :=
                  hQ₁la _ hd₁
                have hd_tmp : d ∈ evalSym v (lookaheadOf (gotoKernel Q₁ Y) (st.varCore x)) := by
                  rw [hvcx_eq]
                  rcases mem_evalSym_iff.mp hd_Q₁ with hgr | ⟨y, hy, hdy⟩
                  · rcases mem_lookaheadOf_iff.mp hgr with ⟨s, hs, hs_c, hgr_s⟩
                    have hs_eq : s = ⟨⟨it.core.lhs, α, Y :: it.core.after⟩, s.lookahead⟩ :=
                      LookaheadItem.ext hs_c rfl
                    have hgk : (⟨it.core, s.lookahead⟩ : SymbolicItem T (Option g.NT) ℕ) ∈
                        gotoKernel Q₁ Y :=
                      mem_gotoKernel_iff.mpr ⟨α, hs_eq ▸ hs, hbef⟩
                    exact mem_evalSym_iff.mpr
                      (Or.inl (mem_lookaheadOf_iff.mpr ⟨_, hgk, rfl, hgr_s⟩))
                  · rcases mem_lookaheadOf_iff.mp hy with ⟨s, hs, hs_c, hy_s⟩
                    have hs_eq : s = ⟨⟨it.core.lhs, α, Y :: it.core.after⟩, s.lookahead⟩ :=
                      LookaheadItem.ext hs_c rfl
                    have hgk : (⟨it.core, s.lookahead⟩ : SymbolicItem T (Option g.NT) ℕ) ∈
                        gotoKernel Q₁ Y :=
                      mem_gotoKernel_iff.mpr ⟨α, hs_eq ▸ hs, hbef⟩
                    exact mem_evalSym_iff.mpr
                      (Or.inr ⟨y, mem_lookaheadOf_iff.mpr ⟨_, hgk, rfl, hy_s⟩, hdy⟩)
                have hd_vx : d ∈ v x :=
                  isSymSolution_iff.mp hv x (List.mem_range.mpr hxlt)
                    (evalSym_mono (fun _ ↦ Finset.Subset.refl _) (hQeqs x hxlt hvsx) hd_tmp)
                refine mem_evalSym_iff.mpr (Or.inr ⟨x, ?_, hd_vx⟩)
                exact mem_lookaheadOf_iff.mpr ⟨k, (Finset.mem_filter.mp hk_ker).1, hk_core,
                  hlax ▸ Finset.mem_singleton_self _⟩)
            (by
              have hcl := evalSymItemSet_closure1_closed g hKval v
              rw [← (hinv.states_closed Q hQmem).2] at hcl
              exact hcl)
          intro c
          have := hmin.2 c
          rwa [lookaheadOf_evalSymItemSet] at this
  rw [lookaheadOf_mergeClass]
  intro d hd
  rcases Finset.mem_biUnion.mp hd with ⟨L, hL, hdL⟩
  rcases Finset.mem_filter.mp hL with ⟨hLmem, hLprj⟩
  rcases (mem_lr1Automaton_states_iff g).mp hLmem with ⟨γ, hγ⟩
  rcases hpath γ L hγ with ⟨Q, hQmem, hQprj, hQla⟩
  have hQP : Q = P := eq_of_mem_states_prj_eq g hinv hQmem hP (hQprj.trans hLprj)
  rw [← hQP]
  exact hQla core hdL

/-- Direction 2 (`S ⊆ M`): for any reduced grammar `𝒢`, evaluating symbolic lookaheads under the
least solution `symLeastSol` is contained in the merged LRm(1) lookahead set. -/
theorem evalSym_symLeastSol_subset_mergeClass (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g)
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)}
    (hP : P ∈ (buildSymbolic g symOrder itemOrder).states)
    (core : LR0Item T (Option g.NT)) :
    evalSym (symLeastSol (buildSymbolic g symOrder itemOrder)) (lookaheadOf P core) ⊆
      lookaheadOf (mergeClass g (prj P)) core := by
  set st := buildSymbolic g symOrder itemOrder
  rcases buildSymbolic_spec g hsym_cov hitem_nd hitem_cov with ⟨hinv, _, _, _, _⟩
  change SymInv g st at hinv
  let fM : ℕ → Finset (Lookahead T) := fun x ↦
    lookaheadOf (mergeClass g (st.varState x)) (st.varCore x)
  have hfM_state : ∀ Q ∈ st.states, ∀ c,
      evalSym fM (lookaheadOf Q c) ⊆ lookaheadOf (mergeClass g (prj Q)) c := by
    intro Q hQ
    have hQ_lr0 := hinv.states_lr0 Q hQ
    have hne_merge : ∀ c ∈ prj Q, (lookaheadOf (mergeClass g (prj Q)) c).Nonempty := by
      intro c hc
      rcases exists_lr1_prj_eq g hQ_lr0 with ⟨L₀, hL₀, hL₀prj⟩
      rw [← hL₀prj] at hc
      rcases Finset.mem_image.mp hc with ⟨it₀, hit₀, rfl⟩
      rcases lr1Automaton_lookahead_nonempty g hg hL₀ hit₀ with ⟨d₀, hd₀⟩
      refine ⟨d₀, ?_⟩
      rw [lookaheadOf_mergeClass]
      exact Finset.mem_biUnion.mpr ⟨L₀, Finset.mem_filter.mpr ⟨hL₀, hL₀prj⟩,
        mem_lookaheadOf_iff.mpr ⟨it₀, hit₀, rfl, hd₀⟩⟩
    suffices ∀ n (S : Finset (LR0Item T (Option g.NT) × SymLookahead T ℕ)),
        (∀ p ∈ S, p.1 ∈ prj Q ∧ ∀ d,
          (p.2 = Sum.inl d ∨ ∃ x, p.2 = Sum.inr x ∧ d ∈ fM x) →
          d ∈ lookaheadOf (mergeClass g (prj Q)) p.1) →
        ∀ p ∈ lfpStep (closure1PairStep (augment g) (Sum.inl ∘ Lookahead.terminal)) n S,
          p.1 ∈ prj Q ∧ ∀ d,
            (p.2 = Sum.inl d ∨ ∃ x, p.2 = Sum.inr x ∧ d ∈ fM x) →
            d ∈ lookaheadOf (mergeClass g (prj Q)) p.1 by
      intro c d hd
      rw [(hinv.states_closed Q hQ).2] at hd
      have hKpair : ∀ p ∈ itemsToPairs (kernel g Q), p.1 ∈ prj Q ∧ ∀ e,
          (p.2 = Sum.inl e ∨ ∃ x, p.2 = Sum.inr x ∧ e ∈ fM x) →
          e ∈ lookaheadOf (mergeClass g (prj Q)) p.1 := by
        intro p hp
        rcases mem_itemsToPairs_iff.mp hp with ⟨k, hk, hcore, hs⟩
        rcases hinv.ker_var Q hQ k hk with ⟨x, _, hvs, hvc, hla⟩
        rw [hla, Finset.mem_singleton] at hs
        refine ⟨hcore ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hk).1, fun e he ↦ ?_⟩
        rcases he with h1 | ⟨x', h2, he'⟩
        · rw [hs] at h1; cases h1
        · rw [hs] at h2; cases h2
          dsimp only [fM] at he'
          rw [hvs, hvc, hcore] at he'
          exact he'
      rcases mem_evalSym_iff.mp hd with hgr | ⟨x, hx, hdx⟩
      · have hmem := (mem_lookaheadOf_closure1_iff (g := augment g) _ (kernel g Q)).mp hgr
        exact (this _ (itemsToPairs (kernel g Q)) hKpair (c, Sum.inl d) hmem).2 d (Or.inl rfl)
      · have hmem := (mem_lookaheadOf_closure1_iff (g := augment g) _ (kernel g Q)).mp hx
        exact (this _ (itemsToPairs (kernel g Q)) hKpair (c, Sum.inr x) hmem).2 d
          (Or.inr ⟨x, rfl, hdx⟩)
    intro n
    induction n with
    | zero => intro S hS p hp; exact hS p hp
    | succ m ih =>
      intro S hS p hp
      rw [lfpStep_succ] at hp
      split_ifs at hp
      · exact hS p hp
      · refine ih (S ∪ closure1PairStep (augment g) (Sum.inl ∘ Lookahead.terminal) S) ?_ p hp
        intro q hq
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact hS q h1
        · rcases (mem_closure1PairStep_iff (augment g) (Sum.inl ∘ Lookahead.terminal)).mp h2 with
            ⟨hbef, hr, u, hu, β, ha, hfw⟩
          have hu_prj : u.1 ∈ prj Q := (hS u hu).1
          have hq_prj : q.1 ∈ prj Q := by
            rw [lr0Automaton_eq_closure0_kernel g hQ_lr0]
            apply closure0Step_subset_closure0 (augment g)
            rw [← lr0Automaton_eq_closure0_kernel g hQ_lr0]
            exact (mem_closure0Step_iff (augment g)).mpr ⟨hbef, hr, u.1, hu_prj, β, ha⟩
          refine ⟨hq_prj, fun d hd ↦ ?_⟩
          have hq_eq : q.1 = ⟨q.1.lhs, [], q.1.after⟩ := by
            rcases q with ⟨⟨lhs, bef, aft⟩, s⟩
            simp only at hbef; subst hbef; rfl
          have hterm_case : ∀ a ∈ firstTerms (augment g) β,
              Lookahead.terminal a ∈ lookaheadOf (mergeClass g (prj Q)) q.1 := by
            intro a ha_f
            rcases hne_merge u.1 hu_prj with ⟨d₀, hd₀⟩
            rw [lookaheadOf_mergeClass] at hd₀ ⊢
            rcases Finset.mem_biUnion.mp hd₀ with ⟨L, hL, hd₀L⟩
            refine Finset.mem_biUnion.mpr ⟨L, hL, ?_⟩
            rw [hq_eq]
            refine lr1_state_closure1_closed g (Finset.mem_filter.mp hL).1 hd₀L ha hr rfl ?_
            exact (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mpr
              (Or.inl ⟨a, ha_f, rfl⟩)
          rcases (mem_firstWithLookahead_iff (augment g) _).mp hfw with
            ⟨a, ha_f, hqa⟩ | ⟨hnull, hqu⟩
          · rcases hd with h1 | ⟨_, h2, _⟩
            · rw [h1] at hqa; cases hqa; exact hterm_case a ha_f
            · rw [h2] at hqa; cases hqa
          · have hd_u : d ∈ lookaheadOf (mergeClass g (prj Q)) u.1 :=
              (hS u hu).2 d (hqu ▸ hd)
            rw [lookaheadOf_mergeClass] at hd_u ⊢
            rcases Finset.mem_biUnion.mp hd_u with ⟨L, hL, hdL⟩
            refine Finset.mem_biUnion.mpr ⟨L, hL, ?_⟩
            rw [hq_eq]
            refine lr1_state_closure1_closed g (Finset.mem_filter.mp hL).1 hdL ha hr rfl ?_
            exact (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mpr
              (Or.inr ⟨hnull, rfl⟩)
  have hfM_sol : IsSymSolution (List.range st.nextVar) st.eqs fM := by
    rw [isSymSolution_iff]
    intro x hx d hd
    have hxlt : x < st.nextVar := List.mem_range.mp hx
    have hsound_sym : ∀ s ∈ st.eqs x,
        (s = Sum.inl d ∨ ∃ y, s = Sum.inr y ∧ d ∈ fM y) → d ∈ fM x := by
      intro s hs hsd
      rcases hinv.eqs_sound x hxlt s hs with ⟨rfl, rfl⟩ | ⟨Q, hQ, Y, α, hstep, hbef, hsQ⟩
      · rcases hsd with h1 | ⟨_, h2, _⟩
        · cases h1
          dsimp only [fM]
          rw [hinv.var0_owner.1, hinv.var0_owner.2, lookaheadOf_mergeClass]
          refine Finset.mem_biUnion.mpr ⟨lr1Init g, Finset.mem_filter.mpr
            ⟨(lr1Automaton g).initial_mem,
              by rw [lr1Init_eq, prj_closure1 (g := augment g)]; congr 1⟩, ?_⟩
          rw [lr1Init_eq, mem_lookaheadOf_closure1_iff (g := augment g)]
          apply itemsToPairs_subset_closure1Pairs (g := augment g)
          exact mem_itemsToPairs_iff.mpr ⟨_, Finset.mem_singleton_self _, rfl,
            Finset.mem_singleton_self _⟩
        · cases h2
      · have hd_Q : d ∈ evalSym fM
            (lookaheadOf Q ⟨(st.varCore x).lhs, α, Y :: (st.varCore x).after⟩) := by
          rcases hsd with rfl | ⟨y, rfl, hdy⟩
          · exact mem_evalSym_iff.mpr (Or.inl hsQ)
          · exact mem_evalSym_iff.mpr (Or.inr ⟨y, hsQ, hdy⟩)
        have hd_mQ : d ∈ lookaheadOf (mergeClass g (prj Q))
            ⟨(st.varCore x).lhs, α, Y :: (st.varCore x).after⟩ :=
          hfM_state Q hQ _ hd_Q
        rw [lookaheadOf_mergeClass] at hd_mQ
        rcases Finset.mem_biUnion.mp hd_mQ with ⟨L, hL, hdL⟩
        rcases Finset.mem_filter.mp hL with ⟨hLmem, hLprj⟩
        have hlr1 := lr1Step_prj g L Y
        rw [hLprj, hstep] at hlr1
        cases hsL : lr1Step g L Y with
        | none => simp [hsL] at hlr1
        | some L' =>
          simp only [hsL, Option.map_some, Option.some.injEq] at hlr1
          have hL'mem : L' ∈ (lr1Automaton g).states :=
            (lr1Automaton g).step_mem L hLmem Y L' hsL
          simp only [fM, lookaheadOf_mergeClass]
          refine Finset.mem_biUnion.mpr ⟨L', Finset.mem_filter.mpr ⟨hL'mem, hlr1⟩, ?_⟩
          rcases mem_lookaheadOf_iff.mp hdL with ⟨it, hit, hcore_it, hd_it⟩
          have hit_eq : it = ⟨⟨(st.varCore x).lhs, α, Y :: (st.varCore x).after⟩, it.lookahead⟩ :=
            LookaheadItem.ext hcore_it rfl
          have hgk : (⟨st.varCore x, it.lookahead⟩ : LR1Item T (Option g.NT)) ∈ gotoKernel L Y :=
            mem_gotoKernel_iff.mpr ⟨α, hit_eq ▸ hit, hbef⟩
          rw [lr1Step_eq] at hsL
          split_ifs at hsL with hneL
          simp only [Option.some.injEq] at hsL
          rw [← hsL, mem_lookaheadOf_closure1_iff (g := augment g)]
          apply itemsToPairs_subset_closure1Pairs (g := augment g)
          exact mem_itemsToPairs_iff.mpr ⟨_, hgk, rfl, hd_it⟩
    rcases mem_evalSym_iff.mp hd with hgr | ⟨y, hy, hdy⟩
    · exact hsound_sym (Sum.inl d) hgr (Or.inl rfl)
    · exact hsound_sym (Sum.inr y) hy (Or.inr ⟨y, rfl, hdy⟩)
  have hclosed_eqs : ∀ x ∈ List.range st.nextVar,
      ∀ y ∈ varsOf (st.eqs x), y ∈ List.range st.nextVar := by
    intro x hx y hy
    exact List.mem_range.mpr (hinv.eqs_vars_spec x (List.mem_range.mp hx) y hy).1
  have hclosed_adj : ClosedAdj (List.range st.nextVar)
      (adjOfEqs (List.range st.nextVar) st.eqs) := by
    rw [closedAdj_iff]
    intro u _ v hv
    exact (mem_adjOfEqs_iff.mp hv).1
  have hfM_graph := (isSymSolution_iff_isGraphSolution hclosed_eqs).mp hfM_sol
  have hle_fM : ∀ x < st.nextVar, symLeastSol st x ⊆ fM x := by
    intro x hx
    rw [symLeastSol_eq_reachInit]
    exact reachInit_le_of_isGraphSolution hclosed_adj hfM_graph (List.mem_range.mpr hx)
  have hsub : evalSym (symLeastSol st) (lookaheadOf P core) ⊆ evalSym fM (lookaheadOf P core) := by
    intro d hd
    rcases mem_evalSym_iff.mp hd with hgr | ⟨x, hx, hdx⟩
    · exact mem_evalSym_iff.mpr (Or.inl hgr)
    · have hxlt : x < st.nextVar := by
        have hclP := (hinv.states_closed P hP).2
        rw [hclP] at hx
        rcases vars_of_closure1_sym g hx with ⟨k, hk, _, hxk⟩ | ⟨k, hk, _, hxk⟩
        · rcases hinv.ker_var P hP k hk with ⟨x', hx'lt, _, _, hx'la⟩
          rw [hx'la, Finset.mem_singleton, Sum.inr.injEq] at hxk; subst hxk; exact hx'lt
        · rcases hinv.ker_var P hP k hk with ⟨x', hx'lt, _, _, hx'la⟩
          rw [hx'la, Finset.mem_singleton, Sum.inr.injEq] at hxk; subst hxk; exact hx'lt
      exact mem_evalSym_iff.mpr (Or.inr ⟨x, hx, hle_fM x hxlt hdx⟩)
  exact hsub.trans (hfM_state P hP core)

/-- **Exact equivalence between Algorithm 4 and LRm(1)** (§6, `main.tex` lines 1335–1337):
for every reduced grammar `𝒢`, evaluating the symbolic lookahead sets of Algorithm 4 under the
least solution `symLeastSol` yields the exact same lookahead sets as `mergeClass g (prj P)`. -/
theorem symbolic_lookahead_eq_lrm (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g)
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)}
    (hP : P ∈ (buildSymbolic g symOrder itemOrder).states)
    (core : LR0Item T (Option g.NT)) :
    evalSym (symLeastSol (buildSymbolic g symOrder itemOrder)) (lookaheadOf P core) =
      lookaheadOf (mergeClass g (prj P)) core := by
  set st := buildSymbolic g symOrder itemOrder
  have hinv := (buildSymbolic_spec g hsym_cov hitem_nd hitem_cov).1
  change SymInv g st at hinv
  have hclosed_eqs : ∀ x ∈ List.range st.nextVar,
      ∀ y ∈ varsOf (st.eqs x), y ∈ List.range st.nextVar :=
    fun x hx y hy ↦ List.mem_range.mpr (hinv.eqs_vars_spec x (List.mem_range.mp hx) y hy).1
  have hsol_graph : IsGraphSolution (List.range st.nextVar)
      (adjOfEqs (List.range st.nextVar) st.eqs) (initOfEqs st.eqs) (symLeastSol st) := by
    rw [isGraphSolution_iff]
    intro x hx
    rw [symLeastSol_eq_reachInit]
    refine ⟨init_subset_reachInit hx, fun y hy ↦ ?_⟩
    rw [symLeastSol_eq_reachInit]
    exact reachInit_mono_of_edge hy
  have hsol_sym := (isSymSolution_iff_isGraphSolution hclosed_eqs).mpr hsol_graph
  exact Finset.Subset.antisymm
    (evalSym_symLeastSol_subset_mergeClass g hg hsym_cov hitem_nd hitem_cov hP core)
    (mergeClass_lookahead_subset_evalSym g hsym_cov hitem_nd hitem_cov hsol_sym hP core)

/-- Conflict-freeness of the symbolic LALR(1) parsing table (under the least solution of `Eqs`)
is equivalent to `IsLALR1 g` (`main.tex` lines 1335–1342). -/
theorem symbolic_isConflictFree_iff_isLALR1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g)
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    IsConflictFree g (symAutomaton g hsym_cov hitem_nd hitem_cov)
      (laLALR g (symLeastSol (buildSymbolic g symOrder itemOrder))) ↔ IsLALR1 g := by
  set st := buildSymbolic g symOrder itemOrder
  rcases buildSymbolic_spec g hsym_cov hitem_nd hitem_cov with
    ⟨hinv, _, hstates_eq, hstep_prj, hstep_eqs⟩
  change SymInv g st at hinv
  change (st.states.map prj).toFinset = (lr0Automaton g).states at hstates_eq
  change ∀ P ∈ st.states, ∀ Y, (symStep st P Y).map prj = lr0Step g (prj P) Y at hstep_prj
  change ∀ P ∈ st.states, ∀ Y Q, symStep st P Y = some Q →
    Q ∈ st.states ∧ ∀ x < st.nextVar, st.varState x = prj Q →
      lookaheadOf (gotoKernel P Y) (st.varCore x) ⊆ st.eqs x at hstep_eqs
  rw [isLALR1_iff]
  constructor
  · intro hcf
    have hex : ∀ M ∈ (lrm1Automaton g).states, ∃ P ∈ st.states, prj P = prj M := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
      rw [prj_mergeClass g hR, ← hstates_eq] at *
      rcases List.mem_map.mp (List.mem_toFinset.mp hR) with ⟨P, hP, hPprj⟩
      exact ⟨P, hP, hPprj⟩
    classical
    let f : Finset (LR1Item T (Option g.NT)) → Finset (SymbolicItem T (Option g.NT) ℕ) :=
      fun M ↦ if h : M ∈ (lrm1Automaton g).states then (hex M h).choose else initSymP0 g
    have hf_spec : ∀ M (hM : M ∈ (lrm1Automaton g).states),
        f M ∈ st.states ∧ prj (f M) = prj M := by
      intro M hM
      simp only [f, hM, ↓reduceDIte]
      exact (hex M hM).choose_spec
    refine isConflictFree_of_map g f ?_ ?_ ?_ ?_ hcf
    · intro M hM; exact List.mem_toFinset.mpr (hf_spec M hM).1
    · intro M hM; exact (hf_spec M hM).2
    · intro M hM Y M' hstep
      have hM' : M' ∈ (lrm1Automaton g).states := (lrm1Automaton g).step_mem M hM Y M' hstep
      have h1 := hstep_prj (f M) (hf_spec M hM).1 Y
      rw [(hf_spec M hM).2] at h1
      have hstep0 : lr0Step g (prj M) Y = some (prj M') := by
        rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
        rw [lrm1Automaton_step, lrm1Step_eq, prj_mergeClass g hR] at hstep
        rw [prj_mergeClass g hR]
        cases hs : lr0Step g R Y with
        | none => simp [hs] at hstep
        | some R' =>
          simp only [hs, Option.map_some, Option.some.injEq] at hstep
          subst hstep
          rw [prj_mergeClass g ((lr0Automaton g).step_mem R hR Y R' hs)]
      rw [hstep0] at h1
      cases hsS : symStep st (f M) Y with
      | none => simp [hsS] at h1
      | some Q =>
        simp only [hsS, Option.map_some, Option.some.injEq] at h1
        have hQmem : Q ∈ st.states := (hstep_eqs (f M) (hf_spec M hM).1 Y Q hsS).1
        have hQeq : Q = f M' :=
          eq_of_mem_states_prj_eq g hinv hQmem (hf_spec M' hM').1
            (h1.trans (hf_spec M' hM').2.symm)
        rw [symAutomaton_step, ← hQeq]
        exact hsS
    · intro M hM r _
      rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
      have hprj_eq : prj (f (mergeClass g R)) = R :=
        (hf_spec _ hM).2.trans (prj_mergeClass g hR)
      rw [laLRm_apply, laLALR_apply,
        symbolic_lookahead_eq_lrm g hg hsym_cov hitem_nd hitem_cov (hf_spec _ hM).1, hprj_eq]
  · intro hcf
    refine isConflictFree_of_map g (fun P ↦ mergeClass g (prj P)) ?_ ?_ ?_ ?_ hcf
    · intro P hP
      exact Finset.mem_image_of_mem _ (hinv.states_lr0 P (List.mem_toFinset.mp hP))
    · intro P hP
      exact prj_mergeClass g (hinv.states_lr0 P (List.mem_toFinset.mp hP))
    · intro P hP Y Q hstep
      have hP' : P ∈ st.states := List.mem_toFinset.mp hP
      have hR := hinv.states_lr0 P hP'
      rw [lrm1Automaton_step, lrm1Step_eq, prj_mergeClass g hR]
      have h1 := hstep_prj P hP' Y
      rw [symAutomaton_step] at hstep
      rw [hstep, Option.map_some] at h1
      rw [← h1, Option.map_some]
    · intro P hP r _
      rw [laLALR_apply, laLRm_apply,
        symbolic_lookahead_eq_lrm g hg hsym_cov hitem_nd hitem_cov (List.mem_toFinset.mp hP)]

end SymbolicEquiv

end Papers.arxiv_1807_05555

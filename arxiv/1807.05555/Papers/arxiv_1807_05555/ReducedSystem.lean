module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.SymbolicEquiv

/-!
# Reduced Equation System (Algorithm 5) and End-to-End LALR(1) Pipeline

This module formalizes Step 2 (reducing vs. bypassing variable partition, eq. `eq:CvarsReducing`),
**Algorithm 5** (`alg:reduced_system`, `main.tex` lines 1430–1480), and Steps 3–4 (running
DeRemer–Pennello Algorithm 6 on the reduced dependency graph `DG` and expanding via equations
`eq:CvarsBypassing` and `eq:CvarsReducing`) of Paola Quaglia's *Briefly on Bottom-up*
(`arXiv:1807.05555`, §6 lines 1589–1727).

## Main definitions

- `varsReducing` / `varsBypassing`: partition of `Vars` into reducing-item variables `Vars_r`
  and bypassing variables `Vars_b` (`main.tex` lines 1607–1610).
- `ReducedSystemResult`: output `(classMap, rvars, reqs)` of Algorithm 5.
- `reduceSystem`: computable Algorithm 5 (`alg:reduced_system`, `main.tex` lines 1430–1480).
- `lalr1PipelineVal`: computable end-to-end valuation combining Algorithm 5, Algorithm 6
  (`traverseDeRemer` on `DG`), eq. `eq:CvarsBypassing`, and eq. `eq:CvarsReducing`.

## Main results

- `reducing_not_mem_rhs`: variables in `Vars_r` never occur on any right-hand side of `Eqs`
  (`main.tex` lines 1611–1615).
- `val_reducing_eq`: exactness of equation `eq:CvarsReducing` (`main.tex` lines 1620–1624).
- `reduceSystem_spec`: structural invariants of Algorithm 5 (for reduced grammars, every
  singleton-variable reduction satisfies `x' < x`, so `class` is idempotent and maps into `RVars`).
- `lalr1PipelineVal_eq_symLeastSol`: the full computable Algorithm 4 → Algorithm 5 → Algorithm 6
  → Step 4 pipeline computes the exact least solution of `Eqs`.
- `lalr1_pipeline_lookahead_eq_lrm` and `lalr1_pipeline_isConflictFree_iff_isLALR1`: end-to-end
  correctness of the symbolic LALR(1) construction against `lrm1Automaton` and `IsLALR1`.
-/

public section

namespace Papers.arxiv_1807_05555

section ReducedSystemDef

/-- Output of Algorithm 5 (`alg:reduced_system`, `main.tex` lines 1430–1480). -/
structure ReducedSystemResult (T : Type*) where
  /-- Representative map `class : Vars_b → RVars`. -/
  classMap : ℕ → ℕ
  /-- Representative variables `RVars ⊆ Vars_b` in creation order. -/
  rvars : List ℕ
  /-- Cleaned defining equations `REqs` on `RVars` (variables replaced by representatives,
  self-references removed). -/
  reqs : ℕ → Finset (SymLookahead T ℕ)

variable {T : Type*} [DecidableEq T]

/-- Reducing-item variables `Vars_r ⊆ Vars` (`main.tex` lines 1607–1609): variables whose owning
kernel item is a reducing item (`isReducing g (st.varCore x)`). -/
@[expose] def varsReducing (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : SymBuildState T (Option g.NT)) : List ℕ :=
  (List.range st.nextVar).filter fun x ↦ decide (isReducing g (st.varCore x))

/-- Bypassing variables `Vars_b = Vars \ Vars_r` (`main.tex` lines 1609–1610): variables whose
owning kernel item is not a reducing item (`¬ isReducing g (st.varCore x)`), listed in creation
order. -/
@[expose] def varsBypassing (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : SymBuildState T (Option g.NT)) : List ℕ :=
  (List.range st.nextVar).filter fun x ↦ decide (¬ isReducing g (st.varCore x))

/-- Computable test for Algorithm 5 line 1447: returns `some x'` if `Δ \ {x} = {x'}` for some
variable `x' < nextVar`, and `none` otherwise. -/
@[expose] def singletonVar? (nextVar : ℕ) (Δ : Finset (SymLookahead T ℕ)) (x : ℕ) : Option ℕ :=
  (List.range nextVar).find? fun y ↦ decide (Δ \ {Sum.inr x} = {Sum.inr y})

/-- One iteration of Algorithm 5's first loop (`main.tex` lines 1436–1458). -/
@[expose] def reduceSystemStep (nextVar : ℕ) (eqs : ℕ → Finset (SymLookahead T ℕ))
    (acc : (ℕ → ℕ) × List ℕ) (x : ℕ) : (ℕ → ℕ) × List ℕ :=
  match singletonVar? nextVar (eqs x) x with
  | some x' => (Function.update acc.1 x (acc.1 x'), acc.2)
  | none => (Function.update acc.1 x x, acc.2 ++ [x])

/-- Rewriting variables in a symbolic lookahead set through `cls` and removing self-reference `x`
(Algorithm 5 lines 1471–1473). -/
@[expose] def rewriteEqRHS (cls : ℕ → ℕ) (x : ℕ) (Δ : Finset (SymLookahead T ℕ)) :
    Finset (SymLookahead T ℕ) :=
  (Δ.image fun s ↦ match s with
    | .inl d => .inl d
    | .inr y => .inr (cls y)) \ {Sum.inr x}

/-- Computable **Algorithm 5** (`alg:reduced_system`, `main.tex` lines 1430–1480) applied to
`Eqs_b` (the equations for `Vars_b`). -/
@[expose] def reduceSystem (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : SymBuildState T (Option g.NT)) : ReducedSystemResult T :=
  let pass1 := (varsBypassing g st).foldl (reduceSystemStep st.nextVar st.eqs) (id, [])
  { classMap := pass1.1
    rvars := pass1.2
    reqs := fun x ↦ rewriteEqRHS pass1.1 x (st.eqs x) }

/-- Dependency graph evaluation of `RVars` via Algorithm 6 (`traverseDeRemer`, Step 3, `main.tex`
lines 1678–1700). -/
@[expose] def reducedSystemVal (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : SymBuildState T (Option g.NT)) : ℕ → Finset (Lookahead T) :=
  let res := reduceSystem g st
  (traverseDeRemer res.rvars (adjOfEqs res.rvars res.reqs) (initOfEqs res.reqs)).val

/-- Complete computable Step 4 valuation (`main.tex` lines 1701–1712):
- for `x ∈ Vars_b`, `val(x) = val(class(x))` (eq. `eq:CvarsBypassing`),
- for `x ∈ Vars_r`, `val(x) = ground(Δ_x) ∪ ⋃_{y ∈ Δ_x} val(y)` (eq. `eq:CvarsReducing`). -/
@[expose] def lalr1PipelineVal (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : SymBuildState T (Option g.NT)) : ℕ → Finset (Lookahead T) :=
  let res := reduceSystem g st
  let valR := reducedSystemVal g st
  let valB : ℕ → Finset (Lookahead T) := fun x ↦ valR (res.classMap x)
  fun x ↦
    if isReducing g (st.varCore x) then evalSym valB (st.eqs x)
    else valB x

end ReducedSystemDef

/-! ### Proofs for Step 2, Algorithm 5, and Steps 3–4 -/

section ReducedSystemProofs

variable {T : Type*} [DecidableEq T]

/-- Step 2 observation (`main.tex` lines 1611–1615): no reducing-item variable `y ∈ Vars_r`
appears on the right-hand side of any equation in `Eqs`. -/
theorem reducing_not_mem_rhs (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {x y : ℕ} (hx : x < st.nextVar) (hy : y ∈ varsReducing g st) :
    y ∉ varsOf (st.eqs x) := by
  simp only [varsReducing, List.mem_filter, decide_eq_true_eq] at hy
  intro hmem
  exact (hinv.eqs_vars_spec x hx y hmem).2 hy.2.2

/-- Every variable appearing on the RHS of an equation for `x < st.nextVar` belongs to
`varsBypassing g st`. -/
theorem rhs_vars_mem_bypassing (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {x y : ℕ} (hx : x < st.nextVar) (hy : y ∈ varsOf (st.eqs x)) :
    y ∈ varsBypassing g st := by
  rcases hinv.eqs_vars_spec x hx y hy with ⟨hylt, hyne⟩
  simp only [varsBypassing, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hylt, fun h ↦ hyne h.2⟩

/-- Equation `eq:CvarsReducing` (`main.tex` lines 1620–1624): for every `x < st.nextVar`,
`symLeastSol st x` satisfies the fixed-point equation `evalSym (symLeastSol st) (st.eqs x) =
symLeastSol st x` (in particular, for every reducing-item variable `x ∈ Vars_r`, `val(x)` is
determined in one step from the values of `Vars_b`). -/
theorem val_reducing_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {x : ℕ} (hx : x < st.nextVar) :
    symLeastSol st x = evalSym (symLeastSol st) (st.eqs x) := by
  have hclosed_eqs : ∀ u ∈ List.range st.nextVar,
      ∀ y ∈ varsOf (st.eqs u), y ∈ List.range st.nextVar :=
    fun u hu y hy ↦ List.mem_range.mpr (hinv.eqs_vars_spec u (List.mem_range.mp hu) y hy).1
  have hsol_graph : IsGraphSolution (List.range st.nextVar)
      (adjOfEqs (List.range st.nextVar) st.eqs) (initOfEqs st.eqs) (symLeastSol st) := by
    rw [isGraphSolution_iff]
    intro u hu
    rw [symLeastSol_eq_reachInit]
    refine ⟨init_subset_reachInit hu, fun y hy ↦ ?_⟩
    rw [symLeastSol_eq_reachInit]
    exact reachInit_mono_of_edge hy
  have hsol_sym := (isSymSolution_iff_isGraphSolution hclosed_eqs).mpr hsol_graph
  apply Finset.Subset.antisymm _ (isSymSolution_iff.mp hsol_sym x (List.mem_range.mpr hx))
  intro d hd
  rw [symLeastSol_eq_reachInit, mem_reachInit_iff] at hd
  rcases hd with ⟨z, hz, hreach, hdz⟩
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨y, hstep, hrest⟩
  · exact mem_evalSym_iff.mpr (Or.inl (mem_ground_iff.mp hdz))
  · have hy_adj : y ∈ adjOfEqs (List.range st.nextVar) st.eqs x := hstep
    have hy_vars := (mem_adjOfEqs_iff.mp hy_adj).2
    refine mem_evalSym_iff.mpr (Or.inr ⟨y, mem_varsOf_iff.mp hy_vars, ?_⟩)
    rw [symLeastSol_eq_reachInit, mem_reachInit_iff]
    exact ⟨z, hz, hrest, hdz⟩

/-- Exact characterization of `singletonVar?` returning `some y`. -/
private theorem singletonVar?_eq_some_iff {nextVar : ℕ} {Δ : Finset (SymLookahead T ℕ)} {x y : ℕ} :
    singletonVar? nextVar Δ x = some y →
      y < nextVar ∧ Δ \ {Sum.inr x} = {Sum.inr y} := by
  intro h
  have hmem : y ∈ List.range nextVar := List.mem_of_find?_eq_some h
  have hpred : Δ \ {Sum.inr x} = {Sum.inr y} :=
    of_decide_eq_true (@List.find?_some ℕ (fun z ↦ decide (Δ \ {Sum.inr x} = {Sum.inr z})) y _ h)
  exact ⟨List.mem_range.mp hmem, hpred⟩

/-- Structural invariants of Algorithm 5 (`reduceSystem`) on a reduced grammar `𝒢`. -/
structure ReduceSystemInv {N : Type*} [DecidableEq N] (st : SymBuildState T N)
    (done : List ℕ) (cls : ℕ → ℕ) (rvars : List ℕ) : Prop where
  /-- `rvars` is a sublist/subset of processed variables `done`. -/
  rvars_sub : ∀ r ∈ rvars, r ∈ done
  /-- `rvars` has no duplicate entries. -/
  rvars_nodup : rvars.Nodup
  /-- Every representative in `rvars` is a fixed point of `class`. -/
  class_rvar : ∀ r ∈ rvars, cls r = r
  /-- Every processed variable maps into `rvars`. -/
  class_mem : ∀ u ∈ done, cls u ∈ rvars
  /-- Every eliminated variable `u ∈ done \ rvars` has a strictly smaller bypassing variable
  `y < u` such that `eqs u \ {u} = {y}` and `class u = class y`. -/
  elim_spec : ∀ u ∈ done, u ∉ rvars →
    ∃ y ∈ done, y < u ∧ st.eqs u \ {Sum.inr u} = {Sum.inr y} ∧ cls u = cls y

/-- Preservation of `ReduceSystemInv` across the creation-order fold of Algorithm 5 (`main.tex`
lines 1436–1458) for any reduced grammar `𝒢`. -/
theorem reduceSystem_inv (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st) :
    let res := reduceSystem g st
    ReduceSystemInv st (varsBypassing g st) res.classMap res.rvars := by
  have hfold : ∀ (rem done : List ℕ) (acc : (ℕ → ℕ) × List ℕ),
      (∀ u ∈ rem, u ∈ varsBypassing g st) →
      (∀ u ∈ done, u ∈ varsBypassing g st) →
      (∀ u ∈ done, ∀ v ∈ rem, u < v) →
      rem.Pairwise (· < ·) →
      (∀ y ∈ varsBypassing g st, ∀ v ∈ rem, y < v → y ∈ done ∨ y ∈ rem) →
      ReduceSystemInv st done acc.1 acc.2 →
      let out := rem.foldl (reduceSystemStep st.nextVar st.eqs) acc
      ReduceSystemInv st (done ++ rem) out.1 out.2 := by
    intro rem
    induction rem with
    | nil =>
      intro done acc _ _ _ _ _ hri
      simpa using hri
    | cons x xs ih =>
      intro done acc hrem hdone hlt hpw hcov hri
      dsimp only [List.foldl_cons]
      have hx_byp : x ∈ varsBypassing g st := hrem x List.mem_cons_self
      have hx_lt : x < st.nextVar := by
        simp only [varsBypassing, List.mem_filter, List.mem_range] at hx_byp
        exact hx_byp.1
      rw [List.pairwise_cons] at hpw
      have hx_not_done : x ∉ done := fun h ↦ Nat.lt_irrefl x (hlt x h x List.mem_cons_self)
      -- Every bypassing variable `y < x` is already in `done`!
      have hlt_done : ∀ y ∈ varsBypassing g st, y < x → y ∈ done := by
        intro y hyb hyx
        rcases hcov y hyb x List.mem_cons_self hyx with h1 | h2
        · exact h1
        · rcases List.mem_cons.mp h2 with rfl | hyxs
          · exact absurd hyx (Nat.lt_irrefl _)
          · exact absurd (hpw.1 y hyxs) (by omega)
      -- Step `reduceSystemStep` on `x`
      set acc₁ := reduceSystemStep st.nextVar st.eqs acc x
      have hri₁ : ReduceSystemInv st (done ++ [x]) acc₁.1 acc₁.2 := by
        dsimp only [acc₁, reduceSystemStep]
        cases hsing : singletonVar? st.nextVar (st.eqs x) x with
        | some x' =>
          rcases singletonVar?_eq_some_iff hsing with ⟨hx'lt, hxeq⟩
          -- Prove `x' < x` using `IsReduced g` (`hinv.eqs_prev`) and `hinv.var0_eof`
          have hx_pos : 0 < x := by
            by_contra h0
            have hx0 : x = 0 := by omega
            subst hx0
            have heof_in : Sum.inl Lookahead.eof ∈ st.eqs 0 \ {Sum.inr 0} :=
              Finset.mem_sdiff.mpr ⟨hinv.var0_eof, by simp⟩
            rw [hxeq, Finset.mem_singleton] at heof_in
            cases heof_in
          rcases hinv.eqs_prev hg x hx_lt hx_pos with ⟨Δ₀, hΔsub, ⟨s₀, hs₀⟩, hΔlt⟩
          have hs₀_ne : s₀ ≠ Sum.inr x := by
            intro heq; subst heq
            exact Nat.lt_irrefl x (hΔlt x (mem_varsOf_iff.mpr hs₀))
          have hs₀_sdiff : s₀ ∈ st.eqs x \ {Sum.inr x} :=
            Finset.mem_sdiff.mpr ⟨hΔsub hs₀, by simp [hs₀_ne]⟩
          rw [hxeq, Finset.mem_singleton] at hs₀_sdiff
          subst hs₀_sdiff
          have hx'_lt_x : x' < x := hΔlt x' (mem_varsOf_iff.mpr hs₀)
          have hx'_byp : x' ∈ varsBypassing g st :=
            rhs_vars_mem_bypassing g hinv hx_lt (mem_varsOf_iff.mpr (hΔsub hs₀))
          have hx'_done : x' ∈ done := hlt_done x' hx'_byp hx'_lt_x
          have hx_not_rv : x ∉ acc.2 := fun h ↦ hx_not_done (hri.rvars_sub x h)
          refine ⟨fun r hr ↦ List.mem_append_left _ (hri.rvars_sub r hr), hri.rvars_nodup,
            ?_, ?_, ?_⟩
          · intro r hr
            have hrx : r ≠ x := fun h ↦ hx_not_rv (h ▸ hr)
            simp [Function.update, hrx, hri.class_rvar r hr]
          · intro u hu
            simp only [List.mem_append, List.mem_singleton] at hu
            rcases hu with hud | rfl
            · have hux : u ≠ x := fun h ↦ hx_not_done (h ▸ hud)
              simp [Function.update, hux, hri.class_mem u hud]
            · simp [Function.update, hri.class_mem x' hx'_done]
          · intro u hu hnotrv
            simp only [List.mem_append, List.mem_singleton] at hu
            rcases hu with hud | rfl
            · have hux : u ≠ x := fun h ↦ hx_not_done (h ▸ hud)
              rcases hri.elim_spec u hud hnotrv with ⟨y, hyd, hyu, hyeq, hycls⟩
              have hyx : y ≠ x := fun h ↦ hx_not_done (h ▸ hyd)
              exact ⟨y, List.mem_append_left _ hyd, hyu, hyeq,
                by simp [Function.update, hux, hyx, hycls]⟩
            · exact ⟨x', List.mem_append_left _ hx'_done, hx'_lt_x, hxeq,
                by simp [Function.update]⟩
        | none =>
          have hx_not_rv : x ∉ acc.2 := fun h ↦ hx_not_done (hri.rvars_sub x h)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr ⊢
            rcases hr with hr | rfl
            · exact Or.inl (hri.rvars_sub r hr)
            · exact Or.inr rfl
          · simp only [List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
            exact ⟨hri.rvars_nodup, fun a ha b hb heq ↦ hx_not_rv (hb ▸ heq ▸ ha)⟩
          · intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · have hrx : r ≠ x := fun h ↦ hx_not_rv (h ▸ hr)
              simp [Function.update, hrx, hri.class_rvar r hr]
            · simp [Function.update]
          · intro u hu
            simp only [List.mem_append, List.mem_singleton] at hu ⊢
            rcases hu with hud | rfl
            · have hux : u ≠ x := fun h ↦ hx_not_done (h ▸ hud)
              rw [Function.update_of_ne hux]
              exact Or.inl (hri.class_mem u hud)
            · simp [Function.update]
          · intro u hu hnotrv
            simp only [List.mem_append, List.mem_singleton, not_or] at hu hnotrv
            rcases hu with hud | rfl
            · have hux : u ≠ x := fun h ↦ hx_not_done (h ▸ hud)
              rcases hri.elim_spec u hud hnotrv.1 with ⟨y, hyd, hyu, hyeq, hycls⟩
              have hyx : y ≠ x := fun h ↦ hx_not_done (h ▸ hyd)
              exact ⟨y, List.mem_append_left _ hyd, hyu, hyeq,
                by simp [Function.update, hux, hyx, hycls]⟩
            · exact absurd rfl hnotrv.2
      have hres := ih (done ++ [x]) acc₁
        (fun u hu ↦ hrem u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ by
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact hdone u hu
          · exact hx_byp)
        (fun u hu v hv ↦ by
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact hlt u hu v (List.mem_cons_of_mem _ hv)
          · exact hpw.1 v hv)
        hpw.2
        (fun y hyb v hv hyv ↦ by
          rcases hcov y hyb v (List.mem_cons_of_mem _ hv) hyv with h1 | h2
          · exact Or.inl (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
            · exact Or.inr h2')
        hri₁
      simpa [List.append_assoc] using hres
  have hpw_range : (List.range st.nextVar).Pairwise (· < ·) := List.pairwise_lt_range
  have hpw_byp : (varsBypassing g st).Pairwise (· < ·) := hpw_range.filter _
  have hinit_ri : ReduceSystemInv st [] id [] :=
    ⟨fun _ h ↦ (by cases h), List.nodup_nil, fun _ h ↦ (by cases h),
      fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  simpa [reduceSystem] using hfold (varsBypassing g st) [] (id, [])
    (fun _ h ↦ h) (fun _ h ↦ (by cases h)) (fun _ h ↦ (by cases h))
    hpw_byp (fun y hy _ _ _ ↦ Or.inr hy) hinit_ri

/-- **End-to-end exactness of Algorithms 5 & 6 + Step 4** (`main.tex` lines 1626–1727):
for every reduced grammar `𝒢` and Algorithm 4 output `st` satisfying `SymInv g st`,
the computable valuation `lalr1PipelineVal g st` equals the exact least solution `symLeastSol st`
on every variable `x < st.nextVar`. -/
theorem lalr1PipelineVal_eq_symLeastSol (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {x : ℕ} (hx : x < st.nextVar) :
    lalr1PipelineVal g st x = symLeastSol st x := by
  set res := reduceSystem g st
  have hri : ReduceSystemInv st (varsBypassing g st) res.classMap res.rvars :=
    reduceSystem_inv g hg hinv
  have hclosed_rvars : ClosedAdj res.rvars (adjOfEqs res.rvars res.reqs) := by
    rw [closedAdj_iff]
    intro u _ v hv
    exact (mem_adjOfEqs_iff.mp hv).1
  have hdp := traverseDeRemer_eq_leastSolution (vs := res.rvars)
    (adj := adjOfEqs res.rvars res.reqs) (init := initOfEqs res.reqs) hclosed_rvars
  set valR := reducedSystemVal g st
  change IsGraphSolution res.rvars (adjOfEqs res.rvars res.reqs) (initOfEqs res.reqs) valR ∧
    ∀ f, IsGraphSolution res.rvars (adjOfEqs res.rvars res.reqs) (initOfEqs res.reqs) f →
      ∀ r ∈ res.rvars, valR r ⊆ f r at hdp
  let valB : ℕ → Finset (Lookahead T) := fun u ↦ valR (res.classMap u)
  -- Step A: `symLeastSol st u ⊆ lalr1PipelineVal g st u` for all `u < st.nextVar`
  have hpipe_sol : IsSymSolution (List.range st.nextVar) st.eqs (lalr1PipelineVal g st) := by
    rw [isSymSolution_iff]
    -- First show `evalSym valB (st.eqs u) ⊆ valB u` for every `u ∈ varsBypassing g st`
    have hbyp_sol : ∀ u ∈ varsBypassing g st, evalSym valB (st.eqs u) ⊆ valB u := by
      intro u hu d hd
      have hu_lt : u < st.nextVar := by
        simp only [varsBypassing, List.mem_filter, List.mem_range] at hu; exact hu.1
      by_cases hur : u ∈ res.rvars
      · have hclsu : res.classMap u = u := hri.class_rvar u hur
        change d ∈ valR (res.classMap u)
        rw [hclsu]
        rcases mem_evalSym_iff.mp hd with hgr | ⟨y, hy, hdy⟩
        · have hgr_req : Sum.inl d ∈ res.reqs u := by
            simp only [res, reduceSystem, rewriteEqRHS, Finset.mem_sdiff, Finset.mem_image,
              Finset.mem_singleton]
            exact ⟨⟨Sum.inl d, hgr, rfl⟩, by simp⟩
          exact (isGraphSolution_iff.mp hdp.1 u hur).1 (mem_ground_iff.mpr hgr_req)
        · have hy_byp : y ∈ varsBypassing g st :=
            rhs_vars_mem_bypassing g hinv hu_lt (mem_varsOf_iff.mpr hy)
          have hcy_rv : res.classMap y ∈ res.rvars := hri.class_mem y hy_byp
          by_cases hcyu : res.classMap y = u
          · change d ∈ valR (res.classMap y) at hdy
            rwa [hcyu] at hdy
          · have hcy_req : Sum.inr (res.classMap y) ∈ res.reqs u := by
              simp only [res, reduceSystem, rewriteEqRHS, Finset.mem_sdiff, Finset.mem_image,
                Finset.mem_singleton]
              exact ⟨⟨Sum.inr y, hy, rfl⟩, fun h ↦ hcyu (Sum.inr.inj h)⟩
            have hcy_adj : res.classMap y ∈ adjOfEqs res.rvars res.reqs u :=
              mem_adjOfEqs_iff.mpr ⟨hcy_rv, mem_varsOf_iff.mpr hcy_req⟩
            exact (isGraphSolution_iff.mp hdp.1 u hur).2 (res.classMap y) hcy_adj hdy
      · rcases hri.elim_spec u hu hur with ⟨y, _, _, hueq, hclseq⟩
        rcases mem_evalSym_iff.mp hd with hgr | ⟨z, hz, hdz⟩
        · have hmem : Sum.inl d ∈ st.eqs u \ {Sum.inr u} :=
            Finset.mem_sdiff.mpr ⟨hgr, by simp⟩
          rw [hueq, Finset.mem_singleton] at hmem
          cases hmem
        · by_cases hzu : z = u
          · subst hzu; exact hdz
          · have hmem : Sum.inr z ∈ st.eqs u \ {Sum.inr u} :=
              Finset.mem_sdiff.mpr ⟨hz, by simp [hzu]⟩
            rw [hueq, Finset.mem_singleton, Sum.inr.injEq] at hmem
            subst hmem
            change d ∈ valR (res.classMap z) at hdz
            change d ∈ valR (res.classMap u)
            rwa [hclseq]
    -- On `u < st.nextVar`, `evalSym (lalr1PipelineVal g st) (st.eqs u) = evalSym valB (st.eqs u)`
    have heval_eq : ∀ u < st.nextVar,
        evalSym (lalr1PipelineVal g st) (st.eqs u) = evalSym valB (st.eqs u) := by
      intro u hu
      ext d
      simp only [mem_evalSym_iff]
      constructor
      · rintro (h | ⟨y, hy, hdy⟩)
        · exact Or.inl h
        · have hyne : ¬ isReducing g (st.varCore y) := fun hr ↦
            (hinv.eqs_vars_spec u hu y (mem_varsOf_iff.mpr hy)).2 hr.2
          simp only [lalr1PipelineVal, hyne, ↓reduceIte] at hdy
          exact Or.inr ⟨y, hy, hdy⟩
      · rintro (h | ⟨y, hy, hdy⟩)
        · exact Or.inl h
        · have hyne : ¬ isReducing g (st.varCore y) := fun hr ↦
            (hinv.eqs_vars_spec u hu y (mem_varsOf_iff.mpr hy)).2 hr.2
          refine Or.inr ⟨y, hy, ?_⟩
          simp only [lalr1PipelineVal, hyne, ↓reduceIte]
          exact hdy
    intro u hu
    have hult : u < st.nextVar := List.mem_range.mp hu
    rw [heval_eq u hult]
    dsimp only [lalr1PipelineVal]
    split_ifs with ha
    · exact Finset.Subset.refl _
    · have hubyp : u ∈ varsBypassing g st := by
        simp only [varsBypassing, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hult, ha⟩
      exact hbyp_sol u hubyp
  have hclosed_eqs : ∀ u ∈ List.range st.nextVar,
      ∀ y ∈ varsOf (st.eqs u), y ∈ List.range st.nextVar :=
    fun u hu y hy ↦ List.mem_range.mpr (hinv.eqs_vars_spec u (List.mem_range.mp hu) y hy).1
  have hclosed_all : ClosedAdj (List.range st.nextVar)
      (adjOfEqs (List.range st.nextVar) st.eqs) := by
    rw [closedAdj_iff]; intro u _ v hv
    exact (mem_adjOfEqs_iff.mp hv).1
  have hle_pipe : ∀ u < st.nextVar, symLeastSol st u ⊆ lalr1PipelineVal g st u := by
    intro u hu
    rw [symLeastSol_eq_reachInit]
    exact reachInit_le_of_isGraphSolution hclosed_all
      ((isSymSolution_iff_isGraphSolution hclosed_eqs).mp hpipe_sol) (List.mem_range.mpr hu)
  -- Step B: `lalr1PipelineVal g st u ⊆ symLeastSol st u`
  -- First prove `symLeastSol st (res.classMap u) ⊆ symLeastSol st u` for `u ∈ varsBypassing g st`
  have hcls_le : ∀ u, u ∈ varsBypassing g st →
      symLeastSol st (res.classMap u) ⊆ symLeastSol st u := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      have hult : u < st.nextVar := by
        simp only [varsBypassing, List.mem_filter, List.mem_range] at hu; exact hu.1
      by_cases hur : u ∈ res.rvars
      · rw [hri.class_rvar u hur]
      · rcases hri.elim_spec u hu hur with ⟨y, hyb, hyu, hueq, hclseq⟩
        rw [hclseq]
        have hy_in : Sum.inr y ∈ st.eqs u := by
          have hmem : Sum.inr y ∈ st.eqs u \ {Sum.inr u} := by
            rw [hueq]; exact Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp hmem).1
        have hstep_sub : symLeastSol st y ⊆ symLeastSol st u := by
          rw [val_reducing_eq g hinv hult]
          intro d hd
          exact mem_evalSym_iff.mpr (Or.inr ⟨y, hy_in, hd⟩)
        exact (ih y hyu hyb).trans hstep_sub
  -- Show `symLeastSol st` is a graph solution on `res.rvars`
  have hsym_rsol : IsGraphSolution res.rvars (adjOfEqs res.rvars res.reqs)
      (initOfEqs res.reqs) (symLeastSol st) := by
    rw [isGraphSolution_iff]
    intro r hr
    have hrbyp : r ∈ varsBypassing g st := hri.rvars_sub r hr
    have hrlt : r < st.nextVar := by
      simp only [varsBypassing, List.mem_filter, List.mem_range] at hrbyp; exact hrbyp.1
    refine ⟨?_, ?_⟩
    · intro d hd
      have hd_req : Sum.inl d ∈ res.reqs r := mem_ground_iff.mp hd
      simp only [res, reduceSystem, rewriteEqRHS, Finset.mem_sdiff, Finset.mem_image] at hd_req
      rcases hd_req.1 with ⟨s, hs, hseq⟩
      cases s with
      | inl d' =>
        cases hseq
        rw [val_reducing_eq g hinv hrlt]
        exact mem_evalSym_iff.mpr (Or.inl hs)
      | inr _ => cases hseq
    · intro z hz
      have hz_req : Sum.inr z ∈ res.reqs r := mem_varsOf_iff.mp (mem_adjOfEqs_iff.mp hz).2
      simp only [res, reduceSystem, rewriteEqRHS, Finset.mem_sdiff, Finset.mem_image] at hz_req
      rcases hz_req.1 with ⟨s, hs, hseq⟩
      cases s with
      | inl _ => cases hseq
      | inr y =>
        have hcy : res.classMap y = z := Sum.inr.inj hseq
        have hyb : y ∈ varsBypassing g st :=
          rhs_vars_mem_bypassing g hinv hrlt (mem_varsOf_iff.mpr hs)
        have hsub1 : symLeastSol st z ⊆ symLeastSol st y := hcy ▸ hcls_le y hyb
        have hsub2 : symLeastSol st y ⊆ symLeastSol st r := by
          rw [val_reducing_eq g hinv hrlt]
          intro d hd
          exact mem_evalSym_iff.mpr (Or.inr ⟨y, hs, hd⟩)
        exact hsub1.trans hsub2
  have hvalR_le : ∀ r ∈ res.rvars, valR r ⊆ symLeastSol st r := hdp.2 (symLeastSol st) hsym_rsol
  have hvalB_le : ∀ u ∈ varsBypassing g st, valB u ⊆ symLeastSol st u := fun u hu ↦
    (hvalR_le (res.classMap u) (hri.class_mem u hu)).trans (hcls_le u hu)
  have hpipe_le : lalr1PipelineVal g st x ⊆ symLeastSol st x := by
    dsimp only [lalr1PipelineVal]
    split_ifs with ha
    · rw [val_reducing_eq g hinv hx]
      intro d hd
      rcases mem_evalSym_iff.mp hd with hgr | ⟨y, hy, hdy⟩
      · exact mem_evalSym_iff.mpr (Or.inl hgr)
      · have hyb := rhs_vars_mem_bypassing g hinv hx (mem_varsOf_iff.mpr hy)
        exact mem_evalSym_iff.mpr (Or.inr ⟨y, hy, hvalB_le y hyb hdy⟩)
    · have hxb : x ∈ varsBypassing g st := by
        simp only [varsBypassing, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hx, ha⟩
      exact hvalB_le x hxb
  exact Finset.Subset.antisymm hpipe_le (hle_pipe x hx)

/-- **End-to-end symbolic LALR(1) lookahead theorem** (§6, Algorithms 4 → 5 → 6 → Step 4):
for every reduced grammar `𝒢`, evaluating the symbolic states of Algorithm 4 under the
computable pipeline valuation `lalr1PipelineVal` yields the exact merged LRm(1) lookahead sets. -/
theorem lalr1_pipeline_lookahead_eq_lrm (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g)
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)}
    (hP : P ∈ (buildSymbolic g symOrder itemOrder).states)
    (core : LR0Item T (Option g.NT)) :
    evalSym (lalr1PipelineVal g (buildSymbolic g symOrder itemOrder)) (lookaheadOf P core) =
      lookaheadOf (mergeClass g (prj P)) core := by
  set st := buildSymbolic g symOrder itemOrder
  have hinv := (buildSymbolic_spec g hsym_cov hitem_nd hitem_cov).1
  change SymInv g st at hinv
  rw [← symbolic_lookahead_eq_lrm g hg hsym_cov hitem_nd hitem_cov hP core]
  ext d
  simp only [mem_evalSym_iff]
  have hvar_lt : ∀ y, Sum.inr y ∈ lookaheadOf P core → y < st.nextVar := by
    intro y hy
    rw [(hinv.states_closed P hP).2] at hy
    rcases vars_of_closure1_sym g hy with ⟨k, hk, _, hyk⟩ | ⟨k, hk, _, hyk⟩
    · rcases hinv.ker_var P hP k hk with ⟨x, hxlt, _, _, hxla⟩
      rw [hxla, Finset.mem_singleton, Sum.inr.injEq] at hyk; subst hyk; exact hxlt
    · rcases hinv.ker_var P hP k hk with ⟨x, hxlt, _, _, hxla⟩
      rw [hxla, Finset.mem_singleton, Sum.inr.injEq] at hyk; subst hyk; exact hxlt
  constructor
  · rintro (h | ⟨y, hy, hdy⟩)
    · exact Or.inl h
    · rw [lalr1PipelineVal_eq_symLeastSol g hg hinv (hvar_lt y hy)] at hdy
      exact Or.inr ⟨y, hy, hdy⟩
  · rintro (h | ⟨y, hy, hdy⟩)
    · exact Or.inl h
    · refine Or.inr ⟨y, hy, ?_⟩
      rwa [lalr1PipelineVal_eq_symLeastSol g hg hinv (hvar_lt y hy)]

/-- **End-to-end LALR(1) decision theorem** (§6, `main.tex` lines 1335–1342 & 1589–1727):
a reduced grammar `𝒢` is LALR(1) if and only if the parsing table built from the symbolic
automaton (Algorithm 4) with lookaheads computed by Algorithms 5–6 and Step 4 (`lalr1PipelineVal`)
is conflict-free. -/
theorem lalr1_pipeline_isConflictFree_iff_isLALR1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g)
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    IsConflictFree g (symAutomaton g hsym_cov hitem_nd hitem_cov)
      (laLALR g (lalr1PipelineVal g (buildSymbolic g symOrder itemOrder))) ↔ IsLALR1 g := by
  set st := buildSymbolic g symOrder itemOrder
  rw [← symbolic_isConflictFree_iff_isLALR1 g hg hsym_cov hitem_nd hitem_cov]
  have hinv := (buildSymbolic_spec g hsym_cov hitem_nd hitem_cov).1
  change SymInv g st at hinv
  have hla_eq : ∀ P ∈ (symAutomaton g hsym_cov hitem_nd hitem_cov).states,
      ∀ r ∈ g.rules, laLALR g (lalr1PipelineVal g st) P r = laLALR g (symLeastSol st) P r := by
    intro P hP r _
    have hP' : P ∈ st.states := List.mem_toFinset.mp hP
    rw [laLALR_apply, laLALR_apply,
      lalr1_pipeline_lookahead_eq_lrm g hg hsym_cov hitem_nd hitem_cov hP',
      symbolic_lookahead_eq_lrm g hg hsym_cov hitem_nd hitem_cov hP']
  constructor
  · intro hcf
    refine isConflictFree_of_map g id (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ _ _ h ↦ h) ?_ hcf
    intro P hP r hr
    dsimp only [id]
    change laLALR g (symLeastSol st) P r ⊆ laLALR g (lalr1PipelineVal g st) P r
    rw [hla_eq P hP r hr]
  · intro hcf
    refine isConflictFree_of_map g id (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ _ _ h ↦ h) ?_ hcf
    intro P hP r hr
    dsimp only [id]
    change laLALR g (lalr1PipelineVal g st) P r ⊆ laLALR g (symLeastSol st) P r
    rw [hla_eq P hP r hr]

end ReducedSystemProofs

end Papers.arxiv_1807_05555

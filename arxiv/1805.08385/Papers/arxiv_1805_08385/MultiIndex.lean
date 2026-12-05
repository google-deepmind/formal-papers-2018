module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_1805_08385.ProductFormula

/-!
# Multi-index Taylor decomposition of stage-ordered exponential products

This module formalizes the multi-index Taylor expansion of stage-ordered exponential products
(`eq:avg` and `V(λ)`) and their exact partition into nondegenerate and degenerate terms, used
throughout Sections 3–4 of Childs–Ostrander–Su (`arXiv:1805.08385`).

## Main definitions

* `Papers.arxiv_1805_08385.stageFactors`: flat row-major list of `κ * L` exponential arguments.
* `Papers.arxiv_1805_08385.IsNondegMultiIndex`: nondegeneracy predicate on multi-indices of
  stage-ordered exponential products.
* `Papers.arxiv_1805_08385.stageTaylorTerm`, `stageNondegTerm`, `stageDegTerm`: `s`th-order
  Taylor, nondegenerate, and degenerate terms of `stageProduct`.
* `Papers.arxiv_1805_08385.avgTaylorTerm`, `avgNondegTerm`, `avgDegTerm`: `s`th-order Taylor,
  nondegenerate, and degenerate terms of `avgEvolution`.
* `Papers.arxiv_1805_08385.idealTaylorTerm`, `idealNondegTerm`, `idealDegTerm`: `s`th-order
  Taylor, nondegenerate, and degenerate terms of `idealEvolution`.

## Main results

* `Papers.arxiv_1805_08385.taylorTermList_of_finRange`: multi-index expansion of
  `taylorTermList`.
* `Papers.arxiv_1805_08385.stageTaylorTerm_eq_nondeg_add_deg`,
  `avgTaylorTerm_eq_nondeg_add_deg`, `idealTaylorTerm_eq_nondeg_add_deg`: exact partitions into
  nondegenerate and degenerate terms.
* `Papers.arxiv_1805_08385.hasSum_stageTaylorTerm`, `hasSum_avgTaylorTerm`,
  `hasSum_idealTaylorTerm`: Taylor series convergence for `stageProduct`, `avgEvolution`, and
  `idealEvolution`.
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Multi-index expansion of `taylorTermList` -/

section MultiIndex

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The flat list of `κ * L` scaled summands in `stageProduct q π σ H lam`, in row-major order. -/
def stageFactors {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) : List (Matrix d d ℂ) :=
  (List.finRange (κ * L)).map fun i =>
    let p := finProdFinEquiv.symm i
    ((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))

omit [Fintype d] [DecidableEq d] in
/-- Explicit formula for `stageFactors`. -/
theorem stageFactors_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    stageFactors q π σ H lam =
      (List.finRange (κ * L)).map fun i =>
        let p := finProdFinEquiv.symm i
        ((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2)) := by
  rfl

/-- Row-major enumeration of `Fin κ × Fin L` via `finProdFinEquiv.symm`. -/
theorem map_finProdFinEquiv_symm_finRange (κ L : ℕ) :
    (List.finRange (κ * L)).map finProdFinEquiv.symm =
      (List.finRange κ).flatMap fun a => (List.finRange L).map fun b => (a, b) := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    have hfinAdd :
        List.finRange ((κ + 1) * L) =
          (List.finRange (κ * L)).map (Fin.castLE (by nlinarith)) ++
            (List.finRange L).map fun b => ⟨κ * L + b.1, by nlinarith [b.2]⟩ := by
      refine List.ext_getElem (by simp; ring) fun n hn₁ hn₂ => ?_
      simp only [List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange]
      split_ifs with hlt
      · simp
      · simp only [List.getElem_map, List.getElem_finRange, Fin.ext_iff, Fin.val_cast]
        omega
    have hleft :
        ((List.finRange (κ * L)).map (Fin.castLE (m := (κ + 1) * L) (by nlinarith))).map
            finProdFinEquiv.symm =
          ((List.finRange (κ * L)).map finProdFinEquiv.symm).map fun p =>
            (p.1.castSucc, p.2) := by
      refine List.ext_getElem (by simp) fun n hn₁ hn₂ => ?_
      simp only [List.getElem_map, List.getElem_finRange]
      apply finProdFinEquiv.injective
      simp only [Equiv.apply_symm_apply]
      have hEq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply
        (⟨n, by simpa using hn₁⟩ : Fin (κ * L)))
      ext
      simpa [finProdFinEquiv] using hEq.symm
    have hright :
        ((List.finRange L).map fun b =>
            (⟨κ * L + b.1, by nlinarith [b.2]⟩ : Fin ((κ + 1) * L))).map
            finProdFinEquiv.symm =
          (List.finRange L).map fun b => (Fin.last κ, b) := by
      refine List.ext_getElem (by simp) fun n hn₁ hn₂ => ?_
      simp only [List.getElem_map, List.getElem_finRange]
      apply finProdFinEquiv.injective
      simp only [Equiv.apply_symm_apply]
      ext
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_last]
      ring
    rw [hfinAdd, List.map_append, hleft, hright, ih, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun a _ => ?_
    simp [List.map_map, Function.comp_def]

/-- `stageProduct` equals the product of exponentials of `stageFactors`. -/
theorem stageProduct_eq_exp_prod {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    stageProduct q π σ H lam = ((stageFactors q π σ H lam).map NormedSpace.exp).prod := by
  have hmap :
      (stageFactors q π σ H lam).map NormedSpace.exp =
        ((List.finRange (κ * L)).map finProdFinEquiv.symm).map fun p =>
          NormedSpace.exp (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) := by
    rw [stageFactors_eq, List.map_map, List.map_map]
    rfl
  have hprod_flatMap : ∀ (xs : List (Fin κ)) (g : Fin κ → List (Matrix d d ℂ)),
      (xs.flatMap g).prod = (xs.map fun a => (g a).prod).prod := by
    intro xs g
    induction xs with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [hmap, map_finProdFinEquiv_symm_finRange, List.map_flatMap, stageProduct_eq, hprod_flatMap]
  simp [List.map_map, Function.comp_def]

/-- Multi-index expansion of `taylorTermList ((List.finRange N).map f) s`. -/
theorem taylorTermList_of_finRange {N : ℕ} (f : Fin N → Matrix d d ℂ) (s : ℕ) :
    taylorTermList ((List.finRange N).map f) s =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) s,
        ((List.finRange N).map fun i => (Nat.factorial (α i) : ℂ)⁻¹ • f i ^ α i).prod := by
  induction N generalizing s with
  | zero =>
    rw [List.finRange_zero, List.map_nil, taylorTermList_nil, Finset.univ_eq_empty,
      Finset.piAntidiag_empty]
    split_ifs <;> simp
  | succ N ih =>
    rw [List.finRange_succ, List.map_cons, taylorTermList_cons]
    have hmap :
        List.map f (List.map Fin.succ (List.finRange N)) =
          (List.finRange N).map (fun j => f j.succ) := by
      rw [List.map_map]
      rfl
    rw [hmap]
    simp_rw [ih, Finset.mul_sum]
    rw [← Finset.sum_sigma (Finset.range (s + 1))
      (fun i => Finset.piAntidiag (Finset.univ : Finset (Fin N)) (s - i))
      (fun p => ((Nat.factorial p.1 : ℂ)⁻¹ • f 0 ^ p.1) *
        ((List.finRange N).map fun j =>
          (Nat.factorial (p.2 j) : ℂ)⁻¹ • f j.succ ^ p.2 j).prod)]
    refine Finset.sum_nbij (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have h1 : p.1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
      have h2 : ∑ j : Fin N, p.2 j = s - p.1 := (Finset.mem_piAntidiag.mp hp2).1
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
      have hrest : p₁.2 = p₂.2 := by
        ext j
        simpa using congrFun h j.succ
      cases p₁
      cases p₂
      simp only at h0 hrest
      subst h0
      subst hrest
      rfl
    · intro α hα
      simp only [Finset.mem_coe, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
        and_true] at hα
      have h0le : α 0 ≤ s := by
        rw [Fin.sum_univ_succ] at hα
        omega
      refine ⟨⟨α 0, fun j => α j.succ⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
          Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
        refine ⟨h0le, ?_⟩
        rw [Fin.sum_univ_succ] at hα
        omega
      · ext k
        refine Fin.cases ?_ ?_ k <;> simp
    · intro p _
      rw [List.map_cons, List.prod_cons, List.map_map]
      simp [Function.comp_def]

/-- Single multi-index summand of `stageProduct q π σ H lam`. -/
noncomputable def stageTermOfMultiIndex {κ L : ℕ} (q : Fin κ → ℝ)
    (π : Fin κ → Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (α : Fin (κ * L) → ℕ) : Matrix d d ℂ :=
  ((List.finRange (κ * L)).map fun i =>
    let p := finProdFinEquiv.symm i
    (Nat.factorial (α i) : ℂ)⁻¹ • (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) ^ α i).prod

/-- Explicit formula for `stageTermOfMultiIndex`. -/
theorem stageTermOfMultiIndex_eq {κ L : ℕ} (q : Fin κ → ℝ)
    (π : Fin κ → Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (α : Fin (κ * L) → ℕ) :
    stageTermOfMultiIndex q π σ H lam α =
      ((List.finRange (κ * L)).map fun i =>
        let p := finProdFinEquiv.symm i
        (Nat.factorial (α i) : ℂ)⁻¹ • (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) ^ α i).prod := by
  rfl

/-- A multi-index `α : Fin (κ * L) → ℕ` is nondegenerate (with respect to `π`) if every entry is
at most `1` and the selected Hamiltonian indices `π_{κ_r}(l_r)` are pairwise distinct. -/
@[expose] def IsNondegMultiIndex {κ L : ℕ} (π : Fin κ → Equiv.Perm (Fin L))
    (α : Fin (κ * L) → ℕ) : Prop :=
  (∀ i, α i ≤ 1) ∧
    ∀ i j, α i ≠ 0 → α j ≠ 0 →
      π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 =
      π (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 → i = j

instance instDecidableIsNondegMultiIndex {κ L : ℕ} (π : Fin κ → Equiv.Perm (Fin L))
    (α : Fin (κ * L) → ℕ) : Decidable (IsNondegMultiIndex π α) := by
  dsimp only [IsNondegMultiIndex]
  infer_instance

/-- The `s`th-order Taylor term of `stageProduct q π σ H lam`. -/
noncomputable def stageTaylorTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) : Matrix d d ℂ :=
  taylorTermList (stageFactors q π σ H lam) s

/-- Explicit formula for `stageTaylorTerm`. -/
theorem stageTaylorTerm_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    stageTaylorTerm q π σ H lam s = taylorTermList (stageFactors q π σ H lam) s := by
  rfl

/-- The `s`th-order nondegenerate term of `stageProduct q π σ H lam`. -/
noncomputable def stageNondegTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) : Matrix d d ℂ :=
  ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter (IsNondegMultiIndex π),
    stageTermOfMultiIndex q π σ H lam α

/-- Explicit formula for `stageNondegTerm`. -/
theorem stageNondegTerm_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    stageNondegTerm q π σ H lam s =
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (IsNondegMultiIndex π),
        stageTermOfMultiIndex q π σ H lam α := by
  rfl

/-- The `s`th-order degenerate term of `stageProduct q π σ H lam`. -/
noncomputable def stageDegTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) : Matrix d d ℂ :=
  ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
      (fun α => ¬ IsNondegMultiIndex π α),
    stageTermOfMultiIndex q π σ H lam α

/-- Explicit formula for `stageDegTerm`. -/
theorem stageDegTerm_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    stageDegTerm q π σ H lam s =
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (fun α => ¬ IsNondegMultiIndex π α),
        stageTermOfMultiIndex q π σ H lam α := by
  rfl

/-- Exact decomposition of `stageTaylorTerm` into nondegenerate and degenerate parts. -/
theorem stageTaylorTerm_eq_nondeg_add_deg {κ L : ℕ} (q : Fin κ → ℝ)
    (π : Fin κ → Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    stageTaylorTerm q π σ H lam s =
      stageNondegTerm q π σ H lam s + stageDegTerm q π σ H lam s := by
  unfold stageTaylorTerm stageNondegTerm stageDegTerm stageFactors stageTermOfMultiIndex
  rw [taylorTermList_of_finRange]
  exact (Finset.sum_filter_add_sum_filter_not _ (IsNondegMultiIndex π) _).symm

/-- Convergence of `stageTaylorTerm` to `stageProduct`. -/
theorem hasSum_stageTaylorTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    HasSum (stageTaylorTerm q π σ H lam) (stageProduct q π σ H lam) := by
  rw [stageProduct_eq_exp_prod]
  exact hasSum_taylorTermList (stageFactors q π σ H lam)

/-- Summability of the norms of `stageTaylorTerm`. -/
theorem summable_norm_stageTaylorTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    Summable fun s => ‖stageTaylorTerm q π σ H lam s‖ :=
  summable_norm_taylorTermList (stageFactors q π σ H lam)

/-- The `s`th-order Taylor term of the average evolution operator `eq:avg`. -/
noncomputable def avgTaylorTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) : Matrix d d ℂ :=
  ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageTaylorTerm q π σ H lam s

/-- Explicit formula for `avgTaylorTerm`. -/
theorem avgTaylorTerm_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    avgTaylorTerm q π H lam s =
      ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageTaylorTerm q π σ H lam s := by
  rfl

/-- The `s`th-order nondegenerate term of the average evolution operator `eq:avg`. -/
noncomputable def avgNondegTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) : Matrix d d ℂ :=
  ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageNondegTerm q π σ H lam s

/-- Explicit formula for `avgNondegTerm`. -/
theorem avgNondegTerm_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    avgNondegTerm q π H lam s =
      ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageNondegTerm q π σ H lam s := by
  rfl

/-- The `s`th-order degenerate term of the average evolution operator `eq:avg`. -/
noncomputable def avgDegTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) : Matrix d d ℂ :=
  ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageDegTerm q π σ H lam s

/-- Explicit formula for `avgDegTerm`. -/
theorem avgDegTerm_eq {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    avgDegTerm q π H lam s =
      ((Nat.factorial L : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), stageDegTerm q π σ H lam s := by
  rfl

/-- Exact decomposition of `avgTaylorTerm` into nondegenerate and degenerate parts. -/
theorem avgTaylorTerm_eq_nondeg_add_deg {κ L : ℕ} (q : Fin κ → ℝ)
    (π : Fin κ → Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    avgTaylorTerm q π H lam s = avgNondegTerm q π H lam s + avgDegTerm q π H lam s := by
  unfold avgTaylorTerm avgNondegTerm avgDegTerm
  simp_rw [stageTaylorTerm_eq_nondeg_add_deg, Finset.sum_add_distrib, smul_add]

/-- Convergence of `avgTaylorTerm` to `avgEvolution`. -/
theorem hasSum_avgTaylorTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    HasSum (avgTaylorTerm q π H lam) (avgEvolution q π H lam) := by
  rw [avgEvolution_eq]
  unfold avgTaylorTerm
  exact (hasSum_sum fun σ _ => hasSum_stageTaylorTerm q π σ H lam).const_smul _

/-- Summability of the norms of `avgTaylorTerm`. -/
theorem summable_norm_avgTaylorTerm {κ L : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    Summable fun s => ‖avgTaylorTerm q π H lam s‖ := by
  have hsum : Summable fun s =>
      (Nat.factorial L : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin L), ‖stageTaylorTerm q π σ H lam s‖ :=
    (summable_sum fun σ _ => summable_norm_stageTaylorTerm q π σ H lam).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) hsum
  unfold avgTaylorTerm
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- The `s`th-order Taylor term of the ideal evolution `V(λ)`. -/
noncomputable def idealTaylorTerm {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    Matrix d d ℂ :=
  (Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s

/-- Explicit formula for `idealTaylorTerm`. -/
theorem idealTaylorTerm_eq {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    idealTaylorTerm H lam s = (Nat.factorial s : ℂ)⁻¹ • (lam • ∑ j : Fin L, H j) ^ s := by
  rfl

/-- The `s`th-order nondegenerate term of `V(λ)` (`eq:nondegpf`). -/
noncomputable def idealNondegTerm {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    Matrix d d ℂ :=
  (lam ^ s / (Nat.factorial s : ℂ)) •
    ∑ m : Fin s ↪ Fin L, ((List.finRange s).map fun i => H (m i)).prod

/-- Explicit formula for `idealNondegTerm`. -/
theorem idealNondegTerm_eq {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    idealNondegTerm H lam s =
      (lam ^ s / (Nat.factorial s : ℂ)) •
        ∑ m : Fin s ↪ Fin L, ((List.finRange s).map fun i => H (m i)).prod := by
  rfl

/-- The `s`th-order degenerate term of `V(λ)`. -/
noncomputable def idealDegTerm {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    Matrix d d ℂ :=
  (lam ^ s / (Nat.factorial s : ℂ)) •
    ∑ m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
      ((List.finRange s).map fun i => H (m i)).prod

/-- Explicit formula for `idealDegTerm`. -/
theorem idealDegTerm_eq {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    idealDegTerm H lam s =
      (lam ^ s / (Nat.factorial s : ℂ)) •
        ∑ m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
          ((List.finRange s).map fun i => H (m i)).prod := by
  rfl

/-- Expansion of `(∑ j, H j) ^ s` as the sum over all `s`-tuples `m : Fin s → Fin L`. -/
theorem sum_pow_eq_sum_tuples {L : ℕ} (H : Fin L → Matrix d d ℂ) (s : ℕ) :
    (∑ j : Fin L, H j) ^ s =
      ∑ m : Fin s → Fin L, ((List.finRange s).map fun i => H (m i)).prod := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
      have hrest : p₁.2 = p₂.2 := by
        funext j
        simpa using congrFun h j.succ
      cases p₁; cases p₂; simp only at h0 hrest; subst h0; subst hrest; rfl
    · intro m _
      refine ⟨(m 0, fun j => m j.succ), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext k
      refine Fin.cases ?_ ?_ k <;> simp
    · intro p _
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      simp [Function.comp_def]

/-- Exact decomposition of `idealTaylorTerm` into nondegenerate and degenerate parts. -/
theorem idealTaylorTerm_eq_nondeg_add_deg {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    idealTaylorTerm H lam s = idealNondegTerm H lam s + idealDegTerm H lam s := by
  unfold idealTaylorTerm idealNondegTerm idealDegTerm
  rw [smul_pow, smul_smul, ← div_eq_inv_mul, ← smul_add, sum_pow_eq_sum_tuples]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s → Fin L))
    Function.Injective]
  congr 1
  symm
  refine Finset.sum_nbij (fun m : Fin s ↪ Fin L => (m : Fin s → Fin L)) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.injective⟩
  · intro m₁ _ m₂ _ h
    exact DFunLike.coe_injective h
  · intro m hm
    exact ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _
    rfl

/-- Convergence of `idealTaylorTerm` to `idealEvolution`. -/
theorem hasSum_idealTaylorTerm {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    HasSum (idealTaylorTerm H lam) (idealEvolution H lam) := by
  rw [idealEvolution_eq]
  have h0 := hasSum_taylorTermList [lam • ∑ j : Fin L, H j]
  rw [List.map_singleton, List.prod_singleton] at h0
  exact h0.congr_fun fun s => (taylorTermList_singleton _ s).symm

/-- Summability of the norms of `idealTaylorTerm`. -/
theorem summable_norm_idealTaylorTerm {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    Summable fun s => ‖idealTaylorTerm H lam s‖ := by
  have h0 := summable_norm_taylorTermList [lam • ∑ j : Fin L, H j]
  exact h0.congr fun s => by rw [taylorTermList_singleton, idealTaylorTerm_eq]

end MultiIndex

end Papers.arxiv_1805_08385

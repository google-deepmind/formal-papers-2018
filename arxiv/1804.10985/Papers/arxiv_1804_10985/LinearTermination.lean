module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.SCC
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Termination Complexity and Ranking Functions for VASS

Formalizes Section 3 (`thm:precise-complexity`, `lem-no-halfspace`, `lem-SCC`) and the
ranking-function characterization of Section 4 (`thm:onedim_rf` and the positive ranking-function
lemma) from `arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*.

## Main definitions

* `Papers.arxiv_1804_10985.lpRFeasible`, `Papers.arxiv_1804_10985.lpRObj`,
  `Papers.arxiv_1804_10985.lpRBounded`, `Papers.arxiv_1804_10985.lpROptimal`:
  rational linear program `(R)` (`main.tex:646-655`).
* `Papers.arxiv_1804_10985.lpRDualFeasible`: dual linear program `(R_dual)` (Fig. 3,
  `main.tex:904-910`).

## Main results

* `Papers.arxiv_1804_10985.no_halfspace_exists_pos_comb`: Lemma `lem-no-halfspace`
  (`main.tex:772-779`).
* `Papers.arxiv_1804_10985.precise_complexity_bounded`: Theorem `thm:precise-complexity` (A)
  (`main.tex:660-668`).
* `Papers.arxiv_1804_10985.precise_complexity_unbounded`: Theorem `thm:precise-complexity` (B)
  (`main.tex:669-671`).
* `Papers.arxiv_1804_10985.linear_iff_sccs_linear`: Lemma `lem-SCC` (`main.tex:838-841`).
* `Papers.arxiv_1804_10985.linear_iff_exists_rf`: Theorem `thm:onedim_rf` (`main.tex:887-891`).
* `Papers.arxiv_1804_10985.exists_rf_iff_exists_positive_rf`: positive ranking-function
  equivalence (`main.tex:980-1001`).
-/

public section

namespace Papers.arxiv_1804_10985

open Finset Filter Matrix Topology VASS

variable {d : ℕ} {Q : Type*}

/-! ### Rational Scaling Helper and Repeated-Cycle Validity -/

/-- Clear denominators of a nonnegative rational vector on a finite index set. -/
theorem exists_nat_scale_of_rat {ι : Type*} [Finite ι] (ρ : ι → ℚ) (hnn : ∀ i, 0 ≤ ρ i) :
    ∃ (m : ℕ) (μ : ι → ℕ), 0 < m ∧ ∀ i, (μ i : ℚ) = (m : ℚ) * ρ i := by
  have : Fintype ι := Fintype.ofFinite ι
  let m : ℕ := ∏ i : ι, (ρ i).den
  have hm : 0 < m := by
    have hprod : ∀ s : Finset ι, 0 < ∏ i ∈ s, (ρ i).den := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact Nat.mul_pos (ρ a).den_pos ih
    exact hprod Finset.univ
  have hdiv : ∀ i : ι, (ρ i).den ∣ m := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨m, fun i => (m / (ρ i).den) * (ρ i).num.toNat, hm, fun i => ?_⟩
  have hnum_nn : 0 ≤ (ρ i).num := Rat.num_nonneg.mpr (hnn i)
  have hmul : ((m / (ρ i).den) * (ρ i).den : ℕ) = m := Nat.div_mul_cancel (hdiv i)
  have hden_ne : ((ρ i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ρ i).den_pos.ne'
  have hcast : ((ρ i).num.toNat : ℚ) = ((ρ i).num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum_nn]
  have hm_cast : (m : ℚ) = ((m / (ρ i).den : ℕ) : ℚ) * ((ρ i).den : ℚ) := by
    exact_mod_cast hmul.symm
  calc (((m / (ρ i).den) * (ρ i).num.toNat : ℕ) : ℚ)
      = ((m / (ρ i).den : ℕ) : ℚ) * ((ρ i).num : ℚ) := by rw [Nat.cast_mul, hcast]
    _ = ((m / (ρ i).den : ℕ) : ℚ) * ((ρ i).den : ℚ) *
          (((ρ i).num : ℚ) / ((ρ i).den : ℚ)) := by
        field_simp [hden_ne]
    _ = (m : ℚ) * ρ i := by rw [← hm_cast, Rat.num_div_den]

/-- Repeating a cycle `C` `r` times is valid from `v₀` whenever each counter starts at least
`C.length * A.maxUpdate + r * a`, where `-a` lower-bounds every component of `C.effect`. -/
theorem isValidComp_repeatCycle {A : VASS d Q} {C : VPath A} (hcyc : C.IsCycle)
    {a : ℕ} (ha : ∀ i : Fin d, -(a : ℤ) ≤ C.effect i)
    {r : ℕ} {v₀ : Fin d → ℕ} (hv₀ : ∀ i : Fin d, C.length * A.maxUpdate + r * a ≤ v₀ i) :
    A.IsValidComp v₀ (C.repeatCycle hcyc r) := by
  induction r generalizing v₀ with
  | zero =>
    rw [C.repeatCycle_zero hcyc]
    exact A.isValidComp_nil C.start C.start_mem v₀
  | succ r ih =>
    rw [C.repeatCycle_succ hcyc r, isValidComp_append_iff]
    have hCvalid : A.IsValidComp v₀ C :=
      A.isValidComp_of_ge_length_mul_maxUpdate fun i =>
        le_trans (Nat.le_add_right _ _) (hv₀ i)
    refine ⟨hCvalid, ih fun i => ?_⟩
    have hcast := A.compEndVec_cast hCvalid i
    have hbound : ((C.length * A.maxUpdate + (r + 1) * a : ℕ) : ℤ) ≤ (v₀ i : ℤ) :=
      Int.ofNat_le.mpr (hv₀ i)
    have heff := ha i
    have hgoal : ((C.length * A.maxUpdate + r * a : ℕ) : ℤ) ≤ (A.compEndVec v₀ C i : ℤ) := by
      rw [hcast]
      push_cast at hbound ⊢
      linarith
    exact Int.ofNat_le.mp hgoal

/-! ### Rational LP `(R)` and Dual LP `(R_dual)` -/

/-- Rational update matrix `U_ℚ : Matrix (Fin d) A.transitions ℚ`. -/
@[expose] def VASS.updateMatrixQ (A : VASS d Q) : Matrix (Fin d) A.transitions ℚ :=
  A.updateMatrix.map (Int.cast : ℤ → ℚ)

/-- Characterization of `VASS.updateMatrixQ` as `Int.cast` mapped over `updateMatrix`. -/
theorem VASS.updateMatrixQ_eq (A : VASS d Q) :
    A.updateMatrixQ = A.updateMatrix.map (Int.cast : ℤ → ℚ) := rfl

/-- Entry formula for `VASS.updateMatrixQ`. -/
theorem VASS.updateMatrixQ_apply (A : VASS d Q) (i : Fin d) (t : A.transitions) :
    A.updateMatrixQ i t = (t.1.update i : ℚ) := rfl

/-- Rational oriented incidence matrix `F_ℚ : Matrix A.states A.transitions ℚ`. -/
@[expose] def VASS.incidenceMatrixQ [DecidableEq Q] (A : VASS d Q) :
    Matrix A.states A.transitions ℚ :=
  A.incidenceMatrix.map (Int.cast : ℤ → ℚ)

/-- Characterization of `VASS.incidenceMatrixQ` as `Int.cast` mapped over `incidenceMatrix`. -/
theorem VASS.incidenceMatrixQ_eq [DecidableEq Q] (A : VASS d Q) :
    A.incidenceMatrixQ = A.incidenceMatrix.map (Int.cast : ℤ → ℚ) := rfl

/-- Entry formula for `VASS.incidenceMatrixQ`. -/
theorem VASS.incidenceMatrixQ_apply [DecidableEq Q] (A : VASS d Q) (p : A.states)
    (t : A.transitions) : A.incidenceMatrixQ p t = (A.incidenceMatrix p t : ℚ) := rfl

/-- Feasibility predicate for rational LP `(R)` (`main.tex:646-655`):
`ρ ≥ 0`, `U ρ ≥ -1`, `F ρ = 0`. -/
@[expose] def lpRFeasible [DecidableEq Q] (A : VASS d Q) (ρ : A.transitions → ℚ) : Prop :=
  (∀ t, 0 ≤ ρ t) ∧
    (∀ i, (-1 : ℚ) ≤ (A.updateMatrixQ *ᵥ ρ) i) ∧
    A.incidenceMatrixQ *ᵥ ρ = 0

/-- Objective function `1^T ρ` of rational LP `(R)`. -/
@[expose] def lpRObj (A : VASS d Q) (ρ : A.transitions → ℚ) : ℚ :=
  ∑ t : A.transitions, ρ t

/-- Boundedness of rational LP `(R)`. -/
@[expose] def lpRBounded [DecidableEq Q] (A : VASS d Q) : Prop :=
  BddAbove ((lpRObj A) '' {ρ | lpRFeasible A ρ})

/-- `c ∈ ℚ` is the optimal value of rational LP `(R)`. -/
@[expose] def lpROptimal [DecidableEq Q] (A : VASS d Q) (c : ℚ) : Prop :=
  IsGreatest ((lpRObj A) '' {ρ | lpRFeasible A ρ}) c

/-- Feasibility predicate for dual LP `(R_dual)` (Fig. 3, `main.tex:904-910`):
`y_U ≥ 0` and `y_U^T U - y_F^T F ≤ -1^T`. -/
@[expose] def lpRDualFeasible [DecidableEq Q] (A : VASS d Q)
    (yU : Fin d → ℚ) (yF : A.states → ℚ) : Prop :=
  (∀ i, 0 ≤ yU i) ∧
    ∀ t : A.transitions,
      (yU ᵥ* A.updateMatrixQ) t - (yF ᵥ* A.incidenceMatrixQ) t ≤ -1

theorem lpRFeasible_zero [DecidableEq Q] (A : VASS d Q) : lpRFeasible A 0 := by
  refine ⟨fun _ => le_rfl, fun i => ?_, by simp⟩
  simp

private def lpRMatrix [DecidableEq Q] (A : VASS d Q) :
    Matrix (A.transitions ⊕ Fin d ⊕ A.states ⊕ A.states) A.transitions ℚ :=
  Matrix.fromRows (-1)
    (Matrix.fromRows (-A.updateMatrixQ)
      (Matrix.fromRows A.incidenceMatrixQ (-A.incidenceMatrixQ)))

private def lpRRhs (A : VASS d Q) :
    A.transitions ⊕ Fin d ⊕ A.states ⊕ A.states → ℚ :=
  Sum.elim 0 (Sum.elim (fun _ => 1) (Sum.elim 0 0))

private theorem lpRMatrix_mulVec_le_iff [DecidableEq Q] (A : VASS d Q)
    (ρ : A.transitions → ℚ) :
    lpRMatrix A *ᵥ ρ ≤ lpRRhs A ↔ lpRFeasible A ρ := by
  simp only [lpRMatrix, lpRRhs, fromRows_mulVec, Sum.elim_le_elim_iff, neg_mulVec, one_mulVec]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun t => by have := h1 t; simp only [Pi.neg_apply, Pi.zero_apply] at this; linarith,
      fun i => by have := h2 i; simp only [Pi.neg_apply] at this; linarith,
      funext fun p => ?_⟩
    have hp3 := h3 p
    have hp4 := h4 p
    simp only [Pi.neg_apply, Pi.zero_apply] at hp3 hp4 ⊢
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t => by simp only [Pi.neg_apply, Pi.zero_apply]; linarith [h1 t],
      fun i => by simp only [Pi.neg_apply]; linarith [h2 i],
      fun p => by rw [h3],
      fun p => by rw [h3]; simp⟩

private theorem lpRObj_eq_dotProduct (A : VASS d Q) (ρ : A.transitions → ℚ) :
    lpRObj A ρ = (fun _ : A.transitions => (1 : ℚ)) ⬝ᵥ ρ := by
  simp [lpRObj, dotProduct]

/-- LP `(R)` is bounded iff its dual LP `(R_dual)` is feasible. -/
theorem lpRBounded_iff_exists_lpRDualFeasible [DecidableEq Q] (A : VASS d Q) :
    lpRBounded A ↔ ∃ yU yF, lpRDualFeasible A yU yF := by
  have hset : {ρ | lpRFeasible A ρ} = {ρ | lpRMatrix A *ᵥ ρ ≤ lpRRhs A} := by
    ext ρ; exact (lpRMatrix_mulVec_le_iff A ρ).symm
  have hP : ∃ ρ, lpRMatrix A *ᵥ ρ ≤ lpRRhs A :=
    ⟨0, (lpRMatrix_mulVec_le_iff A 0).mpr (lpRFeasible_zero A)⟩
  have hobj : lpRObj A = ((fun _ : A.transitions => (1 : ℚ)) ⬝ᵥ ·) :=
    funext (lpRObj_eq_dotProduct A)
  rw [lpRBounded, hset, hobj, Matrix.bddAbove_image_dotProduct_iff _ _ _ hP]
  constructor
  · rintro ⟨y, hy, hyM⟩
    let y₀ : A.transitions → ℚ := fun t => y (.inl t)
    let yU : Fin d → ℚ := fun i => y (.inr (.inl i))
    let yF₁ : A.states → ℚ := fun p => y (.inr (.inr (.inl p)))
    let yF₂ : A.states → ℚ := fun p => y (.inr (.inr (.inr p)))
    refine ⟨yU, yF₁ - yF₂, fun i => hy (.inr (.inl i)), fun t => ?_⟩
    have ht := congrFun hyM t
    simp only [lpRMatrix, vecMul_fromRows, vecMul_neg, vecMul_one, Pi.add_apply, Pi.neg_apply,
      Function.comp_apply] at ht
    have hy0 : 0 ≤ y₀ t := hy (.inl t)
    have hsub : ((yF₁ - yF₂) ᵥ* A.incidenceMatrixQ) t =
        (yF₁ ᵥ* A.incidenceMatrixQ) t - (yF₂ ᵥ* A.incidenceMatrixQ) t := by
      rw [sub_vecMul, Pi.sub_apply]
    rw [hsub]
    change (yU ᵥ* A.updateMatrixQ) t -
      ((yF₁ ᵥ* A.incidenceMatrixQ) t - (yF₂ ᵥ* A.incidenceMatrixQ) t) ≤ -1
    have ht' : -y₀ t + (-(yU ᵥ* A.updateMatrixQ) t +
        ((yF₁ ᵥ* A.incidenceMatrixQ) t + -(yF₂ ᵥ* A.incidenceMatrixQ) t)) = 1 := ht
    linarith
  · rintro ⟨yU, yF, hyU, hle⟩
    let y₀ : A.transitions → ℚ :=
      fun t => -1 - ((yU ᵥ* A.updateMatrixQ) t - (yF ᵥ* A.incidenceMatrixQ) t)
    let yF₁ : A.states → ℚ := fun p => max (yF p) 0
    let yF₂ : A.states → ℚ := fun p => max (-yF p) 0
    let y : A.transitions ⊕ Fin d ⊕ A.states ⊕ A.states → ℚ :=
      Sum.elim y₀ (Sum.elim yU (Sum.elim yF₁ yF₂))
    refine ⟨y, ?_, ?_⟩
    · rintro (t | i | p | p)
      · change 0 ≤ y₀ t; dsimp [y₀]; linarith [hle t]
      · exact hyU i
      · exact le_max_right _ _
      · exact le_max_right _ _
    · funext t
      have hFdiff : yF₁ - yF₂ = yF := by
        funext p
        dsimp [yF₁, yF₂]
        rcases le_total 0 (yF p) with hp | hp
        · rw [max_eq_left hp, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hp, max_eq_left (by linarith)]; ring
      have hFvec : (yF₁ ᵥ* A.incidenceMatrixQ) t - (yF₂ ᵥ* A.incidenceMatrixQ) t =
          (yF ᵥ* A.incidenceMatrixQ) t := by
        rw [← Pi.sub_apply, ← sub_vecMul, hFdiff]
      simp only [y, lpRMatrix, vecMul_fromRows, vecMul_neg, vecMul_one, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Pi.add_apply, Pi.neg_apply]
      dsimp [y₀]
      linarith

/-- Dual LP `(R_dual)` is feasible iff `A` admits a ranking function (`main.tex:927-939`). -/
theorem exists_lpRDualFeasible_iff_exists_rf [DecidableEq Q] (A : VASS d Q) :
    (∃ yU yF, lpRDualFeasible A yU yF) ↔ ∃ f : LinearMapVASS d Q, f.IsRF A := by
  constructor
  · rintro ⟨yU, yF, hyU, hle⟩
    refine ⟨⟨yU, fun q => if hq : q ∈ A.states then yF ⟨q, hq⟩ else 0⟩, hyU, fun t ht => ?_⟩
    have hdelta := LinearMapVASS.delta_eq_matrix A
      ⟨yU, fun q => if hq : q ∈ A.states then yF ⟨q, hq⟩ else 0⟩ ⟨t, ht⟩
    have hw : (fun p : A.states => if hq : p.1 ∈ A.states then yF ⟨p.1, hq⟩ else 0) = yF := by
      funext p
      simp [p.2]
    rw [LinearMapVASS.isRanked_iff, hdelta, hw]
    exact hle ⟨t, ht⟩
  · rintro ⟨f, hfn, hfr⟩
    refine ⟨f.normal, fun p => f.weight p.1, hfn, fun t => ?_⟩
    unfold VASS.updateMatrixQ VASS.incidenceMatrixQ
    rw [← f.delta_eq_matrix A t]
    exact hfr t.1 t.2

/-- LP `(R)` is bounded iff `A` admits a ranking function. -/
theorem lpRBounded_iff_exists_rf [DecidableEq Q] (A : VASS d Q) :
    lpRBounded A ↔ ∃ f : LinearMapVASS d Q, f.IsRF A :=
  (lpRBounded_iff_exists_lpRDualFeasible A).trans (exists_lpRDualFeasible_iff_exists_rf A)

/-- LP `(R)` is bounded iff it attains a rational optimum `c`. -/
theorem lpRBounded_iff_exists_lpROptimal [DecidableEq Q] (A : VASS d Q) :
    lpRBounded A ↔ ∃ c : ℚ, lpROptimal A c := by
  constructor
  · intro hbdd
    have hset : {ρ | lpRFeasible A ρ} = {ρ | lpRMatrix A *ᵥ ρ ≤ lpRRhs A} := by
      ext ρ; exact (lpRMatrix_mulVec_le_iff A ρ).symm
    have hP : ∃ ρ, lpRMatrix A *ᵥ ρ ≤ lpRRhs A :=
      ⟨0, (lpRMatrix_mulVec_le_iff A 0).mpr (lpRFeasible_zero A)⟩
    have hobj : lpRObj A = ((fun _ : A.transitions => (1 : ℚ)) ⬝ᵥ ·) :=
      funext (lpRObj_eq_dotProduct A)
    have hbdd' : BddAbove (((fun _ : A.transitions => (1 : ℚ)) ⬝ᵥ ·) ''
        {ρ | lpRMatrix A *ᵥ ρ ≤ lpRRhs A}) := by
      rwa [← hset, ← hobj]
    obtain ⟨ρ, _, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove (lpRMatrix A) (lpRRhs A)
      (fun _ => 1) hP hbdd'
    refine ⟨lpRObj A ρ, ?_⟩
    rw [lpROptimal, hset, hobj]
    exact hmax
  · rintro ⟨c, hc⟩
    exact hc.bddAbove

/-- If LP `(R)` is unbounded, there is a nonnegative rational circulation `ρ` with
`U ρ ≥ 0`, `F ρ = 0`, and `1^T ρ > 0` (`main.tex:741-743`). -/
theorem exists_nonneg_ray_of_not_lpRBounded [DecidableEq Q] {A : VASS d Q}
    (hunb : ¬ lpRBounded A) :
    ∃ ρ : A.transitions → ℚ,
      (∀ t, 0 ≤ ρ t) ∧
      (∀ i, 0 ≤ (A.updateMatrixQ *ᵥ ρ) i) ∧
      A.incidenceMatrixQ *ᵥ ρ = 0 ∧
      0 < lpRObj A ρ := by
  have hnoDual : ¬ ∃ yU yF, lpRDualFeasible A yU yF := fun h =>
    hunb ((lpRBounded_iff_exists_lpRDualFeasible A).mpr h)
  let D : Matrix (A.transitions ⊕ Fin d) (Fin d ⊕ A.states) ℚ :=
    Matrix.fromRows
      (Matrix.fromCols A.updateMatrixQᵀ (-A.incidenceMatrixQᵀ))
      (Matrix.fromCols (-1) 0)
  let rhs : A.transitions ⊕ Fin d → ℚ := Sum.elim (fun _ => -1) 0
  have hnoD : ¬ ∃ x, D *ᵥ x ≤ rhs := by
    rintro ⟨x, hx⟩
    apply hnoDual
    refine ⟨fun i => x (.inl i), fun p => x (.inr p), fun i => ?_, fun t => ?_⟩
    · have hi := hx (.inr i)
      simp only [D, rhs, fromRows_mulVec, fromCols_mulVec, neg_mulVec, one_mulVec, zero_mulVec,
        Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, add_zero, neg_nonpos] at hi
      exact hi
    · have ht := hx (.inl t)
      simp only [D, rhs, fromRows_mulVec, fromCols_mulVec, neg_mulVec, Sum.elim_inl,
        Pi.add_apply, Pi.neg_apply] at ht
      rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose] at ht
      change (x ∘ Sum.inl ᵥ* A.updateMatrixQ) t - (x ∘ Sum.inr ᵥ* A.incidenceMatrixQ) t ≤ -1
      linarith
  obtain ⟨z, hz, hzD, hzb⟩ := (Matrix.not_exists_mulVec_le_iff D rhs).mp hnoD
  let ρ : A.transitions → ℚ := fun t => z (.inl t)
  let s : Fin d → ℚ := fun i => z (.inr i)
  refine ⟨ρ, fun t => hz (.inl t), fun i => ?_, ?_, ?_⟩
  · have hi := congrFun hzD (.inl i)
    simp only [D, vecMul_fromRows, vecMul_fromCols, vecMul_neg, vecMul_one, Sum.elim_inl,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
    rw [Matrix.vecMul_transpose] at hi
    have hs : 0 ≤ s i := hz (.inr i)
    change 0 ≤ (A.updateMatrixQ *ᵥ ρ) i
    change (A.updateMatrixQ *ᵥ ρ) i + -s i = 0 at hi
    linarith
  · funext p
    have hp := congrFun hzD (.inr p)
    simp only [D, vecMul_fromRows, vecMul_fromCols, vecMul_neg, vecMul_zero, Sum.elim_inr,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply, add_zero] at hp
    rw [Matrix.vecMul_transpose] at hp
    change (A.incidenceMatrixQ *ᵥ ρ) p = 0
    change -(A.incidenceMatrixQ *ᵥ ρ) p = 0 at hp
    linarith
  · have hdot : z ⬝ᵥ rhs = -lpRObj A ρ := by
      simp only [dotProduct, rhs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, lpRObj, ρ, mul_neg, mul_one,
        Finset.sum_neg_distrib]
    linarith

/-! ### Lemma `lem-no-halfspace` (`main.tex:772-779`) -/

/-- **Lemma `lem-no-halfspace`** (`main.tex:772-779`):
If a finite set `X ⊆ ℤ^d` is not contained in any open half-space `ℋ_n` with strictly positive
normal `n > 0`, then there exist `k ≥ 1`, vectors `v₁, …, v_k ∈ X`, and positive integers
`b₁, …, b_k ≥ 1` such that `∑ b_j v_j ≥ 0`. -/
theorem no_halfspace_exists_pos_comb {d : ℕ} (X : Finset (Fin d → ℤ))
    (hno : ¬ ∃ n : Fin d → ℝ, (∀ i, 0 < n i) ∧
      ∀ v ∈ X, (fun i => (v i : ℝ)) ∈ openHalfSpace n) :
    ∃ (k : ℕ) (vs : Fin k → Fin d → ℤ) (b : Fin k → ℕ),
      1 ≤ k ∧ (∀ j, vs j ∈ X) ∧ (∀ j, 1 ≤ b j) ∧
      ∀ i : Fin d, 0 ≤ ∑ j : Fin k, (b j : ℤ) * vs j i := by
  classical
  let M : Matrix (Fin d ⊕ X) (Fin d) ℚ :=
    Matrix.fromRows (-1) (Matrix.of fun v i => (v.1 i : ℚ))
  let rhs : Fin d ⊕ X → ℚ := fun _ => -1
  have hnoQ : ¬ ∃ n : Fin d → ℚ, M *ᵥ n ≤ rhs := by
    rintro ⟨n, hn⟩
    apply hno
    refine ⟨fun i => (n i : ℝ), fun i => ?_, fun v hv => ?_⟩
    · have hi := hn (.inl i)
      simp only [M, rhs, fromRows_mulVec, neg_mulVec, one_mulVec, Sum.elim_inl, Pi.neg_apply] at hi
      have h1 : (1 : ℚ) ≤ n i := by linarith
      have h1R : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast h1
      linarith
    · have hv' := hn (.inr ⟨v, hv⟩)
      rw [fromRows_mulVec] at hv'
      simp only [rhs, Sum.elim_inr, mulVec, dotProduct, Matrix.of_apply] at hv'
      change ∑ i : Fin d, (v i : ℝ) * (n i : ℝ) < 0
      have hvR : ∑ i : Fin d, (v i : ℝ) * (n i : ℝ) ≤ (-1 : ℝ) := by
        have hcast : ((∑ i : Fin d, (v i : ℚ) * n i : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) := by
          exact_mod_cast hv'
        simpa [Rat.cast_sum] using hcast
      linarith
  obtain ⟨z, hz, hzM, hzb⟩ := (Matrix.not_exists_mulVec_le_iff M rhs).mp hnoQ
  let s : Fin d → ℚ := fun i => z (.inl i)
  let w : X → ℚ := fun v => z (.inr v)
  have hsEq : ∀ i : Fin d, ∑ v : X, w v * (v.1 i : ℚ) = s i := by
    intro i
    have hM := hzM
    rw [vecMul_fromRows] at hM
    have hi := congrFun hM i
    simp only [vecMul_neg, vecMul_one, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, vecMul,
      dotProduct, Matrix.of_apply] at hi
    change -s i + ∑ v : X, w v * (v.1 i : ℚ) = 0 at hi
    linarith
  have hwPos : ∃ v₀ : X, 0 < w v₀ := by
    by_contra hall
    push Not at hall
    have hw0 : ∀ v : X, w v = 0 := fun v => le_antisymm (hall v) (hz (.inr v))
    have hs0 : ∀ i : Fin d, s i = 0 := fun i => by
      rw [← hsEq i]
      exact Finset.sum_eq_zero fun v _ => by simp [hw0 v]
    have hdot0 : z ⬝ᵥ rhs = 0 := by
      simp only [dotProduct, rhs, Fintype.sum_sum_type]
      have h1 : ∑ i : Fin d, s i * (-1) = 0 := Finset.sum_eq_zero fun i _ => by simp [hs0 i]
      have h2 : ∑ v : X, w v * (-1) = 0 := Finset.sum_eq_zero fun v _ => by simp [hw0 v]
      change (∑ i : Fin d, s i * (-1)) + (∑ v : X, w v * (-1)) = 0
      rw [h1, h2, add_zero]
    linarith
  obtain ⟨m, μ, hm, hμ⟩ := exists_nat_scale_of_rat w (fun v => hz (.inr v))
  obtain ⟨v₀, hv₀⟩ := hwPos
  have hμ₀ : 1 ≤ μ v₀ := by
    have hpos : (0 : ℚ) < (μ v₀ : ℚ) := by
      rw [hμ v₀]
      exact mul_pos (Nat.cast_pos.mpr hm) hv₀
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  let S : Finset X := Finset.univ.filter fun v => 1 ≤ μ v
  have hSnonempty : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ₀⟩⟩
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨S.card, fun j => (e.symm j).1.1, fun j => μ (e.symm j).1,
    Finset.card_pos.mpr hSnonempty, fun j => (e.symm j).1.2,
    fun j => (Finset.mem_filter.mp (e.symm j).2).2, fun i => ?_⟩
  have hsumQ : (0 : ℚ) ≤ ∑ j : Fin S.card, (μ (e.symm j).1 : ℚ) * ((e.symm j).1.1 i : ℚ) := by
    have hreindex :
        ∑ j : Fin S.card, (μ (e.symm j).1 : ℚ) * ((e.symm j).1.1 i : ℚ) =
        ∑ v : S, (μ v.1 : ℚ) * (v.1.1 i : ℚ) :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hreindex, Finset.sum_coe_sort S (fun v => (μ v : ℚ) * (v.1 i : ℚ))]
    have hfull :
        ∑ v ∈ S, (μ v : ℚ) * (v.1 i : ℚ) = ∑ v : X, (μ v : ℚ) * (v.1 i : ℚ) := by
      refine Finset.sum_subset (Finset.subset_univ S) fun v _ hvS => ?_
      have h0 : μ v = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvS
        omega
      simp [h0]
    rw [hfull]
    have hscale : ∑ v : X, (μ v : ℚ) * (v.1 i : ℚ) = (m : ℚ) * s i := by
      rw [← hsEq i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hμ v, mul_assoc]
    rw [hscale]
    exact mul_nonneg (Nat.cast_nonneg m) (hz (.inl i))
  have hcast : ((∑ j : Fin S.card, ((μ (e.symm j).1 : ℤ) * (e.symm j).1.1 i) : ℤ) : ℚ) =
      ∑ j : Fin S.card, (μ (e.symm j).1 : ℚ) * ((e.symm j).1.1 i : ℚ) := by
    push_cast; rfl
  rw [← hcast] at hsumQ
  exact_mod_cast hsumQ

/-! ### Theorem `thm:precise-complexity` (A) (`main.tex:660-668`) -/

private theorem multiCycleLength_nsmul {A : VASS d Q} (s : ℕ) (M : MultiCycle A) :
    multiCycleLength (s • M) = s * multiCycleLength M := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [succ_nsmul, multiCycleLength_add, ih]
    ring

private theorem multiCycleEffect_nsmul {A : VASS d Q} (s : ℕ) (M : MultiCycle A) (i : Fin d) :
    multiCycleEffect (s • M) i = (s : ℤ) * multiCycleEffect M i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [succ_nsmul, multiCycleEffect_add, Pi.add_apply, ih]
    push_cast
    ring

/-- The optimal value of rational LP `(R)` on a strongly connected VASS is strictly positive. -/
theorem lpROptimal_pos [DecidableEq Q] {A : VASS d Q} (hSC : A.StronglyConnected)
    {c : ℚ} (hopt : lpROptimal A c) : 0 < c := by
  obtain ⟨p, hp⟩ := A.states_nonempty
  obtain ⟨C, hCs, hCe, hClen⟩ := hSC p hp p hp
  have hCcyc : C.IsCycle := ⟨hClen, hCe.trans hCs.symm⟩
  let D : ℚ := (C.length * A.maxUpdate + 1 : ℕ)
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr (Nat.succ_pos _)
  let ρ : A.transitions → ℚ := fun t => (C.countTrans t : ℚ) / D
  have hfeas : lpRFeasible A ρ := by
    refine ⟨fun t => div_nonneg (Nat.cast_nonneg _) hDpos.le, fun i => ?_, ?_⟩
    · have hmul : (A.updateMatrixQ *ᵥ ρ) i = (C.effect i : ℚ) / D := by
        have hZ := congrFun C.mulVec_updateMatrix_countTrans i
        have hQ : (A.updateMatrixQ *ᵥ fun t => (C.countTrans t : ℚ)) i = (C.effect i : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) hZ
          simpa [updateMatrixQ, Matrix.mulVec, dotProduct] using this
        have hsc : ρ = D⁻¹ • (fun t => (C.countTrans t : ℚ)) := by
          funext t; simp [ρ, div_eq_inv_mul]
        rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hQ, inv_mul_eq_div]
      rw [hmul, le_div_iff₀ hDpos]
      have heff := C.neg_length_mul_maxUpdate_le_effect i
      have heffQ : -((C.length : ℚ) * (A.maxUpdate : ℚ)) ≤ (C.effect i : ℚ) := by
        exact_mod_cast heff
      dsimp [D]
      push_cast
      linarith
    · have hZ := C.mulVec_incidenceMatrix_countTrans_of_isCycle hCcyc
      have hQ : A.incidenceMatrixQ *ᵥ (fun t => (C.countTrans t : ℚ)) = 0 := by
        funext q
        have := congrArg (Int.cast : ℤ → ℚ) (congrFun hZ q)
        simpa [incidenceMatrixQ, Matrix.mulVec, dotProduct] using this
      have hsc : ρ = D⁻¹ • (fun t => (C.countTrans t : ℚ)) := by
        funext t; simp [ρ, div_eq_inv_mul]
      rw [hsc, Matrix.mulVec_smul, hQ, smul_zero]
  have hobjPos : 0 < lpRObj A ρ := by
    have hsum : lpRObj A ρ = (C.length : ℚ) / D := by
      simp only [lpRObj, ρ, div_eq_mul_inv, ← Finset.sum_mul]
      congr 1
      exact_mod_cast C.sum_countTrans
    rw [hsum]
    exact div_pos (Nat.cast_pos.mpr hClen) hDpos
  exact lt_of_lt_of_le hobjPos (hopt.2 ⟨ρ, hfeas, rfl⟩)

/-- **Theorem `thm:precise-complexity` (A)** (`main.tex:660-668`):
If rational LP `(R)` on a strongly connected VASS `A` has optimal value `c ∈ ℚ`, then `c > 0`,
`A` is terminating, `termComplexity(n) / n → c` as `n → ∞`, and `termComplexity ∈ Θ(n)`. -/
theorem precise_complexity_bounded [DecidableEq Q] [NeZero d] {A : VASS d Q}
    (hSC : A.StronglyConnected) {c : ℚ} (hopt : lpROptimal A c) :
    0 < c ∧ A.IsTerminating ∧
      Tendsto (fun n : ℕ => ((A.termComplexity n).toNat : ℝ) / (n : ℝ))
        atTop (nhds (c : ℝ)) ∧
      IsTheta A.termComplexity id := by
  have hcPos : 0 < c := lpROptimal_pos hSC hopt
  have hcPosR : (0 : ℝ) < (c : ℝ) := Rat.cast_pos.mpr hcPos
  -- Upper bound for every valid computation
  let K : ℕ := A.states.card * A.maxUpdate
  let Cup : ℝ := (c : ℝ) * ((K + 1 : ℕ) : ℝ) + (A.states.card : ℝ)
  have hPathUpper : ∀ (n : ℕ) (v : Fin d → ℕ), vecSize v = n →
      ∀ (π : VPath A), A.IsValidComp v π →
        (π.length : ℝ) ≤ (c : ℝ) * (n : ℝ) + Cup := by
    intro n v hv π hvalid
    obtain ⟨M, π', _, _, _, hπ'len, hlenEq, heffEq, _⟩ := exists_decomp_path π
    let D : ℕ := n + K + 1
    have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    let ρ : A.transitions → ℚ := fun t => (multiCycleCountTrans M t : ℚ) / (D : ℚ)
    have hfeas : lpRFeasible A ρ := by
      refine ⟨fun t => div_nonneg (Nat.cast_nonneg _) hDpos.le, fun i => ?_, ?_⟩
      · have hmul : (A.updateMatrixQ *ᵥ ρ) i = (multiCycleEffect M i : ℚ) / (D : ℚ) := by
          have hZ := congrFun (mulVec_updateMatrix_multiCycle M) i
          have hQ : (A.updateMatrixQ *ᵥ fun t => (multiCycleCountTrans M t : ℚ)) i =
              (multiCycleEffect M i : ℚ) := by
            have := congrArg (Int.cast : ℤ → ℚ) hZ
            simpa [updateMatrixQ, Matrix.mulVec, dotProduct] using this
          have hsc : ρ = (D : ℚ)⁻¹ • (fun t => (multiCycleCountTrans M t : ℚ)) := by
            funext t; simp [ρ, div_eq_inv_mul]
          rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hQ, inv_mul_eq_div]
        rw [hmul, le_div_iff₀ hDpos]
        have hcomp : 0 ≤ (v i : ℤ) + π.effect i := by
          have hk := hvalid π.length le_rfl i
          have htk : (π.take π.length).effect = π.effect := by
            rw [VPath.take_length_self]
          rwa [htk] at hk
        have hvi : (v i : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (hv ▸ le_vecSize v i)
        have hπ'eff : π'.effect i ≤ (K : ℤ) := by
          have h1 := π'.effect_le_length_mul_maxUpdate i
          have h2 : (π'.length : ℤ) * (A.maxUpdate : ℤ) ≤ (K : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hπ'len.le
          exact h1.trans h2
        have hMeff : -((n : ℤ) + (K : ℤ)) ≤ multiCycleEffect M i := by
          have he := congrFun heffEq i
          simp only [Pi.add_apply] at he
          linarith
        have hMeffQ : -((n : ℚ) + (K : ℚ)) ≤ (multiCycleEffect M i : ℚ) := by
          exact_mod_cast hMeff
        dsimp [D]
        push_cast
        linarith
      · have hZ := mulVec_incidenceMatrix_multiCycle M
        have hQ : A.incidenceMatrixQ *ᵥ (fun t => (multiCycleCountTrans M t : ℚ)) = 0 := by
          funext q
          have := congrArg (Int.cast : ℤ → ℚ) (congrFun hZ q)
          simpa [incidenceMatrixQ, Matrix.mulVec, dotProduct] using this
        have hsc : ρ = (D : ℚ)⁻¹ • (fun t => (multiCycleCountTrans M t : ℚ)) := by
          funext t; simp [ρ, div_eq_inv_mul]
        rw [hsc, Matrix.mulVec_smul, hQ, smul_zero]
    have hobjLe : lpRObj A ρ ≤ c := hopt.2 ⟨ρ, hfeas, rfl⟩
    have hMlenQ : (multiCycleLength M : ℚ) ≤ c * (D : ℚ) := by
      have hsum : lpRObj A ρ = (multiCycleLength M : ℚ) / (D : ℚ) := by
        simp only [lpRObj, ρ, div_eq_mul_inv, ← Finset.sum_mul]
        congr 1
        exact_mod_cast sum_multiCycleCountTrans M
      rw [hsum, div_le_iff₀ hDpos] at hobjLe
      exact hobjLe
    have hMlenR : (multiCycleLength M : ℝ) ≤ (c : ℝ) * (D : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hMlenQ
      simpa using this
    have hπ'R : (π'.length : ℝ) ≤ (A.states.card : ℝ) := by exact_mod_cast hπ'len.le
    have hlenR : (π.length : ℝ) = (multiCycleLength M : ℝ) + (π'.length : ℝ) := by
      exact_mod_cast hlenEq
    dsimp [Cup, D] at hMlenR ⊢
    push_cast at hMlenR ⊢
    linarith
  have hTermFin : ∀ n : ℕ, ∃ k : ℕ, A.termComplexity n = k ∧ (k : ℝ) ≤ (c : ℝ) * (n : ℝ) + Cup := by
    intro n
    let B : ℕ := Nat.ceil ((c : ℝ) * (n : ℝ) + Cup)
    have hleB : A.termComplexity n ≤ (B : ℕ∞) := by
      rw [VASS.termComplexity_le_iff]
      intro p _ v hv π _ hvalid
      have hR := hPathUpper n v hv π hvalid
      have hNat : π.length ≤ B := Nat.cast_le.mp (hR.trans (Nat.le_ceil _))
      exact_mod_cast hNat
    have hne : A.termComplexity n ≠ ⊤ := fun htop => by
      rw [htop, top_le_iff] at hleB
      exact ENat.natCast_ne_top B hleB
    refine ⟨(A.termComplexity n).toNat, (ENat.natCast_toNat hne).symm, ?_⟩
    by_contra hgt
    push Not at hgt
    let B₀ : ℕ := Nat.floor ((c : ℝ) * (n : ℝ) + Cup)
    have hB₀lt : B₀ < (A.termComplexity n).toNat := by
      by_contra hle
      push Not at hle
      have h1 : ((A.termComplexity n).toNat : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hle
      have hnn : 0 ≤ (c : ℝ) * (n : ℝ) + Cup := by
        dsimp [Cup]; positivity
      have h2 : (B₀ : ℝ) ≤ (c : ℝ) * (n : ℝ) + Cup := Nat.floor_le hnn
      linarith
    have hleB₀ : A.termComplexity n ≤ (B₀ : ℕ∞) := by
      rw [VASS.termComplexity_le_iff]
      intro p _ v hv π _ hvalid
      have hR := hPathUpper n v hv π hvalid
      have hNat : π.length ≤ B₀ := Nat.le_floor hR
      exact_mod_cast hNat
    rw [← ENat.natCast_toNat hne] at hleB₀
    have hNatLe : (A.termComplexity n).toNat ≤ B₀ := by exact_mod_cast hleB₀
    omega
  have hTerm : A.IsTerminating := fun n => by
    obtain ⟨k, hk, _⟩ := hTermFin n
    rw [hk]
    exact ENat.natCast_ne_top k
  have hUpper : ∀ n : ℕ, ((A.termComplexity n).toNat : ℝ) ≤ (c : ℝ) * (n : ℝ) + Cup := by
    intro n
    obtain ⟨k, hk, hle⟩ := hTermFin n
    have hkEq : (A.termComplexity n).toNat = k := by rw [hk]; rfl
    rw [hkEq]
    exact hle
  -- Lower bound via optimal solution and spanning cycle
  obtain ⟨ρOpt, hρFeas, hρObj⟩ := hopt.1
  obtain ⟨m, μ, hmPos, hμEq⟩ := exists_nat_scale_of_rat ρOpt hρFeas.1
  have hFμ : A.incidenceMatrix *ᵥ (fun t => (μ t : ℤ)) = 0 := by
    funext q
    have hQ : (A.incidenceMatrixQ *ᵥ (fun t => (μ t : ℚ))) q = 0 := by
      have hsc : (fun t => (μ t : ℚ)) = (m : ℚ) • ρOpt := funext hμEq
      rw [hsc, Matrix.mulVec_smul, hρFeas.2.2, smul_zero, Pi.zero_apply]
    have hcast : (((A.incidenceMatrix *ᵥ fun t => (μ t : ℤ)) q : ℤ) : ℚ) = 0 := by
      simpa [incidenceMatrixQ, Matrix.mulVec, dotProduct] using hQ
    exact_mod_cast hcast
  obtain ⟨M, hMcnt, hMeff, hMlen⟩ := exists_multicycle_of_incidence_zero A μ hFμ
  have hMeffGe : ∀ i : Fin d, -(m : ℤ) ≤ multiCycleEffect M i := by
    intro i
    have hQ : (A.updateMatrixQ *ᵥ (fun t => (μ t : ℚ))) i = (multiCycleEffect M i : ℚ) := by
      rw [hMeff]
      simp [updateMatrixQ, Matrix.mulVec, dotProduct]
    have hsc : (fun t => (μ t : ℚ)) = (m : ℚ) • ρOpt := funext hμEq
    rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hQ
    have hge : -(m : ℚ) ≤ (multiCycleEffect M i : ℚ) := by
      rw [← hQ]
      have := mul_le_mul_of_nonneg_left (hρFeas.2.1 i) (Nat.cast_nonneg m)
      linarith
    exact_mod_cast hge
  have hMlenEq : (multiCycleLength M : ℝ) = (c : ℝ) * (m : ℝ) := by
    have hQ : (multiCycleLength M : ℚ) = c * (m : ℚ) := by
      rw [hMlen, ← hρObj, lpRObj]
      push_cast
      simp_rw [hμEq, ← Finset.mul_sum, mul_comm]
    have := congrArg (Rat.cast : ℚ → ℝ) hQ
    simpa using this
  obtain ⟨p, hp⟩ := A.states_nonempty
  obtain ⟨C, hCs, hCcyc, hCspan⟩ := exists_spanning_cycle hSC hp
  let L : ℕ := C.length
  let LM : ℕ := multiCycleLength M
  let lbSeq : ℕ → ℝ := fun n =>
    let s : ℕ := Nat.sqrt n
    let a : ℕ := L * A.maxUpdate + s * m
    let len' : ℕ := L + s * LM
    let B : ℕ := len' * A.maxUpdate
    (((n - B) / a * len' : ℕ) : ℝ) / (n : ℝ)
  have hLower : ∀ n : ℕ, 1 ≤ n → lbSeq n ≤ ((A.termComplexity n).toNat : ℝ) / (n : ℝ) := by
    intro n hn
    dsimp only [lbSeq]
    set s : ℕ := Nat.sqrt n
    set a : ℕ := L * A.maxUpdate + s * m
    set len' : ℕ := L + s * LM
    set B : ℕ := len' * A.maxUpdate
    have hsPos : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hn)
    have haPos : 0 < a := by
      have : 0 < s * m := Nat.mul_pos hsPos hmPos
      omega
    by_cases hBn : B ≤ n
    · obtain ⟨C', hC's, hC'cyc, hC'len, hC'eff, _⟩ :=
        splice_multicycle_into_spanning_cycle hCcyc hCspan (s • M)
      have hC'lenEq : C'.length = len' := by
        rw [hC'len, multiCycleLength_nsmul]
      have hC'effGe : ∀ i : Fin d, -(a : ℤ) ≤ C'.effect i := by
        intro i
        have h1 := congrFun hC'eff i
        simp only [Pi.add_apply, multiCycleEffect_nsmul] at h1
        have hC1 := C.neg_length_mul_maxUpdate_le_effect i
        have hM1 := hMeffGe i
        have hM2 : -((s : ℤ) * (m : ℤ)) ≤ (s : ℤ) * multiCycleEffect M i := by
          have := mul_le_mul_of_nonneg_left hM1 (Int.natCast_nonneg s)
          linarith
        dsimp [a, L]
        linarith
      let r : ℕ := (n - B) / a
      have hrBound : ∀ i : Fin d, C'.length * A.maxUpdate + r * a ≤ n := fun _ => by
        rw [hC'lenEq]
        have hmul : r * a ≤ n - B := Nat.div_mul_le_self (n - B) a
        omega
      have hvalid := isValidComp_repeatCycle hC'cyc hC'effGe hrBound
      have hle : ((C'.repeatCycle hC'cyc r).length : ℕ∞) ≤ A.termComplexity n := by
        have := A.length_le_termComplexity hvalid
        simpa [vecSize_const n] using this
      rw [VPath.repeatCycle_length, hC'lenEq, ← ENat.natCast_toNat (hTerm n)] at hle
      have hNat : r * len' ≤ (A.termComplexity n).toNat := by exact_mod_cast hle
      have hReal : ((r * len' : ℕ) : ℝ) ≤ ((A.termComplexity n).toNat : ℝ) := by
        exact_mod_cast hNat
      exact div_le_div_of_nonneg_right hReal (Nat.cast_nonneg n)
    · have hsub0 : n - B = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hBn)
      rw [hsub0, Nat.zero_div, Nat.zero_mul, Nat.cast_zero, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- Show both bounds converge to `(c : ℝ)`
  have hUpperLim : Tendsto (fun n : ℕ => ((c : ℝ) * (n : ℝ) + Cup) / (n : ℝ))
      atTop (nhds (c : ℝ)) := by
    have hCup : Tendsto (fun n : ℕ => Cup / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd := tendsto_const_nhds (x := (c : ℝ)).add hCup
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hSqrtTop : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(Nat.ceil (max b 0)) ^ 2, fun n hn => ?_⟩
    have h1 : Nat.ceil (max b 0) ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    calc b ≤ max b 0 := le_max_left _ _
      _ ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
      _ ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h1
  have hSqrtDiv : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) ?_ (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hSqrtTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsPos : (0 : ℝ) < (Nat.sqrt n : ℝ) :=
      Nat.cast_pos.mpr (Nat.le_sqrt.mpr (by simpa using hn))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ hnPos hsPos, one_mul]
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    exact_mod_cast hsq
  have hInvN : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hInvS : Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.sqrt n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hSqrtTop
  let lbReal : ℕ → ℝ := fun n =>
    (1 - ((L * A.maxUpdate : ℝ) * (1 / (n : ℝ)) +
        (LM * A.maxUpdate : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ)))) *
      (((L : ℝ) * (1 / (Nat.sqrt n : ℝ)) + (LM : ℝ)) /
        ((L * A.maxUpdate : ℝ) * (1 / (Nat.sqrt n : ℝ)) + (m : ℝ))) -
    ((L : ℝ) * (1 / (n : ℝ)) + (LM : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ)))
  have hLbRealLim : Tendsto lbReal atTop (nhds (c : ℝ)) := by
    have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
    have h1 : Tendsto (fun n : ℕ => 1 - ((L * A.maxUpdate : ℝ) * (1 / (n : ℝ)) +
        (LM * A.maxUpdate : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ)))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul hInvN).add (tendsto_const_nhds.mul hSqrtDiv))
    have h2 : Tendsto (fun n : ℕ =>
        ((L : ℝ) * (1 / (Nat.sqrt n : ℝ)) + (LM : ℝ)) /
        ((L * A.maxUpdate : ℝ) * (1 / (Nat.sqrt n : ℝ)) + (m : ℝ)))
        atTop (nhds ((LM : ℝ) / (m : ℝ))) := by
      have hnum : Tendsto (fun n : ℕ => (L : ℝ) * (1 / (Nat.sqrt n : ℝ)) + (LM : ℝ))
          atTop (nhds (LM : ℝ)) := by
        simpa using (tendsto_const_nhds.mul hInvS).add tendsto_const_nhds
      have hden : Tendsto (fun n : ℕ => (L * A.maxUpdate : ℝ) * (1 / (Nat.sqrt n : ℝ)) + (m : ℝ))
          atTop (nhds (m : ℝ)) := by
        simpa using (tendsto_const_nhds.mul hInvS).add tendsto_const_nhds
      exact hnum.div hden hmPosR.ne'
    have h3 : Tendsto (fun n : ℕ =>
        (L : ℝ) * (1 / (n : ℝ)) + (LM : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInvN).add (tendsto_const_nhds.mul hSqrtDiv)
    have hval : (1 : ℝ) * ((LM : ℝ) / (m : ℝ)) - 0 = (c : ℝ) := by
      rw [one_mul, sub_zero, hMlenEq, mul_div_cancel_right₀ _ hmPosR.ne']
    rw [← hval]
    exact (h1.mul h2).sub h3
  have hLbRealLe : ∀ᶠ n : ℕ in atTop, lbReal n ≤ lbSeq n := by
    have hBdiv : Tendsto (fun n : ℕ =>
        (L * A.maxUpdate : ℝ) * (1 / (n : ℝ)) +
        (LM * A.maxUpdate : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInvN).add (tendsto_const_nhds.mul hSqrtDiv)
    have hEvHalf : ∀ᶠ n : ℕ in atTop,
        (L * A.maxUpdate : ℝ) * (1 / (n : ℝ)) +
        (LM * A.maxUpdate : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ)) < 1 :=
      hBdiv.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 1, hEvHalf] with n hn hlt1
    set s : ℕ := Nat.sqrt n
    set a : ℕ := L * A.maxUpdate + s * m
    set len' : ℕ := L + s * LM
    set B : ℕ := len' * A.maxUpdate
    have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.le_sqrt.mpr (by simpa using hn))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have haPosN : 0 < a := by
      have : 0 < s * m := Nat.mul_pos (Nat.le_sqrt.mpr (by simpa using hn)) hmPos
      omega
    have haPosR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr haPosN
    have hBfrac : (B : ℝ) / (n : ℝ) =
        (L * A.maxUpdate : ℝ) * (1 / (n : ℝ)) +
        (LM * A.maxUpdate : ℝ) * ((s : ℝ) / (n : ℝ)) := by
      dsimp [B, len']; push_cast; field_simp [hnPos.ne']
    have hBlt : (B : ℝ) < (n : ℝ) := by
      rw [← div_lt_one hnPos, hBfrac]
      exact hlt1
    have hBle : B ≤ n := Nat.cast_le.mp hBlt.le
    have hdivStep : ((n - B : ℕ) : ℝ) / (a : ℝ) - 1 ≤ (((n - B) / a : ℕ) : ℝ) := by
      have hlt : n - B < ((n - B) / a + 1) * a := by
        have := Nat.div_add_mod (n - B) a
        have := Nat.mod_lt (n - B) haPosN
        nlinarith
      have hltR : ((n - B : ℕ) : ℝ) < ((((n - B) / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
        exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ haPosR]
      exact hltR.le
    have hsubCast : ((n - B : ℕ) : ℝ) = (n : ℝ) - (B : ℝ) := Nat.cast_sub hBle
    have hratio : ((len' : ℝ) / (a : ℝ)) =
        ((L : ℝ) * (1 / (s : ℝ)) + (LM : ℝ)) /
        ((L * A.maxUpdate : ℝ) * (1 / (s : ℝ)) + (m : ℝ)) := by
      dsimp [len', a]; push_cast; field_simp [hsPos.ne']
    have hlbEq : lbReal n = (((n : ℝ) - (B : ℝ)) / (a : ℝ) - 1) * (len' : ℝ) / (n : ℝ) := by
      have hsEq : (Nat.sqrt n : ℝ) = (s : ℝ) := rfl
      have h1 : (L : ℝ) * (1 / (n : ℝ)) + (LM : ℝ) * ((s : ℝ) / (n : ℝ)) =
          (len' : ℝ) / (n : ℝ) := by
        dsimp [len']; push_cast; field_simp [hnPos.ne']
      dsimp only [lbReal]
      rw [hsEq, ← hBfrac, ← hratio, h1]
      field_simp [hnPos.ne', haPosR.ne']
    rw [hlbEq]
    change (((n : ℝ) - (B : ℝ)) / (a : ℝ) - 1) * (len' : ℝ) / (n : ℝ) ≤
      ((((n - B) / a * len' : ℕ) : ℝ)) / (n : ℝ)
    rw [← hsubCast]
    conv_rhs => rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdivStep (Nat.cast_nonneg len')) hnPos.le
  have hTendsto : Tendsto (fun n : ℕ => ((A.termComplexity n).toNat : ℝ) / (n : ℝ))
      atTop (nhds (c : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLbRealLim hUpperLim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hLbRealLe] with n hn hle
      exact hle.trans (hLower n hn)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_div_of_nonneg_right (hUpper n) (Nat.cast_nonneg n)
  have hTheta : IsTheta A.termComplexity id := by
    constructor
    · refine ⟨(c : ℝ) + Cup + 1, by dsimp [Cup]; positivity, 1, fun n hn => ?_⟩
      obtain ⟨k, hk, hle⟩ := hTermFin n
      refine ⟨k, hk, ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hCupNN : 0 ≤ Cup := by dsimp [Cup]; positivity
      simp only [id]
      nlinarith
    · have hEv : ∀ᶠ n : ℕ in atTop, (c : ℝ) / 2 < ((A.termComplexity n).toNat : ℝ) / (n : ℝ) :=
        hTendsto.eventually (lt_mem_nhds (half_lt_self hcPosR))
      rw [Filter.eventually_atTop] at hEv
      obtain ⟨N, hN⟩ := hEv
      refine ⟨(c : ℝ) / 2, half_pos hcPosR, max N 1, fun n hn k hk => ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlt := hN n hnN
      have hkEq : (A.termComplexity n).toNat = k := by rw [hk]; rfl
      rw [hkEq] at hlt
      simp only [id]
      exact (lt_div_iff₀ hnPos).mp hlt |>.le
  exact ⟨hcPos, hTerm, hTendsto, hTheta⟩

/-! ### Theorem `thm:precise-complexity` (B) (`main.tex:669-671`) -/

/-- If `Inc(A)` is not contained in any open half-space `ℋ_n` with `n > 0`, then a strongly
connected VASS `A` has at least quadratic termination complexity (`main.tex:756-832`). -/
theorem quadratic_lower_bound_of_no_halfspace [NeZero d] {A : VASS d Q}
    (hSC : A.StronglyConnected)
    (hno : ¬ ∃ n : Fin d → ℝ, (∀ i, 0 < n i) ∧ A.incRealSet ⊆ openHalfSpace n) :
    IsOmega A.termComplexity (fun n => n ^ 2) := by
  classical
  have hnoFin : ¬ ∃ n : Fin d → ℝ, (∀ i, 0 < n i) ∧
      ∀ v ∈ A.incFinset, (fun i => (v i : ℝ)) ∈ openHalfSpace n := by
    rintro ⟨n, hn, hsub⟩
    apply hno
    refine ⟨n, hn, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hsub v (A.mem_incFinset.mpr hv)
  obtain ⟨k, vs, b, hk1, hvsMem, hb1, hsumNN⟩ := no_halfspace_exists_pos_comb A.incFinset hnoFin
  have hexCyc : ∀ j : Fin k, ∃ γ : SimpleCycle A, γ.1.effect = vs j := fun j => by
    obtain ⟨π, hsimp, heff⟩ := A.mem_incFinset.mp (hvsMem j)
    exact ⟨⟨π, hsimp⟩, heff⟩
  choose γ hγeff using hexCyc
  let M₀ : MultiCycle A := ∑ j : Fin k, b j • ({γ j} : MultiCycle A)
  have hM₀Len : 1 ≤ multiCycleLength M₀ := by
    have hj0 : (⟨0, hk1⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    have hsplit : M₀ = b ⟨0, hk1⟩ • ({γ ⟨0, hk1⟩} : MultiCycle A) +
        ∑ j ∈ Finset.univ.erase ⟨0, hk1⟩, b j • ({γ j} : MultiCycle A) :=
      (Finset.add_sum_erase _ _ hj0).symm
    rw [hsplit, multiCycleLength_add, multiCycleLength_nsmul]
    have hsingle : multiCycleLength ({γ ⟨0, hk1⟩} : MultiCycle A) = (γ ⟨0, hk1⟩).1.length := by
      simp [multiCycleLength_eq_sum]
    have hbpos : 1 ≤ b ⟨0, hk1⟩ := hb1 ⟨0, hk1⟩
    have hγpos : 1 ≤ (γ ⟨0, hk1⟩).1.length := (γ ⟨0, hk1⟩).2.1.1
    rw [hsingle]
    have : 1 ≤ b ⟨0, hk1⟩ * (γ ⟨0, hk1⟩).1.length := Nat.mul_pos hbpos hγpos
    omega
  have hM₀Eff : ∀ i : Fin d, 0 ≤ multiCycleEffect M₀ i := by
    intro i
    have heq : multiCycleEffect M₀ i = ∑ j : Fin k, (b j : ℤ) * vs j i := by
      have hfold : ∀ (s : Finset (Fin k)),
          multiCycleEffect (∑ j ∈ s, b j • ({γ j} : MultiCycle A)) i =
            ∑ j ∈ s, (b j : ℤ) * vs j i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, multiCycleEffect_add, Pi.add_apply,
            multiCycleEffect_nsmul, ih, Finset.sum_insert ha, ← hγeff a]
          simp [multiCycleEffect_eq_sum]
      exact hfold Finset.univ
    rw [heq]
    exact hsumNN i
  obtain ⟨p, hp⟩ := A.states_nonempty
  obtain ⟨C, _, hCcyc, hCspan⟩ := exists_spanning_cycle hSC hp
  let LC : ℕ := C.length
  let LM : ℕ := multiCycleLength M₀
  let e : ℕ := LC * A.maxUpdate + 1
  let stepB : ℕ := LM * A.maxUpdate + 1
  have hePos : 0 < e := Nat.succ_pos _
  have hstepPos : 0 < stepB := Nat.succ_pos _
  let N₀ : ℕ := max (4 * LC * A.maxUpdate) (max (4 * e) (8 * stepB))
  refine ⟨1 / (32 * (e : ℝ) * (stepB : ℝ)), by positivity, N₀, fun n hn m hm => ?_⟩
  have hn1 : 4 * LC * A.maxUpdate ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 4 * e ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 8 * stepB ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let t : ℕ := n / (4 * stepB)
  let K : ℕ := n / (2 * e)
  obtain ⟨πt, _, hπtCyc, hπtLen, hπtEff, _⟩ :=
    splice_multicycle_into_spanning_cycle hCcyc hCspan (t • M₀)
  have hπtEffGe : ∀ i : Fin d, -(e : ℤ) ≤ πt.effect i := by
    intro i
    have h1 := congrFun hπtEff i
    simp only [Pi.add_apply, multiCycleEffect_nsmul] at h1
    have hC1 := C.neg_length_mul_maxUpdate_le_effect i
    have hM1 : 0 ≤ (t : ℤ) * multiCycleEffect M₀ i :=
      mul_nonneg (Int.natCast_nonneg t) (hM₀Eff i)
    dsimp [e, LC]
    linarith
  have hBound : ∀ i : Fin d, πt.length * A.maxUpdate + K * e ≤ n := fun _ => by
    rw [hπtLen, multiCycleLength_nsmul]
    have hKe : K * e ≤ n / 2 := by
      have hmul : K * (2 * e) ≤ n := Nat.div_mul_le_self n (2 * e)
      have hring : 2 * (K * e) = K * (2 * e) := by ring
      omega
    have htM : t * (LM * A.maxUpdate) ≤ n / 4 := by
      have h1 : t * (LM * A.maxUpdate) ≤ t * stepB := Nat.mul_le_mul_left t (Nat.le_succ _)
      have h2 : t * (4 * stepB) ≤ n := Nat.div_mul_le_self n (4 * stepB)
      have hring : 4 * (t * stepB) = t * (4 * stepB) := by ring
      omega
    have hLC : LC * A.maxUpdate ≤ n / 4 := by
      have hring : 4 * (LC * A.maxUpdate) = 4 * LC * A.maxUpdate := by ring
      omega
    have hlenMul : (LC + t * LM) * A.maxUpdate = LC * A.maxUpdate + t * (LM * A.maxUpdate) := by
      ring
    change (LC + t * LM) * A.maxUpdate + K * e ≤ n
    rw [hlenMul]
    omega
  have hvalid := isValidComp_repeatCycle hπtCyc hπtEffGe hBound
  have hle : ((πt.repeatCycle hπtCyc K).length : ℕ∞) ≤ A.termComplexity n := by
    have := A.length_le_termComplexity hvalid
    simpa [vecSize_const n] using this
  rw [hm, VPath.repeatCycle_length, hπtLen, multiCycleLength_nsmul] at hle
  have hNat : K * (LC + t * LM) ≤ m := by exact_mod_cast hle
  have hKt : K * t ≤ m := by
    have h1 : t ≤ LC + t * LM := by
      have : t * 1 ≤ t * LM := Nat.mul_le_mul_left t hM₀Len
      omega
    exact le_trans (Nat.mul_le_mul_left K h1) hNat
  have hKR : (n : ℝ) / (4 * (e : ℝ)) ≤ (K : ℝ) := by
    have h1 : n < (K + 1) * (2 * e) := by
      have hdiv : (2 * e) * K + n % (2 * e) = n := Nat.div_add_mod n (2 * e)
      have hmod : n % (2 * e) < 2 * e := Nat.mod_lt n (by positivity : 0 < 2 * e)
      nlinarith
    have h1R : (n : ℝ) < ((K : ℝ) + 1) * (2 * (e : ℝ)) := by exact_mod_cast h1
    have hn2R : 4 * (e : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have htR : (n : ℝ) / (8 * (stepB : ℝ)) ≤ (t : ℝ) := by
    have h1 : n < (t + 1) * (4 * stepB) := by
      have hdiv : (4 * stepB) * t + n % (4 * stepB) = n := Nat.div_add_mod n (4 * stepB)
      have hmod : n % (4 * stepB) < 4 * stepB := Nat.mod_lt n (by positivity : 0 < 4 * stepB)
      nlinarith
    have h1R : (n : ℝ) < ((t : ℝ) + 1) * (4 * (stepB : ℝ)) := by exact_mod_cast h1
    have hn3R : 8 * (stepB : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hKtR : ((K : ℝ) * (t : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hKt
  have hprod : ((n : ℝ) / (4 * (e : ℝ))) * ((n : ℝ) / (8 * (stepB : ℝ))) ≤ (K : ℝ) * (t : ℝ) :=
    mul_le_mul hKR htR (by positivity) (Nat.cast_nonneg K)
  have hEq : (1 / (32 * (e : ℝ) * (stepB : ℝ))) * ((n ^ 2 : ℕ) : ℝ) =
      ((n : ℝ) / (4 * (e : ℝ))) * ((n : ℝ) / (8 * (stepB : ℝ))) := by
    push_cast
    ring
  rw [hEq]
  exact hprod.trans hKtR

/-- **Theorem `thm:precise-complexity` (B)** (`main.tex:669-671`):
If rational LP `(R)` on a strongly connected VASS `A` is unbounded, then there is no open
half-space `ℋ_n` (`n > 0`) containing `Inc(A)`, and the termination complexity of `A` is at least
quadratic (`Ω(n^2)`). -/
theorem precise_complexity_unbounded [DecidableEq Q] [NeZero d] {A : VASS d Q}
    (hSC : A.StronglyConnected) (hunb : ¬ lpRBounded A) :
    (¬ ∃ n : Fin d → ℝ, (∀ i, 0 < n i) ∧ A.incRealSet ⊆ openHalfSpace n) ∧
      IsOmega A.termComplexity (fun n => n ^ 2) := by
  have hno : ¬ ∃ n : Fin d → ℝ, (∀ i, 0 < n i) ∧ A.incRealSet ⊆ openHalfSpace n := by
    rintro ⟨n, hnPos, hsub⟩
    obtain ⟨ρ, hρnn, hρU, hρF, hρObj⟩ := exists_nonneg_ray_of_not_lpRBounded hunb
    obtain ⟨m, μ, hmPos, hμEq⟩ := exists_nat_scale_of_rat ρ hρnn
    have hFμ : A.incidenceMatrix *ᵥ (fun t => (μ t : ℤ)) = 0 := by
      funext q
      have hQ : (A.incidenceMatrixQ *ᵥ (fun t => (μ t : ℚ))) q = 0 := by
        have hsc : (fun t => (μ t : ℚ)) = (m : ℚ) • ρ := funext hμEq
        rw [hsc, Matrix.mulVec_smul, hρF, smul_zero, Pi.zero_apply]
      have hcast : (((A.incidenceMatrix *ᵥ fun t => (μ t : ℤ)) q : ℤ) : ℚ) = 0 := by
        simpa [incidenceMatrixQ, Matrix.mulVec, dotProduct] using hQ
      exact_mod_cast hcast
    obtain ⟨M, _, hMeff, hMlen⟩ := exists_multicycle_of_incidence_zero A μ hFμ
    have hMne : M ≠ 0 := by
      intro h0
      have hsum0 : ∑ t : A.transitions, μ t = 0 := by
        rw [← hMlen, h0]; simp
      have hsumQ : (0 : ℚ) < (∑ t : A.transitions, μ t : ℕ) := by
        push_cast
        simp_rw [hμEq, ← Finset.mul_sum]
        exact mul_pos (Nat.cast_pos.mpr hmPos) hρObj
      rw [hsum0] at hsumQ
      simp at hsumQ
    have hMeffNN : ∀ i : Fin d, 0 ≤ (multiCycleEffect M i : ℝ) := by
      intro i
      have hQ : (A.updateMatrixQ *ᵥ (fun t => (μ t : ℚ))) i = (multiCycleEffect M i : ℚ) := by
        rw [hMeff]; simp [updateMatrixQ, Matrix.mulVec, dotProduct]
      have hsc : (fun t => (μ t : ℚ)) = (m : ℚ) • ρ := funext hμEq
      rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hQ
      have hnnQ : (0 : ℚ) ≤ (multiCycleEffect M i : ℚ) := by
        rw [← hQ]; exact mul_nonneg (Nat.cast_nonneg m) (hρU i)
      exact_mod_cast hnnQ
    have hdotNN : 0 ≤ ∑ i : Fin d, (multiCycleEffect M i : ℝ) * n i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hMeffNN i) (hnPos i).le
    have hdotNeg : ∑ i : Fin d, (multiCycleEffect M i : ℝ) * n i < 0 := by
      have hfold : ∀ M' : MultiCycle A, M' ≠ 0 →
          ∑ i : Fin d, (multiCycleEffect M' i : ℝ) * n i < 0 := by
        intro M'
        induction M' using Multiset.induction_on with
        | empty => intro h; exact absurd rfl h
        | cons γ rest ih =>
          intro _
          have hγ : ∑ i : Fin d, (γ.1.effect i : ℝ) * n i < 0 :=
            hsub ⟨γ.1.effect, ⟨γ.1, γ.2, rfl⟩, rfl⟩
          have hsplit : ∑ i : Fin d, (multiCycleEffect (γ ::ₘ rest) i : ℝ) * n i =
              (∑ i : Fin d, (γ.1.effect i : ℝ) * n i) +
              (∑ i : Fin d, (multiCycleEffect rest i : ℝ) * n i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [multiCycleEffect_cons, Pi.add_apply, Int.cast_add, add_mul]
          rw [hsplit]
          by_cases hr : rest = 0
          · subst hr; simp [hγ]
          · linarith [ih hr]
      exact hfold M hMne
    linarith
  exact ⟨hno, quadratic_lower_bound_of_no_halfspace hSC hno⟩

/-! ### Lemma `lem-SCC`, Theorem `thm:onedim_rf`, and Positive Ranking Functions -/

private theorem affine_iterate_le (a b k s : ℕ) (ha : 1 ≤ a) :
    (fun x => a * x + b)^[k] s ≤ a ^ k * s + k * a ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmul := Nat.mul_le_mul_left a ih
    have hpow : 1 ≤ a ^ k := Nat.one_le_pow k a ha
    have h1 : a * (a ^ k * s + k * a ^ k * b) + b =
        a ^ (k + 1) * s + k * a ^ (k + 1) * b + b := by ring
    have h2 : b ≤ a ^ (k + 1) * b := by
      have : 1 ≤ a ^ (k + 1) := Nat.one_le_pow (k + 1) a ha
      exact Nat.le_mul_of_pos_left b this
    have h3 : a ^ (k + 1) * s + (k + 1) * a ^ (k + 1) * b =
        a ^ (k + 1) * s + k * a ^ (k + 1) * b + a ^ (k + 1) * b := by ring
    omega

private theorem isBigO_linear_to_affine [NeZero d] {A : VASS d Q}
    (h : IsBigO A.termComplexity id) :
    ∃ C D : ℕ, ∀ (v₀ : Fin d → ℕ) (π : VPath A),
      A.IsValidComp v₀ π → π.length ≤ C * vecSize v₀ + D := by
  rcases h with ⟨a, _, N, hN⟩
  have hfin : A.IsTerminating := isTerminating_of_isBigO ⟨a, ‹_›, N, hN⟩
  let C : ℕ := Nat.ceil a
  let D : ℕ := (A.termComplexity N).toNat
  refine ⟨C, D, fun v₀ π hv => ?_⟩
  by_cases hle : vecSize v₀ ≤ N
  · have h1 := (A.length_le_termComplexity hv).trans (A.termComplexity_mono hle)
    rw [← ENat.natCast_toNat (hfin N)] at h1
    have h2 : π.length ≤ D := by exact_mod_cast h1
    omega
  · have hge : N ≤ vecSize v₀ := le_of_not_ge hle
    obtain ⟨k, hk, hka⟩ := hN (vecSize v₀) hge
    have h1 := A.length_le_termComplexity hv
    rw [hk] at h1
    have h2 : π.length ≤ k := by exact_mod_cast h1
    have h3 : (k : ℝ) ≤ (C : ℝ) * (vecSize v₀ : ℝ) := by
      simp only [id] at hka
      exact hka.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg _))
    have h4 : k ≤ C * vecSize v₀ := by exact_mod_cast h3
    omega

/-- **Lemma `lem-SCC`** (`main.tex:838-841`):
A VASS `A` has linear termination complexity (`O(n)`) iff every SCC `R` of `A` has linear
termination complexity (`O(n)`). -/
theorem linear_iff_sccs_linear [NeZero d] (A : VASS d Q) :
    IsBigO A.termComplexity id ↔ ∀ R ∈ A.sccs, IsBigO R.termComplexity id := by
  classical
  constructor
  · intro hA R hR
    have hsub : R.IsSubVASS A := (mem_sccs_iff.mp hR).isSubVASS
    rcases hA with ⟨a, ha, N, hN⟩
    refine ⟨a, ha, N, fun n hn => ?_⟩
    obtain ⟨k, hk, hka⟩ := hN n hn
    have hle : R.termComplexity n ≤ (k : ℕ∞) := hk ▸ termComplexity_le_of_sub hsub n
    have hne : R.termComplexity n ≠ ⊤ := fun htop => by
      rw [htop, top_le_iff] at hle
      exact ENat.natCast_ne_top k hle
    refine ⟨(R.termComplexity n).toNat, (ENat.natCast_toNat hne).symm, ?_⟩
    rw [← ENat.natCast_toNat hne] at hle
    have hNat : (R.termComplexity n).toNat ≤ k := by exact_mod_cast hle
    exact le_trans (by exact_mod_cast hNat) hka
  · intro hSCCs
    have hEx : ∀ R : A.sccs, ∃ CD : ℕ × ℕ, ∀ (v₀ : Fin d → ℕ) (π : VPath R.1),
        R.1.IsValidComp v₀ π → π.length ≤ CD.1 * vecSize v₀ + CD.2 := fun R => by
      obtain ⟨C, D, hCD⟩ := isBigO_linear_to_affine (hSCCs R.1 R.2)
      exact ⟨(C, D), hCD⟩
    choose CD hCD using hEx
    let C : ℕ := Finset.univ.sup fun R : A.sccs => (CD R).1
    let D : ℕ := Finset.univ.sup fun R : A.sccs => (CD R).2
    let B_len : ℕ → ℕ := fun s => C * s + D
    let B_size : ℕ → ℕ := fun s => (1 + C * A.maxUpdate) * s + D * A.maxUpdate
    have hLenMono : Monotone B_len := fun x y hxy =>
      Nat.add_le_add_right (Nat.mul_le_mul_left C hxy) D
    have hSizeMono : Monotone B_size := fun x y hxy =>
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hxy) _
    have hSizeGe : ∀ s, s ≤ B_size s := fun s => by
      dsimp [B_size]
      have : 1 * s ≤ (1 + C * A.maxUpdate) * s := Nat.mul_le_mul_right s (Nat.le_add_right 1 _)
      omega
    have hSCCBound : ∀ R ∈ sccsOf A.states A.transitions, ∀ (v₀ : Fin d → ℕ) (π : VPath R),
        R.IsValidComp v₀ π →
          π.length ≤ B_len (vecSize v₀) ∧ vecSize (R.compEndVec v₀ π) ≤ B_size (vecSize v₀) := by
      intro R hR v₀ π hv
      have hRscc : R ∈ A.sccs := mem_sccs_iff.mpr (mem_sccsOf_iff.mp hR)
      have hsub : R.IsSubVASS A := (mem_sccs_iff.mp hRscc).isSubVASS
      have hC1 : (CD ⟨R, hRscc⟩).1 ≤ C :=
        Finset.le_sup (f := fun x : A.sccs => (CD x).1) (Finset.mem_univ (⟨R, hRscc⟩ : A.sccs))
      have hD1 : (CD ⟨R, hRscc⟩).2 ≤ D :=
        Finset.le_sup (f := fun x : A.sccs => (CD x).2) (Finset.mem_univ (⟨R, hRscc⟩ : A.sccs))
      have hlen : π.length ≤ B_len (vecSize v₀) := by
        have h0 := hCD ⟨R, hRscc⟩ v₀ π hv
        have h1 : (CD ⟨R, hRscc⟩).1 * vecSize v₀ ≤ C * vecSize v₀ :=
          Nat.mul_le_mul_right _ hC1
        dsimp [B_len]
        omega
      refine ⟨hlen, ?_⟩
      rw [vecSize_le_iff]
      intro i
      have hcast := R.compEndVec_cast hv i
      have hRmax : R.maxUpdate ≤ A.maxUpdate := by
        rw [VASS.maxUpdate_eq_sup, VASS.maxUpdate_eq_sup]
        exact Finset.sup_mono hsub.2
      have heff := π.effect_le_length_mul_maxUpdate i
      have hvi : (v₀ i : ℤ) ≤ (vecSize v₀ : ℤ) := Int.ofNat_le.mpr (le_vecSize v₀ i)
      have hprod : (π.length : ℤ) * (R.maxUpdate : ℤ) ≤
          (B_len (vecSize v₀) : ℤ) * (A.maxUpdate : ℤ) := by
        exact_mod_cast Nat.mul_le_mul hlen hRmax
      have hZ : (R.compEndVec v₀ π i : ℤ) ≤ (B_size (vecSize v₀) : ℤ) := by
        rw [hcast]
        dsimp [B_len, B_size] at hprod ⊢
        linarith
      exact Int.ofNat_le.mp hZ
    let α : ℕ := 1 + C * A.maxUpdate
    let β : ℕ := D * A.maxUpdate + A.maxUpdate
    let Qcard : ℕ := A.states.card
    let Cglob : ℕ := Qcard * (C * α ^ Qcard)
    let Dglob : ℕ := Qcard * (C * (Qcard * α ^ Qcard * β) + D + 1)
    have hGlobal : ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
        π.length ≤ Cglob * vecSize v₀ + Dglob := by
      intro v₀ π hv
      have hbound := (scc_path_bound hLenMono hSizeMono hSizeGe hSCCBound
        v₀ π (fun t ht => π.edges_mem t ht) hv).1
      have hiter : (fun s => B_size s + A.maxUpdate)^[Qcard] (vecSize v₀) ≤
          α ^ Qcard * vecSize v₀ + Qcard * α ^ Qcard * β := by
        have hfun : (fun s => B_size s + A.maxUpdate) = fun s => α * s + β := by
          funext s; dsimp [B_size, α, β]; ring
        rw [hfun]
        exact affine_iterate_le α β Qcard (vecSize v₀) (Nat.le_add_right 1 _)
      have hB : B_len ((fun s => B_size s + A.maxUpdate)^[Qcard] (vecSize v₀)) ≤
          C * (α ^ Qcard * vecSize v₀ + Qcard * α ^ Qcard * β) + D :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C hiter) D
      have hmul := Nat.mul_le_mul_left Qcard (Nat.add_le_add_right hB 1)
      have hcalc : Qcard * (C * (α ^ Qcard * vecSize v₀ + Qcard * α ^ Qcard * β) + D + 1) =
          Cglob * vecSize v₀ + Dglob := by
        dsimp [Cglob, Dglob]; ring
      exact hbound.trans (hmul.trans_eq hcalc)
    refine ⟨(Cglob + Dglob + 1 : ℕ), Nat.cast_pos.mpr (Nat.succ_pos _), 1, fun n hn => ?_⟩
    have hleN : A.termComplexity n ≤ ((Cglob * n + Dglob : ℕ) : ℕ∞) := by
      rw [VASS.termComplexity_le_iff]
      intro p _ v hv π _ hvalid
      have h1 := hGlobal v π hvalid
      rw [hv] at h1
      exact_mod_cast h1
    have hne : A.termComplexity n ≠ ⊤ := fun htop => by
      rw [htop, top_le_iff] at hleN
      exact ENat.natCast_ne_top _ hleN
    refine ⟨(A.termComplexity n).toNat, (ENat.natCast_toNat hne).symm, ?_⟩
    rw [← ENat.natCast_toNat hne] at hleN
    have hNat : (A.termComplexity n).toNat ≤ Cglob * n + Dglob := by exact_mod_cast hleN
    have hNat2 : Cglob * n + Dglob ≤ (Cglob + Dglob + 1) * n := by nlinarith
    simp only [id]
    exact_mod_cast hNat.trans hNat2

/-- **Theorem `thm:onedim_rf`** (`main.tex:887-891`, under Section 4 standing hypothesis
`hSC : A.StronglyConnected`):
A strongly connected VASS `A` has linear termination complexity (`O(n)`) iff there exists a
ranking function for `A`. -/
theorem linear_iff_exists_rf [NeZero d] {A : VASS d Q}
    (hSC : A.StronglyConnected) :
    IsBigO A.termComplexity id ↔ ∃ f : LinearMapVASS d Q, f.IsRF A := by
  classical
  constructor
  · intro hLin
    rw [← lpRBounded_iff_exists_rf]
    by_contra hunb
    have hQuad := (precise_complexity_unbounded hSC hunb).2
    rcases hLin with ⟨a, ha, N₁, hN₁⟩
    rcases hQuad with ⟨b, hb, N₂, hN₂⟩
    let n : ℕ := max (max N₁ N₂) (Nat.ceil (a / b) + 1)
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hna : a / b < (n : ℝ) := by
      have hceil : a / b ≤ (Nat.ceil (a / b) : ℝ) := Nat.le_ceil _
      have hgt : (Nat.ceil (a / b) : ℝ) < ((Nat.ceil (a / b) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hle : ((Nat.ceil (a / b) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_max_right (max N₁ N₂) (Nat.ceil (a / b) + 1)
      linarith
    obtain ⟨k, hk, hka⟩ := hN₁ n hn1
    have hkb := hN₂ n hn2 k hk
    simp only [id, Nat.cast_pow] at hka hkb
    have hnPos : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos ha hb) hna
    have hba : a < b * (n : ℝ) := (div_lt_iff₀ hb).mp hna |>.trans_eq (mul_comm _ _)
    have hcontra : a * (n : ℝ) < b * (n : ℝ) ^ 2 := by nlinarith
    linarith
  · intro hRF
    obtain ⟨c, hopt⟩ := (lpRBounded_iff_exists_lpROptimal A).mp
      ((lpRBounded_iff_exists_rf A).mpr hRF)
    exact (precise_complexity_bounded hSC hopt).2.2.2.1

/-- General VASS characterization combining Lemma `lem-SCC` and Theorem `thm:onedim_rf`:
`A` has linear termination complexity iff every SCC `R` of `A` admits a ranking function. -/
theorem linear_iff_forall_scc_exists_rf [NeZero d] (A : VASS d Q) :
    IsBigO A.termComplexity id ↔ ∀ R ∈ A.sccs, ∃ f : LinearMapVASS d Q, f.IsRF R := by
  rw [linear_iff_sccs_linear]
  refine forall₂_congr fun R hR => ?_
  exact linear_iff_exists_rf (mem_sccs_iff.mp hR).stronglyConnected

/-- **Positive ranking-function lemma** (`main.tex:980-1001`):
A VASS admits a ranking function iff it admits a positive ranking function. -/
theorem exists_rf_iff_exists_positive_rf (A : VASS d Q) :
    (∃ f : LinearMapVASS d Q, f.IsRF A) ↔
      ∃ g : LinearMapVASS d Q, g.IsRF A ∧ g.IsPositive := by
  constructor
  · rintro ⟨f, hfn, hfr⟩
    let D : ℚ := (d * A.maxUpdate + 1 : ℕ)
    have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr (Nat.succ_pos _)
    let ε : ℚ := 1 / D
    have hεPos : 0 < ε := div_pos zero_lt_one hDpos
    let g : LinearMapVASS d Q :=
      ⟨fun i => 2 * f.normal i + ε, fun q => 2 * f.weight q⟩
    refine ⟨g, ⟨fun i => by linarith [hfn i], fun t ht => ?_⟩, fun i => by linarith [hfn i]⟩
    have hdelta : g.delta t = 2 * f.delta t + ∑ i : Fin d, ε * (t.update i : ℚ) := by
      simp only [g, LinearMapVASS.delta_eq, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
      ring
    have hsumLe : ∑ i : Fin d, ε * (t.update i : ℚ) ≤ 1 := by
      calc ∑ i : Fin d, ε * (t.update i : ℚ)
          ≤ ∑ _ : Fin d, ε * (A.maxUpdate : ℚ) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hεPos.le
            exact_mod_cast A.update_le_maxUpdate ht i
        _ = (d : ℚ) * (ε * (A.maxUpdate : ℚ)) := by simp
        _ = ((d * A.maxUpdate : ℕ) : ℚ) / D := by
            dsimp [ε]; push_cast; ring
        _ ≤ 1 := by
            rw [div_le_one hDpos]
            dsimp [D]
            push_cast
            linarith
    have hft : f.delta t ≤ -1 := hfr t ht
    rw [LinearMapVASS.isRanked_iff, hdelta]
    linarith
  · rintro ⟨g, hg, _⟩
    exact ⟨g, hg⟩

end Papers.arxiv_1804_10985

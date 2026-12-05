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

public import Papers.arxiv_1804_10985.LinearTermination
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Ranking Functions, Duality, and Cone Dimension Reduction

Formalizes the QRF LP characterizations, Farkas duality, canonical rankable/neutral transition
partition, cone dimension reduction, and compensating-vector lemma of Section 4 (`sec-poly`) from
`arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*.

## Main definitions

* `Papers.arxiv_1804_10985.conSysA`, `Papers.arxiv_1804_10985.conSysB`: dual constraint
  systems `(A_t)` and `(B_t)` (`main.tex:1174-1193`).
* `Papers.arxiv_1804_10985.lpQFeasible`, `Papers.arxiv_1804_10985.lpQOptimal`: LP `(Q)`
  maximizing the number of ranked transitions (`main.tex:1116-1121`).
* `Papers.arxiv_1804_10985.posQRFLPFeasible`: positive-QRF LP (`main.tex:2101-2106`).
* `Papers.arxiv_1804_10985.rankableTransitions`,
  `Papers.arxiv_1804_10985.neutralTransitions`,
  `Papers.arxiv_1804_10985.LinearMapVASS.IsMaxRankedQRF`: canonical QRF transition partition.

## Main results

* `Papers.arxiv_1804_10985.conSysB_iff_exists_qrf_ranked`: Lemma `lem:constr-to-QRF`.
* `Papers.arxiv_1804_10985.ranking_or_witness_xor`: Lemma `lem:ranking-or-witness`.
* `Papers.arxiv_1804_10985.optimal_lpQ_is_maxRankedQRF`: Lemma `lem:lp-qrf`.
* `Papers.arxiv_1804_10985.exists_positive_qrf_iff_posQRFLP`: positive-QRF LP equivalence.
* `Papers.arxiv_1804_10985.recursive_call_coneDim_lt`: Lemma `lem:recursive-call-dimension`.
* `Papers.arxiv_1804_10985.goodQRF_compensate`: Lemma `lem:goodQRF`.
-/

public section

namespace Papers.arxiv_1804_10985

open Finset Matrix VASS

variable {d : ℕ} {Q : Type*}

/-! ### Constraint Systems `(A_t)`, `(B_t)`, LP `(Q)`, and Positive-QRF LP -/

/-- Rational constraint system `(A_t)` (`main.tex:1174-1180`, Kosaraju–Sullivan 1988). -/
@[expose] def conSysA [DecidableEq Q] (A : VASS d Q) (t : A.transitions)
    (μ : A.transitions → ℚ) : Prop :=
  (∀ i : Fin d, 0 ≤ (A.updateMatrixQ *ᵥ μ) i) ∧
    (∀ s : A.transitions, 0 ≤ μ s) ∧
    A.incidenceMatrixQ *ᵥ μ = 0 ∧
    1 ≤ μ t

/-- Integer constraint system `(A_t)` (`main.tex:1166, 1174-1180`). -/
@[expose] def conSysAInt [DecidableEq Q] (A : VASS d Q) (t : A.transitions)
    (μ : A.transitions → ℤ) : Prop :=
  (∀ i : Fin d, 0 ≤ (A.updateMatrix *ᵥ μ) i) ∧
    (∀ s : A.transitions, 0 ≤ μ s) ∧
    A.incidenceMatrix *ᵥ μ = 0 ∧
    1 ≤ μ t

/-- Rational constraint system `(B_t)` (`main.tex:1186-1192`). -/
@[expose] def conSysB [DecidableEq Q] (A : VASS d Q) (t : A.transitions)
    (c : Fin d → ℚ) (w : A.states → ℚ) : Prop :=
  (∀ i : Fin d, 0 ≤ c i) ∧
    ∀ s : A.transitions,
      (c ᵥ* A.updateMatrixQ) s - (w ᵥ* A.incidenceMatrixQ) s ≤ if s = t then -1 else 0

/-- Feasibility predicate for LP `(Q)` (`main.tex:1116-1121`). -/
@[expose] def lpQFeasible [DecidableEq Q] (A : VASS d Q)
    (c : Fin d → ℚ) (w : A.states → ℚ) (z : A.transitions → ℚ) : Prop :=
  (∀ s : A.transitions, 0 ≤ z s ∧ z s ≤ 1) ∧
    (∀ i : Fin d, 0 ≤ c i) ∧
    ∀ s : A.transitions, (c ᵥ* A.updateMatrixQ) s - (w ᵥ* A.incidenceMatrixQ) s ≤ -z s

/-- Objective function `1^T z` of LP `(Q)`. -/
@[expose] def lpQObj (A : VASS d Q) (z : A.transitions → ℚ) : ℚ :=
  ∑ s : A.transitions, z s

/-- Optimality predicate for LP `(Q)`. -/
@[expose] def lpQOptimal [DecidableEq Q] (A : VASS d Q)
    (c : Fin d → ℚ) (w : A.states → ℚ) (z : A.transitions → ℚ) : Prop :=
  lpQFeasible A c w z ∧
    ∀ c' w' z', lpQFeasible A c' w' z' → lpQObj A z' ≤ lpQObj A z

/-- Feasibility predicate for the positive-QRF LP (`main.tex:2101-2106`). -/
@[expose] def posQRFLPFeasible [DecidableEq Q] (A : VASS d Q)
    (yU : Fin d → ℚ) (yF : A.states → ℚ) (ε : ℚ) : Prop :=
  (∀ s : A.transitions, (yU ᵥ* A.updateMatrixQ) s - (yF ᵥ* A.incidenceMatrixQ) s ≤ 0) ∧
    ∀ i : Fin d, ε ≤ yU i

/-- Extend state weights from `A.states` to all of `Q` by `0`. -/
@[expose] def extendWeight [DecidableEq Q] (A : VASS d Q) (w : A.states → ℚ) : Q → ℚ :=
  fun q => if hq : q ∈ A.states then w ⟨q, hq⟩ else 0

theorem linearMapVASS_delta_extendWeight [DecidableEq Q] (A : VASS d Q)
    (c : Fin d → ℚ) (w : A.states → ℚ) (s : A.transitions) :
    (LinearMapVASS.mk c (extendWeight A w)).delta s.1 =
      (c ᵥ* A.updateMatrixQ) s - (w ᵥ* A.incidenceMatrixQ) s := by
  have h := LinearMapVASS.delta_eq_matrix A ⟨c, extendWeight A w⟩ s
  have hw : (fun p : A.states => extendWeight A w p.1) = w := by
    funext p; simp [extendWeight, p.2]
  rw [hw] at h
  exact h

/-- `(A_t)` has a rational solution iff it has an integer solution (`main.tex:1166`). -/
theorem conSysA_iff_conSysAInt [DecidableEq Q] (A : VASS d Q) (t : A.transitions) :
    (∃ μ, conSysA A t μ) ↔ ∃ μ, conSysAInt A t μ := by
  constructor
  · rintro ⟨ρ, hU, hnn, hF, ht1⟩
    obtain ⟨m, μ, hm, hμ⟩ := exists_nat_scale_of_rat ρ hnn
    refine ⟨fun s => (μ s : ℤ), fun i => ?_, fun s => Int.natCast_nonneg _, ?_, ?_⟩
    · have hQ : (A.updateMatrixQ *ᵥ (fun s => (μ s : ℚ))) i =
          (m : ℚ) * (A.updateMatrixQ *ᵥ ρ) i := by
        have hsc : (fun s => (μ s : ℚ)) = (m : ℚ) • ρ := funext hμ
        rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hnnQ : (0 : ℚ) ≤ (A.updateMatrixQ *ᵥ (fun s => (μ s : ℚ))) i := by
        rw [hQ]; exact mul_nonneg (Nat.cast_nonneg m) (hU i)
      have hcast : (((A.updateMatrix *ᵥ fun s => (μ s : ℤ)) i : ℤ) : ℚ) =
          (A.updateMatrixQ *ᵥ (fun s => (μ s : ℚ))) i := by
        simp [VASS.updateMatrixQ_eq, Matrix.mulVec, dotProduct]
      rw [← hcast] at hnnQ
      exact_mod_cast hnnQ
    · funext p
      have hQ : (A.incidenceMatrixQ *ᵥ (fun s => (μ s : ℚ))) p = 0 := by
        have hsc : (fun s => (μ s : ℚ)) = (m : ℚ) • ρ := funext hμ
        rw [hsc, Matrix.mulVec_smul, hF, smul_zero, Pi.zero_apply]
      have hcast : (((A.incidenceMatrix *ᵥ fun s => (μ s : ℤ)) p : ℤ) : ℚ) = 0 := by
        simpa [VASS.incidenceMatrixQ_eq, Matrix.mulVec, dotProduct] using hQ
      exact_mod_cast hcast
    · change (1 : ℤ) ≤ (μ t : ℤ)
      have hQ : (1 : ℚ) ≤ (μ t : ℚ) := by
        rw [hμ t]
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        nlinarith
      exact_mod_cast hQ
  · rintro ⟨μ, hU, hnn, hF, ht1⟩
    refine ⟨fun s => (μ s : ℚ), fun i => ?_,
      fun s => by change (0 : ℚ) ≤ (μ s : ℚ); exact_mod_cast hnn s, ?_,
      by change (1 : ℚ) ≤ (μ t : ℚ); exact_mod_cast ht1⟩
    · have hcast : (((A.updateMatrix *ᵥ μ) i : ℤ) : ℚ) =
          (A.updateMatrixQ *ᵥ (fun s => (μ s : ℚ))) i := by
        simp [VASS.updateMatrixQ_eq, Matrix.mulVec, dotProduct]
      rw [← hcast]
      exact_mod_cast hU i
    · funext p
      have hcast : (((A.incidenceMatrix *ᵥ μ) p : ℤ) : ℚ) =
          (A.incidenceMatrixQ *ᵥ (fun s => (μ s : ℚ))) p := by
        simp [VASS.incidenceMatrixQ_eq, Matrix.mulVec, dotProduct]
      rw [← hcast, congrFun hF p]
      simp

/-! ### Lemmas `lem:constr-to-QRF` and `lem:ranking-or-witness` -/

/-- Scaling a rational solution `(c, w)` of `(B_t)` yields a QRF `f` with `c_f = k c`, `w_f = k w`
that ranks `t` (`main.tex:1210-1215, 2135-2145`). -/
theorem exists_qrf_of_conSysB [DecidableEq Q] {A : VASS d Q} {t : A.transitions}
    {c : Fin d → ℚ} {w : A.states → ℚ} (hB : conSysB A t c w) :
    ∃ (k : ℚ) (f : LinearMapVASS d Q),
      0 < k ∧
      (∀ i : Fin d, f.normal i = k * c i) ∧
      (∀ p : A.states, f.weight p.1 = k * w p) ∧
      f.IsQRF A ∧ f.IsRanked t.1 := by
  let g : LinearMapVASS d Q := ⟨c, extendWeight A w⟩
  have hgDelta : ∀ s : A.transitions, g.delta s.1 ≤ if s = t then -1 else 0 := fun s => by
    rw [linearMapVASS_delta_extendWeight]
    exact hB.2 s
  let negs : Finset A.transitions := Finset.univ.filter fun s => g.delta s.1 < 0
  have htNeg : t ∈ negs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
    have := hgDelta t
    simp only [ite_true] at this
    linarith
  have hnegs : negs.Nonempty := ⟨t, htNeg⟩
  set m : ℚ := negs.sup' hnegs fun s => g.delta s.1
  have hmNeg : m < 0 := by
    obtain ⟨s₀, hs₀, hmEq⟩ := Finset.exists_mem_eq_sup' hnegs (fun s => g.delta s.1)
    rw [show m = g.delta s₀.1 from hmEq]
    exact (Finset.mem_filter.mp hs₀).2
  have hmGe : ∀ s ∈ negs, g.delta s.1 ≤ m := fun s hs =>
    Finset.le_sup' (f := fun x : A.transitions => g.delta x.1) hs
  let k : ℚ := max 1 (1 / (-m))
  have hkPos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let f : LinearMapVASS d Q := g.smul k
  refine ⟨k, f, hkPos, fun _ => rfl,
    fun p => by simp [f, g, LinearMapVASS.smul_weight, extendWeight, p.2],
    ⟨fun i => mul_nonneg hkPos.le (hB.1 i), fun s hs => ?_⟩, ?_⟩
  · have hds := hgDelta ⟨s, hs⟩
    have hnonpos : g.delta s ≤ 0 := by
      split_ifs at hds <;> linarith
    rcases lt_or_eq_of_le hnonpos with hlt | heq
    · left
      rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
      have hsNeg : (⟨s, hs⟩ : A.transitions) ∈ negs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hleM : g.delta s ≤ m := hmGe ⟨s, hs⟩ hsNeg
      have h1 : 1 / (-m) ≤ k := le_max_right _ _
      have hposM : 0 < -m := by linarith
      have h2 : k * (-g.delta s) ≥ (1 / (-m)) * (-m) := by
        have hposG : -m ≤ -g.delta s := by linarith
        nlinarith
      have hcancel : (1 / (-m)) * (-m) = 1 := div_mul_cancel₀ 1 hposM.ne'
      linarith
    · right
      rw [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_smul, heq, mul_zero]
  · rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
    have hdt := hgDelta t
    simp only [ite_true] at hdt
    have hk1 : 1 ≤ k := le_max_left _ _
    nlinarith

/-- **Lemma `lem:constr-to-QRF`** (`main.tex:1210-1215`):
Constraint system `(B_t)` has a rational solution iff there exists a QRF `f` for `A` that ranks
transition `t`. -/
theorem conSysB_iff_exists_qrf_ranked [DecidableEq Q] (A : VASS d Q) (t : A.transitions) :
    (∃ c w, conSysB A t c w) ↔ ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsRanked t.1 := by
  constructor
  · rintro ⟨c, w, hB⟩
    obtain ⟨_, f, _, _, _, hfQRF, hfRank⟩ := exists_qrf_of_conSysB hB
    exact ⟨f, hfQRF, hfRank⟩
  · rintro ⟨f, hfQRF, hfRank⟩
    refine ⟨f.normal, fun p => f.weight p.1, hfQRF.1, fun s => ?_⟩
    rw [VASS.updateMatrixQ_eq, VASS.incidenceMatrixQ_eq]
    rw [← f.delta_eq_matrix A s]
    split_ifs with hs
    · subst hs; exact hfRank
    · exact hfQRF.delta_nonpos s.2

/-- **Lemma `lem:ranking-or-witness`** (`main.tex:1220-1224`):
For each transition `t ∈ T`, `(A_t)` is satisfiable iff `(B_t)` is unsatisfiable. -/
theorem exists_conSysA_iff_not_exists_conSysB [DecidableEq Q] (A : VASS d Q) (t : A.transitions) :
    (∃ μ, conSysA A t μ) ↔ ¬ ∃ c w, conSysB A t c w := by
  let M : Matrix (Fin d ⊕ A.transitions ⊕ A.states ⊕ A.states) A.transitions ℚ :=
    Matrix.fromRows (-A.updateMatrixQ)
      (Matrix.fromRows (-1)
        (Matrix.fromRows A.incidenceMatrixQ (-A.incidenceMatrixQ)))
  let rhs : Fin d ⊕ A.transitions ⊕ A.states ⊕ A.states → ℚ :=
    Sum.elim 0 (Sum.elim (fun s => if s = t then -1 else 0) (Sum.elim 0 0))
  have hAiff : ∀ μ, M *ᵥ μ ≤ rhs ↔ conSysA A t μ := fun μ => by
    simp only [M, rhs, fromRows_mulVec, Sum.elim_le_elim_iff, neg_mulVec, one_mulVec]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun i => by have := h1 i; simp only [Pi.neg_apply, Pi.zero_apply] at this; linarith,
        fun s => by
          have := h2 s
          simp only [Pi.neg_apply] at this
          split_ifs at this <;> linarith,
        funext fun p => ?_, ?_⟩
      · have hp3 := h3 p
        have hp4 := h4 p
        simp only [Pi.neg_apply, Pi.zero_apply] at hp3 hp4 ⊢
        linarith
      · have := h2 t
        simp only [Pi.neg_apply, ite_true] at this
        linarith
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun i => by simp only [Pi.neg_apply, Pi.zero_apply]; linarith [h1 i],
        fun s => by
          simp only [Pi.neg_apply]
          split_ifs with hs
          · subst hs; linarith
          · linarith [h2 s],
        fun p => by rw [h3],
        fun p => by rw [h3]; simp⟩
  have hiff : (¬ ∃ μ, conSysA A t μ) ↔ ∃ c w, conSysB A t c w := by
    have hnot : (¬ ∃ μ, conSysA A t μ) ↔ ¬ ∃ μ, M *ᵥ μ ≤ rhs := by
      simp only [hAiff]
    rw [hnot, Matrix.not_exists_mulVec_le_iff]
    constructor
    · rintro ⟨z, hz, hzM, hzb⟩
      let c : Fin d → ℚ := fun i => z (.inl i)
      let y : A.transitions → ℚ := fun s => z (.inr (.inl s))
      let w₁ : A.states → ℚ := fun p => z (.inr (.inr (.inl p)))
      let w₂ : A.states → ℚ := fun p => z (.inr (.inr (.inr p)))
      have hdot : z ⬝ᵥ rhs = -y t := by
        simp only [dotProduct, rhs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
        rw [Finset.sum_eq_single t]
        · simp [y]
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ t) h
      have hytPos : 0 < y t := by linarith
      let k : ℚ := (y t)⁻¹
      have hkPos : 0 < k := inv_pos.mpr hytPos
      refine ⟨k • c, k • (w₁ - w₂), fun i => mul_nonneg hkPos.le (hz (.inl i)), fun s => ?_⟩
      have hs := congrFun hzM s
      simp only [M, vecMul_fromRows, vecMul_neg, vecMul_one, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply, Function.comp_apply] at hs
      have hdiff : ((w₁ - w₂) ᵥ* A.incidenceMatrixQ) s =
          (w₁ ᵥ* A.incidenceMatrixQ) s - (w₂ ᵥ* A.incidenceMatrixQ) s := by
        rw [sub_vecMul, Pi.sub_apply]
      have hbase : (c ᵥ* A.updateMatrixQ) s - ((w₁ - w₂) ᵥ* A.incidenceMatrixQ) s = -y s := by
        rw [hdiff]
        change -(c ᵥ* A.updateMatrixQ) s + (-y s +
          ((w₁ ᵥ* A.incidenceMatrixQ) s + -(w₂ ᵥ* A.incidenceMatrixQ) s)) = 0 at hs
        linarith
      rw [smul_vecMul, smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_sub, hbase]
      split_ifs with hst
      · subst hst
        have hmul : k * (-y s) = -1 := by
          dsimp [k]; rw [mul_neg, inv_mul_cancel₀ hytPos.ne']
        linarith
      · have hys : 0 ≤ y s := hz (.inr (.inl s))
        nlinarith
    · rintro ⟨c, w, hc, hle⟩
      let y : A.transitions → ℚ :=
        fun s => -((c ᵥ* A.updateMatrixQ) s - (w ᵥ* A.incidenceMatrixQ) s)
      let w₁ : A.states → ℚ := fun p => max (w p) 0
      let w₂ : A.states → ℚ := fun p => max (-w p) 0
      let z : Fin d ⊕ A.transitions ⊕ A.states ⊕ A.states → ℚ :=
        Sum.elim c (Sum.elim y (Sum.elim w₁ w₂))
      refine ⟨z, ?_, ?_, ?_⟩
      · rintro (i | s | p | p)
        · exact hc i
        · change 0 ≤ y s; dsimp [y]
          have := hle s; split_ifs at this <;> linarith
        · exact le_max_right _ _
        · exact le_max_right _ _
      · funext s
        have hFdiff : w₁ - w₂ = w := by
          funext p; dsimp [w₁, w₂]
          rcases le_total 0 (w p) with hp | hp
          · rw [max_eq_left hp, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hp, max_eq_left (by linarith)]; ring
        have hFvec : (w₁ ᵥ* A.incidenceMatrixQ) s - (w₂ ᵥ* A.incidenceMatrixQ) s =
            (w ᵥ* A.incidenceMatrixQ) s := by
          rw [← Pi.sub_apply, ← sub_vecMul, hFdiff]
        simp only [z, M, vecMul_fromRows, vecMul_neg, vecMul_one, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
        dsimp [y]
        linarith
      · have hdot : z ⬝ᵥ rhs = -y t := by
          simp only [dotProduct, rhs, z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ t) h
        have hyt : 1 ≤ y t := by
          dsimp [y]; have := hle t; simp only [ite_true] at this; linarith
        linarith
  exact (not_iff_comm.mp hiff).symm

/-- **Lemma `lem:ranking-or-witness`** (`main.tex:1220-1224`), exact exclusive-or form:
for each transition `t`, exactly one of `(A_t)` and `(B_t)` has a solution. -/
theorem ranking_or_witness_xor [DecidableEq Q] (A : VASS d Q) (t : A.transitions) :
    ((∃ μ, conSysA A t μ) ∧ ¬ ∃ c w, conSysB A t c w) ∨
      ((∃ c w, conSysB A t c w) ∧ ¬ ∃ μ, conSysA A t μ) := by
  by_cases h : ∃ c w, conSysB A t c w
  · exact Or.inr ⟨h, fun hA => (exists_conSysA_iff_not_exists_conSysB A t).mp hA h⟩
  · exact Or.inl ⟨(exists_conSysA_iff_not_exists_conSysB A t).mpr h, h⟩

/-! ### Canonical Rankable / Neutral Partition and LP `(Q)` (`lem:lp-qrf`) -/

/-- The unique canonical set of all transitions rankable by some QRF of `A`. -/
noncomputable def rankableTransitions (A : VASS d Q) : Finset (Transition d Q) := by
  classical
  exact A.transitions.filter fun t => ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsRanked t

/-- The unique canonical set `T_f` of transitions neutral for every max-ranked QRF of `A`. -/
noncomputable def neutralTransitions (A : VASS d Q) : Finset (Transition d Q) := by
  classical
  exact A.transitions \ rankableTransitions A

theorem mem_rankableTransitions {A : VASS d Q} {t : Transition d Q} :
    t ∈ rankableTransitions A ↔
      t ∈ A.transitions ∧ ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsRanked t := by
  classical
  simp [rankableTransitions]

theorem mem_neutralTransitions {A : VASS d Q} {t : Transition d Q} :
    t ∈ neutralTransitions A ↔
      t ∈ A.transitions ∧ ¬ ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsRanked t := by
  classical
  simp only [neutralTransitions, Finset.mem_sdiff, mem_rankableTransitions]
  exact ⟨fun ⟨ht, hnot⟩ => ⟨ht, fun h => hnot ⟨ht, h⟩⟩, fun ⟨ht, hnot⟩ => ⟨ht, fun h => hnot h.2⟩⟩

theorem neutralTransitions_subset (A : VASS d Q) :
    neutralTransitions A ⊆ A.transitions := by
  classical
  exact Finset.sdiff_subset

/-- Predicate asserting that `f` is a QRF for `A` maximizing the number of `f`-ranked
transitions (`main.tex:1024-1025`). -/
@[expose] def LinearMapVASS.IsMaxRankedQRF (A : VASS d Q) (f : LinearMapVASS d Q) : Prop := by
  classical
  exact f.IsQRF A ∧
    ∀ g : LinearMapVASS d Q, g.IsQRF A →
      (A.transitions.filter fun t => g.IsRanked t).card ≤
        (A.transitions.filter fun t => f.IsRanked t).card

/-- There exists a single QRF `f` ranking every transition in `rankableTransitions A`. -/
theorem exists_qrf_ranking_all_rankable (A : VASS d Q) :
    ∃ f : LinearMapVASS d Q, f.IsQRF A ∧
      ∀ t ∈ A.transitions, f.IsRanked t ↔ t ∈ rankableTransitions A := by
  classical
  suffices h : ∀ S : Finset (Transition d Q), S ⊆ rankableTransitions A →
      ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ ∀ t ∈ S, f.IsRanked t by
    obtain ⟨f, hfQRF, hfAll⟩ := h (rankableTransitions A) Subset.rfl
    exact ⟨f, hfQRF, fun t ht => ⟨fun hr => mem_rankableTransitions.mpr ⟨ht, f, hfQRF, hr⟩,
      fun hr => hfAll t hr⟩⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨LinearMapVASS.zero, LinearMapVASS.isQRF_zero A, by simp⟩
  | @insert t S htS ih =>
    intro hsub
    obtain ⟨_, g, hgQRF, hgRank⟩ :=
      mem_rankableTransitions.mp (hsub (Finset.mem_insert_self t S))
    obtain ⟨f, hfQRF, hfAll⟩ := ih fun s hs => hsub (Finset.mem_insert_of_mem hs)
    refine ⟨f.add g, hfQRF.add hgQRF, fun s hs => ?_⟩
    rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_add]
    have hsA : s ∈ A.transitions := (mem_rankableTransitions.mp (hsub hs)).1
    rcases Finset.mem_insert.mp hs with rfl | hsS
    · have hf0 : f.delta s ≤ 0 := hfQRF.delta_nonpos hsA
      have hg1 : g.delta s ≤ -1 := hgRank
      linarith
    · have hf1 : f.delta s ≤ -1 := hfAll s hsS
      have hg0 : g.delta s ≤ 0 := hgQRF.delta_nonpos hsA
      linarith

/-- Characterization of max-ranked QRFs: `f` maximizes the number of ranked transitions iff it
ranks exactly `rankableTransitions A`. -/
theorem isMaxRankedQRF_iff_ranked_eq (A : VASS d Q) (f : LinearMapVASS d Q) :
    f.IsMaxRankedQRF A ↔
      f.IsQRF A ∧ ∀ t ∈ A.transitions, f.IsRanked t ↔ t ∈ rankableTransitions A := by
  classical
  constructor
  · rintro ⟨hfQRF, hfMax⟩
    refine ⟨hfQRF, fun t ht => ⟨fun hr => mem_rankableTransitions.mpr ⟨ht, f, hfQRF, hr⟩,
      fun htr => ?_⟩⟩
    obtain ⟨g, hgQRF, hgAll⟩ := exists_qrf_ranking_all_rankable A
    have hsub : (A.transitions.filter fun s => f.IsRanked s) ⊆
        (A.transitions.filter fun s => g.IsRanked s) := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, (hgAll s hs.1).mpr (mem_rankableTransitions.mpr ⟨hs.1, f, hfQRF, hs.2⟩)⟩
    have heq : (A.transitions.filter fun s => f.IsRanked s) =
        (A.transitions.filter fun s => g.IsRanked s) :=
      Finset.eq_of_subset_of_card_le hsub (hfMax g hgQRF)
    have htInG : t ∈ A.transitions.filter fun s => g.IsRanked s :=
      Finset.mem_filter.mpr ⟨ht, (hgAll t ht).mpr htr⟩
    rw [← heq, Finset.mem_filter] at htInG
    exact htInG.2
  · rintro ⟨hfQRF, hfAll⟩
    refine ⟨hfQRF, fun g hgQRF => Finset.card_le_card fun s hs => ?_⟩
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, (hfAll s hs.1).mpr (mem_rankableTransitions.mpr ⟨hs.1, g, hgQRF, hs.2⟩)⟩

theorem isMaxRankedQRF_neutral_iff {A : VASS d Q} {f : LinearMapVASS d Q}
    (hf : f.IsMaxRankedQRF A) {t : Transition d Q} (ht : t ∈ A.transitions) :
    f.IsNeutral t ↔ t ∈ neutralTransitions A := by
  have hall := (isMaxRankedQRF_iff_ranked_eq A f).mp hf
  rw [mem_neutralTransitions]
  constructor
  · intro hn
    refine ⟨ht, fun ⟨g, hgQRF, hgRank⟩ => ?_⟩
    have htr : t ∈ rankableTransitions A := mem_rankableTransitions.mpr ⟨ht, g, hgQRF, hgRank⟩
    have hfr : f.IsRanked t := (hall.2 t ht).mpr htr
    rw [LinearMapVASS.isRanked_iff] at hfr
    rw [LinearMapVASS.isNeutral_iff] at hn
    linarith
  · rintro ⟨_, hnot⟩
    rcases hall.1.2 t ht with hr | hn
    · exact absurd ⟨f, hall.1, hr⟩ hnot
    · exact hn

theorem exists_maxRankedQRF (A : VASS d Q) : ∃ f : LinearMapVASS d Q, f.IsMaxRankedQRF A := by
  obtain ⟨f, hfQRF, hfAll⟩ := exists_qrf_ranking_all_rankable A
  exact ⟨f, (isMaxRankedQRF_iff_ranked_eq A f).mpr ⟨hfQRF, hfAll⟩⟩

/-- **Lemma `lem:lp-qrf`** (`main.tex:1129-1135`):
Any optimal solution `(c, w, z)` of LP `(Q)` defines a QRF maximizing the number of ranked
transitions. -/
theorem optimal_lpQ_is_maxRankedQRF [DecidableEq Q] {A : VASS d Q}
    {c : Fin d → ℚ} {w : A.states → ℚ} {z : A.transitions → ℚ}
    (hopt : lpQOptimal A c w z) :
    (LinearMapVASS.mk c (extendWeight A w)).IsMaxRankedQRF A := by
  let f : LinearMapVASS d Q := ⟨c, extendWeight A w⟩
  have hfDelta : ∀ s : A.transitions, f.delta s.1 ≤ -z s := fun s => by
    rw [linearMapVASS_delta_extendWeight]
    exact hopt.1.2.2 s
  have hfNonpos : ∀ s : A.transitions, f.delta s.1 ≤ 0 := fun s => by
    have := hfDelta s
    have := (hopt.1.1 s).1
    linarith
  have hzBinary : ∀ s : A.transitions, f.delta s.1 < 0 → z s = 1 := by
    intro s hlt
    by_contra hne
    have hzsLt : z s < 1 := lt_of_le_of_ne (hopt.1.1 s).2 hne
    let M : ℚ := max 1 (1 / (-f.delta s.1))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    let z' : A.transitions → ℚ := fun s' => if s' = s then 1 else z s'
    have hfeas' : lpQFeasible A (M • c) (M • w) z' := by
      refine ⟨fun s' => ?_, fun i => mul_nonneg hMpos.le (hopt.1.2.1 i), fun s' => ?_⟩
      · dsimp [z']; split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hopt.1.1 s'
      · rw [smul_vecMul, smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_sub, ← linearMapVASS_delta_extendWeight]
        dsimp [z']
        split_ifs with hs'
        · subst hs'
          have h1 : 1 / (-f.delta s'.1) ≤ M := le_max_right _ _
          have hpos : 0 < -f.delta s'.1 := by linarith
          have h2 : (1 / (-f.delta s'.1)) * (-f.delta s'.1) = 1 := div_mul_cancel₀ 1 hpos.ne'
          nlinarith
        · have hds := hfDelta s'
          have hzs0 := (hopt.1.1 s').1
          nlinarith
    have hobjGt : lpQObj A z < lpQObj A z' := by
      have h1 : ∑ x : A.transitions, z' x = (∑ x : A.transitions, z x) + (1 - z s) := by
        have hsp : ∀ x : A.transitions, z' x = z x + if x = s then (1 - z s) else 0 := fun x => by
          dsimp [z']; split_ifs with hx
          · subst hx; ring
          · ring
        simp_rw [hsp, Finset.sum_add_distrib]
        congr 1
        simp
      change ∑ x : A.transitions, z x < ∑ x : A.transitions, z' x
      linarith
    have hle := hopt.2 _ _ _ hfeas'
    linarith
  have hfQRF : f.IsQRF A := by
    refine ⟨hopt.1.2.1, fun s hs => ?_⟩
    rcases lt_or_eq_of_le (hfNonpos ⟨s, hs⟩) with hlt | heq
    · left
      have h1 := hzBinary ⟨s, hs⟩ hlt
      have h2 := hfDelta ⟨s, hs⟩
      rw [LinearMapVASS.isRanked_iff]; linarith
    · right; exact heq
  rw [isMaxRankedQRF_iff_ranked_eq]
  refine ⟨hfQRF, fun s hs => ⟨fun hr => mem_rankableTransitions.mpr ⟨hs, f, hfQRF, hr⟩,
    fun htr => ?_⟩⟩
  by_contra hnotRank
  rcases hfQRF.2 s hs with hr | hn
  · exact hnotRank hr
  · have hzs0 : z ⟨s, hs⟩ = 0 := by
      have h1 := hfDelta ⟨s, hs⟩
      have h2 := (hopt.1.1 ⟨s, hs⟩).1
      rw [LinearMapVASS.isNeutral_iff] at hn
      linarith
    obtain ⟨_, g, hgQRF, hgRank⟩ := mem_rankableTransitions.mp htr
    let z' : A.transitions → ℚ := fun s' => if s' = ⟨s, hs⟩ then 1 else z s'
    have hfeas' : lpQFeasible A (c + g.normal) (w + fun p => g.weight p.1) z' := by
      refine ⟨fun s' => ?_, fun i => add_nonneg (hopt.1.2.1 i) (hgQRF.1 i), fun s' => ?_⟩
      · dsimp [z']; split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hopt.1.1 s'
      · rw [add_vecMul, add_vecMul, Pi.add_apply, Pi.add_apply]
        have hfg : ((c ᵥ* A.updateMatrixQ) s' + (g.normal ᵥ* A.updateMatrixQ) s') -
            ((w ᵥ* A.incidenceMatrixQ) s' +
              ((fun p : A.states => g.weight p.1) ᵥ* A.incidenceMatrixQ) s') =
            f.delta s'.1 + g.delta s'.1 := by
          rw [linearMapVASS_delta_extendWeight]
          have hg := g.delta_eq_matrix A s'
          rw [VASS.updateMatrixQ_eq, VASS.incidenceMatrixQ_eq]
          linarith
        rw [hfg]
        dsimp [z']
        split_ifs with hs'
        · subst hs'
          have hf0 := hfNonpos ⟨s, hs⟩
          rw [LinearMapVASS.isRanked_iff] at hgRank
          linarith
        · have hds := hfDelta s'
          have hg0 := hgQRF.delta_nonpos s'.2
          linarith
    have hobjGt : lpQObj A z < lpQObj A z' := by
      have h1 : ∑ x : A.transitions, z' x = (∑ x : A.transitions, z x) + 1 := by
        have hsp : ∀ x : A.transitions, z' x = z x + if x = ⟨s, hs⟩ then 1 else 0 := fun x => by
          dsimp [z']; split_ifs with hx
          · subst hx; rw [hzs0]; ring
          · ring
        simp_rw [hsp, Finset.sum_add_distrib]
        congr 1
        simp
      change ∑ x : A.transitions, z x < ∑ x : A.transitions, z' x
      linarith
    have hle := hopt.2 _ _ _ hfeas'
    linarith

/-- LP `(Q)` always attains an optimal solution (witnessed directly by a max-ranked QRF). -/
theorem exists_lpQOptimal [DecidableEq Q] (A : VASS d Q) :
    ∃ c w z, lpQOptimal A c w z := by
  classical
  obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
  have hall := (isMaxRankedQRF_iff_ranked_eq A f).mp hfMax
  let z : A.transitions → ℚ := fun s => if f.IsRanked s.1 then 1 else 0
  refine ⟨f.normal, fun p => f.weight p.1, z, ?_, ?_⟩
  · refine ⟨fun s => by dsimp [z]; split_ifs <;> norm_num, hall.1.1, fun s => ?_⟩
    rw [VASS.updateMatrixQ_eq, VASS.incidenceMatrixQ_eq]
    rw [← f.delta_eq_matrix A s]
    dsimp [z]
    split_ifs with hr
    · exact hr
    · simpa using hall.1.delta_nonpos s.2
  · intro c' w' z' hfeas'
    dsimp [lpQObj]
    refine Finset.sum_le_sum fun s _ => ?_
    dsimp [z]
    split_ifs with hr
    · exact (hfeas'.1 s).2
    · by_contra hgt
      push Not at hgt
      have hpos : 0 < z' s := hgt
      have hB : conSysB A s ((z' s)⁻¹ • c') ((z' s)⁻¹ • w') := by
        refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hfeas'.2.1 i), fun s' => ?_⟩
        rw [smul_vecMul, smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_sub]
        have hle := hfeas'.2.2 s'
        have hz'0 := (hfeas'.1 s').1
        split_ifs with hs'
        · subst hs'
          have h1 : (z' s')⁻¹ * (-z' s') = -1 := by rw [mul_neg, inv_mul_cancel₀ hpos.ne']
          have h2 : (z' s')⁻¹ * ((c' ᵥ* A.updateMatrixQ) s' - (w' ᵥ* A.incidenceMatrixQ) s') ≤
              (z' s')⁻¹ * (-z' s') :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          linarith
        · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (by linarith)
      obtain ⟨g, hgQRF, hgRank⟩ := (conSysB_iff_exists_qrf_ranked A s).mp ⟨_, _, hB⟩
      exact hr ((hall.2 s.1 s.2).mpr (mem_rankableTransitions.mpr ⟨s.2, g, hgQRF, hgRank⟩))

/-- **Positive-QRF LP equivalence** (`main.tex:2093-2124`):
`A` admits a positive QRF iff the positive-QRF LP has a feasible solution with `ε = 1`. -/
theorem exists_positive_qrf_iff_posQRFLP_one [DecidableEq Q] (A : VASS d Q) :
    (∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsPositive) ↔
      ∃ yU yF, posQRFLPFeasible A yU yF 1 := by
  constructor
  · rintro ⟨f, hfQRF, hfPos⟩
    by_cases hd0 : d = 0
    · refine ⟨f.normal, fun p => f.weight p.1, fun s => ?_, fun i => Fin.elim0 (hd0 ▸ i)⟩
      rw [VASS.updateMatrixQ_eq, VASS.incidenceMatrixQ_eq]
      rw [← f.delta_eq_matrix A s]
      exact hfQRF.delta_nonpos s.2
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      set cmin : ℚ := Finset.univ.inf' hne f.normal
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne f.normal
      have hcminPos : 0 < cmin := by
        rw [show cmin = f.normal i₀ from hi₀]; exact hfPos i₀
      let k : ℚ := cmin⁻¹
      have hkPos : 0 < k := inv_pos.mpr hcminPos
      refine ⟨k • f.normal, k • fun p => f.weight p.1, fun s => ?_, fun i => ?_⟩
      · rw [smul_vecMul, smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_sub]
        rw [VASS.updateMatrixQ_eq, VASS.incidenceMatrixQ_eq]
        rw [← f.delta_eq_matrix A s]
        exact mul_nonpos_of_nonneg_of_nonpos hkPos.le (hfQRF.delta_nonpos s.2)
      · have hle : cmin ≤ f.normal i := Finset.inf'_le f.normal (Finset.mem_univ i)
        have h1 : k * cmin = 1 := inv_mul_cancel₀ hcminPos.ne'
        have h2 : k * cmin ≤ k * f.normal i := mul_le_mul_of_nonneg_left hle hkPos.le
        simpa [Pi.smul_apply, smul_eq_mul, h1] using h2
  · rintro ⟨yU, yF, hle, hge1⟩
    let g : LinearMapVASS d Q := ⟨yU, extendWeight A yF⟩
    have hgNonpos : ∀ s : A.transitions, g.delta s.1 ≤ 0 := fun s => by
      rw [linearMapVASS_delta_extendWeight]
      exact hle s
    let negs : Finset A.transitions := Finset.univ.filter fun s => g.delta s.1 < 0
    by_cases hne : negs.Nonempty
    · set m : ℚ := negs.sup' hne fun s => g.delta s.1
      obtain ⟨s₀, hs₀, hmEq⟩ := Finset.exists_mem_eq_sup' hne (fun s => g.delta s.1)
      have hmNeg : m < 0 := by
        rw [show m = g.delta s₀.1 from hmEq]; exact (Finset.mem_filter.mp hs₀).2
      have hposM : 0 < -m := by linarith
      let k : ℚ := 1 / (-m)
      have hkPos : 0 < k := div_pos zero_lt_one hposM
      let f : LinearMapVASS d Q := g.smul k
      refine ⟨f, ⟨fun i => mul_nonneg hkPos.le (le_trans zero_le_one (hge1 i)), fun s hs => ?_⟩,
        fun i => mul_pos hkPos (lt_of_lt_of_le zero_lt_one (hge1 i))⟩
      rcases lt_or_eq_of_le (hgNonpos ⟨s, hs⟩) with hlt | heq
      · left
        rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
        have hsMem : (⟨s, hs⟩ : A.transitions) ∈ negs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨s, hs⟩ : A.transitions), hlt⟩
        have hleM : g.delta s ≤ m :=
          Finset.le_sup' (f := fun x : A.transitions => g.delta x.1) hsMem
        have hcancel : k * (-m) = 1 := div_mul_cancel₀ 1 hposM.ne'
        have hmul : k * (-m) ≤ k * (-g.delta s) :=
          mul_le_mul_of_nonneg_left (by linarith) hkPos.le
        linarith
      · right
        rw [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_smul, heq, mul_zero]
    · refine ⟨g, ⟨fun i => le_trans zero_le_one (hge1 i), fun s hs => Or.inr ?_⟩,
        fun i => lt_of_lt_of_le zero_lt_one (hge1 i)⟩
      rcases lt_or_eq_of_le (hgNonpos ⟨s, hs⟩) with hlt | heq
      · exact absurd ⟨⟨s, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩ hne
      · exact heq

/-- Full `ε > 0` form of the positive-QRF LP equivalence (`main.tex:2101-2124`). -/
theorem exists_positive_qrf_iff_posQRFLP [DecidableEq Q] (A : VASS d Q) :
    (∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsPositive) ↔
      ∃ yU yF ε, 0 < ε ∧ posQRFLPFeasible A yU yF ε := by
  rw [exists_positive_qrf_iff_posQRFLP_one]
  constructor
  · rintro ⟨yU, yF, h⟩
    exact ⟨yU, yF, 1, zero_lt_one, h⟩
  · rintro ⟨yU, yF, ε, hε, hle, hge⟩
    refine ⟨ε⁻¹ • yU, ε⁻¹ • yF, fun s => ?_, fun i => ?_⟩
    · rw [smul_vecMul, smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) (hle s)
    · have h1 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
      have h2 := mul_le_mul_of_nonneg_left (hge i) (inv_nonneg.mpr hε.le)
      simpa [Pi.smul_apply, smul_eq_mul, h1] using h2

/-! ### Neutral-Transition SCCs and Lemma `lem:recursive-call-dimension` -/

private theorem sum_delta_list_nonpos {A : VASS d Q} {f : LinearMapVASS d Q} (hf : f.IsQRF A)
    (l : List (Transition d Q)) (hl : ∀ x ∈ l, x ∈ A.transitions) :
    (l.map f.delta).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hf.delta_nonpos (hl x List.mem_cons_self),
      ih fun y hy => hl y (List.mem_cons_of_mem x hy)]

/-- Every neutral transition of `A` lies inside some SCC of `(A.states, neutralTransitions A)`. -/
theorem mem_some_scc_of_mem_neutralTransitions {A : VASS d Q} {t : Transition d Q}
    (ht : t ∈ neutralTransitions A) :
    ∃ R ∈ sccsOf A.states (neutralTransitions A), t ∈ R.transitions := by
  classical
  have htA : t ∈ A.transitions := (mem_neutralTransitions.mp ht).1
  have hnotRank : ¬ ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsRanked t :=
    (mem_neutralTransitions.mp ht).2
  have hnotB : ¬ ∃ c w, conSysB A ⟨t, htA⟩ c w := fun hB =>
    hnotRank ((conSysB_iff_exists_qrf_ranked A ⟨t, htA⟩).mp hB)
  obtain ⟨μ, hU, hnn, hF, ht1⟩ :=
    (conSysA_iff_conSysAInt A ⟨t, htA⟩).mp
      ((exists_conSysA_iff_not_exists_conSysB A ⟨t, htA⟩).mpr hnotB)
  obtain ⟨M, hMeff, hMcnt⟩ := (solution_is_multicycle_iff A μ).mp ⟨hU, hnn, hF⟩
  have hcntPos : 1 ≤ multiCycleCountTrans M ⟨t, htA⟩ := by
    have := hMcnt ⟨t, htA⟩; omega
  obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
  have hfQRF : f.IsQRF A := ((isMaxRankedQRF_iff_ranked_eq A f).mp hfMax).1
  have hEdgeNeutral : ∀ γ ∈ M, ∀ e ∈ γ.1.edges, e ∈ neutralTransitions A := by
    intro γ hγM e heγ
    have hsumEq : ∀ M' : MultiCycle A,
        ∑ i : Fin d, f.normal i * (multiCycleEffect M' i : ℚ) =
          (M'.map fun γ' : SimpleCycle A => (γ'.1.edges.map f.delta).sum).sum := by
      intro M'
      induction M' using Multiset.induction_on with
      | empty => simp
      | cons γ' rest ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ← ih, LinearMapVASS.sum_delta_cycle f γ'.2.1]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [multiCycleEffect_cons, Pi.add_apply, Int.cast_add, mul_add]
    have hcycleNonpos : ∀ γ' : SimpleCycle A, (γ'.1.edges.map f.delta).sum ≤ 0 := fun γ' =>
      sum_delta_list_nonpos hfQRF γ'.1.edges γ'.1.edges_mem
    have htotalNN : 0 ≤ ∑ i : Fin d, f.normal i * (multiCycleEffect M i : ℚ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hfQRF.1 i) (by exact_mod_cast hMeff i)
    have hγSum0 : (γ.1.edges.map f.delta).sum = 0 := by
      obtain ⟨Mrest, hMsplit⟩ := Multiset.exists_cons_of_mem hγM
      have htotalEq := hsumEq M
      rw [hMsplit, Multiset.map_cons, Multiset.sum_cons] at htotalEq
      rw [hMsplit] at htotalNN
      have hrestNonpos : ∀ S : MultiCycle A,
          (S.map fun γ' : SimpleCycle A => (γ'.1.edges.map f.delta).sum).sum ≤ 0 := fun S => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons]
          linarith [hcycleNonpos a, ih]
      linarith [hcycleNonpos γ, hrestNonpos Mrest]
    have heDelta0 : f.delta e = 0 := by
      obtain ⟨l₁, l₂, hlSplit⟩ := List.append_of_mem heγ
      rw [hlSplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hγSum0
      have h1 := sum_delta_list_nonpos hfQRF l₁
        fun x hx => γ.1.edges_mem x (hlSplit ▸ List.mem_append_left _ hx)
      have h2 := sum_delta_list_nonpos hfQRF l₂
        fun x hx => γ.1.edges_mem x
          (hlSplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have he0 := hfQRF.delta_nonpos (γ.1.edges_mem e heγ)
      linarith
    exact (isMaxRankedQRF_neutral_iff hfMax (γ.1.edges_mem e heγ)).mp heDelta0
  have hexCyc : ∃ γ ∈ M, t ∈ γ.1.edges := by
    by_contra hall
    push Not at hall
    have h0 : multiCycleCountTrans M ⟨t, htA⟩ = 0 := by
      rw [multiCycleCountTrans_eq_sum]
      rw [Multiset.sum_eq_zero_iff]
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨γ, hγM, rfl⟩
      exact List.count_eq_zero.mpr (hall γ hγM)
    omega
  obtain ⟨γ, hγM, htγ⟩ := hexCyc
  have hγNeut : ∀ e ∈ γ.1.edges, e ∈ neutralTransitions A := hEdgeNeutral γ hγM
  have hpPos : PosReachesIn A.states (neutralTransitions A) γ.1.start γ.1.start :=
    ⟨γ.1.start_mem, γ.1.start_mem, γ.1.edges, γ.2.1.1,
      fun e he => ⟨hγNeut e he, A.src_mem e (γ.1.edges_mem e he), A.dst_mem e (γ.1.edges_mem e he)⟩,
      γ.1.chain, γ.2.1.2⟩
  let R := sccOfState A.states (neutralTransitions A) γ.1.start hpPos
  have hRmem : R ∈ sccsOf A.states (neutralTransitions A) :=
    mem_sccsOf_iff.mpr (sccOfState_isSCCOf hpPos)
  have hStartR : γ.1.start ∈ R.states :=
    (mem_sccOfState_states hpPos).mpr ⟨hpPos.1, hpPos, hpPos⟩
  have hEndR : γ.1.endState ∈ R.states := γ.2.1.2.symm ▸ hStartR
  exact ⟨R, hRmem, path_inside_scc_of_endpoints hRmem hγNeut hStartR hEndR t htγ⟩

theorem sccsOf_neutralTransitions_nonempty {A : VASS d Q}
    (hne : (neutralTransitions A).Nonempty) :
    (sccsOf A.states (neutralTransitions A)).Nonempty := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨R, hR, _⟩ := mem_some_scc_of_mem_neutralTransitions ht
  exact ⟨R, hR⟩

/-- **Lemma `lem:recursive-call-dimension`** (`main.tex:1095-1100`):
If `A` is strongly connected, `neutralTransitions A ≠ A.transitions`, and `A'` is an SCC of
`(A.states, neutralTransitions A)`, then `dim(cone(Inc(A'))) < dim(cone(Inc(A)))`. -/
theorem recursive_call_coneDim_lt {A A' : VASS d Q} (hSC : A.StronglyConnected)
    (hNotAll : neutralTransitions A ≠ A.transitions)
    (hA' : A' ∈ sccsOf A.states (neutralTransitions A)) :
    coneDim A'.incRealSet < coneDim A.incRealSet := by
  have hA'scc := mem_sccsOf_iff.mp hA'
  have hSub : A'.IsSubVASS A := ⟨hA'scc.1.1, hA'scc.1.2.trans (neutralTransitions_subset A)⟩
  have hSpanLe : Submodule.span ℝ A'.incRealSet ≤ Submodule.span ℝ A.incRealSet :=
    Submodule.span_mono hSub.incRealSet_subset
  obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
  have hall := (isMaxRankedQRF_iff_ranked_eq A f).mp hfMax
  have hexRank : ∃ t ∈ A.transitions, f.IsRanked t := by
    by_contra hno
    push Not at hno
    apply hNotAll
    apply Finset.Subset.antisymm (neutralTransitions_subset A)
    intro t ht
    rw [mem_neutralTransitions]
    exact ⟨ht, fun ⟨g, hgQRF, hgRank⟩ =>
      hno t ht ((hall.2 t ht).mpr (mem_rankableTransitions.mpr ⟨ht, g, hgQRF, hgRank⟩))⟩
  obtain ⟨t, htA, htRank⟩ := hexRank
  obtain ⟨γ, htγ⟩ := exists_simple_cycle_through_transition hSC htA
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i : Fin d, (f.normal i : ℝ) * x i
      map_add' := fun x y => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring }
  have hSpanKer : Submodule.span ℝ A'.incRealSet ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨v, ⟨π, hsimp, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hQ : ∑ i : Fin d, f.normal i * (π.effect i : ℚ) = 0 := by
      rw [← LinearMapVASS.sum_delta_cycle f hsimp.1]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨e, heπ, rfl⟩
      have heNeut : e ∈ neutralTransitions A := hA'scc.1.2 (π.edges_mem e heπ)
      exact (isMaxRankedQRF_neutral_iff hfMax (neutralTransitions_subset A heNeut)).mpr heNeut
    have hR := congrArg (Rat.cast : ℚ → ℝ) hQ
    simpa [φ, Rat.cast_sum] using hR
  have hγNeg : φ (fun i => (γ.1.effect i : ℝ)) < 0 := by
    have hQ : ∑ i : Fin d, f.normal i * (γ.1.effect i : ℚ) ≤ -1 := by
      rw [← LinearMapVASS.sum_delta_cycle f γ.2.1]
      obtain ⟨l₁, l₂, hlSplit⟩ := List.append_of_mem htγ
      rw [hlSplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have h1 := sum_delta_list_nonpos hall.1 l₁
        fun x hx => γ.1.edges_mem x (hlSplit ▸ List.mem_append_left _ hx)
      have h2 := sum_delta_list_nonpos hall.1 l₂
        fun x hx => γ.1.edges_mem x
          (hlSplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      rw [LinearMapVASS.isRanked_iff] at htRank
      linarith
    have hR : ((∑ i : Fin d, f.normal i * (γ.1.effect i : ℚ) : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hR' : φ (fun i => (γ.1.effect i : ℝ)) ≤ -1 := by
      simpa [φ, Rat.cast_sum] using hR
    linarith
  have hStrict : Submodule.span ℝ A'.incRealSet < Submodule.span ℝ A.incRealSet := by
    refine lt_of_le_of_ne hSpanLe fun hEq => ?_
    have hmem : (fun i => (γ.1.effect i : ℝ)) ∈ Submodule.span ℝ A'.incRealSet :=
      hEq ▸ Submodule.subset_span ⟨γ.1.effect, ⟨γ.1, γ.2, rfl⟩, rfl⟩
    have h0 : φ (fun i => (γ.1.effect i : ℝ)) = 0 := hSpanKer hmem
    linarith
  exact Submodule.finrank_lt_finrank_of_lt hStrict

/-- If `A` is strongly connected and has at least one rankable transition, then
`1 ≤ coneDim A.incRealSet`. -/
theorem one_le_coneDim_of_neutral_ne_all {A : VASS d Q} (hSC : A.StronglyConnected)
    (hNotAll : neutralTransitions A ≠ A.transitions) :
    1 ≤ coneDim A.incRealSet := by
  obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
  have hall := (isMaxRankedQRF_iff_ranked_eq A f).mp hfMax
  have hexRank : ∃ t ∈ A.transitions, f.IsRanked t := by
    by_contra hno
    push Not at hno
    apply hNotAll
    apply Finset.Subset.antisymm (neutralTransitions_subset A)
    intro t ht
    rw [mem_neutralTransitions]
    exact ⟨ht, fun ⟨g, hgQRF, hgRank⟩ =>
      hno t ht ((hall.2 t ht).mpr (mem_rankableTransitions.mpr ⟨ht, g, hgQRF, hgRank⟩))⟩
  obtain ⟨t, htA, htRank⟩ := hexRank
  obtain ⟨γ, htγ⟩ := exists_simple_cycle_through_transition hSC htA
  have hγNe : (fun i => (γ.1.effect i : ℝ)) ≠ 0 := by
    intro h0
    have hQ : ∑ i : Fin d, f.normal i * (γ.1.effect i : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (γ.1.effect i : ℝ) = 0 := congrFun h0 i
      have hiZ : γ.1.effect i = 0 := by exact_mod_cast hi
      simp [hiZ]
    rw [← LinearMapVASS.sum_delta_cycle f γ.2.1] at hQ
    obtain ⟨l₁, l₂, hlSplit⟩ := List.append_of_mem htγ
    rw [hlSplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hQ
    have h1 := sum_delta_list_nonpos hall.1 l₁
      fun x hx => γ.1.edges_mem x (hlSplit ▸ List.mem_append_left _ hx)
    have h2 := sum_delta_list_nonpos hall.1 l₂
      fun x hx => γ.1.edges_mem x
        (hlSplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    rw [LinearMapVASS.isRanked_iff] at htRank
    linarith
  have hlt : (⊥ : Submodule ℝ (Fin d → ℝ)) < Submodule.span ℝ A.incRealSet := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : (fun i => (γ.1.effect i : ℝ)) ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) :=
      hbot ▸ Submodule.subset_span ⟨γ.1.effect, ⟨γ.1, γ.2, rfl⟩, rfl⟩
    exact hγNe (by simpa using hmem)
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ A.incRealSet) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    simpa using this
  exact hpos

/-! ### Lemma `lem:goodQRF` (`main.tex:1292-1296, 2288-2305`) -/

/-- **Lemma `lem:goodQRF`** (`main.tex:1292-1296`):
Let `f` be a QRF for `A` maximizing the number of `f`-ranked transitions. Then for every vector
`v ∈ Inc(A)` with `c_f · v = 0`, there exists `w ∈ cone(Inc(A))` such that `v + w ≥ 0`. -/
theorem goodQRF_compensate {A : VASS d Q} {f : LinearMapVASS d Q}
    (hf : f.IsMaxRankedQRF A) {v : Fin d → ℤ} (hv : v ∈ A.incSet)
    (hzero : ∑ i : Fin d, f.normal i * (v i : ℚ) = 0) :
    ∃ w ∈ cone A.incRealSet, ∀ i : Fin d, 0 ≤ (v i : ℝ) + w i := by
  classical
  obtain ⟨γ, hγSimp, rfl⟩ := hv
  have hfQRF : f.IsQRF A := ((isMaxRankedQRF_iff_ranked_eq A f).mp hf).1
  have hEdgeNeut : ∀ e ∈ γ.edges, e ∈ neutralTransitions A := by
    intro e heγ
    have hsum0 : (γ.edges.map f.delta).sum = 0 := by
      rw [LinearMapVASS.sum_delta_cycle f hγSimp.1, hzero]
    obtain ⟨l₁, l₂, hlSplit⟩ := List.append_of_mem heγ
    rw [hlSplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum0
    have h1 := sum_delta_list_nonpos hfQRF l₁
      fun x hx => γ.edges_mem x (hlSplit ▸ List.mem_append_left _ hx)
    have h2 := sum_delta_list_nonpos hfQRF l₂
      fun x hx => γ.edges_mem x
        (hlSplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have he0 := hfQRF.delta_nonpos (γ.edges_mem e heγ)
    have hdelta0 : f.delta e = 0 := by linarith
    exact (isMaxRankedQRF_neutral_iff hf (γ.edges_mem e heγ)).mp hdelta0
  let E : Finset A.transitions := Finset.univ.filter fun t => t.1 ∈ γ.edges
  have hEx : ∀ t : E, ∃ M : MultiCycle A,
      (∀ i, 0 ≤ multiCycleEffect M i) ∧ 1 ≤ multiCycleCountTrans M t.1 := by
    intro t
    have htNeut : t.1.1 ∈ neutralTransitions A :=
      hEdgeNeut t.1.1 (Finset.mem_filter.mp t.2).2
    have hnotB : ¬ ∃ c w, conSysB A t.1 c w := fun hB =>
      (mem_neutralTransitions.mp htNeut).2 ((conSysB_iff_exists_qrf_ranked A t.1).mp hB)
    obtain ⟨μ, hU, hnn, hF, ht1⟩ :=
      (conSysA_iff_conSysAInt A t.1).mp
        ((exists_conSysA_iff_not_exists_conSysB A t.1).mpr hnotB)
    obtain ⟨M, hMeff, hMcnt⟩ := (solution_is_multicycle_iff A μ).mp ⟨hU, hnn, hF⟩
    exact ⟨M, hMeff, by have := hMcnt t.1; omega⟩
  choose Mt hMtEff hMtCnt using hEx
  let M : MultiCycle A := ∑ t : E, Mt t
  have hMeff : ∀ i : Fin d, 0 ≤ multiCycleEffect M i := fun i => by
    have hfold : ∀ s : Finset E, 0 ≤ multiCycleEffect (∑ t ∈ s, Mt t) i := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, multiCycleEffect_add, Pi.add_apply]
        exact add_nonneg (hMtEff a i) ih
    exact hfold Finset.univ
  have hγCountLe : ∀ t : A.transitions, γ.countTrans t ≤ multiCycleCountTrans M t := by
    intro t
    by_cases ht : t.1 ∈ γ.edges
    · have hnd : γ.edges.Nodup := List.Nodup.of_map Transition.src hγSimp.2
      have hle1 : γ.countTrans t ≤ 1 := List.nodup_iff_count_le_one.mp hnd t.1
      have htE : t ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      have hsplit : M = Mt ⟨t, htE⟩ + ∑ s ∈ Finset.univ.erase (⟨t, htE⟩ : E), Mt s :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, htE⟩ : E))).symm
      rw [hsplit, multiCycleCountTrans_add]
      have h1 : 1 ≤ multiCycleCountTrans (Mt ⟨t, htE⟩) t := hMtCnt ⟨t, htE⟩
      omega
    · have h0 : γ.countTrans t = 0 := List.count_eq_zero.mpr ht
      omega
  let μ' : A.transitions → ℕ := fun t => multiCycleCountTrans M t - γ.countTrans t
  have hAdd : (fun t => (multiCycleCountTrans M t : ℤ)) =
      (fun t => (γ.countTrans t : ℤ)) + (fun t => (μ' t : ℤ)) := by
    funext t
    have hle := hγCountLe t
    simp only [Pi.add_apply, μ']
    omega
  have hF' : A.incidenceMatrix *ᵥ (fun t => (μ' t : ℤ)) = 0 := by
    have hFM := mulVec_incidenceMatrix_multiCycle M
    rw [hAdd, Matrix.mulVec_add, γ.mulVec_incidenceMatrix_countTrans_of_isCycle hγSimp.1,
      zero_add] at hFM
    exact hFM
  obtain ⟨M', _, hM'eff, _⟩ := exists_multicycle_of_incidence_zero A μ' hF'
  refine ⟨fun i => (multiCycleEffect M' i : ℝ), multiCycleEffect_mem_cone M', fun i => ?_⟩
  have hEffAdd : multiCycleEffect M = γ.effect + multiCycleEffect M' := by
    rw [← mulVec_updateMatrix_multiCycle M, hAdd, Matrix.mulVec_add,
      γ.mulVec_updateMatrix_countTrans, hM'eff]
  have hi := congrFun hEffAdd i
  simp only [Pi.add_apply] at hi
  have hnn : 0 ≤ γ.effect i + multiCycleEffect M' i := hi ▸ hMeff i
  change (0 : ℝ) ≤ (γ.effect i : ℝ) + (multiCycleEffect M' i : ℝ)
  exact_mod_cast hnn

end Papers.arxiv_1804_10985

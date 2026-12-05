module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Defs
public import Papers.toc_v014a016.Circuits
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BranchingProgramDeterminant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Variable-Injective Projections Between `IMM` and `Det`

This module constructs the layered variable-distinct algebraic branching program for `IMM_{n, d}`
and establishes variable-injective projections from `(genericMatrix K M).det` to `imm K n d`
and from `imm K n d` to `imm K n d'` (`d' ≤ d`), used in Theorem 1.4, Corollary 1.5, Theorem 1.7,
and Corollary 1.8.

## Main results

* `Papers.toc_v014a016.imm_restrict_le`: `IMM_{n, d'}` is a `0`/`1`-restriction of `IMM_{n, d}`.
* `Papers.toc_v014a016.MultiRABP.exists_projection_det`: variable-distinct ABPs project from
  `Det_M` injectively on surviving variables.
* `Papers.toc_v014a016.imm_is_injective_projection_det`: `IMM_{n, d}` projects injectively
  from `Det_M` for `M ≥ (d - 1) * n + 1`.
* `Papers.toc_v014a016.det_genericMatrix_ne_zero`: `(genericMatrix K n).det ≠ 0`.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

section IMMRestrict

variable {K : Type*}

/-- `IMM_{n, d'}` is a variable-injective `0`/`1`-restriction of `IMM_{n, d}` whenever `d' ≤ d`
(setting layers `d', ..., d - 1` to the identity matrix). -/
theorem imm_restrict_le [CommSemiring K] {n d' d : ℕ} [NeZero n] (hd : d' ≤ d) :
    ∃ ρ : (Fin d × Fin n × Fin n) → (Fin d' × Fin n × Fin n) ⊕ Bool,
      (∀ u₁ u₂ v, ρ u₁ = Sum.inl v → ρ u₂ = Sum.inl v → u₁ = u₂) ∧
      projection (DepthFourCircuit.boolToConst K ρ) (imm K n d) = imm K n d' := by
  classical
  let ρ : (Fin d × Fin n × Fin n) → (Fin d' × Fin n × Fin n) ⊕ Bool := fun ⟨l, a, b⟩ ↦
    if h : l.val < d' then Sum.inl (⟨l.val, h⟩, a, b)
    else Sum.inr (decide (a = b))
  refine ⟨ρ, ?_, ?_⟩
  · intro ⟨l₁, a₁, b₁⟩ ⟨l₂, a₂, b₂⟩ ⟨l, a, b⟩ h1 h2
    simp only [ρ] at h1 h2
    by_cases hl1 : l₁.val < d'
    · simp only [hl1, ↓reduceDIte] at h1
      by_cases hl2 : l₂.val < d'
      · simp only [hl2, ↓reduceDIte] at h2
        simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h1 h2
        rcases h1 with ⟨hl1', ha1, hb1⟩
        rcases h2 with ⟨hl2', ha2, hb2⟩
        exact Prod.ext (Fin.ext (hl1'.trans hl2'.symm))
          (Prod.ext (Fin.ext (ha1.trans ha2.symm)) (Fin.ext (hb1.trans hb2.symm)))
      · simp only [hl2, ↓reduceDIte] at h2
        exact absurd h2 (by simp)
    · simp only [hl1, ↓reduceDIte] at h1
      exact absurd h1 (by simp)
  · -- Matrix product calculation: layers `< d'` map to `immMatrix K n d'`, rest map to `1`.
    let φ := projection (DepthFourCircuit.boolToConst K ρ)
    change (φ.mapMatrix (List.ofFn (immMatrix K n d)).prod) 0 0 =
      (List.ofFn (immMatrix K n d')).prod 0 0
    rw [map_list_prod, List.map_ofFn]
    have hmat : ∀ i : Fin d,
        φ.mapMatrix (immMatrix K n d i) =
          if h : i.val < d' then immMatrix K n d' ⟨i.val, h⟩ else 1 := fun i ↦ by
      ext a b
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
        φ, projection_X, DepthFourCircuit.boolToConst_apply, ρ]
      split_ifs with hi
      · simp
      · by_cases hab : a = b
        · simp [hab, Matrix.one_apply]
        · simp [hab]
    have hsplit : (List.ofFn fun i : Fin d ↦ φ.mapMatrix (immMatrix K n d i)) =
        (List.ofFn (immMatrix K n d')) ++
          List.replicate (d - d') (1 : Matrix (Fin n) (Fin n) _) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn, hmat ⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩]
        by_cases hid : i < d'
        · simp only [hid, ↓reduceDIte]
          rw [List.getElem_append_left (by simp [hid]), List.getElem_ofFn]
        · simp only [hid, ↓reduceDIte]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    rw [show (φ.mapMatrix ∘ immMatrix K n d) = fun i ↦ φ.mapMatrix (immMatrix K n d i) from rfl,
      hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one]

end IMMRestrict

/-! ### Variable-Injective Projection of `IMM_{n, d}` from `Det_M` -/

section IMMFromDet

variable {K : Type*}

/-- Any `MultiRABP` whose variable-labeled edges use pairwise distinct variables is a
variable-injective projection of `(genericMatrix K M).det` for every `M ≥ P.numInner + 1`. -/
theorem MultiRABP.exists_projection_det [CommRing K] {σ : Type*}
    (P : MultiRABP K σ) {M : ℕ} (hM : P.numInner + 1 ≤ M)
    (hinj : ∀ u₁ w₁ u₂ w₂ v,
      P.edge u₁ w₁ = some (Sum.inl v) → P.edge u₂ w₂ = some (Sum.inl v) →
        u₁ = u₂ ∧ w₁ = w₂) :
    ∃ ρ : Fin (M * M) → σ ⊕ K,
      (∀ x₁ x₂ v, ρ x₁ = Sum.inl v → ρ x₂ = Sum.inl v → x₁ = x₂) ∧
      projection ρ ((genericMatrix K M).det) = P.polynomial := by
  classical
  set m : ℕ := P.numInner + 1
  -- Construct the `M × M` entry specification `E`: upper-left `m × m` block is `(N - 1)` submatrix,
  -- lower-right `(M - m) × (M - m)` block is identity `1`.
  let E : Fin M → Fin M → σ ⊕ K := fun i j ↦
    if h : i.val < m ∧ j.val < m then
      let u : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt h.1⟩
      let w : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ h.2⟩
      if u = w then Sum.inr (-1)
      else match P.edge u w with
        | none => Sum.inr 0
        | some (Sum.inl v) => Sum.inl v
        | some (Sum.inr c) => Sum.inr c
    else if i = j then Sum.inr 1 else Sum.inr 0
  let ρ : Fin (M * M) → σ ⊕ K := fun idx ↦
    E (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  refine ⟨ρ, ?_, ?_⟩
  · -- Injectivity on surviving variables
    intro x₁ x₂ v h1 h2
    have hE : ∀ i j : Fin M, E i j = Sum.inl v →
        ∃ (hi : i.val < m) (hj : j.val < m),
          P.edge ⟨i.val, Nat.lt_succ_of_lt hi⟩ ⟨j.val + 1, Nat.succ_lt_succ hj⟩ =
            some (Sum.inl v) := by
      intro i j hij
      dsimp only [E] at hij
      by_cases h : i.val < m ∧ j.val < m
      · rw [dite_eq_left_of_eq_true (eq_true h)] at hij
        by_cases huw : (⟨i.val, Nat.lt_succ_of_lt h.1⟩ : Fin (m + 1)) =
            ⟨j.val + 1, Nat.succ_lt_succ h.2⟩
        · simp only [huw, ↓reduceIte] at hij
          exact absurd hij (by simp)
        · simp only [huw, ↓reduceIte] at hij
          cases hpe : P.edge ⟨i.val, Nat.lt_succ_of_lt h.1⟩ ⟨j.val + 1, Nat.succ_lt_succ h.2⟩ with
          | none => simp [hpe] at hij
          | some s =>
            cases s with
            | inl v' =>
              simp only [hpe, Sum.inl.injEq] at hij
              subst hij
              exact ⟨h.1, h.2, hpe⟩
            | inr c => simp [hpe] at hij
      · rw [dite_eq_right_of_eq_false (eq_false h)] at hij
        split_ifs at hij
    obtain ⟨hi1, hj1, he1⟩ := hE _ _ h1
    obtain ⟨hi2, hj2, he2⟩ := hE _ _ h2
    obtain ⟨hu, hw⟩ := hinj _ _ _ _ v he1 he2
    have hi_eq : (finProdFinEquiv.symm x₁).1 = (finProdFinEquiv.symm x₂).1 :=
      Fin.ext (congrArg (fun x : Fin (m + 1) ↦ x.val) hu)
    have hj_eq : (finProdFinEquiv.symm x₁).2 = (finProdFinEquiv.symm x₂).2 :=
      Fin.ext (Nat.succ.inj (congrArg (fun x : Fin (m + 1) ↦ x.val) hw))
    have hpair : finProdFinEquiv.symm x₁ = finProdFinEquiv.symm x₂ := Prod.ext hi_eq hj_eq
    exact finProdFinEquiv.symm.injective hpair
  · -- Determinant evaluation via `Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul`
    have hstrict : ∀ u w : Fin (m + 1), w ≤ u → P.adjMatrix u w = 0 := fun u w hwu ↦ by
      rw [MultiRABP.adjMatrix_apply, P.strict_upper u w hwu]
    have hdet_P : P.polynomial = ((P.adjMatrix - 1).submatrix Fin.castSucc Fin.succ).det := by
      rw [MultiRABP.polynomial_eq_pathSum_last]
      exact Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul P.adjMatrix hstrict P.pathSum_eq
    rw [hdet_P]
    let B : Matrix (Fin M) (Fin M) (MvPolynomial σ K) :=
      (genericMatrix K M).map (projection ρ)
    have hproj_det : projection ρ ((genericMatrix K M).det) = B.det :=
      RingHom.map_det (projection ρ).toRingHom (genericMatrix K M)
    rw [hproj_det]
    -- Reindex `B` as `fromBlocks A 0 0 1` where `A = (P.adjMatrix - 1).submatrix castSucc succ`.
    let e : Fin m ⊕ Fin (M - m) ≃ Fin M :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hM))
    have hB_entry : ∀ i j : Fin M, B i j = Sum.elim X C (E i j) := by
      intro i j
      simp only [B, Matrix.map_apply, genericMatrix_eq_map_rename, Matrix.mvPolynomialX,
        Matrix.of_apply, rename_X, projection_X, ρ, Equiv.symm_apply_apply]
    have hreindex : B.reindex e.symm e.symm =
        Matrix.fromBlocks ((P.adjMatrix - 1).submatrix Fin.castSucc Fin.succ) 0 0 1 := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₁, hB_entry]
          have hei : (e (Sum.inl i)).val = i.val := by simp [e]
          have hej : (e (Sum.inl j)).val = j.val := by simp [e]
          have hlt : (e (Sum.inl i)).val < m ∧ (e (Sum.inl j)).val < m :=
            ⟨hei.symm ▸ i.isLt, hej.symm ▸ j.isLt⟩
          have hE_ij : E (e (Sum.inl i)) (e (Sum.inl j)) =
              if Fin.castSucc i = Fin.succ j then Sum.inr (-1)
              else match P.edge (Fin.castSucc i) (Fin.succ j) with
                | none => Sum.inr 0
                | some (Sum.inl v) => Sum.inl v
                | some (Sum.inr c) => Sum.inr c := by
            dsimp only [E]
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            have hu_eq : (⟨(e (Sum.inl i)).val, Nat.lt_succ_of_lt hlt.1⟩ : Fin (m + 1)) =
                Fin.castSucc i := Fin.ext hei
            have hw_eq : (⟨(e (Sum.inl j)).val + 1, Nat.succ_lt_succ hlt.2⟩ : Fin (m + 1)) =
                Fin.succ j := Fin.ext (by simp [hej])
            rw [hu_eq, hw_eq]
          rw [hE_ij]
          simp only [Matrix.sub_apply, Matrix.one_apply]
          by_cases huw : Fin.castSucc i = Fin.succ j
          · simp only [huw, ↓reduceIte, Sum.elim_inr, hstrict j.succ j.succ le_rfl, zero_sub,
              map_neg, map_one]
          · simp only [huw, ↓reduceIte, sub_zero, MultiRABP.adjMatrix_apply]
            cases P.edge (Fin.castSucc i) (Fin.succ j) with
            | none => simp
            | some s => cases s <;> simp
        | inr j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hB_entry]
          have hlt : ¬ ((e (Sum.inl i)).val < m ∧ (e (Sum.inr j)).val < m) := by simp [e]
          have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h ↦ by
            have := e.injective h; simp at this
          dsimp only [E]
          rw [dite_eq_right_of_eq_false (eq_false hlt)]
          simp [hne]
      | inr i =>
        cases y with
        | inl j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hB_entry]
          have hlt : ¬ ((e (Sum.inr i)).val < m ∧ (e (Sum.inl j)).val < m) := by simp [e]
          have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun h ↦ by
            have := e.injective h; simp at this
          dsimp only [E]
          rw [dite_eq_right_of_eq_false (eq_false hlt)]
          simp [hne]
        | inr j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hB_entry]
          have hlt : ¬ ((e (Sum.inr i)).val < m ∧ (e (Sum.inr j)).val < m) := by simp [e]
          dsimp only [E]
          rw [dite_eq_right_of_eq_false (eq_false hlt)]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := fun h ↦
              hij (Sum.inr.inj (e.injective h))
            simp [hij, hne]
    rw [← Matrix.det_reindex_self e.symm B, hreindex, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]

/-- The layered variable-distinct algebraic branching program computing `IMM_{n, d}` for
`1 ≤ d` and `[NeZero n]`, using `(d - 1) * n` internal vertices. -/
def immABP (K : Type*) (n d : ℕ) [NeZero n] (hd : 1 ≤ d) :
    MultiRABP K (Fin d × Fin n × Fin n) where
  numInner := n * (d - 1)
  edge u w :=
    if hd1 : d = 1 then
      if u.val = 0 ∧ w.val = 1 then some (Sum.inl (⟨0, hd⟩, 0, 0)) else none
    else
      if hu0 : u.val = 0 then
        if hw : 1 ≤ w.val ∧ w.val < 1 + n then
          some (Sum.inl (⟨0, hd⟩, 0, ⟨w.val - 1, by omega⟩))
        else none
      else if hmid : 1 ≤ u.val ∧ u.val ≤ (d - 1) * n then
        if hwmid : 1 ≤ w.val ∧ w.val ≤ (d - 1) * n then
          if ht : (w.val - 1) / n = (u.val - 1) / n + 1 then
            have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
            have htu : (u.val - 1) / n + 1 < d - 1 := by
              have hlt : (w.val - 1) / n < d - 1 := by
                rw [Nat.div_lt_iff_lt_mul hn_pos]
                omega
              omega
            some (Sum.inl (⟨(u.val - 1) / n + 1, by omega⟩,
              ⟨(u.val - 1) % n, Nat.mod_lt _ hn_pos⟩,
              ⟨(w.val - 1) % n, Nat.mod_lt _ hn_pos⟩))
          else none
        else if hwsink : w.val = (d - 1) * n + 1 ∧ (u.val - 1) / n = d - 2 then
          have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
          some (Sum.inl (⟨d - 1, by omega⟩, ⟨(u.val - 1) % n, Nat.mod_lt _ hn_pos⟩, 0))
        else none
      else none
  strict_upper u w hwu := by
    have hle : w.val ≤ u.val := hwu
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    split_ifs with hd1 h1 hu0 hw hmid hwmid ht hwsink
    · omega
    · rfl
    · omega
    · rfl
    · exfalso
      have hdiv_le : (w.val - 1) / n ≤ (u.val - 1) / n := Nat.div_le_div_right (by omega)
      omega
    · rfl
    · omega
    · rfl
    · rfl

/-- Distinct edges of `immABP` carry distinct variables of `IMM_{n, d}`. -/
theorem immABP_edge_inj (K : Type*) (n d : ℕ) [NeZero n] (hd : 1 ≤ d) :
    ∀ u₁ w₁ u₂ w₂ v,
      (immABP K n d hd).edge u₁ w₁ = some (Sum.inl v) →
      (immABP K n d hd).edge u₂ w₂ = some (Sum.inl v) →
      u₁ = u₂ ∧ w₁ = w₂ := by
  intro u₁ w₁ u₂ w₂ v h1 h2
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hd1 : d = 1
  · simp only [immABP, hd1, ↓reduceDIte] at h1 h2
    by_cases ha1 : u₁.val = 0 ∧ w₁.val = 1
    · by_cases ha2 : u₂.val = 0 ∧ w₂.val = 1
      · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · simp only [ha2, ↓reduceIte] at h2; exact absurd h2 (by simp)
    · simp only [ha1, ↓reduceIte] at h1; exact absurd h1 (by simp)
  · have hdecode : ∀ u w : Fin ((immABP K n d hd).numInner + 2),
        (immABP K n d hd).edge u w = some (Sum.inl v) →
        (v.1.val = 0 ∧ u.val = 0 ∧ w.val = 1 + v.2.2.val) ∨
        (1 ≤ v.1.val ∧ v.1.val < d - 1 ∧
          u.val = 1 + (v.1.val - 1) * n + v.2.1.val ∧
          w.val = 1 + v.1.val * n + v.2.2.val) ∨
        (v.1.val = d - 1 ∧ u.val = 1 + (d - 2) * n + v.2.1.val ∧
          w.val = (d - 1) * n + 1) := by
      intro u w h
      simp only [immABP, hd1, ↓reduceDIte] at h
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceDIte] at h
        by_cases hw : 1 ≤ w.val ∧ w.val < 1 + n
        · rw [dite_eq_left_of_eq_true (eq_true hw)] at h
          have hv := Sum.inl.inj (Option.some.inj h)
          left
          refine ⟨by rw [← hv], hu0, ?_⟩
          have hb : v.2.2.val = w.val - 1 := by rw [← hv]
          omega
        · rw [dite_eq_right_of_eq_false (eq_false hw)] at h
          exact absurd h (by simp)
      · simp only [hu0, ↓reduceDIte] at h
        by_cases hmid : 1 ≤ u.val ∧ u.val ≤ (d - 1) * n
        · rw [dite_eq_left_of_eq_true (eq_true hmid)] at h
          by_cases hwmid : 1 ≤ w.val ∧ w.val ≤ (d - 1) * n
          · rw [dite_eq_left_of_eq_true (eq_true hwmid)] at h
            by_cases ht : (w.val - 1) / n = (u.val - 1) / n + 1
            · rw [dite_eq_left_of_eq_true (eq_true ht)] at h
              have hv := Sum.inl.inj (Option.some.inj h)
              right; left
              have hlt : (w.val - 1) / n < d - 1 := by
                rw [Nat.div_lt_iff_lt_mul hn_pos]; omega
              have hl : v.1.val = (u.val - 1) / n + 1 := by rw [← hv]
              have ha : v.2.1.val = (u.val - 1) % n := by rw [← hv]
              have hb : v.2.2.val = (w.val - 1) % n := by rw [← hv]
              have hu_dm : (u.val - 1) / n * n + (u.val - 1) % n = u.val - 1 := by
                rw [mul_comm]; exact Nat.div_add_mod (u.val - 1) n
              have hw_dm : (w.val - 1) / n * n + (w.val - 1) % n = w.val - 1 := by
                rw [mul_comm]; exact Nat.div_add_mod (w.val - 1) n
              refine ⟨by rw [hl]; exact Nat.le_add_left 1 _, by rw [hl, ← ht]; exact hlt, ?_, ?_⟩
              · rw [hl, ha, Nat.add_sub_cancel]; omega
              · rw [hl, hb, ← ht]; omega
            · rw [dite_eq_right_of_eq_false (eq_false ht)] at h
              exact absurd h (by simp)
          · rw [dite_eq_right_of_eq_false (eq_false hwmid)] at h
            by_cases hwsink : w.val = (d - 1) * n + 1 ∧ (u.val - 1) / n = d - 2
            · rw [dite_eq_left_of_eq_true (eq_true hwsink)] at h
              have hv := Sum.inl.inj (Option.some.inj h)
              right; right
              have hl : v.1.val = d - 1 := by rw [← hv]
              have ha : v.2.1.val = (u.val - 1) % n := by rw [← hv]
              have hu_dm : (u.val - 1) / n * n + (u.val - 1) % n = u.val - 1 := by
                rw [mul_comm]; exact Nat.div_add_mod (u.val - 1) n
              rw [hwsink.2] at hu_dm
              refine ⟨hl, ?_, hwsink.1⟩
              rw [ha]; omega
            · rw [dite_eq_right_of_eq_false (eq_false hwsink)] at h
              exact absurd h (by simp)
        · rw [dite_eq_right_of_eq_false (eq_false hmid)] at h
          exact absurd h (by simp)
    rcases hdecode u₁ w₁ h1 with ⟨hv0, hu1, hw1⟩ | ⟨hv1, hv2, hu1, hw1⟩ | ⟨hvd, hu1, hw1⟩ <;>
      rcases hdecode u₂ w₂ h2 with ⟨hv0', hu2, hw2⟩ | ⟨hv1', hv2', hu2, hw2⟩ | ⟨hvd', hu2, hw2⟩
    · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · omega
    · omega
    · omega
    · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · omega
    · omega
    · omega
    · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- `immABP K n d hd` computes `imm K n d`. -/
theorem immABP_polynomial [CommRing K] (n d : ℕ) [NeZero n] (hd : 1 ≤ d) :
    (immABP K n d hd).polynomial = imm K n d := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let P := immABP K n d hd
  let pref : ∀ m ≤ d, Matrix (Fin n) (Fin n) (MvPolynomial (Fin d × Fin n × Fin n) K) :=
    fun m hm ↦ (List.ofFn fun i : Fin m ↦
      immMatrix K n d ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).prod
  have hpref_succ : ∀ m (hm : m + 1 ≤ d),
      pref (m + 1) hm = pref m (Nat.le_of_succ_le hm) * immMatrix K n d ⟨m, hm⟩ := by
    intro m hm
    simp only [pref, List.ofFn_succ', List.prod_concat]
    rfl
  have hpref_congr : ∀ {m₁ m₂} (h₁ : m₁ ≤ d) (h₂ : m₂ ≤ d), m₁ = m₂ → pref m₁ h₁ = pref m₂ h₂ := by
    rintro m _ h₁ h₂ rfl
    rfl
  by_cases hd1 : d = 1
  · subst hd1
    let P1 := immABP K n 1 hd
    have hnum1 : P1.numInner = 0 := rfl
    let sink1 : Fin (P1.numInner + 2) := Fin.last (P1.numInner + 1)
    rw [MultiRABP.polynomial_eq_pathSum_last]
    have hpath := congrFun P1.pathSum_eq sink1
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct] at hpath
    have hne : sink1 ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp [sink1, hnum1] at hv
    rw [Pi.single_eq_of_ne hne, zero_add] at hpath
    have hsum2 : ∑ u : Fin (P1.numInner + 2), P1.pathSum u * P1.adjMatrix u sink1 =
        P1.pathSum 0 * P1.adjMatrix 0 sink1 + P1.pathSum sink1 * P1.adjMatrix sink1 sink1 :=
      Fin.sum_univ_two (fun u : Fin 2 ↦ P1.pathSum u * P1.adjMatrix u sink1)
    rw [hsum2] at hpath
    have hp0 : P1.pathSum 0 = 1 := MultiRABP.pathSum_zero P1
    have ha01 : P1.adjMatrix 0 sink1 = X (⟨0, hd⟩, 0, 0) := by
      rw [MultiRABP.adjMatrix_apply]; simp [P1, immABP, sink1]
    have ha11 : P1.adjMatrix sink1 sink1 = 0 := by
      rw [MultiRABP.adjMatrix_apply, P1.strict_upper sink1 sink1 le_rfl]
    change P1.pathSum sink1 = _
    rw [hpath, hp0, ha01, ha11, one_mul, mul_zero, add_zero]
    simp [imm, immMatrix]
  · -- `d ≥ 2`: prove layer-by-layer that `pathSum (1 + t * n + a) = pref (t + 1) _ 0 a`.
    have hd2 : 2 ≤ d := by omega
    have hPnum : P.numInner = (d - 1) * n := mul_comm n (d - 1)
    have hlayer : ∀ t (ht : t < d - 1) (a : Fin n),
        P.pathSum ⟨1 + t * n + a.val, by
          have : t * n + a.val < (d - 1) * n := by
            calc t * n + a.val < t * n + n := Nat.add_lt_add_left a.isLt _
              _ = (t + 1) * n := by ring
              _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
          rw [hPnum]; omega⟩ = pref (t + 1) (by omega) 0 a := by
      intro t
      induction t with
      | zero =>
        intro ht a
        have hlt : 1 + 0 * n + a.val < P.numInner + 2 := by
          have : a.val < (d - 1) * n := by
            calc a.val < n := a.isLt
              _ = 1 * n := (one_mul n).symm
              _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
          rw [hPnum]; omega
        let w : Fin (P.numInner + 2) := ⟨1 + 0 * n + a.val, hlt⟩
        have hq := congrArg (fun q ↦ q w) P.pathSum_eq
        have hwne : w ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [w] at hv; rw [Fin.val_zero] at hv; omega
        simp only [Pi.add_apply, Pi.single_eq_of_ne hwne, zero_add, Matrix.vecMul,
          dotProduct] at hq
        change P.pathSum w = _
        rw [hq, Finset.sum_eq_single (0 : Fin (P.numInner + 2))]
        · have hp0 : P.pathSum 0 = 1 := MultiRABP.pathSum_zero P
          have ha0w : P.adjMatrix 0 w = X (⟨0, hd⟩, 0, a) := by
            have hwa : 1 ≤ w.val ∧ w.val < 1 + n := by dsimp only [w]; omega
            rw [MultiRABP.adjMatrix_apply]
            simp only [P, immABP, hd1, ↓reduceDIte, Fin.val_zero]
            rw [dite_eq_left_of_eq_true (eq_true hwa)]
            ext; simp [w]
          rw [hp0, one_mul, ha0w]
          simp [pref, immMatrix]
        · intro u _ hu0
          have hu_pos : 1 ≤ u.val := Nat.pos_of_ne_zero (fun h ↦ hu0 (Fin.ext h))
          have hzero : P.adjMatrix u w = 0 := by
            have hdiv_w : (w.val - 1) / n = 0 := Nat.div_eq_of_lt (by dsimp only [w]; omega)
            have hne_sink : w.val ≠ (d - 1) * n + 1 := by
              have : 1 * n ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
              dsimp only [w]; omega
            have hu0' : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
            rw [MultiRABP.adjMatrix_apply]
            simp only [P, immABP, hd1, ↓reduceDIte, hu0']
            by_cases hmid : 1 ≤ u.val ∧ u.val ≤ (d - 1) * n
            · rw [dite_eq_left_of_eq_true (eq_true hmid)]
              by_cases hwmid : 1 ≤ w.val ∧ w.val ≤ (d - 1) * n
              · rw [dite_eq_left_of_eq_true (eq_true hwmid)]
                have hne_div : (w.val - 1) / n ≠ (u.val - 1) / n + 1 := by
                  rw [hdiv_w]; exact (Nat.succ_ne_zero _).symm
                rw [dite_eq_right_of_eq_false (eq_false hne_div)]
              · rw [dite_eq_right_of_eq_false (eq_false hwmid)]
                have hns : ¬ (w.val = (d - 1) * n + 1 ∧ (u.val - 1) / n = d - 2) :=
                  fun h ↦ hne_sink h.1
                rw [dite_eq_right_of_eq_false (eq_false hns)]
            · rw [dite_eq_right_of_eq_false (eq_false hmid)]
          rw [hzero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ t ih =>
        intro ht a
        have hlt : 1 + (t + 1) * n + a.val < P.numInner + 2 := by
          have : (t + 1) * n + a.val < (d - 1) * n := by
            calc (t + 1) * n + a.val < (t + 1) * n + n := Nat.add_lt_add_left a.isLt _
              _ = (t + 2) * n := by ring
              _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
          rw [hPnum]; omega
        let w : Fin (P.numInner + 2) := ⟨1 + (t + 1) * n + a.val, hlt⟩
        have hq := congrArg (fun q ↦ q w) P.pathSum_eq
        have hwne : w ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [w] at hv; rw [Fin.val_zero] at hv; omega
        simp only [Pi.add_apply, Pi.single_eq_of_ne hwne, zero_add, Matrix.vecMul,
          dotProduct] at hq
        change P.pathSum w = _
        rw [hq, hpref_succ (t + 1) (by omega), Matrix.mul_apply]
        -- Only vertices `u = 1 + t * n + c` (`c : Fin n`) have nonzero edges to `w`.
        have hdiv_w : (w.val - 1) / n = t + 1 := by
          have : w.val - 1 = a.val + n * (t + 1) := by
            dsimp only [w]
            rw [show 1 + (t + 1) * n + a.val - 1 = (t + 1) * n + a.val by omega]
            ring
          rw [this, Nat.add_mul_div_left _ _ hn_pos, Nat.div_eq_of_lt a.isLt, zero_add]
        have hmod_w : (w.val - 1) % n = a.val := by
          have : w.val - 1 = a.val + n * (t + 1) := by
            dsimp only [w]
            rw [show 1 + (t + 1) * n + a.val - 1 = (t + 1) * n + a.val by omega]
            ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        let prevV : Fin n → Fin (P.numInner + 2) := fun c ↦
          ⟨1 + t * n + c.val, by
            have : t * n + c.val < (d - 1) * n := by
              calc t * n + c.val < t * n + n := Nat.add_lt_add_left c.isLt _
                _ = (t + 1) * n := by ring
                _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
            rw [hPnum]; omega⟩
        have hprev_inj : Function.Injective prevV := fun c₁ c₂ h ↦ by
          have hv := congrArg Fin.val h; dsimp only [prevV] at hv; exact Fin.ext (by omega)
        have hzero_out : ∀ u : Fin (P.numInner + 2),
            u ∉ Finset.univ.image prevV → P.adjMatrix u w = 0 := by
          intro u hu
          rw [MultiRABP.adjMatrix_apply]
          simp only [P, immABP, hd1, ↓reduceDIte]
          have hw_ge : ¬ (1 ≤ w.val ∧ w.val < 1 + n) := by
            intro h; dsimp only [w] at h; nlinarith
          have hw_mid : 1 ≤ w.val ∧ w.val ≤ (d - 1) * n := by
            have : (t + 1) * n + a.val < (d - 1) * n := by
              calc (t + 1) * n + a.val < (t + 1) * n + n := Nat.add_lt_add_left a.isLt _
                _ = (t + 2) * n := by ring
                _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
            dsimp only [w]; omega
          by_cases hu0 : u.val = 0
          · simp only [hu0, ↓reduceDIte]
            rw [dite_eq_right_of_eq_false (eq_false hw_ge)]
          · simp only [hu0, ↓reduceDIte]
            by_cases hmid : 1 ≤ u.val ∧ u.val ≤ (d - 1) * n
            · rw [dite_eq_left_of_eq_true (eq_true hmid),
                dite_eq_left_of_eq_true (eq_true hw_mid)]
              by_cases hdiv : (w.val - 1) / n = (u.val - 1) / n + 1
              · exfalso
                apply hu
                refine Finset.mem_image.mpr ⟨⟨(u.val - 1) % n, Nat.mod_lt _ hn_pos⟩,
                  Finset.mem_univ _, Fin.ext ?_⟩
                have hu_div : (u.val - 1) / n = t := by omega
                have hu_dm := Nat.div_add_mod (u.val - 1) n
                dsimp only [prevV]
                rw [hu_div, mul_comm] at hu_dm
                omega
              · rw [dite_eq_right_of_eq_false (eq_false hdiv)]
            · rw [dite_eq_right_of_eq_false (eq_false hmid)]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image prevV))
          (fun u _ hu ↦ by rw [hzero_out u hu, mul_zero]),
          Finset.sum_image (fun c₁ _ c₂ _ h ↦ hprev_inj h)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ih (Nat.lt_of_succ_lt ht) c]
        congr 1
        have hdiv_u : ((prevV c).val - 1) / n = t := by
          have : (prevV c).val - 1 = c.val + n * t := by
            dsimp only [prevV]
            rw [show 1 + t * n + c.val - 1 = t * n + c.val by omega]
            ring
          rw [this, Nat.add_mul_div_left _ _ hn_pos, Nat.div_eq_of_lt c.isLt, zero_add]
        have hmod_u : ((prevV c).val - 1) % n = c.val := by
          have : (prevV c).val - 1 = c.val + n * t := by
            dsimp only [prevV]
            rw [show 1 + t * n + c.val - 1 = t * n + c.val by omega]
            ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
        have hu_mid : 1 ≤ (prevV c).val ∧ (prevV c).val ≤ (d - 1) * n := by
          have : t * n + c.val < (d - 1) * n := by
            calc t * n + c.val < t * n + n := Nat.add_lt_add_left c.isLt _
              _ = (t + 1) * n := by ring
              _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
          dsimp only [prevV]; omega
        have hw_mid : 1 ≤ w.val ∧ w.val ≤ (d - 1) * n := by
          have : (t + 1) * n + a.val < (d - 1) * n := by
            calc (t + 1) * n + a.val < (t + 1) * n + n := Nat.add_lt_add_left a.isLt _
              _ = (t + 2) * n := by ring
              _ ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
          dsimp only [w]; omega
        have hu0 : (prevV c).val ≠ 0 := by dsimp only [prevV]; omega
        rw [MultiRABP.adjMatrix_apply]
        simp only [P, immABP, hd1, ↓reduceDIte, hu0, immMatrix, Matrix.of_apply]
        have hdiv_eq : (w.val - 1) / n = ((prevV c).val - 1) / n + 1 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hu_mid), dite_eq_left_of_eq_true (eq_true hw_mid),
          dite_eq_left_of_eq_true (eq_true hdiv_eq)]
        ext; simp [hdiv_u, hmod_u, hmod_w]
    -- Sink evaluation:
    let sink : Fin (P.numInner + 2) := Fin.last (P.numInner + 1)
    have hsink_val : sink.val = (d - 1) * n + 1 := by simp [sink, hPnum]
    have hq := congrArg (fun q ↦ q sink) P.pathSum_eq
    have hsink_ne : sink ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [Fin.val_zero, hsink_val] at hv; omega
    rw [MultiRABP.polynomial_eq_pathSum_last]
    simp only [Pi.add_apply, Pi.single_eq_of_ne hsink_ne, zero_add, Matrix.vecMul,
      dotProduct] at hq
    change P.pathSum sink = imm K n d
    rw [hq]
    have himm_eq : imm K n d = pref d le_rfl 0 0 := by simp [imm, pref]
    rw [himm_eq, hpref_congr le_rfl (by omega : d - 1 + 1 ≤ d) (by omega),
      hpref_succ (d - 1) (by omega), Matrix.mul_apply]
    let lastV : Fin n → Fin (P.numInner + 2) := fun c ↦
      ⟨1 + (d - 2) * n + c.val, by
        have : (d - 2) * n + c.val < (d - 1) * n := by
          calc (d - 2) * n + c.val < (d - 2) * n + n := Nat.add_lt_add_left c.isLt _
            _ = (d - 1) * n := by
              have : d - 2 + 1 = d - 1 := by omega
              rw [← this]; ring
        rw [hPnum]; omega⟩
    have hlast_inj : Function.Injective lastV := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [lastV] at hv; exact Fin.ext (by omega)
    have hzero_out : ∀ u : Fin (P.numInner + 2),
        u ∉ Finset.univ.image lastV → P.adjMatrix u sink = 0 := by
      intro u hu
      have hsink_ge : ¬ (1 ≤ sink.val ∧ sink.val < 1 + n) := by
        intro h; rw [hsink_val] at h
        have : 1 * n ≤ (d - 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hsink_not_mid : ¬ (1 ≤ sink.val ∧ sink.val ≤ (d - 1) * n) := by
        rw [hsink_val]; omega
      rw [MultiRABP.adjMatrix_apply]
      simp only [P, immABP, hd1, ↓reduceDIte]
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceDIte]
        rw [dite_eq_right_of_eq_false (eq_false hsink_ge)]
      · simp only [hu0, ↓reduceDIte]
        by_cases hmid : 1 ≤ u.val ∧ u.val ≤ (d - 1) * n
        · rw [dite_eq_left_of_eq_true (eq_true hmid),
            dite_eq_right_of_eq_false (eq_false hsink_not_mid)]
          by_cases hwsink : sink.val = (d - 1) * n + 1 ∧ (u.val - 1) / n = d - 2
          · exfalso
            apply hu
            refine Finset.mem_image.mpr ⟨⟨(u.val - 1) % n, Nat.mod_lt _ hn_pos⟩,
              Finset.mem_univ _, Fin.ext ?_⟩
            have hu_dm := Nat.div_add_mod (u.val - 1) n
            rw [hwsink.2, mul_comm] at hu_dm
            dsimp only [lastV]
            omega
          · rw [dite_eq_right_of_eq_false (eq_false hwsink)]
        · rw [dite_eq_right_of_eq_false (eq_false hmid)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lastV))
      (fun u _ hu ↦ by rw [hzero_out u hu, mul_zero]),
      Finset.sum_image (fun c₁ _ c₂ _ h ↦ hlast_inj h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hprev := hlayer (d - 2) (by omega) c
    have hpref_eq : pref (d - 2 + 1) (by omega) = pref (d - 1) (by omega) :=
      hpref_congr (by omega) (by omega) (by omega)
    rw [hpref_eq] at hprev
    have hlast_eq : P.pathSum (lastV c) = pref (d - 1) (by omega) 0 c := hprev
    rw [hlast_eq]
    congr 1
    have hdiv_u : ((lastV c).val - 1) / n = d - 2 := by
      have : (lastV c).val - 1 = c.val + n * (d - 2) := by
        dsimp only [lastV]
        rw [show 1 + (d - 2) * n + c.val - 1 = (d - 2) * n + c.val by omega]
        ring
      rw [this, Nat.add_mul_div_left _ _ hn_pos, Nat.div_eq_of_lt c.isLt, zero_add]
    have hmod_u : ((lastV c).val - 1) % n = c.val := by
      have : (lastV c).val - 1 = c.val + n * (d - 2) := by
        dsimp only [lastV]
        rw [show 1 + (d - 2) * n + c.val - 1 = (d - 2) * n + c.val by omega]
        ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
    have hu_mid : 1 ≤ (lastV c).val ∧ (lastV c).val ≤ (d - 1) * n := by
      have : (d - 2) * n + c.val < (d - 1) * n := by
        calc (d - 2) * n + c.val < (d - 2) * n + n := Nat.add_lt_add_left c.isLt _
          _ = (d - 1) * n := by
            have : d - 2 + 1 = d - 1 := by omega
            rw [← this]; ring
      dsimp only [lastV]; omega
    have hu0 : (lastV c).val ≠ 0 := by dsimp only [lastV]; omega
    have hsink_not_mid : ¬ (1 ≤ sink.val ∧ sink.val ≤ (d - 1) * n) := by rw [hsink_val]; omega
    have hwsink : sink.val = (d - 1) * n + 1 ∧ ((lastV c).val - 1) / n = d - 2 :=
      ⟨hsink_val, hdiv_u⟩
    rw [MultiRABP.adjMatrix_apply]
    simp only [P, immABP, hd1, ↓reduceDIte, hu0, immMatrix, Matrix.of_apply]
    rw [dite_eq_left_of_eq_true (eq_true hu_mid),
      dite_eq_right_of_eq_false (eq_false hsink_not_mid),
      dite_eq_left_of_eq_true (eq_true hwsink)]
    ext; simp [hmod_u]

/-- `IMM_{n, d}` is a variable-injective projection of `(genericMatrix K M).det` whenever
`1 ≤ d` and `(d - 1) * n + 1 ≤ M` (in particular whenever `n * d ≤ M`). -/
theorem imm_is_injective_projection_det [CommRing K] {n d M : ℕ} [NeZero n]
    (hd : 1 ≤ d) (hM : (d - 1) * n + 1 ≤ M) :
    ∃ ρ : Fin (M * M) → (Fin d × Fin n × Fin n) ⊕ K,
      (∀ u₁ u₂ v, ρ u₁ = Sum.inl v → ρ u₂ = Sum.inl v → u₁ = u₂) ∧
      projection ρ ((genericMatrix K M).det) = imm K n d := by
  obtain ⟨ρ, hinj, hpoly⟩ :=
    (immABP K n d hd).exists_projection_det
      (by change n * (d - 1) + 1 ≤ M; rw [mul_comm]; exact hM)
      (immABP_edge_inj K n d hd)
  exact ⟨ρ, hinj, hpoly.trans (immABP_polynomial n d hd)⟩

end IMMFromDet

section DetNonzero

variable {K : Type*}

/-- The generic `n × n` determinant is nonzero over any nontrivial commutative ring. -/
theorem det_genericMatrix_ne_zero [CommRing K] [Nontrivial K] (n : ℕ) :
    (genericMatrix K n).det ≠ 0 := by
  intro h0
  let ev : MvPolynomial (Fin (n * n)) K →+* K :=
    (MvPolynomial.eval fun idx ↦
      if (finProdFinEquiv.symm idx).1 = (finProdFinEquiv.symm idx).2 then (1 : K) else 0)
  have h1 : ev ((genericMatrix K n).det) = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det] at h1
  have hmat : ev.mapMatrix (genericMatrix K n) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericMatrix_eq_map_rename,
      Matrix.mvPolynomialX, Matrix.of_apply, rename_X, ev, MvPolynomial.eval_X,
      Equiv.symm_apply_apply, Matrix.one_apply]
  rw [hmat, Matrix.det_one] at h1
  exact one_ne_zero h1

end DetNonzero

end Papers.toc_v014a016

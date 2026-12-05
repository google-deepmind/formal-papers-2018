module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanzhong Li, Zhisheng Liu, Bao Shou,
   "Inner Product in Highest-Weight Representation", arXiv:1803.02679 (v2, 2024-07-09),
   https://arxiv.org/abs/1803.02679. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.ShapovalovForm
public import TauCeti.Algebra.Lie.HighestWeight.Basis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.TakeDrop
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# Path States, Weight Orthogonality, and Commutation Identities

This module formalizes the foundational objects and Sections 1--3.2 identities of Chuanzhong Li,
Zhisheng Liu, and Bao Shou, *Inner Product in Highest-Weight Representation* (`arXiv:1803.02679v2`),
on Mathlib's Chevalley--Serre basis `LieAlgebra.Basis ι H`, TauCeti's irreducible highest-weight
module `TauCeti.irreducibleQuotient b.base lam`, and `PaperLib.Algebra.Lie.ShapovalovForm`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_02679.lowerWord`: iterated left action of lowering operators `b.f j`
  on a vector `v` in an `L`-module (`lowerWord b [j_n, ..., j_1] v = ⁅b.f j_n, ... ⁅b.f j_1, v⁆⁆`).
* `Papers.arxiv_1803_02679.raiseWord`: iterated left action of raising operators `b.e j`.
* `Papers.arxiv_1803_02679.pathWeight`: the shifted weight `Λ - ∑_{j ∈ p} α_j` in
  `Module.Dual K H`.
* `Papers.arxiv_1803_02679.pathState`: the state `|v_p⟩ = E_{j_n}^- ⋯ E_{j_1}^- |Λ⟩` in
  `L(lam) = TauCeti.irreducibleQuotient b.base lam`.
* `Papers.arxiv_1803_02679.IsWeightPath`: predicate that every suffix of `p` reaches a
  non-trivial weight space of `L(lam)` (a path in the weight diagram of `L(lam)`).
* `Papers.arxiv_1803_02679.pathInner`: the Shapovalov inner product `⟨v_p | v_q⟩` on `L(lam)`.
* `Papers.arxiv_1803_02679.mikhaylovState`: weighted path superposition `|v_w(ω̂)⟩` from
  Section 1 and its norm expansion `W_w = ⟨v_w(ω̂) | v_w(ω̂)⟩` in terms of `pathInner`.

## Source correspondence

* Section 1, Eq. (1.2) (`L100--102`): `mikhaylovCoeff`, `mikhaylovState`,
  `shapovalovForm_mikhaylovState_self`, `pathInner_eq_raiseWord_reverse`.
* Section 2, Eq. (2.1) (`L203--205`): `lie_e_f_eq_ite`, `lie_e_f_eq_lie_h_add`,
  `lie_e_f_comm_of_ne` (together with `b.lie_h_e`, `b.lie_h_f`, `b.lie_h_h`).
* Section 2, Eq. (2.2) (`L215--217`): `lie_cartan_lowerWord`, `lie_h_lowerWord`,
  `lie_cartan_pathState`.
* Section 3.1, Eq. (3.1) (`L292--297`): `lie_e_lowerWord_general`, `lie_e_lowerWord`.
* Section 3.1, Theorem 1 (`L301--321`): `pathInner_eq_zero_of_length_ne`.
* Section 3.1, Lemma 2 (`L326--332`) and Theorem 3 (`L335--351`): `pathWeight_eq_iff_count_eq`,
  `pathInner_eq_zero_of_weight_ne`, `pathInner_eq_zero_of_count_ne`.
* Section 3.2, Eq. (3.2) (`L362--370`): `lie_e_lowerPow_of_lie_e_eq_zero`.
* Section 3.2, Proposition 1 (`L374--396`, Eq. (3.3) `L392--395`):
  `lie_e_lowerPow_lowerWord`, `lie_e_lowerPow_weightVector`.
* Section 3.2, Proposition 2 (`L401--427`, Eqs. (3.4)--(3.5)) and Eq. (3.6) (`L433--436`):
  `lie_e_blockWord_general`, `lie_e_blockWord`, `lie_e_blockWord_cutoff`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace Papers.arxiv_1803_02679

universe u v w z

/-! ### 1. Lowering and raising words -/

section Words

variable {ι : Type w} [Finite ι]
  {K : Type u} {L : Type v} [CommRing K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L}
  {M : Type z} [AddCommGroup M] [LieRingModule L M]

/-- Iterated action of lowering operators `b.f j` from right to left along a list of indices
`p : List ι`: `lowerWord b [j_n, ..., j_1] v = ⁅b.f j_n, ... ⁅b.f j_1, v⁆ ...⁆`. -/
def lowerWord (b : LieAlgebra.Basis ι H) : List ι → M → M
  | [], v => v
  | j :: js, v => ⁅b.f j, lowerWord b js v⁆

/-- Iterated action of raising operators `b.e j` from right to left along a list of indices
`p : List ι`: `raiseWord b [i_1, ..., i_m] v = ⁅b.e i_1, ... ⁅b.e i_m, v⁆ ...⁆`. -/
def raiseWord (b : LieAlgebra.Basis ι H) : List ι → M → M
  | [], v => v
  | i :: is, v => ⁅b.e i, raiseWord b is v⁆

/-- Repeated application `(b.f i)^n v` of a single lowering operator `b.f i`. -/
def lowerPow (b : LieAlgebra.Basis ι H) (i : ι) : ℕ → M → M
  | 0, v => v
  | n + 1, v => ⁅b.f i, lowerPow b i n v⁆

/-- Repeated application `(b.e i)^n v` of a single raising operator `b.e i`. -/
def raisePow (b : LieAlgebra.Basis ι H) (i : ι) : ℕ → M → M
  | 0, v => v
  | n + 1, v => ⁅b.e i, raisePow b i n v⁆

@[simp] theorem lowerWord_nil (b : LieAlgebra.Basis ι H) (v : M) :
    lowerWord b [] v = v := by simp [lowerWord]

@[simp] theorem lowerWord_cons (b : LieAlgebra.Basis ι H) (j : ι) (js : List ι) (v : M) :
    lowerWord b (j :: js) v = ⁅b.f j, lowerWord b js v⁆ := by simp [lowerWord]

@[simp] theorem lowerWord_append (b : LieAlgebra.Basis ι H) (p q : List ι) (v : M) :
    lowerWord b (p ++ q) v = lowerWord b p (lowerWord b q v) := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih]

@[simp] theorem lowerWord_zero (b : LieAlgebra.Basis ι H) (p : List ι) :
    lowerWord b p (0 : M) = 0 := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih]

/-- Distributivity of `lowerWord` over vector addition. -/
theorem lowerWord_add (b : LieAlgebra.Basis ι H) (p : List ι) (v w : M) :
    lowerWord b p (v + w) = lowerWord b p v + lowerWord b p w := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih]

/-- Equivariance of `lowerWord` with respect to scalar multiplication. -/
theorem lowerWord_smul [Module K M] [LieModule K L M] (b : LieAlgebra.Basis ι H) (p : List ι)
    (c : K) (v : M) :
    lowerWord b p (c • v) = c • lowerWord b p v := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih]

/-- Distributivity of `lowerWord` over finite sums. -/
theorem lowerWord_sum {α : Type*} (b : LieAlgebra.Basis ι H) (p : List ι) (s : Finset α)
    (f : α → M) :
    lowerWord b p (∑ a ∈ s, f a) = ∑ a ∈ s, lowerWord b p (f a) := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih, lie_sum]

@[simp] theorem raiseWord_nil (b : LieAlgebra.Basis ι H) (v : M) :
    raiseWord b [] v = v := by simp [raiseWord]

@[simp] theorem raiseWord_cons (b : LieAlgebra.Basis ι H) (i : ι) (is : List ι) (v : M) :
    raiseWord b (i :: is) v = ⁅b.e i, raiseWord b is v⁆ := by simp [raiseWord]

@[simp] theorem raiseWord_append (b : LieAlgebra.Basis ι H) (p q : List ι) (v : M) :
    raiseWord b (p ++ q) v = raiseWord b p (raiseWord b q v) := by
  induction p with
  | nil => simp
  | cons i is ih => simp [ih]

@[simp] theorem raiseWord_zero (b : LieAlgebra.Basis ι H) (p : List ι) :
    raiseWord b p (0 : M) = 0 := by
  induction p with
  | nil => simp
  | cons i is ih => simp [ih]

/-- Distributivity of `raiseWord` over vector addition. -/
theorem raiseWord_add (b : LieAlgebra.Basis ι H) (p : List ι) (v w : M) :
    raiseWord b p (v + w) = raiseWord b p v + raiseWord b p w := by
  induction p with
  | nil => simp
  | cons i is ih => simp [ih]

/-- Equivariance of `raiseWord` with respect to scalar multiplication. -/
theorem raiseWord_smul [Module K M] [LieModule K L M] (b : LieAlgebra.Basis ι H) (p : List ι)
    (c : K) (v : M) :
    raiseWord b p (c • v) = c • raiseWord b p v := by
  induction p with
  | nil => simp
  | cons i is ih => simp [ih]

@[simp] theorem lowerPow_zero (b : LieAlgebra.Basis ι H) (i : ι) (v : M) :
    lowerPow b i 0 v = v := by simp [lowerPow]

@[simp] theorem lowerPow_succ (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ) (v : M) :
    lowerPow b i (n + 1) v = ⁅b.f i, lowerPow b i n v⁆ := by simp [lowerPow]

/-- `lowerPow b i n` coincides with `lowerWord` along `List.replicate n i`. -/
theorem lowerPow_eq_lowerWord_replicate (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ) (v : M) :
    lowerPow b i n v = lowerWord b (List.replicate n i) v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem lowerPow_add (b : LieAlgebra.Basis ι H) (i : ι) (m n : ℕ) (v : M) :
    lowerPow b i (m + n) v = lowerPow b i m (lowerPow b i n v) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, lowerPow_succ, ih, lowerPow_succ]

@[simp] theorem lowerPow_zero_vec (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ) :
    lowerPow b i n (0 : M) = 0 := by
  rw [lowerPow_eq_lowerWord_replicate, lowerWord_zero]

/-- Equivariance of `lowerPow` with respect to scalar multiplication. -/
theorem lowerPow_smul [Module K M] [LieModule K L M] (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ)
    (c : K) (v : M) :
    lowerPow b i n (c • v) = c • lowerPow b i n v := by
  rw [lowerPow_eq_lowerWord_replicate, lowerWord_smul, ← lowerPow_eq_lowerWord_replicate]

/-- Distributivity of `lowerPow` over vector addition. -/
theorem lowerPow_add_vec (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ) (v w : M) :
    lowerPow b i n (v + w) = lowerPow b i n v + lowerPow b i n w := by
  rw [lowerPow_eq_lowerWord_replicate, lowerWord_add, ← lowerPow_eq_lowerWord_replicate,
    ← lowerPow_eq_lowerWord_replicate]

@[simp] theorem raisePow_zero (b : LieAlgebra.Basis ι H) (i : ι) (v : M) :
    raisePow b i 0 v = v := by simp [raisePow]

@[simp] theorem raisePow_succ (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ) (v : M) :
    raisePow b i (n + 1) v = ⁅b.e i, raisePow b i n v⁆ := by simp [raisePow]

/-- `raisePow b i n` coincides with `raiseWord` along `List.replicate n i`. -/
theorem raisePow_eq_raiseWord_replicate (b : LieAlgebra.Basis ι H) (i : ι) (n : ℕ) (v : M) :
    raisePow b i n v = raiseWord b (List.replicate n i) v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- Chevalley commutator `[e_i, f_j] = δ_{j,i} h_j` in the Lie algebra `L`. -/
theorem lie_e_f_eq_ite [DecidableEq ι] (b : LieAlgebra.Basis ι H) (i j : ι) :
    ⁅b.e i, b.f j⁆ = if j = i then b.h j else 0 := by
  split_ifs with hji
  · subst hji
    exact (b.sl2 j).lie_e_f
  · exact b.lie_e_f_ne i j (Ne.symm hji)

/-- Commuting `b.e i` past a distinct lowering operator `b.f j` (`i ≠ j`) on a module. -/
theorem lie_e_f_comm_of_ne (b : LieAlgebra.Basis ι H) {i j : ι} (hij : i ≠ j) (v : M) :
    ⁅b.e i, ⁅b.f j, v⁆⁆ = ⁅b.f j, ⁅b.e i, v⁆⁆ := by
  rw [leibniz_lie, b.lie_e_f_ne i j hij, zero_lie, zero_add]

/-- Commuting `b.e i` past a lowering word containing no occurrence of `i`. -/
theorem lie_e_lowerWord_of_notMem (b : LieAlgebra.Basis ι H) {i : ι} {p : List ι}
    (hi : i ∉ p) (v : M) :
    ⁅b.e i, lowerWord b p v⁆ = lowerWord b p ⁅b.e i, v⁆ := by
  induction p with
  | nil => simp
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [lowerWord_cons, lie_e_f_comm_of_ne b hi.1, ih hi.2, lowerWord_cons]

/-- Diagonal `sl_2` commutator identity on a module: `⁅b.e i, ⁅b.f i, v⁆⁆ = ⁅b.h i, v⁆ +
⁅b.f i, ⁅b.e i, v⁆⁆`. -/
theorem lie_e_f_eq_lie_h_add (b : LieAlgebra.Basis ι H) (i : ι) (v : M) :
    ⁅b.e i, ⁅b.f i, v⁆⁆ = ⁅b.h i, v⁆ + ⁅b.f i, ⁅b.e i, v⁆⁆ := by
  rw [leibniz_lie, (b.sl2 i).lie_e_f]

end Words

/-! ### 2. Block words -/

section Blocks

variable {ι : Type w}

/-- A block word `(js_1, n_1) ⋯ (js_l, n_l)` followed by `tail`, where each block `(js, n)`
contributes `js ++ List.replicate n i`. -/
def blockWord (i : ι) (blocks : List (List ι × ℕ)) (tail : List ι) : List ι :=
  (blocks.flatMap fun blk ↦ blk.1 ++ List.replicate blk.2 i) ++ tail

@[simp] theorem blockWord_nil (i : ι) (tail : List ι) :
    blockWord i [] tail = tail := by simp [blockWord]

@[simp] theorem blockWord_cons (i : ι) (js : List ι) (n : ℕ)
    (blocks : List (List ι × ℕ)) (tail : List ι) :
    blockWord i ((js, n) :: blocks) tail =
      js ++ List.replicate n i ++ blockWord i blocks tail := by
  simp [blockWord, List.append_assoc]

/-- Decrement the exponent `n_k` of the `k`-th block in `blocks` by `1`. -/
def decBlock (blocks : List (List ι × ℕ)) : ℕ → List (List ι × ℕ)
  | 0 => match blocks with
    | [] => []
    | blk :: rest => (blk.1, blk.2 - 1) :: rest
  | k + 1 => match blocks with
    | [] => []
    | blk :: rest => blk :: decBlock rest k

@[simp] theorem decBlock_zero_cons (js : List ι) (n : ℕ) (rest : List (List ι × ℕ)) :
    decBlock ((js, n) :: rest) 0 = (js, n - 1) :: rest := by simp [decBlock]

@[simp] theorem decBlock_succ_cons (js : List ι) (n : ℕ) (rest : List (List ι × ℕ)) (k : ℕ) :
    decBlock ((js, n) :: rest) (k + 1) = (js, n) :: decBlock rest k := by simp [decBlock]

end Blocks

/-! ### 3. Path weights and commutation formulas -/

section WeightCommutation

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L}
  {M : Type z} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The weight obtained by subtracting the simple roots `b.baseSupp j` along the path `p` from
`lam`: `pathWeight b lam p = lam - ∑_{j ∈ p} α_j`. -/
noncomputable def pathWeight (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) :
    Dual K H :=
  lam - (p.map b.baseSupp).sum

/-- Definitional unfolding of `pathWeight`. -/
theorem pathWeight_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) :
    pathWeight b lam p = lam - (p.map b.baseSupp).sum := (rfl)

@[simp] theorem pathWeight_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    pathWeight b lam [] = lam := by
  simp [pathWeight]

@[simp] theorem pathWeight_cons (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (j : ι) (js : List ι) :
    pathWeight b lam (j :: js) = pathWeight b lam js - b.baseSupp j := by
  simp only [pathWeight, List.map_cons, List.sum_cons, sub_add_eq_sub_sub, sub_right_comm]

/-- Concatenating paths composes weight shifts in reverse order. -/
theorem pathWeight_append (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) :
    pathWeight b lam (p ++ q) = pathWeight b (pathWeight b lam q) p := by
  simp only [pathWeight, List.map_append, List.sum_append]
  abel

/-- Evaluating `pathWeight b lam p` on the Cartan generator `b.h' i` gives the shifted Dynkin
label `lam (b.h' i) - ∑_{j ∈ p} A_{j,i}`. -/
theorem pathWeight_apply_h' (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) (i : ι) :
    pathWeight b lam p (b.h' i) = lam (b.h' i) - (p.map fun j ↦ (b.A j i : K)).sum := by
  induction p with
  | nil => simp [pathWeight]
  | cons j js ih =>
    simp only [pathWeight_cons, LinearMap.sub_apply, ih, List.map_cons, List.sum_cons]
    have hbase : b.baseSupp j (b.h' i) = (b.A j i : K) := b.baseSupp_apply_h' j i
    rw [hbase]
    ring

@[simp] theorem pathWeight_replicate_apply_h' [CharZero K] (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (i : ι) (n : ℕ) :
    pathWeight b lam (List.replicate n i) (b.h' i) = lam (b.h' i) - (2 * n : K) := by
  have _ : HasUniqueDiv L := .of_isTorsionFree K L
  rw [pathWeight_apply_h']
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, b.A_diag_eq_two, Int.cast_ofNat]
  ring

/-- Product of reciprocal Cartan differences `∏_{a < p.length} (w(ω̂) - w_a(ω̂))⁻¹` weighting a
path `p` reaching target weight `w = pathWeight b lam p` in Mikhaylov's Toda state vector,
where `w_a = pathWeight b lam (p.drop (a + 1))` are the strictly preceding weights along `p`. -/
noncomputable def mikhaylovCoeff (b : LieAlgebra.Basis ι H) (lam : Dual K H) (ωHat : H)
    (p : List ι) : K :=
  ∏ a : Fin p.length,
    (pathWeight b lam p ωHat - pathWeight b lam (p.drop (a.1 + 1)) ωHat)⁻¹

/-- Every factor in `mikhaylovCoeff` is nonzero when `ωHat` separates the endpoint weight of `p`
from every proper suffix weight of `p`. -/
theorem mikhaylovCoeff_ne_zero {b : LieAlgebra.Basis ι H} {lam : Dual K H} {ωHat : H}
    {p : List ι}
    (hsep : ∀ a : Fin p.length,
      pathWeight b lam p ωHat ≠ pathWeight b lam (p.drop (a.1 + 1)) ωHat) :
    mikhaylovCoeff b lam ωHat p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ ↦ inv_ne_zero (sub_ne_zero.mpr (hsep a))

/-- Cartan eigenvalue shift under a single lowering operator `b.f j`: if `v` has Cartan weight
`mu`, then `⁅b.f j, v⁆` has Cartan weight `mu - b.baseSupp j`. -/
theorem lie_cartan_f_of_weight (b : LieAlgebra.Basis ι H) {mu : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) (j : ι) (x : H) :
    ⁅(x : L), ⁅b.f j, v⁆⁆ = (mu - b.baseSupp j) x • ⁅b.f j, v⁆ := by
  have hxf : ⁅(x : L), b.f j⁆ = -(b.baseSupp j x • b.f j) := by
    have h := b.baseSupp_apply_smul_f j x
    rw [← neg_eq_iff_eq_neg] at h
    exact h.symm
  rw [leibniz_lie, hxf, neg_lie, smul_lie, hv x, lie_smul, LinearMap.sub_apply, sub_smul]
  abel

/-- Cartan eigenvalue shift under a single raising operator `b.e i`: if `v` has Cartan weight
`mu`, then `⁅b.e i, v⁆` has Cartan weight `mu + b.baseSupp i`. -/
theorem lie_cartan_e_of_weight (b : LieAlgebra.Basis ι H) {mu : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) (i : ι) (x : H) :
    ⁅(x : L), ⁅b.e i, v⁆⁆ = (mu + b.baseSupp i) x • ⁅b.e i, v⁆ := by
  have hxe : ⁅(x : L), b.e i⁆ = b.baseSupp i x • b.e i :=
    (b.baseSupp_apply_smul_e i x).symm
  rw [leibniz_lie, hxe, smul_lie, hv x, lie_smul, LinearMap.add_apply, add_smul, add_comm]

/-- If `v` has Cartan weight `lam`, then `lowerWord b p v` is a weight vector of weight
`pathWeight b lam p`. -/
theorem lie_cartan_lowerWord (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) (p : List ι) (x : H) :
    ⁅(x : L), lowerWord b p v⁆ = pathWeight b lam p x • lowerWord b p v := by
  induction p generalizing x with
  | nil => simpa using hv x
  | cons j js ih =>
    simpa [lowerWord_cons, pathWeight_cons] using lie_cartan_f_of_weight b ih j x

/-- Specializing `lie_cartan_lowerWord` to the Cartan generators `b.h i`. -/
theorem lie_h_lowerWord (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) (p : List ι) (i : ι) :
    ⁅b.h i, lowerWord b p v⁆ = pathWeight b lam p (b.h' i) • lowerWord b p v :=
  lie_cartan_lowerWord b hv p (b.h' i)

/-- General commutator of `b.e a` with an arbitrary lowering word `lowerWord b p v`: commuting
`b.e a` rightward through `p` sums over positions `k : Fin p.length` with `p[k.1] = a`, omitting
`p[k.1]` and multiplying by the Cartan eigenvalue at the suffix `p.drop (k.1 + 1)`, plus the
boundary term `lowerWord b p ⁅b.e a, v⁆`. -/
theorem lie_e_lowerWord_general [DecidableEq ι] (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) (a : ι) (p : List ι) :
    ⁅b.e a, lowerWord b p v⁆ =
      (∑ k : Fin p.length,
        if a = p[k.1] then
          pathWeight b lam (p.drop (k.1 + 1)) (b.h' a) •
            lowerWord b (p.take k.1 ++ p.drop (k.1 + 1)) v
        else 0) +
      lowerWord b p ⁅b.e a, v⁆ := by
  induction p with
  | nil => simp
  | cons j js ih =>
    rw [lowerWord_cons]
    change ⁅b.e a, ⁅b.f j, lowerWord b js v⁆⁆ =
      (∑ k : Fin (js.length + 1),
        if a = (j :: js)[k.1] then
          pathWeight b lam ((j :: js).drop (k.1 + 1)) (b.h' a) •
            lowerWord b ((j :: js).take k.1 ++ (j :: js).drop (k.1 + 1)) v
        else 0) +
      lowerWord b (j :: js) ⁅b.e a, v⁆
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append, List.take_succ_cons,
      List.cons_append]
    by_cases hja : a = j
    · subst hja
      rw [lie_e_f_eq_lie_h_add, lie_h_lowerWord b hv js a, ih, lie_add, lie_sum]
      simp only [↓reduceIte, lowerWord_cons]
      have hsum :
          ∑ k : Fin js.length,
            ⁅b.f a, if a = js[k.1] then
              pathWeight b lam (js.drop (k.1 + 1)) (b.h' a) •
                lowerWord b (js.take k.1 ++ js.drop (k.1 + 1)) v
              else 0⁆ =
          ∑ k : Fin js.length,
            if a = js[k.1] then
              pathWeight b lam (js.drop (k.1 + 1)) (b.h' a) •
                ⁅b.f a, lowerWord b (js.take k.1 ++ js.drop (k.1 + 1)) v⁆
            else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp [lie_smul]
      rw [hsum, add_assoc]
    · rw [lie_e_f_comm_of_ne b hja, ih, lie_add, lie_sum]
      simp only [hja, ↓reduceIte, zero_add, lowerWord_cons]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [lie_smul]

/-- Commutator of `b.e a` with `lowerWord b p v` when `b.e a` annihilates `v`. -/
theorem lie_e_lowerWord [DecidableEq ι] (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) {a : ι} (he : ⁅b.e a, v⁆ = 0) (p : List ι) :
    ⁅b.e a, lowerWord b p v⁆ =
      ∑ k : Fin p.length,
        if a = p[k.1] then
          pathWeight b lam (p.drop (k.1 + 1)) (b.h' a) •
            lowerWord b (p.take k.1 ++ p.drop (k.1 + 1)) v
        else 0 := by
  rw [lie_e_lowerWord_general b hv a p, he, lowerWord_zero, add_zero]

omit [Fintype ι] in
/-- Action of `b.e i` on a repeated lowering power `lowerPow b i n v` applied to any weight
vector `v` of weight `mu`. -/
theorem lie_e_lowerPow_weightVector [Finite ι] [CharZero K] (b : LieAlgebra.Basis ι H)
    {mu : Dual K H} {v : M} (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) (i : ι) :
    ∀ n : ℕ,
      ⁅b.e i, lowerPow b i n v⁆ =
        ((n : K) * (mu (b.h' i) - ((n : K) - 1))) • lowerPow b i (n - 1) v +
          lowerPow b i n ⁅b.e i, v⁆
  | 0 => by simp
  | n + 1 => by
    let _ : Fintype ι := Fintype.ofFinite ι
    have ih := lie_e_lowerPow_weightVector b hv i n
    rw [lowerPow_succ, lie_e_f_eq_lie_h_add, ih, lie_add, lie_smul]
    have hwt : ⁅b.h i, lowerPow b i n v⁆ = (mu (b.h' i) - (2 * n : K)) • lowerPow b i n v := by
      rw [lowerPow_eq_lowerWord_replicate, lie_h_lowerWord b hv, pathWeight_replicate_apply_h']
    rw [hwt]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, lowerPow_succ, Nat.cast_add, Nat.cast_one]
      rw [← add_assoc, ← add_smul]
      congr 2
      ring

omit [Fintype ι] in
/-- Action of `b.e i` on `lowerPow b i n v` when `⁅b.e i, v⁆ = 0` and `v` has weight `mu`. -/
theorem lie_e_lowerPow_of_lie_e_eq_zero [Finite ι] [CharZero K] (b : LieAlgebra.Basis ι H)
    {mu : Dual K H} {v : M} (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) {i : ι}
    (he : ⁅b.e i, v⁆ = 0) (n : ℕ) :
    ⁅b.e i, lowerPow b i n v⁆ =
      ((n : K) * (mu (b.h' i) - ((n : K) - 1))) • lowerPow b i (n - 1) v := by
  rw [lie_e_lowerPow_weightVector b hv i n, he, lowerPow_zero_vec, add_zero]

omit [Fintype ι] in
/-- Action of `b.e i` on `lowerPow b i n (lowerWord b q v)` for any weight vector `v` of weight
`lam` and any lowering word `q`. -/
theorem lie_e_lowerPow_lowerWord [Finite ι] [CharZero K] (b : LieAlgebra.Basis ι H)
    {lam : Dual K H} {v : M} (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) (i : ι) (n : ℕ)
    (q : List ι) :
    ⁅b.e i, lowerPow b i n (lowerWord b q v)⁆ =
      ((n : K) * (lam (b.h' i) - ((n : K) - 1) - (q.map fun j ↦ (b.A j i : K)).sum)) •
          lowerPow b i (n - 1) (lowerWord b q v) +
        lowerPow b i n ⁅b.e i, lowerWord b q v⁆ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hq : ∀ x : H, ⁅(x : L), lowerWord b q v⁆ = pathWeight b lam q x • lowerWord b q v :=
    lie_cartan_lowerWord b hv q
  have h := lie_e_lowerPow_weightVector b hq i n
  rw [pathWeight_apply_h'] at h
  convert h using 3
  ring

/-- Commutation of `b.e i` through a segmented block word `blockWord i blocks tail` whose non-`i`
segments `blk.1` avoid `i`, retaining the boundary term on `tail`. -/
theorem lie_e_blockWord_general [CharZero K] (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) (i : ι)
    (blocks : List (List ι × ℕ)) (hblocks : ∀ blk ∈ blocks, i ∉ blk.1) (tail : List ι) :
    ⁅b.e i, lowerWord b (blockWord i blocks tail) v⁆ =
      (∑ k : Fin blocks.length,
        let n_k := blocks[k.1].2
        let tail_k := blockWord i (blocks.drop (k.1 + 1)) tail
        let lam_k := pathWeight b lam tail_k (b.h' i)
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) •
          lowerWord b (blockWord i (decBlock blocks k.1) tail) v) +
      lowerWord b (blockWord i blocks []) ⁅b.e i, lowerWord b tail v⁆ := by
  induction blocks with
  | nil => simp
  | cons blk rest ih =>
    rcases blk with ⟨js, n⟩
    have hjs : i ∉ js := hblocks (js, n) (List.mem_cons_self ..)
    have hrest : ∀ blk ∈ rest, i ∉ blk.1 := fun blk hblk ↦
      hblocks blk (List.mem_cons_of_mem _ hblk)
    rw [blockWord_cons, lowerWord_append, lowerWord_append,
      lie_e_lowerWord_of_notMem b hjs, ← lowerPow_eq_lowerWord_replicate]
    have hwt : ∀ x : H, ⁅(x : L), lowerWord b (blockWord i rest tail) v⁆ =
        pathWeight b lam (blockWord i rest tail) x • lowerWord b (blockWord i rest tail) v :=
      lie_cartan_lowerWord b hv (blockWord i rest tail)
    rw [lie_e_lowerPow_weightVector b hwt i n, lowerWord_add, lowerWord_smul, ih hrest,
      lowerPow_add_vec, lowerWord_add]
    have hrhs :
        (∑ k : Fin ((js, n) :: rest).length,
          let n_k := ((js, n) :: rest)[k.1].2
          let tail_k := blockWord i (((js, n) :: rest).drop (k.1 + 1)) tail
          let lam_k := pathWeight b lam tail_k (b.h' i)
          ((n_k : K) * (lam_k - ((n_k : K) - 1))) •
            lowerWord b (blockWord i (decBlock ((js, n) :: rest) k.1) tail) v) =
        ((n : K) * (pathWeight b lam (blockWord i rest tail) (b.h' i) - ((n : K) - 1))) •
          lowerWord b (js ++ List.replicate (n - 1) i ++ blockWord i rest tail) v +
        ∑ k : Fin rest.length,
          let n_k := rest[k.1].2
          let tail_k := blockWord i (rest.drop (k.1 + 1)) tail
          let lam_k := pathWeight b lam tail_k (b.h' i)
          ((n_k : K) * (lam_k - ((n_k : K) - 1))) •
            lowerWord b (js ++ List.replicate n i ++ blockWord i (decBlock rest k.1) tail) v := by
      change (∑ k : Fin (rest.length + 1),
        let n_k := ((js, n) :: rest)[k.1].2
        let tail_k := blockWord i (((js, n) :: rest).drop (k.1 + 1)) tail
        let lam_k := pathWeight b lam tail_k (b.h' i)
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) •
          lowerWord b (blockWord i (decBlock ((js, n) :: rest) k.1) tail) v) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.drop_succ_cons, List.drop_zero, decBlock_zero_cons, decBlock_succ_cons,
        blockWord_cons]
    rw [hrhs, add_assoc]
    congr 1
    · rw [lowerWord_append, lowerWord_append, ← lowerPow_eq_lowerWord_replicate]
    · congr 1
      · rw [lowerPow_eq_lowerWord_replicate, lowerWord_sum, lowerWord_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [lowerWord_smul, lowerWord_append]
      · simp only [blockWord_cons, lowerWord_append, lowerPow_eq_lowerWord_replicate]

/-- Commutation of `b.e i` through `blockWord i blocks tail` when `tail` avoids `i` and
`⁅b.e i, v⁆ = 0`. -/
theorem lie_e_blockWord [CharZero K] (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) {i : ι} (he : ⁅b.e i, v⁆ = 0)
    (blocks : List (List ι × ℕ)) (hblocks : ∀ blk ∈ blocks, i ∉ blk.1)
    (tail : List ι) (htail : i ∉ tail) :
    ⁅b.e i, lowerWord b (blockWord i blocks tail) v⁆ =
      ∑ k : Fin blocks.length,
        let n_k := blocks[k.1].2
        let tail_k := blockWord i (blocks.drop (k.1 + 1)) tail
        let lam_k := pathWeight b lam tail_k (b.h' i)
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) •
          lowerWord b (blockWord i (decBlock blocks k.1) tail) v := by
  rw [lie_e_blockWord_general b hv i blocks hblocks tail,
    lie_e_lowerWord_of_notMem b htail, he, lowerWord_zero, lowerWord_zero, add_zero]

/-- Truncated block-word commutation when `b.e i` annihilates the suffix state
`lowerWord b (blockWord i suffixBlocks tail) v`. -/
theorem lie_e_blockWord_cutoff [CharZero K] (b : LieAlgebra.Basis ι H) {lam : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = lam x • v) (i : ι)
    (prefixBlocks suffixBlocks : List (List ι × ℕ))
    (hpref : ∀ blk ∈ prefixBlocks, i ∉ blk.1) (tail : List ι)
    (hcut : ⁅b.e i, lowerWord b (blockWord i suffixBlocks tail) v⁆ = 0) :
    ⁅b.e i, lowerWord b (blockWord i (prefixBlocks ++ suffixBlocks) tail) v⁆ =
      ∑ k : Fin prefixBlocks.length,
        let n_k := prefixBlocks[k.1].2
        let tail_k := blockWord i (prefixBlocks.drop (k.1 + 1) ++ suffixBlocks) tail
        let lam_k := pathWeight b lam tail_k (b.h' i)
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) •
          lowerWord b (blockWord i (decBlock prefixBlocks k.1 ++ suffixBlocks) tail) v := by
  have hbw : ∀ bs : List (List ι × ℕ),
      blockWord i (bs ++ suffixBlocks) tail =
        blockWord i bs (blockWord i suffixBlocks tail) := fun bs ↦ by
    simp [blockWord, List.flatMap_append, List.append_assoc]
  rw [hbw prefixBlocks, lie_e_blockWord_general b hv i prefixBlocks hpref
    (blockWord i suffixBlocks tail), hcut, lowerWord_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hbw (prefixBlocks.drop (k.1 + 1)), hbw (decBlock prefixBlocks k.1)]

private lemma map_baseSupp_sum_eq_finset_sum [DecidableEq ι]
    (b : LieAlgebra.Basis ι H) (r : List ι) :
    (r.map b.baseSupp).sum = ∑ i : ι, (r.count i : K) • b.baseSupp i := by
  induction r with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    have hsplit : ∑ i : ι, ((js.count i + if j = i then 1 else 0 : ℕ) : K) • b.baseSupp i =
        (∑ i : ι, (js.count i : K) • b.baseSupp i) +
          ∑ i : ι, (if j = i then (1 : K) else 0) • b.baseSupp i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [add_smul]
    rw [hsplit]
    have hsingle : ∑ i : ι, (if j = i then (1 : K) else 0) • b.baseSupp i = b.baseSupp j := by
      simp
    rw [hsingle, add_comm]

/-- Two lowering paths reach the same weight if and only if every simple root index `i` occurs
with equal multiplicity in both lists. -/
theorem pathWeight_eq_iff_count_eq [CharZero K] [DecidableEq ι]
    (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) :
    pathWeight b lam p = pathWeight b lam q ↔ ∀ i : ι, p.count i = q.count i := by
  constructor
  · intro heq i
    have hsum : (p.map b.baseSupp).sum = (q.map b.baseSupp).sum := by
      have h0 := congrArg (fun w ↦ lam - w) heq
      simpa [pathWeight] using h0
    rw [map_baseSupp_sum_eq_finset_sum, map_baseSupp_sum_eq_finset_sum] at hsum
    have hdiff : ∑ j : ι, ((p.count j : K) - (q.count j : K)) • b.baseSupp j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
    have hcoef := Fintype.linearIndependent_iff.mp b.linearIndependent_baseSupp
      (fun j ↦ (p.count j : K) - (q.count j : K)) hdiff i
    exact Nat.cast_injective (sub_eq_zero.mp hcoef)
  · intro hcount
    rw [pathWeight, pathWeight, map_baseSupp_sum_eq_finset_sum, map_baseSupp_sum_eq_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcount i]

/-- Paths of unequal length reach distinct weights in characteristic zero. -/
theorem pathWeight_ne_of_length_ne [CharZero K] (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {p q : List ι} (hne : p.length ≠ q.length) :
    pathWeight b lam p ≠ pathWeight b lam q := by
  classical
  intro heq
  have hcount := (pathWeight_eq_iff_count_eq b lam p q).mp heq
  have hlen : ∀ r : List ι, r.length = ∑ i : ι, r.count i := fun r ↦ by
    induction r with
    | nil => simp
    | cons j js ih =>
      simp only [List.length_cons, ih, List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
      have h1 : ∑ i : ι, (if j = i then 1 else 0) = 1 := by simp
      rw [h1]
  exact hne (by rw [hlen p, hlen q]; exact Finset.sum_congr rfl fun i _ ↦ hcount i)

end WeightCommutation

/-! ### 4. Path states, weight-diagram paths, Mikhaylov states, and orthogonality -/

section IrreducibleModule

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The canonical highest-weight generator `|Λ⟩` of `L(lam) = irreducibleQuotient b.base lam`. -/
noncomputable def hwVec (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    irreducibleQuotient b.base lam :=
  irreducibleQuotientGenerator b.base lam

omit [H.IsCartanSubalgebra] in
/-- Definitional unfolding of `hwVec`. -/
theorem hwVec_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    hwVec b lam = irreducibleQuotientGenerator b.base lam := (rfl)

/-- Action of any Cartan element `x : H` on the highest-weight generator `hwVec b lam`. -/
theorem lie_cartan_hwVec (b : LieAlgebra.Basis ι H) (lam : Dual K H) (x : H) :
    ⁅(x : L), hwVec b lam⁆ = lam x • hwVec b lam := by
  have _ : H.IsCartanSubalgebra := inferInstance
  exact (isHighestWeightVector_iff.mp
    (isHighestWeightVector_irreducibleQuotientGenerator b.base lam)).2.1 x

/-- Every simple raising operator `b.e i` annihilates the highest-weight generator `hwVec b lam`.
-/
@[simp] theorem lie_e_hwVec (b : LieAlgebra.Basis ι H) (lam : Dual K H) (i : ι) :
    ⁅b.e i, hwVec b lam⁆ = 0 := by
  have _ : H.IsCartanSubalgebra := inferInstance
  have h := (b.isHighestWeightVector_iff_forall_e).mp
    (isHighestWeightVector_irreducibleQuotientGenerator b.base lam)
  exact h.2.2 i

/-- Normalization of `irreducibleShapovalovForm` on `hwVec b lam`. -/
@[simp] theorem irreducibleShapovalovForm_hwVec_self (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    LieAlgebra.Basis.irreducibleShapovalovForm b lam (hwVec b lam) (hwVec b lam) = 1 := by
  have _ : H.IsCartanSubalgebra := inferInstance
  exact LieAlgebra.Basis.irreducibleShapovalovForm_generator_self b lam

/-- The path state `|v_p⟩ = E_{j_n}^- ⋯ E_{j_1}^- |Λ⟩` in `L(lam)` defined by `p : List ι`. -/
noncomputable def pathState (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) :
    irreducibleQuotient b.base lam :=
  lowerWord b p (hwVec b lam)

omit [H.IsCartanSubalgebra] in
/-- Definitional unfolding of `pathState`. -/
theorem pathState_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) :
    pathState b lam p = lowerWord b p (hwVec b lam) := (rfl)

omit [H.IsCartanSubalgebra] in
@[simp] theorem pathState_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    pathState b lam [] = hwVec b lam := by
  simp [pathState]

@[simp] theorem pathState_cons (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (j : ι) (js : List ι) :
    pathState b lam (j :: js) = ⁅b.f j, pathState b lam js⁆ := by
  have _ : H.IsCartanSubalgebra := inferInstance
  simp [pathState]

omit [H.IsCartanSubalgebra] in
/-- Splitting a concatenated path `p ++ q` expresses `pathState` via `lowerWord` on the suffix
state. -/
theorem pathState_append (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) :
    pathState b lam (p ++ q) = lowerWord b p (pathState b lam q) := by
  rw [pathState_def, lowerWord_append, ← pathState_def]

/-- Every `pathState b lam p` is a weight vector of weight `pathWeight b lam p`. -/
theorem lie_cartan_pathState (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) (x : H) :
    ⁅(x : L), pathState b lam p⁆ = pathWeight b lam p x • pathState b lam p :=
  lie_cartan_lowerWord b (lie_cartan_hwVec b lam) p x

/-- Every `pathState b lam p` lies in the generalized weight space of `pathWeight b lam p`. -/
theorem pathState_mem_genWeightSpace (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) :
    pathState b lam p ∈
      genWeightSpace (irreducibleQuotient b.base lam) ((pathWeight b lam p : Dual K H) : H → K) :=
  weightSpace_le_genWeightSpace _ _ <|
    (mem_weightSpace _ _).mpr fun x ↦ by
      simpa [LieSubalgebra.coe_bracket_of_module] using lie_cartan_pathState b lam p x

/-- A path `p : List ι` is a path in the weight diagram of `L(lam)` if every suffix of `p`
reaches a weight with nontrivial generalized weight space in `L(lam)`. -/
def IsWeightPath (b : LieAlgebra.Basis ι H) (lam : Dual K H) : List ι → Prop
  | [] => True
  | j :: js =>
    genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam (j :: js) : Dual K H) : H → K) ≠ ⊥ ∧
    IsWeightPath b lam js

@[simp] theorem isWeightPath_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    IsWeightPath b lam [] := trivial

@[simp] theorem isWeightPath_cons_iff (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (j : ι) (js : List ι) :
    IsWeightPath b lam (j :: js) ↔
      genWeightSpace (irreducibleQuotient b.base lam)
        ((pathWeight b lam (j :: js) : Dual K H) : H → K) ≠ ⊥ ∧
      IsWeightPath b lam js :=
  Iff.rfl

/-- Every weight-diagram path ends at a weight with nontrivial generalized weight space. -/
theorem IsWeightPath.genWeightSpace_ne_bot {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    {p : List ι} (hp : IsWeightPath b lam p) :
    genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam p : Dual K H) : H → K) ≠ ⊥ := by
  cases p with
  | nil =>
    simpa using
      (isHighestWeightVector_irreducibleQuotientGenerator b.base lam).genWeightSpace_ne_bot
  | cons _ _ => exact hp.1

/-- The Shapovalov inner product `⟨v_p | v_q⟩` of two path states in `L(lam)`. -/
noncomputable def pathInner (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) : K :=
  LieAlgebra.Basis.irreducibleShapovalovForm b lam (pathState b lam p) (pathState b lam q)

/-- Definitional unfolding of `pathInner`. -/
theorem pathInner_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) :
    pathInner b lam p q =
      LieAlgebra.Basis.irreducibleShapovalovForm b lam
        (pathState b lam p) (pathState b lam q) := (rfl)

@[simp] theorem pathInner_nil_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    pathInner b lam [] [] = 1 := by
  simp [pathInner]

/-- Symmetry of `pathInner`: `⟨v_p | v_q⟩ = ⟨v_q | v_p⟩`. -/
theorem pathInner_comm (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) :
    pathInner b lam p q = pathInner b lam q p :=
  LieAlgebra.Basis.irreducibleShapovalovForm_comm b lam _ _

/-- Vanishing of `pathInner` when the left path state is zero. -/
theorem pathInner_eq_zero_of_pathState_eq_zero_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {p : List ι} (hp : pathState b lam p = 0) (q : List ι) :
    pathInner b lam p q = 0 := by
  simp [pathInner, hp]

/-- Vanishing of `pathInner` when the right path state is zero. -/
theorem pathInner_eq_zero_of_pathState_eq_zero_right (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p : List ι) {q : List ι} (hq : pathState b lam q = 0) :
    pathInner b lam p q = 0 := by
  simp [pathInner, hq]

/-- Moving a lowering operator `b.f i` from the bra to a raising operator `b.e i` on the ket:
`⟨E_i^- u | v⟩ = ⟨u | E_i^+ v⟩`. -/
theorem pathInner_cons_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (p q : List ι) :
    pathInner b lam (i :: p) q =
      LieAlgebra.Basis.irreducibleShapovalovForm b lam
        (pathState b lam p) ⁅b.e i, pathState b lam q⁆ :=
  LieAlgebra.Basis.irreducibleShapovalovForm_lie_f_left b lam i _ _

/-- Moving the entire lowering word `p` from the bra to the reversed raising word on the ket:
`⟨v_p | v_q⟩ = ⟨Λ | E_{i_1}^+ ⋯ E_{i_m}^+ | v_q⟩`. -/
theorem pathInner_eq_raiseWord_reverse (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p q : List ι) :
    pathInner b lam p q =
      LieAlgebra.Basis.irreducibleShapovalovForm b lam (hwVec b lam)
        (raiseWord b p.reverse (pathState b lam q)) := by
  have hgen : ∀ (r : List ι) (v : irreducibleQuotient b.base lam),
      LieAlgebra.Basis.irreducibleShapovalovForm b lam (lowerWord b r (hwVec b lam)) v =
        LieAlgebra.Basis.irreducibleShapovalovForm b lam
          (hwVec b lam) (raiseWord b r.reverse v) := by
    intro r
    induction r with
    | nil => intro v; simp
    | cons i is ih =>
      intro v
      rw [lowerWord_cons, LieAlgebra.Basis.irreducibleShapovalovForm_lie_f_left, ih,
        List.reverse_cons, raiseWord_append, raiseWord_cons, raiseWord_nil]
  exact hgen p (pathState b lam q)

/-- Distinct path weights imply orthogonal path states under the Shapovalov form. -/
theorem pathInner_eq_zero_of_weight_ne (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {p q : List ι} (hne : pathWeight b lam p ≠ pathWeight b lam q) :
    pathInner b lam p q = 0 := by
  have hfn : ((pathWeight b lam p : Dual K H) : H → K) ≠
      ((pathWeight b lam q : Dual K H) : H → K) := fun h ↦
    hne (LinearMap.ext fun x ↦ congrFun h x)
  exact LieAlgebra.Basis.irreducibleShapovalovForm_eq_zero_of_genWeightSpace_ne b lam hfn
    (pathState_mem_genWeightSpace b lam p) (pathState_mem_genWeightSpace b lam q)

/-- Two path states at different levels (`p.length ≠ q.length`) have inner product zero. -/
theorem pathInner_eq_zero_of_length_ne (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {p q : List ι} (hne : p.length ≠ q.length) :
    pathInner b lam p q = 0 :=
  pathInner_eq_zero_of_weight_ne b lam (pathWeight_ne_of_length_ne b lam hne)

/-- Two path states with distinct simple-root operator multiplicities have inner product zero. -/
theorem pathInner_eq_zero_of_count_ne [DecidableEq ι] (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {p q : List ι} (hne : ∃ i : ι, p.count i ≠ q.count i) :
    pathInner b lam p q = 0 := by
  refine pathInner_eq_zero_of_weight_ne b lam fun heq ↦ ?_
  obtain ⟨i, hi⟩ := hne
  exact hi ((pathWeight_eq_iff_count_eq b lam p q).mp heq i)

omit [H.IsCartanSubalgebra] in
/-- Weighted superposition `|v_w(ω̂)⟩ = ∑_{p ∈ paths} mikhaylovCoeff(p) • |v_p⟩` over a finite
collection `paths` of lowering paths from `lam` to `w`. -/
noncomputable def mikhaylovState (b : LieAlgebra.Basis ι H) (lam : Dual K H) (ωHat : H)
    (paths : Finset (List ι)) : irreducibleQuotient b.base lam :=
  ∑ p ∈ paths, mikhaylovCoeff b lam ωHat p • pathState b lam p

/-- Bilinear expansion of `W_w = ⟨v_w(ω̂) | v_w(ω̂)⟩` into pairwise path inner products
`pathInner b lam p q`. -/
theorem shapovalovForm_mikhaylovState_self (b : LieAlgebra.Basis ι H) (lam : Dual K H) (ωHat : H)
    (paths : Finset (List ι)) :
    LieAlgebra.Basis.irreducibleShapovalovForm b lam (mikhaylovState b lam ωHat paths)
        (mikhaylovState b lam ωHat paths) =
      ∑ p ∈ paths, ∑ q ∈ paths,
        mikhaylovCoeff b lam ωHat p * mikhaylovCoeff b lam ωHat q * pathInner b lam p q := by
  simp only [mikhaylovState, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← pathInner_def, mul_assoc]
  ring

end IrreducibleModule

end Papers.arxiv_1803_02679

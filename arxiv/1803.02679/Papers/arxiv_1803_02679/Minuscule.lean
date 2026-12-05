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

public import Papers.arxiv_1803_02679.Recursion
public import TauCeti.Algebra.Lie.HighestWeight.Minuscule
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.Basic

import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.Algebra.Lie.Presentation.Serre.Basis

/-!
# Minuscule Representations, Path Independence, and Concrete Examples

This module formalizes the minuscule-representation inner-product theory of Section 4.2 together
with the Section 1 `A_3` fundamental representation example and the Section 4.2 `A_4` diagram and
table of minuscule fundamental weights in Chuanzhong Li, Zhisheng Liu, and Bao Shou, *Inner Product
in Highest-Weight Representation* (`arXiv:1803.02679v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_02679.HasMinusculeStrings`: the simple-root string condition
  `nu (b.h' i) ∈ {-1, 0, 1}` on every weight `nu` of `L(lam)` over any characteristic-zero field
  with a splitting Cartan subalgebra.
* `Papers.arxiv_1803_02679.IsMinuscule.hasMinusculeStrings`: derivation of `HasMinusculeStrings`
  from TauCeti's canonical `TauCeti.IsMinuscule b.base lam` predicate over an algebraically closed
  field of characteristic zero.
* `Papers.arxiv_1803_02679.lie_e_pathState_cons_of_hasMinusculeStrings` and
  `Papers.arxiv_1803_02679.pathInner_self_eq_one_of_hasMinusculeStrings`: single-step raising
  inversion `E_i^+ E_i^- |v_p⟩ = |v_p⟩` and unit norm `⟨v_p | v_p⟩ = 1` for every valid
  weight-diagram path in a minuscule representation.
* `Papers.arxiv_1803_02679.pathState_eq_of_hasMinusculeStrings` and
  `Papers.arxiv_1803_02679.pathInner_eq_one_of_hasMinusculeStrings`: path independence of path
  states and unit Shapovalov inner product `⟨v_p | v_q⟩ = 1` for all valid weight-diagram paths
  reaching the same weight under `HasMinusculeStrings`.
* `Papers.arxiv_1803_02679.pathState_eq_of_isMinuscule` and
  `Papers.arxiv_1803_02679.pathInner_eq_one_of_isMinuscule`: headline path-independence and
  unit-inner-product theorems stated directly on `TauCeti.IsMinuscule`.
* `Papers.arxiv_1803_02679.IsMinusculeFundamentalNode`: Bourbaki-indexed minuscule fundamental
  nodes across all simple Dynkin types, together with family-by-family characterization lemmas.
* `Papers.arxiv_1803_02679.a3Path1`, `Papers.arxiv_1803_02679.a3Path2`,
  `Papers.arxiv_1803_02679.a3LowestPath`, `Papers.arxiv_1803_02679.a4PathMid1`,
  `Papers.arxiv_1803_02679.a4PathMid2`, `Papers.arxiv_1803_02679.a4PathLowest1`,
  `Papers.arxiv_1803_02679.a4PathLowest2`: explicit `A_3` (`ρ_2`) and `A_4` (`ρ_2`) paths with
  verified Dynkin labels, state equalities, and exact unit Shapovalov inner products.

## Source correspondence

* Section 1, Example 1 (`L109--133`, Fig. 1): `a3Path1`, `a3Path2`, `a3LowestPath`,
  `a3Path1_isWeightPath`, `a3Path2_isWeightPath`, `a3LowestPath_isWeightPath`,
  `a3Path1_dynkinLabels`, `a3Path2_dynkinLabels`, `a3Path1_state_eq_a3Path2`,
  `a3Path_inner_eq_one`, `a3LowestPath_inner_eq_one`.
* Section 4.2, Minuscule string bound (`L708--709`): `HasMinusculeStrings`,
  `IsMinuscule.hasMinusculeStrings`.
* Section 4.2, `A_4` fundamental representation `ρ_2` weight diagram (`L710--721`): `a4PathMid1`,
  `a4PathMid2`, `a4PathLowest1`, `a4PathLowest2`, `a4PathMid1_isWeightPath`,
  `a4PathMid2_isWeightPath`, `a4PathMid1_state_eq_a4PathMid2`, `a4PathMid_dynkinLabels`,
  `a4PathLowest_dynkinLabels`, `a4PathMid_inner_eq_one`, `a4PathLowest_inner_eq_one`.
* Section 4.2, Table 1 (`L723--738`): `IsMinusculeFundamentalNode` and its type-by-type
  lemmas. Note on node numbering: Table 1 follows Green's numbering (`E_6`: `1, 5`; `E_7`: `6`),
  whereas `TauCeti.DynkinType` uses Bourbaki 0-indexed numbering (`Fin t.rank`), under which the
  minuscule fundamental nodes of `E_6` are `0, 5` (Bourbaki `1, 6`) and the minuscule fundamental
  node of `E_7` is `6` (Bourbaki `7`); for `A_n`, `B_n`, `C_n`, `D_n` the 1-indexed labels shift
  by `-1` to `Fin n`.
* Section 4.2, single-path unit norm (`L744--746`): `pathInner_self_eq_one_of_hasMinusculeStrings`,
  `pathState_ne_zero_of_hasMinusculeStrings`.
* Section 4.2, Theorem 6 (`L750--781`, Eqs. (4.7)--(4.8), Fig. 2(a)--(b)):
  `lie_e_pathState_cons_of_hasMinusculeStrings`, `pathInner_cons_same_of_hasMinusculeStrings`,
  `pathInner_cons_swap_of_hasMinusculeStrings`, `pathState_eq_of_hasMinusculeStrings`,
  `pathInner_eq_one_of_hasMinusculeStrings`, `pathState_eq_of_isMinuscule`,
  `pathInner_eq_one_of_isMinuscule`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace Papers.arxiv_1803_02679

universe u v w

/-! ### 1. Minuscule simple-root string condition -/

section MinusculeStrings

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A highest-weight module `L(lam)` has minuscule simple-root strings if every weight `nu` with
nontrivial generalized weight space in `L(lam)` takes values in `{-1, 0, 1}` on every simple
coroot generator `b.h' i`. -/
def HasMinusculeStrings (b : LieAlgebra.Basis ι H) (lam : Dual K H) : Prop :=
  ∀ nu : Dual K H,
    genWeightSpace (irreducibleQuotient b.base lam) (nu : H → K) ≠ ⊥ →
      ∀ i : ι, nu (b.h' i) = -1 ∨ nu (b.h' i) = 0 ∨ nu (b.h' i) = 1

/-- Definitional unfolding of `HasMinusculeStrings`. -/
theorem hasMinusculeStrings_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    HasMinusculeStrings b lam =
      (∀ nu : Dual K H,
        genWeightSpace (irreducibleQuotient b.base lam) (nu : H → K) ≠ ⊥ →
          ∀ i : ι, nu (b.h' i) = -1 ∨ nu (b.h' i) = 0 ∨ nu (b.h' i) = 1) := (rfl)

/-- Characterizing `HasMinusculeStrings` by the `{-1, 0, 1}` bound on simple coroots. -/
@[simp] theorem hasMinusculeStrings_iff (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    HasMinusculeStrings b lam ↔
      ∀ nu : Dual K H,
        genWeightSpace (irreducibleQuotient b.base lam) (nu : H → K) ≠ ⊥ →
          ∀ i : ι, nu (b.h' i) = -1 ∨ nu (b.h' i) = 0 ∨ nu (b.h' i) = 1 :=
  Iff.rfl

/-- Every minuscule highest weight in the sense of `TauCeti.IsMinuscule` satisfies
`HasMinusculeStrings`. -/
theorem IsMinuscule.hasMinusculeStrings [IsAlgClosed K] {b : LieAlgebra.Basis ι H}
    {lam : Dual K H} (h : IsMinuscule b.base lam) :
    HasMinusculeStrings b lam := by
  intro nu hnu i
  obtain ⟨z, ⟨hzlo, hzhi⟩, hz⟩ :=
    h.exists_int_abs_le_one_apply_coroot hnu (b.baseSupportEquiv i)
  rw [IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h'] at hz
  rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl
  · left; simpa using hz
  · right; left; simpa using hz
  · right; right; simpa using hz

/-! ### 2. Path independence and unit inner products for minuscule representations -/

/-- If `nu` and `nu - α_i` are both weights of a minuscule module, then `nu(h_i) = 1`,
`(nu - α_i)(h_i) = -1`, and `nu + α_i` is not a weight of `L(lam)`. -/
theorem minuscule_edge_labels {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {nu : Dual K H} {i : ι}
    (hnu : genWeightSpace (irreducibleQuotient b.base lam) (nu : H → K) ≠ ⊥)
    (hsub : genWeightSpace (irreducibleQuotient b.base lam)
      ((nu - b.baseSupp i : Dual K H) : H → K) ≠ ⊥) :
    nu (b.h' i) = 1 ∧
      (nu - b.baseSupp i) (b.h' i) = -1 ∧
      genWeightSpace (irreducibleQuotient b.base lam)
        ((nu + b.baseSupp i : Dual K H) : H → K) = ⊥ := by
  have _ : HasUniqueDiv L := .of_isTorsionFree K L
  have hbase : b.baseSupp i (b.h' i) = (2 : K) := by
    rw [b.baseSupp_apply_h', b.A_diag_eq_two, Int.cast_ofNat]
  have h1 := hm nu hnu i
  have h2 := hm (nu - b.baseSupp i) hsub i
  rw [LinearMap.sub_apply, hbase] at h2
  have hval : nu (b.h' i) = 1 := by
    rcases h1 with h1 | h1 | h1
    · rw [h1] at h2
      rcases h2 with h2 | h2 | h2 <;> norm_num at h2
    · rw [h1] at h2
      rcases h2 with h2 | h2 | h2 <;> norm_num at h2
    · exact h1
  refine ⟨hval, ?_, ?_⟩
  · rw [LinearMap.sub_apply, hval, hbase]
    norm_num
  · by_contra htop
    have h3 := hm (nu + b.baseSupp i) htop i
    rw [LinearMap.add_apply, hval, hbase] at h3
    rcases h3 with h3 | h3 | h3 <;> norm_num at h3

/-- In a minuscule module, every valid weight-diagram step `i :: p'` starts from a weight with
`pathWeight b lam p' (b.h' i) = 1`, annihilated by `b.e i`, and raising by `b.e i` inverts the
lowering step `b.f i`. -/
theorem lie_e_pathState_cons_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {i : ι} {p' : List ι}
    (hp : IsWeightPath b lam (i :: p')) :
    ⁅b.e i, pathState b lam p'⁆ = 0 ∧
      pathWeight b lam p' (b.h' i) = 1 ∧
      ⁅b.e i, pathState b lam (i :: p')⁆ = pathState b lam p' := by
  have hp' : IsWeightPath b lam p' := ((isWeightPath_cons_iff b lam i p').mp hp).2
  have hnu : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam p' : Dual K H) : H → K) ≠ ⊥ := hp'.genWeightSpace_ne_bot
  have hsub : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam p' - b.baseSupp i : Dual K H) : H → K) ≠ ⊥ := by
    simpa [pathWeight_cons] using ((isWeightPath_cons_iff b lam i p').mp hp).1
  obtain ⟨hval, _, hbot⟩ := minuscule_edge_labels hm hnu hsub
  have he : ⁅b.e i, pathState b lam p'⁆ = 0 := by
    have hmem := lie_e_pathState_mem_genWeightSpace b lam p' i
    rw [hbot] at hmem
    exact hmem
  refine ⟨he, hval, ?_⟩
  rw [pathState_cons, lie_e_f_eq_lie_h_add]
  change ⁅(b.h' i : L), pathState b lam p'⁆ + ⁅b.f i, ⁅b.e i, pathState b lam p'⁆⁆ =
    pathState b lam p'
  rw [lie_cartan_pathState, hval, one_smul, he, lie_zero, add_zero]

/-- Every valid weight-diagram path state in a minuscule module has Shapovalov norm `1`. -/
theorem pathInner_self_eq_one_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {p : List ι} (hp : IsWeightPath b lam p) :
    pathInner b lam p p = 1 := by
  induction p with
  | nil => exact pathInner_nil_nil b lam
  | cons i p' ih =>
    have hp' : IsWeightPath b lam p' := ((isWeightPath_cons_iff b lam i p').mp hp).2
    have hinv := (lie_e_pathState_cons_of_hasMinusculeStrings hm hp).2.2
    rw [pathInner_cons_left, hinv, ← pathInner_def]
    exact ih hp'

/-- Every valid weight-diagram path state in a minuscule module is nonzero. -/
theorem pathState_ne_zero_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {p : List ι} (hp : IsWeightPath b lam p) :
    pathState b lam p ≠ 0 := by
  intro h0
  have h1 := pathInner_self_eq_one_of_hasMinusculeStrings hm hp
  rw [pathInner_eq_zero_of_pathState_eq_zero_left b lam h0 p] at h1
  exact zero_ne_one h1

omit [Fintype ι] [H.IsCartanSubalgebra] in
private lemma lieBasis_A_le_zero_of_ne {ι : Type w} [Finite ι] (b : LieAlgebra.Basis ι H)
    {i j : ι} (hij : i ≠ j) :
    b.A i j ≤ 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq := congr_fun₂ b.cartanMatrix_base_eq (b.baseSupportEquiv i) (b.baseSupportEquiv j)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at heq
  rw [← heq]
  exact b.base.cartanMatrix_le_zero_of_ne (b.baseSupportEquiv i) (b.baseSupportEquiv j)
    (b.baseSupportEquiv.injective.ne hij)

omit [H.IsCartanSubalgebra] in
private lemma lie_f_f_comm_of_A_eq_zero (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {i j : ι} (hA : b.A j i = 0) (v : irreducibleQuotient b.base lam) :
    ⁅b.f j, ⁅b.f i, v⁆⁆ = ⁅b.f i, ⁅b.f j, v⁆⁆ := by
  have hcomm : ⁅b.f i, b.f j⁆ = 0 :=
    (isSerreSystem_lieBasis b).lie_F_F_of_eq_zero (by simpa [Matrix.transpose_apply] using hA)
  have hcomm' : ⁅b.f j, b.f i⁆ = 0 := by
    rw [← neg_eq_zero, ← lie_skew, neg_neg]
    exact hcomm
  rw [leibniz_lie, hcomm', zero_lie, zero_add]

private lemma pathState_cons_cons_comm_of_A_eq_zero (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {i j : ι} (hA : b.A j i = 0) (r : List ι) :
    pathState b lam (j :: i :: r) = pathState b lam (i :: j :: r) := by
  rw [pathState_cons, pathState_cons, pathState_cons, pathState_cons]
  exact lie_f_f_comm_of_A_eq_zero b lam hA (pathState b lam r)

private lemma pathState_append_cons_cons_comm_of_A_eq_zero (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (pref : List ι) {i j : ι} (hA : b.A j i = 0) (r : List ι) :
    pathState b lam (pref ++ j :: i :: r) = pathState b lam (pref ++ i :: j :: r) := by
  rw [pathState_append, pathState_append, pathState_cons_cons_comm_of_A_eq_zero b lam hA r]

private lemma isWeightPath_cons_of_pathInner_ne_zero (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {j : ι} {js : List ι} (hne : pathInner b lam (j :: js) (j :: js) ≠ 0)
    (hjs : IsWeightPath b lam js) :
    IsWeightPath b lam (j :: js) :=
  (isWeightPath_cons_iff b lam j js).mpr
    ⟨genWeightSpace_ne_bot_of_pathInner_ne_zero b lam hne, hjs⟩

private lemma lie_f_pathState_mem_genWeightSpace (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p : List ι) (i : ι) :
    ⁅b.f i, pathState b lam p⁆ ∈
      genWeightSpace (irreducibleQuotient b.base lam)
        ((pathWeight b lam p - b.baseSupp i : Dual K H) : H → K) := by
  simpa [pathState_cons, pathWeight_cons] using pathState_mem_genWeightSpace b lam (i :: p)

private lemma minuscule_diamond_step {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {j i : ι} (hji : j ≠ i) {p' q' : List ι}
    (hp : IsWeightPath b lam (j :: p')) (hq : IsWeightPath b lam (i :: q'))
    (hwt : pathWeight b lam (j :: p') = pathWeight b lam (i :: q')) :
    b.A j i = 0 ∧
      ∃ r₀ : List ι, r₀.length + 1 = p'.length ∧
        IsWeightPath b lam (i :: r₀) ∧ IsWeightPath b lam (j :: r₀) ∧
        pathWeight b lam (i :: r₀) = pathWeight b lam p' ∧
        pathWeight b lam (j :: r₀) = pathWeight b lam q' := by
  have _ : HasUniqueDiv L := .of_isTorsionFree K L
  have hp' : IsWeightPath b lam p' := ((isWeightPath_cons_iff b lam j p').mp hp).2
  have hq' : IsWeightPath b lam q' := ((isWeightPath_cons_iff b lam i q').mp hq).2
  set mu := pathWeight b lam (j :: p')
  have hmu_i : mu (b.h' i) = -1 := by
    have hsub : genWeightSpace (irreducibleQuotient b.base lam)
        ((pathWeight b lam q' - b.baseSupp i : Dual K H) : H → K) ≠ ⊥ := by
      simpa [pathWeight_cons] using ((isWeightPath_cons_iff b lam i q').mp hq).1
    simpa [mu, hwt, pathWeight_cons] using
      (minuscule_edge_labels hm hq'.genWeightSpace_ne_bot hsub).2.1
  have hp'_wt : pathWeight b lam p' = mu + b.baseSupp j := by
    simp only [mu, pathWeight_cons, sub_add_cancel]
  have hq'_wt : pathWeight b lam q' = mu + b.baseSupp i := by
    simp only [mu, hwt, pathWeight_cons, sub_add_cancel]
  have hp'_hi : pathWeight b lam p' (b.h' i) = -1 + (b.A j i : K) := by
    rw [hp'_wt, LinearMap.add_apply, hmu_i, b.baseSupp_apply_h']
  have hAle : b.A j i ≤ 0 := lieBasis_A_le_zero_of_ne b hji
  have hA0 : b.A j i = 0 := by
    have hstr := hm (pathWeight b lam p') hp'.genWeightSpace_ne_bot i
    rw [hp'_hi] at hstr
    have hcast : b.A j i = 0 ∨ b.A j i = 1 ∨ b.A j i = 2 := by
      rcases hstr with h | h | h
      · exact Or.inl <| Int.cast_injective (α := K) (by push_cast; linear_combination h)
      · exact Or.inr <| Or.inl <| Int.cast_injective (α := K) (by push_cast; linear_combination h)
      · exact Or.inr <| Or.inr <| Int.cast_injective (α := K) (by push_cast; linear_combination h)
    omega
  have hp'_hi_neg1 : pathWeight b lam p' (b.h' i) = -1 := by
    rw [hp'_hi, hA0, Int.cast_zero, add_zero]
  have hf_bot : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam p' - b.baseSupp i : Dual K H) : H → K) = ⊥ := by
    by_contra hne
    have hstr := hm (pathWeight b lam p' - b.baseSupp i) hne i
    have hbase : b.baseSupp i (b.h' i) = (2 : K) := by
      rw [b.baseSupp_apply_h', b.A_diag_eq_two, Int.cast_ofNat]
    rw [LinearMap.sub_apply, hp'_hi_neg1, hbase] at hstr
    rcases hstr with h | h | h <;> norm_num at h
  have hf_zero : ⁅b.f i, pathState b lam p'⁆ = 0 := by
    have hmem := lie_f_pathState_mem_genWeightSpace b lam p' i
    rwa [hf_bot] at hmem
  have he_ne_zero : ⁅b.e i, pathState b lam p'⁆ ≠ 0 := by
    intro he0
    have hcomm := lie_e_f_eq_lie_h_add b i (pathState b lam p')
    rw [hf_zero, lie_zero, he0, lie_zero, add_zero] at hcomm
    change 0 = ⁅(b.h' i : L), pathState b lam p'⁆ at hcomm
    rw [lie_cartan_pathState b lam p' (b.h' i), hp'_hi_neg1, neg_one_smul, zero_eq_neg] at hcomm
    exact pathState_ne_zero_of_hasMinusculeStrings hm hp' hcomm
  have hmem := lie_e_pathState_mem_span_weightPaths b lam p' i hp'
  have hnonempty : ({ v : irreducibleQuotient b.base lam |
      ∃ r : List ι, r.length + 1 = p'.length ∧ IsWeightPath b lam r ∧
        pathWeight b lam r = pathWeight b lam p' + b.baseSupp i ∧
        v = pathState b lam r }).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact he_ne_zero hmem
  obtain ⟨_, r₀, hrlen, hrpath, hrwt, _⟩ := hnonempty
  have hir_wt : pathWeight b lam (i :: r₀) = pathWeight b lam p' := by
    rw [pathWeight_cons, hrwt, add_sub_cancel_right]
  have hjr_wt : pathWeight b lam (j :: r₀) = pathWeight b lam q' := by
    rw [pathWeight_cons, hrwt, hp'_wt, hq'_wt]; abel
  refine ⟨hA0, r₀, hrlen, (isWeightPath_cons_iff b lam i r₀).mpr ?_,
    (isWeightPath_cons_iff b lam j r₀).mpr ?_, hir_wt, hjr_wt⟩
  · exact ⟨by rw [hir_wt]; exact hp'.genWeightSpace_ne_bot, hrpath⟩
  · exact ⟨by rw [hjr_wt]; exact hq'.genWeightSpace_ne_bot, hrpath⟩

/-- Path independence of path states in a minuscule module: any two valid weight-diagram paths
reaching the same weight define the exact same state vector in `L(lam)`. -/
theorem pathState_eq_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {p q : List ι}
    (hp : IsWeightPath b lam p) (hq : IsWeightPath b lam q)
    (hwt : pathWeight b lam p = pathWeight b lam q) :
    pathState b lam p = pathState b lam q := by
  have haux : ∀ n : ℕ, ∀ p q : List ι, p.length = n →
      IsWeightPath b lam p → IsWeightPath b lam q →
      pathWeight b lam p = pathWeight b lam q →
      pathState b lam p = pathState b lam q := by
    intro n
    induction n with
    | zero =>
      intro p q hplen _ _ hwt
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero hplen
      have hqlen : q.length = 0 := by
        by_contra hne
        exact pathWeight_ne_of_length_ne b lam (by omega : p.length ≠ q.length) hwt
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero hqlen
      rw [hp0, hq0]
    | succ m ih =>
      intro p q hplen hp hq hwt
      cases p with
      | nil => simp at hplen
      | cons j p' =>
        cases q with
        | nil =>
          exfalso
          exact pathWeight_ne_of_length_ne b lam (by simp) hwt
        | cons i q' =>
          have hp' : IsWeightPath b lam p' := ((isWeightPath_cons_iff b lam j p').mp hp).2
          have hq' : IsWeightPath b lam q' := ((isWeightPath_cons_iff b lam i q').mp hq).2
          have hp'len : p'.length = m := Nat.succ.inj hplen
          by_cases hji : j = i
          · subst hji
            have hwt' : pathWeight b lam p' = pathWeight b lam q' := by
              have h := hwt
              rw [pathWeight_cons, pathWeight_cons] at h
              exact sub_left_inj.mp h
            rw [pathState_cons, pathState_cons, ih p' q' hp'len hp' hq' hwt']
          · obtain ⟨hA0, r₀, hrlen, hir_path, hjr_path, hir_wt, hjr_wt⟩ :=
              minuscule_diamond_step hm hji hp hq hwt
            have hp'_eq : pathState b lam p' = pathState b lam (i :: r₀) :=
              ih p' (i :: r₀) hp'len hp' hir_path hir_wt.symm
            have hq'_eq : pathState b lam q' = pathState b lam (j :: r₀) := by
              have hq'len : q'.length = m := by
                have hlen_eq : (j :: p').length = (i :: q').length := by
                  by_contra hne
                  exact pathWeight_ne_of_length_ne b lam hne hwt
                simp only [List.length_cons] at hlen_eq
                omega
              exact ih q' (j :: r₀) hq'len hq' hjr_path hjr_wt.symm
            rw [pathState_cons, pathState_cons, hp'_eq, hq'_eq, pathState_cons, pathState_cons]
            exact lie_f_f_comm_of_A_eq_zero b lam hA0 (pathState b lam r₀)
  exact haux p.length p q rfl hp hq hwt

/-- Single-step Shapovalov inner-product reduction when two paths end with the same simple
root `i`. -/
theorem pathInner_cons_same_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) (i : ι) (p' q' : List ι)
    (hq : IsWeightPath b lam (i :: q')) :
    pathInner b lam (i :: p') (i :: q') = pathInner b lam p' q' := by
  have hinv := (lie_e_pathState_cons_of_hasMinusculeStrings hm hq).2.2
  rw [pathInner_cons_left, hinv, ← pathInner_def]

/-- Diamond Shapovalov inner-product reduction when two paths end with distinct orthogonal simple
roots `j, i` (`b.A j i = 0`). -/
theorem pathInner_cons_swap_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {i j : ι} (hA : b.A j i = 0) (p'' q'' : List ι)
    (hq : IsWeightPath b lam (i :: j :: q'')) :
    pathInner b lam (j :: i :: p'') (i :: j :: q'') = pathInner b lam p'' q'' := by
  have hq' : IsWeightPath b lam (j :: q'') := ((isWeightPath_cons_iff b lam i _).mp hq).2
  rw [pathInner_def, pathState_cons_cons_comm_of_A_eq_zero b lam hA p'', ← pathInner_def,
    pathInner_cons_same_of_hasMinusculeStrings hm i (j :: p'') (j :: q'') hq,
    pathInner_cons_same_of_hasMinusculeStrings hm j p'' q'' hq']

/-- In a minuscule module, the Shapovalov inner product of any two valid path states reaching the
same weight is `1`. -/
theorem pathInner_eq_one_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hm : HasMinusculeStrings b lam) {p q : List ι}
    (hp : IsWeightPath b lam p) (hq : IsWeightPath b lam q)
    (hwt : pathWeight b lam p = pathWeight b lam q) :
    pathInner b lam p q = 1 := by
  rw [pathInner_def, pathState_eq_of_hasMinusculeStrings hm hp hq hwt, ← pathInner_def]
  exact pathInner_self_eq_one_of_hasMinusculeStrings hm hq

/-- Path independence of path states for any minuscule highest weight `TauCeti.IsMinuscule`. -/
theorem pathState_eq_of_isMinuscule [IsAlgClosed K] {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (h : IsMinuscule b.base lam) {p q : List ι}
    (hp : IsWeightPath b lam p) (hq : IsWeightPath b lam q)
    (hwt : pathWeight b lam p = pathWeight b lam q) :
    pathState b lam p = pathState b lam q :=
  pathState_eq_of_hasMinusculeStrings (IsMinuscule.hasMinusculeStrings h) hp hq hwt

/-- For any minuscule highest weight `TauCeti.IsMinuscule`, the Shapovalov inner product of states
defined by valid weight-diagram paths reaching the same weight equals `1`. -/
theorem pathInner_eq_one_of_isMinuscule [IsAlgClosed K] {b : LieAlgebra.Basis ι H}
    {lam : Dual K H} (h : IsMinuscule b.base lam) {p q : List ι}
    (hp : IsWeightPath b lam p) (hq : IsWeightPath b lam q)
    (hwt : pathWeight b lam p = pathWeight b lam q) :
    pathInner b lam p q = 1 :=
  pathInner_eq_one_of_hasMinusculeStrings (IsMinuscule.hasMinusculeStrings h) hp hq hwt

end MinusculeStrings

/-! ### 3. Classification of minuscule fundamental weights -/

section MinusculeTable

/-- Bourbaki 0-indexed classification of minuscule fundamental weights across all simple Dynkin
types (`Fin t.rank`). -/
def IsMinusculeFundamentalNode : (t : DynkinType) → Fin t.rank → Prop
  | .A _, _ => True
  | .B n, i => i.1 + 1 = n
  | .C _, i => i.1 = 0
  | .D n, i => i.1 = 0 ∨ i.1 + 2 = n ∨ i.1 + 1 = n
  | .E6, i => i.1 = 0 ∨ i.1 = 5
  | .E7, i => i.1 = 6
  | .E8, _ => False
  | .F4, _ => False
  | .G2, _ => False

@[simp] theorem isMinusculeFundamentalNode_A (n : ℕ) (i : Fin n) :
    IsMinusculeFundamentalNode (.A n) i := trivial

@[simp] theorem isMinusculeFundamentalNode_B_iff (n : ℕ) (i : Fin n) :
    IsMinusculeFundamentalNode (.B n) i ↔ i.1 + 1 = n := Iff.rfl

@[simp] theorem isMinusculeFundamentalNode_C_iff (n : ℕ) (i : Fin n) :
    IsMinusculeFundamentalNode (.C n) i ↔ i.1 = 0 := Iff.rfl

@[simp] theorem isMinusculeFundamentalNode_D_iff (n : ℕ) (i : Fin n) :
    IsMinusculeFundamentalNode (.D n) i ↔ i.1 = 0 ∨ i.1 + 2 = n ∨ i.1 + 1 = n := Iff.rfl

@[simp] theorem isMinusculeFundamentalNode_E6_iff (i : Fin 6) :
    IsMinusculeFundamentalNode .E6 i ↔ i.1 = 0 ∨ i.1 = 5 := Iff.rfl

@[simp] theorem isMinusculeFundamentalNode_E7_iff (i : Fin 7) :
    IsMinusculeFundamentalNode .E7 i ↔ i.1 = 6 := Iff.rfl

@[simp] theorem not_isMinusculeFundamentalNode_E8 (i : Fin 8) :
    ¬ IsMinusculeFundamentalNode .E8 i := not_false

@[simp] theorem not_isMinusculeFundamentalNode_F4 (i : Fin 4) :
    ¬ IsMinusculeFundamentalNode .F4 i := not_false

@[simp] theorem not_isMinusculeFundamentalNode_G2 (i : Fin 2) :
    ¬ IsMinusculeFundamentalNode .G2 i := not_false

/-- Type `B_n` (`n ≥ 2`) has a unique minuscule fundamental node, namely the spin node `n - 1`. -/
theorem isMinusculeFundamentalNode_B_unique {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    IsMinusculeFundamentalNode (.B n) i ↔ i = ⟨n - 1, by omega⟩ := by
  rw [isMinusculeFundamentalNode_B_iff, Fin.ext_iff]; dsimp only; omega

/-- Type `C_n` (`n ≥ 3`) has a unique minuscule fundamental node, namely the vector node `0`. -/
theorem isMinusculeFundamentalNode_C_unique {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    IsMinusculeFundamentalNode (.C n) i ↔ i = ⟨0, by omega⟩ := by
  rw [isMinusculeFundamentalNode_C_iff, Fin.ext_iff]

/-- Type `D_n` (`n ≥ 4`) has exactly three minuscule fundamental nodes: `0`, `n - 2`, and `n - 1`.
-/
theorem isMinusculeFundamentalNode_D_iff_eq {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    IsMinusculeFundamentalNode (.D n) i ↔
      i = ⟨0, by omega⟩ ∨ i = ⟨n - 2, by omega⟩ ∨ i = ⟨n - 1, by omega⟩ := by
  rw [isMinusculeFundamentalNode_D_iff]; simp only [Fin.ext_iff]; omega

/-- Types `E_8`, `F_4`, and `G_2` admit no minuscule fundamental weights. -/
theorem not_exists_isMinusculeFundamentalNode_exceptional :
    (¬ ∃ i : Fin 8, IsMinusculeFundamentalNode .E8 i) ∧
      (¬ ∃ i : Fin 4, IsMinusculeFundamentalNode .F4 i) ∧
      (¬ ∃ i : Fin 2, IsMinusculeFundamentalNode .G2 i) :=
  ⟨fun ⟨i, hi⟩ ↦ not_isMinusculeFundamentalNode_E8 i hi,
   fun ⟨i, hi⟩ ↦ not_isMinusculeFundamentalNode_F4 i hi,
   fun ⟨i, hi⟩ ↦ not_isMinusculeFundamentalNode_G2 i hi⟩

end MinusculeTable

/-! ### 4. Concrete `A_3` (`ρ_2`) and `A_4` (`ρ_2`) examples -/

section ConcreteExamples

private lemma algWeight_map {ι R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (A : Matrix ι ι ℤ) (lam : ι → R) (p : List ι) (i : ι) :
    algWeight A (fun k ↦ f (lam k)) p i = f (algWeight A lam p i) := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih]

private lemma algRaise_map {ι R S : Type*} [DecidableEq ι] [Ring R] [Ring S] (f : R →+* S)
    (A : Matrix ι ι ℤ) (lam : ι → R) (a : ι) (q : List ι) :
    algRaise A (fun k ↦ f (lam k)) a q =
      (algRaise A lam a q).map fun (c, r) ↦ (f c, r) := by
  induction q with
  | nil => simp
  | cons j js ih =>
    simp only [algRaise_cons, List.map_append, List.map_map, ih]
    congr 1; by_cases haj : a = j <;> simp [haj, algWeight_map]

private lemma algInner_map {ι R S : Type*} [DecidableEq ι] [Ring R] [Ring S] (f : R →+* S)
    (A : Matrix ι ι ℤ) (lam : ι → R) (p q : List ι) :
    algInner A (fun k ↦ f (lam k)) p q = f (algInner A lam p q) := by
  induction p generalizing q with
  | nil => cases q <;> simp
  | cons i ps ih =>
    rw [algInner_cons, algInner_cons, algRaise_map, List.map_map, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun ⟨c, r⟩ _ ↦ ?_; simp [ih]

private abbrev cartanAZ (n : ℕ) :
    Matrix (Fin (DynkinType.A n).rank) (Fin (DynkinType.A n).rank) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

private abbrev lamAZ (n : ℕ) (r : Fin (DynkinType.A n).rank) :
    Fin (DynkinType.A n).rank → ℤ :=
  fun k ↦ if k = r then 1 else 0

private lemma aN_lieBasis_A_eq {n : ℕ} (hn : (DynkinType.A n).Valid) :
    ((DynkinType.A n).lieBasis hn).A = cartanAZ n := by
  rw [DynkinType.lieBasis_A_eq, DynkinType.cartanMatrix_A]; ext i j; rfl

private lemma aN_lam_eq {n : ℕ} (hn : (DynkinType.A n).Valid)
    (r : Fin (DynkinType.A n).rank) :
    (fun k : Fin (DynkinType.A n).rank ↦
      (DynkinType.A n).fundamentalWeight hn r (((DynkinType.A n).lieBasis hn).h' k)) =
      fun k ↦ (Int.castRingHom ℚ) (lamAZ n r k) := by
  funext k; rw [(DynkinType.A n).fundamentalWeight_apply_h']; split_ifs <;> simp

private lemma aN_pathInner_eq_intCast {n : ℕ} (hn : (DynkinType.A n).Valid)
    (r : Fin (DynkinType.A n).rank) (p q : List (Fin (DynkinType.A n).rank)) :
    pathInner ((DynkinType.A n).lieBasis hn) ((DynkinType.A n).fundamentalWeight hn r) p q =
      ((algInner (cartanAZ n) (lamAZ n r) p q : ℤ) : ℚ) := by
  rw [algInner_sound, aN_lieBasis_A_eq, aN_lam_eq, algInner_map]; rfl

private def allInnerNeZero {n : ℕ} (r : Fin (DynkinType.A n).rank) :
    List (Fin (DynkinType.A n).rank) → Bool
  | [] => true
  | j :: js => decide (algInner (cartanAZ n) (lamAZ n r) (j :: js) (j :: js) ≠ 0) &&
      allInnerNeZero r js

private lemma aN_isWeightPath_of_allInnerNeZero {n : ℕ} (hn : (DynkinType.A n).Valid)
    (r : Fin (DynkinType.A n).rank) :
    ∀ p : List (Fin (DynkinType.A n).rank), allInnerNeZero r p = true →
      IsWeightPath ((DynkinType.A n).lieBasis hn) ((DynkinType.A n).fundamentalWeight hn r) p
  | [], _ => isWeightPath_nil _ _
  | j :: js, h => by
    simp only [allInnerNeZero, Bool.and_eq_true, decide_eq_true_eq] at h
    exact isWeightPath_cons_of_pathInner_ne_zero _ _
      (by rw [aN_pathInner_eq_intCast, ne_eq, Int.cast_eq_zero]; exact h.1)
      (aN_isWeightPath_of_allInnerNeZero hn r js h.2)

/-- First lowering path `E_3^- E_1^- E_2^-` from `(0, 1, 0)` to `(-1, 1, -1)` in `A_3` (`ρ_2`),
using 0-indexed simple roots `Fin (DynkinType.A 3).rank`. -/
def a3Path1 : List (Fin (DynkinType.A 3).rank) := [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]

/-- Second lowering path `E_1^- E_3^- E_2^-` from `(0, 1, 0)` to `(-1, 1, -1)` in `A_3` (`ρ_2`),
using 0-indexed simple roots `Fin (DynkinType.A 3).rank`. -/
def a3Path2 : List (Fin (DynkinType.A 3).rank) := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]

/-- Lowering path `E_2^- E_3^- E_1^- E_2^-` from `(0, 1, 0)` to the lowest weight `(0, -1, 0)` in
`A_3` (`ρ_2`). -/
def a3LowestPath : List (Fin (DynkinType.A 3).rank) := ⟨1, by decide⟩ :: a3Path1

/-- All four Shapovalov inner products between `a3Path1` and `a3Path2` in the `A_3` fundamental
representation `ρ_2` equal `1`. -/
theorem a3Path_inner_eq_one :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 3).lieBasis h3
    let lam := (DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩
    pathInner b lam a3Path1 a3Path1 = 1 ∧ pathInner b lam a3Path2 a3Path2 = 1 ∧
      pathInner b lam a3Path1 a3Path2 = 1 ∧ pathInner b lam a3Path2 a3Path1 = 1 := by
  dsimp only; simp only [aN_pathInner_eq_intCast, Int.cast_eq_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The lowest-weight path state `[1, 2, 0, 1]` in the `A_3` fundamental representation `ρ_2` has
Shapovalov norm `1`. -/
theorem a3LowestPath_inner_eq_one :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    pathInner ((DynkinType.A 3).lieBasis h3)
      ((DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩)
      a3LowestPath a3LowestPath = 1 := by
  dsimp only; rw [aN_pathInner_eq_intCast, Int.cast_eq_one]; decide

/-- The first `A_3` (`ρ_2`) path `[2, 0, 1]` is a valid weight-diagram path. -/
theorem a3Path1_isWeightPath :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    IsWeightPath ((DynkinType.A 3).lieBasis h3)
      ((DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩) a3Path1 :=
  aN_isWeightPath_of_allInnerNeZero _ _ a3Path1 (by decide)

/-- The second `A_3` (`ρ_2`) path `[0, 2, 1]` is a valid weight-diagram path. -/
theorem a3Path2_isWeightPath :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    IsWeightPath ((DynkinType.A 3).lieBasis h3)
      ((DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩) a3Path2 :=
  aN_isWeightPath_of_allInnerNeZero _ _ a3Path2 (by decide)

/-- The lowest-weight `A_3` (`ρ_2`) path `[1, 2, 0, 1]` is a valid weight-diagram path. -/
theorem a3LowestPath_isWeightPath :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    IsWeightPath ((DynkinType.A 3).lieBasis h3)
      ((DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩) a3LowestPath :=
  aN_isWeightPath_of_allInnerNeZero _ _ a3LowestPath (by decide)

/-- The first `A_3` (`ρ_2`) path `a3Path1` ends at the weight with Dynkin labels `(-1, 1, -1)`. -/
theorem a3Path1_dynkinLabels :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 3).lieBasis h3
    let lam := (DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩
    pathWeight b lam a3Path1 (b.h' ⟨0, by decide⟩) = -1 ∧
      pathWeight b lam a3Path1 (b.h' ⟨1, by decide⟩) = 1 ∧
      pathWeight b lam a3Path1 (b.h' ⟨2, by decide⟩) = -1 := by
  dsimp only; simp only [← algWeight_eq_pathWeight, aN_lieBasis_A_eq, aN_lam_eq, algWeight_map]
  refine ⟨?_, ?_, ?_⟩ <;> exact congrArg (Int.cast (R := ℚ)) (by decide)

/-- The second `A_3` (`ρ_2`) path `a3Path2` also ends at Dynkin labels `(-1, 1, -1)`. -/
theorem a3Path2_dynkinLabels :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 3).lieBasis h3
    let lam := (DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩
    pathWeight b lam a3Path2 (b.h' ⟨0, by decide⟩) = -1 ∧
      pathWeight b lam a3Path2 (b.h' ⟨1, by decide⟩) = 1 ∧
      pathWeight b lam a3Path2 (b.h' ⟨2, by decide⟩) = -1 := by
  dsimp only; simp only [← algWeight_eq_pathWeight, aN_lieBasis_A_eq, aN_lam_eq, algWeight_map]
  refine ⟨?_, ?_, ?_⟩ <;> exact congrArg (Int.cast (R := ℚ)) (by decide)

/-- The two `A_3` (`ρ_2`) paths `[2, 0, 1]` and `[0, 2, 1]` define the exact same state vector in
`L(ϖ_2)` because simple roots `1` and `3` are non-adjacent (`A_{3,1} = 0`). -/
theorem a3Path1_state_eq_a3Path2 :
    let h3 : (DynkinType.A 3).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 3).lieBasis h3
    let lam := (DynkinType.A 3).fundamentalWeight h3 ⟨1, by decide⟩
    pathState b lam a3Path1 = pathState b lam a3Path2 := by
  dsimp only
  have hA : ((DynkinType.A 3).lieBasis (DynkinType.valid_A.mpr (by decide))).A
      ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 := by
    rw [aN_lieBasis_A_eq]; decide
  exact pathState_cons_cons_comm_of_A_eq_zero _ _ hA [⟨1, by decide⟩]

/-- First path from `(0, 1, 0, 0)` to `(0, -1, 1, -1)` in `A_4` (`ρ_2`):
`α_2 → α_1 → α_3 → α_2 → α_4` (`[3, 1, 2, 0, 1]` in 0-indexed `Fin (DynkinType.A 4).rank`). -/
def a4PathMid1 : List (Fin (DynkinType.A 4).rank) :=
  [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]

/-- Second path from `(0, 1, 0, 0)` to `(0, -1, 1, -1)` in `A_4` (`ρ_2`):
`α_2 → α_3 → α_4 → α_1 → α_2` (`[1, 0, 3, 2, 1]` in 0-indexed `Fin (DynkinType.A 4).rank`). -/
def a4PathMid2 : List (Fin (DynkinType.A 4).rank) :=
  [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]

/-- First path from `(0, 1, 0, 0)` to the lowest weight `(0, 0, -1, 0)` in `A_4` (`ρ_2`). -/
def a4PathLowest1 : List (Fin (DynkinType.A 4).rank) := ⟨2, by decide⟩ :: a4PathMid1

/-- Second path from `(0, 1, 0, 0)` to the lowest weight `(0, 0, -1, 0)` in `A_4` (`ρ_2`). -/
def a4PathLowest2 : List (Fin (DynkinType.A 4).rank) := ⟨2, by decide⟩ :: a4PathMid2

/-- Both `a4PathMid1` and `a4PathMid2` end at Dynkin labels `(0, -1, 1, -1)` in `A_4` (`ρ_2`). -/
theorem a4PathMid_dynkinLabels :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 4).lieBasis h4
    let lam := (DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩
    (pathWeight b lam a4PathMid1 (b.h' ⟨0, by decide⟩) = 0 ∧
      pathWeight b lam a4PathMid1 (b.h' ⟨1, by decide⟩) = -1 ∧
      pathWeight b lam a4PathMid1 (b.h' ⟨2, by decide⟩) = 1 ∧
      pathWeight b lam a4PathMid1 (b.h' ⟨3, by decide⟩) = -1) ∧
    (pathWeight b lam a4PathMid2 (b.h' ⟨0, by decide⟩) = 0 ∧
      pathWeight b lam a4PathMid2 (b.h' ⟨1, by decide⟩) = -1 ∧
      pathWeight b lam a4PathMid2 (b.h' ⟨2, by decide⟩) = 1 ∧
      pathWeight b lam a4PathMid2 (b.h' ⟨3, by decide⟩) = -1) := by
  dsimp only; simp only [← algWeight_eq_pathWeight, aN_lieBasis_A_eq, aN_lam_eq, algWeight_map]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> exact congrArg (Int.cast (R := ℚ)) (by decide)

/-- Both `a4PathLowest1` and `a4PathLowest2` end at the lowest weight `(0, 0, -1, 0)` of `A_4`
(`ρ_2`). -/
theorem a4PathLowest_dynkinLabels :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 4).lieBasis h4
    let lam := (DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩
    (pathWeight b lam a4PathLowest1 (b.h' ⟨0, by decide⟩) = 0 ∧
      pathWeight b lam a4PathLowest1 (b.h' ⟨1, by decide⟩) = 0 ∧
      pathWeight b lam a4PathLowest1 (b.h' ⟨2, by decide⟩) = -1 ∧
      pathWeight b lam a4PathLowest1 (b.h' ⟨3, by decide⟩) = 0) ∧
    (pathWeight b lam a4PathLowest2 (b.h' ⟨0, by decide⟩) = 0 ∧
      pathWeight b lam a4PathLowest2 (b.h' ⟨1, by decide⟩) = 0 ∧
      pathWeight b lam a4PathLowest2 (b.h' ⟨2, by decide⟩) = -1 ∧
      pathWeight b lam a4PathLowest2 (b.h' ⟨3, by decide⟩) = 0) := by
  dsimp only; simp only [← algWeight_eq_pathWeight, aN_lieBasis_A_eq, aN_lam_eq, algWeight_map]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> exact congrArg (Int.cast (R := ℚ)) (by decide)

/-- The first `A_4` (`ρ_2`) path `[3, 1, 2, 0, 1]` to `(0, -1, 1, -1)` is a valid weight-diagram
path. -/
theorem a4PathMid1_isWeightPath :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    IsWeightPath ((DynkinType.A 4).lieBasis h4)
      ((DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩) a4PathMid1 :=
  aN_isWeightPath_of_allInnerNeZero _ _ a4PathMid1 (by decide)

/-- The second `A_4` (`ρ_2`) path `[1, 0, 3, 2, 1]` to `(0, -1, 1, -1)` is a valid weight-diagram
path. -/
theorem a4PathMid2_isWeightPath :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    IsWeightPath ((DynkinType.A 4).lieBasis h4)
      ((DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩) a4PathMid2 :=
  aN_isWeightPath_of_allInnerNeZero _ _ a4PathMid2 (by decide)

/-- All pairwise Shapovalov inner products between `a4PathMid1` and `a4PathMid2` at weight
`(0, -1, 1, -1)` in `A_4` (`ρ_2`) equal `1`. -/
theorem a4PathMid_inner_eq_one :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 4).lieBasis h4
    let lam := (DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩
    pathInner b lam a4PathMid1 a4PathMid1 = 1 ∧ pathInner b lam a4PathMid2 a4PathMid2 = 1 ∧
      pathInner b lam a4PathMid1 a4PathMid2 = 1 ∧ pathInner b lam a4PathMid2 a4PathMid1 = 1 := by
  dsimp only; simp only [aN_pathInner_eq_intCast, Int.cast_eq_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The two `A_4` (`ρ_2`) paths `a4PathMid1` and `a4PathMid2` define the exact same state vector
in `L(ϖ_2)` by non-adjacent generator commutations `A_{4,2} = A_{4,1} = A_{3,1} = 0`. -/
theorem a4PathMid1_state_eq_a4PathMid2 :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 4).lieBasis h4
    let lam := (DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩
    pathState b lam a4PathMid1 = pathState b lam a4PathMid2 := by
  dsimp only
  have h31 : ((DynkinType.A 4).lieBasis (DynkinType.valid_A.mpr (by decide))).A
      ⟨3, by decide⟩ ⟨1, by decide⟩ = 0 := by rw [aN_lieBasis_A_eq]; decide
  have h30 : ((DynkinType.A 4).lieBasis (DynkinType.valid_A.mpr (by decide))).A
      ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := by rw [aN_lieBasis_A_eq]; decide
  have h20 : ((DynkinType.A 4).lieBasis (DynkinType.valid_A.mpr (by decide))).A
      ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 := by rw [aN_lieBasis_A_eq]; decide
  exact (pathState_append_cons_cons_comm_of_A_eq_zero _ _ [] h31 _).trans
    ((pathState_append_cons_cons_comm_of_A_eq_zero _ _ [⟨1, by decide⟩, ⟨3, by decide⟩] h20
      _).trans (pathState_append_cons_cons_comm_of_A_eq_zero _ _ [⟨1, by decide⟩] h30 _))

/-- All pairwise Shapovalov inner products between `a4PathLowest1` and `a4PathLowest2` at the
lowest weight `(0, 0, -1, 0)` in `A_4` (`ρ_2`) equal `1`. -/
theorem a4PathLowest_inner_eq_one :
    let h4 : (DynkinType.A 4).Valid := DynkinType.valid_A.mpr (by decide)
    let b := (DynkinType.A 4).lieBasis h4
    let lam := (DynkinType.A 4).fundamentalWeight h4 ⟨1, by decide⟩
    pathInner b lam a4PathLowest1 a4PathLowest1 = 1 ∧
      pathInner b lam a4PathLowest2 a4PathLowest2 = 1 ∧
      pathInner b lam a4PathLowest1 a4PathLowest2 = 1 ∧
      pathInner b lam a4PathLowest2 a4PathLowest1 = 1 := by
  dsimp only; simp only [aN_pathInner_eq_intCast, Int.cast_eq_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end ConcreteExamples

end Papers.arxiv_1803_02679

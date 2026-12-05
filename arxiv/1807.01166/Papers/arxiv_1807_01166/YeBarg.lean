module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Satyanarayana V.
   Lokam, Sai Vikneshwar Mani Jayaraman, "$\epsilon$-MSR Codes: Contacting Fewer Code Blocks for
   Exact Repair", arXiv:1807.01166 (v1), https://arxiv.org/abs/1807.01166. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_01166.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Ye--Barg Array Code Construction with $t$-Optimal Repair

Formalization of the Ye--Barg Construction IV and its
$t$-optimal repair property over a field $F$ with
distinct evaluation scalars $\{\lambda_{i, u}\}_{i \in [n], u \in [s]}$ and subpacketization
$\ell = s^n$, where $s = t - k + 1$.

## Main declarations

* `Papers.arxiv_1807_01166.YeBargSubpacket`: subpacketization index type `Fin n → Fin s` of
  cardinality $s^n$.
* `Papers.arxiv_1807_01166.yeBargParityCheck` and `Papers.arxiv_1807_01166.yeBargCode`: the
  block-diagonal Vandermonde parity-check matrix and resulting linear array code.
* `Papers.arxiv_1807_01166.exists_injective_yeBargScalars`: existence of $s n$ distinct scalars
  in any finite field $F$ with $s n \le |F|$.
* `Papers.arxiv_1807_01166.isMDSArrayCode_yeBargCode`: proof that `yeBargCode` is an $(n, k)$
  MDS array code when $r = n - k$ and the scalars are pairwise distinct.
* `Papers.arxiv_1807_01166.hasTOptimalRepair_yeBargCode` and
  `Papers.arxiv_1807_01166.isMSRCode_yeBargCode`: proof that `yeBargCode` satisfies the
  $t$-optimal repair property and is an $(n, k, t)$ MSR code.

## Source correspondence

* `section3_appendix.tex` (`arXiv:1807.01166v1`):
  * `\label{construction:ye-barg-d}`: `YeBargSubpacket`, `yeBargParityCheck`, `yeBargCode`,
    `exists_injective_yeBargScalars`.
  * `\label{Lemma:Ye-Barg-Simple-d-Repair}` and `\label{LemmaRef:PI1}`:
    `isMDSArrayCode_yeBargCode`, `hasTOptimalRepair_yeBargCode`, `isMSRCode_yeBargCode`.
* `tau-optimal-repair.tex` (`arXiv:1807.01166v1`):
  * `\eqref{eq:ybs-pc2}`: `yeBargParityCheck`, `yeBargCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1807_01166

open TauCeti

section Construction

/-- Subpacketization index type `[0, s - 1]^n` of cardinality `s ^ n` for the Ye--Barg array code
construction. -/
abbrev YeBargSubpacket (n s : ℕ) := Fin n → Fin s

/-- The cardinality of `YeBargSubpacket n s` is `s ^ n`. -/
theorem card_yeBargSubpacket (n s : ℕ) :
    Fintype.card (YeBargSubpacket n s) = s ^ n := by
  simp [YeBargSubpacket]

/-- The block-diagonal parity-check matrix `H_{j, i} = diag(λ_{i, b_i}^{j - 1})_{b}` of size
`(r * s^n) × (n * s^n)` defining the Ye--Barg array code. -/
@[expose] def yeBargParityCheck {F : Type*} [Semiring F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (r : ℕ) :
    Matrix (Fin r × YeBargSubpacket n s) (Fin n × YeBargSubpacket n s) F :=
  fun row col ↦ if row.2 = col.2 then (lam col.1 (row.2 col.1)) ^ row.1.1 else 0

/-- Definitional unfolding of `yeBargParityCheck`. -/
theorem yeBargParityCheck_def {F : Type*} [Semiring F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (r : ℕ) :
    yeBargParityCheck lam r =
      fun row col ↦ if row.2 = col.2 then (lam col.1 (row.2 col.1)) ^ row.1.1 else 0 :=
  rfl

/-- Entrywise evaluation of `yeBargParityCheck`. -/
@[simp]
theorem yeBargParityCheck_apply {F : Type*} [Semiring F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (r : ℕ)
    (row : Fin r × YeBargSubpacket n s) (col : Fin n × YeBargSubpacket n s) :
    yeBargParityCheck lam r row col =
      if row.2 = col.2 then (lam col.1 (row.2 col.1)) ^ row.1.1 else 0 :=
  rfl

/-- The Ye--Barg `(n, k = n - r)` linear array code of subpacketization `s ^ n` defined by the
parity-check matrix `yeBargParityCheck lam r`. -/
@[expose] def yeBargCode {F : Type*} [Field F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (r : ℕ) :
    LinearArrayCode F (Fin n) (YeBargSubpacket n s) :=
  arrayCheckedBy (yeBargParityCheck lam r)

/-- Definitional unfolding of `yeBargCode`. -/
theorem yeBargCode_def {F : Type*} [Field F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (r : ℕ) :
    yeBargCode lam r = arrayCheckedBy (yeBargParityCheck lam r) :=
  rfl

/-- Membership in `yeBargCode lam r` holds if and only if for every parity-check row `j : Fin r`
and every subpacket index `b : YeBargSubpacket n s`, `∑ i, λ_{i, b i}^j * c i b = 0`. -/
theorem mem_yeBargCode_iff {F : Type*} [Field F] {n s : ℕ}
    {lam : Fin n → Fin s → F} {r : ℕ} {c : Fin n → YeBargSubpacket n s → F} :
    c ∈ yeBargCode lam r ↔
      ∀ (j : Fin r) (b : YeBargSubpacket n s),
        ∑ i : Fin n, (lam i (b i)) ^ j.1 * c i b = 0 := by
  rw [yeBargCode_def, mem_arrayCheckedBy_iff, funext_iff]
  simp only [Prod.forall, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    yeBargParityCheck_apply, arrayFlattenLinearEquiv_apply, Pi.zero_apply]
  refine forall₂_congr fun j b ↦ ?_
  have hrow : ∀ i : Fin n,
      (∑ b' : YeBargSubpacket n s,
        (if b = b' then (lam i (b i)) ^ j.1 else 0) * c i b') =
      (lam i (b i)) ^ j.1 * c i b := by
    intro i
    simp [ite_mul, zero_mul]
  simp_rw [hrow]

/-- Over any finite type `F` (in particular, any finite field) of cardinality at least `s * n`,
there exist `s * n` pairwise distinct scalars `lam : Fin n → Fin s → F`. -/
theorem exists_injective_yeBargScalars {F : Type*} [Fintype F] {n s : ℕ}
    (h : s * n ≤ Fintype.card F) :
    ∃ lam : Fin n → Fin s → F, Function.Injective (Function.uncurry lam) := by
  have hcard : Fintype.card (Fin n × Fin s) ≤ Fintype.card F := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun i u ↦ e (i, u), e.injective⟩

/-- The Ye--Barg array code with `r = n - k` parity-check rows and pairwise distinct scalars
`lam : Fin n → Fin s → F` is an `(n, k)` MDS array code. -/
theorem isMDSArrayCode_yeBargCode {F : Type*} [Field F] {n k s r : ℕ}
    {lam : Fin n → Fin s → F} (hk : 1 ≤ k) (hkn : k < n) (hr : r = n - k)
    (hlam : Function.Injective (Function.uncurry lam)) :
    IsMDSArrayCode (yeBargCode lam r) k := by
  have hrn : r < n := by omega
  rw [yeBargCode_def, isMDSArrayCode_arrayCheckedBy_iff (yeBargParityCheck lam r) k
    (by simp; omega) (by simp [hr])]
  intro Fset hFset
  have hFset_r : Fintype.card Fset = r := by
    simp only [Fintype.card_coe, Fintype.card_fin] at hFset ⊢
    omega
  let eF : Fin r ≃ Fset := (Fintype.equivFinOfCardEq hFset_r).symm
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext ⟨u, b⟩
  have hx_row : ∀ j : Fin r,
      ∑ m : Fin r, x (eF m, b) * (lam (eF m).1 (b (eF m).1)) ^ j.1 = 0 := by
    intro j
    have hj := congrFun hx (j, b)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, yeBargParityCheck_apply, Fintype.sum_prod_type, Pi.zero_apply] at hj
    have hinner : ∀ w : Fset,
        (∑ b' : YeBargSubpacket n s,
          (if b = b' then (lam w.1 (b w.1)) ^ j.1 else 0) * x (w, b')) =
        x (w, b) * (lam w.1 (b w.1)) ^ j.1 := by
      intro w
      simp [ite_mul, zero_mul, mul_comm]
    simp_rw [hinner] at hj
    rw [← eF.sum_comp] at hj
    exact hj
  have hf_inj : Function.Injective (fun m : Fin r ↦ lam (eF m).1 (b (eF m).1)) := by
    intro m₁ m₂ hm
    have hpair := hlam (a₁ := ((eF m₁).1, b (eF m₁).1)) (a₂ := ((eF m₂).1, b (eF m₂).1)) hm
    exact eF.injective (Subtype.ext (Prod.mk.inj hpair).1)
  have hv_zero :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (R := F) hf_inj hx_row
  simpa using congrFun hv_zero (eF.symm u)

section RepairHelpers

private def subpacketFiberEquiv {n s : ℕ} (i₀ : Fin n) (u₀ : Fin s) :
    {b : YeBargSubpacket n s // b i₀ = u₀} ≃ ({i : Fin n // i ≠ i₀} → Fin s) where
  toFun b := fun i ↦ b.1 i.1
  invFun g := ⟨fun i ↦ if h : i = i₀ then u₀ else g ⟨i, h⟩, by simp⟩
  left_inv b := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp [b.2]
    · simp [h]
  right_inv g := by
    ext i
    simp [i.2]

private lemma card_subpacketFiber {n s : ℕ} (i₀ : Fin n) (u₀ : Fin s) :
    Fintype.card {b : YeBargSubpacket n s // b i₀ = u₀} = s ^ (n - 1) := by
  rw [Fintype.card_congr (subpacketFiberEquiv i₀ u₀), Fintype.card_fun, Fintype.card_fin]
  have hne : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
    have heq : Fintype.card {i : Fin n // i ≠ i₀} =
        Fintype.card {i : Fin n // i ∉ ({i₀} : Finset (Fin n))} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [heq, Fintype.card_subtype_compl]
    simp
  rw [hne]

private noncomputable def annihilatorPoly {F : Type*} [CommRing F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) : Polynomial F :=
  ∏ u : Fin s, (Polynomial.X - Polynomial.C (lam i₀ u))

private noncomputable def shiftedAnnihilator {F : Type*} [CommRing F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) (m : ℕ) : Polynomial F :=
  Polynomial.X ^ m * annihilatorPoly lam i₀

private lemma annihilatorPoly_eval_eq_zero {F : Type*} [CommRing F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) (u : Fin s) :
    (annihilatorPoly lam i₀).eval (lam i₀ u) = 0 := by
  rw [annihilatorPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp)

private lemma shiftedAnnihilator_eval_eq_zero {F : Type*} [CommRing F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) (m : ℕ) (u : Fin s) :
    (shiftedAnnihilator lam i₀ m).eval (lam i₀ u) = 0 := by
  rw [shiftedAnnihilator, Polynomial.eval_mul, annihilatorPoly_eval_eq_zero, mul_zero]

private lemma shiftedAnnihilator_eval_eq {F : Type*} [CommRing F] {n s : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) (m : ℕ) (x : F) :
    (shiftedAnnihilator lam i₀ m).eval x = (annihilatorPoly lam i₀).eval x * x ^ m := by
  rw [shiftedAnnihilator, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

private lemma annihilatorPoly_eval_ne_zero {F : Type*} [CommRing F] [IsDomain F] {n s : ℕ}
    {lam : Fin n → Fin s → F} (hlam : Function.Injective (Function.uncurry lam))
    {i₀ i : Fin n} (hi : i ≠ i₀) (u' : Fin s) :
    (annihilatorPoly lam i₀).eval (lam i u') ≠ 0 := by
  rw [annihilatorPoly, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro u _
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  intro heq
  have hpair := hlam (a₁ := (i, u')) (a₂ := (i₀, u)) heq
  exact hi (Prod.mk.inj hpair).1

private lemma natDegree_shiftedAnnihilator_lt {F : Type*} [CommRing F] {n s r : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) {m : ℕ} (hm : m + s < r) :
    (shiftedAnnihilator lam i₀ m).natDegree < r := by
  have hdeg0 : (annihilatorPoly lam i₀).natDegree ≤ s := by
    rw [annihilatorPoly]
    refine (Polynomial.natDegree_prod_le Finset.univ
      (fun u : Fin s ↦ Polynomial.X - Polynomial.C (lam i₀ u))).trans ?_
    have hsum : (∑ u : Fin s, (Polynomial.X - Polynomial.C (lam i₀ u)).natDegree) ≤
        ∑ _u : Fin s, 1 :=
      Finset.sum_le_sum fun u _ ↦ Polynomial.natDegree_X_sub_C_le (lam i₀ u)
    simpa using hsum
  rw [shiftedAnnihilator]
  exact (Polynomial.natDegree_mul_le (p := Polynomial.X ^ m)
    (q := annihilatorPoly lam i₀)).trans_lt
    ((Nat.add_le_add (Polynomial.natDegree_X_pow_le (R := F) m) hdeg0).trans_lt hm)

private lemma shiftedAnnihilator_eval_sum_fin {F : Type*} [CommRing F] {n s r : ℕ}
    (lam : Fin n → Fin s → F) (i₀ : Fin n) {m : ℕ} (hm : m + s < r) (x : F) :
    (shiftedAnnihilator lam i₀ m).eval x =
      ∑ j : Fin r, (shiftedAnnihilator lam i₀ m).coeff j.1 * x ^ j.1 := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_shiftedAnnihilator_lt lam i₀ hm),
    ← Fin.sum_univ_eq_sum_range]

private noncomputable def scaledVandermondeEquiv {F : Type*} [Field F] {m : ℕ}
    (w x : Fin m → F) (hw : ∀ k, w k ≠ 0) (hx : Function.Injective x) :
    (Fin m → F) ≃ₗ[F] (Fin m → F) :=
  LinearEquiv.ofInjectiveEndo
    (Matrix.of fun (i k : Fin m) ↦ w k * x k ^ i.1).mulVecLin
    (by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hrow : ∀ i : Fin m, ∑ k : Fin m, (w k * v k) * x k ^ i.1 = 0 := by
        intro i
        have hi := congrFun hv i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.zero_apply] at hi
        simpa [mul_assoc, mul_left_comm, mul_comm] using hi
      have hwv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx hrow
      ext k
      have hk := congrFun hwv k
      exact (mul_eq_zero.mp hk).resolve_left (hw k))

private lemma scaledVandermondeEquiv_apply {F : Type*} [Field F] {m : ℕ}
    (w x : Fin m → F) (hw : ∀ k, w k ≠ 0) (hx : Function.Injective x)
    (v : Fin m → F) (i : Fin m) :
    scaledVandermondeEquiv w x hw hx v i = ∑ k : Fin m, w k * x k ^ i.1 * v k := by
  simp [scaledVandermondeEquiv, Matrix.mulVec, dotProduct]

private lemma scaledVandermondeEquiv_symm_eq_of {F : Type*} [Field F] {m : ℕ}
    (w x : Fin m → F) (hw : ∀ k, w k ≠ 0) (hx : Function.Injective x)
    (rhs v : Fin m → F) (h : ∀ i : Fin m, ∑ k : Fin m, w k * x k ^ i.1 * v k = rhs i) :
    (scaledVandermondeEquiv w x hw hx).symm rhs = v := by
  apply (scaledVandermondeEquiv w x hw hx).injective
  rw [LinearEquiv.apply_symm_apply]
  ext i
  rw [scaledVandermondeEquiv_apply, h]

private lemma sum_fin_split_node {F : Type*} [AddCommMonoid F] {n : ℕ}
    (i₀ : Fin n) (D : Set (Fin n)) [Fintype D]
    [Fintype ((insert i₀ D)ᶜ : Set (Fin n))] (hjD : i₀ ∉ D) (g : Fin n → F) :
    ∑ i : Fin n, g i =
      g i₀ + (∑ i : D, g i.1) + ∑ i : ((insert i₀ D)ᶜ : Set (Fin n)), g i.1 := by
  classical
  let sD : Finset (Fin n) := D.toFinset
  let sU : Finset (Fin n) := ((insert i₀ D)ᶜ : Set (Fin n)).toFinset
  have hi₀_not_sD : i₀ ∉ sD := by simpa [sD] using hjD
  have hi₀_not_sU : i₀ ∉ sU := by simp [sU]
  have hdisj : Disjoint sD sU := by
    rw [Finset.disjoint_left]
    intro i hiD hiU
    rw [Set.mem_toFinset] at hiD hiU
    exact hiU (Set.mem_insert_of_mem i₀ hiD)
  have huniv : insert i₀ (sD ∪ sU) = Finset.univ := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hi₀ : i = i₀
    · exact Or.inl hi₀
    · by_cases hiD : i ∈ D
      · exact Or.inr (Or.inl (Set.mem_toFinset.mpr hiD))
      · refine Or.inr (Or.inr (Set.mem_toFinset.mpr ?_))
        simp [hi₀, hiD]
  have hsumD : ∑ i : D, g i.1 = ∑ i ∈ sD, g i := by
    simpa [sD] using (Finset.sum_subtype sD (fun _ ↦ Set.mem_toFinset) g).symm
  have hsumU : ∑ i : ((insert i₀ D)ᶜ : Set (Fin n)), g i.1 = ∑ i ∈ sU, g i := by
    simpa [sU] using (Finset.sum_subtype sU (fun _ ↦ Set.mem_toFinset) g).symm
  rw [← huniv, Finset.sum_insert (by simp [hi₀_not_sD, hi₀_not_sU]),
    Finset.sum_union hdisj, hsumD, hsumU, add_assoc]

end RepairHelpers

/-- The Ye--Barg `(n, k)` array code with `r = n - k` and subpacketization `s ^ n` where
`s = t - k + 1` satisfies the `t`-optimal repair property. -/
theorem hasTOptimalRepair_yeBargCode {F : Type*} [Field F] {n k t s r : ℕ}
    {lam : Fin n → Fin s → F} (hk : 1 ≤ k) (hkt : k ≤ t) (htn : t + 1 < n)
    (hr : r = n - k) (hs : s = t - k + 1)
    (hlam : Function.Injective (Function.uncurry lam)) :
    HasTOptimalRepair (yeBargCode lam r) k t := by
  have hmds : IsMDSArrayCode (yeBargCode lam r) k :=
    isMDSArrayCode_yeBargCode hk (by omega) hr hlam
  have hs_pos : 0 < s := by omega
  have hsr : s ≤ r := by omega
  let u₀ : Fin s := ⟨0, hs_pos⟩
  have hcard_sub : Fintype.card (YeBargSubpacket n s) = (t - k + 1) ^ Fintype.card (Fin n) := by
    simp [hs]
  rw [hasTOptimalRepair_def]
  refine ⟨hmds, hk, hkt, by simpa using htn, hcard_sub, fun i₀ D hjD hD ↦ ?_⟩
  let β₀ : ℕ := Fintype.card (YeBargSubpacket n s) / (t - k + 1)
  have hβ₀ : β₀ = s ^ (n - 1) := by
    have hn_pos : 1 ≤ n := by omega
    have hpow : s ^ n = s * s ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, Nat.pow_succ']
    simp only [β₀, card_yeBargSubpacket, ← hs, hpow]
    exact Nat.mul_div_right _ hs_pos
  have hcard_fiber : Fintype.card {b : YeBargSubpacket n s // b i₀ = u₀} = β₀ := by
    rw [card_subpacketFiber, hβ₀]
  let eFiber : Fin β₀ ≃ {b : YeBargSubpacket n s // b i₀ = u₀} :=
    (Fintype.equivFinOfCardEq hcard_fiber).symm
  let U : Set (Fin n) := (insert i₀ D)ᶜ
  have hU_card : U.ncard = r - s := by
    have hD_fin : D.Finite := Set.toFinite D
    have h_ins : (insert i₀ D).ncard = t + 1 := by
      rw [Set.ncard_insert_of_notMem hjD hD_fin, hD]
    rw [Set.ncard_compl (insert i₀ D), Nat.card_eq_fintype_card, Fintype.card_fin, h_ins]
    omega
  have _ : Fintype D := Fintype.ofFinite D
  have _ : Fintype U := Fintype.ofFinite U
  have hU_fcard : Fintype.card U = r - s := by
    rwa [Set.fintypeCard_eq_ncard]
  let eU : Fin (r - s) ≃ U := (Fintype.equivFinOfCardEq hU_fcard).symm
  let equivU (b₀ : {b : YeBargSubpacket n s // b i₀ = u₀}) :
      (Fin (r - s) → F) ≃ₗ[F] (Fin (r - s) → F) :=
    scaledVandermondeEquiv
      (fun k' ↦ (annihilatorPoly lam i₀).eval (lam (eU k').1 (b₀.1 (eU k').1)))
      (fun k' ↦ lam (eU k').1 (b₀.1 (eU k').1))
      (fun k' ↦ annihilatorPoly_eval_ne_zero hlam (by
        have hk'U : (eU k').1 ∈ U := (eU k').2
        simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hk'U
        exact hk'U.1) _)
      (fun k₁ k₂ h ↦ by
        have hpair := hlam (a₁ := ((eU k₁).1, b₀.1 (eU k₁).1))
          (a₂ := ((eU k₂).1, b₀.1 (eU k₂).1)) h
        exact eU.injective (Subtype.ext (Prod.mk.inj hpair).1))
  let equivL : (Fin s → F) ≃ₗ[F] (Fin s → F) :=
    scaledVandermondeEquiv
      (fun _ ↦ 1)
      (fun u ↦ lam i₀ u)
      (fun _ ↦ one_ne_zero)
      (fun u₁ u₂ h ↦ (Prod.mk.inj (hlam (a₁ := (i₀, u₁)) (a₂ := (i₀, u₂)) h)).2)
  let helper : ∀ _i : D, (YeBargSubpacket n s → F) →ₗ[F] (Fin β₀ → F) :=
    fun _ ↦
      { toFun := fun v q ↦ ∑ u : Fin s, v (Function.update (eFiber q).1 i₀ u)
        map_add' := fun v₁ v₂ ↦ by
          ext q
          simp [Finset.sum_add_distrib]
        map_smul' := fun a v ↦ by
          ext q
          simp [Finset.mul_sum] }
  let rhsU (b₀ : {b : YeBargSubpacket n s // b i₀ = u₀})
      (msg : ∀ _i : D, Fin β₀ → F) (m : Fin (r - s)) : F :=
    - ∑ i : D,
      (shiftedAnnihilator lam i₀ m.1).eval (lam i.1 (b₀.1 i.1)) * msg i (eFiber.symm b₀)
  let unknownMu (b₀ : {b : YeBargSubpacket n s // b i₀ = u₀})
      (msg : ∀ _i : D, Fin β₀ → F) : Fin (r - s) → F :=
    (equivU b₀).symm (rhsU b₀ msg)
  let rhsL (b₀ : {b : YeBargSubpacket n s // b i₀ = u₀})
      (msg : ∀ _i : D, Fin β₀ → F) (j : Fin s) : F :=
    - (∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * msg i (eFiber.symm b₀)) -
      (∑ k' : Fin (r - s),
        (lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * unknownMu b₀ msg k')
  let recoverFun (msg : ∀ _i : D, Fin β₀ → F) (b : YeBargSubpacket n s) : F :=
    (equivL.symm (rhsL ⟨Function.update b i₀ u₀, by simp⟩ msg)) (b i₀)
  have hrhsU_add : ∀ b₀ msg₁ msg₂,
      rhsU b₀ (msg₁ + msg₂) = rhsU b₀ msg₁ + rhsU b₀ msg₂ := by
    intro b₀ msg₁ msg₂
    ext m
    simp only [rhsU, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  have hrhsU_smul : ∀ b₀ (a : F) msg,
      rhsU b₀ (a • msg) = a • rhsU b₀ msg := by
    intro b₀ a msg
    ext m
    simp only [rhsU, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ i : D,
        (shiftedAnnihilator lam i₀ m.1).eval (lam i.1 (b₀.1 i.1)) *
          (a * msg i (eFiber.symm b₀)) =
        a * ((shiftedAnnihilator lam i₀ m.1).eval (lam i.1 (b₀.1 i.1)) *
          msg i (eFiber.symm b₀)) := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, mul_neg]
  have hrhsL_add : ∀ b₀ msg₁ msg₂,
      rhsL b₀ (msg₁ + msg₂) = rhsL b₀ msg₁ + rhsL b₀ msg₂ := by
    intro b₀ msg₁ msg₂
    ext j
    have hmu : unknownMu b₀ (msg₁ + msg₂) = unknownMu b₀ msg₁ + unknownMu b₀ msg₂ := by
      simp [unknownMu, hrhsU_add]
    simp only [rhsL, hmu, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  have hrhsL_smul : ∀ b₀ (a : F) msg,
      rhsL b₀ (a • msg) = a • rhsL b₀ msg := by
    intro b₀ a msg
    ext j
    have hmu : unknownMu b₀ (a • msg) = a • unknownMu b₀ msg := by
      simp [unknownMu, hrhsU_smul]
    simp only [rhsL, hmu, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ i : D,
        (lam i.1 (b₀.1 i.1)) ^ j.1 * (a * msg i (eFiber.symm b₀)) =
        a * ((lam i.1 (b₀.1 i.1)) ^ j.1 * msg i (eFiber.symm b₀)) := fun _ ↦ by ring
    have h2 : ∀ k' : Fin (r - s),
        (lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * (a * unknownMu b₀ msg k') =
        a * ((lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * unknownMu b₀ msg k') := fun _ ↦ by ring
    simp_rw [h1, h2, ← Finset.mul_sum]
    ring
  let recover : (∀ _i : D, Fin β₀ → F) →ₗ[F] (YeBargSubpacket n s → F) :=
    { toFun := recoverFun
      map_add' := fun msg₁ msg₂ ↦ by
        ext b
        simp [recoverFun, hrhsL_add]
      map_smul' := fun a msg ↦ by
        ext b
        simp [recoverFun, hrhsL_smul] }
  refine ⟨hjD, helper, recover, fun c hc ↦ ?_⟩
  rw [mem_yeBargCode_iff] at hc
  ext b
  let b₀ : {b' : YeBargSubpacket n s // b' i₀ = u₀} := ⟨Function.update b i₀ u₀, by simp⟩
  let mu (i : Fin n) : F := ∑ u : Fin s, c i (Function.update b₀.1 i₀ u)
  have hmsg_eq : ∀ i : D, (fun i' : D ↦ helper i' (c i'.1)) i (eFiber.symm b₀) = mu i.1 := by
    intro i
    simp [helper, mu, Equiv.apply_symm_apply]
  have hpc_sum : ∀ j : Fin r,
      (∑ u : Fin s, (lam i₀ u) ^ j.1 * c i₀ (Function.update b₀.1 i₀ u)) +
        (∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * mu i.1) +
        (∑ k' : Fin (r - s), (lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * mu (eU k').1) = 0 := by
    intro j
    have hsum_u : ∑ u : Fin s, ∑ i : Fin n,
        (lam i ((Function.update b₀.1 i₀ u) i)) ^ j.1 * c i (Function.update b₀.1 i₀ u) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hc j (Function.update b₀.1 i₀ u)
    have hsplit : ∀ u : Fin s,
        (∑ i : Fin n,
          (lam i ((Function.update b₀.1 i₀ u) i)) ^ j.1 * c i (Function.update b₀.1 i₀ u)) =
        (lam i₀ u) ^ j.1 * c i₀ (Function.update b₀.1 i₀ u) +
          (∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * c i.1 (Function.update b₀.1 i₀ u)) +
          ∑ i : U, (lam i.1 (b₀.1 i.1)) ^ j.1 * c i.1 (Function.update b₀.1 i₀ u) := by
      intro u
      rw [sum_fin_split_node i₀ D hjD]
      have hiD : ∀ i : D, i.1 ≠ i₀ := fun i h ↦ hjD (h ▸ i.2)
      have hiU : ∀ i : U, i.1 ≠ i₀ := by
        intro i
        have hi := i.2
        simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hi
        exact hi.1
      simp only [Function.update_self, Function.update_of_ne (hiD _), Function.update_of_ne (hiU _)]
      rfl
    simp_rw [hsplit] at hsum_u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_u
    have hD_swap :
        (∑ u : Fin s, ∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * c i.1 (Function.update b₀.1 i₀ u)) =
        ∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * mu i.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mu, Finset.mul_sum]
    have hU_swap :
        (∑ u : Fin s, ∑ i : U, (lam i.1 (b₀.1 i.1)) ^ j.1 * c i.1 (Function.update b₀.1 i₀ u)) =
        ∑ k' : Fin (r - s),
          (lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * mu (eU k').1 := by
      rw [Finset.sum_comm, ← eU.sum_comp]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp [mu, Finset.mul_sum]
    rw [hD_swap, hU_swap] at hsum_u
    exact hsum_u
  have hmu_U : unknownMu b₀ (fun i : D ↦ helper i (c i.1)) = fun k' ↦ mu (eU k').1 := by
    refine scaledVandermondeEquiv_symm_eq_of _ _ _ _ _ _ fun m ↦ ?_
    have hm_lt : m.1 + s < r := by omega
    have hcomb : ∑ j : Fin r, (shiftedAnnihilator lam i₀ m.1).coeff j.1 *
        ((∑ u : Fin s, (lam i₀ u) ^ j.1 * c i₀ (Function.update b₀.1 i₀ u)) +
          (∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * mu i.1) +
          (∑ k' : Fin (r - s),
            (lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * mu (eU k').1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hpc_sum j, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib] at hcomb
    have hterm1 :
        (∑ j : Fin r, (shiftedAnnihilator lam i₀ m.1).coeff j.1 *
          ∑ u : Fin s, (lam i₀ u) ^ j.1 * c i₀ (Function.update b₀.1 i₀ u)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hfactor :
          (∑ j : Fin r, (shiftedAnnihilator lam i₀ m.1).coeff j.1 *
            ((lam i₀ u) ^ j.1 * c i₀ (Function.update b₀.1 i₀ u))) =
          (shiftedAnnihilator lam i₀ m.1).eval (lam i₀ u) *
            c i₀ (Function.update b₀.1 i₀ u) := by
        rw [shiftedAnnihilator_eval_sum_fin lam i₀ hm_lt, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor, shiftedAnnihilator_eval_eq_zero, zero_mul]
    have hterm2 :
        (∑ j : Fin r, (shiftedAnnihilator lam i₀ m.1).coeff j.1 *
          ∑ i : D, (lam i.1 (b₀.1 i.1)) ^ j.1 * mu i.1) =
        ∑ i : D, (shiftedAnnihilator lam i₀ m.1).eval (lam i.1 (b₀.1 i.1)) * mu i.1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [shiftedAnnihilator_eval_sum_fin lam i₀ hm_lt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm3 :
        (∑ j : Fin r, (shiftedAnnihilator lam i₀ m.1).coeff j.1 *
          ∑ k' : Fin (r - s), (lam (eU k').1 (b₀.1 (eU k').1)) ^ j.1 * mu (eU k').1) =
        ∑ k' : Fin (r - s),
          (annihilatorPoly lam i₀).eval (lam (eU k').1 (b₀.1 (eU k').1)) *
            (lam (eU k').1 (b₀.1 (eU k').1)) ^ m.1 * mu (eU k').1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← shiftedAnnihilator_eval_eq lam i₀ m.1,
        shiftedAnnihilator_eval_sum_fin lam i₀ hm_lt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm1, hterm2, hterm3, zero_add] at hcomb
    simp only [rhsU, hmsg_eq]
    exact eq_neg_of_add_eq_zero_right hcomb
  have hrec_fiber :
      equivL.symm (rhsL b₀ (fun i : D ↦ helper i (c i.1))) =
        fun u : Fin s ↦ c i₀ (Function.update b₀.1 i₀ u) := by
    refine scaledVandermondeEquiv_symm_eq_of _ _ _ _ _ _ fun j ↦ ?_
    have hj_lt : j.1 < r := Nat.lt_of_lt_of_le j.2 hsr
    have hpcj := hpc_sum ⟨j.1, hj_lt⟩
    simp only [rhsL, hmsg_eq, hmu_U, one_mul]
    rw [← sub_zero (∑ u : Fin s, (lam i₀ u) ^ j.1 * c i₀ (Function.update b₀.1 i₀ u)), ← hpcj]
    ring
  change (equivL.symm (rhsL b₀ (fun i : D ↦ helper i (c i.1)))) (b i₀) = c i₀ b
  rw [hrec_fiber]
  simp [b₀]

/-- The Ye--Barg `(n, k)` array code with `r = n - k` and subpacketization `s ^ n` where
`s = t - k + 1` is an `(n, k, t)` Minimum Storage Regenerating (MSR) code. -/
theorem isMSRCode_yeBargCode {F : Type*} [Field F] {n k t s r : ℕ}
    {lam : Fin n → Fin s → F} (hk : 1 ≤ k) (hkt : k ≤ t) (htn : t + 1 < n)
    (hr : r = n - k) (hs : s = t - k + 1)
    (hlam : Function.Injective (Function.uncurry lam)) :
    IsMSRCode (yeBargCode lam r) k t :=
  (hasTOptimalRepair_yeBargCode hk hkt htn hr hs hlam).isMSRCode

end Construction

end Papers.arxiv_1807_01166

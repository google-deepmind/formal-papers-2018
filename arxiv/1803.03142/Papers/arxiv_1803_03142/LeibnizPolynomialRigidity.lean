module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_1803_03142.Defs
public import Papers.arxiv_1803_03142.LeibnizBlocks
public import Papers.arxiv_1803_03142.LeibnizModules
public import Papers.arxiv_1803_03142.Semidirect

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Papers.arxiv_1803_03142.SlHighestWeight

/-!
# Algebraic and Polynomial Rigidity for `sl (Fin n) K`-Semidirect Leibniz Algebras

Self-contained algebraic, polynomial-ratio, and transvection-lift rigidity lemmas over an
algebraically closed field of characteristic zero, used to prove the identity-block rigidity
results for local automorphisms of `RightLeibnizSemidirect (sl (Fin n) K) V` in Ayupov and
Kudaybergenov, *Local automorphisms on finite-dimensional Lie and Leibniz algebras*
(`arXiv:1803.03142`, §3, standard Lean axioms):

- `sl_lie_self_eq_zero_linear_eq_smul_id`: any `K`-linear endomorphism `G` of `sl (Fin n) K`
  (`2 ≤ n`) satisfying `⁅g, G g⁆ = 0` for all `g` is a scalar multiple of the identity.
- `polynomial_linear_ratio_eq_const`: if a polynomial curve `B(t) = ∑ k < N, t^k • w_k` in a
  finite-dimensional vector space over an algebraically closed field is never zero and consists
  of eigenvectors of `L`, with `L w_0 = c • w_0` (`w_0 ≠ 0`, `c ≠ 0`), then `L w_k = c • w_k`
  for all `k < N`.
- `sl_lieModuleHom_bijective_of_ne_zero`: any nonzero `sl (Fin n) K`-module homomorphism from
  `sl (Fin n) K` into an irreducible module `V` (`2 ≤ n`, characteristic zero) is bijective.
- `liftTransvectionSemidirect_inl_snd`, `blockSV_liftTransvectionSemidirect`,
  `exists_toEnd_single_pow_eq_zero`, `blockV_liftTransvectionSemidirect_eq_sum`: block formulas
  and finite polynomial expansion for lifted transvections on `RightLeibnizSemidirect`.
- `submodule_invariant_of_forall_single_mem`: closure of a `K`-subspace under all off-diagonal
  root vectors `single a b hab 1` implies `sl (Fin n) K`-invariance.
-/

public section

namespace Papers.arxiv_1803_03142

section PolynomialRigidity

section LinearCommutingEndomorphism

open LieAlgebra.SpecialLinear

private theorem sl_lie_single_single_ne {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅single i j hij (1 : K), single j k hjk (1 : K)⁆ = single i k hik (1 : K) := by
  apply Subtype.ext
  ext a b
  have hk : (single i j hij (1 : K)).val k b = 0 := by simp [val_single, hik]
  rw [lie_single_right_apply, hk, mul_zero, ite_self, sub_zero, val_single, val_single,
    Matrix.single_apply, Matrix.single_apply]
  rcases eq_or_ne i a with rfl | ha <;> rcases eq_or_ne k b with rfl | hb <;> simp_all

private theorem sl_lie_single_single_swap' {K ι : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    ⁅single i j hij (1 : K), single j i hij.symm (1 : K)⁆ = singleSubSingle i j (1 : K) := by
  apply Subtype.ext
  ext a b
  rw [lie_single_right_apply]
  simp only [val_single, val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
    true_and, and_true, mul_one, one_mul]
  by_cases hai : i = a <;> by_cases hbi : i = b <;>
    by_cases haj : j = a <;> by_cases hbj : j = b <;>
    simp [hai, hbi, haj, hbj]

/-- Every `K`-linear endomorphism `G` of `sl (Fin n) K` (`2 ≤ n`, characteristic zero) satisfying
`⁅g, G g⁆ = 0` for all `g` is a scalar multiple of the identity. -/
theorem sl_lie_self_eq_zero_linear_eq_smul_id
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (G : sl (Fin n) K →ₗ[K] sl (Fin n) K)
    (hG : ∀ g : sl (Fin n) K, ⁅g, G g⁆ = 0) :
    ∃ ω : K, G = ω • LinearMap.id := by
  have hpol : ∀ x y : sl (Fin n) K, ⁅x, G y⁆ = ⁅G x, y⁆ := by
    intro x y
    have hxy := hG (x + y)
    rw [map_add, add_lie, lie_add, lie_add, hG x, hG y, zero_add, add_zero] at hxy
    rw [← lie_skew y (G x), ← sub_eq_add_neg] at hxy
    exact sub_eq_zero.mp hxy
  let h₀ := stronglyRegularElement n K
  have hh₀ : h₀ ∈ diagonalCartan (Fin n) K := stronglyRegularElement_mem_diagonalCartan n K
  have hGh₀ : G h₀ ∈ diagonalCartan (Fin n) K :=
    (centralizer_stronglyRegularElement_eq_diagonalCartan n K (G h₀)).mp (hG h₀)
  have hG_diag : ∀ h : sl (Fin n) K, h ∈ diagonalCartan (Fin n) K →
      G h ∈ diagonalCartan (Fin n) K := by
    intro h hh
    rw [← centralizer_stronglyRegularElement_eq_diagonalCartan n K]
    rw [hpol h₀ h]
    exact lie_eq_zero_of_mem_diagonalCartan hGh₀ hh
  let c : ∀ (i j : Fin n), i ≠ j → K := fun i j hij ↦ (G (single i j hij (1 : K))).val i j
  have hG_offdiag : ∀ {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b),
      (a, b) ≠ (i, j) → (G (single i j hij (1 : K))).val a b = 0 := by
    intro i j a b hij hab hne
    have hlie := congrArg (fun M : sl (Fin n) K ↦ M.val a b) (hpol h₀ (single i j hij (1 : K)))
    rw [lie_apply_of_mem_diagonalCartan hh₀ _ a b,
      lie_single_of_mem_diagonalCartan hGh₀ hij (1 : K), SetLike.val_smul,
      Matrix.smul_apply, smul_eq_mul, val_single, Matrix.single_apply] at hlie
    have hzero : (if i = a ∧ j = b then (1 : K) else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (Prod.ext ha.symm hb.symm) hne
    rw [hzero, mul_zero] at hlie
    exact (mul_eq_zero.mp hlie).resolve_left (stronglyRegularElement_diag_sub_ne_zero hab)
  have hG_diag_single : ∀ {i j : Fin n} (hij : i ≠ j) (k : Fin n),
      (G (single i j hij (1 : K))).val k k = 0 := by
    intro i j hij
    have hdiag_const : ∀ k : Fin n,
        (G (single i j hij (1 : K))).val k k = (G (single i j hij (1 : K))).val j j := by
      intro k
      have hij_eq : (G (single i j hij (1 : K))).val i i =
          (G (single i j hij (1 : K))).val j j := by
        have h0 := congrArg (fun M : sl (Fin n) K ↦ M.val i j) (hG (single i j hij (1 : K)))
        rw [← lie_skew, NegMemClass.coe_neg, Matrix.neg_apply, lie_single_right_apply] at h0
        simp only [↓reduceIte, mul_one, one_mul, ZeroMemClass.coe_zero, Matrix.zero_apply,
          neg_eq_zero, sub_eq_zero] at h0
        exact h0
      by_cases hki : k = i
      · subst hki; exact hij_eq
      · by_cases hkj : k = j
        · subst hkj; rfl
        · have hpol_jk := congrArg (fun M : sl (Fin n) K ↦ M.val j k)
            (hpol (single j k (Ne.symm hkj) (1 : K)) (single i j hij (1 : K)))
          rw [← lie_skew (single j k (Ne.symm hkj) (1 : K)), NegMemClass.coe_neg,
            Matrix.neg_apply, lie_single_right_apply, lie_single_right_apply] at hpol_jk
          have hjk_ne : j ≠ k := Ne.symm hkj
          simp only [↓reduceIte, mul_one, one_mul, hjk_ne, hij, neg_sub, sub_zero,
            sub_eq_zero] at hpol_jk
          exact hpol_jk
    have htr : Matrix.trace (G (single i j hij (1 : K))).val = 0 :=
      mem_sl_iff.mp (G (single i j hij (1 : K))).2
    have hsum : (∑ k : Fin n, (G (single i j hij (1 : K))).val k k) =
        (n : K) * (G (single i j hij (1 : K))).val j j := by
      have hc : (∑ k : Fin n, (G (single i j hij (1 : K))).val k k) =
          ∑ _k : Fin n, (G (single i j hij (1 : K))).val j j :=
        Finset.sum_congr rfl fun k _ ↦ hdiag_const k
      rw [hc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hmul : (n : K) * (G (single i j hij (1 : K))).val j j = 0 := by
      rw [← hsum]
      exact htr
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj0 : (G (single i j hij (1 : K))).val j j = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hn0
    intro k
    rw [hdiag_const k, hj0]
  have hGe : ∀ {i j : Fin n} (hij : i ≠ j),
      G (single i j hij (1 : K)) = c i j hij • single i j hij (1 : K) := by
    intro i j hij
    apply Subtype.ext
    ext a b
    rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_single, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      rw [hG_diag_single hij a]
      have hne : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
      simp [hne]
    · by_cases hpair : (a, b) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        simp [c]
      · rw [hG_offdiag hij hab hpair]
        have hne : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hpair (Prod.ext h1.symm h2.symm)
        simp [hne]
  have hswap : ∀ {i j : Fin n} (hij : i ≠ j), c i j hij = c j i hij.symm := by
    intro i j hij
    have hp := hpol (single j i hij.symm (1 : K)) (single i j hij (1 : K))
    rw [hGe hij, hGe hij.symm, lie_smul, smul_lie] at hp
    have hval := congrArg (fun M : sl (Fin n) K ↦ M.val j j) hp
    rw [sl_lie_single_single_swap' hij.symm, SetLike.val_smul, SetLike.val_smul,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply] at hval
    simp only [and_self, ↓reduceIte, hij, sub_zero, mul_one] at hval
    exact hval
  have hshift : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      c i j hij = c j k hjk := by
    intro i j k hij hjk hik
    have hp := hpol (single i j hij (1 : K)) (single j k hjk (1 : K))
    rw [hGe hjk, hGe hij, lie_smul, smul_lie, sl_lie_single_single_ne hij hjk hik] at hp
    have hval := congrArg (fun M : sl (Fin n) K ↦ M.val i k) hp
    simpa [val_single] using hval.symm
  have hrow : ∀ {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k), c i j hij = c i k hik := by
    intro i j k hij hik
    by_cases hjk : j = k
    · subst hjk; rfl
    · exact (hswap hij).trans (hshift hij.symm hik hjk)
  have hcol : ∀ {i j k : Fin n} (hij : i ≠ j) (hkj : k ≠ j), c i j hij = c k j hkj := by
    intro i j k hij hkj
    exact (hswap hij).trans ((hrow hij.symm hkj.symm).trans (hswap hkj.symm))
  have hc_eq : ∀ {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b), c i j hij = c a b hab := by
    intro i j a b hij hab
    by_cases hib : i = b
    · subst hib
      exact (hrow hij hab.symm).trans (hswap hab.symm)
    · exact (hrow hij hib).trans (hcol hib hab)
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ j₀ := by simp [i₀, j₀]
  let ω : K := c i₀ j₀ h01
  have hG_single : ∀ {i j : Fin n} (hij : i ≠ j),
      G (single i j hij (1 : K)) = ω • single i j hij (1 : K) := by
    intro i j hij
    rw [hGe hij, hc_eq hij h01]
  have hG_cartan : ∀ h : sl (Fin n) K, h ∈ diagonalCartan (Fin n) K → G h = ω • h := by
    intro h hh
    have hdiff_mem : G h - ω • h ∈ diagonalCartan (Fin n) K :=
      (diagonalCartan (Fin n) K).sub_mem (hG_diag h hh) ((diagonalCartan (Fin n) K).smul_mem ω hh)
    have hdiff_const : ∀ i j : Fin n, (G h - ω • h).val i i = (G h - ω • h).val j j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hp := hpol h (single i j hij (1 : K))
        rw [hG_single hij, lie_smul, lie_single_of_mem_diagonalCartan hh hij (1 : K),
          lie_single_of_mem_diagonalCartan (hG_diag h hh) hij (1 : K)] at hp
        have hval := congrArg (fun M : sl (Fin n) K ↦ M.val i j) hp
        simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_single,
          Matrix.single_apply, and_self, ↓reduceIte, mul_one] at hval
        have hsub : (G h).val i i - ω * h.val i i = (G h).val j j - ω * h.val j j := by
          linear_combination -hval
        simpa [Submodule.coe_sub, SetLike.val_smul] using hsub
    have htr : Matrix.trace (G h - ω • h).val = 0 := mem_sl_iff.mp (G h - ω • h).2
    have hsum : (∑ i : Fin n, (G h - ω • h).val i i) = (n : K) * (G h - ω • h).val i₀ i₀ := by
      have hc : (∑ i : Fin n, (G h - ω • h).val i i) = ∑ _i : Fin n, (G h - ω • h).val i₀ i₀ :=
        Finset.sum_congr rfl fun i _ ↦ hdiff_const i i₀
      rw [hc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hmul : (n : K) * (G h - ω • h).val i₀ i₀ = 0 := by rw [← hsum]; exact htr
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hi₀ : (G h - ω • h).val i₀ i₀ = 0 := (mul_eq_zero.mp hmul).resolve_left hn0
    apply eq_of_sub_eq_zero
    apply Subtype.ext
    ext a b
    by_cases hab : a = b
    · subst hab; rw [ZeroMemClass.coe_zero, Matrix.zero_apply, hdiff_const a i₀, hi₀]
    · rw [ZeroMemClass.coe_zero, Matrix.zero_apply,
        mem_diagonalCartan_iff_apply.mp hdiff_mem a b hab]
  refine ⟨ω, ?_⟩
  let kerSub : Submodule K (sl (Fin n) K) := LinearMap.ker (G - ω • LinearMap.id)
  have hker_top : kerSub = ⊤ := by
    rw [eq_top_iff, ← sl_eq_sup_diagonalCartan_single K n]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro h hh
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hG_cartan h hh, sub_self]
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hG_single hij.ne, sub_self]
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hG_single hij.ne.symm, sub_self]
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ kerSub := by rw [hker_top]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply] at hx
  exact eq_of_sub_eq_zero hx

end LinearCommutingEndomorphism

section PolynomialRatio

/-- If a polynomial curve `B(t) = ∑ k < N, t ^ k • w k` in a finite-dimensional vector space over
an algebraically closed field is nowhere zero and consists entirely of eigenvectors of `L`, with
`L (w 0) = c • w 0` (`w 0 ≠ 0`, `c ≠ 0`), then every coefficient `w k` (`k < N`) satisfies
`L (w k) = c • w k`. -/
theorem polynomial_linear_ratio_eq_const
    {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L : V →ₗ[K] V) (N : ℕ) (hN : 0 < N) (w : ℕ → V) (c : K)
    (hw0_ne : w 0 ≠ 0) (hc : c ≠ 0) (hL0 : L (w 0) = c • w 0)
    (hB_ne : ∀ t : K, (∑ k ∈ Finset.range N, t ^ k • w k) ≠ 0)
    (hB_eig : ∀ t : K, ∃ lam : K,
      L (∑ k ∈ Finset.range N, t ^ k • w k) = lam • ∑ k ∈ Finset.range N, t ^ k • w k) :
    ∀ k : ℕ, k < N → L (w k) = c • w k := by
  classical
  let ι := Fin (Module.finrank K V)
  let b := Module.finBasis K V
  let S : Finset ℕ := (Finset.range N).filter fun k ↦ w k ≠ 0
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hw0_ne⟩
  let d : ℕ := S.max' ⟨0, h0S⟩
  have hd_mem : d ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hd_lt : d < N := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
  have hwd_ne : w d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hw_gt_zero : ∀ {k : ℕ}, k < N → d < k → w k = 0 := by
    intro k hkN hdk
    by_contra hwk
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hwk⟩
    have hle : k ≤ d := Finset.le_max' S k hkS
    omega
  let B : K → V := fun t ↦ ∑ k ∈ Finset.range (d + 1), t ^ k • w k
  have hB_eq : ∀ t : K, (∑ k ∈ Finset.range N, t ^ k • w k) = B t := by
    intro t
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hd_lt))
      fun k hkN hkd ↦ ?_).symm
    have hkn : k < N := Finset.mem_range.mp hkN
    have hdk : d < k := by
      rw [Finset.mem_range] at hkd
      omega
    rw [hw_gt_zero hkn hdk, smul_zero]
  let P : ι → Polynomial K := fun r ↦
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (b.repr (w k) r) * Polynomial.X ^ k
  let Q : ι → Polynomial K := fun r ↦
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (b.repr (L (w k)) r) * Polynomial.X ^ k
  have hP_eval : ∀ (r : ι) (t : K), (P r).eval t = b.repr (B t) r := by
    intro r t
    simp only [P, B, ← Polynomial.coe_evalRingHom, map_sum, map_smul]
    change (∑ k ∈ Finset.range (d + 1), Polynomial.evalRingHom t
        (Polynomial.C (b.repr (w k) r) * Polynomial.X ^ k)) =
      Finsupp.lapply (R := K) r (∑ k ∈ Finset.range (d + 1), t ^ k • b.repr (w k))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_smul, Finsupp.lapply_apply, smul_eq_mul]
    rw [mul_comm]
  have hQ_eval : ∀ (r : ι) (t : K), (Q r).eval t = b.repr (L (B t)) r := by
    intro r t
    simp only [Q, B, ← Polynomial.coe_evalRingHom, map_sum, map_smul]
    change (∑ k ∈ Finset.range (d + 1), Polynomial.evalRingHom t
        (Polynomial.C (b.repr (L (w k)) r) * Polynomial.X ^ k)) =
      Finsupp.lapply (R := K) r (∑ k ∈ Finset.range (d + 1), t ^ k • b.repr (L (w k)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_smul, Finsupp.lapply_apply, smul_eq_mul]
    rw [mul_comm]
  have hP_coeff : ∀ (r : ι) (k : ℕ),
      (P r).coeff k = if k ≤ d then b.repr (w k) r else 0 := by
    intro r k
    change Polynomial.lcoeff K k (P r) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : k ≤ d
    · simp [hkd, Nat.lt_succ_of_le hkd]
    · simp only [hkd, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ite_eq_right_iff.mpr fun hmk ↦ absurd (hmk ▸ hmd) hkd
  have hQ_coeff : ∀ (r : ι) (k : ℕ),
      (Q r).coeff k = if k ≤ d then b.repr (L (w k)) r else 0 := by
    intro r k
    change Polynomial.lcoeff K k (Q r) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : k ≤ d
    · simp [hkd, Nat.lt_succ_of_le hkd]
    · simp only [hkd, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ite_eq_right_iff.mpr fun hmk ↦ absurd (hmk ▸ hmd) hkd
  have hQ_deg : ∀ r : ι, (Q r).natDegree ≤ d := fun r ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hQ_coeff, ite_eq_right_iff.mpr (by omega)]
  have hcoord_ne : ∀ {v : V}, v ≠ 0 → ∃ r : ι, b.repr v r ≠ 0 := by
    intro v hv
    by_contra! hzero
    apply hv
    apply b.repr.injective
    ext r
    simp [hzero r]
  obtain ⟨r₁, hr₁⟩ := hcoord_ne hw0_ne
  obtain ⟨r₀, hr₀⟩ := hcoord_ne hwd_ne
  have hPr1_eval0 : (P r₁).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le d) h]
    exact hr₁
  have hPr1_ne : P r₁ ≠ 0 := fun h ↦ hPr1_eval0 (by simp [h])
  have hQr1_eval0 : (Q r₁).eval 0 = c * (P r₁).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      hQ_coeff, hP_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le d) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le d) h, hL0, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hQr1_ne : Q r₁ ≠ 0 := by
    intro h
    have h0 : (Q r₁).eval 0 = 0 := by simp [h]
    rw [hQr1_eval0] at h0
    exact (mul_ne_zero hc hPr1_eval0) h0
  have hPr0_deg : (P r₀).natDegree = d := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hP_coeff, ite_eq_right_iff.mpr (by omega)]
    · rw [hP_coeff, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact hr₀
  have hPr0_ne : P r₀ ≠ 0 := fun h ↦ by
    have hcoeff : (P r₀).coeff d = b.repr (w d) r₀ := by
      rw [hP_coeff, ite_eq_left_iff.mpr fun h1 ↦ absurd le_rfl h1]
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact hr₀ hcoeff.symm
  have hcross : ∀ r s : ι, P s * Q r = Q s * P r := by
    intro r s
    apply Polynomial.funext
    intro t
    obtain ⟨lam, hlam⟩ := hB_eig t
    rw [hB_eq t] at hlam
    simp only [Polynomial.eval_mul, hP_eval, hQ_eval, hlam, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hmult : ∀ a : K, (P r₁).rootMultiplicity a ≤ (Q r₁).rootMultiplicity a := by
    intro a
    have hBa : B a ≠ 0 := by rw [← hB_eq a]; exact hB_ne a
    obtain ⟨s, hs⟩ := hcoord_ne hBa
    have hPs_eval : (P s).eval a ≠ 0 := by rwa [hP_eval]
    have hPs_ne : P s ≠ 0 := fun h ↦ hPs_eval (by simp [h])
    have hPs_mult : (P s).rootMultiplicity a = 0 :=
      Polynomial.rootMultiplicity_eq_zero hPs_eval
    have hprod_ne : P s * Q r₁ ≠ 0 := mul_ne_zero hPs_ne hQr1_ne
    have hprod_eq := congrArg (fun p : Polynomial K ↦ p.rootMultiplicity a) (hcross r₁ s)
    have hprod_ne' : Q s * P r₁ ≠ 0 := by rwa [← hcross r₁ s]
    rw [Polynomial.rootMultiplicity_mul hprod_ne, Polynomial.rootMultiplicity_mul hprod_ne',
      hPs_mult, zero_add] at hprod_eq
    omega
  have hdvd : P r₁ ∣ Q r₁ := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hPr1_ne hQr1_ne]
    rw [Multiset.le_iff_count]
    intro a
    rw [Polynomial.count_roots, Polynomial.count_roots]
    exact hmult a
  obtain ⟨F, hF⟩ := hdvd
  have hF_ne : F ≠ 0 := fun h ↦ hQr1_ne (by simp [hF, h])
  have hQF : ∀ r : ι, Q r = F * P r := by
    intro r
    have hc_eq := hcross r r₁
    rw [hF] at hc_eq
    have heq : P r₁ * Q r = P r₁ * (F * P r) := by
      calc
        P r₁ * Q r = (P r₁ * F) * P r := hc_eq
        _ = P r₁ * (F * P r) := by ring
    exact mul_left_cancel₀ hPr1_ne heq
  have hQr0_ne : Q r₀ ≠ 0 := by
    rw [hQF r₀]
    exact mul_ne_zero hF_ne hPr0_ne
  have hF_deg : F.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree (hQF r₀)
    rw [Polynomial.natDegree_mul hF_ne hPr0_ne, hPr0_deg] at hdeg
    have hle := hQ_deg r₀
    omega
  have hlam₀ : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hF_deg
  have hlam₀_c : F.coeff 0 = c := by
    have heval := congrArg (fun p : Polynomial K ↦ p.eval 0) (hQF r₁)
    conv_rhs at heval => rw [hlam₀, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hQr1_eval0] at heval
    exact mul_right_cancel₀ hPr1_eval0 heval.symm
  have hQ_const : ∀ r : ι, Q r = Polynomial.C c * P r := by
    intro r
    rw [hQF r, hlam₀, hlam₀_c]
  intro k hkN
  by_cases hkd : d < k
  · rw [hw_gt_zero hkN hkd, map_zero, smul_zero]
  · have hkle : k ≤ d := Nat.le_of_not_lt hkd
    apply b.repr.injective
    ext r
    have hcoef := congrArg (fun p : Polynomial K ↦ p.coeff k) (hQ_const r)
    rw [Polynomial.coeff_C_mul, hQ_coeff, hP_coeff,
      ite_eq_left_iff.mpr fun h ↦ absurd hkle h,
      ite_eq_left_iff.mpr fun h ↦ absurd hkle h] at hcoef
    simpa [map_smul] using hcoef

end PolynomialRatio

section IrreducibleModuleHom

open LieAlgebra.SpecialLinear

/-- Any nonzero `sl (Fin n) K`-module homomorphism from `sl (Fin n) K` into an irreducible
module `V` (`2 ≤ n`, characteristic zero) is bijective. -/
theorem sl_lieModuleHom_bijective_of_ne_zero
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (θ : sl (Fin n) K →ₗ[K] V)
    (hθ_lie : ∀ g₁ g₂ : sl (Fin n) K, θ ⁅g₁, g₂⁆ = ⁅g₁, θ g₂⁆)
    (hθ_ne : θ ≠ 0) :
    Function.Bijective θ := by
  have hsimp : LieAlgebra.IsSimple K (sl (Fin n) K) :=
    sl_isSimple (K := K) (ι := Fin n) (by simpa using hn)
  let I : LieIdeal K (sl (Fin n) K) :=
    { toSubmodule := LinearMap.ker θ
      lie_mem := fun {x y} hy ↦ by
        change θ y = 0 at hy
        change θ ⁅x, y⁆ = 0
        rw [hθ_lie x y, hy, lie_zero] }
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    apply hθ_ne
    ext g
    have hg : g ∈ I := by rw [htop]; trivial
    exact hg
  have hI_bot : I = ⊥ := (hsimp.eq_bot_or_eq_top I).resolve_right hI_ne_top
  have hinj : Function.Injective θ := by
    rw [← LinearMap.ker_eq_bot]
    exact congrArg LieSubmodule.toSubmodule hI_bot
  let W : LieSubmodule K (sl (Fin n) K) V :=
    { toSubmodule := LinearMap.range θ
      lie_mem := fun {g v} hv ↦ by
        obtain ⟨x, rfl⟩ := hv
        exact ⟨⁅g, x⁆, hθ_lie g x⟩ }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply hθ_ne
    ext g
    have hg : θ g ∈ W := ⟨g, rfl⟩
    rw [hbot] at hg
    exact hg
  have hW_nontriv : Nontrivial W := by
    have hnz : ∃ g, θ g ≠ 0 := by
      by_contra! hzero
      apply hθ_ne
      ext g
      exact hzero g
    obtain ⟨g, hg⟩ := hnz
    exact ⟨⟨0, ⟨θ g, ⟨g, rfl⟩⟩, fun h ↦ hg (Subtype.ext_iff.mp h).symm⟩⟩
  have hW_top : W = ⊤ := LieSubmodule.eq_top_of_isIrreducible K (sl (Fin n) K) V W
  have hsurj : Function.Surjective θ := by
    rw [← LinearMap.range_eq_top]
    exact congrArg LieSubmodule.toSubmodule hW_top
  exact ⟨hinj, hsurj⟩

end IrreducibleModuleHom

section TransvectionBlocks

open LieAlgebra.SpecialLinear RightLeibnizSemidirect

private theorem negRightMul_inl_single_apply'
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K) (y : RightLeibnizSemidirect (sl (Fin n) K) V) :
    (-RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (inl K (single i j hij c))) y =
      ⟨⁅single i j hij c, y.fst⁆, ⁅single i j hij c, y.snd⁆⟩ := by
  rw [RightLeibnizDerivation.neg_apply, RightLeibnizAlgebra.rightMulDeriv_apply]
  refine RightLeibnizSemidirect.ext ?_ ?_
  · rw [neg_fst, bracket_fst, inl_fst, ← lie_skew, neg_neg]
  · simp

/-- `liftTransvectionSemidirect hij t` preserves the `sl (Fin n) K` summand (`snd = 0` on
`inl K g`). -/
theorem liftTransvectionSemidirect_inl_snd
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (t : K) (g : sl (Fin n) K) :
    (liftTransvectionSemidirect (V := V) hij t (inl K g)).snd = 0 := by
  let D := -RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
    (inl K (single i j hij t))
  have hiter : ∀ k : ℕ, (D^[k] (inl K g)).snd = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [D]
      rw [negRightMul_inl_single_apply', ih, lie_zero]
  obtain ⟨m, hm⟩ := isLocallyNilpotent_negRightMulDeriv_inl_single (V := V) hij t (inl K g)
  rw [liftTransvectionSemidirect_def, rightLeibnizExpDeriv_apply_eq_sum _ _ hm]
  clear hm
  induction Finset.range m using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_snd, smul_snd, hiter a, smul_zero, zero_add, ih]

/-- The off-diagonal block `blockSV` of any lifted transvection vanishes identically. -/
@[simp]
theorem blockSV_liftTransvectionSemidirect
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (t : K) :
    blockSV (liftTransvectionSemidirect (V := V) hij t) = 0 := by
  ext g
  rw [blockSV_apply]
  exact liftTransvectionSemidirect_inl_snd hij t g

/-- Every root vector `single i j hij (1 : K)` acts nilpotently on any finite-dimensional
`sl (Fin n) K`-module over an algebraically closed field of characteristic zero, with a strictly
positive nilpotency exponent. -/
theorem exists_toEnd_single_pow_eq_zero
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) :
    ∃ N : ℕ, 0 < N ∧
      (LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K))) ^ N = 0 := by
  let f := LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K))
  let h := LieModule.toEnd K (sl (Fin n) K) V (singleSubSingle i j (1 : K))
  have hcom : h ∘ₗ f - f ∘ₗ h = (2 : K) • f := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply, h, f]
    rw [leibniz_lie, lie_single_of_mem_diagonalCartan (singleSubSingle_mem_diagonalCartan i j 1)
      hij (1 : K)]
    simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, hij, hij.symm,
      and_self, ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add]
    rw [show (1 + 1 : K) = 2 by ring, smul_lie, two_smul]
    abel
  obtain ⟨M, hM⟩ := isNilpotent_toEnd_of_lie_eq_smul f h two_ne_zero hcom
  exact ⟨M + 1, Nat.succ_pos M, by rw [pow_succ, hM, zero_mul]⟩

/-- Polynomial expansion of `blockV hker (liftTransvectionSemidirect hij t) v` for any
nilpotency exponent `N` of `single i j hij (1 : K)`. -/
theorem blockV_liftTransvectionSemidirect_eq_sum
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    {i j : Fin n} (hij : i ≠ j) {N : ℕ}
    (hfN : (LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K))) ^ N = 0)
    (t : K) (v : V) :
    blockV hker (liftTransvectionSemidirect (V := V) hij t) v =
      ∑ k ∈ Finset.range N, t ^ k • ((k.factorial : K)⁻¹ •
        (((LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K))) ^ k) v)) := by
  let f := LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K))
  let D := -RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
    (inl K (single i j hij t))
  have hs_smul : single i j hij t = t • single i j hij (1 : K) := by
    apply Subtype.ext
    simp [val_single]
  have hiter : ∀ k : ℕ, D^[k] (inr K v) = inr K (t ^ k • ((f ^ k) v)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [D]
      rw [negRightMul_inl_single_apply']
      refine RightLeibnizSemidirect.ext ?_ ?_
      · simp
      · simp only [inr_snd, hs_smul, smul_lie, lie_smul, pow_succ', mul_apply_eq_comp, f,
          LieModule.toEnd_apply_apply]
        rw [smul_smul, mul_comm]
  have hDN : D^[N] (inr K v) = 0 := by
    rw [hiter N, hfN, LinearMap.zero_apply, smul_zero, map_zero]
  rw [blockV_apply, liftTransvectionSemidirect_def, rightLeibnizExpDeriv_apply_eq_sum _ _ hDN]
  simp_rw [hiter, ← map_smul, ← map_sum, inr_snd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm]

end TransvectionBlocks

section SubmoduleInvariance

open LieAlgebra.SpecialLinear

/-- A `K`-subspace of an `sl (Fin n) K`-module that is closed under the action of every
off-diagonal root vector `single a b hab (1 : K)` is an `sl (Fin n) K`-submodule. -/
theorem submodule_invariant_of_forall_single_mem
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (W : Submodule K V)
    (hsingle : ∀ (a b : Fin n) (hab : a ≠ b) (v : V),
      v ∈ W → ⁅single a b hab (1 : K), v⁆ ∈ W)
    (g : sl (Fin n) K) (v : V) (hv : v ∈ W) :
    ⁅g, v⁆ ∈ W := by
  let M : Submodule K (sl (Fin n) K) :=
    { carrier := { x : sl (Fin n) K | ∀ w ∈ W, ⁅x, w⁆ ∈ W }
      zero_mem' := fun w _ ↦ by rw [zero_lie]; exact W.zero_mem
      add_mem' := fun {x y} hx hy w hw ↦ by
        rw [add_lie]
        exact W.add_mem (hx w hw) (hy w hw)
      smul_mem' := fun r {x} hx w hw ↦ by
        rw [smul_lie]
        exact W.smul_mem r (hx w hw) }
  have hdiag_mem : (diagonalCartan (Fin n) K).toSubmodule ≤ M := by
    intro h hh w hw
    by_cases hne : Nonempty (Fin n)
    · obtain ⟨i₀⟩ := hne
      have h_eq : h = ∑ a : Fin n, h.val a a • singleSubSingle a i₀ (1 : K) := by
        apply Subtype.ext
        ext r c
        have hval_sum : ∀ (s : Finset (Fin n)) (F : Fin n → sl (Fin n) K),
            (∑ a ∈ s, F a).val = ∑ a ∈ s, (F a).val := by
          intro s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hval_sum, Matrix.sum_apply]
        simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_singleSubSingle,
          Matrix.sub_apply, Matrix.single_apply]
        by_cases hrc : r = c
        · subst hrc
          simp only [and_self, ↓reduceIte, mul_sub, mul_ite, mul_one, mul_zero,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          by_cases hri : i₀ = r
          · subst hri
            have htr : ∑ a : Fin n, h.val a a = 0 := mem_sl_iff.mp h.2
            simp [htr]
          · simp [hri]
        · rw [mem_diagonalCartan_iff_apply.mp hh r c hrc]
          symm
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have h1 : (if a = r ∧ a = c then (1 : K) else 0) = 0 :=
            ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hrc
          have h2 : (if i₀ = r ∧ i₀ = c then (1 : K) else 0) = 0 :=
            ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hrc
          simp [h1, h2]
      have hcoroot : ∀ a : Fin n, ⁅singleSubSingle a i₀ (1 : K), w⁆ ∈ W := by
        intro a
        by_cases hai : a = i₀
        · subst hai
          have h0 : singleSubSingle a a (1 : K) = 0 := by apply Subtype.ext; simp
          rw [h0, zero_lie]
          exact W.zero_mem
        · rw [← sl_lie_single_single_swap' hai]
          have h1 := hsingle a i₀ hai ⁅single i₀ a (Ne.symm hai) (1 : K), w⁆
            (hsingle i₀ a (Ne.symm hai) w hw)
          have h2 := hsingle i₀ a (Ne.symm hai) ⁅single a i₀ hai (1 : K), w⁆
            (hsingle a i₀ hai w hw)
          have heq : ⁅⁅single a i₀ hai (1 : K), single i₀ a (Ne.symm hai) (1 : K)⁆, w⁆ =
              ⁅single a i₀ hai (1 : K), ⁅single i₀ a (Ne.symm hai) (1 : K), w⁆⁆ -
                ⁅single i₀ a (Ne.symm hai) (1 : K), ⁅single a i₀ hai (1 : K), w⁆⁆ := by
            rw [leibniz_lie (single a i₀ hai (1 : K)) (single i₀ a (Ne.symm hai) (1 : K)) w]
            abel
          rw [heq]
          exact W.sub_mem h1 h2
      rw [h_eq]
      clear h_eq
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [W.zero_mem]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_lie, smul_lie]
        exact W.add_mem (W.smul_mem _ (hcoroot a)) ih
    · rw [not_nonempty_iff] at hne
      have hh0 : h = 0 := Subtype.ext <| Matrix.ext fun i ↦ isEmptyElim i
      rw [hh0, zero_lie]
      exact W.zero_mem
  have hM_top : M = ⊤ := by
    rw [eq_top_iff, ← sl_eq_sup_diagonalCartan_single K n]
    refine sup_le (sup_le hdiag_mem ?_) ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩ w hw
      exact hsingle i j hij.ne w hw
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩ w hw
      exact hsingle j i hij.ne.symm w hw
  have hgM : g ∈ M := by rw [hM_top]; trivial
  exact hgM v hv

end SubmoduleInvariance

end PolynomialRigidity

end Papers.arxiv_1803_03142

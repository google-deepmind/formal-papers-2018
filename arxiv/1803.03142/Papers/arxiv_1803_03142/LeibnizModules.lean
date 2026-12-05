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
public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_1803_03142.Defs
public import Papers.arxiv_1803_03142.LeibnizBlocks
public import Papers.arxiv_1803_03142.Semidirect
public import Papers.arxiv_1803_03142.SlHighestWeight

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Taylor Exponential of Leibniz Derivations and `GL_n(K)` Semidirect Lifts

Formalization of the §3 structural machinery in Ayupov and Kudaybergenov,
*Local automorphisms on finite-dimensional Lie and Leibniz algebras* (`arXiv:1803.03142`,
standard Lean axioms):

- `LeibnizBlocks` (re-exported): triangular block decomposition on `RightLeibnizSemidirect G V`.
- `SlHighestWeight` (re-exported): elementary `diagonalCartan` highest-weight and `sl₂`-chain
  theory for finite-dimensional irreducible nontrivial `sl (Fin n) K`-modules.
- `TaylorExponentialAndLift`: Taylor exponential `rightLeibnizExpDeriv` of locally nilpotent right
  Leibniz derivations, nilpotency criterion `isNilpotent_toEnd_of_lie_eq_smul`, and lifting
  `SpecialLinearGroup (Fin n) K` and `GeneralLinearGroup (Fin n) K` conjugations on `sl (Fin n) K`
  to global automorphisms of `RightLeibnizSemidirect (sl (Fin n) K) V`.
-/

public section

namespace Papers.arxiv_1803_03142

section TaylorExponentialAndLift

section TaylorExponential

variable {K A : Type*} [Field K] [RightLeibnizRing A] [RightLeibnizAlgebra K A]

private theorem deriv_iterate_add (D : RightLeibnizDerivation K A) (n : ℕ) (x y : A) :
    D^[n] (x + y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem deriv_iterate_smul (D : RightLeibnizDerivation K A) (n : ℕ) (r : K) (x : A) :
    D^[n] (r • x) = r • D^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

private theorem deriv_iterate_zero (D : RightLeibnizDerivation K A) (n : ℕ) :
    D^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]

private theorem deriv_iterate_eq_zero_of_le (D : RightLeibnizDerivation K A) {x : A} {m n : ℕ}
    (hmn : m ≤ n) (hm : D^[m] x = 0) : D^[n] x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply, hm, deriv_iterate_zero]

private theorem sum_lie_left {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, RightLeibnizRing.add_lie, ih]

private theorem lie_sum_right {ι : Type*} (s : Finset ι) (x : A) (g : ι → A) :
    ⁅x, ∑ j ∈ s, g j⁆ = ∑ j ∈ s, ⁅x, g j⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, RightLeibnizRing.lie_add, ih]

private theorem deriv_iterate_lie (D : RightLeibnizDerivation K A) (n : ℕ) (x y : A) :
    D^[n] ⁅x, y⁆ =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D^[k] x, D^[n - k] y⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_smul, D.map_lie, smul_add, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D (D^[k] x), D^[n - k] y⁆) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D^[k + 1] x, D^[n - k] y⁆ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Function.iterate_succ_apply' D k x]
    have h2 : (∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D^[k] x, D (D^[n - k] y)⁆) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D^[k] x, D^[n + 1 - k] y⁆ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Function.iterate_succ_apply' D (n - k) y, Nat.sub_add_comm hkn]
    rw [h1, h2]
    have hsum1 :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D^[k + 1] x, D^[n - k] y⁆) =
        (∑ k ∈ Finset.range n, (n.choose k : K) • ⁅D^[k + 1] x, D^[n - k] y⁆) +
          ⁅D^[n + 1] x, D^[0] y⁆ := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul]
    have hsum2 :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : K) • ⁅D^[k] x, D^[n + 1 - k] y⁆) =
        ⁅D^[0] x, D^[n + 1] y⁆ +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : K) • ⁅D^[k + 1] x, D^[n - k] y⁆ := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_smul,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Nat.succ_sub_succ_eq_sub]
    rw [hsum1, hsum2]
    have hrhs :
        (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : K) • ⁅D^[k] x, D^[n + 1 - k] y⁆) =
        ⁅D^[0] x, D^[n + 1] y⁆ +
          (∑ k ∈ Finset.range n,
            ((n.choose k + n.choose (k + 1) : ℕ) : K) • ⁅D^[k + 1] x, D^[n - k] y⁆) +
          ⁅D^[n + 1] x, D^[0] y⁆ := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_smul]
      rw [add_comm (∑ k ∈ Finset.range n, _)]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ n k, Nat.add_comm (n.choose k) (n.choose (k + 1)),
        Nat.succ_sub_succ_eq_sub]
    rw [hrhs]
    simp_rw [Nat.cast_add, add_smul, Finset.sum_add_distrib]
    abel

private theorem sum_range_mul_eq_sum_antidiagonal (f : ℕ → ℕ → A) (M : ℕ)
    (hf : ∀ i j, M ≤ i + j → f i j = 0) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j) =
      ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range (k + 1), f i (k - i) := by
  classical
  have h1 : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j) =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ p.1 + p.2 < M), f p.1 p.2 := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_filter_of_ne fun p _ hp ↦ ?_
    by_contra hlt
    exact hp (hf p.1 p.2 (Nat.not_lt.mp hlt))
  have h2 : (∑ k ∈ Finset.range M, ∑ i ∈ Finset.range (k + 1), f i (k - i)) =
      ∑ k ∈ Finset.range M, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i j)]
  rw [h1, h2, Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1 + p.2, p⟩)
    (fun s _ ↦ s.2)
    (fun p hp ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Finset.mem_antidiagonal.mpr rfl⟩)
    (fun s hs ↦ by
      have hs1 : s.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hs).1
      have hs2 : s.2.1 + s.2.2 = s.1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         by omega⟩)
    (fun _ _ ↦ rfl)
    (fun s hs ↦ by
      rcases s with ⟨k, p⟩
      have hp : p.1 + p.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).2
      subst hp
      rfl)
    (fun _ _ ↦ rfl)

private theorem expDeriv_sum_eq_of_nilp (D : RightLeibnizDerivation K A) {x : A} {m n : ℕ}
    (hm : D^[m] x = 0) (hn : D^[n] x = 0) :
    (∑ i ∈ Finset.range m, ((i.factorial : K)⁻¹) • D^[i] x) =
      ∑ i ∈ Finset.range n, ((i.factorial : K)⁻¹) • D^[i] x := by
  have hle : ∀ {p q : ℕ}, p ≤ q → D^[p] x = 0 →
      (∑ i ∈ Finset.range p, ((i.factorial : K)⁻¹) • D^[i] x) =
        ∑ i ∈ Finset.range q, ((i.factorial : K)⁻¹) • D^[i] x := by
    intro p q hpq hp
    refine Finset.sum_subset (Finset.range_mono hpq) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [deriv_iterate_eq_zero_of_le D hi hp, smul_zero]
  rcases le_total m n with hmn | hnm
  · exact hle hmn hm
  · exact (hle hnm hn).symm

private theorem neg_deriv_iterate (D : RightLeibnizDerivation K A) (n : ℕ) (x : A) :
    (-D)^[n] x = (-1 : K) ^ n • D^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, RightLeibnizDerivation.neg_apply, map_smul,
      Function.iterate_succ_apply', pow_succ', mul_smul, neg_one_smul]

private noncomputable def expDerivFun (D : RightLeibnizDerivation K A)
    (hD : ∀ x : A, ∃ n : ℕ, D^[n] x = 0) (x : A) : A :=
  ∑ i ∈ Finset.range (hD x).choose, ((i.factorial : K)⁻¹) • D^[i] x

private theorem expDerivFun_eq_sum (D : RightLeibnizDerivation K A)
    (hD : ∀ x : A, ∃ n : ℕ, D^[n] x = 0) {x : A} {n : ℕ} (hn : D^[n] x = 0) :
    expDerivFun D hD x = ∑ i ∈ Finset.range n, ((i.factorial : K)⁻¹) • D^[i] x :=
  expDeriv_sum_eq_of_nilp D (hD x).choose_spec hn

private theorem expDerivFun_neg_comp [CharZero K] (D : RightLeibnizDerivation K A)
    (hD : ∀ x : A, ∃ n : ℕ, D^[n] x = 0)
    (hneg : ∀ x : A, ∃ n : ℕ, (-D)^[n] x = 0) (x : A) :
    expDerivFun (-D) hneg (expDerivFun D hD x) = x := by
  obtain ⟨N, hN⟩ := hD x
  let M := N + 1
  have hMx : D^[M] x = 0 := deriv_iterate_eq_zero_of_le D (Nat.le_succ N) hN
  have hD_sum : ∀ i : ℕ, D^[i] (∑ j ∈ Finset.range M, ((j.factorial : K)⁻¹) • D^[j] x) =
      ∑ j ∈ Finset.range M, ((j.factorial : K)⁻¹) • D^[i + j] x := fun i ↦ by
    induction Finset.range M using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, deriv_iterate_add, ih,
        deriv_iterate_smul, Function.iterate_add_apply]
  have hMy : (-D)^[M] (expDerivFun D hD x) = 0 := by
    rw [neg_deriv_iterate, expDerivFun_eq_sum D hD hMx, hD_sum M]
    have hz : ∑ j ∈ Finset.range M, ((j.factorial : K)⁻¹) • D^[M + j] x = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [deriv_iterate_eq_zero_of_le D (Nat.le_add_right M j) hMx, smul_zero]
    rw [hz, smul_zero]
  rw [expDerivFun_eq_sum (-D) hneg hMy, expDerivFun_eq_sum D hD hMx]
  have hterm : ∀ i : ℕ,
      ((i.factorial : K)⁻¹) • (-D)^[i] (∑ j ∈ Finset.range M, ((j.factorial : K)⁻¹) • D^[j] x) =
      ∑ j ∈ Finset.range M,
        (((i.factorial : K)⁻¹ * ((-1 : K) ^ i * (j.factorial : K)⁻¹)) • D^[i + j] x) := by
    intro i
    rw [neg_deriv_iterate, hD_sum i, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, mul_assoc]
  simp_rw [hterm]
  have hzero : ∀ i j : ℕ, M ≤ i + j →
      (((i.factorial : K)⁻¹ * ((-1 : K) ^ i * (j.factorial : K)⁻¹)) • D^[i + j] x) = 0 :=
    fun i j hij ↦ by rw [deriv_iterate_eq_zero_of_le D hij hMx, smul_zero]
  rw [sum_range_mul_eq_sum_antidiagonal _ M hzero]
  have hcollapse : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 1),
        ((i.factorial : K)⁻¹ * ((-1 : K) ^ i * ((k - i).factorial : K)⁻¹)) •
          D^[i + (k - i)] x) =
      (∑ i ∈ Finset.range (k + 1),
        (i.factorial : K)⁻¹ * ((-1 : K) ^ i * ((k - i).factorial : K)⁻¹)) • D^[k] x := by
    intro k
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_of_le hik]
  simp_rw [hcollapse]
  have hcoeff_pos : ∀ k : ℕ, 0 < k →
      (∑ i ∈ Finset.range (k + 1),
        (i.factorial : K)⁻¹ * ((-1 : K) ^ i * ((k - i).factorial : K)⁻¹)) = 0 := by
    intro k hk_pos
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul : (k.factorial : K) *
        (∑ i ∈ Finset.range (k + 1),
          (i.factorial : K)⁻¹ * ((-1 : K) ^ i * ((k - i).factorial : K)⁻¹)) = 0 := by
      rw [Finset.mul_sum]
      have hterm_eq : ∀ i ∈ Finset.range (k + 1),
          (k.factorial : K) *
            ((i.factorial : K)⁻¹ * ((-1 : K) ^ i * ((k - i).factorial : K)⁻¹)) =
          (-1 : K) ^ i * (1 : K) ^ (k - i) * (k.choose i : K) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch : (k.choose i : K) * (i.factorial : K) * ((k - i).factorial : K) =
            (k.factorial : K) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
        have hif : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hkif : ((k - i).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
        rw [← hch]
        field_simp
        simp
      rw [Finset.sum_congr rfl hterm_eq, ← add_pow (-1 : K) (1 : K) k]
      simp [hk_pos.ne']
    exact (mul_eq_zero.mp hmul).resolve_left hkf
  change ∑ k ∈ Finset.range (N + 1), _ = x
  rw [Finset.sum_range_succ']
  have hhead : ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1 + 1),
        (i.factorial : K)⁻¹ * ((-1 : K) ^ i * ((k + 1 - i).factorial : K)⁻¹)) •
          D^[k + 1] x = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hcoeff_pos (k + 1) (Nat.succ_pos k), zero_smul]
  rw [hhead, zero_add]
  simp

private theorem expDerivFun_map_lie [CharZero K] (D : RightLeibnizDerivation K A)
    (hD : ∀ x : A, ∃ n : ℕ, D^[n] x = 0) (x y : A) :
    expDerivFun D hD ⁅x, y⁆ = ⁅expDerivFun D hD x, expDerivFun D hD y⁆ := by
  obtain ⟨Nx, hNx⟩ := hD x
  obtain ⟨Ny, hNy⟩ := hD y
  let M := Nx + Ny
  have hMx : D^[M] x = 0 := deriv_iterate_eq_zero_of_le D (Nat.le_add_right Nx Ny) hNx
  have hMy : D^[M] y = 0 := deriv_iterate_eq_zero_of_le D (Nat.le_add_left Ny Nx) hNy
  have hMxy : D^[M] ⁅x, y⁆ = 0 := by
    rw [deriv_iterate_lie]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkx : Nx ≤ k
    · rw [deriv_iterate_eq_zero_of_le D hkx hNx, RightLeibnizRing.zero_lie, smul_zero]
    · have hky : Ny ≤ M - k := by omega
      rw [deriv_iterate_eq_zero_of_le D hky hNy, RightLeibnizRing.lie_zero, smul_zero]
  rw [expDerivFun_eq_sum D hD hMxy, expDerivFun_eq_sum D hD hMx, expDerivFun_eq_sum D hD hMy]
  rw [sum_lie_left]
  have hright : (∑ i ∈ Finset.range M, ⁅((i.factorial : K)⁻¹) • D^[i] x,
      ∑ j ∈ Finset.range M, ((j.factorial : K)⁻¹) • D^[j] y⁆) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • ⁅D^[i] x, D^[j] y⁆ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, smul_smul]
  rw [hright]
  have hzero : ∀ i j : ℕ, M ≤ i + j →
      ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • ⁅D^[i] x, D^[j] y⁆ = 0 := by
    intro i j hij
    by_cases hix : Nx ≤ i
    · rw [deriv_iterate_eq_zero_of_le D hix hNx, RightLeibnizRing.zero_lie, smul_zero]
    · have hjy : Ny ≤ j := by omega
      rw [deriv_iterate_eq_zero_of_le D hjy hNy, RightLeibnizRing.lie_zero, smul_zero]
  rw [sum_range_mul_eq_sum_antidiagonal _ M hzero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_iterate_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (k.choose i : K) * (i.factorial : K) * ((k - i).factorial : K) =
      (k.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hif : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hkif : ((k - i).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hchk : (k.choose i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  rw [smul_smul]
  congr 1
  rw [← hch]
  field_simp

/-- Taylor exponential `∑ n, (n!)⁻¹ • D^[n]` of a locally nilpotent right Leibniz derivation,
bundled as a global `RightLeibnizEquiv K A A`. -/
noncomputable def rightLeibnizExpDeriv [CharZero K] (D : RightLeibnizDerivation K A)
    (hD : ∀ x : A, ∃ n : ℕ, D^[n] x = 0) : RightLeibnizEquiv K A A where
  toFun := expDerivFun D hD
  invFun := expDerivFun (-D) fun x ↦ by
    obtain ⟨n, hn⟩ := hD x
    exact ⟨n, by rw [neg_deriv_iterate, hn, smul_zero]⟩
  map_add' x y := by
    obtain ⟨nx, hnx⟩ := hD x
    obtain ⟨ny, hny⟩ := hD y
    let m := max nx ny
    have hx' : D^[m] x = 0 := deriv_iterate_eq_zero_of_le D (le_max_left _ _) hnx
    have hy' : D^[m] y = 0 := deriv_iterate_eq_zero_of_le D (le_max_right _ _) hny
    have hxy : D^[m] (x + y) = 0 := by rw [deriv_iterate_add, hx', hy', add_zero]
    rw [expDerivFun_eq_sum D hD hxy, expDerivFun_eq_sum D hD hx', expDerivFun_eq_sum D hD hy']
    simp_rw [deriv_iterate_add, smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    obtain ⟨n, hn⟩ := hD x
    have hrx : D^[n] (r • x) = 0 := by rw [deriv_iterate_smul, hn, smul_zero]
    rw [expDerivFun_eq_sum D hD hrx, expDerivFun_eq_sum D hD hn, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_iterate_smul, smul_comm]
  left_inv x := by
    have hneg : ∀ z : A, ∃ n : ℕ, (-D)^[n] z = 0 := fun z ↦ by
      obtain ⟨n, hn⟩ := hD z
      exact ⟨n, by rw [neg_deriv_iterate, hn, smul_zero]⟩
    exact expDerivFun_neg_comp D hD hneg x
  right_inv x := by
    have hneg : ∀ z : A, ∃ n : ℕ, (-D)^[n] z = 0 := fun z ↦ by
      obtain ⟨n, hn⟩ := hD z
      exact ⟨n, by rw [neg_deriv_iterate, hn, smul_zero]⟩
    have hnegneg : ∀ z : A, ∃ n : ℕ, (-(-D))^[n] z = 0 := fun z ↦ by
      rw [neg_neg]
      exact hD z
    have := expDerivFun_neg_comp (-D) hneg hnegneg x
    simpa [neg_neg] using this
  map_lie' {x y} := expDerivFun_map_lie D hD x y

/-- Finite Taylor sum formula for `rightLeibnizExpDeriv D hD x` when `D^[n] x = 0`. -/
theorem rightLeibnizExpDeriv_apply_eq_sum [CharZero K] (D : RightLeibnizDerivation K A)
    (hD : ∀ x : A, ∃ n : ℕ, D^[n] x = 0) {x : A} {n : ℕ} (hn : D^[n] x = 0) :
    rightLeibnizExpDeriv D hD x = ∑ i ∈ Finset.range n, ((i.factorial : K)⁻¹) • D^[i] x :=
  expDerivFun_eq_sum D hD hn

end TaylorExponential

section NilpotencyAndLifts

open LieAlgebra.SpecialLinear RightLeibnizSemidirect

/-- Over an algebraically closed field of characteristic zero, any endomorphism `f` of a
finite-dimensional vector space satisfying `[h, f] = c • f` with `c ≠ 0` is nilpotent. -/
theorem isNilpotent_toEnd_of_lie_eq_smul {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f h : Module.End K V) {c : K} (hc : c ≠ 0) (hcom : h ∘ₗ f - f ∘ₗ h = c • f) :
    IsNilpotent f := by
  have hshift1 : ∀ lam : K, (h - (lam + c) • (1 : Module.End K V)) ∘ₗ f =
      f ∘ₗ (h - lam • (1 : Module.End K V)) := fun lam ↦ by
    ext v
    have hv := LinearMap.congr_fun hcom v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      one_apply_eq_self] at hv ⊢
    rw [map_sub, map_smul, eq_add_of_sub_eq hv, add_smul]
    abel
  have hshift_pow : ∀ (lam : K) (k : ℕ),
      ((h - (lam + c) • (1 : Module.End K V)) ^ k) ∘ₗ f =
        f ∘ₗ ((h - lam • (1 : Module.End K V)) ^ k) := by
    intro lam k
    induction k with
    | zero => ext u; simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, hshift1 lam, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
  have hshift_mem : ∀ {lam : K} {v : V}, v ∈ h.maxGenEigenspace lam →
      f v ∈ h.maxGenEigenspace (lam + c) := by
    intro lam v hv
    rw [Module.End.mem_maxGenEigenspace] at hv ⊢
    obtain ⟨k, hk⟩ := hv
    refine ⟨k, ?_⟩
    have hcomp := LinearMap.congr_fun (hshift_pow lam k) v
    simpa [LinearMap.comp_apply, hk] using hcomp
  have hshift_pow_mem : ∀ (m : ℕ) {lam : K} {v : V}, v ∈ h.maxGenEigenspace lam →
      (f ^ m) v ∈ h.maxGenEigenspace (lam + (m : K) * c) := by
    intro m
    induction m with
    | zero => intro lam v hv; simpa using hv
    | succ m ih =>
      intro lam v hv
      rw [pow_succ']
      change f ((f ^ m) v) ∈ h.maxGenEigenspace (lam + ((m + 1 : ℕ) : K) * c)
      have h1 := hshift_mem (ih hv)
      simpa [add_assoc, add_mul, one_mul] using h1
  let N := Module.finrank K V + 1
  have hzero : ∀ (lam : K) (v : V), v ∈ h.maxGenEigenspace lam → (f ^ N) v = 0 := by
    intro lam v hv
    by_contra hN
    have hne : ∀ k : Fin (N + 1), (f ^ k.1) v ≠ 0 := by
      intro k hk0
      have hsub : N = (N - k.1) + k.1 := by have := k.isLt; omega
      have hz : (f ^ N) v = 0 := by
        rw [hsub, pow_add]
        change (f ^ (N - k.1)) ((f ^ k.1) v) = 0
        rw [hk0, map_zero]
      exact hN hz
    let g : Fin (N + 1) → K := fun k ↦ lam + (k.1 : K) * c
    have hg_inj : Function.Injective g := fun a b hab ↦
      Fin.ext (Nat.cast_injective (mul_right_cancel₀ hc (add_left_cancel hab)))
    have hli : LinearIndependent K (fun k : Fin (N + 1) ↦ (f ^ k.1) v) :=
      (h.independent_maxGenEigenspace.comp hg_inj).linearIndependent _
        (fun k ↦ hshift_pow_mem k.1 hv) hne
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, N] at hcard
    omega
  have hker : LinearMap.ker (f ^ N) = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top h]
    exact iSup_le fun lam v hv ↦ hzero lam v hv
  refine ⟨N, LinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ LinearMap.ker (f ^ N) := by rw [hker]; trivial
  exact hv

private theorem negRightMul_inl_single_apply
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

private theorem negRightMul_inl_single_iterate_snd
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K) (k : ℕ)
    (y : RightLeibnizSemidirect (sl (Fin n) K) V) :
    ((-RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (inl K (single i j hij c)))^[k] y).snd =
      ((LieModule.toEnd K (sl (Fin n) K) V (single i j hij c)) ^ k) y.snd := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, negRightMul_inl_single_apply, pow_succ]
    rfl

private theorem single_mul_single_eq_zero_self
    {K : Type*} [CommRing K] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : K) :
    (single i j hij c).val * (single i j hij c).val = 0 := by
  simp [val_single, hij.symm]

private theorem lie_single_lie_single_val
    {K : Type*} [CommRing K] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : K) (g : sl (Fin n) K) :
    ⁅single i j hij c, ⁅single i j hij c, g⁆⁆.val =
      -(2 : K) • ((single i j hij c).val * g.val * (single i j hij c).val) := by
  have he2 := single_mul_single_eq_zero_self hij c
  simp only [sl_bracket, mul_sub, sub_mul]
  rw [← Matrix.mul_assoc, he2, Matrix.zero_mul, zero_sub, Matrix.mul_assoc g.val, he2,
    Matrix.mul_zero, sub_zero, neg_smul, two_smul, sub_eq_add_neg, neg_add, ← Matrix.mul_assoc]

private theorem lie_single_cube_eq_zero
    {K : Type*} [CommRing K] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : K) (g : sl (Fin n) K) :
    ⁅single i j hij c, ⁅single i j hij c, ⁅single i j hij c, g⁆⁆⁆ = 0 := by
  apply Subtype.ext
  have he2 := single_mul_single_eq_zero_self hij c
  have he1 : (single i j hij c).val * ((single i j hij c).val * g.val *
      (single i j hij c).val) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he2, Matrix.zero_mul, Matrix.zero_mul]
  have he3 : ((single i j hij c).val * g.val * (single i j hij c).val) *
      (single i j hij c).val = 0 := by
    rw [Matrix.mul_assoc ((single i j hij c).val * g.val), he2, Matrix.mul_zero]
  rw [ZeroMemClass.coe_zero, sl_bracket, lie_single_lie_single_val hij c g,
    neg_smul, two_smul, sub_eq_add_neg, neg_add]
  simp only [mul_add, add_mul, mul_neg, neg_mul, he1, he3, neg_zero, add_zero]

private theorem negRightMul_inl_single_iterate_three_fst
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K)
    (y : RightLeibnizSemidirect (sl (Fin n) K) V) :
    ((-RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (inl K (single i j hij c)))^[3] y).fst = 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    negRightMul_inl_single_apply]
  exact lie_single_cube_eq_zero hij c y.fst

/-- Right multiplication by `inl K (single i j hij c)` (negated) is locally nilpotent on
`RightLeibnizSemidirect (sl (Fin n) K) V` over an algebraically closed characteristic-zero
field. -/
theorem isLocallyNilpotent_negRightMulDeriv_inl_single
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K)
    (x : RightLeibnizSemidirect (sl (Fin n) K) V) :
    ∃ m : ℕ, (-RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (inl K (single i j hij c)))^[m] x = 0 := by
  let D := -RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
    (inl K (single i j hij c))
  let f := LieModule.toEnd K (sl (Fin n) K) V (single i j hij c)
  let h := LieModule.toEnd K (sl (Fin n) K) V (singleSubSingle i j (1 : K))
  have hcom : h ∘ₗ f - f ∘ₗ h = (2 : K) • f := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply, h, f]
    rw [leibniz_lie, lie_single_of_mem_diagonalCartan (singleSubSingle_mem_diagonalCartan i j 1)
      hij c]
    simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, hij, hij.symm,
      and_self, ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add]
    rw [show (1 + 1 : K) = 2 by ring, smul_lie, two_smul]
    abel
  obtain ⟨m₁, hm₁⟩ := isNilpotent_toEnd_of_lie_eq_smul f h two_ne_zero hcom
  let m := max 3 m₁
  refine ⟨m, ?_⟩
  have hfst : (D^[m] x).fst = 0 := by
    have hsplit : m = (m - 3) + 3 := by omega
    rw [hsplit, Function.iterate_add_apply]
    have h3 : D^[3] x = inr K (D^[3] x).snd :=
      RightLeibnizSemidirect.ext
        (by rw [negRightMul_inl_single_iterate_three_fst hij c x, inr_fst]) (by rw [inr_snd])
    rw [h3]
    clear hsplit h3
    induction (m - 3) with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [D]
      rw [negRightMul_inl_single_apply, ih, lie_zero]
  have hsnd : (D^[m] x).snd = 0 := by
    rw [negRightMul_inl_single_iterate_snd hij c m x]
    have hpow : f ^ m = 0 := by
      rw [show m = (m - m₁) + m₁ by omega, pow_add, hm₁, mul_zero]
    rw [hpow, LinearMap.zero_apply]
  exact RightLeibnizSemidirect.ext hfst hsnd

/-- Global automorphism of `RightLeibnizSemidirect (sl (Fin n) K) V` lifting conjugation by the
transvection `transvection hij c`. -/
noncomputable def liftTransvectionSemidirect
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K) :
    RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V) :=
  rightLeibnizExpDeriv
    (-RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (inl K (single i j hij c)))
    (isLocallyNilpotent_negRightMulDeriv_inl_single hij c)

/-- Definitional unfolding of `liftTransvectionSemidirect`. -/
theorem liftTransvectionSemidirect_def
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K) :
    liftTransvectionSemidirect (V := V) hij c =
      rightLeibnizExpDeriv
        (-RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
          (inl K (single i j hij c)))
        (isLocallyNilpotent_negRightMulDeriv_inl_single hij c) := by
  rw [liftTransvectionSemidirect]

/-- `liftTransvectionSemidirect hij c` preserves `range (inr K)` (`fst = 0`). -/
theorem liftTransvectionSemidirect_inr_fst
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K) (v : V) :
    (liftTransvectionSemidirect (V := V) hij c (inr K v)).fst = 0 := by
  let D := -RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
    (inl K (single i j hij c))
  have hiter : ∀ k : ℕ, (D^[k] (inr K v)).fst = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [D]
      rw [negRightMul_inl_single_apply, ih, lie_zero]
  obtain ⟨m, hm⟩ := isLocallyNilpotent_negRightMulDeriv_inl_single (V := V) hij c (inr K v)
  rw [liftTransvectionSemidirect, rightLeibnizExpDeriv_apply_eq_sum _ _ hm]
  clear hm
  induction Finset.range m using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_fst, smul_fst, hiter a, smul_zero, zero_add, ih]

/-- On the `sl (Fin n) K` factor, `liftTransvectionSemidirect hij c` acts by conjugation with
`transvection hij c`. -/
theorem liftTransvectionSemidirect_fst_val
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) (c : K) (x : sl (Fin n) K) :
    ((liftTransvectionSemidirect (V := V) hij c (inl K x)).fst).val =
      (Matrix.SpecialLinearGroup.transvection hij c).val * x.val *
        ((Matrix.SpecialLinearGroup.transvection hij c)⁻¹).val := by
  let D := -RightLeibnizAlgebra.rightMulDeriv K (RightLeibnizSemidirect (sl (Fin n) K) V)
    (inl K (single i j hij c))
  have hD3 : D^[3] (inl K x) = 0 := by
    refine RightLeibnizSemidirect.ext ?_ ?_
    · exact negRightMul_inl_single_iterate_three_fst hij c (inl K x)
    · rw [negRightMul_inl_single_iterate_snd hij c 3 (inl K x), inl_snd, map_zero, zero_snd]
  rw [liftTransvectionSemidirect, rightLeibnizExpDeriv_apply_eq_sum _ _ hD3]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply,
    Nat.factorial_one, Function.iterate_one, Nat.factorial_two, Nat.cast_ofNat]
  rw [Function.iterate_succ_apply', Function.iterate_one]
  dsimp only [D]
  simp only [add_fst, smul_fst, negRightMul_inl_single_apply, inl_fst]
  rw [Matrix.SpecialLinearGroup.transvection_inv, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  conv_lhs =>
    simp only [AddMemClass.coe_add, SetLike.val_smul]
    rw [lie_single_lie_single_val hij c x, sl_bracket]
  rw [val_single]
  have hneg : Matrix.single i j (-c) = -Matrix.single i j c := by rw [Matrix.single_neg]
  rw [hneg]
  simp only [mul_add, add_mul, one_mul, mul_one, mul_neg]
  have hhalf : ((2 : K)⁻¹) • (-(2 : K) • (Matrix.single i j c * x.val * Matrix.single i j c)) =
      -(Matrix.single i j c * x.val * Matrix.single i j c) := by
    rw [smul_smul, mul_neg, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), neg_one_smul]
  rw [hhalf]
  abel

/-- Every `diag2n hij a ha` in `SpecialLinearGroup ι K` factors as a product of 6 transvections. -/
theorem diag2n_eq_prod_transvection
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (a : K) (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij a *
        Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij a *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
  have hw : ∀ (x : K) (hx : x ≠ 0),
      ((Matrix.SpecialLinearGroup.transvection hij x *
          Matrix.SpecialLinearGroup.transvection hij.symm (-x⁻¹) *
          Matrix.SpecialLinearGroup.transvection hij x :
        Matrix.SpecialLinearGroup ι K) : Matrix ι ι K) =
        (1 : Matrix ι ι K) - Matrix.single i i 1 - Matrix.single j j 1 +
          Matrix.single i j x + Matrix.single j i (-x⁻¹) := by
    intro x hx
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      add_mul, mul_add, one_mul, mul_one]
    simp only [Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
    have h1 : x * (-x⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hx]
    have h2 : (-x⁻¹) * x = -1 := by rw [neg_mul, inv_mul_cancel₀ hx]
    have h3 : (-1 : K) * x = -x := by ring
    rw [h1, h2, h3]
    simp only [← Matrix.single_neg]
    abel
  apply Subtype.ext
  have hprod :
      ((Matrix.SpecialLinearGroup.transvection hij a *
          Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
          Matrix.SpecialLinearGroup.transvection hij a *
          Matrix.SpecialLinearGroup.transvection hij (-1) *
          Matrix.SpecialLinearGroup.transvection hij.symm 1 *
          Matrix.SpecialLinearGroup.transvection hij (-1) :
        Matrix.SpecialLinearGroup ι K) : Matrix ι ι K) =
        ((Matrix.SpecialLinearGroup.transvection hij a *
            Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
            Matrix.SpecialLinearGroup.transvection hij a :
          Matrix.SpecialLinearGroup ι K) : Matrix ι ι K) *
          ((Matrix.SpecialLinearGroup.transvection hij (-1) *
            Matrix.SpecialLinearGroup.transvection hij.symm (-(-1 : K)⁻¹) *
            Matrix.SpecialLinearGroup.transvection hij (-1) :
          Matrix.SpecialLinearGroup ι K) : Matrix ι ι K) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, inv_neg, inv_one, neg_neg, Matrix.mul_assoc]
  rw [hprod, hw a ha, hw (-1) (neg_ne_zero.mpr one_ne_zero)]
  simp only [inv_neg, inv_one, neg_neg]
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
  simp only [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  have ha2 : (-a⁻¹) * (-1 : K) = a⁻¹ := by ring
  simp only [mul_one, one_mul, ha2, add_zero, sub_zero]
  ext r c
  rw [Matrix.SpecialLinearGroup.diag2n_coe]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.single_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hri : r = i
    · subst hri; simp [hij.symm]
    · by_cases hrj : r = j
      · rw [hrj] at *
        simp [hij, hij.symm]
      · simp [hri, Ne.symm hri, hrj, Ne.symm hrj]
  · simp only [hrc, ↓reduceIte]
    have h1 : ¬(i = r ∧ i = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
    have h2 : ¬(j = r ∧ j = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
    simp [h1, h2]

/-- Every `M : SpecialLinearGroup (Fin n) K` (`2 ≤ n`) lifts to an automorphism of
`RightLeibnizSemidirect (sl (Fin n) K) V` acting by `M`-conjugation on `sl (Fin n) K`. -/
theorem liftSLSemidirect_exists
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (M : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
      (∀ v : V, (Ψ (inr K v)).fst = 0) ∧
      ∀ x : sl (Fin n) K,
        ((Ψ (inl K x)).fst).val = M.val * x.val * (M⁻¹).val := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let P (A : Matrix.SpecialLinearGroup (Fin n) K) : Prop :=
    ∃ Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
      (∀ v : V, (Ψ (inr K v)).fst = 0) ∧
      ∀ x : sl (Fin n) K,
        ((Ψ (inl K x)).fst).val = A.val * x.val * (A⁻¹).val
  have hmul : ∀ A B, P A → P B → P (A * B) := by
    rintro A B ⟨ΨA, hA_inr, hA_inl⟩ ⟨ΨB, hB_inr, hB_inl⟩
    refine ⟨ΨB.trans ΨA, fun v ↦ ?_, fun x ↦ ?_⟩
    · have hBv : ΨB (inr K v) = inr K (ΨB (inr K v)).snd :=
        RightLeibnizSemidirect.ext (by rw [hB_inr v, inr_fst]) (by rw [inr_snd])
      rw [RightLeibnizEquiv.trans_apply, hBv, hA_inr]
    · have hBx : ΨB (inl K x) = inl K (ΨB (inl K x)).fst + inr K (ΨB (inl K x)).snd :=
        (inl_fst_add_inr_snd K (ΨB (inl K x))).symm
      rw [RightLeibnizEquiv.trans_apply, hBx, map_add, add_fst, hA_inr, add_zero,
        hA_inl, hB_inl, Matrix.SpecialLinearGroup.coe_mul, mul_inv_rev,
        Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_assoc]
  have htransvec : ∀ (i j : Fin n) (hij : i ≠ j) (a : K),
      P (Matrix.SpecialLinearGroup.transvection hij a) := fun i j hij a ↦
    ⟨liftTransvectionSemidirect hij a, liftTransvectionSemidirect_inr_fst hij a,
      liftTransvectionSemidirect_fst_val hij a⟩
  have hdiag : ∀ (i j : Fin n) (hij : i ≠ j) {c : K} (hc : c ≠ 0),
      P (Matrix.SpecialLinearGroup.diag2n hij c hc) := by
    intro i j hij c hc
    rw [diag2n_eq_prod_transvection hij c hc]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _
      (htransvec i j hij c) (htransvec j i hij.symm (-c⁻¹))) (htransvec i j hij c))
      (htransvec i j hij (-1))) (htransvec j i hij.symm 1)) (htransvec i j hij (-1))
  exact Matrix.SpecialLinearGroup.diagonal_transvection_induction' P M hdiag htransvec hmul

/-- Chosen global automorphism of `RightLeibnizSemidirect (sl (Fin n) K) V` lifting conjugation
by `M : SpecialLinearGroup (Fin n) K` (`2 ≤ n`). -/
noncomputable def liftSLSemidirect
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (M : Matrix.SpecialLinearGroup (Fin n) K) :
    RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V) :=
  (liftSLSemidirect_exists hn M).choose

/-- `liftSLSemidirect hn M` maps `inr K v` into `fst = 0`. -/
theorem liftSLSemidirect_inr_fst
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (M : Matrix.SpecialLinearGroup (Fin n) K) (v : V) :
    (liftSLSemidirect (V := V) hn M (inr K v)).fst = 0 :=
  (liftSLSemidirect_exists (V := V) hn M).choose_spec.1 v

/-- On `sl (Fin n) K`, `liftSLSemidirect hn M` acts by conjugation with `M`. -/
theorem liftSLSemidirect_fst_val
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (M : Matrix.SpecialLinearGroup (Fin n) K) (x : sl (Fin n) K) :
    ((liftSLSemidirect (V := V) hn M (inl K x)).fst).val = M.val * x.val * (M⁻¹).val :=
  (liftSLSemidirect_exists (V := V) hn M).choose_spec.2 x

private theorem sl_subsingleton_of_le_one {K : Type*} [Field K] {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (sl (Fin n) K) := by
  refine ⟨fun x y ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  have htr : ∀ z : sl (Fin n) K, z.val i j = 0 := by
    intro z
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact Fin.elim0 i
    · have hi0 : i = 0 := Subsingleton.elim i 0
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hi0; subst hj0
      have h0 : Matrix.trace z.val = 0 := mem_sl_iff.mp z.2
      simpa [Matrix.trace] using h0
  rw [htr x, htr y]

private theorem exists_sl_conj_eq_gl_conj
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n)
    (a : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ M : Matrix.SpecialLinearGroup (Fin n) K,
      ∀ x : sl (Fin n) K, M.val * x.val * (M⁻¹).val = a.val * x.val * (a⁻¹).val := by
  obtain ⟨lam, hlam⟩ :=
    IsAlgClosed.exists_pow_nat_eq (a.val.det)⁻¹ (by omega : 0 < n)
  have hdet_ne : a.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero a
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hlam
    exact inv_ne_zero hdet_ne hlam.symm
  have hM_det : Matrix.det (lam • a.val) = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hlam, inv_mul_cancel₀ hdet_ne]
  let M : Matrix.SpecialLinearGroup (Fin n) K := ⟨lam • a.val, hM_det⟩
  have hMinv : (M⁻¹).val = lam⁻¹ • (a⁻¹).val := by
    have hmul1 : M.val * (lam⁻¹ • (a⁻¹).val) = 1 := by
      change (lam • a.val) * (lam⁻¹ • (a⁻¹).val) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
      exact a.val_inv
    have hmul2 : (M⁻¹).val * M.val = 1 := by
      change ((M⁻¹ * M : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc
      (M⁻¹).val = (M⁻¹).val * 1 := (Matrix.mul_one _).symm
      _ = (M⁻¹).val * (M.val * (lam⁻¹ • (a⁻¹).val)) := by rw [hmul1]
      _ = ((M⁻¹).val * M.val) * (lam⁻¹ • (a⁻¹).val) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (lam⁻¹ • (a⁻¹).val) := by rw [hmul2]
      _ = lam⁻¹ • (a⁻¹).val := Matrix.one_mul _
  refine ⟨M, fun x ↦ ?_⟩
  rw [hMinv]
  change (lam • a.val) * x.val * (lam⁻¹ • (a⁻¹).val) = a.val * x.val * (a⁻¹).val
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam_ne,
    one_smul]

/-- Global automorphism of `RightLeibnizSemidirect (sl (Fin n) K) V` lifting conjugation by
`a : Matrix.GeneralLinearGroup (Fin n) K`. -/
noncomputable def liftGLSemidirect
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (a : Matrix.GeneralLinearGroup (Fin n) K) :
    RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V) :=
  if hn : 2 ≤ n then
    liftSLSemidirect hn (exists_sl_conj_eq_gl_conj hn a).choose
  else
    RightLeibnizEquiv.refl

/-- `liftGLSemidirect a` maps `inr K v` into `fst = 0`. -/
theorem liftGLSemidirect_inr_fst
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (a : Matrix.GeneralLinearGroup (Fin n) K) (v : V) :
    (liftGLSemidirect (V := V) a (inr K v)).fst = 0 := by
  dsimp only [liftGLSemidirect]
  split_ifs with hn
  · exact liftSLSemidirect_inr_fst hn _ v
  · simp

/-- On `sl (Fin n) K`, `liftGLSemidirect a` acts by conjugation with `a`. -/
theorem liftGLSemidirect_fst_val
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (a : Matrix.GeneralLinearGroup (Fin n) K) (x : sl (Fin n) K) :
    ((liftGLSemidirect (V := V) a (inl K x)).fst).val = a.val * x.val * (a⁻¹).val := by
  dsimp only [liftGLSemidirect]
  split_ifs with hn
  · rw [liftSLSemidirect_fst_val]
    exact (exists_sl_conj_eq_gl_conj hn a).choose_spec x
  · have hle : n ≤ 1 := by omega
    have : Subsingleton (sl (Fin n) K) := sl_subsingleton_of_le_one hle
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp

/-- When `leibnizKernel` equals `range inr`, `blockS hker (liftGLSemidirect a)` is matrix
conjugation by `a` on `sl (Fin n) K`. -/
theorem liftGLSemidirect_blockS
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (a : Matrix.GeneralLinearGroup (Fin n) K) (x : sl (Fin n) K) :
    (blockS hker (liftGLSemidirect (V := V) a) x).val = a.val * x.val * (a⁻¹).val := by
  rw [blockS_apply]
  exact liftGLSemidirect_fst_val a x

end NilpotencyAndLifts

end TaylorExponentialAndLift

end Papers.arxiv_1803_03142

module

public import Papers.arxiv_1804_08103.Convolutions

/-!
# Arithmetic Systems of Idempotents and Orthogonal Idempotents

This module formalizes arithmetic systems of idempotents and orthogonal idempotents in a
(generally non-commutative) unital algebra or semiring from `arXiv:1804.08103v1` (Section 2.2 and
Section 3, Definition 3.1): `IsArithmeticIdempotentSystem`, `IsOrthogonalIdempotentSystem`, the
Chinese Remainder Theorem multiplication formula (Theorem 2.5), same-shift lcm multiplication
and pairwise commutativity, `idempotentArithFun`, `weightedIdempotent`, lcm/unitary/Dirichlet
convolution identities (eqs. (2.9)–(2.11)), and `modEqIndicator`.

## Main declarations

- `ArithmeticFunction.IsArithmeticIdempotentSystem`,
  `ArithmeticFunction.IsOrthogonalIdempotentSystem`.
- `ArithmeticFunction.IsArithmeticIdempotentSystem`: `mul_apply_eq_ite`, `mul_same_left`,
  `commute_same_left`, `mul_of_coprime`, `mul_of_dvd`, `weightedIdempotent_lcmMul`,
  `weightedIdempotent_unitaryMul`, `zeta_mul_weightedIdempotent_lcmMul_apply`,
  `idempotentArithFun_lcmMul_self_apply`, `idempotentArithFun_unitaryMul_self_apply`.
- `ArithmeticFunction.idempotentArithFun`, `ArithmeticFunction.weightedIdempotent`,
  `ArithmeticFunction.modEqIndicator`,
  `ArithmeticFunction.isOrthogonalIdempotentSystem_modEqIndicator`.

## Source correspondence

- `arXiv:1804.08103v1`, Section 2.2, Definition 2.2: `IsArithmeticIdempotentSystem`,
  `isArithmeticIdempotentSystem_iff`, `IsArithmeticIdempotentSystem.of_lt`,
  `isArithmeticIdempotentSystem_iff_lt`, `IsArithmeticIdempotentSystem.of_Icc`,
  `isArithmeticIdempotentSystem_iff_Icc`, `IsArithmeticIdempotentSystem.isIdempotentElem`,
  `IsArithmeticIdempotentSystem.mod_eq`, `IsArithmeticIdempotentSystem.congr_modEq`,
  `IsArithmeticIdempotentSystem.sum_range_progression`,
  `IsArithmeticIdempotentSystem.sum_Icc_of_dvd`, `IsArithmeticIdempotentSystem.sum_range_of_dvd`,
  `eq_zero_of_unrestricted_kronecker_mul`.
- `arXiv:1804.08103v1`, Section 2.2, Theorem 2.5 & Corollary 2.7:
  `IsArithmeticIdempotentSystem.mul_same_left`, `IsArithmeticIdempotentSystem.commute_same_left`,
  `IsArithmeticIdempotentSystem.mul_apply_of_modEq`,
  `IsArithmeticIdempotentSystem.mul_apply_of_not_dvd`,
  `IsArithmeticIdempotentSystem.mul_apply_eq_ite`, `IsArithmeticIdempotentSystem.mul_of_coprime`,
  `idempotentArithFun`, `IsArithmeticIdempotentSystem.isWeaklyMultiplicative_idempotentArithFun`,
  `IsOrthogonalIdempotentSystem.isMultiplicative_idempotentArithFun`,
  `IsArithmeticIdempotentSystem.mul_of_dvd`, `IsArithmeticIdempotentSystem.mul_of_dvd_right`.
- `arXiv:1804.08103v1`, Section 2.2, Proposition 2.8 (eqs. (2.9)–(2.11)):
  `weightedIdempotent`, `weightedIdempotent_lcmMul`, `weightedIdempotent_unitaryMul`,
  `zeta_mul_weightedIdempotent_lcmMul_apply`, `weightedIdempotent_lcmPow`,
  `lcmPow_idempotentArithFun`, `lcmPow_idempotentArithFun_apply`, `idempotentArithFun_lcmMul_self`,
  `idempotentArithFun_lcmMul_self_apply`, `idempotentArithFun_unitaryMul_self_apply`,
  `isWeaklyMultiplicative_weightedIdempotent`, `isMultiplicative_weightedIdempotent`.
- `arXiv:1804.08103v1`, Section 3, Definition 3.1: `IsOrthogonalIdempotentSystem`,
  `isOrthogonalIdempotentSystem_iff`, `sum_Icc_eq_one`, `sum_shift_range_eq_one`,
  `sum_shift_Icc_eq_one`, `apply_one`, `modEqIndicator`,
  `isOrthogonalIdempotentSystem_modEqIndicator`.

## Formalization Notes

- **Section 2.2 (`arXiv:1804.08103v1`, Definition 2.2)**: Writes $P_i(n) P_j(n) = \delta_{ij}
  P_i(n)$ for all $i, j \ge 1$ rather than modulo $n$; combined with $P_{j+n}(n) = P_j(n)$, literal
  equality forces $P_j(n) = 0$ (`eq_zero_of_unrestricted_kronecker_mul`).
-/
public section
open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.omega
  ArithmeticFunction.Unitary
namespace Papers.arxiv_1804_08103
open scoped Papers.arxiv_1804_08103.ArithmeticFunction.Lcm
namespace ArithmeticFunction
open _root_.ArithmeticFunction
/-! ### Arithmetic systems of idempotents and orthogonal idempotents -/
private theorem add_mul_period_aux {α : Type*} {P : ℕ → ℕ → α} {n : ℕ}
    (hper : ∀ j : ℕ, P (j + n) n = P j n) (j k : ℕ) : P (j + k * n) n = P j n := by
  induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
private theorem mod_eq_of_add_period {α : Type*} {P : ℕ → ℕ → α} {n : ℕ}
    (hper : ∀ j : ℕ, P (j + n) n = P j n) (j : ℕ) : P (j % n) n = P j n := by
  conv_rhs => rw [← Nat.mod_add_div' j n]
  exact (add_mul_period_aux hper (j % n) (j / n)).symm
private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    {r : ℕ} (hr : 0 < r) (hper : g r = g 0) :
    ∑ k ∈ Finset.Icc 1 r, g k = ∑ k ∈ Finset.range r, g k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hmap : (Finset.range (m + 1)).map ⟨(· + 1), add_left_injective 1⟩ =
      Finset.Icc 1 (m + 1) := by
    ext k; simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
    exact ⟨by rintro ⟨a, ha, rfl⟩; omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
  have hsum : (∑ x ∈ Finset.range (m + 1), g (x + 1)) = ∑ k ∈ Finset.range (m + 1), g k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hper]
  rw [← hmap]; exact (Finset.sum_map _ _ _).trans hsum

section IdempotentDefs
variable {A : Type*} [Semiring A]
/-- An arithmetic system of idempotents `{P j n}` (`j ≥ 0`, `n ≥ 1`) in a semiring `A`: elements at
each `n > 0` are `n`-periodic, orthogonal mod `n`, and refine along progressions. -/
structure IsArithmeticIdempotentSystem (P : ℕ → ℕ → A) : Prop where
  /-- Orthogonality and idempotence at level `n > 0` across residue classes modulo `n`. -/
  mul_eq_ite : ∀ ⦃n : ℕ⦄, 0 < n → ∀ i j : ℕ, P i n * P j n = if i ≡ j [MOD n] then P i n else 0
  /-- Periodicity `P (j + n) n = P j n` in the shift index for every `n > 0`. -/
  add_period : ∀ ⦃n : ℕ⦄, 0 < n → ∀ j : ℕ, P (j + n) n = P j n
  /-- Arithmetic-progression refinement `P j n = ∑ k ∈ Icc 1 r, P (j + k * n) (n * r)`. -/
  sum_progression : ∀ ⦃n r : ℕ⦄, 0 < n → 0 < r → ∀ j : ℕ,
    P j n = ∑ k ∈ Finset.Icc 1 r, P (j + k * n) (n * r)
/-- Explicit conjunction characterization of `IsArithmeticIdempotentSystem`. -/
@[grind =] theorem isArithmeticIdempotentSystem_iff {P : ℕ → ℕ → A} :
    IsArithmeticIdempotentSystem P ↔
      (∀ ⦃n : ℕ⦄, 0 < n → ∀ i j : ℕ, P i n * P j n = if i ≡ j [MOD n] then P i n else 0) ∧
      (∀ ⦃n : ℕ⦄, 0 < n → ∀ j : ℕ, P (j + n) n = P j n) ∧
      ∀ ⦃n r : ℕ⦄, 0 < n → 0 < r → ∀ j : ℕ, P j n = ∑ k ∈ Finset.Icc 1 r, P (j + k * n) (n * r) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Construct `IsArithmeticIdempotentSystem P` from orthogonality on `[0, n)` and periodicity. -/
theorem IsArithmeticIdempotentSystem.of_lt {P : ℕ → ℕ → A}
    (hmul : ∀ ⦃n : ℕ⦄, 0 < n → ∀ i < n, ∀ j < n, P i n * P j n = if i = j then P i n else 0)
    (hper : ∀ ⦃n : ℕ⦄, 0 < n → ∀ j : ℕ, P (j + n) n = P j n)
    (hsum : ∀ ⦃n r : ℕ⦄, 0 < n → 0 < r → ∀ j : ℕ,
      P j n = ∑ k ∈ Finset.Icc 1 r, P (j + k * n) (n * r)) : IsArithmeticIdempotentSystem P where
  mul_eq_ite n hn i j := by
    rw [← mod_eq_of_add_period (hper hn) i, ← mod_eq_of_add_period (hper hn) j,
      hmul hn (i % n) (Nat.mod_lt i hn) (j % n) (Nat.mod_lt j hn)]; rfl
  add_period := hper
  sum_progression := hsum
/-- Characterization of `IsArithmeticIdempotentSystem` via orthogonality on `i, j < n`. -/
theorem isArithmeticIdempotentSystem_iff_lt {P : ℕ → ℕ → A} :
    IsArithmeticIdempotentSystem P ↔
      (∀ ⦃n : ℕ⦄, 0 < n → ∀ i < n, ∀ j < n, P i n * P j n = if i = j then P i n else 0) ∧
      (∀ ⦃n : ℕ⦄, 0 < n → ∀ j : ℕ, P (j + n) n = P j n) ∧
      ∀ ⦃n r : ℕ⦄, 0 < n → 0 < r → ∀ j : ℕ, P j n = ∑ k ∈ Finset.Icc 1 r, P (j + k * n) (n * r) :=
  ⟨fun hP ↦ ⟨fun n hn i hi j hj ↦ by
      rw [hP.mul_eq_ite hn i j]; simp [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj],
    hP.add_period, hP.sum_progression⟩, fun ⟨hmul, hper, hsum⟩ ↦ .of_lt hmul hper hsum⟩
/-- Construct `IsArithmeticIdempotentSystem P` from orthogonality on `Icc 1 n` and periodicity. -/
theorem IsArithmeticIdempotentSystem.of_Icc {P : ℕ → ℕ → A}
    (hmul : ∀ ⦃n : ℕ⦄, 0 < n → ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      P i n * P j n = if i = j then P i n else 0)
    (hper : ∀ ⦃n : ℕ⦄, 0 < n → ∀ j : ℕ, P (j + n) n = P j n)
    (hsum : ∀ ⦃n r : ℕ⦄, 0 < n → 0 < r → ∀ j : ℕ,
      P j n = ∑ k ∈ Finset.Icc 1 r, P (j + k * n) (n * r)) : IsArithmeticIdempotentSystem P := by
  refine .of_lt (fun n hn i hi j hj ↦ ?_) hper hsum
  let i' : ℕ := if i = 0 then n else i; let j' : ℕ := if j = 0 then n else j
  have hi'_mem : i' ∈ Finset.Icc 1 n := by simp only [i', Finset.mem_Icc]; split_ifs <;> omega
  have hj'_mem : j' ∈ Finset.Icc 1 n := by simp only [j', Finset.mem_Icc]; split_ifs <;> omega
  have hi'_eq : P i' n = P i n := by
    rcases eq_or_ne i 0 with rfl | hi0; · simpa [i'] using hper hn 0
    simp [i', hi0]
  have hj'_eq : P j' n = P j n := by
    rcases eq_or_ne j 0 with rfl | hj0; · simpa [j'] using hper hn 0
    simp [j', hj0]
  have hij_iff : i' = j' ↔ i = j := by simp only [i', j']; split_ifs <;> omega
  rw [← hi'_eq, ← hj'_eq, hmul hn i' hi'_mem j' hj'_mem, hi'_eq]; simp only [hij_iff]
/-- Characterization of `IsArithmeticIdempotentSystem` via orthogonality on `Icc 1 n`. -/
theorem isArithmeticIdempotentSystem_iff_Icc {P : ℕ → ℕ → A} :
    IsArithmeticIdempotentSystem P ↔
      (∀ ⦃n : ℕ⦄, 0 < n → ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
        P i n * P j n = if i = j then P i n else 0) ∧
      (∀ ⦃n : ℕ⦄, 0 < n → ∀ j : ℕ, P (j + n) n = P j n) ∧
      ∀ ⦃n r : ℕ⦄, 0 < n → 0 < r → ∀ j : ℕ, P j n = ∑ k ∈ Finset.Icc 1 r, P (j + k * n) (n * r) :=
  ⟨fun hP ↦ ⟨fun n hn i hi j hj ↦ by
      rw [hP.mul_eq_ite hn i j]; rw [Finset.mem_Icc] at hi hj
      have hmod : i ≡ j [MOD n] ↔ i = j := by
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Nat.ModEq.refl i⟩
        rcases eq_or_lt_of_le hi.2 with rfl | hil <;> rcases eq_or_lt_of_le hj.2 with rfl | hjl
        · rfl
        · simp [Nat.ModEq, Nat.mod_eq_of_lt hjl] at h; omega
        · simp [Nat.ModEq, Nat.mod_eq_of_lt hil] at h; omega
        · simpa [Nat.ModEq, Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] using h
      simp [hmod],
    hP.add_period, hP.sum_progression⟩, fun ⟨hmul, hper, hsum⟩ ↦ .of_Icc hmul hper hsum⟩
/-- Literal Kronecker-delta orthogonality for all `i, j ≥ 1` with `n`-periodicity (`n > 0`) forces
`P j n = 0` for all `j ≥ 1`. -/
theorem eq_zero_of_unrestricted_kronecker_mul (P : ℕ → ℕ → A) {n : ℕ} (hn : 0 < n)
    (hmul : ∀ i ≥ 1, ∀ j ≥ 1, P i n * P j n = if i = j then P i n else 0)
    (hper : ∀ j ≥ 1, P (j + n) n = P j n) {j : ℕ} (hj : 1 ≤ j) : P j n = 0 := by
  have h1 : P j n * P j n = P j n := by simpa using hmul j hj j hj
  have h2 : P j n * P (j + n) n = 0 := by simpa [hn.ne'] using hmul j hj (j + n) (by omega)
  exact h1.symm.trans ((congrArg (P j n * ·) (hper j hj).symm).trans h2)

namespace IsArithmeticIdempotentSystem
variable {P : ℕ → ℕ → A}
/-- Every element `P j n` (`n > 0`) of an arithmetic system of idempotents is idempotent. -/
theorem isIdempotentElem (hP : IsArithmeticIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    IsIdempotentElem (P j n) :=
  isIdempotentElem_iff.mpr (by simpa [Nat.ModEq] using hP.mul_eq_ite hn j j)
/-- Self-multiplication `P j n * P j n = P j n` for `n > 0`. -/
theorem mul_self (hP : IsArithmeticIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    P j n * P j n = P j n := (hP.isIdempotentElem hn j).eq
/-- Multi-period shift invariance `P (j + k * n) n = P j n` for `n > 0`. -/
theorem add_mul_period (hP : IsArithmeticIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    P (j + k * n) n = P j n := add_mul_period_aux (hP.add_period hn) j k
/-- Remainder reduction `P (j % n) n = P j n` for `n > 0`. -/
theorem mod_eq (hP : IsArithmeticIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    P (j % n) n = P j n := mod_eq_of_add_period (hP.add_period hn) j
/-- Shift indices congruent modulo `n > 0` yield equal idempotents `P i n = P j n`. -/
theorem congr_modEq (hP : IsArithmeticIdempotentSystem P) {n i j : ℕ} (hn : 0 < n)
    (hij : i ≡ j [MOD n]) : P i n = P j n := by rw [← hP.mod_eq hn i, ← hP.mod_eq hn j, hij]
/-- Zero-based arithmetic-progression refinement `P j n = ∑ k ∈ range r, P (j + k * n) (n * r)`. -/
theorem sum_range_progression (hP : IsArithmeticIdempotentSystem P) {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (j : ℕ) : P j n = ∑ k ∈ Finset.range r, P (j + k * n) (n * r) :=
  (hP.sum_progression hn hr j).trans <| sum_Icc_one_eq_sum_range _ hr <| by
    simpa [mul_comm r n] using hP.add_period (Nat.mul_pos hn hr) j
/-- Divisibility form of progression refinement over `Icc 1 (m / n)` when `n ∣ m`. -/
theorem sum_Icc_of_dvd (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hdvd : n ∣ m) (j : ℕ) :
    P j n = ∑ k ∈ Finset.Icc 1 (m / n), P (j + k * n) m := by
  have h := hP.sum_progression hn (Nat.div_pos (Nat.le_of_dvd hm hdvd) hn) j
  rwa [Nat.mul_div_cancel' hdvd] at h
/-- Divisibility form of progression refinement over `range (m / n)` when `n ∣ m`. -/
theorem sum_range_of_dvd (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hdvd : n ∣ m) (j : ℕ) :
    P j n = ∑ k ∈ Finset.range (m / n), P (j + k * n) m := by
  have h := hP.sum_range_progression hn (Nat.div_pos (Nat.le_of_dvd hm hdvd) hn) j
  rwa [Nat.mul_div_cancel' hdvd] at h
end IsArithmeticIdempotentSystem

/-- An arithmetic system of orthogonal idempotents `{P j n}` (`j ≥ 0`, `n ≥ 1`) in a semiring `A`:
an arithmetic system of idempotents satisfying `∑ j ∈ range n, P j n = 1` for every `n > 0`. -/
structure IsOrthogonalIdempotentSystem (P : ℕ → ℕ → A) : Prop
    extends IsArithmeticIdempotentSystem P where
  /-- Resolution of the identity `∑ j ∈ range n, P j n = 1` for every `n > 0`. -/
  sum_range_eq_one : ∀ ⦃n : ℕ⦄, 0 < n → ∑ j ∈ Finset.range n, P j n = 1
/-- Explicit conjunction characterization of `IsOrthogonalIdempotentSystem`. -/
@[grind =] theorem isOrthogonalIdempotentSystem_iff {P : ℕ → ℕ → A} :
    IsOrthogonalIdempotentSystem P ↔
      IsArithmeticIdempotentSystem P ∧ ∀ ⦃n : ℕ⦄, 0 < n → ∑ j ∈ Finset.range n, P j n = 1 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsOrthogonalIdempotentSystem
variable {P : ℕ → ℕ → A}
/-- One-based resolution of the identity `∑ j ∈ Icc 1 n, P j n = 1` for `n > 0`. -/
theorem sum_Icc_eq_one (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.Icc 1 n, P j n = 1 :=
  (sum_Icc_one_eq_sum_range _ hn (by simpa using hP.add_period hn 0)).trans (hP.sum_range_eq_one hn)
/-- Shifted zero-based resolution of the identity `∑ k ∈ range n, P (j + k) n = 1` for `n > 0`. -/
theorem sum_shift_range_eq_one (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (j : ℕ) : ∑ k ∈ Finset.range n, P (j + k) n = 1 := by
  induction j with
  | zero => simpa using hP.sum_range_eq_one hn
  | succ j ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hrew : (∑ k ∈ Finset.range (m + 1), P (j + 1 + k) (m + 1)) =
        ∑ k ∈ Finset.range (m + 1), P (j + (k + 1)) (m + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc, add_comm 1 k]
    rw [hrew, Finset.sum_range_succ, ← ih, Finset.sum_range_succ', hP.add_period hn j, add_zero]
/-- Shifted one-based resolution of the identity `∑ k ∈ Icc 1 n, P (k + j) n = 1` for `n > 0`. -/
theorem sum_shift_Icc_eq_one (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (j : ℕ) : ∑ k ∈ Finset.Icc 1 n, P (k + j) n = 1 := by
  rw [show (∑ k ∈ Finset.Icc 1 n, P (k + j) n) = ∑ k ∈ Finset.Icc 1 n, P (j + k) n from
    Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm],
    sum_Icc_one_eq_sum_range _ hn (by simpa using hP.add_period hn j)]
  exact hP.sum_shift_range_eq_one hn j
/-- At level `1`, every element of an orthogonal idempotent system equals `1`. -/
theorem apply_one (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) : P j 1 = 1 := by
  rw [← hP.mod_eq zero_lt_one j, Nat.mod_one, ← Finset.sum_range_one (fun k ↦ P k 1)]
  exact hP.sum_range_eq_one zero_lt_one
end IsOrthogonalIdempotentSystem
end IdempotentDefs

/-! ### Chinese Remainder Theorem multiplication formula and multiplicativity -/
section CRTMultiplication
namespace IsArithmeticIdempotentSystem
variable {A : Type*} [Semiring A] {P : ℕ → ℕ → A}
/-- Same-shift multiplication law: for `n, m > 0`, `P j n * P j m = P j (n.lcm m)`. -/
theorem mul_same_left (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (j : ℕ) : P j n * P j m = P j (n.lcm m) := by
  set d := n.gcd m; set n' := n / d; set m' := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have hnm : 0 < n * m := Nat.mul_pos hn hm; have hlcm : 0 < n.lcm m := Nat.lcm_pos hn hm
  have hn_eq : n' * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hm_eq : m' * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_eq; omega
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_eq; omega
  have hcop : n'.Coprime m' := Nat.coprime_div_gcd_div_gcd hd
  have hlcm_d : n.lcm m * d = n * m := by rw [mul_comm, Nat.gcd_mul_lcm]
  have hm'_n : m' * n = n.lcm m :=
    Nat.eq_of_mul_eq_mul_right hd (by rw [mul_right_comm, hm_eq, mul_comm m n, hlcm_d])
  rw [hP.sum_range_progression hn hm j, hP.sum_range_progression hm hn j, mul_comm m n,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ p ∈ Finset.range m ×ˢ Finset.range n,
      P (j + p.1 * n) (n * m) * P (j + p.2 * m) (n * m) =
        if p.1 * n = p.2 * m then P (j + p.1 * n) (n * m) else 0 := by
    rintro ⟨s, r⟩ hsr; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsr
    have hsn : s * n < n * m := mul_comm n m ▸ Nat.mul_lt_mul_of_pos_right hsr.1 hn
    have hrm : r * m < n * m := Nat.mul_lt_mul_of_pos_right hsr.2 hm
    have hiff : (j + s * n ≡ j + r * m [MOD n * m]) ↔ s * n = r * m :=
      ⟨fun h ↦ by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hsn, Nat.mod_eq_of_lt hrm] using
          Nat.ModEq.add_left_cancel' j h, fun h ↦ by rw [h]⟩
    rw [hP.mul_eq_ite hnm]; simp only [hiff]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : (Finset.range d).map
      ⟨fun q ↦ (q * m', q * n'), fun q₁ q₂ h ↦
        Nat.mul_right_cancel hm'_pos (congrArg Prod.fst h)⟩ =
      {p ∈ Finset.range m ×ˢ Finset.range n | p.1 * n = p.2 * m} := by
    ext ⟨s, r⟩; simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, hpair⟩; injection hpair with hs_eq hr_eq; subst hs_eq hr_eq
      exact ⟨⟨(Nat.mul_lt_mul_of_pos_right hq hm'_pos).trans_eq (by rw [mul_comm, hm_eq]),
        (Nat.mul_lt_mul_of_pos_right hq hn'_pos).trans_eq (by rw [mul_comm, hn_eq])⟩,
        by rw [← hn_eq, ← hm_eq]; ring⟩
    · rintro ⟨⟨hs, _⟩, heq⟩
      have heq' : s * n' = r * m' := Nat.eq_of_mul_eq_mul_right hd <| by
        simpa only [mul_assoc, hn_eq, hm_eq] using heq
      obtain ⟨q, hsq⟩ := hcop.symm.dvd_of_dvd_mul_right ⟨r, by rw [heq', mul_comm]⟩
      have hs_eq : s = q * m' := by rw [hsq, mul_comm]
      subst hs_eq
      have hqr : q * n' = r := Nat.eq_of_mul_eq_mul_right hm'_pos <| by
        calc q * n' * m' = q * m' * n' := by ring
          _ = r * m' := heq'
      have hqd : q < d := Nat.lt_of_mul_lt_mul_right (a := m') (by rwa [mul_comm d m', hm_eq])
      exact ⟨q, hqd, Prod.ext rfl hqr⟩
  rw [← hbij, Finset.sum_map]
  have hsum_eq : (∑ x ∈ Finset.range d, P (j + (x * m') * n) (n * m)) =
      ∑ x ∈ Finset.range d, P (j + x * n.lcm m) (n.lcm m * d) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc, hm'_n, hlcm_d]
  exact hsum_eq.trans (hP.sum_range_progression hlcm hd j).symm
/-- Pairwise commutativity `Commute (P j n) (P j m)` (`n, m > 0`) in any semiring `A`. -/
theorem commute_same_left (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (j : ℕ) : Commute (P j n) (P j m) := by
  rw [Commute, SemiconjBy, hP.mul_same_left hn hm j, hP.mul_same_left hm hn j, Nat.lcm_comm]
/-- For any `j` solving `j ≡ k [MOD n]` and `j ≡ l [MOD m]` (`n, m > 0`),
`P k n * P l m = P j (n.lcm m)`. -/
theorem mul_apply_of_modEq (hP : IsArithmeticIdempotentSystem P) {n m k l j : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hj1 : j ≡ k [MOD n]) (hj2 : j ≡ l [MOD m]) :
    P k n * P l m = P j (n.lcm m) := by
  rw [← hP.congr_modEq hn hj1, ← hP.congr_modEq hm hj2, hP.mul_same_left hn hm j]
/-- When `(n.gcd m : ℤ)` does not divide `(l : ℤ) - (k : ℤ)`, `P k n * P l m = 0`. -/
theorem mul_apply_of_not_dvd (hP : IsArithmeticIdempotentSystem P) {n m k l : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hndvd : ¬ ((n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ))) :
    P k n * P l m = 0 := by
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  rw [hP.sum_range_progression hn hm k, hP.sum_range_progression hm hn l, mul_comm m n,
    Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  rw [hP.mul_eq_ite hnm, ite_eq_right_iff]; intro hcong; exfalso; apply hndvd
  have hxk : k + s * n ≡ k [MOD n] := by simp [Nat.ModEq]
  have hxl : k + s * n ≡ l [MOD m] :=
    (hcong.of_dvd (dvd_mul_left m n)).trans (by simp [Nat.ModEq])
  exact Int.modEq_iff_dvd.mp <| Int.natCast_modEq_iff.mpr <|
    (hxk.symm.of_dvd (Nat.gcd_dvd_left n m)).trans (hxl.of_dvd (Nat.gcd_dvd_right n m))
/-- Chinese Remainder Theorem multiplication formula for `P k n * P l m` (`n, m > 0`). -/
theorem mul_apply_eq_ite (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (k l : ℕ) :
    P k n * P l m = if (n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ) then
      P (Nat.crtSol k n l m) (n.lcm m) else 0 := by
  split_ifs with hdvd
  · exact hP.mul_apply_of_modEq hn hm (Nat.crtSol_modEq_left hdvd) (Nat.crtSol_modEq_right hdvd)
  · exact hP.mul_apply_of_not_dvd hn hm hdvd
/-- Coprime multiplication law: for `n, m > 0` coprime, `P j n * P j m = P j (n * m)`. -/
theorem mul_of_coprime (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hcop : n.Coprime m) (j : ℕ) :
    P j n * P j m = P j (n * m) := by rw [hP.mul_same_left hn hm j, hcop.lcm_eq_mul]
/-- Left divisibility absorption when `n ∣ m` (`n, m > 0`). -/
theorem mul_of_dvd (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hdvd : n ∣ m) (j k : ℕ) :
    P j n * P k m = if k ≡ j [MOD n] then P k m else 0 := by
  split_ifs with hkj
  · simpa only [Nat.lcm_eq_right hdvd] using hP.mul_apply_of_modEq hn hm hkj (Nat.ModEq.refl k)
  · refine hP.mul_apply_of_not_dvd hn hm fun hdiv ↦ hkj ?_
    rw [Nat.gcd_eq_left hdvd] at hdiv
    exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiv)).symm
/-- Right divisibility absorption when `n ∣ m` (`n, m > 0`). -/
theorem mul_of_dvd_right (hP : IsArithmeticIdempotentSystem P) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hdvd : n ∣ m) (j k : ℕ) :
    P k m * P j n = if k ≡ j [MOD n] then P k m else 0 := by
  split_ifs with hkj
  · simpa only [Nat.lcm_eq_left hdvd] using hP.mul_apply_of_modEq hm hn (Nat.ModEq.refl k) hkj
  · refine hP.mul_apply_of_not_dvd hm hn fun hdiv ↦ hkj ?_
    rw [Nat.gcd_eq_right hdvd] at hdiv
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiv)
end IsArithmeticIdempotentSystem
end CRTMultiplication

/-! ### Bundled idempotent and scalar-weighted arithmetic functions and convolutions -/
section WeightedConvolutions
/-- Arithmetic function `n ↦ P j n` (`0` at `n = 0`) associated to shift `j : ℕ`. -/
def idempotentArithFun {A : Type*} [Zero A] (P : ℕ → ℕ → A) (j : ℕ) : ArithmeticFunction A :=
  ⟨fun n ↦ if n = 0 then 0 else P j n, rfl⟩
theorem idempotentArithFun_def {A : Type*} [Zero A] (P : ℕ → ℕ → A) (j : ℕ) :
    idempotentArithFun P j = ⟨fun n ↦ if n = 0 then 0 else P j n, rfl⟩ := by rfl
@[simp, grind =] theorem idempotentArithFun_apply_of_ne_zero {A : Type*} [Zero A]
    (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ} (hn : n ≠ 0) : idempotentArithFun P j n = P j n :=
  ite_eq_right hn
/-- For `n > 0`, `idempotentArithFun P j n = P j n`. -/
theorem idempotentArithFun_apply_of_pos {A : Type*} [Zero A]
    (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ} (hn : 0 < n) : idempotentArithFun P j n = P j n :=
  ite_eq_right hn.ne'
/-- For an arithmetic system of idempotents `P`, `idempotentArithFun P j` is weakly
multiplicative. -/
theorem IsArithmeticIdempotentSystem.isWeaklyMultiplicative_idempotentArithFun
    {A : Type*} [Semiring A] {P : ℕ → ℕ → A} (hP : IsArithmeticIdempotentSystem P) (j : ℕ) :
    IsWeaklyMultiplicative (idempotentArithFun P j) := by
  rw [isWeaklyMultiplicative_iff_pos]; intro m n hm hn hcop
  rw [idempotentArithFun_apply_of_pos P j (Nat.mul_pos hm hn),
    idempotentArithFun_apply_of_pos P j hm, idempotentArithFun_apply_of_pos P j hn,
    hP.mul_of_coprime hm hn hcop j]
/-- For an orthogonal idempotent system `P`, `idempotentArithFun P j` is multiplicative. -/
theorem IsOrthogonalIdempotentSystem.isMultiplicative_idempotentArithFun
    {A : Type*} [Semiring A] {P : ℕ → ℕ → A} (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) :
    (idempotentArithFun P j).IsMultiplicative :=
  isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by simp [hP.apply_one j],
      hP.toIsArithmeticIdempotentSystem.isWeaklyMultiplicative_idempotentArithFun j⟩
/-- Scalar-weighted arithmetic function `n ↦ α n • P j n`. -/
def weightedIdempotent {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (α : ArithmeticFunction R) (P : ℕ → ℕ → A) (j : ℕ) : ArithmeticFunction A :=
  ⟨fun n ↦ α n • P j n, by simp⟩
theorem weightedIdempotent_def {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (α : ArithmeticFunction R) (P : ℕ → ℕ → A) (j : ℕ) :
    weightedIdempotent α P j = ⟨fun n ↦ α n • P j n, by simp⟩ := by rfl
@[simp, grind =] theorem weightedIdempotent_apply {R A : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] (α : ArithmeticFunction R) (P : ℕ → ℕ → A) (j n : ℕ) :
    weightedIdempotent α P j n = α n • P j n := by rfl
@[simp] theorem weightedIdempotent_zero_left {R A : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] (P : ℕ → ℕ → A) (j : ℕ) :
    weightedIdempotent (0 : ArithmeticFunction R) P j = 0 := by ext; simp
/-- Linearity of `weightedIdempotent` in the scalar arithmetic function `α + β`. -/
theorem weightedIdempotent_add_left {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (α β : ArithmeticFunction R) (P : ℕ → ℕ → A) (j : ℕ) :
    weightedIdempotent (α + β) P j = weightedIdempotent α P j + weightedIdempotent β P j := by
  ext; simp [add_smul]
@[simp] theorem weightedIdempotent_nat_zeta {A : Type*} [AddCommMonoid A] (P : ℕ → ℕ → A) (j : ℕ) :
    weightedIdempotent ζ P j = idempotentArithFun P j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  · simp [hn]
@[simp] theorem weightedIdempotent_zeta {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (P : ℕ → ℕ → A) (j : ℕ) :
    weightedIdempotent (ζ : ArithmeticFunction R) P j = idempotentArithFun P j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  · simp [hn]

section AlgebraConvolutions
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {P : ℕ → ℕ → A}
/-- Compatibility of `weightedIdempotent` with lcm convolution `□`. -/
theorem IsArithmeticIdempotentSystem.weightedIdempotent_lcmMul
    (hP : IsArithmeticIdempotentSystem P) (α β : ArithmeticFunction R) (j : ℕ) :
    weightedIdempotent α P j □ weightedIdempotent β P j = weightedIdempotent (α □ β) P j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [lcmMul_apply, weightedIdempotent_apply, lcmMul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
  obtain ⟨hlcm, _⟩ := Nat.mem_lcmDivisorsAntidiagonal.mp hkl
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hn (by simpa [h0] using hlcm.symm)
  have hl : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ hn (by simpa [h0] using hlcm.symm)
  rw [weightedIdempotent_apply, weightedIdempotent_apply, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, hP.mul_same_left hk hl j, hlcm]
/-- Compatibility of `weightedIdempotent` with unitary convolution `⊛`. -/
theorem IsArithmeticIdempotentSystem.weightedIdempotent_unitaryMul
    (hP : IsArithmeticIdempotentSystem P) (α β : ArithmeticFunction R) (j : ℕ) :
    weightedIdempotent α P j ⊛ weightedIdempotent β P j = weightedIdempotent (α ⊛ β) P j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [unitaryMul_apply, weightedIdempotent_apply, unitaryMul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
  obtain ⟨hprod, hcop, _⟩ := Nat.mem_unitaryDivisorsAntidiagonal.mp hkl
  have hk : 0 < k := (left_ne_zero_of_mul (hprod.symm ▸ hn)).bot_lt
  have hl : 0 < l := (right_ne_zero_of_mul (hprod.symm ▸ hn)).bot_lt
  rw [weightedIdempotent_apply, weightedIdempotent_apply, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, hP.mul_of_coprime hk hl hcop j, hprod]
/-- Lehmer–von Sterneck factorization for `(ζ * weightedIdempotent (α □ β) P j) n`. -/
theorem IsArithmeticIdempotentSystem.zeta_mul_weightedIdempotent_lcmMul_apply
    (hP : IsArithmeticIdempotentSystem P) (α β : ArithmeticFunction R) (j n : ℕ) :
    ((ζ : ArithmeticFunction A) * weightedIdempotent (α □ β) P j) n =
      ((ζ : ArithmeticFunction A) * weightedIdempotent α P j) n *
        ((ζ : ArithmeticFunction A) * weightedIdempotent β P j) n := by
  rw [← hP.weightedIdempotent_lcmMul α β j, zeta_mul_lcmMul_apply]
/-- Iterated lcm convolution power for `weightedIdempotent α P j` when `0 < s`. -/
theorem IsArithmeticIdempotentSystem.weightedIdempotent_lcmPow
    (hP : IsArithmeticIdempotentSystem P) (α : ArithmeticFunction R) (j : ℕ) {s : ℕ} (hs : 0 < s) :
    lcmPow (weightedIdempotent α P j) s = weightedIdempotent (lcmPow α s) P j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  induction m with
  | zero => rw [lcmPow_one, lcmPow_one]
  | succ m ih => rw [lcmPow_succ, ih (Nat.succ_pos m), hP.weightedIdempotent_lcmMul, ← lcmPow_succ]
/-- Weak multiplicativity of `weightedIdempotent α P j` when `α` is weakly multiplicative. -/
theorem IsArithmeticIdempotentSystem.isWeaklyMultiplicative_weightedIdempotent
    (hP : IsArithmeticIdempotentSystem P) {α : ArithmeticFunction R}
    (hα : IsWeaklyMultiplicative α) (j : ℕ) :
    IsWeaklyMultiplicative (weightedIdempotent α P j) := by
  rw [isWeaklyMultiplicative_iff_pos]; intro m n hm hn hcop
  rw [weightedIdempotent_apply, weightedIdempotent_apply, weightedIdempotent_apply,
    isWeaklyMultiplicative_iff.mp hα hcop, ← hP.mul_of_coprime hm hn hcop j, smul_mul_assoc,
    mul_smul_comm, ← mul_smul]
/-- Multiplicativity of `weightedIdempotent α P j` when `α` is multiplicative and `P` is
orthogonal. -/
theorem IsOrthogonalIdempotentSystem.isMultiplicative_weightedIdempotent
    (hP : IsOrthogonalIdempotentSystem P) {α : ArithmeticFunction R}
    (hα : α.IsMultiplicative) (j : ℕ) : (weightedIdempotent α P j).IsMultiplicative :=
  isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by rw [weightedIdempotent_apply, hα.map_one, hP.apply_one j, one_smul],
      hP.toIsArithmeticIdempotentSystem.isWeaklyMultiplicative_weightedIdempotent
        (IsMultiplicative.isWeaklyMultiplicative hα) j⟩
end AlgebraConvolutions

section IdempotentSelfConvolutions
variable {A : Type*} [Semiring A] {P : ℕ → ℕ → A}
/-- For `s > 0`, `lcmPow (idempotentArithFun P j) s = weightedIdempotent (lcmCount s) P j`. -/
theorem IsArithmeticIdempotentSystem.lcmPow_idempotentArithFun
    (hP : IsArithmeticIdempotentSystem P) (j : ℕ) {s : ℕ} (hs : 0 < s) :
    lcmPow (idempotentArithFun P j) s = weightedIdempotent (lcmCount s) P j := by
  rw [← weightedIdempotent_nat_zeta P j, hP.weightedIdempotent_lcmPow ζ j hs,
    lcmPow_zeta_eq_lcmCount hs]
/-- Pointwise `s`-fold lcm power evaluation (`s > 0`). -/
theorem IsArithmeticIdempotentSystem.lcmPow_idempotentArithFun_apply
    (hP : IsArithmeticIdempotentSystem P) (j : ℕ) {s : ℕ} (hs : 0 < s) (n : ℕ) :
    lcmPow (idempotentArithFun P j) s n = lcmCount s n • P j n := by
  rw [hP.lcmPow_idempotentArithFun j hs, weightedIdempotent_apply]
/-- Self lcm-product of `idempotentArithFun P j` as `weightedIdempotent (lcmCount 2) P j`. -/
theorem IsArithmeticIdempotentSystem.idempotentArithFun_lcmMul_self
    (hP : IsArithmeticIdempotentSystem P) (j : ℕ) :
    idempotentArithFun P j □ idempotentArithFun P j = weightedIdempotent (lcmCount 2) P j := by
  have h := hP.lcmPow_idempotentArithFun j (show 0 < 2 by decide)
  rwa [lcmPow_succ, lcmPow_one] at h
/-- Pointwise self lcm-product `(idempotentArithFun P j □ idempotentArithFun P j) n`. -/
theorem IsArithmeticIdempotentSystem.idempotentArithFun_lcmMul_self_apply
    (hP : IsArithmeticIdempotentSystem P) (j n : ℕ) :
    (idempotentArithFun P j □ idempotentArithFun P j) n = lcmCount 2 n • P j n := by
  rw [hP.idempotentArithFun_lcmMul_self j, weightedIdempotent_apply]
/-- Pointwise self unitary-product formula for `idempotentArithFun P j` (`n > 0`). -/
theorem IsArithmeticIdempotentSystem.idempotentArithFun_unitaryMul_self_apply
    (hP : IsArithmeticIdempotentSystem P) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    (idempotentArithFun P j ⊛ idempotentArithFun P j) n = (2 ^ ω n) • P j n := by
  rw [← weightedIdempotent_nat_zeta P j, hP.weightedIdempotent_unitaryMul ζ ζ j,
    weightedIdempotent_apply, unitaryMul_zeta_apply]
  have hsum : ∑ d ∈ n.unitaryDivisors, (ζ : ArithmeticFunction ℕ) d = #n.unitaryDivisors := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun d hd ↦
      zeta_apply_ne (((Nat.mem_unitaryDivisors_iff_isExactDivisor hn.ne').mp hd).ne_zero)
  rw [hsum, Nat.card_unitaryDivisors hn.ne']
end IdempotentSelfConvolutions
end WeightedConvolutions

/-! ### Canonical congruence-indicator orthogonal idempotent system -/
section ModEqIndicator
/-- Congruence-class indicator family `modEqIndicator A j n : ℕ → A` (`1` on `m ≡ j [MOD n]`). -/
def modEqIndicator (A : Type*) [Semiring A] (j n : ℕ) : ℕ → A :=
  fun m ↦ if m ≡ j [MOD n] then 1 else 0
theorem modEqIndicator_def (A : Type*) [Semiring A] (j n : ℕ) :
    modEqIndicator A j n = fun m ↦ if m ≡ j [MOD n] then 1 else 0 := by rfl
@[simp, grind =] theorem modEqIndicator_apply (A : Type*) [Semiring A] (j n m : ℕ) :
    modEqIndicator A j n m = if m ≡ j [MOD n] then 1 else 0 := by rfl
/-- Over any semiring `A`, `modEqIndicator A` is an orthogonal idempotent system in `ℕ → A`. -/
theorem isOrthogonalIdempotentSystem_modEqIndicator (A : Type*) [Semiring A] :
    IsOrthogonalIdempotentSystem (modEqIndicator A) where
  mul_eq_ite n _ i j := by
    funext m; simp only [Pi.mul_apply, modEqIndicator_apply]
    by_cases hij : i ≡ j [MOD n] <;> by_cases hmi : m ≡ i [MOD n]
    · simp [hij, hmi, hmi.trans hij]
    · simp [hij, hmi, show ¬ m ≡ j [MOD n] from fun h ↦ hmi (h.trans hij.symm)]
    · simp [hij, hmi, show ¬ m ≡ j [MOD n] from fun h ↦ hij (hmi.symm.trans h)]
    · simp [hij, hmi]
  add_period n _ j := by
    funext m; have h : (m ≡ j + n [MOD n]) ↔ (m ≡ j [MOD n]) := by simp [Nat.ModEq]
    simp only [modEqIndicator_apply, h]
  sum_progression n r hn hr j := by
    have hper : modEqIndicator A (j + r * n) (n * r) = modEqIndicator A (j + 0 * n) (n * r) := by
      funext m; have h : (m ≡ j + r * n [MOD n * r]) ↔ (m ≡ j + 0 * n [MOD n * r]) := by
        simp [Nat.ModEq, mul_comm r n]
      simp only [modEqIndicator_apply, h]
    rw [sum_Icc_one_eq_sum_range (fun k ↦ modEqIndicator A (j + k * n) (n * r)) hr hper]
    funext m; rw [Finset.sum_apply]; simp only [modEqIndicator_apply]
    by_cases hmj : m ≡ j [MOD n]
    · simp only [hmj, ↓reduceIte]
      have hdvd : (n : ℤ) ∣ (m : ℤ) - (j : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmj.symm)
      set z : ℤ := ((m : ℤ) - (j : ℤ)) / (n : ℤ)
      have hz : (n : ℤ) * z = (m : ℤ) - (j : ℤ) := Int.mul_ediv_cancel' hdvd
      have hr_int : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
      let k₀ : ℕ := (z % (r : ℤ)).toNat
      have hk₀_cast : (k₀ : ℤ) = z % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hr_int.ne')
      have hk₀_lt : k₀ < r := by have := Int.emod_lt_of_pos z hr_int; omega
      have hk₀_cong : m ≡ j + k₀ * n [MOD n * r] := by
        refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-(z / (r : ℤ)), ?_⟩)
        have hdiv_mod := Int.mul_ediv_add_emod z (r : ℤ)
        calc ((j + k₀ * n : ℕ) : ℤ) - (m : ℤ)
            = (j : ℤ) + (z % (r : ℤ)) * (n : ℤ) - ((j : ℤ) + (n : ℤ) * z) := by
              push_cast; rw [hk₀_cast]; linarith [hz]
          _ = (j : ℤ) + (z % (r : ℤ)) * (n : ℤ) -
              ((j : ℤ) + (n : ℤ) * ((r : ℤ) * (z / (r : ℤ)) + z % (r : ℤ))) := by rw [hdiv_mod]
          _ = ((n * r : ℕ) : ℤ) * -(z / (r : ℤ)) := by push_cast; ring
      symm; refine (Finset.sum_eq_single k₀ ?_ ?_).trans (by simp [hk₀_cong])
      · intro k hk hne; rw [Finset.mem_range] at hk; rw [ite_eq_right_iff]; intro hmk
        exfalso; apply hne
        have hmul_cong : k * n ≡ k₀ * n [MOD n * r] :=
          Nat.ModEq.add_left_cancel' j (hmk.symm.trans hk₀_cong)
        have hkn_lt : k * n < n * r := mul_comm n r ▸ Nat.mul_lt_mul_of_pos_right hk hn
        have hk₀n_lt : k₀ * n < n * r := mul_comm n r ▸ Nat.mul_lt_mul_of_pos_right hk₀_lt hn
        exact Nat.mul_right_cancel hn <| by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hkn_lt, Nat.mod_eq_of_lt hk₀n_lt] using hmul_cong
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hk₀_lt)).elim
    · simp only [hmj, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff]; intro hmk
      exact (hmj ((hmk.of_dvd (dvd_mul_right n r)).trans (by simp [Nat.ModEq]))).elim
  sum_range_eq_one n hn := by
    funext m; rw [Finset.sum_apply, Pi.one_apply]; simp only [modEqIndicator_apply]
    refine (Finset.sum_eq_single (m % n) ?_ ?_).trans (by simp [Nat.ModEq])
    · intro k hk hne; rw [Finset.mem_range] at hk
      simp [Nat.ModEq, Nat.mod_eq_of_lt hk, Ne.symm hne]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.mod_lt m hn))).elim
/-- Over any semiring `A`, `modEqIndicator A` is an arithmetic system of idempotents in `ℕ → A`. -/
theorem isArithmeticIdempotentSystem_modEqIndicator (A : Type*) [Semiring A] :
    IsArithmeticIdempotentSystem (modEqIndicator A) :=
  (isOrthogonalIdempotentSystem_modEqIndicator A).toIsArithmeticIdempotentSystem
end ModEqIndicator
end ArithmeticFunction
end Papers.arxiv_1804_08103

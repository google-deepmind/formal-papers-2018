module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Mavroeidis, Kamer Vishi, Mateusz
   D. Zych, Audun Jøsang, "The Impact of Quantum Computing on Present Cryptography",
   arXiv:1804.00200, https://arxiv.org/abs/1804.00200, DOI:
   https://doi.org/10.14569/IJACSA.2018.090354. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Crypto.Computational.CollisionResistant.Birthday
public import CslibFrontier.Foundations.Quantum.Bell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Computing, Shor's & Grover's Algorithms, and Hash Collisions (`arXiv:1804.00200` §§3–4)

Formalizes the quantum-computational foundations, algorithms, security-level calculations, and
statement-discrepancy witnesses for Sections 3 and 4 (`main.tex:505-657`) of Mavroeidis, Vishi,
Zych, and Jøsang (`arXiv:1804.00200`):

- **Quantum Parallelism & Entanglement** (Section 3, `main.tex:505-508`): the Hilbert space of an
  `n`-qubit register has complex dimension `2 ^ n`, and the 2-qubit Bell state is strictly
  entangled (non-separable).
- **Shor's Algorithm & Order-to-Factoring Reduction** (Section 4.1, `main.tex:559-611`): exact
  verification of the 4-qubit register table for `n = 15, x = 2` (Table `tab:registers`,
  `main.tex:575-602`), the general order-to-factoring splitting theorem via
  `gcd (a ^ (r / 2) ± 1) n`, and a concrete counterexample (`n = 15, x = 7`) showing that the
  literal expression `x ^ (f / 2) - 1` (`main.tex:606`) without taking `gcd (·, n)` does not
  always divide `n`.
- **Grover's Algorithm & Symmetric-Key Security** (Sections 4.2 & 4.4, `main.tex:614-619`,
  `main.tex:629-653`): recall of Grover's `O(√N)` upper bound and the BBBV `Ω(√N)` quantum search
  lower bound (`CslibFrontier.Computability.QueryComplexity.Quantum`), square-root effective key
  lengths for AES-128 / AES-192 / AES-256 (Table 2), and a formal BBBV refutation of the quoted
  "185 searches for 56-bit DES" figure (`main.tex:616`).
- **Hash Functions & Quantum Birthday Attack** (Section 4.5, `main.tex:655-656`): recall of the
  classical `O(√N)` birthday bound
  (`CslibFrontier.Crypto.Computational.CollisionResistant.Birthday`), exact optimality of the
  Brassard–Høyer–Tapp `K = N ^ (1/3)` table-versus-Grover trade-off, and the `3b`-bit
  output-length requirement for `b`-bit quantum collision security.

## Main results

- `finrank_qubits`, `bell_entangled`
- `shor_register_table_15`, `shor_period_15_base2`, `shor_example_15_factors`,
  `shor_order_splitting`, `shor_formula_without_gcd_counterexample`
- `grover_search_upper_bound`, `grover_search_lower_bound`, `symmetric_quantum_keyspace_rpow`,
  `symmetric_quantum_keyspace_even`, `aes_quantum_security_levels`, `des56_grover_exact_sqrt`,
  `des56_grover_query_lower_bound_refutes_185`
- `classical_birthday_collision_bound`, `bht_quantum_birthday_achieved`,
  `bht_quantum_birthday_lower_bound`, `hash_quantum_birthday_output_bits`
-/

public section

namespace Papers.arxiv_1804_00200

open Cslib.Crypto Cslib.Quantum

/-! ### Section 3: Qubits, Superposition & Entanglement (`main.tex:505-508`) -/

/-- An `n`-qubit quantum register has complex state-space dimension `2 ^ n`
(Section 3, `main.tex:508`). -/
theorem finrank_qubits (n : ℕ) : Module.finrank ℂ (Qubits n) = 2 ^ n := by
  simp only [Qubits, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The 2-qubit Bell state is strictly entangled: it cannot be written as the tensor product of
two independent single-qubit states (Section 3, `main.tex:507`). -/
theorem bell_entangled :
    ¬ ∃ (ψ φ : EuclideanSpace ℂ Bool),
      ∀ b c : Bool, bell.ofLp (b, c) = ψ.ofLp b * φ.ofLp c := by
  rintro ⟨ψ, φ, h⟩
  have h00 := h false false
  have h11 := h true true
  have h01 := h false true
  have h10 := h true false
  have hprod : bell.ofLp (false, false) * bell.ofLp (true, true) =
      bell.ofLp (false, true) * bell.ofLp (true, false) := by
    rw [h00, h11, h01, h10]
    ring
  simp only [bell_apply, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false,
    mul_zero] at hprod
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    norm_cast
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact mul_ne_zero hsq hsq hprod

/-! ### Section 4.1: Shor's Algorithm & Order-to-Factoring Reduction (`main.tex:559-611`) -/

/-- Exact verification of Table `tab:registers` (`main.tex:575-602`): for `n = 15` and `x = 2`,
the 16 remainders `2 ^ k mod 15` across a 4-qubit register (`k = 0..15`) repeat `(1, 2, 4, 8)`
with period `4`. -/
theorem shor_register_table_15 :
    List.ofFn (fun k : Fin 16 => 2 ^ (k : ℕ) % 15) =
      [1, 2, 4, 8, 1, 2, 4, 8, 1, 2, 4, 8, 1, 2, 4, 8] := by
  decide

/-- The multiplicative order of `2` modulo `15` is `f = 4` (Section 4.1, `main.tex:604`). -/
theorem shor_period_15_base2 : orderOf (2 : ZMod 15) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro p hp hdvd
  have hp2 : p = 2 := by
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    interval_cases p
    · rfl
    · exfalso; exact absurd hdvd (by decide)
    · exfalso; exact absurd hp (by decide)
  subst hp2
  decide

/-- In the worked example `n = 15, x = 2, f = 4`, the expressions `x ^ (f / 2) - 1 = 3` and
`x ^ (f / 2) + 1 = 5` yield the prime factors of `15` (Section 4.1, `main.tex:606`). -/
theorem shor_example_15_factors :
    2 ^ (4 / 2) - 1 = 3 ∧ 2 ^ (4 / 2) + 1 = 5 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 * 5 = 15 := by
  decide

/-- General Shor order-to-factoring reduction: for any modulus `n > 1` and base `a` coprime to `n`,
if the multiplicative order `r = orderOf (a : ZMod n)` is even and `a ^ (r / 2) ≢ -1 [MOD n]`, then
both `gcd (a ^ (r / 2) - 1) n` and `gcd (a ^ (r / 2) + 1) n` are strict nontrivial divisors of `n`
whose product is a multiple of `n` (Section 4.1, `main.tex:560-609`). -/
theorem shor_order_splitting {n a : ℕ} (hn : 1 < n) (hcop : Nat.Coprime a n)
    (heven : 2 ∣ orderOf (a : ZMod n))
    (hne : (a : ZMod n) ^ (orderOf (a : ZMod n) / 2) ≠ -1) :
    let r := orderOf (a : ZMod n)
    let d₁ := Nat.gcd (a ^ (r / 2) - 1) n
    let d₂ := Nat.gcd (a ^ (r / 2) + 1) n
    (1 < d₁ ∧ d₁ < n ∧ d₁ ∣ n) ∧ (1 < d₂ ∧ d₂ < n ∧ d₂ ∣ n) ∧ n ∣ d₁ * d₂ := by
  intro r d₁ d₂
  have : NeZero n := ⟨by omega⟩
  have hr_pos : 0 < r := by
    have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
    dsimp only [r]
    rw [← hu.unit_spec, orderOf_units]
    exact orderOf_pos hu.unit
  have hr_eq : 2 * (r / 2) = r := Nat.mul_div_cancel' heven
  have hhalf_pos : 0 < r / 2 := by omega
  have hhalf_lt : r / 2 < r := by omega
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.coprime_zero_left] at hcop
    omega
  set m := a ^ (r / 2)
  have hm_pos : 1 ≤ m := Nat.one_le_pow (r / 2) a ha_pos
  -- Step 1: `n ∣ (m - 1) * (m + 1)`.
  have hpow_zmod : ((m : ZMod n) ^ 2) = 1 := by
    have : (a : ZMod n) ^ r = 1 := pow_orderOf_eq_one (a : ZMod n)
    simpa [m, ← pow_mul, mul_comm, hr_eq] using this
  have hmod_sq : m ^ 2 ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_pow, Nat.cast_one] using hpow_zmod
  have hdvd_prod : n ∣ (m - 1) * (m + 1) := by
    have hprod_eq : (m - 1) * (m + 1) = m ^ 2 - 1 := by
      zify [hm_pos, show 1 ≤ m ^ 2 from Nat.one_le_pow 2 m hm_pos]
      ring
    rw [hprod_eq]
    have hsub : n ∣ m ^ 2 - 1 := by
      have h1le : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
      exact (Nat.modEq_iff_dvd' h1le).mp hmod_sq.symm
    exact hsub
  -- Step 2: `n ∣ d₁ * d₂`.
  have hd1_dvd : d₁ ∣ n := Nat.gcd_dvd_right _ _
  have hd2_dvd : d₂ ∣ n := Nat.gcd_dvd_right _ _
  have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd1_dvd (by omega)
  have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2_dvd (by omega)
  have hn_dvd_mul : n ∣ d₁ * d₂ := by
    obtain ⟨k, hk⟩ := hd1_dvd
    obtain ⟨j, hj⟩ := Nat.gcd_dvd_left (m - 1) n
    have hcop_jk : Nat.Coprime j k := by
      have hgcd : Nat.gcd (d₁ * j) (d₁ * k) = d₁ := by rw [← hj, ← hk]
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.mul_left_cancel hd1_pos (by simpa using hgcd)
    have hk_dvd : k ∣ m + 1 := by
      have h1 : d₁ * k ∣ d₁ * (j * (m + 1)) := by
        rw [← hk, ← mul_assoc, ← hj]
        exact hdvd_prod
      have h2 : k ∣ j * (m + 1) := (Nat.mul_dvd_mul_iff_left hd1_pos).mp h1
      exact hcop_jk.symm.dvd_of_dvd_mul_left h2
    have hk_dvd_d2 : k ∣ d₂ := Nat.dvd_gcd hk_dvd ⟨d₁, by rw [hk, mul_comm]⟩
    rw [hk]
    exact Nat.mul_dvd_mul_left d₁ hk_dvd_d2
  -- Step 3: Neither `d₁` nor `d₂` equals `n`.
  have hd1_ne_n : d₁ ≠ n := by
    intro hEq
    have hn_dvd_sub : n ∣ m - 1 := hEq ▸ Nat.gcd_dvd_left (m - 1) n
    have hmod1 : m ≡ 1 [MOD n] := ((Nat.modEq_iff_dvd' hm_pos).mpr hn_dvd_sub).symm
    have hz1 : (a : ZMod n) ^ (r / 2) = 1 := by
      rw [← Nat.cast_pow]
      simpa [m, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 n).mpr hmod1
    have hle : r ≤ r / 2 := orderOf_le_of_pow_eq_one hhalf_pos hz1
    omega
  have hd2_ne_n : d₂ ≠ n := by
    intro hEq
    have hn_dvd_add : n ∣ m + 1 := hEq ▸ Nat.gcd_dvd_left (m + 1) n
    have hz0 : ((m + 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff (m + 1) n).mpr hn_dvd_add
    have hzneg : (a : ZMod n) ^ (r / 2) = -1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hz0
      exact eq_neg_of_add_eq_zero_left hz0
    exact hne hzneg
  have hd1_lt : d₁ < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd1_dvd) hd1_ne_n
  have hd2_lt : d₂ < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd2_dvd) hd2_ne_n
  -- Step 4: Both `d₁` and `d₂` are strictly greater than `1`.
  have hd1_gt : 1 < d₁ := by
    by_contra hle
    have hd1_eq : d₁ = 1 := by omega
    rw [hd1_eq, one_mul] at hn_dvd_mul
    have : n ≤ d₂ := Nat.le_of_dvd hd2_pos hn_dvd_mul
    omega
  have hd2_gt : 1 < d₂ := by
    by_contra hle
    have hd2_eq : d₂ = 1 := by omega
    rw [hd2_eq, mul_one] at hn_dvd_mul
    have : n ≤ d₁ := Nat.le_of_dvd hd1_pos hn_dvd_mul
    omega
  exact ⟨⟨hd1_gt, hd1_lt, hd1_dvd⟩, ⟨hd2_gt, hd2_lt, hd2_dvd⟩, hn_dvd_mul⟩

/-- Counterexample for Section 4.1 (`main.tex:606`): the literal formula `P = x ^ (f / 2) - 1`
omits `gcd (·, n)`. For `n = 15` and `x = 7` (satisfying `1 < x < n - 1` and `gcd 7 15 = 1`),
the multiplicative order is `f = 4`, yet `7 ^ (4 / 2) - 1 = 48` does not divide `15`, whereas
taking `gcd` with `15` recovers the true prime factors `3` and `5`. -/
theorem shor_formula_without_gcd_counterexample :
    1 < 7 ∧ 7 < 15 - 1 ∧ Nat.Coprime 7 15 ∧
    orderOf (7 : ZMod 15) = 4 ∧
    ¬ (7 ^ (4 / 2) - 1 ∣ 15) ∧
    Nat.gcd (7 ^ (4 / 2) - 1) 15 = 3 ∧
    Nat.gcd (7 ^ (4 / 2) + 1) 15 = 5 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro p hp hdvd
  have hp2 : p = 2 := by
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    interval_cases p
    · rfl
    · exfalso; exact absurd hdvd (by decide)
    · exfalso; exact absurd hp (by decide)
  subst hp2
  decide

/-! ### Sections 4.2 & 4.4: Grover's Algorithm & Symmetric-Key Security (`main.tex:614-653`) -/

/-- Grover's quantum search upper bound: for any unsorted search space of size `N ≥ 2` and any
marked target `z : Fin N`, Grover's algorithm succeeds with probability at least `1 - 1 / N` in
at most `π √N / 4` oracle queries (Section 4.2, `main.tex:615`). -/
theorem grover_search_upper_bound {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        regProb (run (grover N) (uniform N) (marked z) ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  grover_success hN z

/-- BBBV quantum search lower bound: any `T`-query quantum search algorithm achieving success
probability at least `2 / 3` on every single-target instance of size `N` satisfies
`N - 2 ≤ 144 * T ^ 2` (Sections 4.2 & 4.4, `main.tex:615, 630`). -/
theorem grover_search_lower_bound {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z, 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
  card_sub_two_le U hψ₀ T hsucc

/-- Square-root key-space reduction for an `n`-bit symmetric cipher under Grover's algorithm:
`√(2 ^ n) = 2 ^ (n / 2)` (Section 4.4, `main.tex:630`). -/
theorem symmetric_quantum_keyspace_rpow (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- Even-bit-length specialization: `√(2 ^ (2 * k)) = 2 ^ k` (Section 4.4, `main.tex:630`). -/
theorem symmetric_quantum_keyspace_even (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k := by
  rw [pow_mul', Real.sqrt_sq (by positivity)]

/-- Concrete effective quantum security levels for AES-128, AES-192, and AES-256 (Section 4.4,
`main.tex:630-631`, Table 2 `main.tex:650-651`): halving key length yields 64-bit (< 80), 96-bit
(≥ 80), and 128-bit (≥ 80) effective security respectively. -/
theorem aes_quantum_security_levels :
    Real.sqrt ((2 : ℝ) ^ 128) = (2 : ℝ) ^ 64 ∧
    Real.sqrt ((2 : ℝ) ^ 192) = (2 : ℝ) ^ 96 ∧
    Real.sqrt ((2 : ℝ) ^ 256) = (2 : ℝ) ^ 128 ∧
    64 < 80 ∧ 80 ≤ 96 ∧ 80 ≤ 128 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · simpa using symmetric_quantum_keyspace_even 64
  · simpa using symmetric_quantum_keyspace_even 96
  · simpa using symmetric_quantum_keyspace_even 128

/-- Exact square-root search count for 56-bit DES: `√(2 ^ 56) = 2 ^ 28 = 268,435,456`
(Formalization Note on Section 4.2, `main.tex:616`). -/
theorem des56_grover_exact_sqrt :
    Real.sqrt ((2 : ℝ) ^ 56) = (2 : ℝ) ^ 28 ∧ (2 : ℕ) ^ 28 = 268435456 := by
  exact ⟨by simpa using symmetric_quantum_keyspace_even 28, by decide⟩

/-- Formal BBBV refutation of the "185 searches" figure quoted for 56-bit DES (`main.tex:616`):
no quantum search algorithm making `T ≤ 22,369,621` oracle queries (in particular `T = 185`) can
recover every 56-bit key with probability at least `2 / 3`. -/
theorem des56_grover_query_lower_bound_refutes_185 {W : Type*} [Fintype W]
    (U : ℕ → State (2 ^ 56) W →ₗᵢ[ℂ] State (2 ^ 56) W)
    {ψ₀ : State (2 ^ 56) W} (hψ₀ : ‖ψ₀‖ = 1) {T : ℕ} (hT : T ≤ 22369621) :
    ¬ ∀ z : Fin (2 ^ 56), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z := by
  intro hsucc
  have hlb := card_sub_two_le U hψ₀ T hsucc
  have hT_real : (T : ℝ) ≤ 22369621 := by exact_mod_cast hT
  have hT_sq : (T : ℝ) ^ 2 ≤ (22369621 : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  norm_num at hlb hT_sq
  linarith

/-! ### Section 4.5: Hash Functions & Quantum Birthday Attack (`main.tex:655-656`) -/

/-- Classical birthday collision bound: sampling `⌈2 √|D|⌉ + 1` uniform messages finds a collision
in any hash function with range inside `D` (when `100 |D| ≤ |M|`) with probability at least `1/2`
(Section 4.5, `main.tex:656`). -/
theorem classical_birthday_collision_bound {Query : Type} {spec : Query → Type}
    {M T : Type} [DecidableEq M] [DecidableEq T] [Fintype M] [Nonempty M]
    {digest : M → Cslib.ProbOracleComp spec T} (O : (q : Query) → spec q)
    (f : M → T) (hdigest : ∀ m, (digest m).run (fun x => pure (O x)) = pure (f m))
    (D : Finset T) (hf : ∀ m, f m ∈ D) (hM : 100 * D.card ≤ Fintype.card M) :
    (1 / 2 : ℝ) ≤
      ((Cslib.ProbComp.eval ((birthdayFinder digest (Cslib.ProbComp.uniform M)
        (⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1)).run
          fun x => pure (O x))).toOuterMeasure (collisionOutputs f)).toReal :=
  birthdayFinder_success_book O f hdigest D hf hM

/-- Brassard–Høyer–Tapp quantum birthday trade-off: given an output space of size `N > 0`,
balancing a precomputed table of size `K = N ^ (1 / 3)` against Grover search in `√(N / K)`
queries achieves total query complexity `2 * N ^ (1 / 3)` (Section 4.5, `main.tex:656`). -/
theorem bht_quantum_birthday_achieved {N : ℝ} (hN : 0 < N) :
    let K := N ^ (1 / 3 : ℝ)
    K + Real.sqrt (N / K) = 2 * N ^ (1 / 3 : ℝ) := by
  intro K
  have hK : 0 < K := Real.rpow_pos_of_pos hN (1 / 3 : ℝ)
  have hsqrt : Real.sqrt (N / K) = K := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hK.le, div_eq_iff hK.ne']
    have hcube : K ^ 2 * K = N := by
      calc
        K ^ 2 * K = K ^ (3 : ℕ) := by ring
        _ = (N ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
          dsimp only [K]
          rw [← Real.rpow_natCast]
          norm_num
        _ = N ^ ((1 / 3 : ℝ) * 3) := by rw [← Real.rpow_mul hN.le]
        _ = N := by norm_num
    exact hcube.symm
  rw [hsqrt]
  ring

/-- Optimality of the `K = N ^ (1 / 3)` BHT table-size trade-off: for every positive table size
`K > 0` and output space `N > 0`, the combined query cost `Q = K + √(N / K)` satisfies
`(27 / 4) * N ≤ Q ^ 3`, hence `Q = Ω(N ^ (1 / 3))` (Section 4.5, `main.tex:656`). -/
theorem bht_quantum_birthday_lower_bound {N K : ℝ} (hN : 0 < N) (hK : 0 < K) :
    (27 / 4 : ℝ) * N ≤ (K + Real.sqrt (N / K)) ^ 3 := by
  set b := Real.sqrt (N / K) / 2
  have hb_nonneg : 0 ≤ b := by positivity
  have hb_sq : b ^ 2 = N / (4 * K) := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have h27 : 27 * K * b ^ 2 = (27 / 4 : ℝ) * N := by
    rw [hb_sq]
    field_simp [hK.ne']
  have hfactor : (K + 2 * b) ^ 3 - 27 * K * b ^ 2 = (K - b) ^ 2 * (K + 8 * b) := by ring
  have hnonneg : 0 ≤ (K - b) ^ 2 * (K + 8 * b) := by positivity
  have hsum : K + Real.sqrt (N / K) = K + 2 * b := by dsimp only [b]; ring
  rw [hsum]
  linarith

/-- Quantum birthday output-length bound: to achieve `b`-bit security (`2 ^ b ≤ (2 ^ L) ^ (1 / 3)`)
against an `N ^ (1 / 3)` quantum collision attack on an `L`-bit hash function, it is necessary and
sufficient that `L ≥ 3 * b` (Section 4.5, `main.tex:656`). -/
theorem hash_quantum_birthday_output_bits (L b : ℕ) :
    (2 : ℝ) ^ b ≤ ((2 : ℝ) ^ L) ^ (1 / 3 : ℝ) ↔ 3 * b ≤ L := by
  have h2gt : (1 : ℝ) < 2 := by norm_num
  have hrew : ((2 : ℝ) ^ L) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ ((L : ℝ) / 3) := by
    rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hrew, ← Real.rpow_natCast (2 : ℝ) b, Real.rpow_le_rpow_left_iff h2gt]
  constructor
  · intro h
    have hmul : (3 : ℝ) * b ≤ L := by linarith
    exact_mod_cast hmul
  · intro h
    have hmul : (3 : ℝ) * b ≤ L := by exact_mod_cast h
    linarith

end Papers.arxiv_1804_00200

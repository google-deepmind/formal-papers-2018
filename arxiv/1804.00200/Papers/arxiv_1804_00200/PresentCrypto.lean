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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import Mathlib.Tactic.Ring

/-!
# Present Cryptography (Section 2 of `arXiv:1804.00200`)

Formalizes the mathematical primitives and algebraic security properties surveyed in Section 2
(*Present Cryptography*, `main.tex:483-503`) of Mavroeidis, Vishi, Zych, and Jøsang
(`arXiv:1804.00200`):

- **Symmetric Cryptography** (`main.tex:486-487`): perfect secrecy of the one-time pad and
  Shannon's key-space bound (`Cslib.Crypto.Protocols.PerfectSecrecy`).
- **One-Way Functions** (`main.tex:493`): an efficient right-inverse refutes one-wayness
  (`CslibFrontier.Crypto.Computational.OneWay`).
- **RSA Cryptosystem & Biprime Factorization** (`main.tex:495-497`): decryption correctness,
  bijectivity, explicit private-exponent recovery from the prime factorization `N = p * q`,
  and a concrete non-degenerate RSA witness (`CslibFrontier.Crypto.Computational.RSATrapdoor`).
- **Discrete Logarithm Problem, Diffie–Hellman & Elliptic Curve Cryptography**
  (`main.tex:499-502`): modular Diffie–Hellman shared-secret agreement and key recovery from a
  discrete logarithm, CDH/DDH-to-DLP reductions
  (`CslibFrontier.Crypto.Computational.DiffieHellman`), and short Weierstrass elliptic curves
  `y² = x³ + ax + b` over `ZMod p` with the non-singularity criterion `4a³ + 27b² ≠ 0`
  (`Mathlib.AlgebraicGeometry.EllipticCurve`).

## Main results

- `symmetric_otp_perfectly_secret`, `symmetric_perfect_secrecy_key_bound`
- `oneWay_not_of_efficient_inverse`
- `rsa_decryption_correct`, `rsa_eval_bijective`, `rsa_private_exponent_of_factorization`,
  `rsa_nonvacuity_example`
- `diffieHellman_shared_secret`, `diffieHellman_key_recovery_of_dlog`, `cdh_implies_discreteLog`,
  `ddh_implies_discreteLog`
- `shortWeierstrass_equation_iff`, `shortWeierstrass_discriminant`,
  `shortWeierstrass_isElliptic_iff`, `ecc_diffieHellman_shared_secret`, `ecc_nonvacuity_example`
-/

public section

namespace Papers.arxiv_1804_00200

open Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability Turing.MultiTapeTM

/-! ### Section 2.1: Symmetric Cryptography (`main.tex:486-487`) -/

/-- The `l`-bit one-time pad is a perfectly secret symmetric encryption scheme
(Section 2.1, `main.tex:486-487`). -/
theorem symmetric_otp_perfectly_secret (l : ℕ) : (otp l).PerfectlySecret :=
  otp_perfectlySecret l

/-- Shannon's key-space lower bound: any perfectly secret symmetric scheme over a finite key space
requires at least as many keys as messages, motivating key-exchange protocols and larger key spaces
(Section 2.1, `main.tex:486-487`). -/
theorem symmetric_perfect_secrecy_key_bound.{u} {M K C : Type u} [Finite K]
    (scheme : EncScheme M K C) (h : scheme.PerfectlySecret) :
    Nat.card M ≤ Nat.card K :=
  scheme.perfectlySecret_keySpace_ge h

/-! ### Section 2.2: Asymmetric Cryptography & One-Way Functions (`main.tex:489-493`) -/

/-- A function admitting an efficient probabilistic polynomial-time inverter is not one-way
(Section 2.2, `main.tex:493`). -/
theorem oneWay_not_of_efficient_inverse (f : List Bool → List Bool)
    (inverse : ℕ → List Bool → List Bool)
    (hPPT : IsPPT encBits (fun n y => pure (inverse n y)))
    (hinv : ∀ x, f (inverse x.length (f x)) = f x) :
    ¬ OneWay f :=
  not_oneWay_of_inverse f inverse hPPT hinv

/-! ### Section 2.2.1: Factorization Problem — RSA Cryptosystem (`main.tex:495-497`) -/

/-- RSA decryption inverts RSA encryption on every message strictly less than `N = p * q`
(Section 2.2.1, `main.tex:495-497`). -/
theorem rsa_decryption_correct (desc : RSADesc) {x : ℕ} (hx : x < desc.modulus) :
    rsaInvert desc.modulus desc.d (rsaEval desc.modulus desc.e x) = x :=
  rsaInvert_rsaEval desc hx

/-- RSA encryption with public key `(N, e)` is a bijection on `Fin N`
(Section 2.2.1, `main.tex:495-497`). -/
theorem rsa_eval_bijective (desc : RSADesc) : Function.Bijective desc.publicKey.eval :=
  rsaEval_bijective_fin desc

/-- Factoring an RSA modulus `N = p * q` into its distinct prime factors breaks RSA:
given `(p, q)` and any public exponent `e` coprime to `φ(N) = (p - 1) * (q - 1)`, one directly
computes a private exponent `d` forming a valid `RSADesc` that decrypts every ciphertext
(Section 2.2.1, `main.tex:497`). -/
theorem rsa_private_exponent_of_factorization {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : Nat.Coprime e ((p - 1) * (q - 1))) :
    ∃ desc : RSADesc,
      desc.p = p ∧ desc.q = q ∧ desc.e = e ∧
      ∀ x < p * q, rsaInvert (p * q) desc.d (rsaEval (p * q) e x) = x := by
  set φ := (p - 1) * (q - 1)
  have hφ_gt : 1 < φ :=
    Nat.one_lt_mul_iff.mpr ⟨by have := hp.two_le; omega, by have := hq.two_le; omega,
      by have := hp.two_le; have := hq.two_le; omega⟩
  have : NeZero φ := ⟨by omega⟩
  let d : ℕ := ((e : ZMod φ)⁻¹).val
  have hed : e * d ≡ 1 [MOD φ] := by
    have hmul : (e : ZMod φ) * (d : ZMod φ) = 1 := by
      change (e : ZMod φ) * (((e : ZMod φ)⁻¹).val : ZMod φ) = 1
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit]
      exact (ZMod.isUnit_iff_coprime e φ).mpr he
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_mul, Nat.cast_one] using hmul
  let desc : RSADesc := ⟨p, q, e, d, hp, hq, hpq, he, hed⟩
  refine ⟨desc, rfl, rfl, rfl, fun x hx => ?_⟩
  exact rsaInvert_rsaEval desc hx

/-- Concrete non-degenerate RSA witness with `p = 61`, `q = 53`, `N = 3233`, `e = 17`, `d = 2753`,
encrypting and decrypting `x = 65` cleanly. -/
theorem rsa_nonvacuity_example :
    ∃ desc : RSADesc,
      desc.modulus = 3233 ∧ desc.e = 17 ∧ desc.d = 2753 ∧
      rsaEval desc.modulus desc.e 65 = 2790 ∧
      rsaInvert desc.modulus desc.d 2790 = 65 := by
  have hp : Nat.Prime 61 := by decide
  have hq : Nat.Prime 53 := by decide
  have hpq : (61 : ℕ) ≠ 53 := by decide
  have he : Nat.Coprime 17 ((61 - 1) * (53 - 1)) := by decide
  have hed : 17 * 2753 ≡ 1 [MOD (61 - 1) * (53 - 1)] := by decide
  let desc : RSADesc := ⟨61, 53, 17, 2753, hp, hq, hpq, he, hed⟩
  have hmod : desc.modulus = 3233 := by
    change 61 * 53 = 3233
    decide
  have henc : rsaEval desc.modulus desc.e 65 = 2790 := by
    rw [hmod]
    change rsaEval 3233 17 65 = 2790
    decide
  have hdec : rsaInvert desc.modulus desc.d 2790 = 65 := by
    rw [← henc]
    exact rsaInvert_rsaEval desc (by omega)
  exact ⟨desc, hmod, rfl, rfl, henc, hdec⟩

/-! ### Section 2.2.2: Discrete Logarithm Problem, Diffie–Hellman & ECC (`main.tex:499-502`) -/

/-- Modular Diffie–Hellman key agreement over `ZMod p`: Alice's `(g ^ b) ^ a` and Bob's
`(g ^ a) ^ b` yield the same shared key `g ^ (a * b)` (Section 2.2.2, `main.tex:500-502`). -/
theorem diffieHellman_shared_secret {p : ℕ} (g : ZMod p) (a b : ℕ) :
    (g ^ b) ^ a = (g ^ a) ^ b := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Recovering a discrete logarithm breaks modular Diffie–Hellman key exchange:
if an adversary recovers `r` satisfying `g ^ r = g ^ a` in `ZMod p`, then `(g ^ b) ^ r` equals
the shared secret `(g ^ a) ^ b` (Section 2.2.2, `main.tex:500-502`). -/
theorem diffieHellman_key_recovery_of_dlog {p : ℕ} (g : ZMod p) {a b r : ℕ}
    (hr : g ^ r = g ^ a) :
    (g ^ b) ^ r = (g ^ a) ^ b := by
  rw [← pow_mul, mul_comm, pow_mul, hr]

/-- Hardness of Computational Diffie–Hellman implies hardness of the Discrete Logarithm Problem
in any prime-order group family; contrapositively, solving DLP breaks CDH
(Section 2.2.2, `main.tex:500-502`). -/
theorem cdh_implies_discreteLog {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.CDH setup) : F.DiscreteLog setup :=
  h.discreteLog

/-- Hardness of Decisional Diffie–Hellman implies hardness of the Discrete Logarithm Problem
when group orders grow super-polynomially (Section 2.2.2, `main.tex:500-502`). -/
theorem ddh_implies_discreteLog {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : NNReal)) :
    F.DiscreteLog setup :=
  hDDH.discreteLog hm0 hm hinv

/-- Short Weierstrass curve `y² = x³ + ax + b` over `ZMod p` (Section 2.2.2, `main.tex:502`). -/
def shortWeierstrass {p : ℕ} (a b : ZMod p) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- Coefficient `a₁` of `shortWeierstrass a b` is `0`. -/
@[simp]
theorem shortWeierstrass_a₁ {p : ℕ} (a b : ZMod p) : (shortWeierstrass a b).a₁ = 0 := by
  unfold shortWeierstrass
  rfl

/-- Coefficient `a₂` of `shortWeierstrass a b` is `0`. -/
@[simp]
theorem shortWeierstrass_a₂ {p : ℕ} (a b : ZMod p) : (shortWeierstrass a b).a₂ = 0 := by
  unfold shortWeierstrass
  rfl

/-- Coefficient `a₃` of `shortWeierstrass a b` is `0`. -/
@[simp]
theorem shortWeierstrass_a₃ {p : ℕ} (a b : ZMod p) : (shortWeierstrass a b).a₃ = 0 := by
  unfold shortWeierstrass
  rfl

/-- Coefficient `a₄` of `shortWeierstrass a b` is `a`. -/
@[simp]
theorem shortWeierstrass_a₄ {p : ℕ} (a b : ZMod p) : (shortWeierstrass a b).a₄ = a := by
  unfold shortWeierstrass
  rfl

/-- Coefficient `a₆` of `shortWeierstrass a b` is `b`. -/
@[simp]
theorem shortWeierstrass_a₆ {p : ℕ} (a b : ZMod p) : (shortWeierstrass a b).a₆ = b := by
  unfold shortWeierstrass
  rfl

/-- Affine equation characterization: `(x, y)` lies on `shortWeierstrass a b` iff
`y² = x³ + ax + b` in `ZMod p` (Section 2.2.2, `main.tex:502`). -/
theorem shortWeierstrass_equation_iff {p : ℕ} (a b x y : ZMod p) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortWeierstrass_a₁, shortWeierstrass_a₂, shortWeierstrass_a₃, shortWeierstrass_a₄,
    shortWeierstrass_a₆, zero_mul, add_zero]

/-- Discriminant formula for the short Weierstrass curve `y² = x³ + ax + b` over `ZMod p`:
`Δ = -16 * (4 * a³ + 27 * b²)` (Section 2.2.2, `main.tex:502`). -/
theorem shortWeierstrass_discriminant {p : ℕ} (a b : ZMod p) :
    (shortWeierstrass a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, shortWeierstrass_a₁, shortWeierstrass_a₂, shortWeierstrass_a₃,
    shortWeierstrass_a₄, shortWeierstrass_a₆]
  ring

/-- Non-singularity criterion for Elliptic Curve Cryptography over `ZMod p` (for any odd prime `p`):
the short Weierstrass curve `y² = x³ + ax + b` is elliptic (`IsElliptic`) if and only if
`4 * a³ + 27 * b² ≠ 0` in `ZMod p` (Section 2.2.2, `main.tex:502`). -/
theorem shortWeierstrass_isElliptic_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) :
    (shortWeierstrass a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortWeierstrass_discriminant]
  have h16 : (-16 : ZMod p) ≠ 0 := by
    intro h
    have h16_eq : (16 : ZMod p) = 0 := by
      have := congrArg Neg.neg h
      simpa using this
    have hdvd : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp (by simpa using h16_eq)
    have hprime : p.Prime := Fact.out
    have h2 : p ∣ 2 := hprime.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using hdvd)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h2)
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h0 => mul_ne_zero h16 h0⟩

/-- Elliptic-curve Diffie–Hellman (ECDH) shared-secret agreement on any short Weierstrass elliptic
curve over `ZMod p`: for any curve point `P` and private scalars `k₁, k₂ : ℕ`,
`k₂ • (k₁ • P) = k₁ • (k₂ • P)` (Section 2.2.2, `main.tex:502`). -/
theorem ecc_diffieHellman_shared_secret {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (P : (shortWeierstrass a b).toAffine.Point) (k₁ k₂ : ℕ) :
    k₂ • (k₁ • P) = k₁ • (k₂ • P) := by
  rw [← mul_nsmul', ← mul_nsmul', mul_comm]

/-- Non-vacuity witness for prime-field ECC: over `ZMod 23`, the curve `y² = x³ + x + 1` satisfies
`4a³ + 27b² ≠ 0`, is elliptic, and carries a non-zero affine point `P = (0, 1) ≠ Θ` with
`P + P ≠ 0`. -/
theorem ecc_nonvacuity_example :
    let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
    (shortWeierstrass (p := 23) 1 1).IsElliptic ∧
    ∃ P : (shortWeierstrass (p := 23) 1 1).toAffine.Point,
      P ≠ 0 ∧ P + P ≠ 0 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hcond : (4 * (1 : ZMod 23) ^ 3 + 27 * (1 : ZMod 23) ^ 2) ≠ 0 := by decide
  have hEll : (shortWeierstrass (p := 23) 1 1).IsElliptic :=
    (shortWeierstrass_isElliptic_iff (p := 23) (by decide) 1 1).mpr hcond
  have heq : (shortWeierstrass (p := 23) 1 1).toAffine.Equation 0 1 := by
    rw [shortWeierstrass_equation_iff]
    decide
  have hns : (shortWeierstrass (p := 23) 1 1).toAffine.Nonsingular 0 1 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨hEll, WeierstrassCurve.Affine.Point.some 0 1 hns, ?_, ?_⟩
  · intro h
    cases h
  · intro h2
    have hroot : (shortWeierstrass (p := 23) 1 1).twoTorsionPolynomial.toPoly.IsRoot 0 :=
      WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hns h2
    rw [Polynomial.IsRoot, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial] at hroot
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      shortWeierstrass_a₁, shortWeierstrass_a₂, shortWeierstrass_a₃, shortWeierstrass_a₄,
      shortWeierstrass_a₆] at hroot
    have h4 : (4 : ZMod 23) ≠ 0 := by decide
    apply h4
    simpa using hroot

end Papers.arxiv_1804_00200

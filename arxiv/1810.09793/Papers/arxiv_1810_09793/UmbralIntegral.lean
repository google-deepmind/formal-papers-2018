module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multi-Variate Umbral Calculus via Integral Transforms

Core definitions and factorization lemma from Section 2 of
*Operational Methods in the Study of Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`,
`umbral-SJ-BDDLP-arXivV2.tex`).

## Main declarations

- `genMonomial`, `genVar`, `genMonomial_eq_prod_support`: generalized monomials `𝒜^α` in the group
  algebra `AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)` (Definition 1, L210–239).
- `uVar`, `vVar`, `xVar`: variable constructors for a partitioned alphabet `𝒰 ⊕ 𝒱 ⊕ 𝒳`.
- `IsNotNonposInt`, `IsAdmissibleExp`, `InUmbralDomain`, `InUmbralPSDomain`: pole-avoiding
  admissibility and domain of the formal integration operator `Î` (Definition 2, Eq. (10)).
- `umbralMonomialWeight`, `umbralInt`, `umbralEval`, `umbralIntPS`, `umbralEvalPS`,
  `umbralIntSeries`: formal integration operator `Î` on generalized polynomials, formal power
  series, and summable series, with Euler Gamma integral bridge
  `umbralMonomialWeight_eq_prod_GammaIntegral`.
- `umbralInt_mul_disjoint`, `umbralIntPS_mul_disjoint`, `umbralIntSeries_mul_disjoint`,
  `umbralIntSeries_mul_disjoint_complex`: multiplicativity on disjoint subalphabets
  (Lemma 1).

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 2, Definition 1, Definition 2 (Eqs. (10)–(11)),
  non-semigroup remark, and Lemma 1.

## Formalization notes

- In Section 2 (Eq. (12)), `Î(v^β) = 1 / Γ(β)` requires `β ≠ 0` since `v^0 = 1` has empty
  support and maps to `1` rather than `1 / Γ(0) = 0` (`umbralEval_vVar_zero_ne_inv_Gamma_zero`).
-/

public section

namespace Papers.arxiv_1810_09793

open scoped BigOperators

/-! ### Generalized Monomials and Group Algebra (Definition 1, L210–239) -/

/-- A generalized monomial `𝒜^α` in the `ℂ`-group algebra `AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)`
associated to a finitely supported complex exponent `α : 𝒜 →₀ ℂ`. -/
noncomputable def genMonomial {𝒜 : Type*} (α : 𝒜 →₀ ℂ) : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ) :=
  AddMonoidAlgebra.single α (1 : ℂ)

theorem genMonomial_def {𝒜 : Type*} (α : 𝒜 →₀ ℂ) :
    genMonomial α = AddMonoidAlgebra.single α (1 : ℂ) := by rfl

@[simp]
theorem genMonomial_zero {𝒜 : Type*} : genMonomial (0 : 𝒜 →₀ ℂ) = 1 := by
  rw [genMonomial_def]; rfl

@[simp]
theorem genMonomial_mul {𝒜 : Type*} (α β : 𝒜 →₀ ℂ) :
    genMonomial α * genMonomial β = genMonomial (α + β) := by
  simp [genMonomial_def, AddMonoidAlgebra.single_mul_single]

/-- A single formal variable `a` raised to a complex exponent `z` in
`AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)`. -/
noncomputable def genVar {𝒜 : Type*} (a : 𝒜) (z : ℂ) : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ) :=
  genMonomial (Finsupp.single a z)

theorem genVar_def {𝒜 : Type*} (a : 𝒜) (z : ℂ) :
    genVar a z = genMonomial (Finsupp.single a z) := by rfl

@[simp]
theorem genVar_zero {𝒜 : Type*} (a : 𝒜) : genVar a 0 = 1 := by
  simp [genVar_def]

@[simp]
theorem genVar_mul_genVar {𝒜 : Type*} (a : 𝒜) (z w : ℂ) :
    genVar a z * genVar a w = genVar a (z + w) := by
  simp [genVar_def, Finsupp.single_add]

@[simp]
theorem genVar_pow {𝒜 : Type*} (a : 𝒜) (z : ℂ) (n : ℕ) :
    genVar a z ^ n = genVar a ((n : ℂ) * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, genVar_mul_genVar]
    congr 1
    push_cast
    ring

/-- Multi-index factorization `𝒜^α = ∏_{a ∈ supp(α)} a^{α(a)}` (L235). -/
theorem genMonomial_eq_prod_support {𝒜 : Type*} (α : 𝒜 →₀ ℂ) :
    genMonomial α = ∏ a ∈ α.support, genVar a (α a) := by
  classical
  have hsum : α = ∑ a ∈ α.support, Finsupp.single a (α a) := (Finsupp.sum_single α).symm
  conv_lhs => rw [hsum]
  induction α.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← genMonomial_mul, Finset.prod_insert ha, ← ih, genVar_def]

/-! ### Partitioned Alphabets and the Formal Integration Operator `Î` (Definition 2) -/

/-- Formal variable `u^z` for `u ∈ 𝒰` in a partitioned alphabet `𝒰 ⊕ 𝒱 ⊕ 𝒳`. -/
noncomputable def uVar {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z : ℂ) :
    AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :=
  genVar (Sum.inl u) z

theorem uVar_def {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z : ℂ) :
    uVar (𝒱 := 𝒱) (𝒳 := 𝒳) u z = genVar (Sum.inl u) z := by rfl

/-- Formal variable `v^z` for `v ∈ 𝒱` in a partitioned alphabet `𝒰 ⊕ 𝒱 ⊕ 𝒳`. -/
noncomputable def vVar {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z : ℂ) :
    AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :=
  genVar (Sum.inr (Sum.inl v)) z

theorem vVar_def {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z : ℂ) :
    vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v z = genVar (Sum.inr (Sum.inl v)) z := by rfl

/-- Formal variable `x^z` for `x ∈ 𝒳` in a partitioned alphabet `𝒰 ⊕ 𝒱 ⊕ 𝒳`. -/
noncomputable def xVar {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z : ℂ) :
    AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :=
  genVar (Sum.inr (Sum.inr x)) z

theorem xVar_def {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z : ℂ) :
    xVar (𝒰 := 𝒰) (𝒱 := 𝒱) x z = genVar (Sum.inr (Sum.inr x)) z := by rfl

@[simp]
theorem uVar_zero {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) : uVar (𝒱 := 𝒱) (𝒳 := 𝒳) u 0 = 1 := by
  simp [uVar_def]

@[simp]
theorem vVar_zero {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) : vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v 0 = 1 := by
  simp [vVar_def]

@[simp]
theorem xVar_zero {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) : xVar (𝒰 := 𝒰) (𝒱 := 𝒱) x 0 = 1 := by
  simp [xVar_def]

@[simp]
theorem uVar_mul_uVar {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z w : ℂ) :
    uVar (𝒱 := 𝒱) (𝒳 := 𝒳) u z * uVar u w = uVar u (z + w) := by
  simp [uVar_def]

@[simp]
theorem vVar_mul_vVar {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z w : ℂ) :
    vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v z * vVar v w = vVar v (z + w) := by
  simp [vVar_def]

@[simp]
theorem xVar_mul_xVar {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z w : ℂ) :
    xVar (𝒰 := 𝒰) (𝒱 := 𝒱) x z * xVar x w = xVar x (z + w) := by
  simp [xVar_def]

@[simp]
theorem uVar_pow {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z : ℂ) (n : ℕ) :
    uVar (𝒱 := 𝒱) (𝒳 := 𝒳) u z ^ n = uVar u ((n : ℂ) * z) := by
  simp [uVar_def]

@[simp]
theorem vVar_pow {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z : ℂ) (n : ℕ) :
    vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v z ^ n = vVar v ((n : ℂ) * z) := by
  simp [vVar_def]

@[simp]
theorem xVar_pow {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z : ℂ) (n : ℕ) :
    xVar (𝒰 := 𝒰) (𝒱 := 𝒱) x z ^ n = xVar x ((n : ℂ) * z) := by
  simp [xVar_def]

/-- Predicate asserting `z ∈ ℂ \ ℤ_{≤ 0}` (not a pole of the Gamma function). -/
def IsNotNonposInt (z : ℂ) : Prop :=
  ∀ n : ℕ, z ≠ -(n : ℂ)

@[simp]
theorem isNotNonposInt_iff (z : ℂ) : IsNotNonposInt z ↔ ∀ n : ℕ, z ≠ -(n : ℂ) := by rfl

theorem isNotNonposInt_ne_zero {z : ℂ} (hz : IsNotNonposInt z) : z ≠ 0 := by
  simpa using hz 0

theorem isNotNonposInt_Gamma_ne_zero {z : ℂ} (hz : IsNotNonposInt z) :
    Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero hz

theorem isNotNonposInt_add_nat {z : ℂ} (hz : IsNotNonposInt z) (k : ℕ) :
    IsNotNonposInt (z + (k : ℂ)) := by
  intro n h
  apply hz (n + k)
  push_cast
  linear_combination h

theorem isNotNonposInt_of_re_pos {z : ℂ} (hz : 0 < z.re) : IsNotNonposInt z := by
  intro n h
  have hre : z.re = -(n : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem isNotNonposInt_nat_add_one (n : ℕ) : IsNotNonposInt ((n : ℂ) + 1) :=
  isNotNonposInt_of_re_pos (by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity)

theorem isNotNonposInt_sub_half (n : ℤ) : IsNotNonposInt ((n : ℂ) - 1 / 2) := by
  intro k h
  have hre : (n : ℝ) - 1 / 2 = -(k : ℝ) := by
    have := congrArg Complex.re h
    simpa using this
  have h2 : (2 * n + 2 * (k : ℤ) : ℤ) = 1 := by
    have : ((2 * n + 2 * (k : ℤ) : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Admissibility of an exponent `α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ` for `Î`: every `u ∈ supp(α) ∩ 𝒰` has
`α(u) ∈ ℂ \ ℤ_{≤ 0}` (Eq. (10)). -/
def IsAdmissibleExp {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) : Prop :=
  ∀ u : 𝒰, α (Sum.inl u) ≠ 0 → IsNotNonposInt (α (Sum.inl u))

@[simp]
theorem isAdmissibleExp_iff {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :
    IsAdmissibleExp α ↔ ∀ u : 𝒰, α (Sum.inl u) ≠ 0 → IsNotNonposInt (α (Sum.inl u)) := by rfl

/-- Domain of `Î` on generalized polynomials (Eq. (10)). -/
def InUmbralDomain {𝒰 𝒱 𝒳 : Type*} (P : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) : Prop :=
  ∀ α ∈ P.coeff.support, IsAdmissibleExp α

@[simp]
theorem inUmbralDomain_iff {𝒰 𝒱 𝒳 : Type*} (P : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) :
    InUmbralDomain P ↔ ∀ α ∈ P.coeff.support, IsAdmissibleExp α := by rfl

/-- Domain of `Î` on formal power series in `λ` over generalized polynomials (Eq. (10)). -/
def InUmbralPSDomain {𝒰 𝒱 𝒳 : Type*}
    (S : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ))) : Prop :=
  ∀ n : ℕ, InUmbralDomain (PowerSeries.coeff n S)

@[simp]
theorem inUmbralPSDomain_iff {𝒰 𝒱 𝒳 : Type*}
    (S : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ))) :
    InUmbralPSDomain S ↔ ∀ n : ℕ, InUmbralDomain (PowerSeries.coeff n S) := by rfl

private lemma eq_of_mem_support_single {α β : Type*} [Zero β] {a x : α} {b : β}
    (h : x ∈ (Finsupp.single a b).support) : x = a := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
  by_contra hne
  exact h (ite_eq_right (fun heq ↦ hne heq.symm))

/-- Non-semigroup property on `𝒰` noted in L276: `u^{-1/2}` is admissible while `(u^{-1/2})^2 =
u^{-1}` is not. -/
theorem uVar_neg_half_admissible_sq_not_admissible :
    InUmbralDomain (uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () (-(1 / 2 : ℂ))) ∧
    ¬ InUmbralDomain
      ((uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () (-(1 / 2 : ℂ))) ^ 2) := by
  constructor
  · rw [inUmbralDomain_iff]
    intro α hα u _
    rw [uVar_def, genVar_def, genMonomial_def, AddMonoidAlgebra.coeff_single] at hα
    have hαeq := eq_of_mem_support_single hα
    subst hαeq
    simpa [Finsupp.single_eq_same] using isNotNonposInt_sub_half 0
  · intro h
    rw [inUmbralDomain_iff] at h
    have hsq :
        (uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () (-(1 / 2 : ℂ))) ^ 2 =
          uVar () (-1 : ℂ) := by
      rw [uVar_pow]
      congr 1
      norm_num
    rw [hsq] at h
    have hmem :
        Finsupp.single (Sum.inl () : Unit ⊕ Empty ⊕ Empty) (-1 : ℂ) ∈
          (uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () (-1 : ℂ)).coeff.support := by
      rw [uVar_def, genVar_def, genMonomial_def, AddMonoidAlgebra.coeff_single,
        Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact one_ne_zero
    have hadm := h _ hmem () (by simp)
    exact hadm 1 (by simp)

/-- Restriction of an exponent `α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ` to the unintegrated variables `𝒳`. -/
noncomputable def xPart {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) : 𝒳 →₀ ℂ :=
  α.comapDomain (fun x ↦ Sum.inr (Sum.inr x)) (by
    intro x₁ _ x₂ _ h
    exact Sum.inr.inj (Sum.inr.inj h))

theorem xPart_def {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :
    xPart α = α.comapDomain (fun x ↦ Sum.inr (Sum.inr x)) (fun _ _ _ _ h ↦
      Sum.inr.inj (Sum.inr.inj h)) := by rfl

@[simp]
theorem xPart_apply {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) (x : 𝒳) :
    xPart α x = α (Sum.inr (Sum.inr x)) := by rfl

@[simp]
theorem xPart_zero {𝒰 𝒱 𝒳 : Type*} : xPart (0 : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) = 0 := by
  ext x; simp

@[simp]
theorem xPart_add {𝒰 𝒱 𝒳 : Type*} (α β : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :
    xPart (α + β) = xPart α + xPart β := by
  ext x; simp

@[simp]
theorem xPart_single_u {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z : ℂ) :
    xPart (Finsupp.single (Sum.inl u : 𝒰 ⊕ 𝒱 ⊕ 𝒳) z) = 0 := by
  ext x; simp

@[simp]
theorem xPart_single_v {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z : ℂ) :
    xPart (Finsupp.single (Sum.inr (Sum.inl v) : 𝒰 ⊕ 𝒱 ⊕ 𝒳) z) = 0 := by
  ext x; simp

@[simp]
theorem xPart_single_x {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z : ℂ) :
    xPart (Finsupp.single (Sum.inr (Sum.inr x) : 𝒰 ⊕ 𝒱 ⊕ 𝒳) z) = Finsupp.single x z := by
  ext y
  by_cases h : x = y <;> simp [h]

/-- Scalar weight assigned by `Î` to a generalized monomial `𝒜^α`: product of `Γ(α(u))` over
`u ∈ supp(α) ∩ 𝒰` and `Γ(α(v))⁻¹` over `v ∈ supp(α) ∩ 𝒱` (Definition 2, Eq. (11)). -/
noncomputable def umbralMonomialWeight {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) : ℂ :=
  ∏ a ∈ α.support, match a with
    | Sum.inl _ => Complex.Gamma (α a)
    | Sum.inr (Sum.inl _) => (Complex.Gamma (α a))⁻¹
    | Sum.inr (Sum.inr _) => 1

theorem umbralMonomialWeight_def {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :
    umbralMonomialWeight α =
      ∏ a ∈ α.support, match a with
        | Sum.inl _ => Complex.Gamma (α a)
        | Sum.inr (Sum.inl _) => (Complex.Gamma (α a))⁻¹
        | Sum.inr (Sum.inr _) => 1 := by rfl

@[simp]
theorem umbralMonomialWeight_zero {𝒰 𝒱 𝒳 : Type*} :
    umbralMonomialWeight (0 : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) = 1 := by
  simp [umbralMonomialWeight_def]

private lemma finsupp_support_single_eq {α : Type*} (a : α) {z : ℂ} (hz : z ≠ 0) :
    (Finsupp.single a z).support = {a} := by
  classical
  ext x
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
  by_cases h : a = x
  · subst h; simp [hz]
  · simp [h, Ne.symm h]

theorem umbralMonomialWeight_single_u {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z : ℂ) :
    umbralMonomialWeight (Finsupp.single (Sum.inl u : 𝒰 ⊕ 𝒱 ⊕ 𝒳) z) =
      if z = 0 then 1 else Complex.Gamma z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [umbralMonomialWeight_def, finsupp_support_single_eq _ hz]
    simp [hz]

theorem umbralMonomialWeight_single_v {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z : ℂ) :
    umbralMonomialWeight (Finsupp.single (Sum.inr (Sum.inl v) : 𝒰 ⊕ 𝒱 ⊕ 𝒳) z) =
      if z = 0 then 1 else (Complex.Gamma z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [umbralMonomialWeight_def, finsupp_support_single_eq _ hz]
    simp [hz]

@[simp]
theorem umbralMonomialWeight_single_x {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z : ℂ) :
    umbralMonomialWeight (Finsupp.single (Sum.inr (Sum.inr x) : 𝒰 ⊕ 𝒱 ⊕ 𝒳) z) = 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [umbralMonomialWeight_def, finsupp_support_single_eq _ hz]
    simp

/-- Bridge to the Euler Gamma integral (Eq. (4), Eq. (11)): when every `u`-exponent in
`supp(α) ∩ 𝒰` has positive real part, the `𝒰`-contribution to `umbralMonomialWeight α` is the
product of improper integrals `∫_0^∞ exp(-t) t^{α(u)-1} dt`. -/
theorem umbralMonomialWeight_eq_prod_GammaIntegral {𝒰 𝒱 𝒳 : Type*}
    (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)
    (hre : ∀ u : 𝒰, Sum.inl u ∈ α.support → 0 < (α (Sum.inl u)).re) :
    umbralMonomialWeight α =
      ∏ a ∈ α.support, match a with
        | Sum.inl _ => Complex.GammaIntegral (α a)
        | Sum.inr (Sum.inl _) => (Complex.Gamma (α a))⁻¹
        | Sum.inr (Sum.inr _) => 1 := by
  rw [umbralMonomialWeight_def]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  cases a with
  | inl u => exact Complex.Gamma_eq_integral (hre u ha)
  | inr b => cases b <;> rfl

/-- Multiplicativity of `umbralMonomialWeight` on exponents with disjoint supports. -/
theorem umbralMonomialWeight_add_of_disjoint {𝒰 𝒱 𝒳 : Type*}
    {α β : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ} (h : Disjoint α.support β.support) :
    umbralMonomialWeight (α + β) = umbralMonomialWeight α * umbralMonomialWeight β := by
  classical
  rw [umbralMonomialWeight_def, umbralMonomialWeight_def, umbralMonomialWeight_def,
    Finsupp.support_add_eq h, Finset.prod_union h]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hβ : β a = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h ha)
    cases a with
    | inl _ => simp [hβ]
    | inr b => cases b <;> simp [hβ]
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hα : α a = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp h ha)
    cases a with
    | inl _ => simp [hα]
    | inr b => cases b <;> simp [hα]

private def coeffLM {G : Type*} : AddMonoidAlgebra ℂ G →ₗ[ℂ] (G →₀ ℂ) where
  toFun P := P.coeff
  map_add' := AddMonoidAlgebra.coeff_add
  map_smul' c P := by
    ext g
    simp

/-- The formal integration operator `Î` on generalized polynomials (Definition 2, Eqs. (10)–(11)),
mapping `AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)` linearly into `AddMonoidAlgebra ℂ (𝒳 →₀ ℂ)`. -/
noncomputable def umbralInt {𝒰 𝒱 𝒳 : Type*} :
    AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) →ₗ[ℂ] AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) :=
  (Finsupp.linearCombination ℂ fun α ↦
    AddMonoidAlgebra.single (xPart α) (umbralMonomialWeight α)) ∘ₗ coeffLM

theorem umbralInt_def {𝒰 𝒱 𝒳 : Type*} (P : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) :
    umbralInt P =
      Finsupp.linearCombination ℂ
        (fun α ↦ AddMonoidAlgebra.single (xPart α) (umbralMonomialWeight α)) P.coeff := by rfl

@[simp]
theorem umbralInt_single {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) (c : ℂ) :
    umbralInt (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single (xPart α) (c * umbralMonomialWeight α) := by
  rw [umbralInt_def, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    AddMonoidAlgebra.smul_single, smul_eq_mul]

@[simp]
theorem umbralInt_genMonomial {𝒰 𝒱 𝒳 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ) :
    umbralInt (genMonomial α) = umbralMonomialWeight α • genMonomial (xPart α) := by
  rw [genMonomial_def, umbralInt_single, one_mul, genMonomial_def,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp]
theorem umbralInt_one {𝒰 𝒱 𝒳 : Type*} :
    umbralInt (1 : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) = 1 := by
  rw [← genMonomial_zero, umbralInt_genMonomial, umbralMonomialWeight_zero, xPart_zero,
    genMonomial_zero, one_smul]

theorem umbralInt_uVar {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) (z : ℂ) :
    umbralInt (uVar (𝒱 := 𝒱) (𝒳 := 𝒳) u z) =
      (if z = 0 then (1 : ℂ) else Complex.Gamma z) • (1 : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ)) := by
  rw [uVar_def, genVar_def, umbralInt_genMonomial, umbralMonomialWeight_single_u, xPart_single_u,
    genMonomial_zero]

theorem umbralInt_uVar_of_ne_zero {𝒰 𝒱 𝒳 : Type*} (u : 𝒰) {z : ℂ} (hz : z ≠ 0) :
    umbralInt (uVar (𝒱 := 𝒱) (𝒳 := 𝒳) u z) =
      Complex.Gamma z • (1 : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ)) := by
  rw [umbralInt_uVar, ite_eq_right (fun h ↦ (hz h).elim)]

theorem umbralInt_vVar {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) (z : ℂ) :
    umbralInt (vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v z) =
      (if z = 0 then (1 : ℂ) else (Complex.Gamma z)⁻¹) • (1 : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ)) := by
  rw [vVar_def, genVar_def, umbralInt_genMonomial, umbralMonomialWeight_single_v, xPart_single_v,
    genMonomial_zero]

theorem umbralInt_vVar_of_ne_zero {𝒰 𝒱 𝒳 : Type*} (v : 𝒱) {z : ℂ} (hz : z ≠ 0) :
    umbralInt (vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v z) =
      (Complex.Gamma z)⁻¹ • (1 : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ)) := by
  rw [umbralInt_vVar, ite_eq_right (fun h ↦ (hz h).elim)]

@[simp]
theorem umbralInt_xVar {𝒰 𝒱 𝒳 : Type*} (x : 𝒳) (z : ℂ) :
    umbralInt (xVar (𝒰 := 𝒰) (𝒱 := 𝒱) x z) = genVar x z := by
  rw [xVar_def, genVar_def, umbralInt_genMonomial, umbralMonomialWeight_single_x, xPart_single_x,
    one_smul, genVar_def]

/-- Canonical `ℂ`-algebra evaluation `AddMonoidAlgebra ℂ (Empty →₀ ℂ) →ₐ[ℂ] ℂ`. -/
noncomputable def emptyAlgHom : AddMonoidAlgebra ℂ (Empty →₀ ℂ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Empty →₀ ℂ) (1 : Multiplicative (Empty →₀ ℂ) →* ℂ)

@[simp]
theorem emptyAlgHom_single (α : Empty →₀ ℂ) (c : ℂ) :
    emptyAlgHom (AddMonoidAlgebra.single α c) = c := by
  simp [emptyAlgHom]

/-- Scalar evaluation of `Î` when `𝒳 = Empty`, landing directly in `ℂ`. -/
noncomputable def umbralEval {𝒰 𝒱 : Type*} :
    AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ) →ₗ[ℂ] ℂ :=
  emptyAlgHom.toLinearMap ∘ₗ umbralInt

theorem umbralEval_def {𝒰 𝒱 : Type*} (P : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ)) :
    umbralEval P = emptyAlgHom (umbralInt P) := by rfl

@[simp]
theorem umbralEval_genMonomial {𝒰 𝒱 : Type*} (α : (𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ) :
    umbralEval (genMonomial α) = umbralMonomialWeight α := by
  rw [umbralEval_def, umbralInt_genMonomial, map_smul,
    show xPart α = 0 from Subsingleton.elim _ _, genMonomial_zero, map_one, smul_eq_mul, mul_one]

@[simp]
theorem umbralEval_one {𝒰 𝒱 : Type*} :
    umbralEval (1 : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ)) = 1 := by
  rw [← genMonomial_zero, umbralEval_genMonomial, umbralMonomialWeight_zero]

theorem umbralEval_uVar {𝒰 𝒱 : Type*} (u : 𝒰) {z : ℂ} (hz : z ≠ 0) :
    umbralEval (uVar (𝒱 := 𝒱) (𝒳 := Empty) u z) = Complex.Gamma z := by
  rw [uVar_def, genVar_def, umbralEval_genMonomial, umbralMonomialWeight_single_u,
    ite_eq_right (fun h ↦ (hz h).elim)]

theorem umbralEval_vVar {𝒰 𝒱 : Type*} (v : 𝒱) {z : ℂ} (hz : z ≠ 0) :
    umbralEval (vVar (𝒰 := 𝒰) (𝒳 := Empty) v z) = (Complex.Gamma z)⁻¹ := by
  rw [vVar_def, genVar_def, umbralEval_genMonomial, umbralMonomialWeight_single_v,
    ite_eq_right (fun h ↦ (hz h).elim)]

/-- Note on L319: at `β = 0`, `v^0 = 1` has empty support so `Î(v^0) = 1 ≠ 0 = 1 / Γ(0)`. -/
theorem umbralEval_vVar_zero_ne_inv_Gamma_zero :
    umbralEval (vVar (𝒰 := Empty) (𝒱 := Unit) (𝒳 := Empty) () 0) ≠ (Complex.Gamma 0)⁻¹ := by
  simp [Complex.Gamma_zero]

/-- Coefficientwise lift of `Î` to formal power series in `λ` (Definition 2, Eqs. (10)–(11)). -/
noncomputable def umbralIntPS {𝒰 𝒱 𝒳 : Type*} :
    PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) →ₗ[ℂ]
      PowerSeries (AddMonoidAlgebra ℂ (𝒳 →₀ ℂ)) where
  toFun S := PowerSeries.mk fun n ↦ umbralInt (PowerSeries.coeff n S)
  map_add' S₁ S₂ := by ext n; simp
  map_smul' c S := by ext n; simp

@[simp]
theorem coeff_umbralIntPS {𝒰 𝒱 𝒳 : Type*}
    (S : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ))) (n : ℕ) :
    PowerSeries.coeff n (umbralIntPS S) = umbralInt (PowerSeries.coeff n S) := by
  simp [umbralIntPS]

/-- Scalar formal power series lift of `Î` when `𝒳 = Empty`, landing in `PowerSeries ℂ`. -/
noncomputable def umbralEvalPS {𝒰 𝒱 : Type*} :
    PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ)) →ₗ[ℂ] PowerSeries ℂ where
  toFun S := PowerSeries.mk fun n ↦ umbralEval (PowerSeries.coeff n S)
  map_add' S₁ S₂ := by ext n; simp
  map_smul' c S := by ext n; simp

@[simp]
theorem coeff_umbralEvalPS {𝒰 𝒱 : Type*}
    (S : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ))) (n : ℕ) :
    PowerSeries.coeff n (umbralEvalPS S) = umbralEval (PowerSeries.coeff n S) := by
  simp [umbralEvalPS]

/-- Indexed-series extension of `Î` into a topological `ℂ`-algebra `R` equipped with an evaluation
`ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] R` (L270). -/
noncomputable def umbralIntSeries {𝒰 𝒱 𝒳 ι R : Type*} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace R] (ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] R)
    (f : ι → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) : R :=
  ∑' i, ψ (umbralInt (f i))

theorem umbralIntSeries_def {𝒰 𝒱 𝒳 ι R : Type*} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace R] (ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] R)
    (f : ι → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) :
    umbralIntSeries ψ f = ∑' i, ψ (umbralInt (f i)) := by rfl

/-- Domain condition for `umbralIntSeries`: every summand is admissible and the image family is
summable in `R` (L270). -/
def InUmbralSeriesDomain {𝒰 𝒱 𝒳 ι R : Type*} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace R] (ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] R)
    (f : ι → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) : Prop :=
  (∀ i, InUmbralDomain (f i)) ∧ Summable (fun i ↦ ψ (umbralInt (f i)))

@[simp]
theorem inUmbralSeriesDomain_iff {𝒰 𝒱 𝒳 ι R : Type*} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace R] (ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] R)
    (f : ι → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) :
    InUmbralSeriesDomain ψ f ↔
      (∀ i, InUmbralDomain (f i)) ∧ Summable (fun i ↦ ψ (umbralInt (f i))) := by rfl

/-! ### Factorization Lemma (Lemma 1) -/

/-- A generalized polynomial is supported on a subalphabet predicate `P : 𝒜 → Prop` if every
variable appearing in every monomial of its support satisfies `P`. -/
def SupportedOn {𝒜 : Type*} (P : 𝒜 → Prop) (S : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)) : Prop :=
  ∀ α ∈ S.coeff.support, ∀ a ∈ α.support, P a

@[simp]
theorem supportedOn_iff {𝒜 : Type*} (P : 𝒜 → Prop) (S : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)) :
    SupportedOn P S ↔ ∀ α ∈ S.coeff.support, ∀ a ∈ α.support, P a := by rfl

theorem supportedOn_single {𝒜 : Type*} {P : 𝒜 → Prop} {α : 𝒜 →₀ ℂ} {c : ℂ}
    (h : ∀ a ∈ α.support, P a) : SupportedOn P (AddMonoidAlgebra.single α c) := by
  rw [supportedOn_iff]
  intro β hβ
  rw [AddMonoidAlgebra.coeff_single] at hβ
  have hβα := eq_of_mem_support_single hβ
  subst hβα
  exact h

theorem supportedOn_genMonomial {𝒜 : Type*} {P : 𝒜 → Prop} {α : 𝒜 →₀ ℂ}
    (h : ∀ a ∈ α.support, P a) : SupportedOn P (genMonomial α) :=
  supportedOn_single h

theorem supportedOn_zero {𝒜 : Type*} (P : 𝒜 → Prop) :
    SupportedOn P (0 : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)) := by
  rw [supportedOn_iff]
  intro α hα; simp at hα

theorem supportedOn_one {𝒜 : Type*} (P : 𝒜 → Prop) :
    SupportedOn P (1 : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)) :=
  supportedOn_genMonomial (by intro a ha; simp at ha)

theorem supportedOn_add {𝒜 : Type*} {P : 𝒜 → Prop} {S₁ S₂ : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)}
    (h₁ : SupportedOn P S₁) (h₂ : SupportedOn P S₂) : SupportedOn P (S₁ + S₂) := by
  classical
  rw [supportedOn_iff] at h₁ h₂ ⊢
  intro α hα a ha
  rw [AddMonoidAlgebra.coeff_add] at hα
  rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
  · exact h₁ α h a ha
  · exact h₂ α h a ha

theorem supportedOn_smul {𝒜 : Type*} {P : 𝒜 → Prop} (c : ℂ) {S : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)}
    (h : SupportedOn P S) : SupportedOn P (c • S) := by
  rw [supportedOn_iff] at h ⊢
  intro α hα a ha
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hα
  exact h α (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hα)) a ha

private lemma addMonoidAlgebra_sum_single {𝒜 : Type*} (S : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)) :
    S = ∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α) := by
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp_rw [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single S.coeff).symm

private lemma mem_support_finset_sum_exists {ι G : Type*} (s : Finset ι) (f : ι → G →₀ ℂ)
    {g : G} (hg : g ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, g ∈ (f i).support := by
  rw [Finsupp.mem_support_iff] at hg
  have hsum : (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g := map_sum (Finsupp.applyAddHom g) f s
  rw [hsum] at hg
  rcases Finset.exists_ne_zero_of_sum_ne_zero hg with ⟨i, hi, hne⟩
  exact ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩

private lemma mem_support_mul_exists {𝒜 : Type*} {S₁ S₂ : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)}
    {γ : 𝒜 →₀ ℂ} (hγ : γ ∈ (S₁ * S₂).coeff.support) :
    ∃ α ∈ S₁.coeff.support, ∃ β ∈ S₂.coeff.support, α + β = γ := by
  classical
  have hmul : S₁ * S₂ =
      ∑ α ∈ S₁.coeff.support, ∑ β ∈ S₂.coeff.support,
        AddMonoidAlgebra.single (α + β) (S₁.coeff α * S₂.coeff β) := by
    conv_lhs => rw [addMonoidAlgebra_sum_single S₁, addMonoidAlgebra_sum_single S₂,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [AddMonoidAlgebra.single_mul_single]
  rw [hmul, AddMonoidAlgebra.coeff_sum] at hγ
  rcases mem_support_finset_sum_exists _ _ hγ with ⟨α, hα, hγ'⟩
  rw [AddMonoidAlgebra.coeff_sum] at hγ'
  rcases mem_support_finset_sum_exists _ _ hγ' with ⟨β, hβ, hγ''⟩
  rw [AddMonoidAlgebra.coeff_single] at hγ''
  exact ⟨α, hα, β, hβ, (eq_of_mem_support_single hγ'').symm⟩

theorem supportedOn_mul {𝒜 : Type*} {P : 𝒜 → Prop} {S₁ S₂ : AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)}
    (h₁ : SupportedOn P S₁) (h₂ : SupportedOn P S₂) : SupportedOn P (S₁ * S₂) := by
  classical
  rw [supportedOn_iff] at h₁ h₂ ⊢
  intro γ hγ a ha
  rcases mem_support_mul_exists hγ with ⟨α, hα, β, hβ, rfl⟩
  rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
  · exact h₁ α hα a h
  · exact h₂ β hβ a h

/-- Admissibility is preserved under multiplication of generalized polynomials on disjoint
subalphabets. -/
theorem inUmbralDomain_mul_disjoint {𝒰 𝒱 𝒳 : Type*} {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    {S₁ S₂ : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)}
    (hP₁ : SupportedOn P S₁) (hP₂ : SupportedOn (fun a ↦ ¬ P a) S₂)
    (h₁ : InUmbralDomain S₁) (h₂ : InUmbralDomain S₂) :
    InUmbralDomain (S₁ * S₂) := by
  rw [inUmbralDomain_iff] at h₁ h₂ ⊢
  rw [supportedOn_iff] at hP₁ hP₂
  intro γ hγ u hu
  rcases mem_support_mul_exists hγ with ⟨α, hα, β, hβ, rfl⟩
  by_cases hαu : α (Sum.inl u) = 0
  · have hβu : β (Sum.inl u) ≠ 0 := by simpa [hαu] using hu
    simpa [hαu] using h₂ β hβ u hβu
  · have hβu : β (Sum.inl u) = 0 := by
      by_contra hne
      exact hP₂ β hβ (Sum.inl u) (Finsupp.mem_support_iff.mpr hne)
        (hP₁ α hα (Sum.inl u) (Finsupp.mem_support_iff.mpr hαu))
    simpa [hβu] using h₁ α hα u hαu

/-- Lemma 1 for finite generalized polynomials: if `S₁` and `S₂`
involve disjoint subalphabets, then `Î(S₁ * S₂) = Î(S₁) * Î(S₂)`. -/
theorem umbralInt_mul_disjoint {𝒰 𝒱 𝒳 : Type*} {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    {S₁ S₂ : AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)}
    (hP₁ : SupportedOn P S₁) (hP₂ : SupportedOn (fun a ↦ ¬ P a) S₂) :
    umbralInt (S₁ * S₂) = umbralInt S₁ * umbralInt S₂ := by
  classical
  rw [supportedOn_iff] at hP₁ hP₂
  have hS₁ := addMonoidAlgebra_sum_single S₁
  have hS₂ := addMonoidAlgebra_sum_single S₂
  conv_lhs => rw [hS₁, hS₂, Finset.sum_mul_sum, map_sum]
  conv_rhs => rw [hS₁, hS₂, map_sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hdisj : Disjoint α.support β.support := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact hP₂ β hβ a hb (hP₁ α hα a ha)
  rw [AddMonoidAlgebra.single_mul_single, umbralInt_single, umbralInt_single, umbralInt_single,
    AddMonoidAlgebra.single_mul_single, xPart_add, umbralMonomialWeight_add_of_disjoint hdisj]
  congr 1
  ring

/-- Lemma 1 for formal power series in `λ` over disjoint
subalphabets. -/
theorem umbralIntPS_mul_disjoint {𝒰 𝒱 𝒳 : Type*} {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    {S₁ S₂ : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ))}
    (hP₁ : ∀ n, SupportedOn P (PowerSeries.coeff n S₁))
    (hP₂ : ∀ n, SupportedOn (fun a ↦ ¬ P a) (PowerSeries.coeff n S₂)) :
    umbralIntPS (S₁ * S₂) = umbralIntPS S₁ * umbralIntPS S₂ := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_umbralIntPS, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    map_sum (umbralInt (𝒰 := 𝒰) (𝒱 := 𝒱) (𝒳 := 𝒳))]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_umbralIntPS, coeff_umbralIntPS]
  exact umbralInt_mul_disjoint (hP₁ p.1) (hP₂ p.2)

/-- Domain preservation for formal power series on disjoint subalphabets. -/
theorem inUmbralPSDomain_mul_disjoint {𝒰 𝒱 𝒳 : Type*} {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    {S₁ S₂ : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ))}
    (hP₁ : ∀ n, SupportedOn P (PowerSeries.coeff n S₁))
    (hP₂ : ∀ n, SupportedOn (fun a ↦ ¬ P a) (PowerSeries.coeff n S₂))
    (h₁ : InUmbralPSDomain S₁) (h₂ : InUmbralPSDomain S₂) :
    InUmbralPSDomain (S₁ * S₂) := by
  rw [inUmbralPSDomain_iff] at h₁ h₂ ⊢
  intro n
  rw [inUmbralDomain_iff]
  intro α hα
  rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum] at hα
  rcases mem_support_finset_sum_exists _ _ hα with ⟨p, _, hp⟩
  exact inUmbralDomain_mul_disjoint (hP₁ p.1) (hP₂ p.2) (h₁ p.1) (h₂ p.2) α hp

/-- Lemma 1 for summable series in a general Hausdorff topological
`ℂ`-algebra `R` (matching steps (1)–(5) of L300–308). -/
theorem umbralIntSeries_mul_disjoint {𝒰 𝒱 𝒳 I₁ I₂ R : Type*}
    [CommRing R] [Algebra ℂ R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    (ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] R)
    {f : I₁ → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)}
    {g : I₂ → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)}
    (hP₁ : ∀ i, SupportedOn P (f i))
    (hP₂ : ∀ j, SupportedOn (fun a ↦ ¬ P a) (g j))
    (hf : InUmbralSeriesDomain ψ f)
    (hg : InUmbralSeriesDomain ψ g)
    (hprod : Summable fun p : I₁ × I₂ ↦ ψ (umbralInt (f p.1 * g p.2))) :
    InUmbralSeriesDomain ψ (fun p : I₁ × I₂ ↦ f p.1 * g p.2) ∧
      umbralIntSeries ψ (fun p : I₁ × I₂ ↦ f p.1 * g p.2) =
        umbralIntSeries ψ f * umbralIntSeries ψ g := by
  have hmul : ∀ p : I₁ × I₂,
      ψ (umbralInt (f p.1 * g p.2)) = ψ (umbralInt (f p.1)) * ψ (umbralInt (g p.2)) := fun p ↦ by
    rw [umbralInt_mul_disjoint (hP₁ p.1) (hP₂ p.2), map_mul]
  refine ⟨⟨fun p ↦ inUmbralDomain_mul_disjoint (hP₁ p.1) (hP₂ p.2) (hf.1 p.1) (hg.1 p.2),
    hprod⟩, ?_⟩
  rw [umbralIntSeries_def, umbralIntSeries_def, umbralIntSeries_def]
  simp_rw [hmul]
  have hprod' : Summable fun p : I₁ × I₂ ↦ ψ (umbralInt (f p.1)) * ψ (umbralInt (g p.2)) := by
    simpa only [hmul] using hprod
  exact (hf.2.tsum_mul_tsum hg.2 hprod').symm

/-- Lemma 1 for `ℂ`-valued summable series: in `ℂ`, unconditional
summability implies absolute summability, so product summability follows automatically. -/
theorem umbralIntSeries_mul_disjoint_complex {𝒰 𝒱 𝒳 I₁ I₂ : Type*}
    {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    (ψ : AddMonoidAlgebra ℂ (𝒳 →₀ ℂ) →ₐ[ℂ] ℂ)
    {f : I₁ → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)}
    {g : I₂ → AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)}
    (hP₁ : ∀ i, SupportedOn P (f i))
    (hP₂ : ∀ j, SupportedOn (fun a ↦ ¬ P a) (g j))
    (hf : InUmbralSeriesDomain ψ f)
    (hg : InUmbralSeriesDomain ψ g) :
    InUmbralSeriesDomain ψ (fun p : I₁ × I₂ ↦ f p.1 * g p.2) ∧
      umbralIntSeries ψ (fun p : I₁ × I₂ ↦ f p.1 * g p.2) =
        umbralIntSeries ψ f * umbralIntSeries ψ g := by
  have hmul : ∀ p : I₁ × I₂,
      ψ (umbralInt (f p.1 * g p.2)) = ψ (umbralInt (f p.1)) * ψ (umbralInt (g p.2)) := fun p ↦ by
    rw [umbralInt_mul_disjoint (hP₁ p.1) (hP₂ p.2), map_mul]
  have hprod : Summable fun p : I₁ × I₂ ↦ ψ (umbralInt (f p.1 * g p.2)) := by
    simp_rw [hmul]
    exact summable_mul_of_summable_norm hf.2.norm hg.2.norm
  exact umbralIntSeries_mul_disjoint ψ hP₁ hP₂ hf hg hprod

end Papers.arxiv_1810_09793

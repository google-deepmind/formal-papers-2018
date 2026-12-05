module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu,
   "An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible
   systems", arXiv:1812.06214v4, https://arxiv.org/abs/1812.06214. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Power-Law Monomials and Linear Independence on the Positive Orthant

This module develops real-exponent power-law monomials
$\mathbf{x}^{\mathbf{y}} = \prod_{i=1}^n x_i^{y_i}$ on the strictly positive orthant
$\mathbb{R}_{>0}^n$ and proves their linear independence over $\mathbb{R}$ for distinct exponent
vectors $\mathbf{y} \in \mathbb{R}^n$, supporting the formalization of Gheorghe Craciun, Jiaxin
Jin, and Polly Y. Yu, *An Efficient Characterization of Complex-Balanced, Detailed-Balanced, and
Weakly Reversible Systems* (`arXiv:1812.06214v4`).

Via the coordinatewise exponential map $\mathbf{u} \mapsto (\exp(u_1), \dots, \exp(u_n))$ from
$\mathbb{R}^n$ onto $\mathbb{R}_{>0}^n$, evaluating $\mathbf{x}^{\mathbf{y}}$ pulls back to the
multiplicative character $\mathbf{u} \mapsto \exp(\sum_{i=1}^n y_i u_i)$ on the additive group
$\mathbb{R}^n$ viewed multiplicatively. Injectivity of the assignment
$\mathbf{y} \mapsto (\mathbf{u} \mapsto \exp(\sum_{i=1}^n y_i u_i))$ together with Dedekind's
linear independence of characters yields linear independence of the monomial functions
$\mathbf{x} \mapsto \mathbf{x}^{\mathbf{y}}$ on $\mathbb{R}_{>0}^n$, and hence coefficient-by-term
uniqueness for scalar and vector-valued finite power-law sums on $\mathbb{R}_{>0}^n$.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

* `ReactionNetwork.IsPositiveVec`, `ReactionNetwork.positiveOrthant`: coordinatewise strict
  positivity predicate on `Fin n → ℝ` and the positive orthant $\mathbb{R}_{>0}^n$, together with
  closure under `1`, coordinatewise `Real.exp`, pointwise multiplication, division, and inversion.
* `ReactionNetwork.monomialEval`: real-exponent monomial evaluation
  $\mathbf{x}^{\mathbf{y}} = \prod_{i=1}^n x_i^{y_i}$ for $\mathbf{x}, \mathbf{y} \in \mathbb{R}^n$,
  satisfying $\mathbf{x}^{\mathbf{0}} = 1$, $\mathbf{1}^{\mathbf{y}} = 1$, strict positivity on
  $\mathbb{R}_{>0}^n$, and exponent/base algebraic identities.
* `ReactionNetwork.expMonomialHom`, `ReactionNetwork.expMonomialHom_injective`: the multiplicative
  character `Multiplicative (Fin n → ℝ) →* ℝ` associated to an exponent vector `y : Fin n → ℝ` and
  injectivity of the character assignment `y ↦ expMonomialHom y`.
* `ReactionNetwork.linearIndependent_monomialEval`: linear independence over `ℝ` of the family of
  monomial functions `x ↦ monomialEval x.1 y` on `{x : Fin n → ℝ // IsPositiveVec x}` indexed by
  `y : Fin n → ℝ`.
* `ReactionNetwork.eq_zero_of_sum_monomialEval_mul_eq_zero`,
  `ReactionNetwork.eq_zero_of_sum_monomialEval_smul_eq_zero`,
  `ReactionNetwork.sum_monomialEval_smul_eq_iff`: vanishing and equality criteria for finite scalar
  and vector-valued linear combinations of power-law monomials on $\mathbb{R}_{>0}^n$.

## Source correspondence (`arXiv:1812.06214v4`)

* Section 1 (Eq. (1)) and Section 2 (Definition 2.4, Eq. (2)): positive orthant
  $\mathbb{R}_{>0}^n$ (`ReactionNetwork.IsPositiveVec`, `ReactionNetwork.positiveOrthant`) and
  power-law monomial $\mathbf{x}^{\mathbf{y}}$ with $\mathbf{x}^{\mathbf{0}} = 1$
  (`ReactionNetwork.monomialEval`, `ReactionNetwork.monomialEval_zero_right`).
* Section 2 (Definition 2.6, Eq. (3), and Remark Eq. (4)): linear independence of real-exponent
  monomials on $\mathbb{R}_{>0}^n$ underlying the equivalence between functional equality of
  mass-action vector fields on $\mathbb{R}_{>0}^n$ and source-complex-wise equality of reaction
  rate sums (`ReactionNetwork.linearIndependent_monomialEval`,
  `ReactionNetwork.eq_zero_of_sum_monomialEval_smul_eq_zero`,
  `ReactionNetwork.sum_monomialEval_smul_eq_iff`).
* Section 3 (Example 3.3): evaluation at $\mathbf{1}$ and two-species monomial expansion
  (`ReactionNetwork.monomialEval_one_left`, `ReactionNetwork.monomialEval_fin_two`).
-/

public section

namespace Papers.arxiv_1812_06214

namespace ReactionNetwork

/-! ### Strictly positive vectors and the positive orthant -/

/-- A vector `x : Fin n → ℝ` lies in the strictly positive orthant $\mathbb{R}_{>0}^n$ if every
coordinate `x i` is strictly positive. -/
@[expose] def IsPositiveVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, 0 < x i

/-- Definitional characterization of `IsPositiveVec`. -/
theorem isPositiveVec_def {n : ℕ} (x : Fin n → ℝ) :
    IsPositiveVec x ↔ ∀ i, 0 < x i :=
  Iff.rfl

@[simp, grind =]
theorem isPositiveVec_iff {n : ℕ} {x : Fin n → ℝ} :
    IsPositiveVec x ↔ ∀ i, 0 < x i :=
  Iff.rfl

/-- Every coordinate of a strictly positive vector is strictly positive. -/
theorem IsPositiveVec.apply_pos {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (i : Fin n) :
    0 < x i :=
  hx i

/-- Every coordinate of a strictly positive vector is nonnegative. -/
theorem IsPositiveVec.apply_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (i : Fin n) :
    0 ≤ x i :=
  (hx i).le

/-- Every coordinate of a strictly positive vector is nonzero. -/
theorem IsPositiveVec.apply_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (i : Fin n) :
    x i ≠ 0 :=
  (hx i).ne'

/-- The all-ones vector `1 : Fin n → ℝ` has strictly positive coordinates. -/
theorem isPositiveVec_one {n : ℕ} : IsPositiveVec (1 : Fin n → ℝ) :=
  fun _ ↦ zero_lt_one

/-- Applying `Real.exp` coordinatewise to any vector in `Fin n → ℝ` yields a strictly positive
vector. -/
theorem isPositiveVec_exp {n : ℕ} (u : Fin n → ℝ) :
    IsPositiveVec (fun i ↦ Real.exp (u i)) :=
  fun i ↦ Real.exp_pos (u i)

/-- Pointwise product of two strictly positive vectors is strictly positive. -/
theorem IsPositiveVec.mul {n : ℕ} {x y : Fin n → ℝ} (hx : IsPositiveVec x)
    (hy : IsPositiveVec y) : IsPositiveVec (x * y) :=
  fun i ↦ mul_pos (hx i) (hy i)

/-- Pointwise quotient of two strictly positive vectors is strictly positive. -/
theorem IsPositiveVec.div {n : ℕ} {x y : Fin n → ℝ} (hx : IsPositiveVec x)
    (hy : IsPositiveVec y) : IsPositiveVec (x / y) :=
  fun i ↦ div_pos (hx i) (hy i)

/-- Pointwise reciprocal of a strictly positive vector is strictly positive. -/
theorem IsPositiveVec.inv {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) :
    IsPositiveVec x⁻¹ :=
  fun i ↦ inv_pos.mpr (hx i)

/-- The strictly positive orthant
$\mathbb{R}_{>0}^n = \{x \in \mathbb{R}^n \mid \forall i, 0 < x_i\}$ as a subset of `Fin n → ℝ`. -/
@[expose] def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | IsPositiveVec x}

/-- Definitional expansion of `positiveOrthant`. -/
theorem positiveOrthant_def (n : ℕ) :
    positiveOrthant n = {x | IsPositiveVec x} :=
  rfl

@[simp, grind =]
theorem mem_positiveOrthant {n : ℕ} {x : Fin n → ℝ} :
    x ∈ positiveOrthant n ↔ IsPositiveVec x :=
  Iff.rfl

/-- The positive orthant $\mathbb{R}_{>0}^n$ is nonempty for every dimension `n`, witnessed by
`1`. -/
theorem positiveOrthant_nonempty (n : ℕ) : (positiveOrthant n).Nonempty :=
  ⟨1, isPositiveVec_one⟩

/-! ### Real-exponent power-law monomial evaluation -/

/-- Real-exponent power-law monomial evaluation
$\mathbf{x}^{\mathbf{y}} = \prod_{i=1}^n x_i^{y_i}$ for base vector `x : Fin n → ℝ` and exponent
vector `y : Fin n → ℝ`. -/
@[expose] noncomputable def monomialEval {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (y i)

/-- Definitional expansion of `monomialEval` as a finite product over `Fin n`. -/
theorem monomialEval_def {n : ℕ} (x y : Fin n → ℝ) :
    monomialEval x y = ∏ i : Fin n, (x i) ^ (y i) :=
  rfl

/-- Evaluating a power-law monomial at the zero exponent vector gives `1`. -/
@[simp, grind =]
theorem monomialEval_zero_right {n : ℕ} (x : Fin n → ℝ) :
    monomialEval x 0 = 1 := by
  simp [monomialEval_def]

/-- Evaluating any power-law monomial at the all-ones state vector `1` gives `1`. -/
@[simp, grind =]
theorem monomialEval_one_left {n : ℕ} (y : Fin n → ℝ) :
    monomialEval 1 y = 1 := by
  simp [monomialEval_def]

/-- For a strictly positive vector `x`, `monomialEval x y` is strictly positive for every exponent
vector `y`. -/
theorem monomialEval_pos {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (y : Fin n → ℝ) :
    0 < monomialEval x y :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (y i)

/-- For a strictly positive vector `x`, `monomialEval x y` is nonzero for every exponent vector
`y`. -/
theorem monomialEval_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (y : Fin n → ℝ) :
    monomialEval x y ≠ 0 :=
  (monomialEval_pos hx y).ne'

/-- Evaluating a power-law monomial on a coordinatewise exponential vector converts the product into
the exponential of the standard inner product $\sum_{i=1}^n y_i u_i$. -/
theorem monomialEval_exp {n : ℕ} (u y : Fin n → ℝ) :
    monomialEval (fun i ↦ Real.exp (u i)) y = Real.exp (∑ i : Fin n, y i * u i) := by
  rw [monomialEval_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_mul, mul_comm]

/-- For a strictly positive base vector `x`, addition of exponent vectors corresponds to
multiplication of monomial values. -/
theorem monomialEval_add_right {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x)
    (y y' : Fin n → ℝ) :
    monomialEval x (y + y') = monomialEval x y * monomialEval x y' := by
  simp only [monomialEval_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_add (hx i) (y i) (y' i)

/-- For a strictly positive base vector `x`, subtraction of exponent vectors corresponds to division
of monomial values. -/
theorem monomialEval_sub_right {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x)
    (y y' : Fin n → ℝ) :
    monomialEval x (y - y') = monomialEval x y / monomialEval x y' := by
  simp only [monomialEval_def, Pi.sub_apply, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_sub (hx i) (y i) (y' i)

/-- For a strictly positive base vector `x`, negating the exponent vector takes the reciprocal of
the monomial value. -/
theorem monomialEval_neg_right {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (y : Fin n → ℝ) :
    monomialEval x (-y) = (monomialEval x y)⁻¹ := by
  simp only [monomialEval_def, Pi.neg_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_neg (hx i).le (y i)

/-- For a strictly positive base vector `x`, scaling the exponent vector by `c : ℝ` raises the
monomial value to the real power `c`. -/
theorem monomialEval_smul_right {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (c : ℝ)
    (y : Fin n → ℝ) :
    monomialEval x (c • y) = (monomialEval x y) ^ c := by
  have hx_exp : x = fun i ↦ Real.exp (Real.log (x i)) := by
    ext i
    exact (Real.exp_log (hx i)).symm
  conv_lhs => rw [hx_exp]
  conv_rhs => rw [hx_exp]
  rw [monomialEval_exp, monomialEval_exp, ← Real.exp_mul, mul_comm _ c, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- For strictly positive base vectors `x` and `x'`, pointwise multiplication of bases distributes
through `monomialEval`. -/
theorem monomialEval_mul_left {n : ℕ} {x x' : Fin n → ℝ} (hx : IsPositiveVec x)
    (hx' : IsPositiveVec x') (y : Fin n → ℝ) :
    monomialEval (x * x') y = monomialEval x y * monomialEval x' y := by
  simp only [monomialEval_def, Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow (hx i).le (hx' i).le

/-- For strictly positive base vectors `x` and `x'`, pointwise division of bases distributes
through `monomialEval`. -/
theorem monomialEval_div_left {n : ℕ} {x x' : Fin n → ℝ} (hx : IsPositiveVec x)
    (hx' : IsPositiveVec x') (y : Fin n → ℝ) :
    monomialEval (x / x') y = monomialEval x y / monomialEval x' y := by
  simp only [monomialEval_def, Pi.div_apply, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.div_rpow (hx i).le (hx' i).le (y i)

/-- For a strictly positive base vector `x`, pointwise inversion of the base takes the reciprocal of
the monomial value. -/
theorem monomialEval_inv_left {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (y : Fin n → ℝ) :
    monomialEval x⁻¹ y = (monomialEval x y)⁻¹ := by
  simp only [monomialEval_def, Pi.inv_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.inv_rpow (hx i).le (y i)

/-- Natural logarithm of `monomialEval x y` for a strictly positive base vector `x`. -/
theorem log_monomialEval {n : ℕ} {x : Fin n → ℝ} (hx : IsPositiveVec x) (y : Fin n → ℝ) :
    Real.log (monomialEval x y) = ∑ i : Fin n, y i * Real.log (x i) := by
  have hx_exp : x = fun i ↦ Real.exp (Real.log (x i)) := by
    ext i
    exact (Real.exp_log (hx i)).symm
  conv_lhs => rw [hx_exp]
  rw [monomialEval_exp, Real.log_exp]

/-- Explicit expansion of `monomialEval` in one variable (`Fin 1 → ℝ`). -/
theorem monomialEval_fin_one (x y : Fin 1 → ℝ) :
    monomialEval x y = (x 0) ^ (y 0) := by
  rw [monomialEval_def, Fin.prod_univ_one]

/-- Explicit expansion of `monomialEval` in two variables (`Fin 2 → ℝ`). -/
theorem monomialEval_fin_two (x y : Fin 2 → ℝ) :
    monomialEval x y = (x 0) ^ (y 0) * (x 1) ^ (y 1) := by
  rw [monomialEval_def, Fin.prod_univ_two]

/-! ### Exponential characters and Dedekind linear independence over `ℝ` -/

/-- Multiplicative character `Multiplicative (Fin n → ℝ) →* ℝ` sending `u` to
`Real.exp (∑ i : Fin n, y i * Multiplicative.toAdd u i)`. -/
@[expose] noncomputable def expMonomialHom {n : ℕ} (y : Fin n → ℝ) :
    Multiplicative (Fin n → ℝ) →* ℝ where
  toFun u := Real.exp (∑ i : Fin n, y i * Multiplicative.toAdd u i)
  map_one' := by simp
  map_mul' u v := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, Real.exp_add]

/-- Definitional evaluation formula for `expMonomialHom`. -/
theorem expMonomialHom_def {n : ℕ} (y : Fin n → ℝ) (u : Multiplicative (Fin n → ℝ)) :
    expMonomialHom y u = Real.exp (∑ i : Fin n, y i * Multiplicative.toAdd u i) :=
  rfl

@[simp, grind =]
theorem expMonomialHom_apply {n : ℕ} (y : Fin n → ℝ) (u : Multiplicative (Fin n → ℝ)) :
    expMonomialHom y u = Real.exp (∑ i : Fin n, y i * Multiplicative.toAdd u i) :=
  rfl

/-- Evaluating `expMonomialHom y` at `u` agrees with evaluating the power-law monomial with exponent
`y` at the coordinatewise exponential vector `fun i ↦ Real.exp (Multiplicative.toAdd u i)`. -/
theorem expMonomialHom_eq_monomialEval {n : ℕ} (y : Fin n → ℝ)
    (u : Multiplicative (Fin n → ℝ)) :
    expMonomialHom y u =
      monomialEval (fun i ↦ Real.exp (Multiplicative.toAdd u i)) y :=
  (monomialEval_exp (Multiplicative.toAdd u) y).symm

/-- Distinct exponent vectors in `Fin n → ℝ` induce distinct multiplicative characters on
`Multiplicative (Fin n → ℝ)`. -/
theorem expMonomialHom_injective {n : ℕ} :
    Function.Injective (expMonomialHom (n := n)) := by
  intro y y' hy
  ext i
  have hi :
      expMonomialHom y (Multiplicative.ofAdd (Pi.single i 1)) =
        expMonomialHom y' (Multiplicative.ofAdd (Pi.single i 1)) :=
    DFunLike.congr_fun hy (Multiplicative.ofAdd (Pi.single i 1))
  simp only [expMonomialHom_apply, toAdd_ofAdd] at hi
  have hsum := Real.exp_injective hi
  simpa [Pi.single_apply] using hsum

/-- Real-exponent power-law monomial functions `x ↦ monomialEval x.1 y` on the strictly positive
orthant `{x : Fin n → ℝ // IsPositiveVec x}` indexed by exponent vectors `y : Fin n → ℝ` are
linearly independent over `ℝ`. -/
theorem linearIndependent_monomialEval (n : ℕ) :
    LinearIndependent ℝ
      (fun (y : Fin n → ℝ) (x : {x : Fin n → ℝ // IsPositiveVec x}) ↦ monomialEval x.1 y) := by
  let φ :
      ({x : Fin n → ℝ // IsPositiveVec x} → ℝ) →ₗ[ℝ]
        (Multiplicative (Fin n → ℝ) → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun u ↦
      ⟨fun i ↦ Real.exp (Multiplicative.toAdd u i), isPositiveVec_exp _⟩
  refine LinearIndependent.of_comp φ ?_
  have h_eq :
      (φ ∘ fun (y : Fin n → ℝ) (x : {x : Fin n → ℝ // IsPositiveVec x}) ↦
        monomialEval x.1 y) =
      ((fun f : Multiplicative (Fin n → ℝ) →* ℝ ↦ (f : Multiplicative (Fin n → ℝ) → ℝ)) ∘
        expMonomialHom) := by
    ext y u
    exact (expMonomialHom_eq_monomialEval y u).symm
  rw [h_eq]
  exact (linearIndependent_monoidHom (Multiplicative (Fin n → ℝ)) ℝ).comp
    expMonomialHom expMonomialHom_injective

/-- If a finite scalar linear combination of power-law monomials vanishes identically on the
strictly positive orthant $\mathbb{R}_{>0}^n$, then every coefficient vanishes. -/
theorem eq_zero_of_sum_monomialEval_mul_eq_zero {n : ℕ} {S : Finset (Fin n → ℝ)}
    {c : (Fin n → ℝ) → ℝ}
    (h : ∀ x : Fin n → ℝ, IsPositiveVec x → ∑ y ∈ S, c y * monomialEval x y = 0) :
    ∀ y ∈ S, c y = 0 := by
  refine linearIndependent_iff'.mp (linearIndependent_monomialEval n) S c ?_
  ext ⟨x, hx⟩
  simpa [Finset.sum_apply] using h x hx

/-- Two finite scalar linear combinations of power-law monomials agree at every point of the
strictly positive orthant $\mathbb{R}_{>0}^n$ if and only if they have identical coefficients on
every exponent in the index set. -/
theorem sum_monomialEval_mul_eq_iff {n : ℕ} {S : Finset (Fin n → ℝ)}
    {c d : (Fin n → ℝ) → ℝ} :
    (∀ x : Fin n → ℝ, IsPositiveVec x →
      ∑ y ∈ S, c y * monomialEval x y = ∑ y ∈ S, d y * monomialEval x y) ↔
      ∀ y ∈ S, c y = d y := by
  refine ⟨fun h y hy ↦ ?_, fun h _ _ ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h y hy]⟩
  refine sub_eq_zero.mp
    (eq_zero_of_sum_monomialEval_mul_eq_zero (S := S) (c := fun z ↦ c z - d z) ?_ y hy)
  intro x hx
  simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact h x hx

/-- If a finite vector-valued linear combination
$\sum_{y \in S} \mathbf{x}^{\mathbf{y}} \mathbf{v}_y$ vanishes identically on $\mathbb{R}_{>0}^n$,
then every coefficient vector $\mathbf{v}_y$ (`y ∈ S`) is zero. -/
theorem eq_zero_of_sum_monomialEval_smul_eq_zero {n : ℕ} {S : Finset (Fin n → ℝ)}
    {v : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : ∀ x : Fin n → ℝ, IsPositiveVec x → ∑ y ∈ S, monomialEval x y • v y = 0) :
    ∀ y ∈ S, v y = 0 := by
  intro y hy
  ext i
  refine eq_zero_of_sum_monomialEval_mul_eq_zero (S := S) (c := fun z ↦ v z i) ?_ y hy
  intro x hx
  have hi := congr_fun (h x hx) i
  simpa [Finset.sum_apply, mul_comm] using hi

/-- Two finite vector-valued power-law sums $\sum_{y \in S} \mathbf{x}^{\mathbf{y}} \mathbf{v}_y$
and $\sum_{y \in S} \mathbf{x}^{\mathbf{y}} \mathbf{w}_y$ agree at every point of
$\mathbb{R}_{>0}^n$ if and only if $\mathbf{v}_y = \mathbf{w}_y$ for every $y \in S$. -/
theorem sum_monomialEval_smul_eq_iff {n : ℕ} {S : Finset (Fin n → ℝ)}
    {v w : (Fin n → ℝ) → (Fin n → ℝ)} :
    (∀ x : Fin n → ℝ, IsPositiveVec x →
      ∑ y ∈ S, monomialEval x y • v y = ∑ y ∈ S, monomialEval x y • w y) ↔
      ∀ y ∈ S, v y = w y := by
  refine ⟨fun h y hy ↦ ?_, fun h _ _ ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h y hy]⟩
  refine sub_eq_zero.mp
    (eq_zero_of_sum_monomialEval_smul_eq_zero (S := S) (v := fun z ↦ v z - w z) ?_ y hy)
  intro x hx
  simp_rw [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  exact h x hx

end ReactionNetwork

end Papers.arxiv_1812_06214

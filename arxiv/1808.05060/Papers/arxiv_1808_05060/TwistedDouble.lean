module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_1808_05060.Cocycles
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance

/-!
# The twisted quantum double `D^ω G`

For a finite group `G` and a normalized 3-cocycle `ω` with values in `ℂˣ`, Section 2.2 of
arXiv:1808.05060v3 recalls the ribbon quasi-Hopf algebra `D^ω G` of Dijkgraaf, Pasquier and
Roche (in the conventions of Altschüler and Coste), whose category of modules is the Drinfeld
center `Z(Vec_G^{ω⁻¹})` (Theorem 2.4). This file constructs `D^ω G` and proves the axioms that
the paper leaves as "simple checks".

## The structure maps

`D^ω G` is the vector space with basis the symbols `δ_g x̄` for `g, x ∈ G`. In terms of the
cochains `θ_g(x, y)` (`theta`) and `γ_x(h, l)` (`gamma`) of `Cocycles.lean`:

| Paper | Formula | Lean |
| --- | --- | --- |
| `δ_g x̄` | basis element | `basis g x` |
| product | `δ_g x̄ · δ_h ȳ = θ_g(x, y) δ_{g, x h x⁻¹} δ_g (xy)̄` | `basis_mul_basis` |
| unit | `1 = ∑_g δ_g ē` | `one_eq_sum_basis` |
| `Δ` | `Δ(δ_g x̄) = ∑_h γ_x(h, h⁻¹g) δ_h x̄ ⊗ δ_{h⁻¹g} x̄` | `coproduct`, `coproduct_basis` |
| `ε` | `ε(δ_g x̄) = δ_{g, e}` | `counit`, `counit_basis` |
| `Φ` | `∑_{g, h, k} ω(g, h, k) δ_g ē ⊗ δ_h ē ⊗ δ_k ē` | `phi`, with inverse `phiInv` |
| `S` | `S(δ_h ḡ) = θ_{h⁻¹}(g, g⁻¹)⁻¹ γ_g(h, h⁻¹)⁻¹ δ_{g⁻¹h⁻¹g} ḡ⁻¹` | `antipode` |
| `α` | `1` | `alphaElem` |
| `β` | `∑_g ω(g, g⁻¹, g) δ_g ē` | `betaElem`, with inverse `betaElemInv` |
| `R` | `∑_{g, h} δ_g ē ⊗ δ_h ḡ` | `rMatrix`, with inverse `rMatrixInv` |
| `v` | `∑_g ω(g⁻¹, g, g⁻¹) δ_g ḡ⁻¹` | `ribbon`, with inverse `ribbonInv` |

## The axioms

Each axiom is checked on basis elements, where it becomes an identity between values of `ω`,
`θ` and `γ` that is proved in `Cocycles.lean`:

* the product is associative (the `Ring` instance), by Equation (2.7), `theta_cocycle`;
* `Δ` is an algebra homomorphism (`coproduct`), by Equation (2.8), `theta_gamma_rel`;
* `Δ` is quasi-coassociative, `(Δ ⊗ 1)Δ(a) · Φ = Φ · (1 ⊗ Δ)Δ(a)` (`quasi_coassoc`), by
  Equation (2.9), `gamma_cocycle`, and `Φ` is invertible (`phi_mul_phiInv`, `phiInv_mul_phi`);
* `S` is an algebra anti-homomorphism (`antipode_one`, `antipode_mul`), `S(β) = β⁻¹`
  (`antipode_betaElem`), and `S²(a) = β⁻¹ a β` (`antipode_comp_antipode`);
* `R` is invertible (`rMatrix_mul_inv`, `rMatrixInv_mul`);
* `v` is invertible and central (`ribbon_mul_inv`, `ribbonInv_mul`, `ribbon_mul_comm`), and
  `S(v⁻¹) = v⁻¹` (`antipode_ribbonInv`).

The remaining axioms (the counit and antipode axioms, quasi-triangularity, and the ribbon
relation between `v` and `R`) are not stated for the algebra. They enter only through the
category of modules, whose monoidal, braided and ribbon structures are verified directly in
`RepTwistedDouble.lean` and `RepTwistedDoubleRibbon.lean`.

## Implementation notes

An element of `TwistedDouble G ω` is its family of coordinates `G × G → ℂ`, and the product is
defined by its coordinate formula `mul_coeff`. Maps out of `D^ω G` are defined on the basis
`stdBasis` and compared on basis elements with `linearMap_ext_basis` and `algHom_ext_basis`;
`algHomOfBasis` is the resulting universal property of the algebra. The cocycle identities hold
in the group `ℂˣ`, while coefficients live in `ℂ`: the local tactic `units_combination` applies
an identity of the first kind to a goal of the second.
-/

public section

namespace Papers.arxiv_1808_05060

open CategoryTheory.MonoidalCategory
open scoped TensorProduct

/-! ### The vector space with basis `δ_g x̄` -/

/-- The twisted quantum double `D^ω G` of a finite group `G` and normalized 3-cocycle
`ω : NormalizedThreeCocycle G ℂ`, represented by coordinates on the basis `{δ_g x̄ | g, x ∈ G}`. -/
@[ext]
structure TwistedDouble (G : Type*) [Group G] (ω : NormalizedThreeCocycle G ℂ) where
  /-- Coordinate of an element on the basis `{δ_g x̄ | g, x ∈ G}`. -/
  coeff : G × G → ℂ

namespace TwistedDouble

variable {G : Type*} [Group G] {ω : NormalizedThreeCocycle G ℂ}

/-- Equivalence between `TwistedDouble G ω` and coordinate functions `G × G → ℂ`. -/
@[expose]
def coeffFunEquiv : TwistedDouble G ω ≃ (G × G → ℂ) where
  toFun a := a.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (TwistedDouble G ω) :=
  fast_instance% coeffFunEquiv.addCommGroup

/-- Additive equivalence identifying `TwistedDouble G ω` with `G × G → ℂ`. -/
@[expose]
def coeffAddEquiv : TwistedDouble G ω ≃+ (G × G → ℂ) where
  toEquiv := coeffFunEquiv
  map_add' _ _ := rfl

instance : Module ℂ (TwistedDouble G ω) :=
  fast_instance% coeffAddEquiv.module ℂ

/-- The zero element of `D^ω G` has all coordinates equal to `0`. -/
@[simp] theorem zero_coeff (p : G × G) : (0 : TwistedDouble G ω).coeff p = 0 := rfl
/-- Coordinates of a sum in `D^ω G` add pointwise. -/
@[simp] theorem add_coeff (a b : TwistedDouble G ω) (p : G × G) :
    (a + b).coeff p = a.coeff p + b.coeff p := rfl
/-- Coordinates of a negation in `D^ω G` negate pointwise. -/
@[simp] theorem neg_coeff (a : TwistedDouble G ω) (p : G × G) :
    (-a).coeff p = -a.coeff p := rfl
/-- Coordinates of a difference in `D^ω G` subtract pointwise. -/
@[simp] theorem sub_coeff (a b : TwistedDouble G ω) (p : G × G) :
    (a - b).coeff p = a.coeff p - b.coeff p := rfl
/-- Coordinates of a scalar multiple in `D^ω G` scale pointwise. -/
@[simp] theorem smul_coeff (c : ℂ) (a : TwistedDouble G ω) (p : G × G) :
    (c • a).coeff p = c * a.coeff p := rfl

/-- Linear equivalence identifying `TwistedDouble G ω` with `G × G → ℂ`. -/
def coeffEquiv : TwistedDouble G ω ≃ₗ[ℂ] (G × G → ℂ) where
  toFun a := a.coeff
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Taking coordinates commutes with finite sums in `D^ω G`. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → TwistedDouble G ω) (p : G × G) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p :=
  (congrFun (map_sum (coeffAddEquiv (ω := ω)) f s) p).trans (Finset.sum_apply _ _ _)

section FiniteGroup

variable [Finite G]

instance : Module.Finite ℂ (TwistedDouble G ω) :=
  Module.Finite.equiv coeffEquiv.symm

end FiniteGroup

section FintypeGroup

variable [DecidableEq G]

/-- The basis element `δ_g x̄` of `D^ω G`. -/
def basis (g x : G) : TwistedDouble G ω :=
  ⟨Pi.single (g, x) 1⟩

/-- Coordinates of the basis element `δ_g x̄`. -/
@[simp]
theorem basis_coeff (g x g' x' : G) :
    (basis (ω := ω) g x).coeff (g', x') = if g' = g ∧ x' = x then 1 else 0 := by
  simp [basis, Pi.single_apply]

variable [Fintype G]

/-- The `ℂ`-basis `{δ_g x̄}` of `TwistedDouble G ω` indexed by `G × G`. -/
noncomputable def stdBasis : Module.Basis (G × G) ℂ (TwistedDouble G ω) :=
  (Pi.basisFun ℂ (G × G)).map coeffEquiv.symm

/-- The standard basis vector at `(g, x)` is `basis g x`. -/
@[simp]
theorem stdBasis_apply (p : G × G) : stdBasis (ω := ω) p = basis p.fst p.snd := by
  ext q
  simp [stdBasis, coeffEquiv, basis, Pi.basisFun_apply]

/-- Every element of `D^ω G` is the combination `a = ∑_{g, x} a_{g, x} δ_g x̄` of the basis
elements, with `a_{g, x} = a.coeff (g, x)`. -/
theorem eq_sum_basis (a : TwistedDouble G ω) :
    a = ∑ g : G, ∑ x : G, a.coeff (g, x) • basis g x := by
  ext ⟨g', x'⟩
  simp only [coeff_sum, smul_coeff, basis_coeff]
  rw [Fintype.sum_eq_single g' fun g hg ↦ by simp [hg.symm],
    Fintype.sum_eq_single x' fun x hx ↦ by simp [hx.symm]]
  simp

/-! ### The algebra structure

The product is `δ_g x̄ · δ_h ȳ = θ_g(x, y) δ_{g, x h x⁻¹} δ_g (xy)̄` and the unit is
`1 = ∑_g δ_g ē`. Associativity is Equation (2.7), `theta_cocycle`. -/

omit [DecidableEq G] [Fintype G] in
/-- `x⁻¹ g x = h` if and only if `g = x h x⁻¹`. -/
private lemma inv_conj_eq_iff {x g h : G} : x⁻¹ * g * x = h ↔ g = x * h * x⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]

/-- Multiplication in `D^ω G`, in coordinates: the bilinear extension of
`δ_g x̄ · δ_h ȳ = θ_g(x, y) δ_{g, x h x⁻¹} δ_g (xy)̄`, that is
`(a b)_{g, z} = ∑_x a_{g, x} b_{x⁻¹ g x, x⁻¹ z} θ_g(x, x⁻¹ z)`. -/
instance : Mul (TwistedDouble G ω) where
  mul a b := ⟨fun p ↦
    ∑ x : G, a.coeff (p.fst, x) * b.coeff (x⁻¹ * p.fst * x, x⁻¹ * p.snd) *
      (theta ω p.fst x (x⁻¹ * p.snd) : ℂ)⟩

/-- Unit `1 = ∑_{g ∈ G} δ_g ē` in `D^ω G`. -/
instance : One (TwistedDouble G ω) where
  one := ⟨fun p ↦ if p.snd = 1 then 1 else 0⟩

omit [DecidableEq G] in
/-- Coordinate formula for multiplication in `D^ω G`:
`(a b)_{g, z} = ∑_x a_{g, x} b_{x⁻¹ g x, x⁻¹ z} θ_g(x, x⁻¹ z)`. -/
theorem mul_coeff (a b : TwistedDouble G ω) (g z : G) :
    (a * b).coeff (g, z) =
      ∑ x : G, a.coeff (g, x) * b.coeff (x⁻¹ * g * x, x⁻¹ * z) *
        (theta ω g x (x⁻¹ * z) : ℂ) := rfl

omit [Fintype G] in
/-- Coordinates of the unit `1 = ∑_g δ_g ē` of `D^ω G`. -/
@[simp]
theorem one_coeff (g x : G) :
    (1 : TwistedDouble G ω).coeff (g, x) = if x = 1 then 1 else 0 := rfl

/-- Basis expansion of the unit `1 = ∑_g δ_g ē` in `D^ω G`. -/
theorem one_eq_sum_basis : (1 : TwistedDouble G ω) = ∑ g : G, basis g 1 := by
  ext ⟨g', x'⟩
  simp only [coeff_sum, basis_coeff]
  rw [Fintype.sum_eq_single g' fun g hg ↦ by simp [hg.symm]]
  simp

/-- The multiplication of Section 2.2 on basis elements:
`δ_g x̄ · δ_h ȳ = θ_g(x, y) δ_g (xy)̄` if `g = x h x⁻¹`, and `0` otherwise. -/
theorem basis_mul_basis (g x h y : G) :
    basis (ω := ω) g x * basis (ω := ω) h y =
      if g = x * h * x⁻¹ then (theta ω g x y : ℂ) • basis g (x * y) else 0 := by
  ext ⟨g', z⟩
  -- Only the summand `u = x` of the product formula can be nonzero.
  rw [mul_coeff, Fintype.sum_eq_single x fun u hu ↦ by simp [hu]]
  by_cases hg : g' = g
  · subst hg
    by_cases hh : g' = x * h * x⁻¹ <;> by_cases hz : z = x * y <;>
      simp [inv_conj_eq_iff, inv_mul_eq_iff_eq_mul, hh, hz]
  · split_ifs <;> simp [hg]

/-- `δ_g x̄ · δ_{x⁻¹ g x} ȳ = θ_g(x, y) δ_g (xy)̄`: the nonzero case of `basis_mul_basis`. -/
@[simp]
theorem basis_mul_basis_conj (g x y : G) :
    basis (ω := ω) g x * basis (ω := ω) (x⁻¹ * g * x) y =
      (theta ω g x y : ℂ) • basis g (x * y) := by
  rw [basis_mul_basis, ite_eq_left (by group)]

/-- `δ_g ē · δ_h x̄ = δ_{g, h} δ_h x̄`: the elements `δ_g ē` are the projections onto the
`G`-grading on the left. -/
private theorem basis_one_mul_basis (g h x : G) :
    basis (ω := ω) g 1 * basis (ω := ω) h x = if g = h then basis h x else 0 := by
  by_cases hgh : g = h <;> simp [basis_mul_basis, hgh]

/-- `δ_g x̄ · δ_h ē = δ_{x⁻¹ g x, h} δ_g x̄`: the elements `δ_h ē` are the projections onto the
`G`-grading on the right, which is twisted by conjugation. -/
private theorem basis_mul_basis_one (g x h : G) :
    basis (ω := ω) g x * basis (ω := ω) h 1 = if x⁻¹ * g * x = h then basis g x else 0 := by
  simp only [basis_mul_basis, inv_conj_eq_iff, mul_one, theta_one_right, Units.val_one, one_smul]

instance : Ring (TwistedDouble G ω) where
  left_distrib a b c := by
    ext ⟨g, z⟩
    simp only [mul_coeff, add_coeff, mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext ⟨g, z⟩
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext ⟨g, z⟩; simp [mul_coeff]
  mul_zero a := by ext ⟨g, z⟩; simp [mul_coeff]
  mul_assoc a b c := by
    -- Both sides are sums over pairs `(x, y)`, matched by `y ↦ x⁻¹ y` in the inner sum.
    ext ⟨g, w⟩
    simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y ↦ ?_
    have h₁ : (x⁻¹ * y)⁻¹ * (x⁻¹ * g * x) * (x⁻¹ * y) = y⁻¹ * g * y := by group
    have h₂ : (x⁻¹ * y)⁻¹ * (x⁻¹ * w) = y⁻¹ * w := by group
    -- The coefficients agree by Equation (2.7) at `(x, x⁻¹ y, y⁻¹ w)`.
    have h₃ : x⁻¹ * y * (y⁻¹ * w) = x⁻¹ * w := by group
    have hθ := congrArg Units.val (theta_cocycle ω g x (x⁻¹ * y) (y⁻¹ * w))
    rw [mul_inv_cancel_left, h₃] at hθ
    push_cast at hθ
    simp only [Equiv.coe_mulLeft, h₁, h₂]
    linear_combination
      a.coeff (g, x) * b.coeff (x⁻¹ * g * x, x⁻¹ * y) * c.coeff (y⁻¹ * g * y, y⁻¹ * w) * hθ
  one_mul a := by
    ext ⟨g, z⟩
    rw [mul_coeff, Fintype.sum_eq_single 1 fun x hx ↦ by simp [hx]]
    simp
  mul_one a := by
    ext ⟨g, z⟩
    rw [mul_coeff, Fintype.sum_eq_single z fun x hx ↦ by simp [inv_mul_eq_one, hx]]
    simp

instance : Algebra ℂ (TwistedDouble G ω) :=
  Algebra.ofModule
    (fun r a b ↦ by ext ⟨g, z⟩; simp [mul_coeff, Finset.mul_sum, mul_assoc])
    (fun r a b ↦ by ext ⟨g, z⟩; simp [mul_coeff, Finset.mul_sum, mul_left_comm, mul_assoc])

/-- Left multiplication of `δ_h x̄` by a combination of the projections `δ_g ē`:
`(∑_g c_g δ_g ē) · δ_h x̄ = c_h δ_h x̄`. -/
private theorem sum_smul_basis_one_mul (c : G → ℂ) (h x : G) :
    (∑ g : G, c g • basis (ω := ω) g 1) * basis h x = c h • basis h x := by
  simp [Finset.sum_mul, basis_one_mul_basis]

/-- Right multiplication of `δ_h x̄` by a combination of the projections `δ_g ē`:
`δ_h x̄ · (∑_g c_g δ_g ē) = c_{x⁻¹ h x} δ_h x̄`. -/
private theorem mul_sum_smul_basis_one (c : G → ℂ) (h x : G) :
    basis h x * (∑ g : G, c g • basis (ω := ω) g 1) = c (x⁻¹ * h * x) • basis h x := by
  simp [Finset.mul_sum, basis_mul_basis_one]

/-- Two `ℂ`-linear maps out of `D^ω G` are equal if they agree on the basis elements `δ_g x̄`. -/
theorem linearMap_ext_basis {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : TwistedDouble G ω →ₗ[ℂ] M}
    (h : ∀ g x : G, f₁ (basis g x) = f₂ (basis g x)) : f₁ = f₂ := by
  ext a
  rw [eq_sum_basis a]
  simp [map_sum, map_smul, h]

/-- Two `ℂ`-algebra homomorphisms out of `D^ω G` are equal if they agree on the basis elements
`δ_g x̄`. -/
theorem algHom_ext_basis {A : Type*} [Ring A] [Algebra ℂ A]
    {f₁ f₂ : TwistedDouble G ω →ₐ[ℂ] A}
    (h : ∀ g x : G, f₁ (basis g x) = f₂ (basis g x)) : f₁ = f₂ :=
  AlgHom.toLinearMap_injective (linearMap_ext_basis h)

/-- The universal property of `D^ω G` as an algebra: elements `f g x` of a `ℂ`-algebra `A`
with `∑_g f g e = 1` and `f g x · f h y = θ_g(x, y) δ_{g, x h x⁻¹} f g (xy)` determine an algebra
homomorphism `D^ω G → A` sending `δ_g x̄` to `f g x`. -/
noncomputable def algHomOfBasis {A : Type*} [Ring A] [Algebra ℂ A]
    (f : G → G → A)
    (hone : ∑ g : G, f g 1 = 1)
    (hmul : ∀ g x h y : G, f g x * f h y =
      if g = x * h * x⁻¹ then (theta ω g x y : ℂ) • f g (x * y) else 0) :
    TwistedDouble G ω →ₐ[ℂ] A :=
  let L : TwistedDouble G ω →ₗ[ℂ] A := (stdBasis (ω := ω)).constr ℂ fun p ↦ f p.fst p.snd
  have hL : ∀ g x, L (basis g x) = f g x := fun g x ↦ by
    rw [← stdBasis_apply (g, x)]
    exact (stdBasis (ω := ω)).constr_basis ℂ (fun p ↦ f p.fst p.snd) (g, x)
  AlgHom.ofLinearMap L
    (by rw [one_eq_sum_basis, map_sum]; simp only [hL]; exact hone)
    (fun a b ↦ by
      rw [eq_sum_basis a, eq_sum_basis b]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
        basis_mul_basis, hL, hmul, apply_ite L, map_zero])

/-- `algHomOfBasis f` sends `δ_g x̄` to `f g x`. -/
@[simp]
theorem algHomOfBasis_basis {A : Type*} [Ring A] [Algebra ℂ A]
    (f : G → G → A)
    (hone : ∑ g : G, f g 1 = 1)
    (hmul : ∀ g x h y : G, f g x * f h y =
      if g = x * h * x⁻¹ then (theta ω g x y : ℂ) • f g (x * y) else 0)
    (g x : G) :
    algHomOfBasis (ω := ω) f hone hmul (basis g x) = f g x := by
  -- Unfold `algHomOfBasis` to the underlying basis construction.
  change (stdBasis (ω := ω)).constr ℂ (fun p ↦ f p.fst p.snd) (basis g x) = f g x
  rw [← stdBasis_apply (g, x)]
  exact (stdBasis (ω := ω)).constr_basis ℂ (fun p ↦ f p.fst p.snd) (g, x)

/-- `units_combination e` proves an identity in `ℂ` between products of coerced units from the
same identity `e : u = v` in `ℂˣ`: it applies the coercion `ℂˣ → ℂ` to `e`, pushes it through
products and inverses, and compares the two sides with `linear_combination`. This is how the
cocycle identities of `Cocycles.lean`, which live in `ℂˣ`, are applied to coefficients. -/
local macro "units_combination " e:term : tactic =>
  `(tactic| linear_combination (norm := (push_cast; ring1)) congrArg Units.val $e)

/-! ### The coproduct `Δ` and the counit `ε`

`Δ(δ_g x̄) = ∑_h γ_x(h, h⁻¹g) δ_h x̄ ⊗ δ_{h⁻¹g} x̄` and `ε(δ_g x̄) = δ_{g, e}`. That `Δ` is
multiplicative is Equation (2.8), `theta_gamma_rel`. -/

/-- The coproduct as a linear map,
`Δ(δ_g x̄) = ∑_{h ∈ G} γ_x(h, h⁻¹g) δ_h x̄ ⊗ δ_{h⁻¹g} x̄`. See `coproduct` for the algebra
homomorphism. -/
noncomputable def coproductLinear :
    TwistedDouble G ω →ₗ[ℂ] TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω :=
  stdBasis.constr ℂ fun p ↦
    ∑ h : G, (gamma ω p.snd h (h⁻¹ * p.fst) : ℂ) • (basis h p.snd ⊗ₜ[ℂ] basis (h⁻¹ * p.fst) p.snd)

/-- `Δ(δ_g x̄) = ∑_h γ_x(h, h⁻¹g) δ_h x̄ ⊗ δ_{h⁻¹g} x̄`, for the linear map `coproductLinear`. -/
@[simp]
theorem coproductLinear_basis (g x : G) :
    coproductLinear (ω := ω) (basis g x) =
      ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) • (basis h x ⊗ₜ[ℂ] basis (h⁻¹ * g) x) := by
  rw [← stdBasis_apply (g, x), coproductLinear, Module.Basis.constr_basis]

/-- The unit of `D^ω G ⊗ D^ω G` is `∑_{g, h} δ_g ē ⊗ δ_h ē`. -/
private theorem one_tensor2 :
    (1 : TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω) =
      ∑ g : G, ∑ h : G, basis (ω := ω) g 1 ⊗ₜ[ℂ] basis (ω := ω) h 1 := by
  rw [Algebra.TensorProduct.one_def, one_eq_sum_basis]
  simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]

/-- The `(h, l)` summand of `Δ(δ_g x̄) Δ(δ_k ȳ)`: the product
`(δ_h x̄ ⊗ δ_{h⁻¹g} x̄)(δ_l ȳ ⊗ δ_{l⁻¹k} ȳ)` vanishes unless `l = x⁻¹hx` and `g = x k x⁻¹`. -/
private lemma tmul_basis_mul_tmul_basis (g x k y h l : G) :
    (basis (ω := ω) h x * basis l y) ⊗ₜ[ℂ] (basis (ω := ω) (h⁻¹ * g) x * basis (l⁻¹ * k) y) =
      if l = x⁻¹ * h * x ∧ g = x * k * x⁻¹ then
        ((theta ω h x y : ℂ) * (theta ω (h⁻¹ * g) x y : ℂ)) •
          (basis h (x * y) ⊗ₜ[ℂ] basis (h⁻¹ * g) (x * y))
      else 0 := by
  rw [basis_mul_basis, basis_mul_basis]
  by_cases hl : l = x⁻¹ * h * x
  · subst hl
    have hg : h⁻¹ * g = x * ((x⁻¹ * h * x)⁻¹ * k) * x⁻¹ ↔ g = x * k * x⁻¹ := by
      rw [show x * ((x⁻¹ * h * x)⁻¹ * k) * x⁻¹ = h⁻¹ * (x * k * x⁻¹) by group, mul_right_inj]
    have hh : h = x * (x⁻¹ * h * x) * x⁻¹ := by group
    by_cases hgk : g = x * k * x⁻¹
    · rw [ite_eq_left hh, ite_eq_left (hg.mpr hgk), ite_eq_left ⟨rfl, hgk⟩,
        TensorProduct.smul_tmul_smul]
    · rw [ite_eq_right (mt hg.mp hgk), TensorProduct.tmul_zero, ite_eq_right fun h' ↦ hgk h'.right]
  · have hh : h ≠ x * l * x⁻¹ := fun h' ↦ hl (by rw [h']; group)
    rw [ite_eq_right hh, TensorProduct.zero_tmul, ite_eq_right fun h' ↦ hl h'.left]

/-- `Δ` is multiplicative on basis elements. This is Equation (2.8). -/
private theorem coproductLinear_basis_mul (g x k y : G) :
    coproductLinear (ω := ω) (basis g x * basis k y) =
      coproductLinear (ω := ω) (basis g x) * coproductLinear (ω := ω) (basis k y) := by
  rw [coproductLinear_basis, coproductLinear_basis, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    tmul_basis_mul_tmul_basis]
  by_cases hgk : g = x * k * x⁻¹
  · subst hgk
    rw [basis_mul_basis, ite_eq_left rfl, map_smul, coproductLinear_basis, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Fintype.sum_eq_single (x⁻¹ * h * x) fun l hl ↦ by simp [hl]]
    simp only [and_self, ite_true, smul_smul]
    congr 1
    have hsc : theta ω (x * k * x⁻¹) x y * gamma ω (x * y) h (h⁻¹ * (x * k * x⁻¹)) =
        gamma ω x h (h⁻¹ * (x * k * x⁻¹)) * (gamma ω y (x⁻¹ * h * x) ((x⁻¹ * h * x)⁻¹ * k) *
          (theta ω h x y * theta ω (h⁻¹ * (x * k * x⁻¹)) x y)) :=
      coproduct_mul_scalar ω x k y h
    units_combination hsc
  · simp [basis_mul_basis, hgk]

/-- The coproduct `Δ : D^ω G → D^ω G ⊗ D^ω G` as a `ℂ`-algebra homomorphism,
`Δ(δ_g x̄) = ∑_{h ∈ G} γ_x(h, h⁻¹g) δ_h x̄ ⊗ δ_{h⁻¹g} x̄`. -/
noncomputable def coproduct :
    TwistedDouble G ω →ₐ[ℂ] TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω :=
  AlgHom.ofLinearMap coproductLinear
    (by
      -- `Δ(1) = ∑_g ∑_h δ_h ē ⊗ δ_{h⁻¹g} ē`, and `(h, g) ↦ (h, h⁻¹g)` is a bijection.
      rw [one_eq_sum_basis, map_sum, one_tensor2]
      simp_rw [coproductLinear_basis, gamma_one_index, Units.val_one, one_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦
        Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun g ↦ by simp)
    (by
      intro a b
      rw [eq_sum_basis a, eq_sum_basis b]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
        coproductLinear_basis_mul])

/-- `Δ(δ_g x̄) = ∑_h γ_x(h, h⁻¹g) δ_h x̄ ⊗ δ_{h⁻¹g} x̄`. -/
@[simp]
theorem coproduct_basis (g x : G) :
    coproduct (ω := ω) (basis g x) =
      ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) • (basis h x ⊗ₜ[ℂ] basis (h⁻¹ * g) x) :=
  coproductLinear_basis g x

/-- The counit `ε : D^ω G → ℂ`, `ε(δ_g x̄) = δ_{g, e}`, as a `ℂ`-algebra homomorphism. In
coordinates, `ε(a) = ∑_x a_{e, x}`. -/
def counit : TwistedDouble G ω →ₐ[ℂ] ℂ where
  toFun a := ∑ x : G, a.coeff (1, x)
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_coeff, theta_one_index, Units.val_one, mul_one]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun z ↦ by simp
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- `ε(δ_g x̄) = δ_{g, e}`. -/
@[simp]
theorem counit_basis (g x : G) :
    counit (ω := ω) (basis g x) = if g = 1 then 1 else 0 := by
  -- Unfold `counit` on a basis element.
  change ∑ y : G, (basis (ω := ω) g x).coeff (1, y) = _
  rw [Fintype.sum_eq_single x fun y hy ↦ by simp [hy]]
  simp [eq_comm]

/-! ### The associator `Φ` and quasi-coassociativity

`Φ = ∑_{g, h, k} ω(g, h, k) δ_g ē ⊗ δ_h ē ⊗ δ_k ē` is a combination of the commuting
idempotents `δ_g ē ⊗ δ_h ē ⊗ δ_k ē`, so multiplying a triple tensor of basis elements by `Φ` on
either side rescales it. Quasi-coassociativity `(Δ ⊗ 1)Δ(a) · Φ = Φ · (1 ⊗ Δ)Δ(a)` then
reduces to Equation (2.9), `gamma_cocycle`. -/

/-- The associator `Φ = ∑_{g, h, k} ω(g, h, k) δ_g ē ⊗ δ_h ē ⊗ δ_k ē` of the quasi-Hopf
algebra `D^ω G`, as an element of `(D^ω G ⊗ D^ω G) ⊗ D^ω G`. -/
noncomputable def phi :
    (TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω) ⊗[ℂ] TwistedDouble G ω :=
  ∑ g : G, ∑ h : G, ∑ k : G,
    (ω.ω g h k : ℂ) • ((basis g 1 ⊗ₜ[ℂ] basis h 1) ⊗ₜ[ℂ] basis k 1)

/-- The inverse associator `Φ⁻¹ = ∑_{g, h, k} ω(g, h, k)⁻¹ δ_g ē ⊗ δ_h ē ⊗ δ_k ē`. -/
noncomputable def phiInv :
    (TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω) ⊗[ℂ] TwistedDouble G ω :=
  ∑ g : G, ∑ h : G, ∑ k : G,
    (((ω.ω g h k)⁻¹ : ℂˣ) : ℂ) • ((basis g 1 ⊗ₜ[ℂ] basis h 1) ⊗ₜ[ℂ] basis k 1)

/-- The element `∑_{g, h, k} c(g, h, k) δ_g ē ⊗ δ_h ē ⊗ δ_k ē` of `(D^ω G ⊗ D^ω G) ⊗ D^ω G`.
The associator `Φ` is `diag₃ ω`, its inverse is `diag₃ ω⁻¹`, and the unit is `diag₃ 1`. -/
private noncomputable def diag₃ (c : G → G → G → ℂ) :
    (TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω) ⊗[ℂ] TwistedDouble G ω :=
  ∑ g : G, ∑ h : G, ∑ k : G, c g h k • ((basis g 1 ⊗ₜ[ℂ] basis h 1) ⊗ₜ[ℂ] basis k 1)

/-- `diag₃ c · (δ_{a₁} x̄₁ ⊗ δ_{a₂} x̄₂ ⊗ δ_{a₃} x̄₃) = c(a₁, a₂, a₃) δ_{a₁} x̄₁ ⊗ δ_{a₂} x̄₂ ⊗
δ_{a₃} x̄₃`. -/
private lemma diag₃_mul_tmul (c : G → G → G → ℂ) (a₁ x₁ a₂ x₂ a₃ x₃ : G) :
    diag₃ c * ((basis (ω := ω) a₁ x₁ ⊗ₜ[ℂ] basis a₂ x₂) ⊗ₜ[ℂ] basis a₃ x₃) =
      c a₁ a₂ a₃ • ((basis a₁ x₁ ⊗ₜ[ℂ] basis a₂ x₂) ⊗ₜ[ℂ] basis a₃ x₃) := by
  simp only [diag₃, Finset.sum_mul, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    basis_one_mul_basis]
  rw [Fintype.sum_eq_single a₁ fun g hg ↦ by simp [hg],
    Fintype.sum_eq_single a₂ fun h hh ↦ by simp [hh],
    Fintype.sum_eq_single a₃ fun k hk ↦ by simp [hk]]
  simp

/-- `(δ_{a₁} x̄₁ ⊗ δ_{a₂} x̄₂ ⊗ δ_{a₃} x̄₃) · diag₃ c` is the same triple tensor rescaled by
`c(x₁⁻¹a₁x₁, x₂⁻¹a₂x₂, x₃⁻¹a₃x₃)`. -/
private lemma tmul_mul_diag₃ (c : G → G → G → ℂ) (a₁ x₁ a₂ x₂ a₃ x₃ : G) :
    ((basis (ω := ω) a₁ x₁ ⊗ₜ[ℂ] basis a₂ x₂) ⊗ₜ[ℂ] basis a₃ x₃) * diag₃ c =
      c (x₁⁻¹ * a₁ * x₁) (x₂⁻¹ * a₂ * x₂) (x₃⁻¹ * a₃ * x₃) •
        ((basis a₁ x₁ ⊗ₜ[ℂ] basis a₂ x₂) ⊗ₜ[ℂ] basis a₃ x₃) := by
  simp only [diag₃, Finset.mul_sum, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    basis_mul_basis_one]
  rw [Fintype.sum_eq_single (x₁⁻¹ * a₁ * x₁) fun g hg ↦ by simp [hg.symm],
    Fintype.sum_eq_single (x₂⁻¹ * a₂ * x₂) fun h hh ↦ by simp [hh.symm],
    Fintype.sum_eq_single (x₃⁻¹ * a₃ * x₃) fun k hk ↦ by simp [hk.symm]]
  simp

/-- The elements `diag₃ c` multiply pointwise. -/
private lemma diag₃_mul_diag₃ (c d : G → G → G → ℂ) :
    diag₃ (ω := ω) c * diag₃ d = diag₃ fun g h k ↦ c g h k * d g h k := by
  conv_lhs => rw [diag₃.eq_1 d]
  simp only [Finset.mul_sum, mul_smul_comm, diag₃_mul_tmul, smul_smul, mul_comm (d _ _ _)]
  rfl

/-- The unit of `(D^ω G ⊗ D^ω G) ⊗ D^ω G` is `∑_{g, h, k} δ_g ē ⊗ δ_h ē ⊗ δ_k ē`. -/
private lemma diag₃_one :
    diag₃ (ω := ω) (fun _ _ _ ↦ 1) = 1 := by
  rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, one_eq_sum_basis]
  simp only [diag₃, one_smul, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm

/-- `Φ = diag₃ ω`. -/
private lemma phi_eq_diag₃ : phi (ω := ω) = diag₃ fun g h k ↦ (ω.ω g h k : ℂ) := rfl

/-- `Φ⁻¹ = diag₃ ω⁻¹`. -/
private lemma phiInv_eq_diag₃ :
    phiInv (ω := ω) = diag₃ fun g h k ↦ (((ω.ω g h k)⁻¹ : ℂˣ) : ℂ) := rfl

/-- `Φ · Φ⁻¹ = 1`. -/
theorem phi_mul_phiInv : phi (ω := ω) * phiInv (ω := ω) = 1 := by
  simp [phi_eq_diag₃, phiInv_eq_diag₃, diag₃_mul_diag₃, diag₃_one]

/-- `Φ⁻¹ · Φ = 1`. -/
theorem phiInv_mul_phi : phiInv (ω := ω) * phi (ω := ω) = 1 := by
  simp [phi_eq_diag₃, phiInv_eq_diag₃, diag₃_mul_diag₃, diag₃_one]

/-- `(Δ ⊗ 1)Δ(δ_g x̄) = ∑_{u, a} γ_x(u, u⁻¹g) γ_x(a, a⁻¹u) (δ_a x̄ ⊗ δ_{a⁻¹u} x̄) ⊗ δ_{u⁻¹g} x̄`. -/
private lemma rTensor_coproduct_basis (g x : G) :
    coproduct.toLinearMap.rTensor (TwistedDouble G ω) (coproduct (basis g x)) =
      ∑ u : G, ∑ a : G, ((gamma ω x u (u⁻¹ * g) : ℂ) * (gamma ω x a (a⁻¹ * u) : ℂ)) •
        ((basis a x ⊗ₜ[ℂ] basis (a⁻¹ * u) x) ⊗ₜ[ℂ] basis (u⁻¹ * g) x) := by
  simp only [coproduct_basis, map_sum, map_smul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    TensorProduct.sum_tmul, Finset.smul_sum, ← TensorProduct.smul_tmul', smul_smul]

/-- `(1 ⊗ Δ)Δ(δ_g x̄) = ∑_{a, b} γ_x(a, a⁻¹g) γ_x(b, b⁻¹a⁻¹g) δ_a x̄ ⊗ (δ_b x̄ ⊗ δ_{b⁻¹a⁻¹g} x̄)`,
rebracketed to the left. -/
private lemma lTensor_coproduct_basis (g x : G) :
    (TensorProduct.assoc ℂ (TwistedDouble G ω) (TwistedDouble G ω) (TwistedDouble G ω)).symm
        (coproduct.toLinearMap.lTensor (TwistedDouble G ω) (coproduct (basis g x))) =
      ∑ a : G, ∑ b : G, ((gamma ω x a (a⁻¹ * g) : ℂ) * (gamma ω x b (b⁻¹ * (a⁻¹ * g)) : ℂ)) •
        ((basis a x ⊗ₜ[ℂ] basis b x) ⊗ₜ[ℂ] basis (b⁻¹ * (a⁻¹ * g)) x) := by
  simp only [coproduct_basis, map_sum, map_smul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.assoc_symm_tmul,
    Finset.smul_sum, smul_smul]

/-- Quasi-coassociativity on a basis element `δ_g x̄`. Both sides are combinations of the
tensors `(δ_a x̄ ⊗ δ_b x̄) ⊗ δ_c x̄` with `abc = g`, and the coefficients agree by
Equation (2.9). -/
private lemma quasi_coassoc_basis (g x : G) :
    coproduct.toLinearMap.rTensor (TwistedDouble G ω) (coproduct (basis g x)) * phi =
      phi * (TensorProduct.assoc ℂ (TwistedDouble G ω) (TwistedDouble G ω)
        (TwistedDouble G ω)).symm
        (coproduct.toLinearMap.lTensor (TwistedDouble G ω) (coproduct (basis g x))) := by
  rw [rTensor_coproduct_basis, lTensor_coproduct_basis, phi_eq_diag₃]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, tmul_mul_diag₃,
    diag₃_mul_tmul, smul_smul]
  -- Match the summand `(u, a)` on the left with the summand `(a, a⁻¹u)` on the right.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun u ↦ ?_
  have hu : (a⁻¹ * u)⁻¹ * (a⁻¹ * g) = u⁻¹ * g := by group
  simp only [Equiv.coe_mulLeft, hu]
  congr 1
  have hγ : gamma ω x u (u⁻¹ * g) * gamma ω x a (a⁻¹ * u) *
        ω.ω (x⁻¹ * a * x) (x⁻¹ * (a⁻¹ * u) * x) (x⁻¹ * (u⁻¹ * g) * x) =
      gamma ω x a (a⁻¹ * g) * gamma ω x (a⁻¹ * u) (u⁻¹ * g) * ω.ω a (a⁻¹ * u) (u⁻¹ * g) :=
    quasi_coassoc_scalar ω x a u g
  units_combination hγ

/-- **Quasi-coassociativity** of `D^ω G` (Section 2.2):
`(Δ ⊗ 1)Δ(a) · Φ = Φ · (1 ⊗ Δ)Δ(a)`, that is `(Δ ⊗ 1)Δ(a) = Φ (1 ⊗ Δ)Δ(a) Φ⁻¹`. Here `Φ` lives
in `(D^ω G ⊗ D^ω G) ⊗ D^ω G`, and `(1 ⊗ Δ)Δ(a)` is moved there by `TensorProduct.assoc`. -/
theorem quasi_coassoc (a : TwistedDouble G ω) :
    ((coproduct.toLinearMap.rTensor (TwistedDouble G ω)) (coproduct a)) * phi =
      phi * (TensorProduct.assoc ℂ (TwistedDouble G ω) (TwistedDouble G ω)
        (TwistedDouble G ω)).symm
        ((coproduct.toLinearMap.lTensor (TwistedDouble G ω)) (coproduct a)) := by
  rw [eq_sum_basis a]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    quasi_coassoc_basis]

/-! ### The antipode `S` and the elements `α`, `β`

`S(δ_h ḡ) = θ_{h⁻¹}(g, g⁻¹)⁻¹ γ_g(h, h⁻¹)⁻¹ δ_{g⁻¹h⁻¹g} ḡ⁻¹`, with `α = 1` and
`β = ∑_g ω(g, g⁻¹, g) δ_g ē`. The antipode is an algebra anti-homomorphism, and its square is
conjugation by `β`. -/

/-- The antipode `S : D^ω G → D^ω G`,
`S(δ_h ḡ) = θ_{h⁻¹}(g, g⁻¹)⁻¹ γ_g(h, h⁻¹)⁻¹ δ_{g⁻¹h⁻¹g} ḡ⁻¹`, as a linear map. It is an algebra
anti-homomorphism by `antipode_one` and `antipode_mul`. -/
noncomputable def antipode : TwistedDouble G ω →ₗ[ℂ] TwistedDouble G ω :=
  stdBasis.constr ℂ fun p ↦
    ((((theta ω p.fst⁻¹ p.snd p.snd⁻¹ * gamma ω p.snd p.fst p.fst⁻¹)⁻¹ : ℂˣ) : ℂ)) •
      basis (p.snd⁻¹ * p.fst⁻¹ * p.snd) p.snd⁻¹

/-- `S(δ_h ḡ) = θ_{h⁻¹}(g, g⁻¹)⁻¹ γ_g(h, h⁻¹)⁻¹ δ_{g⁻¹h⁻¹g} ḡ⁻¹`. -/
@[simp]
theorem antipode_basis (h g : G) :
    antipode (ω := ω) (basis h g) =
      ((((theta ω h⁻¹ g g⁻¹ * gamma ω g h h⁻¹)⁻¹ : ℂˣ) : ℂ)) •
        basis (g⁻¹ * h⁻¹ * g) g⁻¹ := by
  rw [← stdBasis_apply (h, g), antipode, Module.Basis.constr_basis]

/-- `S(1) = 1`. -/
@[simp]
theorem antipode_one : antipode (ω := ω) 1 = 1 := by
  rw [one_eq_sum_basis, map_sum]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp

/-- `S(δ_g x̄ · δ_k ȳ) = S(δ_k ȳ) · S(δ_g x̄)`. Both sides vanish unless `g = x k x⁻¹`, and
then the coefficients agree by `antipode_anti_mul_scalar`. -/
private theorem antipode_basis_mul (g x k y : G) :
    antipode (ω := ω) (basis g x * basis k y) =
      antipode (ω := ω) (basis k y) * antipode (ω := ω) (basis g x) := by
  have hcond : y⁻¹ * k⁻¹ * y = y⁻¹ * (x⁻¹ * g⁻¹ * x) * y⁻¹⁻¹ ↔ g = x * k * x⁻¹ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; group⟩
    have hk : k⁻¹ = x⁻¹ * g⁻¹ * x :=
      calc k⁻¹ = y * (y⁻¹ * k⁻¹ * y) * y⁻¹ := by group
        _ = y * (y⁻¹ * (x⁻¹ * g⁻¹ * x) * y⁻¹⁻¹) * y⁻¹ := by rw [h]
        _ = x⁻¹ * g⁻¹ * x := by group
    calc g = (x * (x⁻¹ * g⁻¹ * x) * x⁻¹)⁻¹ := by group
      _ = x * k * x⁻¹ := by rw [← hk]; group
  rw [basis_mul_basis, antipode_basis, antipode_basis, smul_mul_assoc, mul_smul_comm,
    basis_mul_basis]
  by_cases hgk : g = x * k * x⁻¹
  · subst hgk
    have hidx : basis (ω := ω) ((x * y)⁻¹ * (x * k * x⁻¹)⁻¹ * (x * y)) (x * y)⁻¹ =
        basis (y⁻¹ * k⁻¹ * y) (y⁻¹ * x⁻¹) := by
      congr 1 <;> group
    rw [ite_eq_left rfl, ite_eq_left (hcond.mpr rfl), map_smul, antipode_basis, hidx, smul_smul,
      smul_smul, smul_smul]
    congr 1
    units_combination antipode_anti_mul_scalar ω x k y
  · rw [ite_eq_right hgk, ite_eq_right (mt hcond.mp hgk), map_zero, smul_zero, smul_zero]

/-- The antipode is an algebra anti-homomorphism: `S(a b) = S(b) S(a)`. -/
theorem antipode_mul (a b : TwistedDouble G ω) :
    antipode (a * b) = antipode b * antipode a := by
  -- Both sides are bilinear in `(a, b)`, so it suffices to compare them on basis elements.
  have h : (LinearMap.mul ℂ (TwistedDouble G ω)).compr₂ antipode =
      (LinearMap.mul ℂ (TwistedDouble G ω)).flip.compl₁₂ antipode antipode :=
    linearMap_ext_basis fun g x ↦ linearMap_ext_basis fun k y ↦ antipode_basis_mul g x k y
  exact LinearMap.congr_fun₂ h a b

/-- The element `α = 1` of the quasi-Hopf structure on `D^ω G`. -/
def alphaElem : TwistedDouble G ω := 1

/-- The element `β = ∑_{g ∈ G} ω(g, g⁻¹, g) δ_g ē` of the quasi-Hopf structure on `D^ω G`. -/
def betaElem : TwistedDouble G ω :=
  ∑ g : G, (ω.ω g g⁻¹ g : ℂ) • basis g 1

/-- The inverse `β⁻¹ = ∑_{g ∈ G} ω(g, g⁻¹, g)⁻¹ δ_g ē`. -/
def betaElemInv : TwistedDouble G ω :=
  ∑ g : G, (((ω.ω g g⁻¹ g)⁻¹ : ℂˣ) : ℂ) • basis g 1

/-- `β = ∑_g ω(g, g⁻¹, g) δ_g ē`, as a rewriting rule. -/
theorem betaElem_def :
    betaElem (ω := ω) = ∑ g : G, (ω.ω g g⁻¹ g : ℂ) • basis g 1 := by
  unfold betaElem; rfl

/-- `β⁻¹ = ∑_g ω(g, g⁻¹, g)⁻¹ δ_g ē`, as a rewriting rule. -/
theorem betaElemInv_def :
    betaElemInv (ω := ω) = ∑ g : G, (((ω.ω g g⁻¹ g)⁻¹ : ℂˣ) : ℂ) • basis g 1 := by
  unfold betaElemInv; rfl

/-- `β · β⁻¹ = 1`. -/
theorem betaElem_mul_inv : betaElem (ω := ω) * betaElemInv (ω := ω) = 1 := by
  rw [betaElemInv_def, Finset.mul_sum, one_eq_sum_basis]
  simp [betaElem_def, sum_smul_basis_one_mul, smul_smul]

/-- `β⁻¹ · β = 1`. -/
theorem betaElemInv_mul : betaElemInv (ω := ω) * betaElem (ω := ω) = 1 := by
  rw [betaElem_def, Finset.mul_sum, one_eq_sum_basis]
  simp [betaElemInv_def, sum_smul_basis_one_mul, smul_smul]

/-- `S(β) = β⁻¹`. -/
theorem antipode_betaElem : antipode (ω := ω) betaElem = betaElemInv := by
  rw [betaElem_def, betaElemInv_def, map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp [ω.inv_self_eq_inv g]

/-- The square of the antipode is conjugation by `β`: `S²(a) = β⁻¹ a β`. This is the identity
behind the pivotal structure of `Rep(D^ω G)` (Appendix B). -/
theorem antipode_comp_antipode (a : TwistedDouble G ω) :
    antipode (antipode a) = betaElemInv * a * betaElem := by
  have h : antipode ∘ₗ antipode =
      LinearMap.mulRight ℂ betaElem ∘ₗ LinearMap.mulLeft ℂ (betaElemInv (ω := ω)) := by
    refine linearMap_ext_basis fun h g ↦ ?_
    have hidx : (g⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g)⁻¹ * g⁻¹ = h := by group
    have hsc : (theta ω h⁻¹ g g⁻¹ * gamma ω g h h⁻¹)⁻¹ *
          (theta ω (g⁻¹ * h⁻¹ * g)⁻¹ g⁻¹ g⁻¹⁻¹ *
            gamma ω g⁻¹ (g⁻¹ * h⁻¹ * g) (g⁻¹ * h⁻¹ * g)⁻¹)⁻¹ =
        (ω.ω h h⁻¹ h)⁻¹ * ω.ω (g⁻¹ * h * g) (g⁻¹ * h * g)⁻¹ (g⁻¹ * h * g) := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using antipode_sq_scalar ω h g
    calc antipode (antipode (basis h g))
        = ((((theta ω h⁻¹ g g⁻¹ * gamma ω g h h⁻¹)⁻¹ : ℂˣ) : ℂ) *
            (((theta ω (g⁻¹ * h⁻¹ * g)⁻¹ g⁻¹ g⁻¹⁻¹ *
              gamma ω g⁻¹ (g⁻¹ * h⁻¹ * g) (g⁻¹ * h⁻¹ * g)⁻¹)⁻¹ : ℂˣ) : ℂ)) • basis h g := by
          rw [antipode_basis, map_smul, antipode_basis, smul_smul, hidx, inv_inv]
      _ = ((((ω.ω h h⁻¹ h)⁻¹ : ℂˣ) : ℂ) *
            (ω.ω (g⁻¹ * h * g) (g⁻¹ * h * g)⁻¹ (g⁻¹ * h * g) : ℂ)) • basis h g := by
          congr 1
          units_combination hsc
      _ = betaElemInv * basis h g * betaElem := by
          rw [betaElemInv_def, betaElem_def, sum_smul_basis_one_mul, smul_mul_assoc,
            mul_sum_smul_basis_one, smul_smul]
  exact LinearMap.congr_fun h a

/-! ### The `R`-matrix

`R = ∑_{g, h} δ_g ē ⊗ δ_h ḡ`, with inverse
`R⁻¹ = ∑_{g, h} θ_{g h g⁻¹}(g, g⁻¹)⁻¹ δ_g ē ⊗ δ_h ḡ⁻¹`. -/

/-- The universal `R`-matrix `R = ∑_{g, h ∈ G} δ_g ē ⊗ δ_h ḡ` of `D^ω G`. -/
noncomputable def rMatrix : TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω :=
  ∑ g : G, ∑ h : G, basis g 1 ⊗ₜ[ℂ] basis h g

/-- The inverse `R⁻¹ = ∑_{g, h ∈ G} θ_{g h g⁻¹}(g, g⁻¹)⁻¹ δ_g ē ⊗ δ_h ḡ⁻¹` of the `R`-matrix. -/
noncomputable def rMatrixInv : TwistedDouble G ω ⊗[ℂ] TwistedDouble G ω :=
  ∑ g : G, ∑ h : G,
    (((theta ω (g * h * g⁻¹) g g⁻¹)⁻¹ : ℂˣ) : ℂ) • (basis g 1 ⊗ₜ[ℂ] basis h g⁻¹)

/-- `R · R⁻¹ = 1`: in the product only `(δ_g ē ⊗ δ_h ḡ)(δ_g ē ⊗ δ_{g⁻¹hg} ḡ⁻¹)` survives, and it
equals `θ_h(g, g⁻¹) δ_g ē ⊗ δ_h ē`. -/
theorem rMatrix_mul_inv : rMatrix (ω := ω) * rMatrixInv (ω := ω) = 1 := by
  rw [one_tensor2, rMatrix, rMatrixInv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Finset.mul_sum, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    basis_one_mul_basis]
  have hconj : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
  rw [Fintype.sum_eq_single g fun g' hg' ↦ by simp [hg'.symm],
    Fintype.sum_eq_single (g⁻¹ * h * g) fun h' hh' ↦ by
      have hne : h ≠ g * h' * g⁻¹ := fun heq ↦ hh' (by rw [heq]; group)
      simp [basis_mul_basis, hne]]
  simp [hconj, TensorProduct.tmul_smul, smul_smul]

/-- `R⁻¹ · R = 1`: in the product only `(δ_g ē ⊗ δ_h ḡ⁻¹)(δ_g ē ⊗ δ_{ghg⁻¹} ḡ)` survives, and it
equals `θ_h(g⁻¹, g) δ_g ē ⊗ δ_h ē` with `θ_h(g⁻¹, g) = θ_{ghg⁻¹}(g, g⁻¹)`. -/
theorem rMatrixInv_mul : rMatrixInv (ω := ω) * rMatrix (ω := ω) = 1 := by
  rw [one_tensor2, rMatrix, rMatrixInv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Finset.mul_sum, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    basis_one_mul_basis]
  have hconj : h = g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ := by group
  have hθ : (((theta ω (g * h * g⁻¹) g g⁻¹)⁻¹ : ℂˣ) : ℂ) * (theta ω h g⁻¹ g : ℂ) = 1 := by
    rw [← Units.val_mul, Units.val_eq_one, theta_inv_self_eq_theta_conj, inv_mul_cancel]
  rw [Fintype.sum_eq_single g fun g' hg' ↦ by simp [hg'.symm],
    Fintype.sum_eq_single (g * h * g⁻¹) fun h' hh' ↦ by
      have hne : h ≠ g⁻¹ * h' * g := fun heq ↦ hh' (by rw [heq]; group)
      simp [basis_mul_basis, hne]]
  rw [ite_eq_left rfl, basis_mul_basis, ite_eq_left hconj, TensorProduct.tmul_smul, smul_smul,
    inv_mul_cancel, hθ, one_smul]

/-! ### The ribbon element `v`

`v = ∑_g ω(g⁻¹, g, g⁻¹) δ_g ḡ⁻¹`, with inverse `v⁻¹ = ∑_g δ_g ḡ`. Both are central, and the
antipode fixes them. -/

/-- The ribbon element `v = ∑_{g ∈ G} ω(g⁻¹, g, g⁻¹) δ_g ḡ⁻¹` of `D^ω G`. -/
def ribbon : TwistedDouble G ω :=
  ∑ g : G, (ω.ω g⁻¹ g g⁻¹ : ℂ) • basis g g⁻¹

/-- The inverse ribbon element `v⁻¹ = ∑_{g ∈ G} δ_g ḡ`. It acts on `Rep(D^ω G)` as the twist. -/
def ribbonInv : TwistedDouble G ω :=
  ∑ g : G, basis g g

/-- `v = ∑_g ω(g⁻¹, g, g⁻¹) δ_g ḡ⁻¹`, as a rewriting rule. -/
theorem ribbon_def :
    ribbon (ω := ω) = ∑ g : G, (ω.ω g⁻¹ g g⁻¹ : ℂ) • basis g g⁻¹ := by
  unfold ribbon; rfl

/-- `v⁻¹ = ∑_g δ_g ḡ`, as a rewriting rule. -/
theorem ribbonInv_def :
    ribbonInv (ω := ω) = ∑ g : G, basis g g := by
  unfold ribbonInv; rfl

/-- `S(v⁻¹) = v⁻¹`. This makes the twist of `Rep(D^ω G)` compatible with duals. -/
theorem antipode_ribbonInv : antipode (ω := ω) ribbonInv = ribbonInv := by
  rw [ribbonInv_def, map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  rw [antipode_basis, antipode_ribbonInv_scalar, Units.val_one, one_smul, Equiv.inv_apply,
    inv_mul_cancel_right]

/-- `δ_k k̄⁻¹ · δ_h ḡ = δ_{k, h} θ_h(h⁻¹, g) δ_h (h⁻¹g)̄`: left multiplication by a summand of
the ribbon element. -/
private lemma basis_inv_mul_basis (k h g : G) :
    basis (ω := ω) k k⁻¹ * basis h g =
      if k = h then (theta ω h h⁻¹ g : ℂ) • basis h (h⁻¹ * g) else 0 := by
  have hcond : k = k⁻¹ * h * k⁻¹⁻¹ ↔ k = h := by
    rw [inv_inv, eq_comm, inv_conj_eq_iff, mul_inv_cancel_right, eq_comm]
  by_cases hkh : k = h
  · subst hkh; rw [basis_mul_basis, ite_eq_left (hcond.mpr rfl), ite_eq_left rfl]
  · rw [basis_mul_basis, ite_eq_right (mt hcond.mp hkh), ite_eq_right hkh]

/-- `δ_k k̄ · δ_h ḡ = δ_{k, h} θ_h(h, g) δ_h (hg)̄`: left multiplication by a summand of the
inverse ribbon element. -/
private lemma basis_self_mul_basis (k h g : G) :
    basis (ω := ω) k k * basis h g =
      if k = h then (theta ω h h g : ℂ) • basis h (h * g) else 0 := by
  have hcond : k = k * h * k⁻¹ ↔ k = h := by
    rw [eq_mul_inv_iff_mul_eq, mul_right_inj]
  by_cases hkh : k = h
  · subst hkh; rw [basis_mul_basis, ite_eq_left (hcond.mpr rfl), ite_eq_left rfl]
  · rw [basis_mul_basis, ite_eq_right (mt hcond.mp hkh), ite_eq_right hkh]

/-- `v · v⁻¹ = 1`, by `θ_g(g⁻¹, g) = ω(g, g⁻¹, g) = ω(g⁻¹, g, g⁻¹)⁻¹`. -/
theorem ribbon_mul_inv : ribbon (ω := ω) * ribbonInv (ω := ω) = 1 := by
  rw [ribbon_def, ribbonInv_def, one_eq_sum_basis, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hsc : (ω.ω g⁻¹ g g⁻¹ : ℂ) * (theta ω g g⁻¹ g : ℂ) = 1 := by
    rw [← Units.val_mul, Units.val_eq_one, ribbon_mul_inv_scalar]
  rw [Finset.mul_sum, Fintype.sum_eq_single g fun h hh ↦ by
    rw [smul_mul_assoc, basis_inv_mul_basis, ite_eq_right hh.symm, smul_zero]]
  rw [smul_mul_assoc, basis_inv_mul_basis, ite_eq_left rfl, smul_smul, inv_mul_cancel,
    hsc, one_smul]

/-- `v⁻¹ · v = 1`, by `θ_g(g, g⁻¹) = ω(g, g⁻¹, g) = ω(g⁻¹, g, g⁻¹)⁻¹`. -/
theorem ribbonInv_mul : ribbonInv (ω := ω) * ribbon (ω := ω) = 1 := by
  rw [ribbon_def, ribbonInv_def, one_eq_sum_basis, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hsc : (ω.ω g⁻¹ g g⁻¹ : ℂ) * (theta ω g g g⁻¹ : ℂ) = 1 := by
    rw [← Units.val_mul, Units.val_eq_one, ribbonInv_mul_scalar]
  rw [Finset.mul_sum, Fintype.sum_eq_single g fun h hh ↦ by
    rw [mul_smul_comm, basis_self_mul_basis, ite_eq_right hh.symm, smul_zero]]
  rw [mul_smul_comm, basis_self_mul_basis, ite_eq_left rfl, smul_smul, mul_inv_cancel,
    hsc, one_smul]

/-- The ribbon element `v` is central in `D^ω G`. On a basis element, with `k = g⁻¹hg`,
`v · δ_h ḡ = ω(h⁻¹, h, h⁻¹) θ_h(h⁻¹, g) δ_h (h⁻¹g)̄` and
`δ_h ḡ · v = ω(k⁻¹, k, k⁻¹) θ_h(g, k⁻¹) δ_h (gk⁻¹)̄`, which agree by `ribbon_central_scalar`. -/
theorem ribbon_mul_comm (a : TwistedDouble G ω) : ribbon * a = a * ribbon := by
  have h : LinearMap.mulLeft ℂ (ribbon (ω := ω)) = LinearMap.mulRight ℂ ribbon := by
    refine linearMap_ext_basis fun h g ↦ ?_
    have hk : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
    have hidx : g * (g⁻¹ * h * g)⁻¹ = h⁻¹ * g := by group
    calc ribbon * basis h g
        = ((ω.ω h⁻¹ h h⁻¹ : ℂ) * (theta ω h h⁻¹ g : ℂ)) • basis h (h⁻¹ * g) := by
          rw [ribbon_def, Finset.sum_mul, Fintype.sum_eq_single h fun k hk ↦ by
            rw [smul_mul_assoc, basis_inv_mul_basis, ite_eq_right hk, smul_zero]]
          rw [smul_mul_assoc, basis_inv_mul_basis, ite_eq_left rfl, smul_smul]
      _ = ((ω.ω (g⁻¹ * h * g)⁻¹ (g⁻¹ * h * g) (g⁻¹ * h * g)⁻¹ : ℂ) *
            (theta ω h g (g⁻¹ * h * g)⁻¹ : ℂ)) • basis h (h⁻¹ * g) := by
          congr 1
          units_combination ribbon_central_scalar ω h g
      _ = basis h g * ribbon := by
          rw [ribbon_def, Finset.mul_sum, Fintype.sum_eq_single (g⁻¹ * h * g) fun k hk ↦ by
            have hne : h ≠ g * k * g⁻¹ := fun heq ↦ hk (by rw [heq]; group)
            rw [mul_smul_comm, basis_mul_basis, ite_eq_right hne, smul_zero]]
          rw [mul_smul_comm, basis_mul_basis, ite_eq_left hk, smul_smul, hidx]
  exact LinearMap.congr_fun h a

/-- The inverse ribbon element `v⁻¹` is central in `D^ω G`. -/
theorem ribbonInv_mul_comm (a : TwistedDouble G ω) : ribbonInv * a = a * ribbonInv := by
  calc ribbonInv * a = ribbonInv * (a * (ribbon * ribbonInv)) := by rw [ribbon_mul_inv, mul_one]
    _ = ribbonInv * ((a * ribbon) * ribbonInv) := by rw [mul_assoc]
    _ = ribbonInv * ((ribbon * a) * ribbonInv) := by rw [ribbon_mul_comm]
    _ = (ribbonInv * ribbon) * a * ribbonInv := by simp only [mul_assoc]
    _ = a * ribbonInv := by rw [ribbonInv_mul, one_mul]

end FintypeGroup

end TwistedDouble

end Papers.arxiv_1808_05060

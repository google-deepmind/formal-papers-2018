module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

/-!
# Cocycle identities for the twisted quantum double `D^ω G`

Everything in arXiv:1808.05060v3 is built from a normalized 3-cocycle `ω` on a group `G` and two
families of 2-cochains derived from it:

* `theta ω g x y`, written `θ_g(x, y)` in Equation (2.1), which twists the multiplication of
  `D^ω G`;
* `gamma ω x h l`, written `γ_x(h, l)` in Section 2.2, which twists its comultiplication.

Section 2.2 remarks that every axiom of the ribbon quasi-Hopf algebra `D^ω G` "follows from the
cocycle condition" and reduces to one of three identities, Equations (2.7) to (2.9). These are
`theta_cocycle`, `theta_gamma_rel` and `gamma_cocycle` below.

## The `cocycle` tactic

Each such identity says that a product of values of `ω` and their inverses is trivial, and each is
a consequence of finitely many instances of the pentagon equation. The tactic
`cocycle [h₁, …, hₙ] using [w₁, …, wₘ]` proves a goal of this shape in the commutative group `Mˣ`
from the listed identities `hᵢ` (typically `ω.pentagon a b c d` for explicit `a b c d`, or
previously proved identities) together with identities `wⱼ` between words in `G` (needed only when
elements are assumed to commute). It unfolds `θ` and `γ`, puts every group word in free-group
normal form, passes to the additive group `Additive Mˣ`, and lets `grind` find the integer linear
combination of the `hᵢ` that gives the goal. The mathematical content of each proof is therefore
exactly the list of pentagon instances. The variant `cocycle atoms` keeps the values of `θ` and
`γ` folded.

The tactic is local to this file. Every identity of the formalization that needs it is proved
here, with a docstring saying where it is used, and the other modules cite it by name.

## Contents

* `invThreeCocycle`, `pullbackThreeCocycle`: the cocycles `ω⁻¹` and `φ^*(ω)`.
* `theta`, `gamma`, `thetaOnCentralizer`: the derived cochains, and the fact that `θ_a` restricts
  to a normalized 2-cocycle on the centralizer `C(a)`.
* `theta_cocycle`, `theta_gamma_rel`, `gamma_cocycle`: Equations (2.7), (2.8), (2.9).
* Scalar identities for the structure maps of `D^ω G`, for the pivotal structures, for the
  monoidal, braided and rigid structure of `Rep(D^ω G)`, for induction from centralizers, and for
  the equivalence with `Z(Vec_G^{ω⁻¹})`. Each docstring records the axiom it verifies.
* `conjScalar`: the scalar of Equation (2.10), with `conjScalar_self` (behind the `T`-matrix)
  and `conjScalar_mul_swap` (behind unitarity of the `S`-matrix).
* `IsUnitaryThreeCocycle`: cocycles with values of modulus `1`, as assumed throughout the paper.
-/

public section

namespace Papers.arxiv_1808_05060

open CategoryTheory.MonoidalCategory

section GeneralCocycle

variable {G : Type*} [Group G] {M : Type*} [CommMonoid M]

/-! ### The cocycles `ω⁻¹` and `φ^*(ω)` -/

/-- The inverse `ω⁻¹` of a normalized 3-cocycle, `ω⁻¹(g, h, l) = ω(g, h, l)⁻¹`. The Drinfeld
center in Theorem 2.4 is that of `Vec_G^{ω⁻¹}`. -/
def invThreeCocycle (ω : NormalizedThreeCocycle G M) : NormalizedThreeCocycle G M where
  ω g h l := (ω.ω g h l)⁻¹
  pentagon g₁ g₂ g₃ g₄ := by
    have h := congrArg Inv.inv (ω.pentagon g₁ g₂ g₃ g₄)
    simpa [mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  one_mid g h := by simp

/-- Evaluation of `invThreeCocycle ω` on a triple `(g, h, l)`. -/
@[simp]
theorem invThreeCocycle_ω (ω : NormalizedThreeCocycle G M) (g h l : G) :
    (invThreeCocycle ω).ω g h l = (ω.ω g h l)⁻¹ := by
  rfl

/-- `invThreeCocycle` is an involution. -/
@[simp]
theorem invThreeCocycle_inv (ω : NormalizedThreeCocycle G M) :
    invThreeCocycle (invThreeCocycle ω) = ω := by
  ext g h l; simp

/-- The pullback `φ^*(ω)` of a normalized 3-cocycle along a homomorphism `φ : H →* G`
(Lemma 3.4 uses this for `φ ∈ Aut(G)`). -/
def pullbackThreeCocycle {H : Type*} [Monoid H]
    (θ : H →* G) (ω : NormalizedThreeCocycle G M) : NormalizedThreeCocycle H M where
  ω h₁ h₂ h₃ := ω.ω (θ h₁) (θ h₂) (θ h₃)
  pentagon h₁ h₂ h₃ h₄ := by
    simpa [map_mul] using ω.pentagon (θ h₁) (θ h₂) (θ h₃) (θ h₄)
  one_mid h₁ h₂ := by simp

/-- Evaluation of `pullbackThreeCocycle θ ω` on a triple `(h₁, h₂, h₃)`. -/
@[simp]
theorem pullbackThreeCocycle_ω {H : Type*} [Monoid H]
    (θ : H →* G) (ω : NormalizedThreeCocycle G M) (h₁ h₂ h₃ : H) :
    (pullbackThreeCocycle θ ω).ω h₁ h₂ h₃ = ω.ω (θ h₁) (θ h₂) (θ h₃) := by
  rfl

/-! ### The derived cochains `θ` and `γ` -/

/-- The 2-cochain `θ_g(x, y)` of Equation (2.1):
`θ_g(x, y) = ω(g, x, y) ω(x, y, (xy)⁻¹ g (xy)) / ω(x, x⁻¹ g x, y)`. -/
def theta (ω : NormalizedThreeCocycle G M) (g x y : G) : Mˣ :=
  ω.ω g x y * ω.ω x y ((x * y)⁻¹ * g * (x * y)) / ω.ω x (x⁻¹ * g * x) y

/-- Unfolding of `theta ω g x y` (Equation (2.1)). -/
theorem theta_def (ω : NormalizedThreeCocycle G M) (g x y : G) :
    theta ω g x y =
      ω.ω g x y * ω.ω x y ((x * y)⁻¹ * g * (x * y)) / ω.ω x (x⁻¹ * g * x) y := by
  rfl

/-- The 2-cochain `γ_x(h, l)` of Section 2.2:
`γ_x(h, l) = ω(h, l, x) ω(x, x⁻¹ h x, x⁻¹ l x) / ω(h, x, x⁻¹ l x)`. -/
def gamma (ω : NormalizedThreeCocycle G M) (x h l : G) : Mˣ :=
  ω.ω h l x * ω.ω x (x⁻¹ * h * x) (x⁻¹ * l * x) / ω.ω h x (x⁻¹ * l * x)

/-- Unfolding of `gamma ω x h l` (Section 2.2). -/
theorem gamma_def (ω : NormalizedThreeCocycle G M) (x h l : G) :
    gamma ω x h l =
      ω.ω h l x * ω.ω x (x⁻¹ * h * x) (x⁻¹ * l * x) / ω.ω h x (x⁻¹ * l * x) := by
  rfl

/-- `θ_1(x, y) = 1`. -/
@[simp]
theorem theta_one_index (ω : NormalizedThreeCocycle G M) (x y : G) :
    theta ω 1 x y = 1 := by
  simp [theta]

/-- `θ_g(1, y) = 1`. -/
@[simp]
theorem theta_one_left (ω : NormalizedThreeCocycle G M) (g y : G) :
    theta ω g 1 y = 1 := by
  simp [theta]

/-- `θ_g(x, 1) = 1`. -/
@[simp]
theorem theta_one_right (ω : NormalizedThreeCocycle G M) (g x : G) :
    theta ω g x 1 = 1 := by
  simp [theta]

/-- `γ_1(h, l) = 1`. -/
@[simp]
theorem gamma_one_index (ω : NormalizedThreeCocycle G M) (h l : G) :
    gamma ω 1 h l = 1 := by
  simp [gamma]

/-- `γ_x(1, l) = 1`. -/
@[simp]
theorem gamma_one_left (ω : NormalizedThreeCocycle G M) (x l : G) :
    gamma ω x 1 l = 1 := by
  simp [gamma]

/-- `γ_x(h, 1) = 1`. -/
@[simp]
theorem gamma_one_right (ω : NormalizedThreeCocycle G M) (x h : G) :
    gamma ω x h 1 = 1 := by
  simp [gamma]

/-! ### The `cocycle` tactic -/

/-- `cocycle_nf` (in general `cocycle_nf atoms [r₁, …] at h`) unfolds `theta` and `gamma`,
rewrites every word in a group into free-group normal form (right associated, with all
cancellations performed), discards values of a normalized cochain with an argument `1`, and
moves products in `Mˣ` under `Additive.ofMul` to sums in `Additive Mˣ`. Local definitions are
unfolded, and the optional `rᵢ` are used as further rewrite rules. With `atoms`, the values of
`theta` and `gamma` are not unfolded. -/
local syntax (name := cocycleNf) "cocycle_nf" (&" atoms")? (" [" term,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

local macro_rules
  | `(tactic| cocycle_nf $[atoms%$a]? $[ [$rs,*] ]? $[$loc]?) => do
    let rs : Array Lean.Term := (rs.map (·.getElems)).getD #[]
    let rs ← if a.isSome then pure rs else pure (rs ++ #[← `(theta_def), ← `(gamma_def)])
    `(tactic| simp +zetaDelta only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
        mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one, inv_one,
        div_eq_mul_inv, NormalizedThreeCocycle.one_left, NormalizedThreeCocycle.one_mid,
        NormalizedThreeCocycle.one_right, theta_one_index, theta_one_left, theta_one_right,
        gamma_one_index, gamma_one_left, gamma_one_right, ofMul_mul, ofMul_inv, ofMul_one,
        $[$rs:term],*] $[$loc]?)

/-- `cocycle [h₁, …, hₙ] using [w₁, …, wₘ]` proves an identity `a = b` in a commutative group
`Mˣ` between products of values of a normalized 3-cocycle `ω` (possibly written with `theta` and
`gamma`), given

* identities `hᵢ` of the same kind, typically pentagon instances `ω.pentagon g₁ g₂ g₃ g₄` or
  earlier results such as `theta_cocycle ω g x y z`, of which the goal is a product (with
  integer exponents);
* optionally, identities `wⱼ : u = v` between words in the group `G`, needed when the
  cancellation depends on hypotheses such as two elements commuting. Each is used as a rewrite
  rule `u ↦ v`, also on initial segments `u * z ↦ v * z` of longer words, so `u` should be
  reduced and longer than `v`.

Both lists may be omitted. The tactic normalizes the goal and the `hᵢ` with `cocycle_nf`,
which turns them into linear equations in `Additive Mˣ` whose unknowns are the values
`ω(a, b, c)` at group words in normal form, and closes the goal with `grind`.

The variant `cocycle atoms [h₁, …] using [w₁, …]` does not unfold `theta` and `gamma`: their
values are unknowns alongside those of `ω`. Use it when the goal is a formal consequence of
identities between values of `θ` and `γ`. -/
local syntax (name := cocycleTac) "cocycle" (&" atoms")? (" [" term,* "]")?
  (" using" " [" term,* "]")? : tactic

open Lean in
local macro_rules
  | `(tactic| cocycle $[atoms%$a]? $[ [$hs,*] ]? $[ using [$ws,*] ]?) => do
    let hs : Array Term := (hs.map (·.getElems)).getD #[]
    let ws : Array Term := (ws.map (·.getElems)).getD #[]
    let mut tacs : Array (TSyntax `tactic) := #[]
    let mut rules : Array Term := #[]
    for w in ws do
      let hw : Ident ← withFreshMacroScope `(ident| hw)
      let hw' : Ident ← withFreshMacroScope `(ident| hw')
      tacs := tacs.push (← `(tactic| have $hw:ident := $w))
      tacs := tacs.push (← `(tactic| try simp only [mul_assoc] at $hw:ident))
      tacs := tacs.push (← `(tactic| have $hw':ident := fun z ↦ congrArg (· * z) $hw))
      tacs := tacs.push (← `(tactic| try simp only [mul_assoc] at $hw':ident))
      rules := rules.push hw |>.push hw'
    for h in hs do
      tacs := tacs.push (← `(tactic| have hc := congrArg Additive.ofMul $h))
      tacs := tacs.push (← `(tactic| try cocycle_nf $[atoms%$a]? [$rules,*] at hc))
    tacs := tacs.push (← `(tactic| apply Additive.ofMul.injective))
    tacs := tacs.push (← `(tactic| try cocycle_nf $[atoms%$a]? [$rules,*]))
    tacs := tacs.push (← `(tactic| first | done | grind))
    `(tactic| ($[$tacs]*))

/-! ### The three identities of Section 2.2 -/

/-- **Equation (2.7)**: `θ_g(x, y) θ_g(xy, z) = θ_g(x, yz) θ_{x⁻¹gx}(y, z)`.

This is associativity of the multiplication of `D^ω G`. It also shows that `θ_g` restricts to a
2-cocycle on the centralizer `C(g)`; see `instIsFactorSetThetaOnCentralizer`. -/
theorem theta_cocycle (ω : NormalizedThreeCocycle G M) (g x y z : G) :
    theta ω g x y * theta ω g (x * y) z =
      theta ω g x (y * z) * theta ω (x⁻¹ * g * x) y z := by
  cocycle [ω.pentagon g x y z,
    ω.pentagon x (x⁻¹ * g * x) y z,
    ω.pentagon x y ((x * y)⁻¹ * g * (x * y)) z,
    ω.pentagon x y z ((x * y * z)⁻¹ * g * (x * y * z))]

/-- **Equation (2.8)**:
`θ_g(x, y) θ_h(x, y) γ_x(g, h) γ_y(x⁻¹gx, x⁻¹hx) = θ_{gh}(x, y) γ_{xy}(g, h)`.

This says that the comultiplication of `D^ω G` is an algebra homomorphism. -/
theorem theta_gamma_rel (ω : NormalizedThreeCocycle G M) (g h x y : G) :
    theta ω g x y * theta ω h x y * gamma ω x g h *
        gamma ω y (x⁻¹ * g * x) (x⁻¹ * h * x) =
      theta ω (g * h) x y * gamma ω (x * y) g h := by
  cocycle [ω.pentagon g h x y,
    ω.pentagon g x (x⁻¹ * h * x) y,
    ω.pentagon x (x⁻¹ * g * x) (x⁻¹ * h * x) y,
    ω.pentagon g x y ((x * y)⁻¹ * h * (x * y)),
    ω.pentagon x (x⁻¹ * g * x) y ((x * y)⁻¹ * h * (x * y)),
    ω.pentagon x y ((x * y)⁻¹ * g * (x * y)) ((x * y)⁻¹ * h * (x * y))]

/-- **Equation (2.9)**:
`γ_x(g, h) γ_x(gh, k) ω(x⁻¹gx, x⁻¹hx, x⁻¹kx) = γ_x(h, k) γ_x(g, hk) ω(g, h, k)`.

This is quasi-coassociativity of the comultiplication of `D^ω G` with respect to `Φ`. -/
theorem gamma_cocycle (ω : NormalizedThreeCocycle G M) (x g h k : G) :
    gamma ω x g h * gamma ω x (g * h) k * ω.ω (x⁻¹ * g * x) (x⁻¹ * h * x) (x⁻¹ * k * x) =
      gamma ω x h k * gamma ω x g (h * k) * ω.ω g h k := by
  cocycle [ω.pentagon g h k x,
    ω.pentagon g h x (x⁻¹ * k * x),
    ω.pentagon g x (x⁻¹ * h * x) (x⁻¹ * k * x),
    ω.pentagon x (x⁻¹ * g * x) (x⁻¹ * h * x) (x⁻¹ * k * x)]

/-! ### `θ_a` as a 2-cocycle on the centralizer -/

/-- The restriction of `θ_a` to the centralizer `C(a)` of `a ∈ G`. -/
def thetaOnCentralizer (ω : NormalizedThreeCocycle G M) (a : G) :
    Subgroup.centralizer ({a} : Set G) → Subgroup.centralizer ({a} : Set G) → Mˣ :=
  fun x y ↦ theta ω a x.val y.val

/-- Evaluation of `thetaOnCentralizer ω a` on elements of `C(a)`. -/
@[simp]
theorem thetaOnCentralizer_apply (ω : NormalizedThreeCocycle G M) (a : G)
    (x y : Subgroup.centralizer ({a} : Set G)) :
    thetaOnCentralizer ω a x y = theta ω a x.val y.val := by
  rfl

/-- For any `a ∈ G`, the restriction of `θ_a` to `C(a)` is a normalized 2-cocycle
(`TauCeti.IsFactorSet`). This is Equation (2.7) with `x⁻¹ a x = a`. -/
instance instIsFactorSetThetaOnCentralizer {R : Type*} [CommSemiring R]
    (ω : NormalizedThreeCocycle G R) (a : G) :
    TauCeti.IsFactorSet (thetaOnCentralizer ω a) where
  cocycle x y z := by
    have hx : x.val⁻¹ * a * x.val = a := by
      have hxa : a * x.val = x.val * a := x.property a (Set.mem_singleton a)
      rw [mul_assoc, hxa]; group
    have := theta_cocycle ω a x.val y.val z.val
    rw [hx] at this
    simpa [thetaOnCentralizer, mul_comm] using this
  one_left y := theta_one_left ω a y.val

/-! ### Scalar identities for the structure maps of `D^ω G` -/

/-- `θ_{x⁻¹gx}(x⁻¹, x) = θ_g(x, x⁻¹)`: Equation (2.7) at `(x, x⁻¹, x)`. -/
theorem theta_conj_inv_self (ω : NormalizedThreeCocycle G M) (g x : G) :
    theta ω (x⁻¹ * g * x) x⁻¹ x = theta ω g x x⁻¹ := by
  cocycle [theta_cocycle ω g x x⁻¹ x]

/-- For commuting `g` and `h`, `γ_h(g⁻¹, g) = θ_h(g⁻¹, g)`. -/
theorem gamma_inv_self_eq_theta_of_comm (ω : NormalizedThreeCocycle G M) {g h : G}
    (hcomm : g * h = h * g) :
    gamma ω h g⁻¹ g = theta ω h g⁻¹ g := by
  have h₁ : h⁻¹ * g * h = g := by rw [mul_assoc, hcomm, inv_mul_cancel_left]
  have h₂ : h⁻¹ * g⁻¹ * h = g⁻¹ := by
    rw [mul_assoc, (Commute.inv_left (a := g) (b := h) hcomm).eq, inv_mul_cancel_left]
  have h₃ : g * h * g⁻¹ = h := by rw [hcomm, mul_inv_cancel_right]
  cocycle using [h₁, h₂, h₃]

/-- For commuting `g` and `h`, `θ_h(g⁻¹, g) = θ_h(g, g⁻¹)`. -/
theorem theta_inv_self_eq_self_inv_of_comm (ω : NormalizedThreeCocycle G M) {g h : G}
    (hcomm : g * h = h * g) :
    theta ω h g⁻¹ g = theta ω h g g⁻¹ := by
  have h₁ : g⁻¹ * h * g = h := by rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
  have h₂ : g * h * g⁻¹ = h := by rw [hcomm, mul_inv_cancel_right]
  cocycle [theta_cocycle ω h g g⁻¹ g] using [h₁, h₂]

/-- The scalar of Section 2.3.3 (the `T`-matrix derivation): with `a = a_g g a_g⁻¹`,
`θ_a(a_g, g) θ_a(a_g g, a_g⁻¹) / θ_g(a_g⁻¹, a_g) = 1`. -/
theorem tMatrix_conj_scalar_eq_one (ω : NormalizedThreeCocycle G M) (g a_g : G) :
    let a := a_g * g * a_g⁻¹
    theta ω a a_g g * theta ω a (a_g * g) a_g⁻¹ * (theta ω g a_g⁻¹ a_g)⁻¹ = 1 := by
  cocycle [theta_cocycle ω g a_g⁻¹ a_g g,
    ω.pentagon (a_g * g) a_g⁻¹ (a_g * g) a_g⁻¹,
    ω.pentagon a_g⁻¹ (a_g * g) a_g⁻¹ (a_g * g)]

/-- Coevaluation is a morphism of `D^ω G`-modules: with `a = x g x⁻¹`,
`ω(g, g⁻¹, g) γ_x(a, a⁻¹) = ω(a, a⁻¹, a) γ_x(a⁻¹, a)`.
This is Equation (2.9) at `(a, a⁻¹, a)`. -/
theorem coev_gamma_scalar (ω : NormalizedThreeCocycle G M) (g x : G) :
    let a := x * g * x⁻¹
    ω.ω g g⁻¹ g * gamma ω x a a⁻¹ = ω.ω a a⁻¹ a * gamma ω x a⁻¹ a := by
  intro a
  cocycle [gamma_cocycle ω x a a⁻¹ a]

/-- The antipode `S` of `D^ω G` is an algebra anti-homomorphism. Writing
`s(a, b) = (θ_{a⁻¹}(b, b⁻¹) γ_b(a, a⁻¹))⁻¹` for the coefficient of `S(δ_a b̄)` and
`h = g k g⁻¹`:
`θ_h(g, l) s(h, gl) = s(k, l) s(h, g) θ_{l⁻¹k⁻¹l}(l⁻¹, g⁻¹)`. -/
theorem antipode_anti_mul_scalar (ω : NormalizedThreeCocycle G M) (g k l : G) :
    let h := g * k * g⁻¹
    let sc (a b : G) : Mˣ := (theta ω a⁻¹ b b⁻¹ * gamma ω b a a⁻¹)⁻¹
    theta ω h g l * sc h (g * l) =
      sc k l * sc h g * theta ω (l⁻¹ * k⁻¹ * l) l⁻¹ g⁻¹ := by
  intro h sc
  cocycle [theta_gamma_rel ω h h⁻¹ g l,
    theta_cocycle ω h⁻¹ g l (g * l)⁻¹,
    theta_cocycle ω k⁻¹ l l⁻¹ g⁻¹]

/-- The square of the antipode is conjugation by `β`: `S²(δ_h ḡ) = β⁻¹ (δ_h ḡ) β`. With
`s(a, b)` as in `antipode_anti_mul_scalar` and `k = g⁻¹ h g`:
`s(h, g) s(k⁻¹, g⁻¹) = ω(h, h⁻¹, h)⁻¹ ω(k, k⁻¹, k)`. -/
theorem antipode_sq_scalar (ω : NormalizedThreeCocycle G M) (h g : G) :
    let sc (a b : G) : Mˣ := (theta ω a⁻¹ b b⁻¹ * gamma ω b a a⁻¹)⁻¹
    let k := g⁻¹ * h * g
    sc h g * sc k⁻¹ g⁻¹ = (ω.ω h h⁻¹ h)⁻¹ * ω.ω k k⁻¹ k := by
  intro sc k
  cocycle [theta_gamma_rel ω h h⁻¹ g g⁻¹,
    coev_gamma_scalar ω h g⁻¹,
    theta_conj_inv_self ω h g]

/-- The ribbon element `v` is central. With `k = g⁻¹ h g`:
`ω(h⁻¹, h, h⁻¹) θ_h(h⁻¹, g) = ω(k⁻¹, k, k⁻¹) θ_h(g, k⁻¹)`. -/
theorem ribbon_central_scalar (ω : NormalizedThreeCocycle G M) (h g : G) :
    let k := g⁻¹ * h * g
    ω.ω h⁻¹ h h⁻¹ * theta ω h h⁻¹ g =
      ω.ω k⁻¹ k k⁻¹ * theta ω h g k⁻¹ := by
  intro k
  cocycle [theta_cocycle ω h h⁻¹ h (h⁻¹ * g),
    theta_cocycle ω h g k⁻¹ k,
    ω.inv_self_eq_inv h,
    ω.inv_self_eq_inv k]

/-- The braiding of `Rep(D^ω G)` is a morphism of modules:
`γ_x(a, b) θ_{aba⁻¹}(a, x) = γ_x(aba⁻¹, a) θ_{aba⁻¹}(x, x⁻¹ax)`.
No pentagon is needed: the two sides agree after unfolding `γ` and `θ`. -/
theorem braiding_intertwine_scalar (ω : NormalizedThreeCocycle G M) (x a b : G) :
    gamma ω x a b * theta ω (a * b * a⁻¹) a x =
      gamma ω x (a * b * a⁻¹) a * theta ω (a * b * a⁻¹) x (x⁻¹ * a * x) := by
  cocycle

/-- The first hexagon identity for the braiding of `Rep(D^ω G)`: unfolding
`γ_a(aba⁻¹, aca⁻¹)`,
`ω(a, b, c)⁻¹ γ_a(aba⁻¹, aca⁻¹) ω(aba⁻¹, aca⁻¹, a)⁻¹ = ω(aba⁻¹, a, c)⁻¹`. -/
theorem hexagon_forward_scalar (ω : NormalizedThreeCocycle G M) (a b c : G) :
    (ω.ω a b c)⁻¹ * gamma ω a (a * b * a⁻¹) (a * c * a⁻¹) *
      (ω.ω (a * b * a⁻¹) (a * c * a⁻¹) a)⁻¹ =
      (ω.ω (a * b * a⁻¹) a c)⁻¹ := by
  cocycle

/-- The second hexagon identity for the braiding of `Rep(D^ω G)`: unfolding
`θ_{(ab)c(ab)⁻¹}(a, b)`,
`ω(a, b, c) ω((ab)c(ab)⁻¹, a, b) = ω(a, bcb⁻¹, b) θ_{(ab)c(ab)⁻¹}(a, b)`. -/
theorem hexagon_reverse_scalar (ω : NormalizedThreeCocycle G M) (a b c : G) :
    ω.ω a b c * ω.ω (a * b * c * (a * b)⁻¹) a b =
      ω.ω a (b * c * b⁻¹) b * theta ω (a * b * c * (a * b)⁻¹) a b := by
  cocycle

/-- The twist of `Rep(D^ω G)` is the action of `v⁻¹`, compared with the Drinfeld isomorphism:
`(θ_g(g, g⁻¹) γ_g(g⁻¹, g))⁻¹ θ_g(g⁻¹, g) = ω(g, g⁻¹, g)⁻¹`. -/
theorem twist_drinfeld_scalar (ω : NormalizedThreeCocycle G M) (g : G) :
    (theta ω g g g⁻¹ * gamma ω g g⁻¹ g)⁻¹ * theta ω g g⁻¹ g = (ω.ω g g⁻¹ g)⁻¹ := by
  cocycle

/-- The antipode fixes the inverse ribbon element, `S(v⁻¹) = v⁻¹`:
`(θ_{g⁻¹}(g, g⁻¹) γ_g(g, g⁻¹))⁻¹ = 1`. -/
theorem antipode_ribbonInv_scalar (ω : NormalizedThreeCocycle G M) (g : G) :
    (theta ω g⁻¹ g g⁻¹ * gamma ω g g g⁻¹)⁻¹ = 1 := by
  cocycle [ω.inv_self_eq_inv g]

/-! ### Scalar identities for the pivotal structures -/

/-- The 3-cocycle identity which makes the pivotal structure `φ_g = ω(g, g⁻¹, g)` monoidal:

`ω(a, a⁻¹, a) ω(b, b⁻¹, b) ω(a, b, (ab)⁻¹) ω(a⁻¹, a, b) =
  ω(ab, (ab)⁻¹, ab) ω(b, b⁻¹, a⁻¹) ω(b⁻¹, a⁻¹, ab)`.

The factors `ω(a, a⁻¹, a) ω(b, b⁻¹, b)` and `ω(ab, (ab)⁻¹, ab)` are the scalars of `φ_X ⊗ φ_Y`
and of `φ_{X ⊗ Y}` on `X_a ⊗ Y_b`; the other four come from the associators in the
identifications `(X ⊗ Y)* ≅ Y* ⊗ X*` and `(Y* ⊗ X*)* ≅ X** ⊗ Y**`. -/
theorem pivotal_cocycle_mul (ω : NormalizedThreeCocycle G M) (a b : G) :
    ω.ω a a⁻¹ a * ω.ω b b⁻¹ b * ω.ω a b (a * b)⁻¹ * ω.ω a⁻¹ a b =
      ω.ω (a * b) (a * b)⁻¹ (a * b) * ω.ω b b⁻¹ a⁻¹ * ω.ω b⁻¹ a⁻¹ (a * b) := by
  cocycle [ω.pentagon a b b⁻¹ a⁻¹, ω.pentagon a b b⁻¹ b, ω.pentagon (a * b) b⁻¹ a⁻¹ (a * b),
    ω.pentagon a a⁻¹ a b]

/-- `pivotal_cocycle_mul` with all factors inverted, as it arises for `Rep(D^ω G)`. -/
theorem pivotal_cocycle_mul_inv (ω : NormalizedThreeCocycle G M) (a b : G) :
    (ω.ω (a * b) (a * b)⁻¹ (a * b))⁻¹ * ((ω.ω b⁻¹ a⁻¹ (a * b))⁻¹ * ω.ω a⁻¹ a b) =
      (ω.ω a b (b⁻¹ * a⁻¹))⁻¹ * ω.ω b b⁻¹ a⁻¹ * (ω.ω a a⁻¹ a)⁻¹ * (ω.ω b b⁻¹ b)⁻¹ := by
  cocycle [pivotal_cocycle_mul ω a b]

/-- `pivotal_cocycle_mul` at `(a, a⁻¹ g)`, as it arises for the component of degree `g` of a
tensor product in `Vec_G^ω`. -/
theorem pivotal_cocycle_mul_dual (ω : NormalizedThreeCocycle G M) (g a : G) :
    ω.ω g g⁻¹ g * (ω.ω (g⁻¹ * a) a⁻¹ g * (ω.ω a⁻¹ a (a⁻¹ * g))⁻¹) =
      ω.ω a (a⁻¹ * g) g⁻¹ * (ω.ω (a⁻¹ * g) (g⁻¹ * a) a⁻¹)⁻¹ * ω.ω a a⁻¹ a *
        ω.ω (a⁻¹ * g) (g⁻¹ * a) (a⁻¹ * g) := by
  cocycle [pivotal_cocycle_mul ω a (a⁻¹ * g)]

/-! ### Scalar identities for `Rep(D^ω G)` -/

/-- `θ_b(a⁻¹, a) = θ_{aba⁻¹}(a, a⁻¹)`: Equation (2.7) at `(a, a⁻¹, a)`. This is
`theta_conj_inv_self` with the conjugation on the other side. -/
theorem theta_inv_self_eq_theta_conj (ω : NormalizedThreeCocycle G M) (a b : G) :
    theta ω b a⁻¹ a = theta ω (a * b * a⁻¹) a a⁻¹ := by
  cocycle atoms [theta_cocycle ω (a * b * a⁻¹) a a⁻¹ a]

/-- The ribbon element satisfies `v v⁻¹ = 1`: `ω(g⁻¹, g, g⁻¹) θ_g(g⁻¹, g) = 1`. -/
theorem ribbon_mul_inv_scalar (ω : NormalizedThreeCocycle G M) (g : G) :
    ω.ω g⁻¹ g g⁻¹ * theta ω g g⁻¹ g = 1 := by
  cocycle [ω.inv_self_eq_inv g]

/-- The ribbon element satisfies `v⁻¹ v = 1`: `ω(g⁻¹, g, g⁻¹) θ_g(g, g⁻¹) = 1`. -/
theorem ribbonInv_mul_scalar (ω : NormalizedThreeCocycle G M) (g : G) :
    ω.ω g⁻¹ g g⁻¹ * theta ω g g g⁻¹ = 1 := by
  cocycle [ω.inv_self_eq_inv g]

/-- The comultiplication `Δ` of `D^ω G` is multiplicative on basis elements. This is
Equation (2.8) at `(h, h⁻¹ x k x⁻¹, x, y)`. -/
theorem coproduct_mul_scalar (ω : NormalizedThreeCocycle G M) (x k y h : G) :
    theta ω (x * k * x⁻¹) x y * gamma ω (x * y) h (h⁻¹ * (x * k * x⁻¹)) =
      gamma ω x h (h⁻¹ * (x * k * x⁻¹)) * (gamma ω y (x⁻¹ * h * x) ((x⁻¹ * h * x)⁻¹ * k) *
        (theta ω h x y * theta ω (h⁻¹ * (x * k * x⁻¹)) x y)) := by
  cocycle atoms [theta_gamma_rel ω h (h⁻¹ * (x * k * x⁻¹)) x y]

/-- Quasi-coassociativity of `Δ` on basis elements. This is Equation (2.9) at
`(x, a, a⁻¹ u, u⁻¹ g)`. -/
theorem quasi_coassoc_scalar (ω : NormalizedThreeCocycle G M) (x a u g : G) :
    gamma ω x u (u⁻¹ * g) * gamma ω x a (a⁻¹ * u) *
        ω.ω (x⁻¹ * a * x) (x⁻¹ * (a⁻¹ * u) * x) (x⁻¹ * (u⁻¹ * g) * x) =
      gamma ω x a (a⁻¹ * g) * gamma ω x (a⁻¹ * u) (u⁻¹ * g) * ω.ω a (a⁻¹ * u) (u⁻¹ * g) := by
  cocycle atoms [gamma_cocycle ω x a (a⁻¹ * u) (u⁻¹ * g)]

/-- The antipode identity `∑ S(a₁) α a₂ = ε(a) α` on `δ_e x̄`: with `s(a, b)` the coefficient of
`S(δ_a b̄)` as in `antipode_anti_mul_scalar`, `γ_x(h, h⁻¹) s(h, x) θ_{x⁻¹h⁻¹x}(x⁻¹, x) = 1`. -/
theorem antipode_mul_coproduct_scalar (ω : NormalizedThreeCocycle G M) (x h : G) :
    gamma ω x h h⁻¹ * (theta ω h⁻¹ x x⁻¹ * gamma ω x h h⁻¹)⁻¹ *
      theta ω (x⁻¹ * h⁻¹ * x) x⁻¹ x = 1 := by
  cocycle atoms [theta_conj_inv_self ω h⁻¹ x]

/-- The antipode identity `∑ a₁ β S(a₂) = ε(a) β` on `δ_e x̄`: with `k = x⁻¹ h x`,
`γ_x(h, h⁻¹) ω(k, k⁻¹, k) s(h⁻¹, x) θ_h(x, x⁻¹) = ω(h, h⁻¹, h)`. -/
theorem betaElem_antipode_scalar (ω : NormalizedThreeCocycle G M) (x h : G) :
    gamma ω x h h⁻¹ * ω.ω (x⁻¹ * h * x) (x⁻¹ * h * x)⁻¹ (x⁻¹ * h * x) *
        (theta ω h x x⁻¹ * gamma ω x h⁻¹ h)⁻¹ * theta ω h x x⁻¹ =
      ω.ω h h⁻¹ h := by
  cocycle atoms [coev_gamma_scalar ω (x⁻¹ * h * x) x]

/-- The associator of `Rep(D^ω G)` is a morphism of modules: Equation (2.9) at the conjugates
`x a x⁻¹`, `x b x⁻¹`, `x c x⁻¹`. -/
theorem gamma_cocycle_conj (ω : NormalizedThreeCocycle G M) (x a b c : G) :
    gamma ω x (x * (a * b) * x⁻¹) (x * c * x⁻¹) * gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) *
        (ω.ω (x * a * x⁻¹) (x * b * x⁻¹) (x * c * x⁻¹))⁻¹ =
      (ω.ω a b c)⁻¹ * gamma ω x (x * a * x⁻¹) (x * (b * c) * x⁻¹) *
        gamma ω x (x * b * x⁻¹) (x * c * x⁻¹) := by
  cocycle [gamma_cocycle ω x (x * a * x⁻¹) (x * b * x⁻¹) (x * c * x⁻¹)]

/-- The pentagon axiom of `Rep(D^ω G)`, whose associator is `ω⁻¹`:
`ω(a, b, c)⁻¹ ω(a, bc, d)⁻¹ ω(b, c, d)⁻¹ = ω(ab, c, d)⁻¹ ω(a, b, cd)⁻¹`. -/
theorem pentagon_inv (ω : NormalizedThreeCocycle G M) (a b c d : G) :
    (ω.ω a b c)⁻¹ * (ω.ω a (b * c) d)⁻¹ * (ω.ω b c d)⁻¹ =
      (ω.ω (a * b) c d)⁻¹ * (ω.ω a b (c * d))⁻¹ := by
  cocycle [ω.pentagon a b c d]

/-! ### Scalar identities for induction and for the equivalence with the center -/

/-- The scalars of an induced module are multiplicative. For `r`, `r₂`, `r₃` in `G` with
`r⁻¹ k r = a` (in the application, the chosen elements conjugating `a` to `k`, `x⁻¹ k x` and
`(xy)⁻¹ k (xy)`), and `α(k, x) = θ_k(x, r₂) / θ_k(r, r⁻¹ x r₂)`:
`α(k, x) α(x⁻¹kx, y) θ_a(r⁻¹ x r₂, r₂⁻¹ y r₃) = θ_k(x, y) α(k, xy)`.
This is a formal consequence of three instances of Equation (2.7). -/
theorem induce_theta_scalar (ω : NormalizedThreeCocycle G M) {a k r : G} (hr : r⁻¹ * k * r = a)
    (x y r₂ r₃ : G) :
    theta ω k x r₂ * (theta ω k r (r⁻¹ * x * r₂))⁻¹ *
        (theta ω (x⁻¹ * k * x) y r₃ * (theta ω (x⁻¹ * k * x) r₂ (r₂⁻¹ * y * r₃))⁻¹) *
        theta ω a (r⁻¹ * x * r₂) (r₂⁻¹ * y * r₃) =
      theta ω k x y * (theta ω k (x * y) r₃ * (theta ω k r (r⁻¹ * (x * y) * r₃))⁻¹) := by
  cocycle atoms [theta_cocycle ω k x y r₃, theta_cocycle ω k x r₂ (r₂⁻¹ * y * r₃),
    theta_cocycle ω k r (r⁻¹ * x * r₂) (r₂⁻¹ * y * r₃)] using [hr]

/-- The definition of `θ`, Equation (2.1), as a product equal to `1`. -/
theorem theta_mul_inv_eq_one (ω : NormalizedThreeCocycle G M) (g x y : G) :
    theta ω g x y * ((ω.ω x y ((x * y)⁻¹ * g * (x * y)))⁻¹ * ω.ω x (x⁻¹ * g * x) y *
      (ω.ω g x y)⁻¹) = 1 := by
  cocycle

/-- The definition of `γ` at a pair of conjugates:
`γ_a(aha⁻¹, aka⁻¹) = ω(a, h, k) ω(aha⁻¹, aka⁻¹, a) / ω(aha⁻¹, a, k)`. -/
theorem gamma_conj_eq (ω : NormalizedThreeCocycle G M) (a h k : G) :
    gamma ω a (a * h * a⁻¹) (a * k * a⁻¹) =
      ω.ω a h k * (ω.ω (a * h * a⁻¹) a k)⁻¹ * ω.ω (a * h * a⁻¹) (a * k * a⁻¹) a := by
  cocycle

/-- The half braiding of a `D^ω G`-module is compatible with tensor products (the hexagon
identity of Lemma B.5):
`ω⁻¹(b, b⁻¹a, a⁻¹g) ω⁻¹(ga⁻¹, b, b⁻¹a) θ_{ga⁻¹}(b, b⁻¹a) = ω⁻¹(b, b⁻¹ga⁻¹b, b⁻¹a)`. -/
theorem halfBraiding_tensor_scalar (ω : NormalizedThreeCocycle G M) (g a b : G) :
    (ω.ω b (b⁻¹ * a) (a⁻¹ * g))⁻¹ * ω.ω b (b⁻¹ * g * a⁻¹ * b) (b⁻¹ * a) *
      (ω.ω (g * a⁻¹) b (b⁻¹ * a))⁻¹ * theta ω (g * a⁻¹) b (b⁻¹ * a) = 1 := by
  cocycle

/-! ### The conjugation scalar of Equation (2.10) -/

/-- The scalar relating the characters at `h ∈ C(g)` and at `x h x⁻¹ ∈ C(x g x⁻¹)` in
Equation (2.10):
`conjScalar ω g h x = θ_{xgx⁻¹}(x, h) θ_{xgx⁻¹}(xh, x⁻¹) / θ_g(x⁻¹, x)`.

It plays the role, for the family of 2-cocycles `θ_g` on the centralizers, that
`ProjectiveRep.conjProjectiveScalar` in PaperLib plays for a single 2-cocycle (Equation (2.5)). -/
def conjScalar (ω : NormalizedThreeCocycle G M) (g h x : G) : Mˣ :=
  theta ω (x * g * x⁻¹) x h * theta ω (x * g * x⁻¹) (x * h) x⁻¹ * (theta ω g x⁻¹ x)⁻¹

/-- Unfolding of `conjScalar ω g h x`. -/
theorem conjScalar_def (ω : NormalizedThreeCocycle G M) (g h x : G) :
    conjScalar ω g h x =
      theta ω (x * g * x⁻¹) x h * theta ω (x * g * x⁻¹) (x * h) x⁻¹ * (theta ω g x⁻¹ x)⁻¹ := by
  unfold conjScalar; rfl

/-- The diagonal conjugation scalar is trivial (Section 2.3.3):
`θ_{xgx⁻¹}(x, g) θ_{xgx⁻¹}(xg, x⁻¹) / θ_g(x⁻¹, x) = 1`. -/
theorem conjScalar_self (ω : NormalizedThreeCocycle G M) (g x : G) :
    conjScalar ω g g x = 1 :=
  tMatrix_conj_scalar_eq_one ω g x

/-- The cocycle symmetry behind unitarity of the `S`-matrix: for commuting `g` and `h`,
`conjScalar ω g h x * conjScalar ω h g x = 1`. -/
theorem conjScalar_mul_swap (ω : NormalizedThreeCocycle G M) {g h : G}
    (hcomm : g * h = h * g) (x : G) :
    conjScalar ω g h x * conjScalar ω h g x = 1 := by
  have h₁ : h⁻¹ * g * h = g := by rw [mul_assoc, hcomm, inv_mul_cancel_left]
  have h₂ : g⁻¹ * h * g = h := by rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
  simp only [conjScalar_def]
  cocycle [ω.pentagon (x * g * x⁻¹) x h x⁻¹,
    ω.pentagon (x * h * x⁻¹) x g x⁻¹,
    ω.pentagon (x * g * x⁻¹) x x⁻¹ (x * h * x⁻¹),
    ω.pentagon (x * h * x⁻¹) x x⁻¹ (x * g * x⁻¹),
    theta_conj_inv_self ω (x * g * x⁻¹) x,
    theta_conj_inv_self ω (x * h * x⁻¹) x] using [h₁, h₂]

/-- For commuting `g` and `h`, conjugating by `y` turns `θ_x(y, h)` into `θ_x(y h y⁻¹, y)`, where
`x = y g y⁻¹`, at the cost of the scalar of Equation (2.10):
`c(h, g; y) θ_x(y, h) = θ_x(y h y⁻¹, y)`. -/
theorem conjScalar_mul_theta_conj (ω : NormalizedThreeCocycle G M) {g h : G}
    (hc : g * h = h * g) (y : G) :
    conjScalar ω h g y * theta ω (y * g * y⁻¹) y h =
      theta ω (y * g * y⁻¹) (y * h * y⁻¹) y := by
  have hswap := conjScalar_mul_swap ω hc y
  have hw : h⁻¹ * g * h = g := by rw [mul_assoc, hc, inv_mul_cancel_left]
  simp only [conjScalar_def] at hswap ⊢
  cocycle atoms [hswap, theta_cocycle ω (y * g * y⁻¹) (y * h * y⁻¹) y y⁻¹,
    theta_conj_inv_self ω (y * g * y⁻¹) y] using [hw]

/-- If `g` commutes with `h₁` and `h₂` then `θ_g(h₁, h₂) = γ_g(h₁, h₂)`: the multiplication and
the comultiplication of `D^ω G` are twisted by the same scalar. -/
theorem theta_eq_gamma_of_comm (ω : NormalizedThreeCocycle G M) {g h₁ h₂ : G}
    (hc₁ : g * h₁ = h₁ * g) (hc₂ : g * h₂ = h₂ * g) :
    theta ω g h₁ h₂ = gamma ω g h₁ h₂ := by
  have w₁ : g⁻¹ * h₁ * g = h₁ := by rw [mul_assoc, ← hc₁, inv_mul_cancel_left]
  have w₂ : g⁻¹ * h₂ * g = h₂ := by rw [mul_assoc, ← hc₂, inv_mul_cancel_left]
  have w₃ : h₁⁻¹ * g * h₁ = g := by rw [mul_assoc, hc₁, inv_mul_cancel_left]
  have w₄ : h₂⁻¹ * g * h₂ = g := by rw [mul_assoc, hc₂, inv_mul_cancel_left]
  cocycle using [w₁, w₂, w₃, w₄]

end GeneralCocycle

section Unitary

variable {G : Type*} [Group G]

/-- A normalized 3-cocycle `ω : NormalizedThreeCocycle G ℂ` is *unitary* if all of its values
have norm `1` (so `star (ω g h l : ℂ) = (ω g h l)⁻¹`). -/
def IsUnitaryThreeCocycle (ω : NormalizedThreeCocycle G ℂ) : Prop :=
  ∀ g h l : G, ‖(ω.ω g h l : ℂ)‖ = 1

/-- Characterization of `IsUnitaryThreeCocycle ω` as unit-modulus cocycle values. -/
theorem isUnitaryThreeCocycle_iff (ω : NormalizedThreeCocycle G ℂ) :
    IsUnitaryThreeCocycle ω ↔ ∀ g h l : G, ‖(ω.ω g h l : ℂ)‖ = 1 :=
  Iff.rfl

/-- For a unitary 3-cocycle, complex conjugation equals inversion on cocycle values. -/
theorem IsUnitaryThreeCocycle.star_eq_inv {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) (g h l : G) :
    star (ω.ω g h l : ℂ) = ((ω.ω g h l)⁻¹ : ℂˣ) := by
  have hnorm : ‖(ω.ω g h l : ℂ)‖ = 1 := hω g h l
  have hmul : (ω.ω g h l : ℂ) * star (ω.ω g h l : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  have hinv : (ω.ω g h l : ℂ) * ((ω.ω g h l)⁻¹ : ℂˣ) = 1 := by
    exact_mod_cast Units.mul_inv (ω.ω g h l)
  exact mul_left_cancel₀ (ω.ω g h l).ne_zero (hmul.trans hinv.symm)

/-- The derived 2-cochain `θ_g(x, y)` of a unitary 3-cocycle has unit modulus. -/
theorem IsUnitaryThreeCocycle.norm_theta {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) (g x y : G) :
    ‖(theta ω g x y : ℂ)‖ = 1 := by
  unfold theta
  rw [Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, hω, hω, hω]
  norm_num

/-- The derived coalgebra 2-cochain `γ_x(h, l)` of a unitary 3-cocycle has unit modulus. -/
theorem IsUnitaryThreeCocycle.norm_gamma {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) (x h l : G) :
    ‖(gamma ω x h l : ℂ)‖ = 1 := by
  unfold gamma
  rw [Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, hω, hω, hω]
  norm_num

/-- The inverse of a unitary 3-cocycle is unitary. -/
theorem IsUnitaryThreeCocycle.inv {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) : IsUnitaryThreeCocycle (invThreeCocycle ω) := by
  intro g h l
  rw [invThreeCocycle_ω, Units.val_inv_eq_inv_val, norm_inv, hω, inv_one]

/-- The pullback of a unitary 3-cocycle along a group homomorphism is unitary. -/
theorem IsUnitaryThreeCocycle.pullback {H : Type*} [Group H] {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) (φ : H →* G) :
    IsUnitaryThreeCocycle (pullbackThreeCocycle φ ω) :=
  fun h₁ h₂ h₃ ↦ hω (φ h₁) (φ h₂) (φ h₃)

end Unitary

end Papers.arxiv_1808_05060

module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Papers.arxiv_1808_05060.TwistedDouble
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The braided monoidal category `Rep(D^ω G)`

Section 2.2 of arXiv:1808.05060v3 introduces the twisted quantum double `D^ω G` in order to
compute in the Drinfeld center: Theorem 2.4 states that `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` are
equivalent ribbon fusion categories. This module constructs the left-hand side, the category
`RepDouble G ω` of finite-dimensional left `D^ω G`-modules, as a `ℂ`-linear braided monoidal
category. Duals, the pivotal structure and the twist are added in `RepTwistedDoubleRibbon`.

## Homogeneous vectors

The elements `δ_g ē` are orthogonal idempotents of `D^ω G` with sum `1`, so every module
decomposes as `V = ⨁_g V_g` with `V_g = δ_g ē · V` (this is the `G`-grading used in Appendix B).
`RepDouble.proj V g` is the projection onto `V_g`, and `δ_g x̄` maps `V_a` to `V_{x a x⁻¹}`,
vanishing unless `g = x a x⁻¹`. Every structure map below is determined by its values on
homogeneous vectors `v_a = V.proj a v` (`eq_of_proj`, `eq_of_proj₂`, `eq_of_proj₃_left`,
`eq_of_proj₃_right`, `eq_of_proj₄`), and all coherence proofs are carried out there, where each
reduces to an identity between values of `ω`, `θ` and `γ` from `Cocycles`.

## The structure, on homogeneous vectors

* **Tensor product** (`tensorObj`): `D^ω G` acts on `V ⊗ W` through the coproduct `Δ`, so
  `δ_g x̄ · (v_a ⊗ w_b) = γ_x(x a x⁻¹, x b x⁻¹) (δ_{x a x⁻¹} x̄ · v) ⊗ (δ_{x b x⁻¹} x̄ · w)`
  if `g = x a b x⁻¹` and `0` otherwise (`tensorObj_action_basis_proj`). In particular
  `(V ⊗ W)_g = ⨁_{a b = g} V_a ⊗ W_b` (`tensorObj_proj_tmul`).
* **Unit** (`tensorUnit`): `ℂ` with `D^ω G` acting through the counit `ε`; it is concentrated in
  degree `1`. The unitors are those of vector spaces.
* **Associator** (`associatorIso`): the action of `Φ⁻¹`,
  `(u_a ⊗ v_b) ⊗ w_c ↦ ω(a, b, c)⁻¹ u_a ⊗ (v_b ⊗ w_c)` (`assocHomLinear_proj`). It is a module
  map by Equation (2.9), and the pentagon axiom is the 3-cocycle condition for `ω`.
* **Braiding** (`braidingIso`): the action of the `R`-matrix followed by the flip,
  `v_a ⊗ w_b ↦ (δ_{a b a⁻¹} ā · w) ⊗ v_a` (`braidingHomLinear_proj`). The module map property and
  the two hexagon axioms hold after unfolding `θ` and `γ`.

## Main declarations

* `RepDouble G ω`, with instances `Category`, `Preadditive`, `Linear ℂ`, `HasZeroObject`,
  `HasFiniteBiproducts` and finite-dimensional morphism spaces.
* `RepDouble.homOfBasis`, `RepDouble.isoOfLinearInverse`: constructors for morphisms (check the
  intertwining property on the basis `δ_g x̄`) and isomorphisms (give a linear inverse).
* `RepDouble.instMonoidalCategory`, `instMonoidalPreadditive`, `instMonoidalLinear`.
* `RepDouble.instBraidedCategory`.
* Simp lemmas computing the underlying linear map of each structure morphism (`whiskerLeft_hom`,
  `associator_hom_hom`, `braiding_hom_hom`, ...).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TensorProduct
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

/-! ### The category of finite-dimensional `D^ω G`-modules -/

/-- An object of `Rep(D^ω G)`: a finite-dimensional complex vector space `V` with an algebra
homomorphism `ρ : D^ω G → End(V)`. -/
structure RepDouble (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ω : NormalizedThreeCocycle G ℂ) where
  /-- The underlying finite-dimensional complex vector space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]
  /-- The representation `ρ : D^ω G → End(V)`; `action a v` is `a · v`. -/
  action : TwistedDouble G ω →ₐ[ℂ] Module.End ℂ carrier

attribute [instance] RepDouble.addCommGroup RepDouble.module RepDouble.finiteDimensional

namespace RepDouble

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-- A morphism of `Rep(D^ω G)`: a linear map `f` with `f (a · v) = a · f v` for all
`a ∈ D^ω G`. -/
@[ext]
structure Hom (V W : RepDouble G ω) where
  /-- The underlying `ℂ`-linear map. -/
  hom : V.carrier →ₗ[ℂ] W.carrier
  /-- `f ∘ ρ_V(a) = ρ_W(a) ∘ f` for all `a ∈ D^ω G`. -/
  comm : ∀ a : TwistedDouble G ω, hom.comp (V.action a) = (W.action a).comp hom

instance instCategory : Category.{0} (RepDouble G ω) where
  Hom V W := Hom V W
  id V := ⟨LinearMap.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun a ↦ by
    rw [LinearMap.comp_assoc, f.comm a, ← LinearMap.comp_assoc, g.comm a, LinearMap.comp_assoc]⟩

/-- Two morphisms of `Rep(D^ω G)` are equal if their underlying linear maps are. -/
@[ext]
theorem hom_ext {V W : RepDouble G ω} {f g : V ⟶ W} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying linear map of the identity morphism is `LinearMap.id`. -/
@[simp]
theorem id_hom (V : RepDouble G ω) : (𝟙 V : V ⟶ V).hom = LinearMap.id := rfl

/-- The underlying linear map of a composition is the composition of linear maps. -/
@[simp]
theorem comp_hom {U V W : RepDouble G ω} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- A morphism `f` of `D^ω G`-modules satisfies `f (a · v) = a · f v`. -/
theorem hom_comm_apply {V W : RepDouble G ω} (f : V ⟶ W) (a : TwistedDouble G ω) (v : V.carrier) :
    f.hom (V.action a v) = W.action a (f.hom v) :=
  LinearMap.congr_fun (f.comm a) v

/-- A linear map is a morphism of `D^ω G`-modules as soon as it commutes with the action of the
basis elements `δ_g x̄`. -/
def homOfBasis {V W : RepDouble G ω} (f : V.carrier →ₗ[ℂ] W.carrier)
    (h : ∀ (g x : G) (v : V.carrier),
      f (V.action (basis g x) v) = W.action (basis g x) (f v)) : V ⟶ W where
  hom := f
  comm a := by
    rw [TwistedDouble.eq_sum_basis a]
    ext v
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun x _ ↦
      congrArg (_ • ·) (h g x v)

/-- The linear map underlying `homOfBasis f h` is `f`. -/
@[simp]
theorem homOfBasis_hom {V W : RepDouble G ω} (f : V.carrier →ₗ[ℂ] W.carrier)
    (h : ∀ (g x : G) (v : V.carrier),
      f (V.action (basis g x) v) = W.action (basis g x) (f v)) :
    (homOfBasis f h).hom = f := by rfl

/-- A morphism `f : V ⟶ W` of `D^ω G`-modules with a two-sided linear inverse `g` is an
isomorphism: `g` is automatically a morphism of modules. -/
def isoOfLinearInverse {V W : RepDouble G ω} (f : V ⟶ W)
    (g : W.carrier →ₗ[ℂ] V.carrier)
    (hfg : g.comp f.hom = LinearMap.id) (hgf : f.hom.comp g = LinearMap.id) : V ≅ W where
  hom := f
  inv := ⟨g, fun a ↦ by
    ext w
    have h1 : f.hom (g w) = w := LinearMap.congr_fun hgf w
    have h2 : g (f.hom (V.action a (g w))) = V.action a (g w) := LinearMap.congr_fun hfg _
    calc g (W.action a w)
        = g (W.action a (f.hom (g w))) := by rw [h1]
      _ = g (f.hom (V.action a (g w))) := by rw [hom_comm_apply f]
      _ = V.action a (g w) := h2⟩
  hom_inv_id := hom_ext hfg
  inv_hom_id := hom_ext hgf

/-- The forward morphism of `isoOfLinearInverse f g hfg hgf` is `f`. -/
@[simp]
theorem isoOfLinearInverse_hom {V W : RepDouble G ω} (f : V ⟶ W)
    (g : W.carrier →ₗ[ℂ] V.carrier)
    (hfg : g.comp f.hom = LinearMap.id) (hgf : f.hom.comp g = LinearMap.id) :
    (isoOfLinearInverse f g hfg hgf).hom = f := by rfl

/-- The linear map underlying the inverse of `isoOfLinearInverse f g hfg hgf` is `g`. -/
@[simp]
theorem isoOfLinearInverse_inv_hom {V W : RepDouble G ω} (f : V ⟶ W)
    (g : W.carrier →ₗ[ℂ] V.carrier)
    (hfg : g.comp f.hom = LinearMap.id) (hgf : f.hom.comp g = LinearMap.id) :
    (isoOfLinearInverse f g hfg hgf).inv.hom = g := by rfl

/-! ### Additive and `ℂ`-linear structure -/

instance instAddCommGroupHom (V W : RepDouble G ω) : AddCommGroup (V ⟶ W) where
  add f g := ⟨f.hom + g.hom, fun a ↦ by
    rw [LinearMap.add_comp, LinearMap.comp_add, f.comm a, g.comm a]⟩
  zero := ⟨0, fun _ ↦ by simp⟩
  neg f := ⟨-f.hom, fun a ↦ by simp [f.comm a]⟩
  sub f g := ⟨f.hom - g.hom, fun a ↦ by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm a, g.comm a]⟩
  add_assoc _ _ _ := hom_ext (add_assoc _ _ _)
  zero_add _ := hom_ext (zero_add _)
  add_zero _ := hom_ext (add_zero _)
  nsmul n f := ⟨n • f.hom, fun a ↦ by ext v; simp [hom_comm_apply f a v]⟩
  zsmul n f := ⟨n • f.hom, fun a ↦ by ext v; simp [hom_comm_apply f a v]⟩
  nsmul_zero _ := hom_ext (zero_smul ℕ _)
  nsmul_succ _ _ := hom_ext (succ_nsmul _ _)
  zsmul_zero' _ := hom_ext (zero_smul ℤ _)
  zsmul_succ' n f := hom_ext (by
    -- The goal, stated for the underlying linear maps.
    change (↑(n + 1) : ℤ) • f.hom = (↑n : ℤ) • f.hom + f.hom
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n f := hom_ext (by
    -- The goal, stated for the underlying linear maps.
    change (Int.negSucc n) • f.hom = -((↑(n + 1) : ℤ) • f.hom)
    rw [negSucc_zsmul]
    norm_cast)
  neg_add_cancel _ := hom_ext (neg_add_cancel _)
  add_comm _ _ := hom_ext (add_comm _ _)
  sub_eq_add_neg _ _ := hom_ext (sub_eq_add_neg _ _)

/-- The underlying linear map of the zero morphism is `0`. -/
@[simp] theorem zero_hom (V W : RepDouble G ω) : (0 : V ⟶ W).hom = 0 := rfl
/-- The underlying linear map of a sum of morphisms is the sum of linear maps. -/
@[simp] theorem add_hom {V W : RepDouble G ω} (f g : V ⟶ W) : (f + g).hom = f.hom + g.hom := rfl
/-- The underlying linear map of the negative of a morphism is the negative of its linear map. -/
@[simp] theorem neg_hom {V W : RepDouble G ω} (f : V ⟶ W) : (-f).hom = -f.hom := rfl
/-- The underlying linear map of a difference of morphisms is the difference of linear maps. -/
@[simp] theorem sub_hom {V W : RepDouble G ω} (f g : V ⟶ W) : (f - g).hom = f.hom - g.hom := rfl

instance instPreadditive : Preadditive (RepDouble G ω) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := hom_ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (LinearMap.add_comp _ _ _)

instance instModuleHom (V W : RepDouble G ω) : Module ℂ (V ⟶ W) where
  smul r f := ⟨r • f.hom, fun a ↦ by ext v; simp [hom_comm_apply f a v]⟩
  one_smul _ := hom_ext (one_smul ℂ _)
  mul_smul _ _ _ := hom_ext (mul_smul _ _ _)
  smul_zero _ := hom_ext (smul_zero _)
  smul_add _ _ _ := hom_ext (smul_add _ _ _)
  add_smul _ _ _ := hom_ext (add_smul _ _ _)
  zero_smul _ := hom_ext (zero_smul ℂ _)

/-- The underlying linear map of a scalar multiple of a morphism scales the linear map. -/
@[simp]
theorem smul_hom {V W : RepDouble G ω} (r : ℂ) (f : V ⟶ W) : (r • f).hom = r • f.hom := rfl

instance instLinear : Linear ℂ (RepDouble G ω) where
  homModule := instModuleHom
  smul_comp _ _ _ _ _ _ := hom_ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (LinearMap.smul_comp _ _ _)

instance instFiniteDimensionalHom (V W : RepDouble G ω) : FiniteDimensional ℂ (V ⟶ W) := by
  let ι : (V ⟶ W) →ₗ[ℂ] (V.carrier →ₗ[ℂ] W.carrier) :=
    { toFun := fun f ↦ f.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective ι fun _ _ h ↦ hom_ext h

/-! ### Zero object and finite biproducts -/

/-- The zero module. -/
abbrev zeroObj : RepDouble G ω where
  carrier := PUnit
  action :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }

instance instHasZeroObject : HasZeroObject (RepDouble G ω) where
  zero := ⟨zeroObj,
    fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext (LinearMap.ext fun ⟨⟩ ↦ by
      -- The only element of the zero module `PUnit` is `0`.
      change f.hom (0 : PUnit) = (0 : Y.carrier)
      exact map_zero f.hom)⟩⟩,
    fun X ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩⟩

/-- The product `∏ j, f j` of finitely many `D^ω G`-modules, with componentwise action. -/
abbrev biproductObj {J : Type} [Fintype J] (f : J → RepDouble G ω) : RepDouble G ω where
  carrier := ∀ j : J, (f j).carrier
  action :=
    { toFun := fun a ↦ LinearMap.pi fun j ↦ ((f j).action a).comp (LinearMap.proj j)
      map_one' := by ext v j; simp
      map_mul' := fun a b ↦ by ext v j; simp [map_mul]
      map_zero' := by ext v j; simp
      map_add' := fun a b ↦ by ext v j; simp
      commutes' := fun c ↦ by
        ext v j
        -- The action on the product is componentwise.
        change (f j).action (algebraMap ℂ _ c) (v j) = (c • (1 : Module.End ℂ _)) v j
        rw [AlgHom.commutes]; rfl }

instance instHasFiniteProducts : HasFiniteProducts (RepDouble G ω) where
  out n := ⟨fun f ↦ ⟨⟨
    { pt := biproductObj (fun j : Fin n ↦ f.obj ⟨j⟩)
      π := Discrete.natTrans fun ⟨j⟩ ↦ ⟨LinearMap.proj j, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩ },
    { lift := fun s ↦ ⟨LinearMap.pi fun j ↦ (s.π.app ⟨j⟩).hom, fun a ↦ by
        apply LinearMap.ext; intro x; funext j
        exact hom_comm_apply (s.π.app ⟨j⟩) a x⟩
      fac := fun _ ⟨_⟩ ↦ hom_ext <| LinearMap.ext fun _ ↦ rfl
      uniq := fun s m hm ↦ hom_ext <| LinearMap.ext fun x ↦ funext fun j ↦
        congrArg (fun k : s.pt ⟶ f.obj ⟨j⟩ ↦ k.hom x) (hm ⟨j⟩) }⟩⟩⟩

instance instHasFiniteBiproducts : HasFiniteBiproducts (RepDouble G ω) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-! ### Homogeneous components `V_g = δ_g ē · V` -/

/-- The projection of `V` onto its degree-`g` component `V_g`: the action of the idempotent
`δ_g ē`. -/
def proj (V : RepDouble G ω) (g : G) : Module.End ℂ V.carrier :=
  V.action (basis g 1)

/-- `V.proj g` is the action of `δ_g ē`. -/
theorem proj_def (V : RepDouble G ω) (g : G) :
    V.proj g = V.action (basis g 1) := by rfl

/-- Morphisms of `D^ω G`-modules preserve the grading: `f (v_g) = (f v)_g`. -/
theorem hom_comm_proj {V W : RepDouble G ω} (f : V ⟶ W) (g : G) (v : V.carrier) :
    f.hom (V.proj g v) = W.proj g (f.hom v) :=
  hom_comm_apply f (basis g 1) v

/-- The multiplication rule of `D^ω G` in a module:
`δ_g x̄ · (δ_h ȳ · v) = θ_g(x, y) δ_g (xy)̄ · v` if `g = x h x⁻¹`, and `0` otherwise. -/
theorem action_basis_basis (V : RepDouble G ω) (g x h y : G) (v : V.carrier) :
    V.action (basis g x) (V.action (basis h y) v) =
      if g = x * h * x⁻¹ then (theta ω g x y : ℂ) • V.action (basis g (x * y)) v else 0 := by
  have hmul : V.action (basis g x) (V.action (basis h y) v) =
      V.action (basis g x * basis h y) v := by rw [map_mul]; rfl
  rw [hmul, basis_mul_basis]
  split_ifs <;> simp

/-- The projections are orthogonal idempotents: `(v_h)_g = v_g` if `g = h`, and `0` otherwise. -/
theorem proj_proj (V : RepDouble G ω) (g h : G) (v : V.carrier) :
    V.proj g (V.proj h v) = if g = h then V.proj g v else 0 := by
  simp [proj, action_basis_basis]

/-- `V.proj g` is idempotent. -/
@[simp]
theorem proj_proj_same (V : RepDouble G ω) (g : G) (v : V.carrier) :
    V.proj g (V.proj g v) = V.proj g v := by
  simp [proj_proj]

/-- Projections onto distinct degrees are orthogonal. -/
theorem proj_proj_ne (V : RepDouble G ω) {g h : G} (hgh : g ≠ h) (v : V.carrier) :
    V.proj g (V.proj h v) = 0 := by
  simp [proj_proj, hgh]

/-- Every vector is the sum of its homogeneous components: `∑_g v_g = v`, since
`∑_g δ_g ē = 1`. -/
theorem sum_proj (V : RepDouble G ω) (v : V.carrier) :
    ∑ g : G, V.proj g v = v := by
  have h1 : (∑ g : G, V.proj g) = 1 := by
    simp only [proj, ← map_sum, ← one_eq_sum_basis, map_one]
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun h1 v

/-- `δ_g x̄` maps `V_a` to `V_{x a x⁻¹}`: `δ_g x̄ · v_a = δ_g x̄ · v` if `g = x a x⁻¹`, and `0`
otherwise. -/
theorem action_basis_proj (V : RepDouble G ω) (g x a : G) (v : V.carrier) :
    V.action (basis g x) (V.proj a v) =
      if g = x * a * x⁻¹ then V.action (basis g x) v else 0 := by
  simp [proj, action_basis_basis]

/-- The image of `δ_g x̄` lies in `V_g`: `(δ_g x̄ · v)_h = δ_g x̄ · v` if `h = g`, and `0`
otherwise. -/
theorem proj_action_basis (V : RepDouble G ω) (h g x : G) (v : V.carrier) :
    V.proj h (V.action (basis g x) v) =
      if h = g then V.action (basis g x) v else 0 := by
  rw [proj_def, action_basis_basis]
  by_cases hhg : h = g
  · subst hhg; simp
  · simp [hhg]

/-- `δ_g x̄ · v` is homogeneous of degree `g`. -/
theorem proj_action_basis_same (V : RepDouble G ω) (g x : G) (v : V.carrier) :
    V.proj g (V.action (basis g x) v) = V.action (basis g x) v := by
  simp [proj_action_basis]

/-- `δ_{x a x⁻¹} x̄ · v_a = δ_{x a x⁻¹} x̄ · v`. -/
theorem action_basis_proj_conj (V : RepDouble G ω) (x a : G) (v : V.carrier) :
    V.action (basis (x * a * x⁻¹) x) (V.proj a v) = V.action (basis (x * a * x⁻¹) x) v := by
  simp [action_basis_proj]

/-! ### Linear maps are determined on homogeneous tensors -/

/-- Two linear maps out of `V` agree if they agree on all homogeneous vectors `v_a`. -/
theorem eq_of_proj {V : RepDouble G ω} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : V.carrier →ₗ[ℂ] M}
    (h : ∀ (a : G) (v : V.carrier), f₁ (V.proj a v) = f₂ (V.proj a v)) : f₁ = f₂ := by
  ext v
  rw [← V.sum_proj v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ h a v

/-- Two linear maps out of `V ⊗ W` agree if they agree on all homogeneous pure tensors
`v_a ⊗ w_b`. -/
theorem eq_of_proj₂ {V W : RepDouble G ω} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : V.carrier ⊗[ℂ] W.carrier →ₗ[ℂ] M}
    (h : ∀ (a b : G) (v : V.carrier) (w : W.carrier),
      f₁ (V.proj a v ⊗ₜ[ℂ] W.proj b w) = f₂ (V.proj a v ⊗ₜ[ℂ] W.proj b w)) : f₁ = f₂ := by
  refine TensorProduct.ext' fun v w ↦ ?_
  rw [← V.sum_proj v, ← W.sum_proj w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, h]

/-- Two linear maps out of `(U ⊗ V) ⊗ W` agree if they agree on all homogeneous pure tensors
`(u_a ⊗ v_b) ⊗ w_c`. -/
theorem eq_of_proj₃_left {U V W : RepDouble G ω} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : (U.carrier ⊗[ℂ] V.carrier) ⊗[ℂ] W.carrier →ₗ[ℂ] M}
    (h : ∀ (a b c : G) (u : U.carrier) (v : V.carrier) (w : W.carrier),
      f₁ ((U.proj a u ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] W.proj c w) =
        f₂ ((U.proj a u ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] W.proj c w)) : f₁ = f₂ := by
  refine TensorProduct.ext_threefold fun u v w ↦ ?_
  rw [← U.sum_proj u, ← V.sum_proj v, ← W.sum_proj w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, h]

/-- Two linear maps out of `U ⊗ (V ⊗ W)` agree if they agree on all homogeneous pure tensors
`u_a ⊗ (v_b ⊗ w_c)`. -/
theorem eq_of_proj₃_right {U V W : RepDouble G ω} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : U.carrier ⊗[ℂ] (V.carrier ⊗[ℂ] W.carrier) →ₗ[ℂ] M}
    (h : ∀ (a b c : G) (u : U.carrier) (v : V.carrier) (w : W.carrier),
      f₁ (U.proj a u ⊗ₜ[ℂ] (V.proj b v ⊗ₜ[ℂ] W.proj c w)) =
        f₂ (U.proj a u ⊗ₜ[ℂ] (V.proj b v ⊗ₜ[ℂ] W.proj c w))) : f₁ = f₂ := by
  refine TensorProduct.ext_threefold' fun u v w ↦ ?_
  rw [← U.sum_proj u, ← V.sum_proj v, ← W.sum_proj w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, h]

/-- Two linear maps out of `((U ⊗ V) ⊗ W) ⊗ Z` agree if they agree on all homogeneous pure
tensors `((u_a ⊗ v_b) ⊗ w_c) ⊗ z_d`. -/
theorem eq_of_proj₄ {U V W Z : RepDouble G ω} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : ((U.carrier ⊗[ℂ] V.carrier) ⊗[ℂ] W.carrier) ⊗[ℂ] Z.carrier →ₗ[ℂ] M}
    (h : ∀ (a b c d : G) (u : U.carrier) (v : V.carrier) (w : W.carrier) (z : Z.carrier),
      f₁ (((U.proj a u ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] W.proj c w) ⊗ₜ[ℂ] Z.proj d z) =
        f₂ (((U.proj a u ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] W.proj c w) ⊗ₜ[ℂ] Z.proj d z)) : f₁ = f₂ := by
  refine TensorProduct.ext_fourfold fun u v w z ↦ ?_
  rw [← U.sum_proj u, ← V.sum_proj v, ← W.sum_proj w, ← Z.sum_proj z]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, h]

/-! ### Tensor product of modules, via the coproduct `Δ` -/

/-- The external tensor product of two representations `ρ : A →ₐ[ℂ] End(V)` and
`ψ : A →ₐ[ℂ] End(W)` of an algebra `A`: the representation `a ⊗ b ↦ ρ(a) ⊗ ψ(b)` of `A ⊗ A` on
`V ⊗ W`. -/
def tensorEndAlgHom {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : Type} [Ring A] [Algebra ℂ A]
    (ρ : A →ₐ[ℂ] Module.End ℂ V) (ψ : A →ₐ[ℂ] Module.End ℂ W) :
    A ⊗[ℂ] A →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  Algebra.TensorProduct.lift
    { toFun := fun a ↦ (ρ a).rTensor W
      map_one' := by ext v w; simp
      map_mul' := fun a b ↦ by ext v w; simp [map_mul]
      map_zero' := by ext v w; simp
      map_add' := fun a b ↦ by ext v w; simp
      commutes' := fun c ↦ by
        ext v w
        -- Both sides are evaluated on the pure tensor `v ⊗ w`.
        change (ρ (algebraMap ℂ A c) v) ⊗ₜ[ℂ] w = c • (v ⊗ₜ[ℂ] w)
        rw [AlgHom.commutes]; simp [TensorProduct.smul_tmul'] }
    { toFun := fun b ↦ (ψ b).lTensor V
      map_one' := by ext v w; simp
      map_mul' := fun a b ↦ by ext v w; simp [map_mul]
      map_zero' := by ext v w; simp
      map_add' := fun a b ↦ by ext v w; simp
      commutes' := fun c ↦ by
        ext v w
        -- Both sides are evaluated on the pure tensor `v ⊗ w`.
        change v ⊗ₜ[ℂ] (ψ (algebraMap ℂ A c) w) = c • (v ⊗ₜ[ℂ] w)
        rw [AlgHom.commutes]; simp [TensorProduct.tmul_smul] }
    fun a b ↦ by ext v w; rfl

private lemma tensorEndAlgHom_tmul {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : Type} [Ring A] [Algebra ℂ A]
    (ρ : A →ₐ[ℂ] Module.End ℂ V) (ψ : A →ₐ[ℂ] Module.End ℂ W) (a b : A) (v : V) (w : W) :
    tensorEndAlgHom ρ ψ (a ⊗ₜ[ℂ] b) (v ⊗ₜ[ℂ] w) = (ρ a v) ⊗ₜ[ℂ] (ψ b w) := rfl

/-- The tensor product `V ⊗ W` of two `D^ω G`-modules: `a` acts by `(ρ ⊗ ψ)(Δ(a))`. -/
abbrev tensorObj (V W : RepDouble G ω) : RepDouble G ω where
  carrier := V.carrier ⊗[ℂ] W.carrier
  action := (tensorEndAlgHom V.action W.action).comp coproduct

/-- The action on a pure tensor, from the formula for `Δ(δ_g x̄)`:
`δ_g x̄ · (v ⊗ w) = ∑_h γ_x(h, h⁻¹g) (δ_h x̄ · v) ⊗ (δ_{h⁻¹g} x̄ · w)`. -/
theorem tensorObj_action_basis (V W : RepDouble G ω) (g x : G) (v : V.carrier) (w : W.carrier) :
    (tensorObj V W).action (basis g x) (v ⊗ₜ[ℂ] w) =
      ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
        (V.action (basis h x) v ⊗ₜ[ℂ] W.action (basis (h⁻¹ * g) x) w) := by
  -- The action on `tensorObj V W` is `tensorEndAlgHom V.action W.action ∘ coproduct`.
  change (tensorEndAlgHom V.action W.action (coproduct (basis g x))) (v ⊗ₜ[ℂ] w) = _
  rw [coproduct_basis, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, tensorEndAlgHom_tmul]

/-- The action on a homogeneous pure tensor:
`δ_g x̄ · (v_a ⊗ w_b) = γ_x(x a x⁻¹, x b x⁻¹) (δ_{x a x⁻¹} x̄ · v) ⊗ (δ_{x b x⁻¹} x̄ · w)` if
`g = x a b x⁻¹`, and `0` otherwise. -/
theorem tensorObj_action_basis_proj (V W : RepDouble G ω) (g x a b : G)
    (v : V.carrier) (w : W.carrier) :
    (tensorObj V W).action (basis g x) (V.proj a v ⊗ₜ[ℂ] W.proj b w) =
      if g = x * (a * b) * x⁻¹ then
        (gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) : ℂ) •
          (V.action (basis (x * a * x⁻¹) x) v ⊗ₜ[ℂ] W.action (basis (x * b * x⁻¹) x) w)
      else 0 := by
  -- In the sum over `h` only `h = x a x⁻¹` acts nontrivially on `v_a`.
  rw [tensorObj_action_basis, Fintype.sum_eq_single (x * a * x⁻¹) fun h hne ↦ by
    rw [action_basis_proj, ite_eq_right hne, TensorProduct.zero_tmul, smul_zero]]
  by_cases hg : g = x * (a * b) * x⁻¹
  · have hinv : (x * a * x⁻¹)⁻¹ * (x * (a * b) * x⁻¹) = x * b * x⁻¹ := by group
    rw [ite_eq_left hg, hg, hinv, action_basis_proj_conj, action_basis_proj_conj]
  · have hne : (x * a * x⁻¹)⁻¹ * g ≠ x * b * x⁻¹ := fun h ↦ hg (by
      rw [eq_mul_of_inv_mul_eq h]; group)
    rw [ite_eq_right hg, action_basis_proj W, ite_eq_right hne, TensorProduct.tmul_zero, smul_zero]

/-- The same formula for homogeneous vectors given by hypotheses `V.proj a v = v` and
`W.proj b w = w` instead of by explicit projections. -/
private lemma tensorObj_action_basis_of_proj (V W : RepDouble G ω) (g x : G) {a b : G}
    {v : V.carrier} {w : W.carrier} (hv : V.proj a v = v) (hw : W.proj b w = w) :
    (tensorObj V W).action (basis g x) (v ⊗ₜ[ℂ] w) =
      if g = x * (a * b) * x⁻¹ then
        (gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) : ℂ) •
          (V.action (basis (x * a * x⁻¹) x) v ⊗ₜ[ℂ] W.action (basis (x * b * x⁻¹) x) w)
      else 0 := by
  have h := tensorObj_action_basis_proj V W g x a b v w
  rwa [hv, hw] at h

/-- The grading of a tensor product: `(v_a ⊗ w_b)_g = v_a ⊗ w_b` if `g = a b`, and `0`
otherwise. -/
theorem tensorObj_proj_tmul (V W : RepDouble G ω) (g a b : G) (v : V.carrier) (w : W.carrier) :
    (tensorObj V W).proj g (V.proj a v ⊗ₜ[ℂ] W.proj b w) =
      if g = a * b then V.proj a v ⊗ₜ[ℂ] W.proj b w else 0 := by
  rw [proj_def, tensorObj_action_basis_proj]
  by_cases hg : g = a * b <;> simp [proj, hg]

/-- `v_a ⊗ w_b` is homogeneous of degree `a b`. -/
private lemma tensorObj_proj_tmul_self (V W : RepDouble G ω) (a b : G)
    (v : V.carrier) (w : W.carrier) :
    (tensorObj V W).proj (a * b) (V.proj a v ⊗ₜ[ℂ] W.proj b w) =
      V.proj a v ⊗ₜ[ℂ] W.proj b w := by
  rw [tensorObj_proj_tmul, ite_eq_left rfl]

/-- The monoidal unit: `ℂ` with `D^ω G` acting through the counit `ε`. -/
abbrev tensorUnit : RepDouble G ω where
  carrier := ℂ
  action := (Algebra.lsmul ℂ ℂ ℂ).comp counit

/-- `a ∈ D^ω G` acts on the monoidal unit by multiplication by `ε(a)`. -/
theorem tensorUnit_action_apply (a : TwistedDouble G ω) (z : ℂ) :
    (tensorUnit (ω := ω)).action a z = counit a * z := rfl

/-- The monoidal unit is concentrated in degree `1`, since `ε(δ_g ē) = δ_{g, 1}`. -/
@[simp]
theorem tensorUnit_proj (g : G) (c : ℂ) :
    (tensorUnit (ω := ω)).proj g c = if g = 1 then c else 0 := by
  rw [proj_def, tensorUnit_action_apply, counit_basis]
  by_cases hg : g = 1 <;> simp [hg]

/-- The whiskering `V ◁ f = id_V ⊗ f` of a morphism `f : W₁ ⟶ W₂`. -/
def whiskerLeftHom (V : RepDouble G ω) {W₁ W₂ : RepDouble G ω} (f : W₁ ⟶ W₂) :
    tensorObj V W₁ ⟶ tensorObj V W₂ :=
  homOfBasis (f.hom.lTensor V.carrier) fun g x z ↦ by
    refine TensorProduct.inductionOn z (fun v w ↦ ?_) (fun p q hp hq ↦ by
      simp only [map_add, hp, hq])
    rw [tensorObj_action_basis, LinearMap.lTensor_tmul, tensorObj_action_basis, map_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by simp [hom_comm_apply f]

/-- The whiskering `f ▷ W = f ⊗ id_W` of a morphism `f : V₁ ⟶ V₂`. -/
def whiskerRightHom {V₁ V₂ : RepDouble G ω} (f : V₁ ⟶ V₂) (W : RepDouble G ω) :
    tensorObj V₁ W ⟶ tensorObj V₂ W :=
  homOfBasis (f.hom.rTensor W.carrier) fun g x z ↦ by
    refine TensorProduct.inductionOn z (fun v w ↦ ?_) (fun p q hp hq ↦ by
      simp only [map_add, hp, hq])
    rw [tensorObj_action_basis, LinearMap.rTensor_tmul, tensorObj_action_basis, map_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by simp [hom_comm_apply f]

/-! ### The associator, via `Φ⁻¹` -/

/-- The linear map underlying the associator, the action of `Φ⁻¹` followed by the associator of
vector spaces: `(u ⊗ v) ⊗ w ↦ ∑_{a, b, c} ω(a, b, c)⁻¹ u_a ⊗ (v_b ⊗ w_c)`. -/
def assocHomLinear (U V W : RepDouble G ω) :
    (U.carrier ⊗[ℂ] V.carrier) ⊗[ℂ] W.carrier →ₗ[ℂ] U.carrier ⊗[ℂ] (V.carrier ⊗[ℂ] W.carrier) :=
  ∑ a : G, ∑ b : G, ∑ c : G, (((ω.ω a b c)⁻¹ : ℂˣ) : ℂ) •
    ((TensorProduct.assoc ℂ U.carrier V.carrier W.carrier).toLinearMap.comp
      (TensorProduct.map (TensorProduct.map (U.proj a) (V.proj b)) (W.proj c)))

/-- The linear map underlying the inverse associator, the action of `Φ`:
`u ⊗ (v ⊗ w) ↦ ∑_{a, b, c} ω(a, b, c) (u_a ⊗ v_b) ⊗ w_c`. -/
def assocInvLinear (U V W : RepDouble G ω) :
    U.carrier ⊗[ℂ] (V.carrier ⊗[ℂ] W.carrier) →ₗ[ℂ] (U.carrier ⊗[ℂ] V.carrier) ⊗[ℂ] W.carrier :=
  ∑ a : G, ∑ b : G, ∑ c : G, (ω.ω a b c : ℂ) •
    ((TensorProduct.assoc ℂ U.carrier V.carrier W.carrier).symm.toLinearMap.comp
      (TensorProduct.map (U.proj a) (TensorProduct.map (V.proj b) (W.proj c))))

/-- On homogeneous tensors the associator is
`(u_a ⊗ v_b) ⊗ w_c ↦ ω(a, b, c)⁻¹ u_a ⊗ (v_b ⊗ w_c)`. -/
lemma assocHomLinear_proj (U V W : RepDouble G ω) (a b c : G)
    (u : U.carrier) (v : V.carrier) (w : W.carrier) :
    assocHomLinear U V W ((U.proj a u ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] W.proj c w) =
      (((ω.ω a b c)⁻¹ : ℂˣ) : ℂ) • (U.proj a u ⊗ₜ[ℂ] (V.proj b v ⊗ₜ[ℂ] W.proj c w)) := by
  unfold assocHomLinear
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b, Fintype.sum_eq_single c]
  · simp
  · intro c' hc'; simp [proj_proj_ne W hc']
  · intro b' hb'; simp [proj_proj_ne V hb']
  · intro a' ha'; simp [proj_proj_ne U ha']

/-- On homogeneous tensors the inverse associator is
`u_a ⊗ (v_b ⊗ w_c) ↦ ω(a, b, c) (u_a ⊗ v_b) ⊗ w_c`. -/
lemma assocInvLinear_proj (U V W : RepDouble G ω) (a b c : G)
    (u : U.carrier) (v : V.carrier) (w : W.carrier) :
    assocInvLinear U V W (U.proj a u ⊗ₜ[ℂ] (V.proj b v ⊗ₜ[ℂ] W.proj c w)) =
      (ω.ω a b c : ℂ) • ((U.proj a u ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] W.proj c w) := by
  unfold assocInvLinear
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b, Fintype.sum_eq_single c]
  · simp
  · intro c' hc'; simp [proj_proj_ne W hc']
  · intro b' hb'; simp [proj_proj_ne V hb']
  · intro a' ha'; simp [proj_proj_ne U ha']

/-- `assocHomLinear_proj` for homogeneous vectors given by hypotheses `U.proj a u = u`,
`V.proj b v = v` and `W.proj c w = w`. -/
private lemma assocHomLinear_of_proj (U V W : RepDouble G ω) {a b c : G}
    {u : U.carrier} {v : V.carrier} {w : W.carrier}
    (hu : U.proj a u = u) (hv : V.proj b v = v) (hw : W.proj c w = w) :
    assocHomLinear U V W ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      (((ω.ω a b c)⁻¹ : ℂˣ) : ℂ) • (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) := by
  have h := assocHomLinear_proj U V W a b c u v w
  rwa [hu, hv, hw] at h

/-- `assocInvLinear_proj` for homogeneous vectors given by hypotheses `U.proj a u = u`,
`V.proj b v = v` and `W.proj c w = w`. -/
private lemma assocInvLinear_of_proj (U V W : RepDouble G ω) {a b c : G}
    {u : U.carrier} {v : V.carrier} {w : W.carrier}
    (hu : U.proj a u = u) (hv : V.proj b v = v) (hw : W.proj c w = w) :
    assocInvLinear U V W (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      (ω.ω a b c : ℂ) • ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) := by
  have h := assocInvLinear_proj U V W a b c u v w
  rwa [hu, hv, hw] at h

/-- The associator is a morphism of `D^ω G`-modules. On `(u_a ⊗ v_b) ⊗ w_c`, with
`a' = x a x⁻¹`, `b' = x b x⁻¹`, `c' = x c x⁻¹`, both sides are multiples of
`(δ_{a'} x̄ · u) ⊗ ((δ_{b'} x̄ · v) ⊗ (δ_{c'} x̄ · w))`, and the coefficients agree by
Equation (2.9):
`γ_x(a' b', c') γ_x(a', b') ω(a', b', c')⁻¹ = ω(a, b, c)⁻¹ γ_x(a', b' c') γ_x(b', c')`. -/
private lemma assocHomLinear_comm (U V W : RepDouble G ω) (g x : G)
    (z : (U.carrier ⊗[ℂ] V.carrier) ⊗[ℂ] W.carrier) :
    assocHomLinear U V W ((tensorObj (tensorObj U V) W).action (basis g x) z) =
      (tensorObj U (tensorObj V W)).action (basis g x) (assocHomLinear U V W z) := by
  refine LinearMap.congr_fun (eq_of_proj₃_left
    (f₁ := (assocHomLinear U V W).comp ((tensorObj (tensorObj U V) W).action (basis g x)))
    (f₂ := ((tensorObj U (tensorObj V W)).action (basis g x)).comp (assocHomLinear U V W))
    fun a b c u v w ↦ ?_) z
  simp only [LinearMap.comp_apply]
  rw [assocHomLinear_proj, map_smul,
    tensorObj_action_basis_of_proj (tensorObj U V) W g x
      (tensorObj_proj_tmul_self U V a b u v) (proj_proj_same W c w),
    tensorObj_action_basis_of_proj U (tensorObj V W) g x
      (proj_proj_same U a u) (tensorObj_proj_tmul_self V W b c v w)]
  by_cases hg : g = x * (a * b * c) * x⁻¹
  · subst hg
    rw [ite_eq_left rfl, ite_eq_left (by group), map_smul,
      tensorObj_action_basis_proj U V _ x a b, ite_eq_left rfl,
      tensorObj_action_basis_proj V W _ x b c, ite_eq_left rfl,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, smul_smul, smul_smul,
      smul_smul, action_basis_proj_conj, action_basis_proj_conj,
      assocHomLinear_of_proj U V W (proj_action_basis_same U (x * a * x⁻¹) x u)
        (proj_action_basis_same V (x * b * x⁻¹) x v) (proj_action_basis_same W (x * c * x⁻¹) x w),
      smul_smul]
    congr 1
    norm_cast
    exact gamma_cocycle_conj ω x a b c
  · rw [ite_eq_right hg, ite_eq_right (by simpa [mul_assoc] using hg), map_zero, smul_zero]

/-- The associator `(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)` of `Rep(D^ω G)`, given by the action of `Φ⁻¹`:
`(u_a ⊗ v_b) ⊗ w_c ↦ ω(a, b, c)⁻¹ u_a ⊗ (v_b ⊗ w_c)`. -/
def associatorIso (U V W : RepDouble G ω) :
    tensorObj (tensorObj U V) W ≅ tensorObj U (tensorObj V W) :=
  isoOfLinearInverse
    (homOfBasis (assocHomLinear U V W) (assocHomLinear_comm U V W))
    (assocInvLinear U V W)
    (eq_of_proj₃_left fun a b c u v w ↦ by
      rw [homOfBasis_hom, LinearMap.comp_apply, LinearMap.id_apply, assocHomLinear_proj,
        map_smul, assocInvLinear_proj, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_smul])
    (eq_of_proj₃_right fun a b c u v w ↦ by
      rw [homOfBasis_hom, LinearMap.comp_apply, LinearMap.id_apply, assocInvLinear_proj,
        map_smul, assocHomLinear_proj, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_smul])

/-! ### Unitors and the monoidal structure -/

/-- The left unitor `𝟙 ⊗ V ≅ V`, `c ⊗ v ↦ c • v`. -/
def leftUnitorIso (V : RepDouble G ω) : tensorObj tensorUnit V ≅ V :=
  isoOfLinearInverse
    (homOfBasis (TensorProduct.lid ℂ V.carrier).toLinearMap fun g x z ↦ by
      refine TensorProduct.inductionOn z (fun c v ↦ ?_) (fun p q hp hq ↦ by
        simp only [map_add, hp, hq])
      -- Since `ε(δ_h x̄) = δ_{h, 1}`, only `h = 1` contributes to `Δ(δ_g x̄)`.
      rw [tensorObj_action_basis, map_sum, Fintype.sum_eq_single 1]
      · simp
      · intro h hh; simp [hh])
    (TensorProduct.lid ℂ V.carrier).symm.toLinearMap
    (TensorProduct.ext' fun c v ↦ by simp)
    (LinearMap.ext fun v ↦ by simp)

/-- The right unitor `V ⊗ 𝟙 ≅ V`, `v ⊗ c ↦ c • v`. -/
def rightUnitorIso (V : RepDouble G ω) : tensorObj V tensorUnit ≅ V :=
  isoOfLinearInverse
    (homOfBasis (TensorProduct.rid ℂ V.carrier).toLinearMap fun g x z ↦ by
      refine TensorProduct.inductionOn z (fun v c ↦ ?_) (fun p q hp hq ↦ by
        simp only [map_add, hp, hq])
      -- Since `ε(δ_{h⁻¹g} x̄) = δ_{h, g}`, only `h = g` contributes to `Δ(δ_g x̄)`.
      rw [tensorObj_action_basis, map_sum, Fintype.sum_eq_single g]
      · simp
      · intro h hh
        have hne : h⁻¹ * g ≠ 1 := fun h1 ↦ hh (inv_mul_eq_one.mp h1)
        simp [hne])
    (TensorProduct.rid ℂ V.carrier).symm.toLinearMap
    (TensorProduct.ext' fun v c ↦ by simp)
    (LinearMap.ext fun v ↦ by simp)

/-- The pentagon axiom on `((w_a ⊗ x_b) ⊗ y_c) ⊗ z_d` is the 3-cocycle condition
`ω(b, c, d) ω(a, bc, d) ω(a, b, c) = ω(a, b, cd) ω(ab, c, d)`, inverted. -/
private lemma pentagon_hom (W X Y Z : RepDouble G ω) :
    (whiskerRightHom (associatorIso W X Y).hom Z ≫ (associatorIso W (tensorObj X Y) Z).hom ≫
      whiskerLeftHom W (associatorIso X Y Z).hom) =
    (associatorIso (tensorObj W X) Y Z).hom ≫ (associatorIso W X (tensorObj Y Z)).hom :=
  hom_ext <| eq_of_proj₄ fun a b c d w x y z ↦ by
    simp only [comp_hom, LinearMap.comp_apply, associatorIso, isoOfLinearInverse_hom,
      whiskerRightHom, whiskerLeftHom, homOfBasis_hom]
    -- Left side: the scalars `ω(a, b, c)⁻¹`, `ω(a, bc, d)⁻¹` and `ω(b, c, d)⁻¹` in turn.
    rw [LinearMap.rTensor_tmul, assocHomLinear_proj, ← TensorProduct.smul_tmul', map_smul,
      map_smul,
      assocHomLinear_of_proj W (tensorObj X Y) Z (proj_proj_same W a w)
        (tensorObj_proj_tmul_self X Y b c x y) (proj_proj_same Z d z),
      map_smul, LinearMap.lTensor_tmul, assocHomLinear_proj, TensorProduct.tmul_smul, smul_smul,
      smul_smul]
    -- Right side: the scalars `ω(ab, c, d)⁻¹` and `ω(a, b, cd)⁻¹`.
    rw [assocHomLinear_of_proj (tensorObj W X) Y Z (tensorObj_proj_tmul_self W X a b w x)
        (proj_proj_same Y c y) (proj_proj_same Z d z),
      map_smul,
      assocHomLinear_of_proj W X (tensorObj Y Z) (proj_proj_same W a w) (proj_proj_same X b x)
        (tensorObj_proj_tmul_self Y Z c d y z),
      smul_smul]
    congr 1
    norm_cast
    exact pentagon_inv ω a b c d

instance instMonoidalCategory : MonoidalCategory (RepDouble G ω) where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeftHom
  whiskerRight := whiskerRightHom
  tensorHom f g := whiskerRightHom f _ ≫ whiskerLeftHom _ g
  tensorUnit := tensorUnit
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
  id_tensorHom_id _ _ := hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    simp [whiskerRightHom, whiskerLeftHom]
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    simp [whiskerRightHom, whiskerLeftHom]
  whiskerLeft_id _ _ := hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    simp [whiskerLeftHom]
  id_whiskerRight _ _ := hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    simp [whiskerRightHom]
  associator_naturality f₁ f₂ f₃ := hom_ext <| eq_of_proj₃_left fun a b c u v w ↦ by
    -- Morphisms preserve degrees, so both sides carry the same scalar `ω(a, b, c)⁻¹`.
    simp only [comp_hom, LinearMap.comp_apply, associatorIso, isoOfLinearInverse_hom,
      whiskerRightHom, whiskerLeftHom, homOfBasis_hom, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul]
    rw [assocHomLinear_proj, map_smul, LinearMap.rTensor_tmul, map_smul, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hom_comm_proj f₁,
      hom_comm_proj f₂, hom_comm_proj f₃, assocHomLinear_proj]
  leftUnitor_naturality f := hom_ext <| TensorProduct.ext' fun c v ↦ by
    simp [leftUnitorIso, whiskerLeftHom]
  rightUnitor_naturality f := hom_ext <| TensorProduct.ext' fun v c ↦ by
    simp [rightUnitorIso, whiskerRightHom]
  pentagon W X Y Z := by exact pentagon_hom W X Y Z
  triangle X Y := hom_ext <| eq_of_proj₃_left fun a b c x u y ↦ by
    -- The unit is concentrated in degree `1`, and `ω(a, 1, c) = 1`.
    by_cases hb : b = 1
    · subst hb
      simp only [comp_hom, LinearMap.comp_apply, associatorIso, isoOfLinearInverse_hom,
        whiskerRightHom, whiskerLeftHom, rightUnitorIso, leftUnitorIso, homOfBasis_hom]
      rw [assocHomLinear_proj, ω.one_mid, inv_one, Units.val_one, one_smul]
      simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.smul_tmul]
    · have hu : tensorUnit.proj b u = 0 := by simp [proj, hb]
      simp [hu]

/-! ### Underlying linear maps of the monoidal structure morphisms -/

/-- The linear map underlying `V ◁ f` is `id_V ⊗ f`. -/
@[simp]
theorem whiskerLeft_hom (V : RepDouble G ω) {W₁ W₂ : RepDouble G ω} (f : W₁ ⟶ W₂) :
    (V ◁ f).hom = f.hom.lTensor V.carrier := by rfl

/-- The linear map underlying `f ▷ W` is `f ⊗ id_W`. -/
@[simp]
theorem whiskerRight_hom {V₁ V₂ : RepDouble G ω} (f : V₁ ⟶ V₂) (W : RepDouble G ω) :
    (f ▷ W).hom = f.hom.rTensor W.carrier := by rfl

/-- The linear map underlying `f ⊗ₘ g` is `(id ⊗ g) ∘ (f ⊗ id)`. -/
@[simp]
theorem tensorHom_hom {V₁ V₂ W₁ W₂ : RepDouble G ω} (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) :
    (f ⊗ₘ g).hom = (g.hom.lTensor V₂.carrier).comp (f.hom.rTensor W₁.carrier) := by rfl

/-- The linear map underlying the associator `(α_ U V W).hom` is `assocHomLinear U V W`, the
action of `Φ⁻¹`. -/
@[simp]
theorem associator_hom_hom (U V W : RepDouble G ω) :
    (α_ U V W).hom.hom = assocHomLinear U V W := by rfl

/-- The linear map underlying the inverse associator `(α_ U V W).inv` is `assocInvLinear U V W`,
the action of `Φ`. -/
@[simp]
theorem associator_inv_hom (U V W : RepDouble G ω) :
    (α_ U V W).inv.hom = assocInvLinear U V W := by rfl

/-- The linear map underlying the left unitor `(λ_ V).hom` is `c ⊗ v ↦ c • v`. -/
@[simp]
theorem leftUnitor_hom_hom (V : RepDouble G ω) :
    (λ_ V).hom.hom = (TensorProduct.lid ℂ V.carrier).toLinearMap := by rfl

/-- The linear map underlying the inverse left unitor `(λ_ V).inv` is `v ↦ 1 ⊗ v`. -/
@[simp]
theorem leftUnitor_inv_hom (V : RepDouble G ω) :
    (λ_ V).inv.hom = (TensorProduct.lid ℂ V.carrier).symm.toLinearMap := by rfl

/-- The linear map underlying the right unitor `(ρ_ V).hom` is `v ⊗ c ↦ c • v`. -/
@[simp]
theorem rightUnitor_hom_hom (V : RepDouble G ω) :
    (ρ_ V).hom.hom = (TensorProduct.rid ℂ V.carrier).toLinearMap := by rfl

/-- The linear map underlying the inverse right unitor `(ρ_ V).inv` is `v ↦ v ⊗ 1`. -/
@[simp]
theorem rightUnitor_inv_hom (V : RepDouble G ω) :
    (ρ_ V).inv.hom = (TensorProduct.rid ℂ V.carrier).symm.toLinearMap := by rfl

instance instMonoidalPreadditive : MonoidalPreadditive (RepDouble G ω) where
  whiskerLeft_zero := by intros; exact hom_ext (by simp)
  zero_whiskerRight := by intros; exact hom_ext (by simp)
  whiskerLeft_add := by intros; exact hom_ext (by simp)
  add_whiskerRight := by intros; exact hom_ext (by simp)

instance instMonoidalLinear : MonoidalLinear ℂ (RepDouble G ω) where
  whiskerLeft_smul := by intros; exact hom_ext (by simp)
  smul_whiskerRight := by intros; exact hom_ext (by simp)

/-! ### The braiding, via the universal `R`-matrix -/

/-- The linear map underlying the braiding, the action of `R = ∑_{a, h} δ_a ē ⊗ δ_h ā` followed
by the flip: `v ⊗ w ↦ ∑_{a, b} (δ_{a b a⁻¹} ā · w) ⊗ v_a`. -/
def braidingHomLinear (V W : RepDouble G ω) :
    V.carrier ⊗[ℂ] W.carrier →ₗ[ℂ] W.carrier ⊗[ℂ] V.carrier :=
  ∑ a : G, ∑ b : G, (TensorProduct.comm ℂ V.carrier W.carrier).toLinearMap.comp
    (TensorProduct.map (V.proj a) (W.action (basis (a * b * a⁻¹) a)))

/-- The linear map underlying the inverse braiding, the flip followed by the action of
`R⁻¹ = ∑_{a, b} θ_{a b a⁻¹}(a, a⁻¹)⁻¹ δ_a ē ⊗ δ_b ā⁻¹`. -/
def braidingInvLinear (V W : RepDouble G ω) :
    W.carrier ⊗[ℂ] V.carrier →ₗ[ℂ] V.carrier ⊗[ℂ] W.carrier :=
  ∑ a : G, ∑ b : G, (((theta ω (a * b * a⁻¹) a a⁻¹)⁻¹ : ℂˣ) : ℂ) •
    ((TensorProduct.comm ℂ W.carrier V.carrier).toLinearMap.comp
      (TensorProduct.map (W.action (basis b a⁻¹)) (V.proj a)))

/-- On homogeneous tensors the braiding is `v_a ⊗ w_b ↦ (δ_{a b a⁻¹} ā · w) ⊗ v_a`. -/
lemma braidingHomLinear_proj (V W : RepDouble G ω) (a b : G)
    (v : V.carrier) (w : W.carrier) :
    braidingHomLinear V W (V.proj a v ⊗ₜ[ℂ] W.proj b w) =
      W.action (basis (a * b * a⁻¹) a) w ⊗ₜ[ℂ] V.proj a v := by
  unfold braidingHomLinear
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · simp [action_basis_proj_conj]
  · intro b' hb'
    have hne : a * b' * a⁻¹ ≠ a * b * a⁻¹ := fun h ↦ hb' (by simpa using h)
    rw [action_basis_proj, ite_eq_right hne, TensorProduct.zero_tmul]
  · intro a' ha'
    simp [proj_proj_ne V ha']

/-- On homogeneous tensors the inverse braiding is
`w_c ⊗ v_a ↦ θ_c(a, a⁻¹)⁻¹ v_a ⊗ (δ_{a⁻¹ c a} ā⁻¹ · w)`. -/
lemma braidingInvLinear_proj (V W : RepDouble G ω) (a c : G)
    (w : W.carrier) (v : V.carrier) :
    braidingInvLinear V W (W.proj c w ⊗ₜ[ℂ] V.proj a v) =
      (((theta ω c a a⁻¹)⁻¹ : ℂˣ) : ℂ) •
        (V.proj a v ⊗ₜ[ℂ] W.action (basis (a⁻¹ * c * a) a⁻¹) w) := by
  unfold braidingInvLinear
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single (a⁻¹ * c * a)]
  · have hc : a * (a⁻¹ * c * a) * a⁻¹ = c := by group
    rw [hc, proj_proj_same, action_basis_proj, ite_eq_left (by group)]
  · intro b' hb'
    rw [action_basis_proj, ite_eq_right (fun h ↦ hb' (by simpa using h)), TensorProduct.tmul_zero,
      smul_zero]
  · intro a' ha'
    simp [proj_proj_ne V ha']

/-- `braidingHomLinear_proj` for homogeneous vectors given by hypotheses `V.proj a v = v` and
`W.proj b w = w`. -/
private lemma braidingHomLinear_of_proj (V W : RepDouble G ω) {a b : G}
    {v : V.carrier} {w : W.carrier} (hv : V.proj a v = v) (hw : W.proj b w = w) :
    braidingHomLinear V W (v ⊗ₜ[ℂ] w) = W.action (basis (a * b * a⁻¹) a) w ⊗ₜ[ℂ] v := by
  have h := braidingHomLinear_proj V W a b v w
  rwa [hv, hw] at h

/-- `braidingInvLinear_proj` for homogeneous vectors given by hypotheses `W.proj c w = w` and
`V.proj a v = v`. -/
private lemma braidingInvLinear_of_proj (V W : RepDouble G ω) {a c : G}
    {w : W.carrier} {v : V.carrier} (hw : W.proj c w = w) (hv : V.proj a v = v) :
    braidingInvLinear V W (w ⊗ₜ[ℂ] v) =
      (((theta ω c a a⁻¹)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] W.action (basis (a⁻¹ * c * a) a⁻¹) w) := by
  have h := braidingInvLinear_proj V W a c w v
  rwa [hv, hw] at h

/-- The braiding is a morphism of `D^ω G`-modules. On `v_a ⊗ w_b`, with `a' = x a x⁻¹`,
`b' = x b x⁻¹` and `c' = a' b' a'⁻¹`, both sides are multiples of
`(δ_{c'} (xa)̄ · w) ⊗ (δ_{a'} x̄ · v)`, and the coefficients agree by
`γ_x(a', b') θ_{c'}(a', x) = γ_x(c', a') θ_{c'}(x, a)`
(`braiding_intertwine_scalar`). -/
private lemma braidingHomLinear_comm (V W : RepDouble G ω) (g x : G)
    (z : V.carrier ⊗[ℂ] W.carrier) :
    braidingHomLinear V W ((tensorObj V W).action (basis g x) z) =
      (tensorObj W V).action (basis g x) (braidingHomLinear V W z) := by
  refine LinearMap.congr_fun (eq_of_proj₂
    (f₁ := (braidingHomLinear V W).comp ((tensorObj V W).action (basis g x)))
    (f₂ := ((tensorObj W V).action (basis g x)).comp (braidingHomLinear V W))
    fun a b v w ↦ ?_) z
  simp only [LinearMap.comp_apply]
  have hconj : a * b * a⁻¹ * a = a * b := by group
  rw [tensorObj_action_basis_proj, braidingHomLinear_proj,
    tensorObj_action_basis_of_proj W V g x (proj_action_basis_same W (a * b * a⁻¹) a w)
      (proj_proj_same V a v), hconj]
  by_cases hg : g = x * (a * b) * x⁻¹
  · have h₁ : x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹ = x * (a * b * a⁻¹) * x⁻¹ := by
      group
    have h₂ : x * a * x⁻¹ * x = x * a := by group
    rw [ite_eq_left hg, ite_eq_left hg, map_smul,
      braidingHomLinear_of_proj V W (proj_action_basis_same V (x * a * x⁻¹) x v)
        (proj_action_basis_same W (x * b * x⁻¹) x w),
      action_basis_proj_conj, action_basis_basis, ite_eq_left rfl, action_basis_basis,
      ite_eq_left rfl, h₁, h₂, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_smul,
      smul_smul]
    congr 1
    norm_cast
    -- Reduce the words in `G` to normal form, then apply the identity.
    simpa only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
      mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one, inv_one]
      using braiding_intertwine_scalar ω x (x * a * x⁻¹) (x * b * x⁻¹)
  · rw [ite_eq_right hg, ite_eq_right hg, map_zero]

/-- The inverse braiding is a left inverse of the braiding: on `v_a ⊗ w_b` the composite is
multiplication by `θ_{a b a⁻¹}(a, a⁻¹)⁻¹ θ_b(a⁻¹, a) = 1` (`theta_conj_inv_self`). -/
private lemma braidingInvLinear_comp_braidingHomLinear (V W : RepDouble G ω) :
    (braidingInvLinear V W).comp (braidingHomLinear V W) = LinearMap.id :=
  eq_of_proj₂ fun a b v w ↦ by
    have hb : a⁻¹ * (a * b * a⁻¹) * a = b := by group
    rw [LinearMap.comp_apply, LinearMap.id_apply, braidingHomLinear_proj,
      braidingInvLinear_of_proj V W (proj_action_basis_same W (a * b * a⁻¹) a w)
        (proj_proj_same V a v),
      action_basis_basis, ite_eq_left (by group), theta_conj_inv_self, TensorProduct.tmul_smul,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, hb, inv_mul_cancel,
      ← proj_def]

/-- The inverse braiding is a right inverse of the braiding: on `w_c ⊗ v_a` the composite is
multiplication by `θ_c(a, a⁻¹)⁻¹ θ_c(a, a⁻¹) = 1`. -/
private lemma braidingHomLinear_comp_braidingInvLinear (V W : RepDouble G ω) :
    (braidingHomLinear V W).comp (braidingInvLinear V W) = LinearMap.id :=
  eq_of_proj₂ fun c a w v ↦ by
    have hc : a * (a⁻¹ * c * a) * a⁻¹ = c := by group
    rw [LinearMap.comp_apply, LinearMap.id_apply, braidingInvLinear_proj, map_smul,
      braidingHomLinear_of_proj V W (proj_proj_same V a v)
        (proj_action_basis_same W (a⁻¹ * c * a) a⁻¹ w),
      action_basis_basis, ite_eq_left rfl, hc, ← TensorProduct.smul_tmul', smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, mul_inv_cancel, ← proj_def]

/-- The braiding `V ⊗ W ≅ W ⊗ V` of `Rep(D^ω G)`, given by the action of the `R`-matrix followed
by the flip: `v_a ⊗ w_b ↦ (δ_{a b a⁻¹} ā · w) ⊗ v_a`. -/
def braidingIso (V W : RepDouble G ω) : tensorObj V W ≅ tensorObj W V :=
  isoOfLinearInverse
    (homOfBasis (braidingHomLinear V W) (braidingHomLinear_comm V W))
    (braidingInvLinear V W)
    (by rw [homOfBasis_hom]; exact braidingInvLinear_comp_braidingHomLinear V W)
    (by rw [homOfBasis_hom]; exact braidingHomLinear_comp_braidingInvLinear V W)

/-- The first hexagon axiom. On `(x_a ⊗ y_b) ⊗ z_c`, with `b' = a b a⁻¹` and `c' = a c a⁻¹`,
both sides are multiples of `(δ_{b'} ā · y) ⊗ ((δ_{c'} ā · z) ⊗ x_a)`, and the coefficients
agree by `ω(a, b, c)⁻¹ γ_a(b', c') ω(b', c', a)⁻¹ = ω(b', a, c)⁻¹` (`hexagon_forward_scalar`). -/
private lemma hexagon_forward_hom (X Y Z : RepDouble G ω) :
    (associatorIso X Y Z).hom ≫ (braidingIso X (tensorObj Y Z)).hom ≫
      (associatorIso Y Z X).hom =
    whiskerRightHom (braidingIso X Y).hom Z ≫ (associatorIso Y X Z).hom ≫
      whiskerLeftHom Y (braidingIso X Z).hom :=
  hom_ext <| eq_of_proj₃_left fun a b c x y z ↦ by
    simp only [comp_hom, LinearMap.comp_apply, associatorIso, braidingIso, isoOfLinearInverse,
      homOfBasis, whiskerLeftHom, whiskerRightHom]
    -- Left side: associate, braid `x_a` past `y_b ⊗ z_c` using `Δ(δ_{a(bc)a⁻¹} ā)`, associate.
    rw [assocHomLinear_proj, map_smul, map_smul,
      braidingHomLinear_of_proj X (tensorObj Y Z) (proj_proj_same X a x)
        (tensorObj_proj_tmul_self Y Z b c y z),
      tensorObj_action_basis_proj Y Z _ a b c, ite_eq_left rfl, ← TensorProduct.smul_tmul',
      map_smul,
      assocHomLinear_of_proj Y Z X (proj_action_basis_same Y (a * b * a⁻¹) a y)
        (proj_action_basis_same Z (a * c * a⁻¹) a z) (proj_proj_same X a x),
      smul_smul, smul_smul]
    -- Right side: braid `x_a` past `y_b`, associate, braid `x_a` past `z_c`.
    rw [LinearMap.rTensor_tmul, braidingHomLinear_proj,
      assocHomLinear_of_proj Y X Z (proj_action_basis_same Y (a * b * a⁻¹) a y)
        (proj_proj_same X a x) (proj_proj_same Z c z),
      map_smul, LinearMap.lTensor_tmul, braidingHomLinear_proj]
    congr 1
    norm_cast
    exact hexagon_forward_scalar ω a b c

/-- The second hexagon axiom. On `x_a ⊗ (y_b ⊗ z_c)`, with `c' = (ab) c (ab)⁻¹`, both sides are
multiples of `((δ_{c'} (ab)̄ · z) ⊗ x_a) ⊗ y_b`, and the coefficients agree by
`ω(a, b, c) ω(c', a, b) = ω(a, b c b⁻¹, b) θ_{c'}(a, b)` (`hexagon_reverse_scalar`). -/
private lemma hexagon_reverse_hom (X Y Z : RepDouble G ω) :
    (associatorIso X Y Z).inv ≫ (braidingIso (tensorObj X Y) Z).hom ≫
      (associatorIso Z X Y).inv =
    whiskerLeftHom X (braidingIso Y Z).hom ≫ (associatorIso X Z Y).inv ≫
      whiskerRightHom (braidingIso X Z).hom Y :=
  hom_ext <| eq_of_proj₃_right fun a b c x y z ↦ by
    simp only [comp_hom, LinearMap.comp_apply, associatorIso, braidingIso, isoOfLinearInverse,
      homOfBasis, whiskerLeftHom, whiskerRightHom]
    have hc : a * (b * c * b⁻¹) * a⁻¹ = a * b * c * (a * b)⁻¹ := by group
    -- Left side: associate, braid `x_a ⊗ y_b` past `z_c`, associate.
    rw [assocInvLinear_proj, map_smul, map_smul,
      braidingHomLinear_of_proj (tensorObj X Y) Z (tensorObj_proj_tmul_self X Y a b x y)
        (proj_proj_same Z c z),
      action_basis_proj_conj,
      assocInvLinear_of_proj Z X Y (proj_action_basis_same Z (a * b * c * (a * b)⁻¹) (a * b) z)
        (proj_proj_same X a x) (proj_proj_same Y b y),
      smul_smul]
    -- Right side: braid `y_b` past `z_c`, associate, braid `x_a` past `δ_{bcb⁻¹} b̄ · z`.
    rw [LinearMap.lTensor_tmul, braidingHomLinear_proj,
      assocInvLinear_of_proj X Z Y (proj_proj_same X a x)
        (proj_action_basis_same Z (b * c * b⁻¹) b z) (proj_proj_same Y b y),
      map_smul, LinearMap.rTensor_tmul,
      braidingHomLinear_of_proj X Z (proj_proj_same X a x)
        (proj_action_basis_same Z (b * c * b⁻¹) b z),
      action_basis_basis, ite_eq_left rfl, hc, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul',
      smul_smul]
    congr 1
    norm_cast
    exact hexagon_reverse_scalar ω a b c

instance instBraidedCategory : BraidedCategory (RepDouble G ω) where
  braiding := braidingIso
  braiding_naturality_right X Y Z f := hom_ext <| eq_of_proj₂ fun a b x y ↦ by
    simp only [comp_hom, LinearMap.comp_apply, braidingIso, isoOfLinearInverse, homOfBasis,
      whiskerLeft_hom, whiskerRight_hom]
    rw [LinearMap.lTensor_tmul, hom_comm_proj f, braidingHomLinear_proj, braidingHomLinear_proj,
      LinearMap.rTensor_tmul, hom_comm_apply f]
  braiding_naturality_left f Z := hom_ext <| eq_of_proj₂ fun a b x y ↦ by
    simp only [comp_hom, LinearMap.comp_apply, braidingIso, isoOfLinearInverse, homOfBasis,
      whiskerLeft_hom, whiskerRight_hom]
    rw [LinearMap.rTensor_tmul, hom_comm_proj f, braidingHomLinear_proj, braidingHomLinear_proj,
      LinearMap.lTensor_tmul, hom_comm_proj f]
  hexagon_forward X Y Z := by exact hexagon_forward_hom X Y Z
  hexagon_reverse X Y Z := by exact hexagon_reverse_hom X Y Z

/-- The linear map underlying the braiding `(β_ V W).hom` is `braidingHomLinear V W`. -/
@[simp]
theorem braiding_hom_hom (V W : RepDouble G ω) :
    (β_ V W).hom.hom = braidingHomLinear V W := by rfl

/-- The linear map underlying the inverse braiding `(β_ V W).inv` is `braidingInvLinear V W`. -/
@[simp]
theorem braiding_inv_hom (V W : RepDouble G ω) :
    (β_ V W).inv.hom = braidingInvLinear V W := by rfl

end RepDouble

end Papers.arxiv_1808_05060

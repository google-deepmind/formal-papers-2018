module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Papers.arxiv_1808_05060.Modularity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Galois symmetry of the S-matrix (Lemma 3.3)

Section 3.2 of arXiv:1808.05060v3 speeds up the computation of the S-matrix of
`Z(Vec_G^{ω⁻¹}) ≃ Rep(D^ω G)` with a result of Coste and Gannon:

> **Lemma 3.3.** Given any row `S_x` of the S-matrix and any `σ ∈ Gal(ℚ[S_x]/ℚ)`, either
> `σ(S_x)` or `-σ(S_x)` also appears as a row of the S-matrix.

The paper adds that `-σ(S_x)` never occurs here, because the entry of every row in the column of
the unit object is a positive rational number. This module proves the lemma in that sharper form:
`σ(S_x)` is a row of the S-matrix, and the row is unique.

## Proof strategy

Write `S` for the normalized S-matrix `sMatrixNorm ω` of Theorem 2.1, `1` for the class of the
unit object, and `N_{y, z}^w` for the fusion multiplicities of `Rep(D^ω G)`.

1. *Verlinde formula.* For each simple class `x`, the row of `S` normalized by its entry in the
   unit column, `λ_x(y) = S_{x, y} / S_{x, 1}`, is a character of the fusion ring:
   `λ_x(y) λ_x(z) = ∑_w N_{y, z}^w λ_x(w)` (`verlinde_character_law_sMatrixNorm`).
   To prove this we attach to every `V : Rep(D^ω G)` the element
   `z_V = ∑_{gh = hg} tr_V(δ_h ḡ) δ_g h̄` of `D^ω G` (`centralElem`). It is central
   (`centralElem_mul_comm`, by Equation (2.10)) and multiplicative in `V`
   (`centralElem_tensor`), and by the Hopf link formula behind Theorem 2.1 it acts on a simple
   module `X` by the scalar `s_{X, V} / dim X` (`centralHom_eq_smul_of_simple`). Evaluating
   `z_{Y ⊗ Z} = z_Y z_Z` on `X`, and decomposing `Y ⊗ Z` into simple modules, gives the
   character law.
2. *Every character is a normalized row.* Since `S` is unitary (`sMatrixNorm_mul_conjTranspose`),
   the functions `λ_x` are linearly independent and their number is the rank of the fusion ring.
   Hence any `v` with `v(1) = 1` and `v(y) v(z) = ∑_w N_{y, z}^w v(w)` equals some `λ_{x'}`:
   expanding `v = ∑_a c_a λ_a`, the character law forces `c_a c_b = δ_{a, b} c_a`, and
   `∑_a c_a = 1` (`exists_row_eq_of_fusionCharacter`).
3. *Galois action.* A field homomorphism `τ` fixes the integers `N_{y, z}^w`, so `τ ∘ λ_x` is
   again a character, hence `τ ∘ λ_x = λ_{x'}` for some `x'`. Applying `τ` to the unitarity
   relation `∑_y λ_x(y) λ_x(y^*) = S_{x, 1}⁻²`, whose right-hand side is rational, gives
   `S_{x', 1}² = S_{x, 1}²`. Both numbers are positive (`S_{x, 1} = dim(x) / |G|`,
   `sMatrixNorm_unit_right`), so `S_{x', 1} = S_{x, 1}` and `τ(S_{x, y}) = S_{x', y}`.
   Uniqueness of `x'` is again unitarity: two equal rows of a unitary matrix have equal indices.

## Main declarations

* `centralElem`, `centralElem_mul_comm`, `centralElem_tensor`, `centralHom`,
  `centralHom_eq_smul_of_simple`: the central elements `z_V`.
* `verlinde_character_law`, `verlinde_character_law_sMatrixNorm`: the rows of the S-matrix are
  characters of the fusion ring.
* `simple_rightDual`, `dualClass`, `sMatrixNorm_dual_right`: the dual `x^*` of a simple class and
  `S_{x, y^*} = conj(S_{x, y})`.
* `galois_symmetry_sMatrix_intermediateField`: **Lemma 3.3**, for any subfield `K` of `ℂ`
  containing the row `S_x` and any `τ : K →ₐ[ℚ] ℂ`.
* `galois_symmetry_sMatrix`, `galoisPerm`, `galoisPerm_spec`: the same for field endomorphisms
  of `ℂ`, and the permutation of simple classes induced by an automorphism of `ℂ`.
* `galois_symmetry_drinfeldSMatrixNorm`: Lemma 3.3 for the S-matrix of `Z(Vec_G^{ω⁻¹})`.

PaperLib states a Verlinde character law for an abstract `CategoryTheory.ModularFusionRing`, but
that structure takes the Verlinde formula as one of its fields, so it cannot be used to prove the
character law for `Rep(D^ω G)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TensorProduct
open scoped Matrix
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

section VerlindeAndGaloisSymmetry

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-- `tr⟨V, g, h⟩` is the trace `tr_V(δ_g h̄)` of the basis element `δ_g h̄` of `D^ω G` acting on
the module `V`. -/
local notation "tr⟨" V ", " g ", " h "⟩" =>
  LinearMap.trace ℂ (RepDouble.carrier V) (RepDouble.action V (basis g h))

/-- `Cent(g)` is the finite set of elements of `G` commuting with `g`. -/
local notation "Cent(" g ")" => Finset.filter (fun h ↦ g * h = h * g) Finset.univ

/-! ### The central elements `z_V` of `D^ω G` -/

/-- The element `z_V = ∑_{gh = hg} tr_V(δ_h ḡ) δ_g h̄` of `D^ω G` attached to a module
`V : Rep(D^ω G)`. It is central (`centralElem_mul_comm`), and `V ↦ z_V` is multiplicative
(`centralElem_tensor`). -/
def centralElem (V : RepDouble G ω) : TwistedDouble G ω :=
  ∑ g : G, ∑ h ∈ Cent(g), tr⟨V, h, g⟩ • basis g h

/-- The coefficients of `δ_x ȳ z_V` and of `z_V δ_x ȳ` agree term by term: for commuting `g` and
`h`, and `x = y g y⁻¹`, `tr_V(δ_h ḡ) θ_x(y, h) = tr_V(δ_{y h y⁻¹} x̄) θ_x(y h y⁻¹, y)`.
This is Equation (2.10) combined with `conjScalar_mul_theta_conj`. -/
private lemma trace_mul_theta_conj (V : RepDouble G ω) {g h : G} (hc : g * h = h * g) (y : G) :
    tr⟨V, h, g⟩ * (theta ω (y * g * y⁻¹) y h : ℂ) =
      tr⟨V, y * h * y⁻¹, y * g * y⁻¹⟩ * (theta ω (y * g * y⁻¹) (y * h * y⁻¹) y : ℂ) := by
  rw [trace_action_basis_conj V hc.symm y, ← conjScalar_mul_theta_conj ω hc y, Units.val_mul]
  ring

/-- `δ_x ȳ z_V = ∑_{h ∈ C(y⁻¹xy)} tr_V(δ_h (y⁻¹xy)‾) θ_x(y, h) δ_x (yh)‾`. -/
private lemma basis_mul_centralElem (V : RepDouble G ω) (x y : G) :
    basis x y * centralElem V =
      ∑ h ∈ Cent(y⁻¹ * x * y),
        (tr⟨V, h, y⁻¹ * x * y⟩ * (theta ω x y h : ℂ)) • basis x (y * h) := by
  simp only [centralElem, Finset.mul_sum, mul_smul_comm]
  rw [Fintype.sum_eq_single (y⁻¹ * x * y)]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [basis_mul_basis, ite_eq_left (by group), smul_smul]
  · intro g hne
    have hne' : x ≠ y * g * y⁻¹ := fun heq ↦ hne (by rw [heq]; group)
    exact Finset.sum_eq_zero fun h _ ↦ by rw [basis_mul_basis, ite_eq_right hne', smul_zero]

/-- `z_V δ_x ȳ = ∑_{h ∈ C(x)} tr_V(δ_h x̄) θ_x(h, y) δ_x (hy)‾`. -/
private lemma centralElem_mul_basis (V : RepDouble G ω) (x y : G) :
    centralElem V * basis x y =
      ∑ h ∈ Cent(x), (tr⟨V, h, x⟩ * (theta ω x h y : ℂ)) • basis x (h * y) := by
  simp only [centralElem, Finset.sum_mul, smul_mul_assoc]
  rw [Fintype.sum_eq_single x]
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hc : x * h = h * x := (Finset.mem_filter.mp hh).right
    rw [basis_mul_basis, ite_eq_left (eq_mul_inv_of_mul_eq hc), smul_smul]
  · intro g hne
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hc : g * h = h * g := (Finset.mem_filter.mp hh).right
    have hne' : g ≠ h * x * h⁻¹ := fun heq ↦ hne <| by
      rw [eq_mul_inv_iff_mul_eq, hc] at heq
      exact mul_left_cancel heq
    rw [basis_mul_basis, ite_eq_right hne', smul_zero]

/-- `z_V` is central in `D^ω G`. On a basis element `δ_x ȳ` both products are sums over a
centralizer, and conjugation by `y` matches them term by term (`trace_mul_theta_conj`). -/
theorem centralElem_mul_comm (V : RepDouble G ω) (a : TwistedDouble G ω) :
    a * centralElem V = centralElem V * a := by
  rw [eq_sum_basis a]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
  have hx : y * (y⁻¹ * x * y) * y⁻¹ = x := by group
  rw [basis_mul_centralElem, centralElem_mul_basis]
  refine Finset.sum_nbij' (fun h ↦ y * h * y⁻¹) (fun h ↦ y⁻¹ * h * y) ?_ ?_
    (fun _ _ ↦ by group) (fun _ _ ↦ by group) ?_
  · intro h hh
    have hc := (Commute.conj_iff y).mpr (Finset.mem_filter.mp hh).right
    rw [hx] at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  · intro h hh
    have hc := (Commute.conj_iff y⁻¹).mpr (Finset.mem_filter.mp hh).right
    rw [inv_inv] at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  · intro h hh
    have key := trace_mul_theta_conj V (Finset.mem_filter.mp hh).right y
    rw [hx] at key
    rw [key, inv_mul_cancel_right]

/-! ### Multiplicativity: `z_{V ⊗ W} = z_V z_W` -/

/-- The character of a tensor product on commuting pairs:
`tr_{V ⊗ W}(δ_h ḡ) = ∑_{k ∈ C(g)} tr_V(δ_k ḡ) tr_W(δ_{k⁻¹h} ḡ) θ_g(k, k⁻¹h)`. -/
private lemma trace_tensor_basis_comm (V W : RepDouble G ω) {g h : G} (hc : g * h = h * g) :
    tr⟨V ⊗ W, h, g⟩ =
      ∑ k ∈ Cent(g), tr⟨V, k, g⟩ * tr⟨W, k⁻¹ * h, g⟩ * (theta ω g k (k⁻¹ * h) : ℂ) := by
  -- The coproduct `Δ(δ_h ḡ) = ∑_k γ_g(k, k⁻¹h) δ_k ḡ ⊗ δ_{k⁻¹h} ḡ` acting on `V ⊗ W`.
  have hact : (V ⊗ W).action (basis h g) =
      ∑ k : G, (gamma ω g k (k⁻¹ * h) : ℂ) •
        TensorProduct.map (V.action (basis k g)) (W.action (basis (k⁻¹ * h) g)) := by
    refine TensorProduct.ext' fun v w ↦ ?_
    -- The tensor product of `RepDouble G ω` is `RepDouble.tensorObj`.
    change (RepDouble.tensorObj V W).action (basis h g) (v ⊗ₜ[ℂ] w) = _
    rw [RepDouble.tensorObj_action_basis]
    simp [LinearMap.sum_apply, TensorProduct.map_tmul]
  -- The carrier of `V ⊗ W` is the tensor product of the carriers.
  change LinearMap.trace ℂ (V.carrier ⊗[ℂ] W.carrier) ((V ⊗ W).action (basis h g)) = _
  rw [hact, map_sum]
  simp only [map_smul, LinearMap.trace_tensorProduct', smul_eq_mul]
  -- Only the `k` commuting with `g` contribute, and for those `γ_g = θ_g`.
  rw [← Finset.sum_filter_of_ne (p := fun k ↦ g * k = k * g) fun k _ hk ↦ by
    by_contra hne
    exact hk (by rw [trace_action_basis_eq_zero_of_ne V (Ne.symm hne), zero_mul, mul_zero])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hc₁ : Commute g k := (Finset.mem_filter.mp hk).right
  rw [← theta_eq_gamma_of_comm ω hc₁ (hc₁.inv_right.mul_right hc)]
  ring

/-- The part `∑_{h ∈ C(g)} tr_V(δ_h ḡ) δ_g h̄` of `z_V` supported on `δ_g`. -/
private def centralPart (V : RepDouble G ω) (g : G) : TwistedDouble G ω :=
  ∑ h ∈ Cent(g), tr⟨V, h, g⟩ • basis g h

/-- The parts of `z_V` and `z_W` supported on different `δ_g` multiply to zero. -/
private lemma centralPart_mul_of_ne (V W : RepDouble G ω) {g g' : G} (hne : g' ≠ g) :
    centralPart V g * centralPart W g' = 0 := by
  rw [centralPart, centralPart, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h₁ hh₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
  have hc : g * h₁ = h₁ * g := (Finset.mem_filter.mp hh₁).right
  have hne' : g ≠ h₁ * g' * h₁⁻¹ := fun heq ↦ hne <| by
    rw [eq_mul_inv_iff_mul_eq, hc] at heq
    exact (mul_left_cancel heq).symm
  rw [smul_mul_assoc, mul_smul_comm, basis_mul_basis, ite_eq_right hne', smul_zero, smul_zero]

/-- On `δ_g` the product `z_V z_W` is the part of `z_{V ⊗ W}`: multiply out with
`δ_g h̄₁ δ_g h̄₂ = θ_g(h₁, h₂) δ_g (h₁h₂)‾`, substitute `h = h₁ h₂`, and recognize the character
of `V ⊗ W` (`trace_tensor_basis_comm`). -/
private lemma centralPart_mul_self (V W : RepDouble G ω) (g : G) :
    centralPart V g * centralPart W g = centralPart (V ⊗ W) g := by
  have hmem {h : G} (hh : h ∈ Cent(g)) : Commute g h := (Finset.mem_filter.mp hh).right
  have hmem' {h : G} (hh : Commute g h) : h ∈ Cent(g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
  calc centralPart V g * centralPart W g
      = ∑ h₁ ∈ Cent(g), ∑ h₂ ∈ Cent(g),
          (tr⟨V, h₁, g⟩ * tr⟨W, h₂, g⟩ * (theta ω g h₁ h₂ : ℂ)) • basis g (h₁ * h₂) := by
        rw [centralPart, centralPart, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, basis_mul_basis,
          ite_eq_left (eq_mul_inv_of_mul_eq (hmem hh₁)), smul_smul, smul_smul]
    _ = ∑ h₁ ∈ Cent(g), ∑ h ∈ Cent(g),
          (tr⟨V, h₁, g⟩ * tr⟨W, h₁⁻¹ * h, g⟩ * (theta ω g h₁ (h₁⁻¹ * h) : ℂ)) •
            basis g h := by
        refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
        refine Finset.sum_nbij' (fun h₂ ↦ h₁ * h₂) (fun h ↦ h₁⁻¹ * h)
          (fun h₂ hh₂ ↦ hmem' ((hmem hh₁).mul_right (hmem hh₂)))
          (fun h hh ↦ hmem' ((hmem hh₁).inv_right.mul_right (hmem hh)))
          (fun _ _ ↦ inv_mul_cancel_left _ _) (fun _ _ ↦ mul_inv_cancel_left _ _) fun h₂ _ ↦ ?_
        rw [inv_mul_cancel_left]
    _ = centralPart (V ⊗ W) g := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [← Finset.sum_smul, trace_tensor_basis_comm V W (hmem hh)]

/-- `V ↦ z_V` is multiplicative: `z_{V ⊗ W} = z_V z_W`. -/
theorem centralElem_tensor (V W : RepDouble G ω) :
    centralElem (V ⊗ W) = centralElem V * centralElem W := by
  -- `centralElem` is the sum of its parts `centralPart`.
  change ∑ g, centralPart (V ⊗ W) g = (∑ g, centralPart V g) * ∑ g, centralPart W g
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum, Fintype.sum_eq_single g fun g' hne ↦ centralPart_mul_of_ne V W hne,
    centralPart_mul_self]

/-! ### The action of `z_V` on a simple module -/

/-- Multiplication by the central element `z_V`, as an endomorphism of the `D^ω G`-module `X`. -/
def centralHom (V X : RepDouble G ω) : X ⟶ X where
  hom := X.action (centralElem V)
  comm a := by
    ext v
    -- Composition of the actions of `z_V` and `a` is the action of their product.
    change (X.action (centralElem V) * X.action a) v = (X.action a * X.action (centralElem V)) v
    rw [← map_mul, ← map_mul, centralElem_mul_comm]

/-- A simple `D^ω G`-module has positive dimension. -/
private lemma finrank_pos_of_simple (X : RepDouble G ω) [Simple X] :
    0 < Module.finrank ℂ X.carrier := by
  have : Nontrivial X.carrier := not_subsingleton_iff_nontrivial.mp fun hs ↦
    Simple.not_isZero X ((isZero_iff_subsingleton X).mpr hs)
  exact Module.finrank_pos

/-- On a simple module `X`, the central element `z_V` acts by the scalar `s_{X, V} / dim X`,
where `s_{X, V}` is the scalar of the Hopf link of `X` and `V`: by Schur's lemma `z_V` acts by a
scalar `c`, and taking traces gives `c dim X = tr_X(z_V) = s_{X, V}`. -/
theorem centralHom_eq_smul_of_simple (V X : RepDouble G ω) [Simple X] :
    centralHom V X =
      (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink X V)) /
        (Module.finrank ℂ X.carrier : ℂ)) • 𝟙 X := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, centralHom V X = c • 𝟙 X := by
    have h := (TauCeti.endAlgEquivOfSimple ℂ X).symm_apply_apply (End.of (centralHom V X))
    rw [TauCeti.endAlgEquivOfSimple_symm_apply] at h
    exact ⟨_, (congrArg End.asHom h).symm⟩
  have hact : X.action (centralElem V) = c • LinearMap.id := congrArg RepDouble.Hom.hom hc
  have htr : LinearMap.trace ℂ X.carrier (X.action (centralElem V)) =
      c * (Module.finrank ℂ X.carrier : ℂ) := by
    rw [hact, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hhopf : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink X V)) =
      LinearMap.trace ℂ X.carrier (X.action (centralElem V)) := by
    rw [hopfLink_repDouble_eq_smul X V, endScalar_smul_id]
    simp only [centralElem, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
  rw [hc, hhopf, htr,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (finrank_pos_of_simple X).ne')]

/-- The scalar by which a central element acts on a simple module is well defined. -/
private lemma smul_id_injective_of_simple (X : RepDouble G ω) [Simple X] {a b : ℂ}
    (h : a • (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) = b • LinearMap.id) : a = b := by
  have htr := congrArg (LinearMap.trace ℂ X.carrier) h
  simp only [map_smul, LinearMap.trace_id, smul_eq_mul] at htr
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (finrank_pos_of_simple X).ne') htr

/-! ### The unit column of the S-matrix -/

/-- The simple class of the tensor unit of `Rep(D^ω G)`. -/
def unitClass (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ω : NormalizedThreeCocycle G ℂ) : TauCeti.SimpleClasses (RepDouble G ω) :=
  TauCeti.SimpleClasses.classOf (𝟙_ (RepDouble G ω))

/-- The entry of the categorical S-matrix in row `X` and the unit column is `dim X`. -/
theorem categoricalSMatrix_unit_right (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    categoricalSMatrix ℂ (RepDouble G ω) X (unitClass G ω) =
      (Module.finrank ℂ X.repr.carrier : ℂ) := by
  have hhopf : hopfLink X.repr (unitClass G ω).repr = hopfLink X.repr (𝟙_ (RepDouble G ω)) :=
    hopfLink_eq_of_iso (Iso.refl _) (TauCeti.SimpleClasses.classOfReprIso (𝟙_ (RepDouble G ω)))
  rw [categoricalSMatrix_apply, hhopf, hopfLink_unit_right, RepDouble.quantumDim_repDouble_eq_smul,
    endScalar_smul_id]

/-- The entry of the normalized S-matrix in row `X` and the unit column is `dim(X) / |G|`, a
positive rational number. This is the observation after Lemma 3.3 that excludes the sign `-1`. -/
theorem sMatrixNorm_unit_right (hω : IsUnitaryThreeCocycle ω)
    (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    sMatrixNorm ω X (unitClass G ω) =
      (Module.finrank ℂ X.repr.carrier : ℂ) / (Fintype.card G : ℂ) := by
  rw [sMatrixNorm_eq_inv_card_mul_star_categoricalSMatrix hω, categoricalSMatrix_unit_right,
    star_natCast, div_eq_inv_mul]

/-! ### The Verlinde character law -/

/-- `z_V` depends only on the isomorphism class of `V`. -/
private lemma centralElem_eq_of_iso {A B : RepDouble G ω} (e : A ≅ B) :
    centralElem A = centralElem B :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg (· • _) (trace_action_eq_of_iso e _)

/-- `V ↦ z_V` is additive: `z_{⨁ᵢ Vᵢ} = ∑ᵢ z_{Vᵢ}`, because the trace of a block diagonal map is
the sum of the traces of its blocks. -/
private lemma centralElem_biproduct {ι : Type} [Fintype ι]
    (f : ι → RepDouble G ω) :
    centralElem (⨁ f) = ∑ i : ι, centralElem (f i) := by
  classical
  rw [centralElem_eq_of_iso (biproductIsoBiproductObj f)]
  unfold centralElem
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  -- Compute both traces in a basis adapted to the product decomposition.
  let b (i : ι) := Module.Basis.ofVectorSpace ℂ (f i).carrier
  let bPi : Module.Basis ((i : ι) × Module.Basis.ofVectorSpaceIndex ℂ (f i).carrier) ℂ
      (∀ i : ι, (f i).carrier) := Pi.basis b
  rw [LinearMap.trace_eq_matrix_trace ℂ bPi]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (b i)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bPi, Pi.basis_apply, Pi.basis_repr]
  -- `δ_h ḡ` acts on `RepDouble.biproductObj f` componentwise.
  change (b i).repr
    ((LinearMap.pi fun k ↦ (f k).action (basis h g) ∘ₗ LinearMap.proj k)
      (Pi.single i (b i j)) i) j = _
  simp

/-- **Verlinde character law** for the categorical S-matrix `s` of `Rep(D^ω G)`: for every simple
class `x`, the normalized row `λ_x(y) = s_{x, y} / s_{x, 1}` is a character of the fusion ring,
`λ_x(y) λ_x(z) = ∑_w N_{y, z}^w λ_x(w)`.

The central element `z_V` acts on `x` by the scalar `μ(V) = s_{x, V} / dim x`, so `μ` is
multiplicative for `⊗` (`centralElem_tensor`) and additive for `⊕` (`centralElem_biproduct`);
decompose `y ⊗ z` into simple modules. -/
theorem verlinde_character_law (x y z : TauCeti.SimpleClasses (RepDouble G ω)) :
    let lam (a b : TauCeti.SimpleClasses (RepDouble G ω)) : ℂ :=
      categoricalSMatrix ℂ (RepDouble G ω) a b /
        categoricalSMatrix ℂ (RepDouble G ω) a (unitClass G ω)
    lam x y * lam x z =
      ∑ w : TauCeti.SimpleClasses (RepDouble G ω),
        (TauCeti.simpleMultiplicities (y.repr ⊗ z.repr) w : ℂ) * lam x w := by
  classical
  intro lam
  -- `μ V` is the scalar by which `z_V` acts on the simple module `x`.
  let μ (V : RepDouble G ω) : ℂ :=
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink x.repr V)) /
      (Module.finrank ℂ x.repr.carrier : ℂ)
  have hμ (V : RepDouble G ω) : x.repr.action (centralElem V) = μ V • LinearMap.id :=
    congrArg RepDouble.Hom.hom (centralHom_eq_smul_of_simple V x.repr)
  have hlam (w : TauCeti.SimpleClasses (RepDouble G ω)) : lam x w = μ w.repr := by
    dsimp only [lam, μ]
    rw [categoricalSMatrix_unit_right, categoricalSMatrix_apply]
  -- Decompose `y ⊗ z ≅ ⨁ᵢ fᵢ` into simple modules, so that `z_y z_z = ∑ᵢ z_{fᵢ}`.
  obtain ⟨ι, _, f, hf, _, ⟨e⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (y.repr ⊗ z.repr)
  have hdecomp : centralElem y.repr * centralElem z.repr =
      ∑ i : ι, centralElem (TauCeti.SimpleClasses.classOf (f i)).repr := by
    rw [← centralElem_tensor, centralElem_eq_of_iso e, centralElem_biproduct f]
    exact Finset.sum_congr rfl fun i _ ↦
      centralElem_eq_of_iso (TauCeti.SimpleClasses.classOfReprIso (f i)).symm
  have hscalar : μ y.repr * μ z.repr =
      ∑ i : ι, μ (TauCeti.SimpleClasses.classOf (f i)).repr := by
    have h := congrArg x.repr.action hdecomp
    simp only [map_mul, map_sum, hμ, smul_mul_smul_comm, ← Finset.sum_smul] at h
    exact smul_id_injective_of_simple x.repr h
  -- The class `w` occurs among the `fᵢ` exactly `N_{y, z}^w` times.
  simp only [hlam]
  rw [hscalar, TauCeti.simpleMultiplicities_eq_of_iso_biproduct f e]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single (TauCeti.SimpleClasses.classOf (f i)) fun w hne ↦ by
    rw [ite_eq_right hne.symm, Nat.cast_zero, zero_mul], ite_eq_left rfl, Nat.cast_one, one_mul]

/-- **Verlinde character law** for the normalized S-matrix `S` of Theorem 2.1: for every simple
class `x`, the normalized row `λ_x(y) = S_{x, y} / S_{x, 1}` satisfies
`λ_x(y) λ_x(z) = ∑_w N_{y, z}^w λ_x(w)`. The entries of `S` are the complex conjugates of those
of the categorical S-matrix, up to the factor `|G|⁻¹`. -/
theorem verlinde_character_law_sMatrixNorm (hω : IsUnitaryThreeCocycle ω)
    (x y z : TauCeti.SimpleClasses (RepDouble G ω)) :
    let lam (a b : TauCeti.SimpleClasses (RepDouble G ω)) : ℂ :=
      sMatrixNorm ω a b / sMatrixNorm ω a (unitClass G ω)
    lam x y * lam x z =
      ∑ w : TauCeti.SimpleClasses (RepDouble G ω),
        (TauCeti.simpleMultiplicities (y.repr ⊗ z.repr) w : ℂ) * lam x w := by
  intro lam
  have hstar : ∀ a b : TauCeti.SimpleClasses (RepDouble G ω),
      lam a b = star (categoricalSMatrix ℂ (RepDouble G ω) a b /
        categoricalSMatrix ℂ (RepDouble G ω) a (unitClass G ω)) := fun a b ↦ by
    have hG_ne : (Fintype.card G : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    dsimp only [lam]
    rw [sMatrixNorm_eq_inv_card_mul_star_categoricalSMatrix hω a b,
      sMatrixNorm_eq_inv_card_mul_star_categoricalSMatrix hω a (unitClass G ω), star_div₀,
      mul_div_mul_left _ _ hG_ne]
  simp_rw [hstar]
  have hv := congrArg star (verlinde_character_law x y z)
  simpa [star_mul', star_sum, star_natCast, mul_comm] using hv

/-! ### Duals of simple classes -/

/-- A morphism of `Rep(D^ω G)` whose right adjoint mate vanishes is zero: `f` is recovered from
`(Yᘁ ◁ f) ≫ ε`, the image of `fᘁ` under the adjunction, by a zigzag identity. -/
private lemma eq_zero_of_rightAdjointMate_eq_zero {W Y : RepDouble G ω} (f : W ⟶ Y)
    (hf : fᘁ = 0) : f = 0 := by
  have hmate : (Yᘁ ◁ f) ≫ ε_ Y Yᘁ = 0 := by
    have h := rightAdjointMate_comp_evaluation f
    rw [hf] at h
    simpa using h.symm
  have hrec : (λ_ W).inv ≫ (η_ Y Yᘁ ▷ W) ≫ (α_ Y Yᘁ W).hom ≫
      (Y ◁ ((Yᘁ ◁ f) ≫ ε_ Y Yᘁ)) ≫ (ρ_ Y).hom = f := by
    calc (λ_ W).inv ≫ (η_ Y Yᘁ ▷ W) ≫ (α_ Y Yᘁ W).hom ≫
          (Y ◁ ((Yᘁ ◁ f) ≫ ε_ Y Yᘁ)) ≫ (ρ_ Y).hom
        = (λ_ W).inv ≫ (η_ Y Yᘁ ▷ W) ≫ ((α_ Y Yᘁ W).hom ≫ (Y ◁ (Yᘁ ◁ f))) ≫
          (Y ◁ ε_ Y Yᘁ) ≫ (ρ_ Y).hom := by
            rw [whiskerLeft_comp]; simp only [Category.assoc]
      _ = (λ_ W).inv ≫ ((η_ Y Yᘁ ▷ W) ≫ ((Y ⊗ Yᘁ) ◁ f)) ≫
          (α_ Y Yᘁ Y).hom ≫ (Y ◁ ε_ Y Yᘁ) ≫ (ρ_ Y).hom := by
            rw [← associator_naturality_right]; simp only [Category.assoc]
      _ = ((λ_ W).inv ≫ (𝟙_ (RepDouble G ω) ◁ f)) ≫ (η_ Y Yᘁ ▷ Y) ≫
          (α_ Y Yᘁ Y).hom ≫ (Y ◁ ε_ Y Yᘁ) ≫ (ρ_ Y).hom := by
            rw [← whisker_exchange]; simp only [Category.assoc]
      _ = f ≫ (λ_ Y).inv ≫ ((η_ Y Yᘁ ▷ Y) ≫ (α_ Y Yᘁ Y).hom ≫ (Y ◁ ε_ Y Yᘁ)) ≫
          (ρ_ Y).hom := by
            rw [← leftUnitor_inv_naturality]; simp only [Category.assoc]
      _ = f := by
            rw [ExactPairing.evaluation_coevaluation]
            simp
  rw [hmate] at hrec
  simpa only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero] using
    hrec.symm

/-- The dual `V^*` of a simple `D^ω G`-module `V` is simple. A nonzero monomorphism
`f : W ⟶ V^*` gives a nonzero, hence injective, map `V ≅ V^{**} ⟶ W^*`, so
`dim V ≤ dim W ≤ dim V^* = dim V` and `f` is bijective. -/
theorem simple_rightDual (V : RepDouble G ω) [Simple V] : Simple Vᘁ where
  mono_isIso_iff_nonzero {W} f hf := by
    have hV_pos : 0 < Module.finrank ℂ V.carrier := finrank_pos_of_simple V
    have hVdual_dim : Module.finrank ℂ Vᘁ.carrier = Module.finrank ℂ V.carrier :=
      Subspace.dual_finrank_eq
    constructor
    · -- An isomorphism onto the nonzero module `V^*` is nonzero.
      rintro hiso rfl
      have hid : 𝟙 Vᘁ = 0 := by rw [← IsIso.inv_hom_id (0 : W ⟶ Vᘁ), comp_zero]
      have hsub : Subsingleton Vᘁ.carrier := ⟨fun x y ↦
        (congrArg (fun m ↦ m.hom x) hid).trans (congrArg (fun m ↦ m.hom y) hid).symm⟩
      have hfin0 : Module.finrank ℂ Vᘁ.carrier = 0 := Module.finrank_zero_of_subsingleton
      omega
    · intro hne
      have hf_inj : Function.Injective f.hom := (mono_iff_injective f).mp hf
      -- The mate of `f`, precomposed with `V ≅ V^{**}`, is nonzero, hence injective.
      let g : V ⟶ Wᘁ := (TauCeti.pivotalIsoApp V).hom ≫ fᘁ
      have hg_ne : g ≠ 0 := fun hg0 ↦ hne <| eq_zero_of_rightAdjointMate_eq_zero f <| by
        have h1 := congrArg ((TauCeti.pivotalIsoApp V).inv ≫ ·) hg0
        simpa [g] using h1
      have hg_mono : Mono g :=
        have := TauCeti.isSplitMono_of_nonzero_from_simple hg_ne
        inferInstance
      have hg_inj : Function.Injective g.hom := (mono_iff_injective g).mp hg_mono
      -- Compare dimensions.
      have hle1 : Module.finrank ℂ W.carrier ≤ Module.finrank ℂ Vᘁ.carrier :=
        LinearMap.finrank_le_finrank_of_injective hf_inj
      have hle2 : Module.finrank ℂ V.carrier ≤ Module.finrank ℂ Wᘁ.carrier :=
        LinearMap.finrank_le_finrank_of_injective hg_inj
      have hWdual_dim : Module.finrank ℂ Wᘁ.carrier = Module.finrank ℂ W.carrier :=
        Subspace.dual_finrank_eq
      have hdim_eq : Module.finrank ℂ W.carrier = Module.finrank ℂ Vᘁ.carrier := by omega
      exact (isIso_iff_bijective f).mpr
        ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hf_inj⟩

/-- The dual `X^*` of a simple class `X` of `Rep(D^ω G)`. -/
def dualClass (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    TauCeti.SimpleClasses (RepDouble G ω) :=
  haveI : Simple X.reprᘁ := simple_rightDual X.repr
  TauCeti.SimpleClasses.classOf X.reprᘁ

/-- Dualizing a column conjugates the S-matrix: `S_{X, Y^*} = conj(S_{X, Y})` for a unitary
3-cocycle `ω`. -/
theorem sMatrixNorm_dual_right (hω : IsUnitaryThreeCocycle ω)
    (X Y : TauCeti.SimpleClasses (RepDouble G ω)) :
    sMatrixNorm ω X (dualClass Y) = star (sMatrixNorm ω X Y) := by
  have : Simple Y.reprᘁ := simple_rightDual Y.repr
  rw [sMatrixNorm_apply, sMatrixNorm_apply, star_mul', star_inv₀, star_natCast]
  congr 1
  have hhopf : hopfLink X.reprᘁ (dualClass Y).repr = hopfLink X.reprᘁ Y.reprᘁ :=
    hopfLink_eq_of_iso (Iso.refl _) (TauCeti.SimpleClasses.classOfReprIso Y.reprᘁ)
  rw [hhopf, hopfLink_dual_eq_star_hopfLink hω X.repr Y.reprᘁ, hopfLink_symm X.repr Y.reprᘁ,
    hopfLink_dual_eq_star_hopfLink hω Y.repr X.repr, star_star, hopfLink_symm Y.repr X.repr,
    hopfLink_dual_eq_star_hopfLink hω X.repr Y.repr, star_star]

/-! ### Consequences of unitarity for the rows of the S-matrix -/

/-- The positive rational number `dim(a) / |G|`, the entry `S_{a, 1}` of the S-matrix. -/
private def unitEntry (a : TauCeti.SimpleClasses (RepDouble G ω)) : ℚ :=
  (Module.finrank ℂ a.repr.carrier : ℚ) / (Fintype.card G : ℚ)

private lemma unitEntry_pos (a : TauCeti.SimpleClasses (RepDouble G ω)) : 0 < unitEntry a :=
  div_pos (Nat.cast_pos.mpr (finrank_pos_of_simple a.repr)) (Nat.cast_pos.mpr Fintype.card_pos)

/-- `S_{a, 1} = dim(a) / |G|` is rational. -/
private lemma sMatrixNorm_unit_right_rat (hω : IsUnitaryThreeCocycle ω)
    (a : TauCeti.SimpleClasses (RepDouble G ω)) :
    sMatrixNorm ω a (unitClass G ω) = algebraMap ℚ ℂ (unitEntry a) := by
  rw [sMatrixNorm_unit_right hω a]
  simp only [unitEntry, map_div₀, map_natCast]

private lemma sMatrixNorm_unit_right_ne_zero (hω : IsUnitaryThreeCocycle ω)
    (a : TauCeti.SimpleClasses (RepDouble G ω)) :
    sMatrixNorm ω a (unitClass G ω) ≠ 0 := by
  rw [sMatrixNorm_unit_right_rat hω a]
  exact (map_ne_zero _).mpr (unitEntry_pos a).ne'

/-- Distinct simple classes have distinct rows of the S-matrix, because the rows of a unitary
matrix are orthonormal. -/
private lemma sMatrixNorm_row_injective (hω : IsUnitaryThreeCocycle ω)
    {a b : TauCeti.SimpleClasses (RepDouble G ω)}
    (h : ∀ y, sMatrixNorm ω a y = sMatrixNorm ω b y) : a = b := by
  classical
  by_contra hne
  have hab := congrFun (congrFun (sMatrixNorm_mul_conjTranspose hω) a) b
  have hbb := congrFun (congrFun (sMatrixNorm_mul_conjTranspose hω) b) b
  rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at hab
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hbb
  simp_rw [h] at hab
  exact one_ne_zero (hbb.symm.trans hab)

/-- Unitarity of row `a` in terms of the normalized row `λ_a(y) = S_{a, y} / S_{a, 1}`:
`∑_y λ_a(y) λ_a(y^*) = S_{a, 1}⁻²`. -/
private lemma sum_normalizedRow_mul_dual (hω : IsUnitaryThreeCocycle ω)
    (a : TauCeti.SimpleClasses (RepDouble G ω)) :
    ∑ y, (sMatrixNorm ω a y / sMatrixNorm ω a (unitClass G ω)) *
        (sMatrixNorm ω a (dualClass y) / sMatrixNorm ω a (unitClass G ω)) =
      (sMatrixNorm ω a (unitClass G ω))⁻¹ ^ 2 := by
  classical
  have h := congrFun (congrFun (sMatrixNorm_mul_conjTranspose hω) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  calc ∑ y, (sMatrixNorm ω a y / sMatrixNorm ω a (unitClass G ω)) *
          (sMatrixNorm ω a (dualClass y) / sMatrixNorm ω a (unitClass G ω))
      = (sMatrixNorm ω a (unitClass G ω))⁻¹ ^ 2 *
          ∑ y, sMatrixNorm ω a y * (sMatrixNorm ω)ᴴ y a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sMatrixNorm_dual_right hω, Matrix.conjTranspose_apply]
        ring
    _ = (sMatrixNorm ω a (unitClass G ω))⁻¹ ^ 2 := by rw [h, mul_one]

/-! ### Characters of the fusion ring are normalized rows of the S-matrix -/

/-- Let `L` be an invertible square matrix, with inverse `M`, whose rows are characters for
structure constants `N`: `L_{a, y} L_{a, z} = ∑_w N_{y, z}^w L_{a, w}` and `L_{a, 1} = 1`. Then
every character `v` (with `v(1) = 1`) is a row of `L`.

Expand `v = ∑_a c_a L_a` with `c = v M`. Comparing the two expansions of `v(y) v(z)` in the basis
`L_a ⊗ L_b` gives `c_a c_b = δ_{a, b} c_a`, and `∑_a c_a = v(1) = 1`. So exactly one `c_a` is
nonzero, and it equals `1`. -/
private lemma exists_row_eq_of_character {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → I → I → ℂ) (L M : Matrix I I ℂ) (hLM : L * M = 1) (u : I)
    (hL_unit : ∀ a, L a u = 1)
    (hL_mul : ∀ a y z, L a y * L a z = ∑ w, N y z w * L a w)
    (v : I → ℂ) (hv_unit : v u = 1) (hv_mul : ∀ y z, v y * v z = ∑ w, N y z w * v w) :
    ∃ a, ∀ y, v y = L a y := by
  have hLM' (a b : I) : ∑ y, L a y * M y b = if a = b then 1 else 0 := by
    rw [← Matrix.mul_apply, hLM, Matrix.one_apply]
  -- The coefficients `c = v M` of `v` in the basis of rows of `L`.
  obtain ⟨c, hc⟩ : ∃ c : I → ℂ, ∀ a, c a = ∑ y, v y * M y a := ⟨_, fun _ ↦ rfl⟩
  have hv (y : I) : v y = ∑ a, c a * L a y :=
    calc v y = (v ᵥ* (M * L)) y := by rw [mul_eq_one_comm.mp hLM, Matrix.vecMul_one]
      _ = ∑ a, c a * L a y := by
        rw [← Matrix.vecMul_vecMul]
        simp only [Matrix.vecMul, dotProduct, hc]
  -- The product of two values of `v`, expanded in products of rows of `L`.
  have hvv (y z : I) : v y * v z = ∑ a, c a * (L a y * L a z) := by
    rw [hv_mul]
    simp_rw [hL_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hv w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hc_idem (a b : I) : c a * c b = if a = b then c a else 0 :=
    calc c a * c b
        = ∑ y, ∑ z, v y * v z * (M y a * M z b) := by
          rw [hc, hc, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ∑ y, ∑ z, ∑ e, c e * (L e y * M y a) * (L e z * M z b) := by
          simp_rw [hvv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦
            Finset.sum_congr rfl fun e _ ↦ by ring
      _ = ∑ e, c e * (∑ y, L e y * M y a) * ∑ z, L e z * M z b := by
          rw [Finset.sum_comm_cycle]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ = if a = b then c a else 0 := by
          simp_rw [hLM']
          rw [Fintype.sum_eq_single a fun e hne ↦ by rw [ite_eq_right hne, mul_zero, zero_mul],
            ite_eq_left rfl, mul_one, mul_ite, mul_one, mul_zero]
  have hc_sum : ∑ a, c a = 1 := by
    rw [← hv_unit, hv u]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hL_unit, mul_one]
  obtain ⟨a, ha_ne⟩ : ∃ a, c a ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hc_sum
  have ha_one : c a = 1 := by
    have h := hc_idem a a
    rw [ite_eq_left rfl] at h
    exact mul_left_cancel₀ ha_ne (h.trans (mul_one _).symm)
  have ha_zero (b : I) (hne : b ≠ a) : c b = 0 := by
    have h := hc_idem b a
    rwa [ite_eq_right hne, ha_one, mul_one] at h
  refine ⟨a, fun y ↦ ?_⟩
  rw [hv y, Fintype.sum_eq_single a fun b hne ↦ by rw [ha_zero b hne, zero_mul], ha_one, one_mul]

/-- Every character of the fusion ring of `Rep(D^ω G)` is a normalized row of the S-matrix: if
`v(1) = 1` and `v(y) v(z) = ∑_w N_{y, z}^w v(w)`, then `v(y) = S_{x', y} / S_{x', 1}` for some
simple class `x'`. The normalized rows are characters by the Verlinde formula, and the matrix
they form is invertible because `S` is unitary. -/
private lemma exists_row_eq_of_fusionCharacter (hω : IsUnitaryThreeCocycle ω)
    (v : TauCeti.SimpleClasses (RepDouble G ω) → ℂ)
    (hv_unit : v (unitClass G ω) = 1)
    (hv_verlinde : ∀ y z, v y * v z =
      ∑ w, (TauCeti.simpleMultiplicities (y.repr ⊗ z.repr) w : ℂ) * v w) :
    ∃ x' : TauCeti.SimpleClasses (RepDouble G ω),
      ∀ y, v y = sMatrixNorm ω x' y / sMatrixNorm ω x' (unitClass G ω) := by
  classical
  have hS1_ne := sMatrixNorm_unit_right_ne_zero hω
  -- `L` is the matrix of normalized rows, with inverse `M_{y, a} = S_{a, 1} conj(S_{a, y})`.
  let L : Matrix _ _ ℂ := Matrix.of fun a y : TauCeti.SimpleClasses (RepDouble G ω) ↦
    sMatrixNorm ω a y / sMatrixNorm ω a (unitClass G ω)
  let M : Matrix _ _ ℂ := Matrix.of fun y a : TauCeti.SimpleClasses (RepDouble G ω) ↦
    sMatrixNorm ω a (unitClass G ω) * star (sMatrixNorm ω a y)
  have hLM : L * M = 1 := by
    ext a b
    have hsum : (L * M) a b =
        sMatrixNorm ω b (unitClass G ω) / sMatrixNorm ω a (unitClass G ω) *
          (sMatrixNorm ω * (sMatrixNorm ω)ᴴ) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      dsimp only [L, M, Matrix.of_apply]
      ring
    rw [hsum, sMatrixNorm_mul_conjTranspose hω]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, mul_one, div_self (hS1_ne a)]
    · rw [Matrix.one_apply_ne hab, mul_zero]
  exact exists_row_eq_of_character
    (fun (y z : TauCeti.SimpleClasses (RepDouble G ω)) w ↦
      (TauCeti.simpleMultiplicities (y.repr ⊗ z.repr) w : ℂ)) L M hLM (unitClass G ω)
    (fun a ↦ div_self (hS1_ne a)) (fun a y z ↦ verlinde_character_law_sMatrixNorm hω a y z)
    v hv_unit hv_verlinde

/-! ### Lemma 3.3 -/

/-- **Lemma 3.3** (Coste and Gannon; Section 3.2). Let `S` be the S-matrix of `Rep(D^ω G)` for a
unitary 3-cocycle `ω`, let `x` be a simple class, and let `K ⊆ ℂ` be a field containing the row
`S_x`, for instance `K = ℚ[S_x]`. For every field homomorphism `τ : K → ℂ` over `ℚ`, in particular
for every `τ ∈ Gal(ℚ[S_x]/ℚ)`, the list `τ(S_x)` is again a row of `S`: there is a unique simple
class `x'` with `τ(S_{x, y}) = S_{x', y}` for all `y`.

The paper states that `τ(S_x)` or `-τ(S_x)` is a row, and then observes that the sign `-1` does
not occur because `S_{x, 1}` is a positive rational number; that sharper form is what is proved
here. The proof is outlined in the module docstring. -/
theorem galois_symmetry_sMatrix_intermediateField (hω : IsUnitaryThreeCocycle ω)
    (x : TauCeti.SimpleClasses (RepDouble G ω))
    (K : IntermediateField ℚ ℂ)
    (hK : ∀ y : TauCeti.SimpleClasses (RepDouble G ω), sMatrixNorm ω x y ∈ K)
    (τ : K →ₐ[ℚ] ℂ) :
    ∃! x' : TauCeti.SimpleClasses (RepDouble G ω),
      ∀ y : TauCeti.SimpleClasses (RepDouble G ω),
        τ ⟨sMatrixNorm ω x y, hK y⟩ = sMatrixNorm ω x' y := by
  have hS1 := sMatrixNorm_unit_right_rat (G := G) hω
  have hS1_ne := sMatrixNorm_unit_right_ne_zero (G := G) hω
  -- The normalized row `λ_x(y) = S_{x, y} / S_{x, 1}` as a function to `K`.
  let lamK (y : TauCeti.SimpleClasses (RepDouble G ω)) : K :=
    ⟨sMatrixNorm ω x y / sMatrixNorm ω x (unitClass G ω), K.div_mem (hK y) (hK _)⟩
  -- Step 1: `τ ∘ λ_x` is a character of the fusion ring, so it is `λ_{x'}` for some `x'`.
  have hτ_verlinde (y z : TauCeti.SimpleClasses (RepDouble G ω)) : τ (lamK y) * τ (lamK z) =
      ∑ w, (TauCeti.simpleMultiplicities (y.repr ⊗ z.repr) w : ℂ) * τ (lamK w) := by
    have hK_eq : lamK y * lamK z =
        ∑ w, (TauCeti.simpleMultiplicities (y.repr ⊗ z.repr) w : K) * lamK w := by
      apply Subtype.ext
      push_cast
      exact verlinde_character_law_sMatrixNorm hω x y z
    simpa only [map_mul, map_sum, map_natCast] using congrArg τ hK_eq
  have hτ_unit : τ (lamK (unitClass G ω)) = 1 := by
    have h1 : lamK (unitClass G ω) = 1 := Subtype.ext (div_self (hS1_ne x))
    rw [h1, map_one]
  obtain ⟨x', hx'⟩ := exists_row_eq_of_fusionCharacter hω (fun y ↦ τ (lamK y)) hτ_unit hτ_verlinde
  -- Step 2: `S_{x', 1} = S_{x, 1}`, by applying `τ` to `∑_y λ_x(y) λ_x(y^*) = S_{x, 1}⁻²`.
  have hunit : unitEntry x' = unitEntry x := by
    have hK_norm : ∑ y, lamK y * lamK (dualClass y) = algebraMap ℚ K ((unitEntry x)⁻¹ ^ 2) := by
      apply Subtype.ext
      push_cast
      rw [sum_normalizedRow_mul_dual hω x, hS1 x]
      simp only [map_inv₀]
    have hτ := congrArg τ hK_norm
    simp only [map_sum, map_mul, AlgHom.commutes, hx'] at hτ
    rw [sum_normalizedRow_mul_dual hω x', hS1 x', ← map_inv₀, ← map_pow] at hτ
    have hsq : (unitEntry x')⁻¹ ^ 2 = (unitEntry x)⁻¹ ^ 2 := (algebraMap ℚ ℂ).injective hτ
    exact inv_inj.mp ((sq_eq_sq₀ (inv_nonneg.mpr (unitEntry_pos x').le)
      (inv_nonneg.mpr (unitEntry_pos x).le)).mp hsq)
  -- Step 3: multiply `τ(λ_x(y)) = λ_{x'}(y)` by the rational number `S_{x, 1} = S_{x', 1}`.
  have hrow (y : TauCeti.SimpleClasses (RepDouble G ω)) :
      τ ⟨sMatrixNorm ω x y, hK y⟩ = sMatrixNorm ω x' y := by
    have hK_mul : (⟨sMatrixNorm ω x y, hK y⟩ : K) = lamK y * algebraMap ℚ K (unitEntry x) :=
      Subtype.ext (by
        -- Multiplication in `K` is multiplication in `ℂ`.
        change sMatrixNorm ω x y = sMatrixNorm ω x y / sMatrixNorm ω x (unitClass G ω) *
          algebraMap ℚ ℂ (unitEntry x)
        rw [← hS1 x, div_mul_cancel₀ _ (hS1_ne x)])
    rw [hK_mul, map_mul, AlgHom.commutes, hx' y, ← hunit, ← hS1 x', div_mul_cancel₀ _ (hS1_ne x')]
  exact ⟨x', hrow, fun x'' hx'' ↦
    sMatrixNorm_row_injective hω fun y ↦ (hx'' y).symm.trans (hrow y)⟩

/-- **Lemma 3.3 for field endomorphisms of `ℂ`.** For every ring homomorphism `σ : ℂ → ℂ` and
every simple class `x` of `Rep(D^ω G)`, the list `σ(S_x)` is a row of the S-matrix: there is a
unique simple class `x'` with `σ(S_{x, y}) = S_{x', y}` for all `y`. -/
theorem galois_symmetry_sMatrix (hω : IsUnitaryThreeCocycle ω)
    (σ : ℂ →+* ℂ) (x : TauCeti.SimpleClasses (RepDouble G ω)) :
    ∃! x' : TauCeti.SimpleClasses (RepDouble G ω),
      ∀ y : TauCeti.SimpleClasses (RepDouble G ω),
        σ (sMatrixNorm ω x y) = sMatrixNorm ω x' y := by
  let τ : (⊤ : IntermediateField ℚ ℂ) →ₐ[ℚ] ℂ :=
    { toRingHom := σ.comp (⊤ : IntermediateField ℚ ℂ).val.toRingHom
      commutes' := fun q ↦ by
        -- On `ℚ` the map is `σ` applied to a rational number.
        change σ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
        exact map_ratCast σ q }
  exact galois_symmetry_sMatrix_intermediateField hω x ⊤ (fun _ ↦ trivial) τ

/-- **The Galois action on simple objects.** Every field automorphism `σ` of `ℂ` permutes the
simple classes of `Rep(D^ω G)`, by sending `x` to the class `σ(x)` whose row of the S-matrix is
`σ(S_x)` (Lemma 3.3). This is the permutation used in Section 3.2 to fill in rows of the S-matrix
from their Galois conjugates. -/
def galoisPerm (hω : IsUnitaryThreeCocycle ω) (σ : ℂ ≃+* ℂ) :
    Equiv.Perm (TauCeti.SimpleClasses (RepDouble G ω)) where
  toFun x := (galois_symmetry_sMatrix hω σ.toRingHom x).choose
  invFun x := (galois_symmetry_sMatrix hω σ.symm.toRingHom x).choose
  left_inv x := sMatrixNorm_row_injective hω fun y ↦
    (((galois_symmetry_sMatrix hω σ.symm.toRingHom _).choose_spec.left y).symm.trans
      (congrArg σ.symm ((galois_symmetry_sMatrix hω σ.toRingHom x).choose_spec.left y).symm)).trans
      (σ.symm_apply_apply _)
  right_inv x := sMatrixNorm_row_injective hω fun y ↦
    (((galois_symmetry_sMatrix hω σ.toRingHom _).choose_spec.left y).symm.trans
      (congrArg σ ((galois_symmetry_sMatrix hω σ.symm.toRingHom x).choose_spec.left y).symm)).trans
      (σ.apply_symm_apply _)

/-- The defining property of `galoisPerm`: `σ(S_{x, y}) = S_{σ(x), y}` for all simple classes
`x` and `y`. -/
theorem galoisPerm_spec (hω : IsUnitaryThreeCocycle ω) (σ : ℂ ≃+* ℂ)
    (x y : TauCeti.SimpleClasses (RepDouble G ω)) :
    σ (sMatrixNorm ω x y) = sMatrixNorm ω (galoisPerm hω σ x) y :=
  (galois_symmetry_sMatrix hω σ.toRingHom x).choose_spec.left y

/-- **Lemma 3.3 for `Z(Vec_G^{ω⁻¹})`.** For every ring homomorphism `σ : ℂ → ℂ` and every simple
class `x` of the Drinfeld center `Z(Vec_G^{ω⁻¹})`, the list `σ(S_x)` is a row of its S-matrix:
there is a unique simple class `x'` with `σ(S_{x, y}) = S_{x', y}` for all `y`. This is
`galois_symmetry_sMatrix` transported along the equivalence `Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` of
Theorem 2.4, which identifies the two S-matrices (Corollary 2.5). -/
theorem galois_symmetry_drinfeldSMatrixNorm (hω : IsUnitaryThreeCocycle ω)
    (σ : ℂ →+* ℂ)
    (x : TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :
    ∃! x' : TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)),
      ∀ y : TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)),
        σ (drinfeldSMatrixNorm ω x y) = drinfeldSMatrixNorm ω x' y := by
  let e := repDoubleSimpleClassesEquivDrinfeld ω
  have hre : ∀ u v, drinfeldSMatrixNorm ω u v = sMatrixNorm ω (e.symm u) (e.symm v) := by
    intro u v
    have h := congrFun (congrFun (drinfeldSMatrixNorm_reindex (G := G) (ω := ω))
      (e.symm u)) (e.symm v)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at h
    have hu : repDoubleSimpleClassesEquivDrinfeld ω (e.symm u) = u := e.apply_symm_apply u
    have hv : repDoubleSimpleClassesEquivDrinfeld ω (e.symm v) = v := e.apply_symm_apply v
    rw [hu, hv] at h
    exact h
  obtain ⟨x₀', hx₀', huniq⟩ := galois_symmetry_sMatrix hω σ (e.symm x)
  refine ⟨e x₀', fun y ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hre x y, hre (e x₀') y, Equiv.symm_apply_apply]
    exact hx₀' (e.symm y)
  · have hz' : ∀ y₀, σ (sMatrixNorm ω (e.symm x) y₀) = sMatrixNorm ω (e.symm z) y₀ := fun y₀ ↦ by
      have h := hz (e y₀)
      rw [hre x (e y₀), hre z (e y₀), Equiv.symm_apply_apply] at h
      exact h
    exact e.symm.injective ((huniq (e.symm z) hz').trans (e.symm_apply_apply x₀').symm)

end VerlindeAndGaloisSymmetry

end Papers.arxiv_1808_05060

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Module
public import Papers.arxiv_1811_01170.QuantumDuality
public import Papers.arxiv_1811_01170.WeakQuantumTopology

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Quantum Cones and the Quantum Cone Bipolar Theorem (Section 2.2)

Formalization of `*`-vector spaces, Hermitian/real/imaginary decompositions, dual `*`-pairs,
canonical dual involutions, quantum cones, quantum `*`-cones, separated quantum cones, generated
quantum cones, quantum polars, the quantum cone bipolar theorem (`\label{t1}`), weak adjoints,
and the adjoint polar lemma (`\label{lDualM}`) from Section 2.2 (`\label{subsecInv}`) of Anar
Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».hermitianSubspace`, `realPart`, `imaginaryPart`: Hermitian real
  subspace `V_h` and unique decomposition `x = realPart x + Complex.I • imaginaryPart x`.
* `Papers.«arxiv-1811.01170».IsDualStarPair`, `dualStarAddMonoid`, `dualStarModule`,
  `existsUnique_dualStar_of_isDualPair_continuous_star`: dual `*`-pairs and unique canonical
  involution on the dual when `star` on `V` is weakly continuous.
* `Papers.«arxiv-1811.01170».IsQuantumCone`, `IsQuantumStarCone`, `IsSeparatedQuantumCone`,
  `quantumConeHull`, `quantumPolar`: quantum cones, `*`-cones, separated cones, generated quantum
  cones, and quantum polars `C^{⊞}`.
* `Papers.«arxiv-1811.01170».t1_bipolar`, `t1`: quantum cone bipolar theorem (`\label{t1}`).
* `Papers.«arxiv-1811.01170».weakAdjoint`, `weakAdjoint_star`, `weakAdjoint_conjTranspose`,
  `lDualM`: weak adjoint `φ*`, `*`-linearity of `(φ*)^{(∞)}`, and polar duality (`\label{lDualM}`).

## Source correspondence

* `main.tex`, Section 2.2 (`\label{subsecInv}`, lines 393–586):
  `\label{t1}`, `\label{conj1}`, `\label{lDualM}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder Matrix MatrixOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Involution, Hermitian Subspaces, and Dual `*`-Pairs -/

section StarVectorSpaces

/-- The real subspace `V_h = {x ∈ V | star x = x}` of Hermitian elements of a `*`-vector
space `V`. -/
def hermitianSubspace (V : Type*) [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] : Submodule ℝ V where
  carrier := {x : V | star x = x}
  zero_mem' := star_zero V
  add_mem' {x y} hx hy := by
    change star (x + y) = x + y
    rw [star_add, hx, hy]
  smul_mem' r x hx := by
    change star (r • x) = r • x
    rw [star_smul, star_trivial, hx]

section RealImaginary

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

@[simp, grind =]
theorem mem_hermitianSubspace_iff {x : V} : x ∈ hermitianSubspace V ↔ star x = x :=
  Iff.rfl

/-- Real (Hermitian) part `Re(x) = (1 / 2) • (x + star x)` of an element `x` of a `*`-vector
space `V`. -/
def realPart : V →ₗ[ℝ] V where
  toFun x := (2 : ℝ)⁻¹ • (x + star x)
  map_add' x y := by
    simp only [star_add]
    rw [add_add_add_comm, smul_add]
  map_smul' r x := by
    change (2 : ℝ)⁻¹ • (r • x + star (r • x)) = r • ((2 : ℝ)⁻¹ • (x + star x))
    rw [star_smul, star_trivial, ← smul_add, smul_comm]

/-- Imaginary (Hermitian) part `Im(x) = (1 / 2) • ((-I) • (x - star x))` of an element `x` of a
`*`-vector space `V`, satisfying `x = realPart x + Complex.I • imaginaryPart x`. -/
def imaginaryPart : V →ₗ[ℝ] V where
  toFun x := (2 : ℝ)⁻¹ • ((-Complex.I) • (x - star x))
  map_add' x y := by
    simp only [star_add]
    rw [add_sub_add_comm, smul_add, smul_add]
  map_smul' r x := by
    change (2 : ℝ)⁻¹ • ((-Complex.I) • (r • x - star (r • x))) =
      r • ((2 : ℝ)⁻¹ • ((-Complex.I) • (x - star x)))
    rw [star_smul, star_trivial, ← smul_sub, ← Complex.coe_smul r (x - star x),
      smul_smul, mul_comm (-Complex.I) (r : ℂ), ← smul_smul, Complex.coe_smul, smul_comm]

@[grind =]
theorem realPart_apply (x : V) : realPart x = (2 : ℝ)⁻¹ • (x + star x) := rfl

@[grind =]
theorem imaginaryPart_apply (x : V) :
    imaginaryPart x = (2 : ℝ)⁻¹ • ((-Complex.I) • (x - star x)) := rfl

theorem realPart_mem_hermitianSubspace (x : V) : realPart x ∈ hermitianSubspace V := by
  rw [mem_hermitianSubspace_iff, realPart_apply, star_smul, star_trivial, star_add, star_star,
    add_comm]

theorem imaginaryPart_mem_hermitianSubspace (x : V) :
    imaginaryPart x ∈ hermitianSubspace V := by
  rw [mem_hermitianSubspace_iff, imaginaryPart_apply, star_smul, star_trivial, star_smul,
    Complex.star_def, map_neg, Complex.conj_I, neg_neg, star_sub, star_star,
    ← neg_sub x (star x), smul_neg, neg_smul]

theorem realPart_add_I_smul_imaginaryPart (x : V) :
    realPart x + Complex.I • imaginaryPart x = x := by
  rw [realPart_apply, imaginaryPart_apply, smul_comm Complex.I (2 : ℝ)⁻¹, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← smul_add, add_add_sub_cancel,
    ← two_smul ℝ x, smul_smul]
  norm_num

theorem eq_realPart_and_imaginaryPart {x a b : V} (ha : star a = a) (hb : star b = b)
    (hx : x = a + Complex.I • b) : a = realPart x ∧ b = imaginaryPart x := by
  have hstar : star x = a - Complex.I • b := by
    rw [hx, star_add, star_smul, ha, hb, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg]
  have hsum : x + star x = (2 : ℝ) • a := by
    rw [hstar, hx, two_smul]
    abel
  have hdiff : (-Complex.I) • (x - star x) = (2 : ℝ) • b := by
    rw [hstar, hx, add_sub_sub_cancel, ← two_smul ℂ (Complex.I • b), smul_smul, smul_smul]
    rw [show -Complex.I * (2 : ℂ) * Complex.I = ((2 : ℝ) : ℂ) by
      calc -Complex.I * (2 : ℂ) * Complex.I
          = -(2 : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(2 : ℂ) * (-1 : ℂ) := by rw [Complex.I_mul_I]
        _ = ((2 : ℝ) : ℂ) := by norm_num]
    exact Complex.coe_smul (2 : ℝ) b
  constructor
  · rw [realPart_apply, hsum, smul_smul]
    norm_num
  · rw [imaginaryPart_apply, hdiff, smul_smul]
    norm_num

@[simp]
theorem realPart_of_star_eq {x : V} (hx : star x = x) : realPart x = x :=
  (eq_realPart_and_imaginaryPart hx (star_zero V) (by simp)).1.symm

@[simp]
theorem imaginaryPart_of_star_eq {x : V} (hx : star x = x) : imaginaryPart x = 0 :=
  (eq_realPart_and_imaginaryPart hx (star_zero V) (by simp)).2.symm

@[simp]
theorem realPart_star (x : V) : realPart (star x) = realPart x := by
  simp [realPart_apply, add_comm]

@[simp]
theorem imaginaryPart_star (x : V) : imaginaryPart (star x) = -imaginaryPart x := by
  simp only [imaginaryPart_apply, star_star, ← neg_sub x (star x), smul_neg]

@[simp]
theorem realPart_I_smul (x : V) : realPart (Complex.I • x) = -imaginaryPart x := by
  have h : Complex.I • x = (-imaginaryPart x) + Complex.I • (realPart x) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul, add_comm]
  exact (eq_realPart_and_imaginaryPart
    (by rw [star_neg, mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace x)])
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace x)) h).1.symm

@[simp]
theorem imaginaryPart_I_smul (x : V) : imaginaryPart (Complex.I • x) = realPart x := by
  have h : Complex.I • x = (-imaginaryPart x) + Complex.I • (realPart x) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul, add_comm]
  exact (eq_realPart_and_imaginaryPart
    (by rw [star_neg, mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace x)])
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace x)) h).2.symm

end RealImaginary

section MatrixStarBimodule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

/-- Rectangular conjugate-transpose bimodule identity `(a y b)ᴴ = bᴴ yᴴ aᴴ`. -/
@[simp]
theorem conjTranspose_opBimodule {p m n q : ℕ} (a : Matrix (Fin p) (Fin m) ℂ)
    (y : Matrix (Fin m) (Fin n) V) (b : Matrix (Fin n) (Fin q) ℂ) :
    (Matrix.opBimodule a y b)ᴴ = Matrix.opBimodule bᴴ yᴴ aᴴ := by
  ext j i
  simp only [Matrix.conjTranspose_apply, Matrix.opBimodule_apply, star_sum, star_smul,
    Complex.star_def, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

theorem opBimodule_conjTranspose_isHermitian {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℂ)
    {x : Matrix (Fin m) (Fin m) V} (hx : xᴴ = x) :
    (Matrix.opBimodule aᴴ x a)ᴴ = Matrix.opBimodule aᴴ x a := by
  rw [conjTranspose_opBimodule, hx, Matrix.conjTranspose_conjTranspose]

end MatrixStarBimodule

/-- Dual `*`-pair predicate: `pair (star v) w = star (pair v (star w))` for all `v` and `w`. -/
def IsDualStarPair {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) : Prop :=
  ∀ (v : V) (w : W), pair (star v) w = star (pair v (star w))

private lemma eq_of_separatingRight {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hsep : pair.SeparatingRight) {w₁ w₂ : W}
    (h : ∀ v : V, pair v w₁ = pair v w₂) : w₁ = w₂ :=
  sub_eq_zero.mp (hsep (w₁ - w₂) fun v ↦ by rw [map_sub, h v, sub_self])

section DualStarPair

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
  {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}

theorem IsDualStarPair.flip (hp : IsDualStarPair pair) : IsDualStarPair pair.flip :=
  fun w v ↦ by
    rw [LinearMap.flip_apply, LinearMap.flip_apply]
    simpa only [star_star] using hp (star v) (star w)

theorem IsDualStarPair.pair_star_star (hp : IsDualStarPair pair) (v : V) (w : W) :
    pair (star v) (star w) = star (pair v w) := by
  rw [hp, star_star]

theorem IsDualStarPair.pair_star_right (hp : IsDualStarPair pair) (v : V) (w : W) :
    pair v (star w) = star (pair (star v) w) := by
  rw [hp, star_star]

theorem IsDualStarPair.matrixPairingProd_conjTranspose (hp : IsDualStarPair pair)
    {m p n q : ℕ} (x : Matrix (Fin m) (Fin p) V) (y : Matrix (Fin n) (Fin q) W) :
    matrixPairingProd pair x yᴴ = (matrixPairingProd pair xᴴ y)ᴴ := by
  ext ⟨i, t⟩ ⟨j, s⟩
  simp [matrixPairingProd_apply, Matrix.conjTranspose_apply, hp.pair_star_right]

theorem IsDualStarPair.matrixPairingProd_conjTranspose_conjTranspose (hp : IsDualStarPair pair)
    {m p n q : ℕ} (x : Matrix (Fin m) (Fin p) V) (y : Matrix (Fin n) (Fin q) W) :
    matrixPairingProd pair xᴴ yᴴ = (matrixPairingProd pair x y)ᴴ := by
  ext ⟨j, t⟩ ⟨i, s⟩
  simp [matrixPairingProd_apply, Matrix.conjTranspose_apply, hp.pair_star_star]

theorem IsDualStarPair.matrixPairingProd_isHermitian (hp : IsDualStarPair pair)
    {m n : ℕ} {x : Matrix (Fin m) (Fin m) V} {y : Matrix (Fin n) (Fin n) W}
    (hx : xᴴ = x) (hy : yᴴ = y) :
    (matrixPairingProd pair x y).IsHermitian := by
  change (matrixPairingProd pair x y)ᴴ = matrixPairingProd pair x y
  rw [← hp.matrixPairingProd_conjTranspose_conjTranspose, hx, hy]

theorem IsDualStarPair.scalarMatrixPairing_conjTranspose (hp : IsDualStarPair pair)
    {m n : ℕ} (x : Matrix (Fin m) (Fin n) V) (y : Matrix (Fin n) (Fin m) W) :
    scalarMatrixPairing pair m n x yᴴ = star (scalarMatrixPairing pair n m xᴴ y) := by
  simp only [scalarMatrixPairing_apply, Matrix.conjTranspose_apply, star_sum,
    hp.pair_star_right]
  exact Finset.sum_comm

theorem IsDualStarPair.scalarMatrixPairing_conjTranspose_conjTranspose (hp : IsDualStarPair pair)
    {m n : ℕ} (x : Matrix (Fin m) (Fin n) V) (y : Matrix (Fin m) (Fin n) W) :
    scalarMatrixPairing pair n m xᴴ yᴴ = star (scalarMatrixPairing pair m n x y) := by
  simp only [scalarMatrixPairing_apply, Matrix.conjTranspose_apply, star_sum,
    hp.pair_star_star]
  exact Finset.sum_comm

theorem IsDualStarPair.scalarMatrixPairing_star_eq (hp : IsDualStarPair pair)
    {n : ℕ} {x : Matrix (Fin n) (Fin n) V} {y : Matrix (Fin n) (Fin n) W}
    (hx : xᴴ = x) (hy : yᴴ = y) :
    star (scalarMatrixPairing pair n n x y) = scalarMatrixPairing pair n n x y := by
  calc star (scalarMatrixPairing pair n n x y)
      = scalarMatrixPairing pair n n xᴴ yᴴ :=
        (hp.scalarMatrixPairing_conjTranspose_conjTranspose x y).symm
    _ = scalarMatrixPairing pair n n x y := by rw [hx, hy]

theorem IsDualStarPair.continuous_star_weakBilin (hp : IsDualStarPair pair) :
    Continuous (Y := WeakBilin pair) (fun x : WeakBilin pair ↦ Star.star (R := V) x) := by
  refine WeakBilin.continuous_of_continuous_eval pair fun w ↦ ?_
  have heq : (fun x : WeakBilin pair ↦ pair (Star.star (R := V) x) w) =
      fun x : WeakBilin pair ↦ star (pair (x : V) (star w)) := by
    funext x; exact hp x w
  rw [heq]
  exact continuous_star.comp (WeakBilin.eval_continuous pair (star w))

theorem IsDualStarPair.continuous_conjTranspose_weakBilin (hp : IsDualStarPair pair)
    (m n : ℕ) :
    Continuous (Y := Matrix (Fin n) (Fin m) (WeakBilin pair))
      (fun x : Matrix (Fin m) (Fin n) (WeakBilin pair) ↦ Matrix.conjTranspose (α := V) x) := by
  let g : WeakBilin pair → WeakBilin pair := fun v ↦ Star.star (R := V) v
  have hg : Continuous g := hp.continuous_star_weakBilin
  change Continuous
    (fun (x : Matrix (Fin m) (Fin n) (WeakBilin pair)) (j : Fin n) (i : Fin m) ↦ g (x i j))
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  exact hg.comp ((continuous_apply j).comp (continuous_apply i))

end DualStarPair

section CanonicalDualInvolution

variable {V W' : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
  [AddCommGroup W'] [Module ℂ W']

/-- For any dual pair `(V, W')` with weakly continuous `star` on `V`, each `w : W'` admits a
dual conjugate `w' : W'` satisfying `pair v w' = star (pair (star v) w)`. -/
theorem exists_dualStar (pair : V →ₗ[ℂ] W' →ₗ[ℂ] ℂ)
    (hcont : Continuous (Y := WeakBilin pair) (fun v : WeakBilin pair ↦ Star.star (R := V) v))
    (w : W') :
    ∃ w' : W', ∀ v : V, pair v w' = star (pair (star v) w) := by
  let fL : WeakBilin pair →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ star (pair (star (v : V)) w)
      map_add' := fun v₁ v₂ ↦ by
        let u₁ : V := v₁
        let u₂ : V := v₂
        change star (pair (star (u₁ + u₂)) w) =
          star (pair (star u₁) w) + star (pair (star u₂) w)
        rw [star_add, map_add, LinearMap.add_apply, star_add]
      map_smul' := fun c v ↦ by
        let u : V := v
        change star (pair (star (c • u)) w) = c • star (pair (star u) w)
        rw [star_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, star_mul', star_star,
          smul_eq_mul, mul_comm] }
  let f : StrongDual ℂ (WeakBilin pair) :=
    { toLinearMap := fL
      cont := continuous_star.comp ((WeakBilin.eval_continuous pair w).comp hcont) }
  obtain ⟨w', hw'⟩ := LinearMap.dualEmbedding_surjective pair f
  refine ⟨w', fun v ↦ ?_⟩
  have hval := congrArg (fun g : StrongDual ℂ (WeakBilin pair) ↦ g (v : WeakBilin pair)) hw'
  exact hval

/-- Canonical involution on `W'` induced by a dual pair `(V, W')` with weakly continuous
`star` on `V`. -/
@[instance_reducible]
def dualStarAddMonoid (pair : V →ₗ[ℂ] W' →ₗ[ℂ] ℂ) (hpair : IsDualPair pair)
    (hcont : Continuous (Y := WeakBilin pair) (fun v : WeakBilin pair ↦ Star.star (R := V) v)) :
    StarAddMonoid W' where
  star w := (exists_dualStar pair hcont w).choose
  star_involutive w := by
    refine eq_of_separatingRight hpair.2 fun v ↦ ?_
    have h1 := (exists_dualStar pair hcont ((exists_dualStar pair hcont w).choose)).choose_spec v
    have h2 := (exists_dualStar pair hcont w).choose_spec (star v)
    rw [h1, h2, star_star, star_star]
  star_add w₁ w₂ := by
    refine eq_of_separatingRight hpair.2 fun v ↦ ?_
    have h12 := (exists_dualStar pair hcont (w₁ + w₂)).choose_spec v
    have h1 := (exists_dualStar pair hcont w₁).choose_spec v
    have h2 := (exists_dualStar pair hcont w₂).choose_spec v
    rw [map_add, h12, map_add, h1, h2, star_add]

theorem dualStarModule (pair : V →ₗ[ℂ] W' →ₗ[ℂ] ℂ) (hpair : IsDualPair pair)
    (hcont : Continuous (Y := WeakBilin pair) (fun v : WeakBilin pair ↦ Star.star (R := V) v)) :
    let _ : StarAddMonoid W' := dualStarAddMonoid pair hpair hcont
    StarModule ℂ W' := by
  intro _
  refine ⟨fun c w ↦ eq_of_separatingRight hpair.2 fun v ↦ ?_⟩
  have h1 := (exists_dualStar pair hcont (c • w)).choose_spec v
  have h2 := (exists_dualStar pair hcont w).choose_spec v
  change pair v ((exists_dualStar pair hcont (c • w)).choose) =
    pair v (star c • (exists_dualStar pair hcont w).choose)
  rw [h1, map_smul, smul_eq_mul, map_smul, smul_eq_mul, h2, star_mul', mul_comm]

theorem dualStar_isDualStarPair (pair : V →ₗ[ℂ] W' →ₗ[ℂ] ℂ) (hpair : IsDualPair pair)
    (hcont : Continuous (Y := WeakBilin pair) (fun v : WeakBilin pair ↦ Star.star (R := V) v)) :
    let _ : StarAddMonoid W' := dualStarAddMonoid pair hpair hcont
    let _ : StarModule ℂ W' := dualStarModule pair hpair hcont
    IsDualStarPair pair := by
  intro _ _ v w
  have hw := (exists_dualStar pair hcont w).choose_spec v
  change pair (star v) w = star (pair v (exists_dualStar pair hcont w).choose)
  rw [hw, star_star]

theorem existsUnique_dualStar_of_isDualPair_continuous_star (pair : V →ₗ[ℂ] W' →ₗ[ℂ] ℂ)
    (hpair : IsDualPair pair)
    (hcont : Continuous (Y := WeakBilin pair) (fun v : WeakBilin pair ↦ Star.star (R := V) v)) :
    ∃ (inst : StarAddMonoid W'),
      (let _ := inst; ∃ (_ : StarModule ℂ W'), IsDualStarPair pair) ∧
      ∀ (inst' : StarAddMonoid W'),
        (let _ := inst'; ∀ (_ : StarModule ℂ W'), IsDualStarPair pair →
          ∀ w : W', @Star.star W' inst'.toStar w = @Star.star W' inst.toStar w) := by
  let inst := dualStarAddMonoid pair hpair hcont
  let instM := dualStarModule pair hpair hcont
  refine ⟨inst, ⟨instM, dualStar_isDualStarPair pair hpair hcont⟩, fun inst' instM' hp' w ↦ ?_⟩
  let _ := inst'
  let _ := instM'
  refine eq_of_separatingRight hpair.2 fun v ↦ ?_
  have h1 : pair v (@Star.star W' inst'.toStar w) = star (pair (star v) w) := by
    have := congrArg star (hp' v w)
    simpa only [star_star] using this.symm
  have h2 : pair v (@Star.star W' inst.toStar w) = star (pair (star v) w) :=
    (exists_dualStar pair hcont w).choose_spec v
  rw [h1, h2]

end CanonicalDualInvolution

end StarVectorSpaces

/-! ### 2. Quantum Cones, Quantum Polars, Bipolar Theorem, and Adjoint Polar Lemma -/

section QuantumCones

section BasicCones

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]

/-- A quantum cone `C` on a `*`-vector space `V` is a Hermitian quantum set closed under
levelwise addition and two-sided congruences `aᴴ · x · a` for all scalar matrices `a`. -/
def IsQuantumCone (C : QuantumSet V) : Prop :=
  (C ⊆q QuantumSet.hermitian V) ∧
  (∀ {n : ℕ} {x y : Matrix (Fin n) (Fin n) V}, x ∈ C n → y ∈ C n → x + y ∈ C n) ∧
  (∀ {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℂ) {x : Matrix (Fin m) (Fin m) V},
    x ∈ C m → Matrix.opBimodule aᴴ x a ∈ C n)

theorem isQuantumCone_def (C : QuantumSet V) :
    IsQuantumCone C ↔
      (C ⊆q QuantumSet.hermitian V) ∧
      (∀ {n : ℕ} {x y : Matrix (Fin n) (Fin n) V}, x ∈ C n → y ∈ C n → x + y ∈ C n) ∧
      (∀ {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℂ) {x : Matrix (Fin m) (Fin m) V},
        x ∈ C m → Matrix.opBimodule aᴴ x a ∈ C n) :=
  Iff.rfl

namespace IsQuantumCone

theorem hermitian {C : QuantumSet V} (hC : IsQuantumCone C) {n : ℕ}
    {x : Matrix (Fin n) (Fin n) V} (hx : x ∈ C n) : xᴴ = x :=
  hC.1 n hx

theorem add_mem {C : QuantumSet V} (hC : IsQuantumCone C) {n : ℕ}
    {x y : Matrix (Fin n) (Fin n) V} (hx : x ∈ C n) (hy : y ∈ C n) : x + y ∈ C n :=
  hC.2.1 hx hy

theorem opBimodule_mem {C : QuantumSet V} (hC : IsQuantumCone C) {m n : ℕ}
    (a : Matrix (Fin m) (Fin n) ℂ) {x : Matrix (Fin m) (Fin m) V} (hx : x ∈ C m) :
    Matrix.opBimodule aᴴ x a ∈ C n :=
  hC.2.2 a hx

theorem zero_mem {C : QuantumSet V} (hC : IsQuantumCone C) (hne : ∃ m, (C m).Nonempty)
    (n : ℕ) : (0 : Matrix (Fin n) (Fin n) V) ∈ C n := by
  obtain ⟨m, x, hx⟩ := hne
  simpa using hC.opBimodule_mem (0 : Matrix (Fin m) (Fin n) ℂ) hx

theorem smul_mem {C : QuantumSet V} (hC : IsQuantumCone C) {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : Matrix (Fin n) (Fin n) V} (hx : x ∈ C n) : r • x ∈ C n := by
  let a : Matrix (Fin n) (Fin n) ℂ := (Real.sqrt r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have ha : aᴴ = (Real.sqrt r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [a]
  have heq : Matrix.opBimodule aᴴ x a = r • x := by
    rw [ha, Matrix.opBimodule_smul_left, Matrix.opBimodule_smul_right,
      Matrix.opBimodule_one_one, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr,
      Complex.coe_smul]
  rw [← heq]
  exact hC.opBimodule_mem a hx

theorem convex {C : QuantumSet V} (hC : IsQuantumCone C) (n : ℕ) : Convex ℝ (C n) := by
  intro x hx y hy a b ha hb _
  exact hC.add_mem (hC.smul_mem ha hx) (hC.smul_mem hb hy)

theorem sum_mem {C : QuantumSet V} (hC : IsQuantumCone C) (hne : ∃ m, (C m).Nonempty)
    {ι : Type*} {n : ℕ} (s : Finset ι) {f : ι → Matrix (Fin n) (Fin n) V}
    (hf : ∀ i ∈ s, f i ∈ C n) : (∑ i ∈ s, f i) ∈ C n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.zero_mem hne n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hC.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isMatrixAdditive {C : QuantumSet V} (hC : IsQuantumCone C) : C.IsMatrixAdditive := by
  intro m n x y hx hy
  let a₁ : Matrix (Fin m) (Fin (m + n)) ℂ :=
    Matrix.of fun i j ↦ if Fin.castAdd n i = j then 1 else 0
  let a₂ : Matrix (Fin n) (Fin (m + n)) ℂ :=
    Matrix.of fun i j ↦ if Fin.natAdd m i = j then 1 else 0
  have h1 : Matrix.opBimodule a₁ᴴ x a₁ = Matrix.finBlockDiag x (0 : Matrix (Fin n) (Fin n) V) := by
    ext i j
    refine Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₁,
        Matrix.finBlockDiag_castAdd_castAdd]
      rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Fin.castAdd_inj, hk]) (by simp),
        Finset.sum_eq_single j₁ (fun l _ hl ↦ by simp [Fin.castAdd_inj, hl]) (by simp)]
      simp
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₁,
        Matrix.finBlockDiag_castAdd_natAdd]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.castAdd n l ≠ Fin.natAdd m j₂ := by simp [Fin.ext_iff]; omega
      simp [hne]
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₁,
        Matrix.finBlockDiag_natAdd_castAdd]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.castAdd n k ≠ Fin.natAdd m i₂ := by simp [Fin.ext_iff]; omega
      simp [hne]
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₁,
        Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.castAdd n k ≠ Fin.natAdd m i₂ := by simp [Fin.ext_iff]; omega
      simp [hne]
  have h2 : Matrix.opBimodule a₂ᴴ y a₂ = Matrix.finBlockDiag (0 : Matrix (Fin m) (Fin m) V) y := by
    ext i j
    refine Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₂,
        Matrix.finBlockDiag_castAdd_castAdd, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.natAdd m k ≠ Fin.castAdd n i₁ := by simp [Fin.ext_iff]; omega
      simp [hne]
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₂,
        Matrix.finBlockDiag_castAdd_natAdd]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.natAdd m k ≠ Fin.castAdd n i₁ := by simp [Fin.ext_iff]; omega
      simp [hne]
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₂,
        Matrix.finBlockDiag_natAdd_castAdd]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.natAdd m l ≠ Fin.castAdd n j₁ := by simp [Fin.ext_iff]; omega
      simp [hne]
    · simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply, a₂,
        Matrix.finBlockDiag_natAdd_natAdd]
      rw [Finset.sum_eq_single i₂ (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Fin.natAdd_inj, hk]) (by simp),
        Finset.sum_eq_single j₂ (fun l _ hl ↦ by simp [Fin.natAdd_inj, hl]) (by simp)]
      simp
  have hsum : Matrix.finBlockDiag x y =
      Matrix.finBlockDiag x (0 : Matrix (Fin n) (Fin n) V) +
        Matrix.finBlockDiag (0 : Matrix (Fin m) (Fin m) V) y := by
    rw [← Matrix.finBlockDiag_add, add_zero, zero_add]
  rw [hsum, ← h1, ← h2]
  exact hC.add_mem (hC.opBimodule_mem a₁ hx) (hC.opBimodule_mem a₂ hy)

end IsQuantumCone

theorem isQuantumCone_iInter {ι : Type*} [Nonempty ι] (f : ι → QuantumSet V)
    (hf : ∀ i, IsQuantumCone (f i)) : IsQuantumCone (QuantumSet.iInter f) := by
  refine ⟨fun n x hx ↦ ?_, fun hx hy ↦ ?_, fun a x hx ↦ ?_⟩
  · exact (hf (Classical.arbitrary ι)).hermitian (Set.mem_iInter.mp hx _)
  · exact Set.mem_iInter.mpr fun i ↦ (hf i).add_mem (Set.mem_iInter.mp hx i)
      (Set.mem_iInter.mp hy i)
  · exact Set.mem_iInter.mpr fun i ↦ (hf i).opBimodule_mem a (Set.mem_iInter.mp hx i)

/-- A quantum cone `C` is a quantum `*`-cone if `M(V)_h = C - C` at every matrix level. -/
def IsQuantumStarCone (C : QuantumSet V) : Prop :=
  IsQuantumCone C ∧ QuantumSet.hermitian V = C -q C

theorem isQuantumStarCone_iff {C : QuantumSet V} :
    IsQuantumStarCone C ↔
      IsQuantumCone C ∧ ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), xᴴ = x →
        ∃ a ∈ C n, ∃ b ∈ C n, x = a - b := by
  constructor
  · rintro ⟨hC, heq⟩
    refine ⟨hC, fun n x hx ↦ ?_⟩
    have hx' : x ∈ (C -q C) n := by
      rw [← heq]
      exact hx
    obtain ⟨a, ha, y, hy, rfl⟩ := hx'
    refine ⟨a, ha, -y, hy, ?_⟩
    simp [sub_eq_add_neg]
  · rintro ⟨hC, hdiff⟩
    refine ⟨hC, QuantumSet.ext fun n ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := hdiff n x hx
      exact ⟨a, ha, -b, by change -(-b) ∈ C n; simpa using hb, sub_eq_add_neg a b⟩
    · obtain ⟨a, ha, y, hy, rfl⟩ := hx
      change (a + y)ᴴ = a + y
      have hy' : (-y)ᴴ = -y := hC.hermitian hy
      rw [Matrix.conjTranspose_add, hC.hermitian ha, show yᴴ = y by
        simpa using congrArg Neg.neg hy']

/-- A quantum cone `C` is separated if `C ∩ (-C) = {0}` at every matrix level. -/
def IsSeparatedQuantumCone (C : QuantumSet V) : Prop :=
  IsQuantumCone C ∧ C ∩q (-q C) = QuantumSet.zero

theorem isSeparatedQuantumCone_iff {C : QuantumSet V} :
    IsSeparatedQuantumCone C ↔
      IsQuantumCone C ∧
      (∀ n : ℕ, (0 : Matrix (Fin n) (Fin n) V) ∈ C n) ∧
      (∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), x ∈ C n → -x ∈ C n → x = 0) := by
  constructor
  · rintro ⟨hC, heq⟩
    refine ⟨hC, fun n ↦ ?_, fun n x hx hnx ↦ ?_⟩
    · have h0 : (0 : Matrix (Fin n) (Fin n) V) ∈ (C ∩q (-q C)) n := by
        rw [heq]; rfl
      exact h0.1
    · have hx' : x ∈ (C ∩q (-q C)) n := ⟨hx, hnx⟩
      rw [heq] at hx'
      exact hx'
  · rintro ⟨hC, h0, hsep⟩
    refine ⟨hC, QuantumSet.ext fun n ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · exact hsep n x hx.1 hx.2
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨h0 n, by change -(0 : Matrix (Fin n) (Fin n) V) ∈ C n; simpa using h0 n⟩

/-- The quantum cone `U^c` generated by a quantum set `U`, defined as the intersection of all
quantum cones containing `U`. -/
def quantumConeHull (U : QuantumSet V) : QuantumSet V :=
  QuantumSet.iInter fun (C : {C : QuantumSet V // IsQuantumCone C ∧ U ⊆q C}) ↦ C.1

theorem subset_quantumConeHull (U : QuantumSet V) : U ⊆q quantumConeHull U :=
  fun _ _ hx ↦ Set.mem_iInter.mpr fun C ↦ C.2.2 _ hx

theorem quantumConeHull_min {U C : QuantumSet V} (hsub : U ⊆q C) (hC : IsQuantumCone C) :
    quantumConeHull U ⊆q C :=
  fun _ _ hx ↦ Set.mem_iInter.mp hx ⟨C, hC, hsub⟩

end BasicCones

theorem isQuantumCone_hermitian (V : Type*) [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] : IsQuantumCone (QuantumSet.hermitian V) := by
  refine ⟨QuantumSet.subset_refl _, ?_, ?_⟩
  · intro n x y hx hy
    change (x + y)ᴴ = x + y
    rw [Matrix.conjTranspose_add, hx, hy]
  · intro m n a x hx
    exact opBimodule_conjTranspose_isHermitian a hx

section ConeHullStar

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

theorem isQuantumCone_quantumConeHull {U : QuantumSet V} (hU : U ⊆q QuantumSet.hermitian V) :
    IsQuantumCone (quantumConeHull U) := by
  have : Nonempty {C : QuantumSet V // IsQuantumCone C ∧ U ⊆q C} :=
    ⟨⟨QuantumSet.hermitian V, isQuantumCone_hermitian V, hU⟩⟩
  exact isQuantumCone_iInter _ fun C ↦ C.2.1

theorem mem_quantumConeHull_iff {U : QuantumSet V} (hU : U ⊆q QuantumSet.hermitian V) {n : ℕ}
    {z : Matrix (Fin n) (Fin n) V} :
    z ∈ quantumConeHull U n ↔
      ∃ (k : ℕ) (m : Fin (k + 1) → ℕ) (x : ∀ i, Matrix (Fin (m i)) (Fin (m i)) V)
        (a : ∀ i, Matrix (Fin (m i)) (Fin n) ℂ),
        (∀ i, x i ∈ U (m i)) ∧ z = ∑ i, Matrix.opBimodule (a i)ᴴ (x i) (a i) := by
  let S : QuantumSet V := fun p ↦ {w | ∃ (k : ℕ) (m : Fin (k + 1) → ℕ)
      (x : ∀ i, Matrix (Fin (m i)) (Fin (m i)) V) (a : ∀ i, Matrix (Fin (m i)) (Fin p) ℂ),
      (∀ i, x i ∈ U (m i)) ∧ w = ∑ i, Matrix.opBimodule (a i)ᴴ (x i) (a i)}
  have hSU : U ⊆q S := fun p w hw ↦
    ⟨0, fun _ ↦ p, fun _ ↦ w, fun _ ↦ 1, fun _ ↦ hw, by simp⟩
  have hS : IsQuantumCone S := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p w ⟨k, m, x, a, hx, rfl⟩
      change (∑ i, Matrix.opBimodule (a i)ᴴ (x i) (a i))ᴴ =
        ∑ i, Matrix.opBimodule (a i)ᴴ (x i) (a i)
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact opBimodule_conjTranspose_isHermitian (a i) (hU (m i) (hx i))
    · rintro p w₁ w₂ ⟨k₁, m₁, x₁, a₁, hx₁, rfl⟩ ⟨k₂, m₂, x₂, a₂, hx₂, rfl⟩
      let e : Fin (k₁ + k₂ + 1 + 1) ≃ Fin (k₁ + 1) ⊕ Fin (k₂ + 1) :=
        (Fin.castOrderIso (by omega : k₁ + k₂ + 1 + 1 = (k₁ + 1) + (k₂ + 1))).toEquiv.trans
          finSumFinEquiv.symm
      let mSum : Fin (k₁ + 1) ⊕ Fin (k₂ + 1) → ℕ := Sum.elim m₁ m₂
      let xSum : ∀ s, Matrix (Fin (mSum s)) (Fin (mSum s)) V := fun s ↦
        match s with
        | Sum.inl i₁ => x₁ i₁
        | Sum.inr i₂ => x₂ i₂
      let aSum : ∀ s, Matrix (Fin (mSum s)) (Fin p) ℂ := fun s ↦
        match s with
        | Sum.inl i₁ => a₁ i₁
        | Sum.inr i₂ => a₂ i₂
      have hxSum : ∀ s, xSum s ∈ U (mSum s) := fun s ↦
        match s with
        | Sum.inl i₁ => hx₁ i₁
        | Sum.inr i₂ => hx₂ i₂
      refine ⟨k₁ + k₂ + 1, fun i ↦ mSum (e i), fun i ↦ xSum (e i), fun i ↦ aSum (e i),
        fun i ↦ hxSum (e i), ?_⟩
      symm
      rw [Fintype.sum_equiv e _
        (fun s ↦ Matrix.opBimodule (aSum s)ᴴ (xSum s) (aSum s)) (fun _ ↦ rfl),
        Fintype.sum_sum_type]
      rfl
    · rintro p q b w ⟨k, m, x, a, hx, rfl⟩
      refine ⟨k, m, x, fun i ↦ a i * b, hx, ?_⟩
      have hop_sum : ∀ s : Finset (Fin (k + 1)),
          Matrix.opBimodule bᴴ (∑ i ∈ s, Matrix.opBimodule (a i)ᴴ (x i) (a i)) b =
            ∑ i ∈ s, Matrix.opBimodule (a i * b)ᴴ (x i) (a i * b) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Matrix.opBimodule_add_mid, ih, Finset.sum_insert hi,
            Matrix.opBimodule_opBimodule, Matrix.conjTranspose_mul]
      exact hop_sum Finset.univ
  have heq : quantumConeHull U = S :=
    QuantumSet.subset_antisymm (quantumConeHull_min hSU hS) <| by
      rintro p w ⟨k, m, x, a, hx, rfl⟩
      have hC := isQuantumCone_quantumConeHull hU
      exact hC.sum_mem ⟨m 0, x 0, subset_quantumConeHull U (m 0) (hx 0)⟩ Finset.univ
        fun i _ ↦ hC.opBimodule_mem (a i) (subset_quantumConeHull U (m i) (hx i))
  exact Set.ext_iff.mp (congrArg (fun Q : QuantumSet V ↦ Q n) heq) z

end ConeHullStar

section QuantumPolars

section BasicPolars

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]

/-- The quantum polar `C^{⊞}` of a quantum set `C` on `V` with respect to `pair`, defined levelwise
as `{y ∈ M_n(W)_h | ∀ m, ∀ x ∈ C m, (matrixPairingProd pair x y).PosSemidef}`. -/
def quantumPolar (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (C : QuantumSet V) : QuantumSet W :=
  fun n ↦ {y : Matrix (Fin n) (Fin n) W |
    yᴴ = y ∧ ∀ (m : ℕ), ∀ x ∈ C m, (matrixPairingProd pair x y).PosSemidef}

@[simp, grind =]
theorem mem_quantumPolar_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (C : QuantumSet V) {n : ℕ}
    (y : Matrix (Fin n) (Fin n) W) :
    y ∈ quantumPolar pair C n ↔
      yᴴ = y ∧ ∀ (m : ℕ), ∀ x ∈ C m, (matrixPairingProd pair x y).PosSemidef :=
  Iff.rfl

theorem mem_quantumPolar_iff_nonneg (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (C : QuantumSet V) {n : ℕ}
    (y : Matrix (Fin n) (Fin n) W) :
    y ∈ quantumPolar pair C n ↔
      yᴴ = y ∧ ∀ (m : ℕ), ∀ x ∈ C m, 0 ≤ matrixPairingProd pair x y := by
  simp [Matrix.nonneg_iff_posSemidef]

theorem quantumPolar_antitone (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {C D : QuantumSet V} (h : C ⊆q D) :
    quantumPolar pair D ⊆q quantumPolar pair C :=
  fun _ _ ⟨hy, hpos⟩ ↦ ⟨hy, fun m x hx ↦ hpos m x (h m hx)⟩

theorem quantumPolar_closure (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (C : QuantumSet V) :
    let _ : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
    quantumPolar pair C.closure = quantumPolar pair C := by
  let tV : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
  let _ : TopologicalSpace V := tV
  refine QuantumSet.subset_antisymm
    (quantumPolar_antitone pair fun n _ hx ↦ subset_closure hx) ?_
  intro n y hy
  refine ⟨hy.1, fun m x hx ↦ ?_⟩
  let eₘ : Matrix (Fin m) (Fin m) V ≃ₜ Matrix (Fin m) (Fin m) (WeakBilin pair) :=
    { toFun := fun u ↦ u
      invFun := fun u ↦ u
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have hcont_entry : ∀ i j : Fin m, Continuous (fun u : Matrix (Fin m) (Fin m) V ↦
      (eₘ u i j : WeakBilin pair)) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp eₘ.continuous)
  have hcont : Continuous (fun u : Matrix (Fin m) (Fin m) V ↦ matrixPairingProd pair u y) := by
    refine continuous_pi fun ⟨i, s⟩ ↦ continuous_pi fun ⟨j, t⟩ ↦ ?_
    exact (WeakBilin.eval_continuous pair (y s t)).comp (hcont_entry i j)
  exact closure_minimal (fun u hu ↦ hy.2 m u hu)
    (isClosed_setOfPred_posSemidef.preimage hcont) hx

end BasicPolars

section PolarProperties

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]

theorem subset_quantumBipolar (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {C : QuantumSet V}
    (hC : C ⊆q QuantumSet.hermitian V) :
    C ⊆q quantumPolar pair.flip (quantumPolar pair C) := by
  intro m x hx
  refine ⟨hC m hx, fun n y hy ↦ ?_⟩
  let e : Fin m × Fin n ≃ Fin n × Fin m := Equiv.prodComm (Fin m) (Fin n)
  have hre : matrixPairingProd pair.flip y x =
      (matrixPairingProd pair x y).submatrix e.symm e.symm := by
    ext ⟨s, i⟩ ⟨t, j⟩
    simp [matrixPairingProd_apply, LinearMap.flip_apply, e]
  rw [hre, Matrix.posSemidef_submatrix_equiv]
  exact hy.2 m x hx

end PolarProperties

section PolarStar

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W] [StarModule ℂ W]

omit [StarAddMonoid V] [StarModule ℂ V] in
theorem isQuantumCone_quantumPolar (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (C : QuantumSet V) :
    IsQuantumCone (quantumPolar pair C) := by
  refine ⟨fun n y hy ↦ hy.1, ?_, ?_⟩
  · intro n y₁ y₂ hy₁ hy₂
    refine ⟨by rw [Matrix.conjTranspose_add, hy₁.1, hy₂.1],
      fun m x hx ↦ ?_⟩
    have hadd : matrixPairingProd pair x (y₁ + y₂) =
        matrixPairingProd pair x y₁ + matrixPairingProd pair x y₂ := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [hadd]
    exact (hy₁.2 m x hx).add (hy₂.2 m x hx)
  · intro m n a y hy
    refine ⟨opBimodule_conjTranspose_isHermitian a hy.1, fun k x hx ↦ ?_⟩
    rw [matrixPairingProd_opBimodule_right]
    let K : Matrix (Fin k × Fin m) (Fin k × Fin n) ℂ :=
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) a
    have hK : Kᴴ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) aᴴ := by
      ext ⟨i, s⟩ ⟨j, t⟩
      by_cases hij : i = j
      · subst hij; simp [K]
      · simp [K, hij, Ne.symm hij]
    rw [← hK]
    exact (hy.2 k x hx).conjTranspose_mul_mul_same K

omit [StarModule ℂ V] [StarModule ℂ W] in
theorem isClosed_quantumPolar (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hp : IsDualStarPair pair)
    (hsep : pair.SeparatingRight) (C : QuantumSet V) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair.flip))
      (quantumPolar pair C n) := by
  have ht2 : T2Space (WeakBilin pair.flip) :=
    T2Space.of_injective_continuous
      (fun w₁ w₂ h ↦ eq_of_separatingRight hsep fun v ↦ congrFun h v)
      (WeakBilin.coeFn_continuous pair.flip)
  let f : Matrix (Fin n) (Fin n) (WeakBilin pair.flip) →
      Matrix (Fin n) (Fin n) (WeakBilin pair.flip) :=
    fun y ↦ Matrix.conjTranspose (α := W) y
  have hclosed_herm : _root_.IsClosed
      {y : Matrix (Fin n) (Fin n) (WeakBilin pair.flip) | f y = y} :=
    isClosed_eq (hp.flip.continuous_conjTranspose_weakBilin n n) continuous_id
  have hclosed_psd : ∀ (m : ℕ) (x : Matrix (Fin m) (Fin m) V),
      _root_.IsClosed {y : Matrix (Fin n) (Fin n) (WeakBilin pair.flip) |
        (matrixPairingProd pair x y).PosSemidef} := fun m x ↦ by
    have hcont : Continuous (fun y : Matrix (Fin n) (Fin n) (WeakBilin pair.flip) ↦
        matrixPairingProd pair x y) := by
      refine continuous_pi fun ⟨i, s⟩ ↦ continuous_pi fun ⟨j, t⟩ ↦ ?_
      exact (WeakBilin.eval_continuous pair.flip (x i j)).comp
        ((continuous_apply t).comp (continuous_apply s))
    exact isClosed_setOfPred_posSemidef.preimage hcont
  let S : Set (Matrix (Fin n) (Fin n) (WeakBilin pair.flip)) := quantumPolar pair C n
  have heq : S =
      {y : Matrix (Fin n) (Fin n) (WeakBilin pair.flip) | f y = y} ∩
        ⋂ (m : ℕ), ⋂ (x : Matrix (Fin m) (Fin m) V) (_ : x ∈ C m),
          {y : Matrix (Fin n) (Fin n) (WeakBilin pair.flip) |
            (matrixPairingProd pair x y).PosSemidef} := by
    ext y
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  change _root_.IsClosed S
  rw [heq]
  exact hclosed_herm.inter (isClosed_iInter fun m ↦ isClosed_biInter fun x _ ↦ hclosed_psd m x)

omit [StarModule ℂ W] in
theorem quantumPolar_of_isQuantumStarCone {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hp : IsDualStarPair pair) (hsep : pair.SeparatingRight)
    {C : QuantumSet V} (hC : IsQuantumStarCone C) (n : ℕ) :
    quantumPolar pair C n = {y : Matrix (Fin n) (Fin n) W |
      ∀ (m : ℕ), ∀ x ∈ C m, (matrixPairingProd pair x y).PosSemidef} := by
  ext y
  refine ⟨fun hy ↦ hy.2, fun hpos ↦ ⟨?_, hpos⟩⟩
  ext s t
  rw [Matrix.conjTranspose_apply]
  refine eq_of_separatingRight hsep fun v ↦ ?_
  have hv : ∀ u ∈ hermitianSubspace V, pair u (star (y t s)) = pair u (y s t) := fun u hu ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := (isQuantumStarCone_iff.mp hC).2 1 (Matrix.of fun _ _ ↦ u)
      (by ext i j; fin_cases i; fin_cases j; simpa using hu)
    have hpair_eq : ∀ z ∈ C 1, pair (z 0 0) (star (y t s)) = pair (z 0 0) (y s t) := by
      intro z hz
      have hherm := (hpos 1 z hz).isHermitian
      have h1 : pair (z 0 0) (y s t) = star (pair (z 0 0) (y t s)) := by
        have happ := congrArg (fun M : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ ↦
          M (0, s) (0, t)) hherm.eq
        simpa [matrixPairingProd_apply, Matrix.conjTranspose_apply] using happ.symm
      have hzs : star (z 0 0) = z 0 0 := by
        simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) (hC.1.hermitian hz)
      rw [hp.pair_star_right, hzs, ← h1]
    have ha0 := hpair_eq a ha
    have hb0 := hpair_eq b hb
    have hu_eq : u = a 0 0 - b 0 0 := by simpa using congrArg (fun M ↦ M 0 0) hab
    rw [hu_eq, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, ha0, hb0]
  have hr := hv (realPart v) (realPart_mem_hermitianSubspace v)
  have hi := hv (imaginaryPart v) (imaginaryPart_mem_hermitianSubspace v)
  conv_lhs =>
    rw [← realPart_add_I_smul_imaginaryPart v, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, hr, hi]
  conv_rhs =>
    rw [← realPart_add_I_smul_imaginaryPart v, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply]

theorem isSeparatedQuantumCone_quantumPolar {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hsep : pair.SeparatingRight) {C : QuantumSet V} (hC : IsQuantumStarCone C) :
    IsSeparatedQuantumCone (quantumPolar pair C) := by
  rw [isSeparatedQuantumCone_iff]
  refine ⟨isQuantumCone_quantumPolar pair C, fun n ↦ ⟨Matrix.conjTranspose_zero, fun m x _ ↦ ?_⟩,
    fun n y hy hny ↦ ?_⟩
  · have h0 : matrixPairingProd pair x (0 : Matrix (Fin n) (Fin n) W) = 0 := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [h0]
    exact Matrix.PosSemidef.zero
  · ext s t
    refine hsep _ fun v ↦ ?_
    have hv : ∀ u ∈ hermitianSubspace V, pair u (y s t) = 0 := fun u hu ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := (isQuantumStarCone_iff.mp hC).2 1 (Matrix.of fun _ _ ↦ u)
        (by ext i j; fin_cases i; fin_cases j; simpa using hu)
      have hz0 : ∀ z ∈ C 1, pair (z 0 0) (y s t) = 0 := fun z hz ↦ by
        have hp1 : 0 ≤ matrixPairingProd pair z y := (hy.2 1 z hz).nonneg
        have hp2 : matrixPairingProd pair z y ≤ 0 := by
          have hneg := (hny.2 1 z hz).nonneg
          have hmat : matrixPairingProd pair z (-y) = -matrixPairingProd pair z y := by
            ext ⟨i, a⟩ ⟨j, b⟩; simp
          rw [hmat] at hneg
          simpa [Matrix.le_iff] using hneg
        have hzero : matrixPairingProd pair z y = 0 := le_antisymm hp2 hp1
        simpa [matrixPairingProd_apply] using
          congrArg (fun M : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ ↦ M (0, s) (0, t)) hzero
      have hu_eq : u = a 0 0 - b 0 0 := by simpa using congrArg (fun M ↦ M 0 0) hab
      rw [hu_eq, map_sub, LinearMap.sub_apply, hz0 a ha, hz0 b hb, sub_zero]
    rw [← realPart_add_I_smul_imaginaryPart v, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hv _ (realPart_mem_hermitianSubspace v),
      hv _ (imaginaryPart_mem_hermitianSubspace v), mul_zero, add_zero]

omit [StarModule ℂ V] [StarModule ℂ W] in
theorem mem_quantumPolar_iff_scalarMatrixPairing {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hp : IsDualStarPair pair) {C : QuantumSet V} (hC : IsQuantumCone C) {n : ℕ}
    {y : Matrix (Fin n) (Fin n) W} (hy : yᴴ = y) :
    y ∈ quantumPolar pair C n ↔ ∀ x ∈ C n, 0 ≤ scalarMatrixPairing pair n n x y := by
  constructor
  · intro hyC x hx
    have hpsd := (matrixPairingProd_nonneg_iff pair x y).mp (hyC.2 n x hx).nonneg
    simpa using hpsd.2 (1 : Matrix (Fin n) (Fin n) ℂ)
  · intro hscal
    refine ⟨hy, fun m x hx ↦ Matrix.LE.le.posSemidef ?_⟩
    rw [matrixPairingProd_nonneg_iff]
    refine ⟨hp.matrixPairingProd_isHermitian (hC.hermitian hx) hy, fun a ↦ ?_⟩
    exact hscal _ (hC.opBimodule_mem a hx)

private lemma exists_matrix_eq_of_continuous_weak {V' W' : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] (pair : V' →ₗ[ℂ] W' →ₗ[ℂ] ℂ) {n : ℕ}
    (f : Matrix (Fin n) (Fin n) (WeakBilin pair) →L[ℂ] ℂ) :
    ∃ w : Matrix (Fin n) (Fin n) W',
      ∀ v : Matrix (Fin n) (Fin n) V', f v = scalarMatrixPairing pair n n v w := by
  have hcomp : ∀ i j : Fin n, ∃ w_ij : W', ∀ x : V',
      f (Matrix.single i j (x : WeakBilin pair)) = pair x w_ij := by
    intro i j
    let ιL : WeakBilin pair →ₗ[ℂ] Matrix (Fin n) (Fin n) (WeakBilin pair) :=
      { toFun := fun x ↦ Matrix.single i j x
        map_add' := fun x y ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [h]
        map_smul' := fun c x ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [h] }
    let ι : WeakBilin pair →L[ℂ] Matrix (Fin n) (Fin n) (WeakBilin pair) :=
      { toLinearMap := ιL
        cont := continuous_pi fun a ↦ continuous_pi fun b ↦ by
          by_cases h : i = a ∧ j = b
          · rcases h with ⟨rfl, rfl⟩
            exact continuous_id.congr fun x ↦ by simp [ιL]
          · exact continuous_const.congr fun x ↦ by
              change (0 : WeakBilin pair) = Matrix.single i j x a b
              simp [h] }
    obtain ⟨w_ij, hw_ij⟩ := LinearMap.dualEmbedding_surjective pair (f.comp ι)
    refine ⟨w_ij, fun x ↦ ?_⟩
    have hval := congrArg (fun φ : StrongDual ℂ (WeakBilin pair) ↦ φ (x : WeakBilin pair)) hw_ij
    exact hval.symm
  choose w hw using hcomp
  refine ⟨Matrix.of w, fun v ↦ ?_⟩
  let v' : Matrix (Fin n) (Fin n) (WeakBilin pair) := v
  have hv : v' = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (v' i j) :=
    Matrix.matrix_eq_sum_single v'
  change f v' = scalarMatrixPairing pair n n v (Matrix.of w)
  have hmap : f v' = ∑ i : Fin n, ∑ j : Fin n, f (Matrix.single i j (v' i j)) := by
    calc f v' = f (∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (v' i j)) := congrArg f hv
      _ = ∑ i : Fin n, f (∑ j : Fin n, Matrix.single i j (v' i j)) := map_sum f _ Finset.univ
      _ = ∑ i : Fin n, ∑ j : Fin n, f (Matrix.single i j (v' i j)) :=
          Finset.sum_congr rfl fun i _ ↦ map_sum f _ Finset.univ
  rw [hmap]
  simp only [scalarMatrixPairing_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hw i j (v i j)

omit [StarModule ℂ V] in
/-- **Theorem `\label{t1}` (Quantum Cone Bipolar Theorem)**:
If `(V, W)` is a dual `*`-pair and `C` is a `σ(V, W)^{n²}`-closed quantum cone on `V` with at
least one nonempty level, then `C^{⊞⊞} = C`, and membership in `C^⊞_n` for Hermitian `y` reduces
to nonnegativity of the scalar matrix pairing `⟨C_n, y⟩ ≥ 0`. -/
theorem t1_bipolar {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair)
    {C : QuantumSet V} (hC : IsQuantumCone C)
    (hclosed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (C n))
    (hne : ∃ m, (C m).Nonempty) :
    quantumPolar pair.flip (quantumPolar pair C) = C := by
  refine QuantumSet.subset_antisymm ?_ (subset_quantumBipolar pair hC.1)
  intro n x₀ hx₀
  by_contra hnot
  let _ : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) (WeakBilin pair)) :=
    (withSeminorms_pi (fun _ : Fin n ↦
      withSeminorms_pi (fun _ : Fin n ↦ pair.weakBilin_withSeminorms))).toLocallyConvexSpace
  let C' : Set (Matrix (Fin n) (Fin n) (WeakBilin pair)) := C n
  have hconv : Convex ℝ C' := by
    intro a ha b hb u v hu hv huv
    exact hC.convex n ha hb hu hv huv
  obtain ⟨g, u, hgu, hgx₀⟩ := RCLike.geometric_hahn_banach_closed_point
    (E := Matrix (Fin n) (Fin n) (WeakBilin pair)) (𝕜 := ℂ)
    hconv (hclosed n) (x := (x₀ : Matrix (Fin n) (Fin n) (WeakBilin pair))) hnot
  have hgx₀' : u < (g (x₀ : Matrix (Fin n) (Fin n) (WeakBilin pair))).re := hgx₀
  have hu_pos : 0 < u := by
    have hg0 := hgu 0 (hC.zero_mem hne n)
    simpa using hg0
  have hle0 : ∀ x ∈ C n, (g (x : Matrix (Fin n) (Fin n) (WeakBilin pair))).re ≤ 0 := by
    intro x hx
    by_contra hpos
    push Not at hpos
    let x' : Matrix (Fin n) (Fin n) (WeakBilin pair) := x
    have hpos' : 0 < (g x').re := hpos
    let r : ℝ := (u + 1) / (g x').re
    have hr_nonneg : 0 ≤ r := by positivity
    have hrx : (g (r • x')).re < u := hgu (r • x) (hC.smul_mem hr_nonneg hx)
    have hmul : r * (g x').re = u + 1 := by
      dsimp [r]; field_simp [hpos'.ne']
    have hsm : r • x' = (r : ℂ) • x' := by
      ext i j
      exact (Complex.coe_smul r (x i j)).symm
    have hreal : (g (r • x')).re = r * (g x').re := by
      rw [hsm, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hreal, hmul] at hrx
    linarith
  obtain ⟨w, hw⟩ := exists_matrix_eq_of_continuous_weak pair g
  let y : Matrix (Fin n) (Fin n) W := -((2 : ℝ)⁻¹ : ℂ) • (w + wᴴ)
  have hy_herm : yᴴ = y := by
    change (-((2 : ℝ)⁻¹ : ℂ) • (w + wᴴ))ᴴ = -((2 : ℝ)⁻¹ : ℂ) • (w + wᴴ)
    rw [Matrix.conjTranspose_smul, star_neg, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
  have hy_val : ∀ x : Matrix (Fin n) (Fin n) V, xᴴ = x →
      scalarMatrixPairing pair n n x y =
        -(((g (x : Matrix (Fin n) (Fin n) (WeakBilin pair))).re : ℝ) : ℂ) := by
    intro x hx
    have h1 : scalarMatrixPairing pair n n x wᴴ = star (scalarMatrixPairing pair n n x w) := by
      rw [hp.scalarMatrixPairing_conjTranspose x w, hx]
    have hre : scalarMatrixPairing pair n n x w + star (scalarMatrixPairing pair n n x w) =
        ((2 : ℝ) * (scalarMatrixPairing pair n n x w).re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    calc scalarMatrixPairing pair n n x y
        = -((2 : ℝ)⁻¹ : ℂ) * (scalarMatrixPairing pair n n x w +
            scalarMatrixPairing pair n n x wᴴ) := by
          simp only [y, map_smul, map_add, smul_eq_mul]
      _ = -((2 : ℝ)⁻¹ : ℂ) * ((2 : ℝ) * (scalarMatrixPairing pair n n x w).re : ℂ) := by
          rw [h1, hre]
      _ = -(((g (x : Matrix (Fin n) (Fin n) (WeakBilin pair))).re : ℝ) : ℂ) := by
          rw [hw x]
          push_cast
          ring
  have hy_pol : y ∈ quantumPolar pair C n := by
    rw [mem_quantumPolar_iff_scalarMatrixPairing hp hC hy_herm]
    intro x hx
    rw [hy_val x (hC.hermitian hx), Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    simpa using neg_nonneg.mpr (hle0 x hx)
  have hx0_nonneg : 0 ≤ scalarMatrixPairing pair n n x₀ y := by
    have hpsd := (matrixPairingProd_nonneg_iff pair.flip y x₀).mp (hx₀.2 n y hy_pol).nonneg
    have h1 := hpsd.2 (1 : Matrix (Fin n) (Fin n) ℂ)
    simpa [scalarMatrixPairing_apply, LinearMap.flip_apply] using h1
  rw [hy_val x₀ hx₀.1, Complex.nonneg_iff] at hx0_nonneg
  simp only [Complex.neg_re, Complex.ofReal_re] at hx0_nonneg
  linarith [hx0_nonneg.1, hgx₀', hu_pos]

omit [StarModule ℂ V] in
theorem t1 {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair)
    {C : QuantumSet V} (hC : IsQuantumCone C)
    (hclosed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (C n))
    (hne : ∃ m, (C m).Nonempty) :
    quantumPolar pair.flip (quantumPolar pair C) = C ∧
      ∀ {n : ℕ} {y : Matrix (Fin n) (Fin n) W}, yᴴ = y →
        (y ∈ quantumPolar pair C n ↔ ∀ x ∈ C n, 0 ≤ scalarMatrixPairing pair n n x y) :=
  ⟨t1_bipolar hp hC hclosed hne, fun hy ↦ mem_quantumPolar_iff_scalarMatrixPairing hp hC hy⟩

end PolarStar

end QuantumPolars

section AdjointAndLDualM

section WeakAdjointDef

variable {V₁ W₁ V₂ W₂ : Type*}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₂] [Module ℂ W₂]

theorem matrixPairingProd_adjoint {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ} (φ : V₁ →ₗ[ℂ] V₂) (φ_adj : W₂ →ₗ[ℂ] W₁)
    (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    {m p n q : ℕ} (x₁ : Matrix (Fin m) (Fin p) V₁) (y₂ : Matrix (Fin n) (Fin q) W₂) :
    matrixPairingProd pair₂ (x₁.map φ) y₂ = matrixPairingProd pair₁ x₁ (y₂.map φ_adj) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp [matrixPairingProd_apply, hadj]

/-- Canonical adjoint map `φ* : W₂ →ₗ[ℂ] W₁` of a weakly continuous linear map
`φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂` when `pair₁` separates `W₁`. -/
def weakAdjoint (pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ) (pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ)
    (hsep₁ : pair₁.SeparatingRight) (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂) :
    W₂ →ₗ[ℂ] W₁ where
  toFun y₂ := (LinearMap.rightDualEquiv pair₁ hsep₁).symm ((WeakBilin.eval pair₂ y₂).comp φ)
  map_add' y₁ y₂ := by
    have hadd : (WeakBilin.eval pair₂ (y₁ + y₂)).comp φ =
        (WeakBilin.eval pair₂ y₁).comp φ + (WeakBilin.eval pair₂ y₂).comp φ := by
      ext v
      change pair₂ (φ v) (y₁ + y₂) = pair₂ (φ v) y₁ + pair₂ (φ v) y₂
      simp [map_add]
    rw [hadd, map_add]
  map_smul' c y₂ := by
    have hsm : (WeakBilin.eval pair₂ (c • y₂)).comp φ =
        c • ((WeakBilin.eval pair₂ y₂).comp φ) := by
      ext v
      change pair₂ (φ v) (c • y₂) = c * pair₂ (φ v) y₂
      simp [map_smul]
    rw [hsm, map_smul, RingHom.id_apply]

@[simp, grind =]
theorem weakAdjoint_pair_apply (pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ) (pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ)
    (hsep₁ : pair₁.SeparatingRight) (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (x₁ : V₁) (y₂ : W₂) :
    pair₁ x₁ (weakAdjoint pair₁ pair₂ hsep₁ φ y₂) = pair₂ (φ x₁) y₂ := by
  have h := (LinearMap.rightDualEquiv pair₁ hsep₁).apply_symm_apply
    ((WeakBilin.eval pair₂ y₂).comp φ)
  have hval := congrArg (fun g : StrongDual ℂ (WeakBilin pair₁) ↦ g (x₁ : WeakBilin pair₁)) h
  exact hval

theorem weakAdjoint_matrixPairingProd (pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ)
    (pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ) (hsep₁ : pair₁.SeparatingRight)
    (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂) {m p n q : ℕ}
    (x₁ : Matrix (Fin m) (Fin p) V₁) (y₂ : Matrix (Fin n) (Fin q) W₂) :
    matrixPairingProd pair₂ (x₁.map fun x : V₁ ↦ (φ x : V₂)) y₂ =
      matrixPairingProd pair₁ x₁ (y₂.map (weakAdjoint pair₁ pair₂ hsep₁ φ)) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [matrixPairingProd_apply, Matrix.map_apply, weakAdjoint_pair_apply]
  rfl

theorem continuous_weakAdjoint (pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ) (pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ)
    (hsep₁ : pair₁.SeparatingRight) (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂) :
    Continuous (Y := WeakBilin pair₁.flip)
      (fun y₂ : WeakBilin pair₂.flip ↦ weakAdjoint pair₁ pair₂ hsep₁ φ y₂) := by
  refine WeakBilin.continuous_of_continuous_eval pair₁.flip fun x₁ ↦ ?_
  have heq : (fun y₂ : WeakBilin pair₂.flip ↦
      pair₁.flip (weakAdjoint pair₁ pair₂ hsep₁ φ y₂) x₁) =
      fun y₂ : WeakBilin pair₂.flip ↦ pair₂.flip y₂ (φ x₁) := by
    funext y₂
    simp only [LinearMap.flip_apply]
    exact weakAdjoint_pair_apply pair₁ pair₂ hsep₁ φ x₁ y₂
  rw [heq]
  exact WeakBilin.eval_continuous pair₂.flip (φ x₁)

private def weakContinuousToLinearMap {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ} (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂) :
    V₁ →ₗ[ℂ] V₂ where
  toFun x := (φ x : V₂)
  map_add' x y := φ.map_add x y
  map_smul' c x := φ.map_smul c x

end WeakAdjointDef

section DualStarAdjointRight

variable {V₁ W₁ V₂ W₂ : Type*}
  [AddCommGroup V₁] [Module ℂ V₁] [StarAddMonoid V₁]
  [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup V₂] [Module ℂ V₂] [StarAddMonoid V₂]
  [AddCommGroup W₂] [Module ℂ W₂]

/-- **Lemma `\label{lDualM}` (right direction, paired adjoint form)**:
if `φ*(K₂) ⊆ K₁`, then `φ(K₁^⊞) ⊆ K₂^⊞`. -/
theorem lDualM_right_paired {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (φ : V₁ →ₗ[ℂ] V₂) (hstar : ∀ x : V₁, φ (star x) = star (φ x))
    (φ_adj : W₂ →ₗ[ℂ] W₁) (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    {K₁ : QuantumSet W₁} {K₂ : QuantumSet W₂} (hsub : QuantumSet.map φ_adj K₂ ⊆q K₁) :
    QuantumSet.map φ (quantumPolar pair₁.flip K₁) ⊆q quantumPolar pair₂.flip K₂ := by
  rintro n _ ⟨x₁, hx₁, rfl⟩
  refine ⟨?_, fun m y₂ hy₂ ↦ ?_⟩
  · ext s t
    have hst : star (x₁ t s) = x₁ s t := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) V₁ ↦ M s t) hx₁.1
    simp [Matrix.conjTranspose_apply, ← hstar, hst]
  · have hpair : matrixPairingProd pair₂.flip y₂ (x₁.map φ) =
        matrixPairingProd pair₁.flip (y₂.map φ_adj) x₁ := by
      ext ⟨s, i⟩ ⟨t, j⟩
      simp [matrixPairingProd_apply, LinearMap.flip_apply, hadj]
    rw [hpair]
    exact hx₁.2 m (y₂.map φ_adj) (hsub m ⟨y₂, hy₂, rfl⟩)

/-- **Lemma `\label{lDualM}` (right polar inclusion)**:
for a weakly continuous `*`-linear map `φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂`, if
`(φ*)^{(∞)}(K₂) ⊆ K₁` then `φ^{(∞)}(K₁^⊞) ⊆ K₂^⊞`. -/
theorem lDualM_right {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hsep₁ : pair₁.SeparatingRight) (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂))
    {K₁ : QuantumSet W₁} {K₂ : QuantumSet W₂}
    (hsub : QuantumSet.map (weakAdjoint pair₁ pair₂ hsep₁ φ) K₂ ⊆q K₁) :
    QuantumSet.map (W := V₂) (fun x : V₁ ↦ (φ x : V₂)) (quantumPolar pair₁.flip K₁) ⊆q
      quantumPolar pair₂.flip K₂ :=
  lDualM_right_paired (weakContinuousToLinearMap φ) hstar
    (weakAdjoint pair₁ pair₂ hsep₁ φ)
    (fun x₁ y₂ ↦ (weakAdjoint_pair_apply pair₁ pair₂ hsep₁ φ x₁ y₂).symm) hsub

end DualStarAdjointRight

section DualStarAdjoint

variable {V₁ W₁ V₂ W₂ : Type*}
  [AddCommGroup V₁] [Module ℂ V₁] [StarAddMonoid V₁]
  [AddCommGroup W₁] [Module ℂ W₁] [StarAddMonoid W₁]
  [AddCommGroup V₂] [Module ℂ V₂] [StarAddMonoid V₂]
  [AddCommGroup W₂] [Module ℂ W₂] [StarAddMonoid W₂]

theorem map_star_adjoint_eq {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : V₁ →ₗ[ℂ] V₂) (hstar : ∀ x : V₁, φ (star x) = star (φ x))
    (φ_adj : W₂ →ₗ[ℂ] W₁) (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    (y : W₂) :
    φ_adj (star y) = star (φ_adj y) := by
  refine eq_of_separatingRight hsep₁ fun x₁ ↦ ?_
  calc pair₁ x₁ (φ_adj (star y))
      = pair₂ (φ x₁) (star y) := (hadj x₁ (star y)).symm
    _ = star (pair₂ (star (φ x₁)) y) := hp₂.pair_star_right _ _
    _ = star (pair₂ (φ (star x₁)) y) := by rw [hstar]
    _ = star (pair₁ (star x₁) (φ_adj y)) := by rw [hadj]
    _ = pair₁ x₁ (star (φ_adj y)) := (hp₁.pair_star_right _ _).symm

theorem map_conjTranspose_adjoint {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : V₁ →ₗ[ℂ] V₂) (hstar : ∀ x : V₁, φ (star x) = star (φ x))
    (φ_adj : W₂ →ₗ[ℂ] W₁) (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    {m n : ℕ} (y : Matrix (Fin m) (Fin n) W₂) :
    (y.map φ_adj)ᴴ = (yᴴ).map φ_adj := by
  ext s t
  simp [Matrix.conjTranspose_apply, map_star_adjoint_eq hp₁ hp₂ hsep₁ φ hstar φ_adj hadj]

/-- **Lemma `\label{lDualM}` (left direction, paired adjoint form)**:
if `φ(C₁) ⊆ C₂`, then `φ*(C₂^⊞) ⊆ C₁^⊞`. -/
theorem lDualM_left_paired {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : V₁ →ₗ[ℂ] V₂) (hstar : ∀ x : V₁, φ (star x) = star (φ x))
    (φ_adj : W₂ →ₗ[ℂ] W₁) (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂} (hsub : QuantumSet.map φ C₁ ⊆q C₂) :
    QuantumSet.map φ_adj (quantumPolar pair₂ C₂) ⊆q quantumPolar pair₁ C₁ := by
  rintro n _ ⟨y₂, hy₂, rfl⟩
  refine ⟨?_, fun m x₁ hx₁ ↦ ?_⟩
  · change (y₂.map φ_adj)ᴴ = y₂.map φ_adj
    rw [map_conjTranspose_adjoint hp₁ hp₂ hsep₁ φ hstar φ_adj hadj, hy₂.1]
  · rw [← matrixPairingProd_adjoint φ φ_adj hadj x₁ y₂]
    exact hy₂.2 m (x₁.map φ) (hsub m ⟨x₁, hx₁, rfl⟩)

theorem weakAdjoint_star {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂))
    (y : W₂) :
    weakAdjoint pair₁ pair₂ hsep₁ φ (star y) = star (weakAdjoint pair₁ pair₂ hsep₁ φ y) :=
  map_star_adjoint_eq hp₁ hp₂ hsep₁ (weakContinuousToLinearMap φ) hstar
    (weakAdjoint pair₁ pair₂ hsep₁ φ)
    (fun x₁ y₂ ↦ (weakAdjoint_pair_apply pair₁ pair₂ hsep₁ φ x₁ y₂).symm) y

theorem weakAdjoint_conjTranspose {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂))
    {m n : ℕ} (y : Matrix (Fin m) (Fin n) W₂) :
    (y.map (weakAdjoint pair₁ pair₂ hsep₁ φ))ᴴ =
      (yᴴ).map (weakAdjoint pair₁ pair₂ hsep₁ φ) :=
  map_conjTranspose_adjoint hp₁ hp₂ hsep₁ (weakContinuousToLinearMap φ) hstar
    (weakAdjoint pair₁ pair₂ hsep₁ φ)
    (fun x₁ y₂ ↦ (weakAdjoint_pair_apply pair₁ pair₂ hsep₁ φ x₁ y₂).symm) y

/-- **Lemma `\label{lDualM}` (left polar inclusion)**:
for a weakly continuous `*`-linear map `φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂`, if
`φ^{(∞)}(C₁) ⊆ C₂` then `(φ*)^{(∞)}(C₂^⊞) ⊆ C₁^⊞`. -/
theorem lDualM_left {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂))
    {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂}
    (hsub : QuantumSet.map (W := V₂) (fun x : V₁ ↦ (φ x : V₂)) C₁ ⊆q C₂) :
    QuantumSet.map (weakAdjoint pair₁ pair₂ hsep₁ φ) (quantumPolar pair₂ C₂) ⊆q
      quantumPolar pair₁ C₁ :=
  lDualM_left_paired hp₁ hp₂ hsep₁ (weakContinuousToLinearMap φ) hstar
    (weakAdjoint pair₁ pair₂ hsep₁ φ)
    (fun x₁ y₂ ↦ (weakAdjoint_pair_apply pair₁ pair₂ hsep₁ φ x₁ y₂).symm) hsub

/-- **Lemma `\label{lDualM}` (Quantum polar duality under weakly continuous `*`-linear maps)**:
for dual `*`-pairs `(V₁, W₁)` and `(V₂, W₂)` and a weakly continuous `*`-linear mapping
`φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂`,
(a) `(φ*)^{(∞)}(yᴴ) = ((φ*)^{(∞)}(y))ᴴ` for all `y : Matrix (Fin n) (Fin n) W₂`,
(b) if `φ^{(∞)}(C₁) ⊆ C₂`, then `(φ*)^{(∞)}(C₂^⊞) ⊆ C₁^⊞`, and
(c) if `(φ*)^{(∞)}(K₂) ⊆ K₁`, then `φ^{(∞)}(K₁^⊞) ⊆ K₂^⊞`. -/
theorem lDualM {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂) (hsep₁ : pair₁.SeparatingRight)
    (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂)) :
    (∀ {n : ℕ} (y : Matrix (Fin n) (Fin n) W₂),
      (y.map (weakAdjoint pair₁ pair₂ hsep₁ φ))ᴴ =
        (yᴴ).map (weakAdjoint pair₁ pair₂ hsep₁ φ)) ∧
    (∀ {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂},
      QuantumSet.map (W := V₂) (fun x : V₁ ↦ (φ x : V₂)) C₁ ⊆q C₂ →
      QuantumSet.map (weakAdjoint pair₁ pair₂ hsep₁ φ) (quantumPolar pair₂ C₂) ⊆q
        quantumPolar pair₁ C₁) ∧
    (∀ {K₁ : QuantumSet W₁} {K₂ : QuantumSet W₂},
      QuantumSet.map (weakAdjoint pair₁ pair₂ hsep₁ φ) K₂ ⊆q K₁ →
      QuantumSet.map (W := V₂) (fun x : V₁ ↦ (φ x : V₂)) (quantumPolar pair₁.flip K₁) ⊆q
        quantumPolar pair₂.flip K₂) :=
  ⟨fun y ↦ weakAdjoint_conjTranspose hp₁ hp₂ hsep₁ φ hstar y,
   fun hsub ↦ lDualM_left hp₁ hp₂ hsep₁ φ hstar hsub,
   fun hsub ↦ lDualM_right hsep₁ φ hstar hsub⟩

end DualStarAdjoint

end AdjointAndLDualM

end QuantumCones

end

end Papers.arxiv_1811_01170

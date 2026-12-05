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

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1811_01170.QuantumCones
public import Papers.arxiv_1811_01170.QuantumDuality
public import Papers.arxiv_1811_01170.WeakQuantumTopology

/-!
# Hilbert *-Spaces and Conjugate Matrix Duality (Section 3.1)

Formalization of Section 3.1 of Anar Dosi's paper *Separable morphisms of operator Hilbert
systems, Pietsch factorizations and entanglement breaking maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».IsHilbertStarSpace`, `norm_sq_eq_realPart_sq_add_imaginaryPart_sq`,
  `isClosed_hermitianSubspace`, `exists_hermitian_hilbertBasis_extending`,
  `inner_hermitianBasis_star`, `hasSum_star_hermitianBasis`: Hilbert `*`-spaces, real Hilbert
  space structure on `hermitianSubspace H`, and extension of a Hermitian unit vector `e` to a
  Hermitian Hilbert basis.
* `Papers.«arxiv-1811.01170».ConjHilbert`, `toConj`, `conjHilbertToStrongDual`, `hilbertPairing`,
  `isDualPair_hilbertPairing`, `isDualStarPair_hilbertPairing`, `faeb`,
  `matrixPairingProd_conjTranspose_hilbert`: conjugate Hilbert space `\overline{H}`, canonical
  dual `*`-pair `(H, \overline{H})`, and matrix-duality identities.

## Source correspondence

* `main.tex`, Section 3.1 (lines 962–1079): `\label{faeb}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Hilbert `*`-Spaces, Hermitian Subspace, and Hermitian Hilbert Bases -/

section HilbertStarSpace

/-- A Hilbert `*`-space is a complex inner product space equipped with an antilinear involution
`star` satisfying `⟪star ζ, star η⟫_ℂ = star ⟪ζ, η⟫_ℂ`.

Dosi's inner product `(ζ, η)` (linear in the first argument) corresponds to Mathlib's `⟪η, ζ⟫_ℂ`;
the condition `(ζ^*, η^*) = (ζ, η)^*` is equivalent to `⟪star ζ, star η⟫_ℂ = star ⟪ζ, η⟫_ℂ`. -/
class IsHilbertStarSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] : Prop where
  /-- Involution conjugates the inner product. -/
  inner_star_star : ∀ ζ η : H, ⟪star ζ, star η⟫_ℂ = star ⟪ζ, η⟫_ℂ

section HilbertStarBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

theorem inner_star_star (ζ η : H) : ⟪star ζ, star η⟫_ℂ = star ⟪ζ, η⟫_ℂ :=
  IsHilbertStarSpace.inner_star_star ζ η

theorem inner_star_left (ζ η : H) : ⟪star ζ, η⟫_ℂ = star ⟪ζ, star η⟫_ℂ := by
  simpa using inner_star_star ζ (star η)

theorem inner_star_right (ζ η : H) : ⟪ζ, star η⟫_ℂ = star ⟪star ζ, η⟫_ℂ := by
  simpa using inner_star_star (star ζ) η

/-- The involution of a Hilbert `*`-space is an isometry. -/
theorem hilbertStar_norm_star (ζ : H) : ‖star ζ‖ = ‖ζ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_star_star]; simp

/-- The involution on a Hilbert `*`-space is an isometry of metric spaces. -/
theorem isometry_hilbertStar : Isometry (star : H → H) :=
  AddMonoidHomClass.isometry_of_norm (starAddEquiv : H ≃+ H) hilbertStar_norm_star

/-- Inner products of Hermitian vectors in a Hilbert `*`-space are real. -/
theorem inner_real_of_hermitian {ζ η : H} (hζ : star ζ = ζ) (hη : star η = η) :
    (⟪η, ζ⟫_ℂ).im = 0 := by
  have hconj : star ⟪η, ζ⟫_ℂ = ⟪η, ζ⟫_ℂ := by rw [← inner_star_star, hη, hζ]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

/-- Complex inner product of Hermitian vectors equals the coercion of its real part. -/
theorem inner_eq_re_of_hermitian {ζ η : H} (hζ : star ζ = ζ) (hη : star η = η) :
    ((⟪η, ζ⟫_ℂ).re : ℂ) = ⟪η, ζ⟫_ℂ :=
  Complex.ext rfl (by simp [inner_real_of_hermitian hζ hη])

/-- Pythagorean identity `‖ζ‖^2 = ‖Re ζ‖^2 + ‖Im ζ‖^2` in a Hilbert `*`-space. -/
theorem norm_sq_eq_realPart_sq_add_imaginaryPart_sq (ζ : H) :
    ‖ζ‖ ^ 2 = ‖realPart ζ‖ ^ 2 + ‖imaginaryPart ζ‖ ^ 2 := by
  have hre : (⟪realPart ζ, Complex.I • imaginaryPart ζ⟫_ℂ).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      inner_real_of_hermitian (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace ζ))
        (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace ζ))]; ring
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart ζ]
  rw [@norm_add_sq ℂ, RCLike.re_to_complex, hre, norm_smul, Complex.norm_I, one_mul]; ring

end HilbertStarBasic

/-- Real inner product on `hermitianSubspace H`, induced by `Re ⟪·, ·⟫_ℂ`. -/
instance instInnerRealHermitianSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H] :
    Inner ℝ (hermitianSubspace H) where
  inner x y := (⟪(x : H), (y : H)⟫_ℂ).re

/-- `hermitianSubspace H` is a real inner product space. -/
instance instInnerProductSpaceRealHermitianSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H] :
    InnerProductSpace ℝ (hermitianSubspace H) where
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) (x : H)
  conj_inner_symm x y := by
    change (⟪(y : H), (x : H)⟫_ℂ).re = (⟪(x : H), (y : H)⟫_ℂ).re
    exact (inner_re_symm (𝕜 := ℂ) (x : H) (y : H)).symm
  add_left x y z := by
    change (⟪(x : H) + (y : H), (z : H)⟫_ℂ).re =
      (⟪(x : H), (z : H)⟫_ℂ).re + (⟪(y : H), (z : H)⟫_ℂ).re
    rw [inner_add_left, Complex.add_re]
  smul_left x y r := by
    change (⟪r • (x : H), (y : H)⟫_ℂ).re = r * (⟪(x : H), (y : H)⟫_ℂ).re
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- The Hermitian subspace `H_h` is closed in any Hilbert `*`-space. -/
theorem isClosed_hermitianSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] :
    IsClosed (hermitianSubspace H : Set H) :=
  isClosed_eq isometry_hilbertStar.continuous continuous_id

/-- The Hermitian subspace `H_h` of a complete Hilbert `*`-space is a real Hilbert space. -/
instance instCompleteSpaceHermitianSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H]
    [IsHilbertStarSpace H] [CompleteSpace H] : CompleteSpace (hermitianSubspace H) :=
  isClosed_hermitianSubspace.completeSpace_coe

/-- Every Hermitian unit vector `e : H` extends to a Hermitian Hilbert basis `b` of `H`
satisfying `∀ i, star (b i) = b i` and `∃ i₀, b i₀ = e`. -/
theorem exists_hermitian_hilbertBasis_extending {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H]
    [IsHilbertStarSpace H] [CompleteSpace H] {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    ∃ (w : Set (hermitianSubspace H)) (b : HilbertBasis w ℂ H),
      (∀ i, star (b i) = b i) ∧ ∃ i₀, b i₀ = e := by
  let e' : hermitianSubspace H := ⟨e, he_star⟩
  have hs : Orthonormal ℝ ((↑) : ({e'} : Set (hermitianSubspace H)) → hermitianSubspace H) :=
    ⟨fun x ↦ by rw [show x.1 = e' from x.2]; exact he_norm,
     fun x y hxy ↦ absurd (Subtype.ext (x.2.trans y.2.symm)) hxy⟩
  obtain ⟨w, bR, hew, hbR⟩ := hs.exists_hilbertBasis_extension
  let v : w → H := fun i ↦ (i.1 : H)
  have hv_star : ∀ i, star (v i) = v i := fun i ↦ i.1.2
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨fun i ↦ by have hi := bR.orthonormal.1 i; rwa [hbR] at hi, fun i j hij ↦ ?_⟩
    dsimp only
    have h0 : ⟪i.1, j.1⟫_ℝ = 0 := by have h := bR.orthonormal.2 hij; rwa [hbR] at h
    rw [← inner_eq_re_of_hermitian (hv_star j) (hv_star i)]
    change ((⟪i.1, j.1⟫_ℝ : ℝ) : ℂ) = 0; rw [h0, Complex.ofReal_zero]
  have hv_span : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ζ hζ
    have hperp : ∀ i : w, ⟪v i, ζ⟫_ℂ = 0 := fun i ↦ hζ (v i) (Submodule.subset_span ⟨i, rfl⟩)
    let xR : hermitianSubspace H := ⟨realPart ζ, realPart_mem_hermitianSubspace ζ⟩
    let xI : hermitianSubspace H := ⟨imaginaryPart ζ, imaginaryPart_mem_hermitianSubspace ζ⟩
    have hxR_star : star (realPart ζ) = realPart ζ :=
      mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace ζ)
    have hxI_star : star (imaginaryPart ζ) = imaginaryPart ζ :=
      mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace ζ)
    have hxR : ∀ i : w, ⟪bR i, xR⟫_ℝ = 0 := fun i ↦ by
      have hi := congrArg Complex.re (hperp i)
      rw [← realPart_add_I_smul_imaginaryPart ζ, inner_add_right, inner_smul_right,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
        inner_real_of_hermitian hxI_star (hv_star i)] at hi
      rw [hbR]; change (⟪v i, realPart ζ⟫_ℂ).re = 0; linarith
    have hxI : ∀ i : w, ⟪bR i, xI⟫_ℝ = 0 := fun i ↦ by
      have hi := congrArg Complex.im (hperp i)
      rw [← realPart_add_I_smul_imaginaryPart ζ, inner_add_right, inner_smul_right,
        Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_im,
        inner_real_of_hermitian hxR_star (hv_star i),
        inner_real_of_hermitian hxI_star (hv_star i)] at hi
      rw [hbR]; change (⟪v i, imaginaryPart ζ⟫_ℂ).re = 0; linarith
    have hR0 : xR = 0 := bR.repr.injective <| by ext i; rw [bR.repr_apply_apply, hxR i]; simp
    have hI0 : xI = 0 := bR.repr.injective <| by ext i; rw [bR.repr_apply_apply, hxI i]; simp
    rw [← realPart_add_I_smul_imaginaryPart ζ, show realPart ζ = 0 from congrArg Subtype.val hR0,
      show imaginaryPart ζ = 0 from congrArg Subtype.val hI0, smul_zero, add_zero]
  exact ⟨w, HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span,
    fun i ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact hv_star i,
    ⟨⟨e', hew rfl⟩, by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩⟩

/-- Expansion of `star ζ` in a Hermitian Hilbert basis: `⟪b i, star ζ⟫_ℂ = star ⟪b i, ζ⟫_ℂ`. -/
theorem inner_hermitianBasis_star {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] (b : HilbertBasis ι ℂ H)
    (hb : ∀ i, star (b i) = b i) (ζ : H) (i : ι) : ⟪b i, star ζ⟫_ℂ = star ⟪b i, ζ⟫_ℂ := by
  rw [inner_star_right, hb i]

/-- In a Hermitian Hilbert basis, `star ζ = ∑ i, star ⟪b i, ζ⟫_ℂ • b i`. -/
theorem hasSum_star_hermitianBasis {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] (b : HilbertBasis ι ℂ H)
    (hb : ∀ i, star (b i) = b i) (ζ : H) : HasSum (fun i ↦ star ⟪b i, ζ⟫_ℂ • b i) (star ζ) :=
  (b.hasSum_repr (star ζ)).congr_fun fun i ↦ by
    rw [b.repr_apply_apply, inner_hermitianBasis_star b hb]

end HilbertStarSpace

/-! ### 2. Conjugate Hilbert Space `\overline{H}` and Matrix Duality -/

section ConjHilbertSpace

/-- The conjugate Hilbert space `\overline{H}` of a complex Hilbert space `H`, carrying the same
underlying additive group and norm with conjugated scalar multiplication `c • ⟨η⟩ = ⟨star c • η⟩`
and inner product `⟪⟨ζ⟩, ⟨η⟩⟫_ℂ = ⟪η, ζ⟫_ℂ`. -/
@[ext] structure ConjHilbert (H : Type*) where
  /-- Unwrap an element `\overline{η} ∈ \overline{H}` back to `η ∈ H`. -/
  ofConj : H

/-- Canonical antilinear bijection `H ≃ ConjHilbert H` sending `ζ` to `\overline{ζ}`. -/
def toConj {H : Type*} : H ≃ ConjHilbert H := ⟨ConjHilbert.mk, ConjHilbert.ofConj, fun _ ↦ rfl,
  fun _ ↦ rfl⟩

@[simp] theorem ofConj_toConj {H : Type*} (ζ : H) : (toConj ζ).ofConj = ζ := rfl
@[simp] theorem toConj_ofConj {H : Type*} (w : ConjHilbert H) : toConj w.ofConj = w := rfl

section ConjInstances

variable {H : Type*}

instance instAddCommGroupConjHilbert [AddCommGroup H] : AddCommGroup (ConjHilbert H) where
  add x y := ⟨x.ofConj + y.ofConj⟩
  add_assoc x y z := ConjHilbert.ext (add_assoc x.ofConj y.ofConj z.ofConj)
  zero := ⟨0⟩
  zero_add x := ConjHilbert.ext (zero_add x.ofConj)
  add_zero x := ConjHilbert.ext (add_zero x.ofConj)
  nsmul n x := ⟨n • x.ofConj⟩
  nsmul_zero x := ConjHilbert.ext (zero_nsmul x.ofConj)
  nsmul_succ n x := ConjHilbert.ext (succ_nsmul x.ofConj n)
  neg x := ⟨-x.ofConj⟩
  sub x y := ⟨x.ofConj - y.ofConj⟩
  sub_eq_add_neg x y := ConjHilbert.ext (sub_eq_add_neg x.ofConj y.ofConj)
  zsmul n x := ⟨n • x.ofConj⟩
  zsmul_zero' x := ConjHilbert.ext (zero_zsmul x.ofConj)
  zsmul_succ' n x := ConjHilbert.ext (SubNegMonoid.zsmul_succ' n x.ofConj)
  zsmul_neg' n x := ConjHilbert.ext (SubNegMonoid.zsmul_neg' n x.ofConj)
  neg_add_cancel x := ConjHilbert.ext (neg_add_cancel x.ofConj)
  add_comm x y := ConjHilbert.ext (add_comm x.ofConj y.ofConj)

@[simp] theorem ofConj_zero [AddCommGroup H] : (0 : ConjHilbert H).ofConj = 0 := rfl
@[simp] theorem ofConj_add [AddCommGroup H] (x y : ConjHilbert H) :
    (x + y).ofConj = x.ofConj + y.ofConj := rfl
@[simp] theorem ofConj_neg [AddCommGroup H] (x : ConjHilbert H) : (-x).ofConj = -x.ofConj := rfl
@[simp] theorem ofConj_sub [AddCommGroup H] (x y : ConjHilbert H) :
    (x - y).ofConj = x.ofConj - y.ofConj := rfl
@[simp] theorem toConj_zero [AddCommGroup H] : toConj (0 : H) = 0 := rfl
@[simp] theorem toConj_add [AddCommGroup H] (x y : H) : toConj (x + y) = toConj x + toConj y := rfl
@[simp] theorem toConj_neg [AddCommGroup H] (x : H) : toConj (-x) = -toConj x := rfl
@[simp] theorem toConj_sub [AddCommGroup H] (x y : H) : toConj (x - y) = toConj x - toConj y := rfl

@[simp] theorem toConj_sum {ι : Type*} [AddCommGroup H] (s : Finset ι) (f : ι → H) :
    toConj (∑ i ∈ s, f i) = ∑ i ∈ s, toConj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance instSMulComplexConjHilbert [SMul ℂ H] : SMul ℂ (ConjHilbert H) where
  smul c x := ⟨star c • x.ofConj⟩

@[simp] theorem ofConj_smul [SMul ℂ H] (c : ℂ) (x : ConjHilbert H) :
    (c • x).ofConj = star c • x.ofConj := rfl

@[simp] theorem toConj_smul [SMul ℂ H] (c : ℂ) (x : H) :
    toConj (c • x) = star c • toConj x := ConjHilbert.ext (by simp)

instance instModuleComplexConjHilbert [AddCommGroup H] [Module ℂ H] :
    Module ℂ (ConjHilbert H) where
  one_smul x := ConjHilbert.ext (by simp)
  mul_smul c₁ c₂ x := ConjHilbert.ext (by simp [star_mul, mul_comm, mul_smul])
  smul_zero c := ConjHilbert.ext (by simp)
  smul_add c x y := ConjHilbert.ext (by simp [smul_add])
  add_smul c₁ c₂ x := ConjHilbert.ext (by simp [star_add, add_smul])
  zero_smul x := ConjHilbert.ext (by simp)

instance instNormedAddCommGroupConjHilbert [NormedAddCommGroup H] :
    NormedAddCommGroup (ConjHilbert H) :=
  NormedAddCommGroup.induced (ConjHilbert H) H
    (AddMonoidHom.mk' ConjHilbert.ofConj fun _ _ ↦ rfl) fun _ _ h ↦ ConjHilbert.ext h

@[simp] theorem norm_ofConj [NormedAddCommGroup H] (x : ConjHilbert H) : ‖x.ofConj‖ = ‖x‖ := rfl
@[simp] theorem norm_toConj [NormedAddCommGroup H] (x : H) : ‖toConj x‖ = ‖x‖ := rfl
theorem isometry_ofConj [NormedAddCommGroup H] : Isometry (ConjHilbert.ofConj (H := H)) :=
  fun _ _ ↦ rfl
theorem isometry_toConj [NormedAddCommGroup H] : Isometry (toConj (H := H)) := fun _ _ ↦ rfl

instance instCompleteSpaceConjHilbert [NormedAddCommGroup H] [CompleteSpace H] :
    CompleteSpace (ConjHilbert H) :=
  (IsUniformInducing.completeSpace_congr (f := ConjHilbert.ofConj) ⟨rfl⟩
    fun x ↦ ⟨toConj x, rfl⟩).2 ‹_›

instance instInnerComplexConjHilbert [Inner ℂ H] : Inner ℂ (ConjHilbert H) where
  inner x y := ⟪y.ofConj, x.ofConj⟫_ℂ

@[simp] theorem inner_conjHilbert [Inner ℂ H] (x y : ConjHilbert H) :
    ⟪x, y⟫_ℂ = ⟪y.ofConj, x.ofConj⟫_ℂ := rfl

instance instInnerProductSpaceComplexConjHilbert [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : InnerProductSpace ℂ (ConjHilbert H) where
  norm_smul_le c x := by change ‖star c • x.ofConj‖ ≤ ‖c‖ * ‖x.ofConj‖; rw [norm_smul, norm_star]
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.ofConj
  conj_inner_symm x y := inner_conj_symm y.ofConj x.ofConj
  add_left x y z := inner_add_right z.ofConj x.ofConj y.ofConj
  smul_left x y c := inner_smul_right y.ofConj x.ofConj (star c)

instance instStarConjHilbert [Star H] : Star (ConjHilbert H) where star x := ⟨star x.ofConj⟩
@[simp] theorem ofConj_star [Star H] (x : ConjHilbert H) : (star x).ofConj = star x.ofConj := rfl
@[simp] theorem toConj_star [Star H] (x : H) : toConj (star x) = star (toConj x) := rfl

instance instStarAddMonoidConjHilbert [AddCommGroup H] [StarAddMonoid H] :
    StarAddMonoid (ConjHilbert H) where
  star_involutive x := ConjHilbert.ext (star_star x.ofConj)
  star_add x y := ConjHilbert.ext (star_add x.ofConj y.ofConj)

instance instStarModuleComplexConjHilbert [AddCommGroup H] [Module ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] : StarModule ℂ (ConjHilbert H) where
  star_smul c x := ConjHilbert.ext (by simp)

instance instIsHilbertStarSpaceConjHilbert [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] :
    IsHilbertStarSpace (ConjHilbert H) where
  inner_star_star x y := inner_star_star y.ofConj x.ofConj

end ConjInstances

/-- The canonical bilinear duality pairing `⟨ζ, \overline{η}⟩ = (ζ, η) = ⟪η, ζ⟫_ℂ` between
`H` and `\overline{H}`. -/
def hilbertPairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →ₗ[ℂ] ConjHilbert H →ₗ[ℂ] ℂ where
  toFun ζ :=
    { toFun := fun w ↦ ⟪w.ofConj, ζ⟫_ℂ
      map_add' := fun w₁ w₂ ↦ inner_add_left w₁.ofConj w₂.ofConj ζ
      map_smul' := fun c w ↦ by simp [inner_smul_left] }
  map_add' ζ₁ ζ₂ := by ext w; exact inner_add_right w.ofConj ζ₁ ζ₂
  map_smul' c ζ := by ext w; simp [inner_smul_right]

@[simp, grind =] theorem hilbertPairing_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ζ : H) (w : ConjHilbert H) :
    hilbertPairing ζ w = ⟪w.ofConj, ζ⟫_ℂ := rfl

/-- The canonical isometric isomorphism `ψ : \overline{H} ≃ₗᵢ[ℂ] StrongDual ℂ H` sending
`\overline{η}` to `ζ ↦ ⟪η, ζ⟫_ℂ` (Section 3.1, lines 1005–1007). -/
def conjHilbertToStrongDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ConjHilbert H ≃ₗᵢ[ℂ] StrongDual ℂ H where
  toFun w := (InnerProductSpace.toDual ℂ H) w.ofConj
  invFun f := toConj ((InnerProductSpace.toDual ℂ H).symm f)
  map_add' w₁ w₂ := map_add (InnerProductSpace.toDual ℂ H) w₁.ofConj w₂.ofConj
  map_smul' c w := by
    change (InnerProductSpace.toDual ℂ H) (star c • w.ofConj) =
      c • (InnerProductSpace.toDual ℂ H) w.ofConj
    rw [map_smulₛₗ]; simp
  left_inv w := ConjHilbert.ext ((InnerProductSpace.toDual ℂ H).symm_apply_apply w.ofConj)
  right_inv f := (InnerProductSpace.toDual ℂ H).apply_symm_apply f
  norm_map' w := (InnerProductSpace.toDual ℂ H).norm_map w.ofConj

/-- `(H, \overline{H})` is a dual pair under `hilbertPairing`. -/
theorem isDualPair_hilbertPairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsDualPair (hilbertPairing (H := H)) :=
  ⟨fun ζ hζ ↦ by simpa using hζ (toConj ζ), fun w hw ↦ by simpa using hw w.ofConj⟩

/-- Dual `*`-pair compatibility `⟨ζ^*, w⟩ = ⟨ζ, w^*⟩^*` for a Hilbert `*`-space. -/
theorem hilbertPairing_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] (ζ : H) (w : ConjHilbert H) :
    hilbertPairing (star ζ) w = star (hilbertPairing ζ (star w)) := by
  simpa [hilbertPairing_apply] using inner_star_right w.ofConj ζ

/-- `(H, \overline{H})` is a dual `*`-pair for every Hilbert `*`-space `H`. -/
theorem isDualStarPair_hilbertPairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] :
    IsDualStarPair (hilbertPairing (H := H)) :=
  hilbertPairing_star

/-- Entrywise conjugation of a scalar matrix equals `(aᴴ)ᵀ`. -/
theorem conjTranspose_transpose_eq_map_star {m n : Type*} (a : Matrix m n ℂ) :
    aᴴᵀ = a.map star := by ext i j; rfl

/-- Bimodule conjugation identity `\overline{a η b} = (a^*)^t \overline{η} (b^*)^t`
(equation `\eqref{faeb}`, lines 1044–1049). -/
theorem faeb {H : Type*} [AddCommGroup H] [Module ℂ H] {n m p q : ℕ}
    (a : Matrix (Fin n) (Fin m) ℂ) (η : Matrix (Fin m) (Fin p) H)
    (b : Matrix (Fin p) (Fin q) ℂ) :
    (Matrix.opBimodule a η b).map toConj = Matrix.opBimodule aᴴᵀ (η.map toConj) bᴴᵀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.opBimodule_apply, toConj_sum, toConj_smul,
    star_mul', Matrix.transpose_apply, Matrix.conjTranspose_apply]

/-- Entrywise conjugation commutes with conjugate transposition on matrices over a `*`-space. -/
@[simp] theorem map_toConj_conjTranspose {H : Type*} [Star H] {m n : ℕ}
    (η : Matrix (Fin m) (Fin n) H) : (η.map toConj)ᴴ = ηᴴ.map toConj := by ext i j; rfl

/-- Adjoint compatibility of the matrix pairing on a Hilbert `*`-space:
`⟪ζ^*, \overline{η}^*⟫ = ⟪ζ, \overline{η}⟫^*` (lines 1054–1066). -/
theorem matrixPairingProd_conjTranspose_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    {m p n q : ℕ} (ζ : Matrix (Fin m) (Fin p) H) (η : Matrix (Fin n) (Fin q) H) :
    matrixPairingProd hilbertPairing ζᴴ (η.map toConj)ᴴ =
      (matrixPairingProd hilbertPairing ζ (η.map toConj))ᴴ := by
  ext ⟨i, s⟩ ⟨j, t⟩; exact inner_star_star (η t s) (ζ j i)

end ConjHilbertSpace

end

end Papers.arxiv_1811_01170

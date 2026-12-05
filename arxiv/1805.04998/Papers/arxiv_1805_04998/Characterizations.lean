module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatien Gaparayi, Sylvain Attan, A. Nourou
   Issa, "On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras", arXiv:1805.04998v1,
   https://arxiv.org/abs/1805.04998. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1805_04998.Preliminaries

/-!
# Characterizations and Derived Identities of Left Hom-Leibniz Superalgebras

Formalization of Section 3 of Donatien Gaparayi, Sylvain Attan, and A. Nourou Issa,
*On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras* (`arXiv:1805.04998v1`).

## Main declarations

- `Papers.arxiv_1805_04998.leftHomLeibniz_homAkivisSuperalgebra`: associated Hom-Akivis
  superalgebra `(L, [,], as_α, α)` of a left Hom-Leibniz superalgebra
  (Proposition 3.1, Eqs. (9)–(10)).
- `Papers.arxiv_1805_04998.leftHomLeibniz_homSuperJacobian_eq`: Koszul-signed Hom-super-Jacobian
  identity `(-1)^{|x||z|} J_α(x, y, z) = ↺_{(x,y,z)} (-1)^{|x||z|} (x * y) * α(z)` for the
  supercommutator of a left Hom-Leibniz superalgebra (Proposition 3.1, Eq. (11)).
- `Papers.arxiv_1805_04998.erratum_missing_koszul_sign_counterexample`: explicit
  `(3|3)`-dimensional multiplicative left Hom-Leibniz superalgebra over `ℚ` showing that
  omitting `(-1)^{|x||z|}` on `J_α(x, y, z)` in `main.tex:181` and `main.tex:256` fails on
  odd-even-odd triples.
- `Papers.arxiv_1805_04998.leftHomLeibniz_homLieAdmissible_iff`: necessary and sufficient
  condition for Hom-super Lie admissibility of a left Hom-Leibniz superalgebra (Corollary 3.2).
- `Papers.arxiv_1805_04998.leftHomLeibniz_symm_mul_alpha`,
  `Papers.arxiv_1805_04998.leftHomLeibniz_alpha_mul_superComm`: derived graded identities of a
  left Hom-Leibniz superalgebra (Proposition 3.3, `(i)` Eq. (12) and `(ii)` Eq. (13)).
- `Papers.arxiv_1805_04998.purelyEven_homLeibniz_identities`: specialization of Proposition 3.3
  to purely even Hom-Leibniz algebras (Remark 3.4).

## Source correspondence

- `main.tex` (`arXiv:1805.04998v1`):
  Section 3 (Proposition 3.1 with Eqs. (9)–(11), Corollary 3.2, Proposition 3.3 with
  Eqs. (12)–(13), Remark 3.4).

## Formalization Notes

- Eq. (11) (`main.tex:256`) and Eq. (8) (`main.tex:181`) write
  `J_α(x, y, z) = ↺_{(x,y,z)} (-1)^{|x||z|} ...` without the leading `(-1)^{|x||z|}` factor
  on `J_α(x, y, z)`. For homogeneous inputs of parities `|x| = |z| = 1`, `|y| = 0`, the true
  identity is `(-1)^{|x||z|} J_α(x, y, z) = ↺_{(x,y,z)} (-1)^{|x||z|} (x * y) * α(z)`; see
  `Papers/arxiv_1805_04998/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1805_04998

open _root_.Superalgebra PaperLib.Superalgebra PaperLib.HomSuperalgebra

section Section3
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Proposition 3.1** (Eqs. (9)–(10), first part): every multiplicative left
Hom-Leibniz superalgebra `(L, 𝒜, mul, α)` induces a Hom-Akivis superalgebra with supercommutator
bracket `unnormSuperComm 𝒜 mul` and ternary product `homAssociator mul α`. -/
theorem leftHomLeibniz_homAkivisSuperalgebra (𝒜 : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition 𝒜] {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsHomAkivisSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) (homAssociator mul α) α :=
  h.isHomAkivisSuperalgebra

/-- **Proposition 3.1** (Eq. (11), Koszul-signed form): in a multiplicative left
Hom-Leibniz superalgebra `(L, 𝒜, mul, α)`, the Koszul-signed Hom-super-Jacobian of the
supercommutator equals `↺_{(x, y, z)} (-1)^{|x||z|} (x * y) * α(z)` for homogeneous `x, y, z`. -/
theorem leftHomLeibniz_homSuperJacobian_eq {𝒜 : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition 𝒜] {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • homSuperJacobianHom i j k (unnormSuperComm 𝒜 mul) α x y z =
      koszulSign i k • mul (mul x y) (α z) + koszulSign j i • mul (mul y z) (α x) +
        koszulSign k j • mul (mul z x) (α y) :=
  h.koszulSign_smul_homSuperJacobianHom_eq hx hy hz

/-- **Corollary 3.2**: a multiplicative left Hom-Leibniz superalgebra `(L, 𝒜, mul, α)` is
Hom-super Lie admissible if and only if `↺_{(x, y, z)} (-1)^{|x||z|} (x * y) * α(z) = 0` for
all homogeneous `x, y, z ∈ L`. -/
theorem leftHomLeibniz_homLieAdmissible_iff (𝒜 : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition 𝒜] {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsHomLieAdmissibleSuper 𝒜 mul α ↔
      ∀ (i j k : ZMod 2) (x y z : L), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        koszulSign i k • mul (mul x y) (α z) + koszulSign j i • mul (mul y z) (α x) +
          koszulSign k j • mul (mul z x) (α y) = 0 :=
  h.isHomLieAdmissibleSuper_iff

/-- **Proposition 3.3 `(i)`** (Eq. (12)): in a left Hom-Leibniz
superalgebra, `(x * y + (-1)^{|x||y|} y * x) * α(z) = 0` for homogeneous `x, y` and all `z`. -/
theorem leftHomLeibniz_symm_mul_alpha {𝒜 : ZMod 2 → Submodule R L}
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    mul (mul x y + koszulSign i j • mul y x) (α z) = 0 :=
  h.mul_add_swap_mul_alpha hx hy z

/-- **Proposition 3.3 `(ii)`** (Eq. (13)): in a left Hom-Leibniz
superalgebra, `α(x) * [y, z] = [x * y, α(z)] + (-1)^{|x||y|} [α(y), x * z]` for homogeneous
`x, y` and all `z`. -/
theorem leftHomLeibniz_alpha_mul_superComm {𝒜 : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition 𝒜] {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    mul (α x) (unnormSuperComm 𝒜 mul y z) =
      unnormSuperComm 𝒜 mul (mul x y) (α z) +
        koszulSign i j • unnormSuperComm 𝒜 mul (α y) (mul x z) :=
  h.alpha_mul_unnormSuperComm hx hy z

/-- **Remark 3.4**: when restricted to purely even elements (`purelyEvenGrading R L`),
Proposition 3.3 recovers the two characteristic identities of ordinary left Hom-Leibniz
algebras (Issa 2013, Proposition 3.1). -/
theorem purelyEven_homLeibniz_identities {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R L) mul α) (x y z : L) :
    mul (mul x y + mul y x) (α z) = 0 ∧
      mul (α x) (mul y z - mul z y) =
        (mul (mul x y) (α z) - mul (α z) (mul x y)) +
          (mul (α y) (mul x z) - mul (mul x z) (α y)) := by
  have hx := mem_purelyEvenGrading_zero R L x
  have hy := mem_purelyEvenGrading_zero R L y
  have hz := mem_purelyEvenGrading_zero R L z
  have h1 := leftHomLeibniz_symm_mul_alpha h hx hy z
  rw [koszulSign_zero_left, one_smul] at h1
  have h2 := leftHomLeibniz_alpha_mul_superComm h hx hy z
  rw [koszulSign_zero_left, one_smul,
    unnormSuperComm_apply_of_mem (purelyEvenGrading R L) mul hy hz,
    unnormSuperComm_apply_of_mem (purelyEvenGrading R L) mul
      (h.mul_mem hx hy) (h.alpha_mem hz),
    unnormSuperComm_apply_of_mem (purelyEvenGrading R L) mul
      (h.alpha_mem hy) (h.mul_mem hx hz)] at h2
  simp only [koszulSign_zero_left, one_smul, zero_add] at h2
  exact ⟨h1, h2⟩

end Section3

/-! ### Concrete counterexample for the missing `(-1)^{|x||z|}` sign in `main.tex:181,256` -/

section ErratumCounterexample

/-- Even subspace of `Fin 6 → ℚ` spanned by `e₀, e₁, e₅` (coordinates `0, 1, 5`). -/
def erratumEven : Submodule ℚ (Fin 6 → ℚ) where
  carrier := {x | x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  smul_mem' r {x} hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩

/-- Odd subspace of `Fin 6 → ℚ` spanned by `e₂, e₃, e₄` (coordinates `2, 3, 4`). -/
def erratumOdd : Submodule ℚ (Fin 6 → ℚ) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0 ∧ x 5 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  smul_mem' r {x} hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩

/-- The `(3|3)`-grading on `Fin 6 → ℚ`. -/
def erratumGrading : ZMod 2 → Submodule ℚ (Fin 6 → ℚ)
  | 0 => erratumEven
  | 1 => erratumOdd

private lemma erratum_e0_mem : (Pi.single 0 1 : Fin 6 → ℚ) ∈ erratumGrading 0 := by
  change (Pi.single 0 (1 : ℚ) : Fin 6 → ℚ) 2 = 0 ∧ _
  simp

private lemma erratum_e2_mem : (Pi.single 2 1 : Fin 6 → ℚ) ∈ erratumGrading 1 := by
  change (Pi.single 2 (1 : ℚ) : Fin 6 → ℚ) 0 = 0 ∧ _
  simp

private lemma erratum_e4_mem : (Pi.single 4 1 : Fin 6 → ℚ) ∈ erratumGrading 1 := by
  change (Pi.single 4 (1 : ℚ) : Fin 6 → ℚ) 0 = 0 ∧ _
  simp

private lemma erratum_zero_coords {x : Fin 6 → ℚ} (hx : x ∈ erratumGrading 0) :
    x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := hx

private lemma erratum_one_coords {x : Fin 6 → ℚ} (hx : x ∈ erratumGrading 1) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 5 = 0 := hx

/-- Bilinear multiplication on `Fin 6 → ℚ` defined by `e₀ * e₂ = e₃`, `e₂ * e₀ = -e₃`,
`e₃ * e₄ = e₁`, `e₂ * e₄ = e₅`, and `e₀ * e₅ = e₁`, with all other basis products zero. -/
def erratumMul : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y i ↦
      if i = 1 then x 3 * y 4 + x 0 * y 5
      else if i = 3 then x 0 * y 2 - x 2 * y 0
      else if i = 5 then x 2 * y 4
      else 0)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp] theorem erratumMul_apply (x y : Fin 6 → ℚ) (i : Fin 6) :
    erratumMul x y i =
      if i = 1 then x 3 * y 4 + x 0 * y 5
      else if i = 3 then x 0 * y 2 - x 2 * y 0
      else if i = 5 then x 2 * y 4
      else 0 := rfl

/-- Direct-sum decomposition linear map onto the even (`0, 1, 5`) and odd (`2, 3, 4`)
homogeneous components of `erratumGrading`. -/
def erratumDecompose : (Fin 6 → ℚ) →ₗ[ℚ] DirectSum (ZMod 2) fun i ↦ erratumGrading i where
  toFun x :=
    DirectSum.lof ℚ (ZMod 2) (fun i ↦ erratumGrading i) 0
      ⟨fun i : Fin 6 ↦ if i = 0 ∨ i = 1 ∨ i = 5 then x i else 0, by
        change (if (2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1 ∨ (2 : Fin 6) = 5 then x 2 else 0) = 0 ∧
          (if (3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1 ∨ (3 : Fin 6) = 5 then x 3 else 0) = 0 ∧
          (if (4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1 ∨ (4 : Fin 6) = 5 then x 4 else 0) = 0
        simp⟩ +
    DirectSum.lof ℚ (ZMod 2) (fun i ↦ erratumGrading i) 1
      ⟨fun i : Fin 6 ↦ if i = 2 ∨ i = 3 ∨ i = 4 then x i else 0, by
        change (if (0 : Fin 6) = 2 ∨ (0 : Fin 6) = 3 ∨ (0 : Fin 6) = 4 then x 0 else 0) = 0 ∧
          (if (1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3 ∨ (1 : Fin 6) = 4 then x 1 else 0) = 0 ∧
          (if (5 : Fin 6) = 2 ∨ (5 : Fin 6) = 3 ∨ (5 : Fin 6) = 4 then x 5 else 0) = 0
        simp⟩
  map_add' x y := by
    rw [← add_add_add_comm, ← map_add, ← map_add]
    congr 2 <;> exact Subtype.ext (by ext i; fin_cases i <;> simp)
  map_smul' r x := by
    rw [RingHom.id_apply, smul_add, ← map_smul, ← map_smul]
    congr 2 <;> exact Subtype.ext (by ext i; fin_cases i <;> simp)

/-- Direct-sum decomposition instance for `erratumGrading`. -/
@[instance_reducible]
def erratumGradingDecomp : DirectSum.Decomposition erratumGrading where
  decompose' := erratumDecompose
  left_inv x := by
    ext i
    simp only [erratumDecompose, LinearMap.coe_mk, AddHom.coe_mk, map_add, DirectSum.lof_eq_of,
      DirectSum.coeAddMonoidHom_of, Pi.add_apply]
    fin_cases i <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      rcases y with ⟨y, hy⟩
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rcases erratum_zero_coords hy with ⟨hy2, hy3, hy4⟩
        have hy0 : (fun j : Fin 6 ↦ if j = 0 ∨ j = 1 ∨ j = 5 then y j else 0) = y := by
          ext j; fin_cases j <;> simp [hy2, hy3, hy4]
        have hy1 : (fun j : Fin 6 ↦ if j = 2 ∨ j = 3 ∨ j = 4 then y j else 0) = 0 := by
          ext j; fin_cases j <;> simp [hy2, hy3, hy4]
        simp only [erratumDecompose, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of,
          DirectSum.coeAddMonoidHom_of]
        have h1 : (⟨fun j : Fin 6 ↦ if j = 2 ∨ j = 3 ∨ j = 4 then y j else 0, by
            change (if (0 : Fin 6) = 2 ∨ (0 : Fin 6) = 3 ∨ (0 : Fin 6) = 4 then y 0 else 0) = 0 ∧
              (if (1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3 ∨ (1 : Fin 6) = 4 then y 1 else 0) = 0 ∧
              (if (5 : Fin 6) = 2 ∨ (5 : Fin 6) = 3 ∨ (5 : Fin 6) = 4 then y 5 else 0) = 0
            simp⟩ : erratumGrading 1) = 0 := Subtype.ext hy1
        rw [h1, map_zero, add_zero]
        exact congrArg (DirectSum.of (fun j ↦ erratumGrading j) 0) (Subtype.ext hy0)
      · rcases erratum_one_coords hy with ⟨hy0, hy1, hy5⟩
        have hz : (fun j : Fin 6 ↦ if j = 0 ∨ j = 1 ∨ j = 5 then y j else 0) = 0 := by
          ext j; fin_cases j <;> simp [hy0, hy1, hy5]
        have ho : (fun j : Fin 6 ↦ if j = 2 ∨ j = 3 ∨ j = 4 then y j else 0) = y := by
          ext j; fin_cases j <;> simp [hy0, hy1, hy5]
        simp only [erratumDecompose, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of,
          DirectSum.coeAddMonoidHom_of]
        have h0 : (⟨fun j : Fin 6 ↦ if j = 0 ∨ j = 1 ∨ j = 5 then y j else 0, by
            change (if (2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1 ∨ (2 : Fin 6) = 5 then y 2 else 0) = 0 ∧
              (if (3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1 ∨ (3 : Fin 6) = 5 then y 3 else 0) = 0 ∧
              (if (4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1 ∨ (4 : Fin 6) = 5 then y 4 else 0) = 0
            simp⟩ : erratumGrading 0) = 0 := Subtype.ext hz
        rw [h0, map_zero, zero_add]
        exact congrArg (DirectSum.of (fun j ↦ erratumGrading j) 1) (Subtype.ext ho)
    | add d₁ d₂ ih₁ ih₂ =>
      simp only [map_add]
      rw [ih₁, ih₂]

/-- `(Fin 6 → ℚ, erratumGrading, erratumMul, LinearMap.id)` is a multiplicative left
Hom-Leibniz superalgebra. -/
theorem erratumMul_isLeftHomLeibnizSuperalgebra :
    IsLeftHomLeibnizSuperalgebra erratumGrading erratumMul LinearMap.id := by
  rw [isLeftHomLeibnizSuperalgebra_iff, isHomSuperalgebra_iff, isHomogeneousBilinearMap_iff]
  refine ⟨⟨fun i j x y hx hy ↦ ?_, TauCeti.LinearMap.isHomogeneous_id _, fun _ _ ↦ rfl⟩,
    fun i j x y z hx hy ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases erratum_zero_coords hx with ⟨hx2, hx3, hx4⟩
      rcases erratum_zero_coords hy with ⟨hy2, hy3, hy4⟩
      rw [add_zero]
      exact ⟨rfl, by simp [hx2, hy2], rfl⟩
    · rcases erratum_zero_coords hx with ⟨hx2, hx3, hx4⟩
      rcases erratum_one_coords hy with ⟨hy0, hy1, hy5⟩
      rw [zero_add]
      exact ⟨rfl, by simp [hx3, hy5], by simp [hx2]⟩
    · rcases erratum_one_coords hx with ⟨hx0, hx1, hx5⟩
      rcases erratum_zero_coords hy with ⟨hy2, hy3, hy4⟩
      rw [add_zero]
      exact ⟨rfl, by simp [hx0, hy4], by simp [hy4]⟩
    · rcases erratum_one_coords hx with ⟨hx0, hx1, hx5⟩
      rcases erratum_one_coords hy with ⟨hy0, hy1, hy5⟩
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]
      exact ⟨rfl, by simp [hx0, hy0], rfl⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases erratum_zero_coords hx with ⟨hx2, hx3, hx4⟩
      rcases erratum_zero_coords hy with ⟨hy2, hy3, hy4⟩
      ext k; fin_cases k <;> simp [hx2, hx3, hy2, hy3]
    · rcases erratum_zero_coords hx with ⟨hx2, hx3, hx4⟩
      rcases erratum_one_coords hy with ⟨hy0, hy1, hy5⟩
      ext k; fin_cases k <;> simp [hx2, hx3, hy0]; ring
    · rcases erratum_one_coords hx with ⟨hx0, hx1, hx5⟩
      rcases erratum_zero_coords hy with ⟨hy2, hy3, hy4⟩
      ext k; fin_cases k <;> simp [hx0, hy2, hy3]; ring
    · rcases erratum_one_coords hx with ⟨hx0, hx1, hx5⟩
      rcases erratum_one_coords hy with ⟨hy0, hy1, hy5⟩
      ext k; fin_cases k <;> simp [hx0, hy0]

/-- **Counterexample** for `main.tex:181` (Eq. (8)) and `main.tex:256` (Eq. (11)):
on the multiplicative left Hom-Leibniz superalgebra
`(Fin 6 → ℚ, erratumGrading, erratumMul, LinearMap.id)`, taking homogeneous elements
`x = e₂ ∈ erratumGrading 1`, `y = e₀ ∈ erratumGrading 0`, and `z = e₄ ∈ erratumGrading 1`, we
have `J_α(x, y, z) = -e₁` whereas `↺_{(x,y,z)} (-1)^{|x||z|} (x * y) * α(z) = e₁`, so the
unscaled equality `J_α(x, y, z) = ↺_{(x,y,z)} (-1)^{|x||z|} (x * y) * α(z)` is false
(`-e₁ ≠ e₁`). -/
theorem erratum_missing_koszul_sign_counterexample :
    let _ := erratumGradingDecomp
    let idMap : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) := LinearMap.id
    let x : Fin 6 → ℚ := Pi.single 2 1
    let y : Fin 6 → ℚ := Pi.single 0 1
    let z : Fin 6 → ℚ := Pi.single 4 1
    IsLeftHomLeibnizSuperalgebra erratumGrading erratumMul idMap ∧
      x ∈ erratumGrading 1 ∧ y ∈ erratumGrading 0 ∧ z ∈ erratumGrading 1 ∧
      homSuperJacobianHom 1 0 1
          (unnormSuperComm (R := ℚ) erratumGrading erratumMul) idMap x y z ≠
        koszulSign 1 1 • erratumMul (erratumMul x y) (idMap z) +
          koszulSign 0 1 • erratumMul (erratumMul y z) (idMap x) +
          koszulSign 1 0 • erratumMul (erratumMul z x) (idMap y) := by
  let _ := erratumGradingDecomp
  refine ⟨erratumMul_isLeftHomLeibnizSuperalgebra, erratum_e2_mem, erratum_e0_mem,
    erratum_e4_mem, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp only [homSuperJacobianHom_apply, LinearMap.id_apply] at h1
  rw [unnormSuperComm_apply_of_mem (R := ℚ) erratumGrading erratumMul
      erratum_e2_mem erratum_e0_mem,
    unnormSuperComm_apply_of_mem (R := ℚ) erratumGrading erratumMul
      erratum_e0_mem erratum_e4_mem,
    unnormSuperComm_apply_of_mem (R := ℚ) erratumGrading erratumMul
      erratum_e4_mem erratum_e2_mem] at h1
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h_e20 : erratumMul (Pi.single 2 1) (Pi.single 0 1) ∈ erratumGrading (1 + 0) :=
    erratumMul_isLeftHomLeibnizSuperalgebra.mul_mem erratum_e2_mem erratum_e0_mem
  have h_e02 : erratumMul (Pi.single 0 1) (Pi.single 2 1) ∈ erratumGrading (0 + 1) :=
    erratumMul_isLeftHomLeibnizSuperalgebra.mul_mem erratum_e0_mem erratum_e2_mem
  have h_e04 : erratumMul (Pi.single 0 1) (Pi.single 4 1) ∈ erratumGrading (0 + 1) :=
    erratumMul_isLeftHomLeibnizSuperalgebra.mul_mem erratum_e0_mem erratum_e4_mem
  have h_e40 : erratumMul (Pi.single 4 1) (Pi.single 0 1) ∈ erratumGrading (1 + 0) :=
    erratumMul_isLeftHomLeibnizSuperalgebra.mul_mem erratum_e4_mem erratum_e0_mem
  have h_e42 : erratumMul (Pi.single 4 1) (Pi.single 2 1) ∈ erratumGrading (1 + 1) :=
    erratumMul_isLeftHomLeibnizSuperalgebra.mul_mem erratum_e4_mem erratum_e2_mem
  have h_e24 : erratumMul (Pi.single 2 1) (Pi.single 4 1) ∈ erratumGrading (1 + 1) :=
    erratumMul_isLeftHomLeibnizSuperalgebra.mul_mem erratum_e2_mem erratum_e4_mem
  have h_br1 : erratumMul (Pi.single 2 1) (Pi.single 0 1) -
      koszulSign 1 0 • erratumMul (Pi.single 0 1) (Pi.single 2 1) ∈ erratumGrading 1 := by
    rw [show (1 : ZMod 2) = 1 + 0 by decide]
    exact sub_mem h_e20 (Submodule.smul_mem _ _ h_e02)
  have h_br2 : erratumMul (Pi.single 0 1) (Pi.single 4 1) -
      koszulSign 0 1 • erratumMul (Pi.single 4 1) (Pi.single 0 1) ∈ erratumGrading 1 := by
    rw [show (1 : ZMod 2) = 0 + 1 by decide]
    exact sub_mem h_e04 (Submodule.smul_mem _ _ h_e40)
  have h_br3 : erratumMul (Pi.single 4 1) (Pi.single 2 1) -
      koszulSign 1 1 • erratumMul (Pi.single 2 1) (Pi.single 4 1) ∈ erratumGrading 0 := by
    rw [← h11]
    exact sub_mem h_e42 (Submodule.smul_mem _ _ h_e24)
  rw [unnormSuperComm_apply_of_mem (R := ℚ) erratumGrading erratumMul
      h_br1 erratum_e4_mem,
    unnormSuperComm_apply_of_mem (R := ℚ) erratumGrading erratumMul
      h_br2 erratum_e2_mem,
    unnormSuperComm_apply_of_mem (R := ℚ) erratumGrading erratumMul
      h_br3 erratum_e0_mem] at h1
  simp only [Pi.add_apply, Pi.sub_apply, erratumMul_apply, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_sub, add_zero, zero_add,
    Units.smul_def, zsmul_eq_mul] at h1
  rw [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one] at h1
  norm_num at h1

end ErratumCounterexample

end Papers.arxiv_1805_04998

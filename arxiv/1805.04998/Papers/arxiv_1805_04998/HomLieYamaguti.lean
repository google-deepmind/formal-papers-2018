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

public import Papers.arxiv_1805_04998.Characterizations

/-!
# Hom-Lie-Yamaguti Superalgebra Structure on Left Hom-Leibniz Superalgebras

Formalization of Section 4 of Donatien Gaparayi, Sylvain Attan, and A. Nourou Issa,
*On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras* (`arXiv:1805.04998v1`).

## Main declarations

- `Papers.arxiv_1805_04998.leftTranslation`,
  `Papers.arxiv_1805_04998.leftTranslation_leibniz`,
  `Papers.arxiv_1805_04998.leftTranslation_superComm`: left translation operators
  `Λ_a b := a * b` and their twisted derivation identities (Eqs. (14)–(15)).
- `Papers.arxiv_1805_04998.yamagutiAssociatorDiff`,
  `Papers.arxiv_1805_04998.yamagutiAssociatorDiff_eq_yamagutiTernary`,
  `Papers.arxiv_1805_04998.superComm_mul_alpha_eq_neg_two_yamagutiTernary`,
  `Papers.arxiv_1805_04998.yamagutiTernary_eq_neg_half_superComm`: the Yamaguti ternary
  operation `{x, y, z} := (-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z)` and its equivalent
  formulations `-(x * y) * α(z)` and `-⅟2 [x, y] * α(z)` (Eqs. (16)–(19)).
- `Papers.arxiv_1805_04998.shly1_shly2_of_leftHomLeibniz`,
  `Papers.arxiv_1805_04998.shly3_shly4_of_leftHomLeibniz`, and
  `Papers.arxiv_1805_04998.shly5_of_leftHomLeibniz` through
  `Papers.arxiv_1805_04998.shly8_of_leftHomLeibniz`: verification of each defining identity
  `(SHLY1)`–`(SHLY8)` of a Hom-Lie-Yamaguti superalgebra.
- `Papers.arxiv_1805_04998.leftHomLeibniz_has_homLieYamagutiSuperalgebra`: Theorem 4.1, showing
  that every multiplicative left Hom-Leibniz superalgebra `(L, 𝒜, mul, α)` carries a canonical
  Hom-Lie-Yamaguti superalgebra structure `(L, 𝒜, [·,·], {·,·,·}, α)`.
- `Papers.arxiv_1805_04998.witness_isHomLieYamagutiSuperalgebra`: non-degenerate `(1|2)`-graded
  instantiation over any nontrivial torsion-free commutative ring `R` with non-identity twisting
  `α ≠ id`, non-zero supercommutator, non-zero Hom-associator, and non-zero Yamaguti bracket.
- `Papers.arxiv_1805_04998.erratum_tlsr2_missing_koszul_sign_counterexample`: compiling
  counterexample showing that Eq. (16) (`main.tex:345`) requires the Koszul
  sign `(-1)^{|x||y|}` on `as_α(y, x, z)` when `|x| = |y| = 1`.

## Source correspondence

- `main.tex` (`arXiv:1805.04998v1`):
  Section 4 (Eqs. (14)–(19) and Theorem 4.1).

## Formalization Notes

- Eq. (16) (`main.tex:345`) writes `{x, y, z} := as_α(y, x, z) - as_α(x, y, z)`
  without the `(-1)^{|x||y|}` Koszul sign on `as_α(y, x, z)`. Here `yamagutiAssociatorDiff`
  includes `koszulSign i j`, and `erratum_tlsr2_missing_koszul_sign_counterexample` refutes the
  unsigned formula on `witnessGrading ℚ` (see `Papers/arxiv_1805_04998/README.md`,
  `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1805_04998

open _root_.Superalgebra PaperLib.Superalgebra PaperLib.HomSuperalgebra

section Section4
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Left translation operator `Λ_a : L →ₗ[R] L`, `Λ_a b = a * b` (Section 4). -/
def leftTranslation (mul : L →ₗ[R] L →ₗ[R] L) (a : L) : L →ₗ[R] L := mul a

@[simp, grind =] theorem leftTranslation_apply (mul : L →ₗ[R] L →ₗ[R] L) (a b : L) :
    leftTranslation mul a b = mul a b := rfl

/-- Left translation restatement of the left Hom-Leibniz identity:
`Λ_{α(x)}(y * z) = (Λ_x y) * α(z) + (-1)^{|x||y|} α(y) * (Λ_x z)`
(Eq. (14)). -/
theorem leftTranslation_leibniz {𝒜 : ZMod 2 → Submodule R L}
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    leftTranslation mul (α x) (mul y z) =
      mul (leftTranslation mul x y) (α z) +
        koszulSign i j • mul (α y) (leftTranslation mul x z) :=
  h.leibniz z hx hy

/-- Left translation twisted derivation of the supercommutator:
`Λ_{α(x)}[y, z] = [Λ_x y, α(z)] + (-1)^{|x||y|} [α(y), Λ_x z]`
(Eq. (15)). -/
theorem leftTranslation_superComm {𝒜 : ZMod 2 → Submodule R L} [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    leftTranslation mul (α x) (unnormSuperComm 𝒜 mul y z) =
      unnormSuperComm 𝒜 mul (leftTranslation mul x y) (α z) +
        koszulSign i j • unnormSuperComm 𝒜 mul (α y) (leftTranslation mul x z) :=
  h.alpha_mul_unnormSuperComm hx hy z

/-- The graded Hom-associator difference
`(-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z)` on homogeneous `x ∈ 𝒜 i`, `y ∈ 𝒜 j`
(Eq. (16)). -/
def yamagutiAssociatorDiff (i j : ZMod 2) (mul : L →ₗ[R] L →ₗ[R] L) (α : L →ₗ[R] L)
    (x y z : L) : L :=
  koszulSign i j • homAssociator mul α y x z - homAssociator mul α x y z

@[simp, grind =] theorem yamagutiAssociatorDiff_apply (i j : ZMod 2)
    (mul : L →ₗ[R] L →ₗ[R] L) (α : L →ₗ[R] L) (x y z : L) :
    yamagutiAssociatorDiff i j mul α x y z =
      koszulSign i j • homAssociator mul α y x z - homAssociator mul α x y z := rfl

/-- On homogeneous `x ∈ 𝒜 i`, `y ∈ 𝒜 j` in a left Hom-Leibniz superalgebra,
`(-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z) = -(x * y) * α(z) = yamagutiTernary mul α x y z`
(Eq. (17)). -/
theorem yamagutiAssociatorDiff_eq_yamagutiTernary {𝒜 : ZMod 2 → Submodule R L}
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    yamagutiAssociatorDiff i j mul α x y z = yamagutiTernary mul α x y z :=
  (h.yamagutiTernary_eq_homAssociator_sub hx hy z).symm

/-- In a left Hom-Leibniz superalgebra,
`[x, y] * α(z) = 2 • ((x * y) * α(z)) = -(2 • yamagutiTernary mul α x y z)`
(Eq. (18)). -/
theorem superComm_mul_alpha_eq_neg_two_yamagutiTernary {𝒜 : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition 𝒜] {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    mul (unnormSuperComm 𝒜 mul x y) (α z) = (2 : R) • mul (mul x y) (α z) ∧
      mul (unnormSuperComm 𝒜 mul x y) (α z) = -((2 : R) • yamagutiTernary mul α x y z) := by
  refine ⟨h.unnormSuperComm_mul_alpha hx hy z, ?_⟩
  rw [h.unnormSuperComm_mul_alpha hx hy z, yamagutiTernary_apply, smul_neg, neg_neg]

/-- When `2` is invertible in `R`, `yamagutiTernary mul α x y z = -⅟2 • ([x, y] * α(z))`
(Eq. (19)). -/
theorem yamagutiTernary_eq_neg_half_superComm {𝒜 : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition 𝒜] (h2 : Invertible (2 : R))
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    yamagutiTernary mul α x y z = -⅟(2 : R) • mul (unnormSuperComm 𝒜 mul x y) (α z) :=
  let _ := h2
  h.yamagutiTernary_eq_neg_half_unnormSuperComm hx hy z

/-- Verification of `(SHLY1)` and `(SHLY2)` (multiplicativity of `[·,·]` and `{·,·,·}` with
respect to `α`) for the induced binary-ternary structure on a left Hom-Leibniz superalgebra. -/
theorem shly1_shly2_of_leftHomLeibniz (𝒜 : ZMod 2 → Submodule R L) [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsBinaryTernaryHomSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul)
      (yamagutiTernary mul α) α :=
  ⟨h.toIsHomSuperalgebra.isHomSuperalgebra_unnormSuperComm 𝒜,
    h.toIsHomSuperalgebra.isTernaryHomSuperalgebra_yamagutiTernary⟩

/-- Verification of `(SHLY3)` and `(SHLY4)` (graded skew-symmetry of `[x, y]` and of
`{x, y, z}` in `x, y`). -/
theorem shly3_shly4_of_leftHomLeibniz (𝒜 : ZMod 2 → Submodule R L) [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsSuperSkewBilin 𝒜 (unnormSuperComm 𝒜 mul) ∧
      IsHomTernarySkewFirstTwo 𝒜 (yamagutiTernary mul α) :=
  ⟨isSuperSkewBilin_unnormSuperComm 𝒜 mul, h.isHomLieYamagutiSuperalgebra.tern_skew⟩

/-- Verification of `(SHLY5)` (`↺_{(x,y,z)} (-1)^{|x||z|} ([[x,y], α(z)] + {x,y,z}) = 0`). -/
theorem shly5_of_leftHomLeibniz {𝒜 : ZMod 2 → Submodule R L} [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k •
        (unnormSuperComm 𝒜 mul (unnormSuperComm 𝒜 mul x y) (α z) +
          yamagutiTernary mul α x y z) +
      koszulSign j i •
        (unnormSuperComm 𝒜 mul (unnormSuperComm 𝒜 mul y z) (α x) +
          yamagutiTernary mul α y z x) +
      koszulSign k j •
        (unnormSuperComm 𝒜 mul (unnormSuperComm 𝒜 mul z x) (α y) +
          yamagutiTernary mul α z x y) = 0 :=
  h.isHomLieYamagutiSuperalgebra.shly5 hx hy hz

/-- Verification of `(SHLY6)` (`↺_{(x,y,z)} (-1)^{|x||z|} {[x, y], α(z), α(u)} = 0`). -/
theorem shly6_of_leftHomLeibniz {𝒜 : ZMod 2 → Submodule R L} [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k : ZMod 2} {x y z : L} (u : L)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • yamagutiTernary mul α (unnormSuperComm 𝒜 mul x y) (α z) (α u) +
      koszulSign j i • yamagutiTernary mul α (unnormSuperComm 𝒜 mul y z) (α x) (α u) +
      koszulSign k j • yamagutiTernary mul α (unnormSuperComm 𝒜 mul z x) (α y) (α u) = 0 :=
  h.isHomLieYamagutiSuperalgebra.shly6 u hx hy hz

/-- Verification of `(SHLY7)` (`{α(x), α(y), [u, v]} = [{x, y, u}, α²(v)] +
(-1)^{|u|(|x|+|y|)} [α²(u), {x, y, v}]`). -/
theorem shly7_of_leftHomLeibniz {𝒜 : ZMod 2 → Submodule R L} [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k : ZMod 2} {x y u : L} (v : L)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hu : u ∈ 𝒜 k) :
    yamagutiTernary mul α (α x) (α y) (unnormSuperComm 𝒜 mul u v) =
      unnormSuperComm 𝒜 mul (yamagutiTernary mul α x y u) (α (α v)) +
        koszulSign k (i + j) •
          unnormSuperComm 𝒜 mul (α (α u)) (yamagutiTernary mul α x y v) :=
  h.isHomLieYamagutiSuperalgebra.shly7 v hx hy hu

/-- Verification of `(SHLY8)` (the fundamental ternary Hom-Lie-Yamaguti superidentity). -/
theorem shly8_of_leftHomLeibniz {𝒜 : ZMod 2 → Submodule R L} [DirectSum.Decomposition 𝒜]
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k l : ZMod 2} {x y u v : L} (w : L)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hu : u ∈ 𝒜 k) (hv : v ∈ 𝒜 l) :
    yamagutiTernary mul α (α (α x)) (α (α y)) (yamagutiTernary mul α u v w) =
      yamagutiTernary mul α (yamagutiTernary mul α x y u) (α (α v)) (α (α w)) +
        koszulSign k (i + j) •
          yamagutiTernary mul α (α (α u)) (yamagutiTernary mul α x y v) (α (α w)) +
        koszulSign (i + j) (k + l) •
          yamagutiTernary mul α (α (α u)) (α (α v)) (yamagutiTernary mul α x y w) :=
  h.isHomLieYamagutiSuperalgebra.shly8 w hx hy hu hv

/-- **Theorem 4.1** (`main.tex:331-333`): every multiplicative left Hom-Leibniz superalgebra
`(L, 𝒜, mul, α)` carries a natural Hom-Lie-Yamaguti superalgebra structure with binary
supercommutator `[x, y] = x * y - (-1)^{|x||y|} y * x` and ternary bracket
`{x, y, z} = -(x * y) * α(z)` (equal on homogeneous pairs to
`(-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z)`). -/
theorem leftHomLeibniz_has_homLieYamagutiSuperalgebra (𝒜 : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition 𝒜] {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsHomLieYamagutiSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) (yamagutiTernary mul α) α :=
  h.isHomLieYamagutiSuperalgebra

end Section4

/-! ### Concrete non-degenerate `(1|2)`-graded witness over any commutative ring `R` -/

section ConcreteWitness
variable (R : Type*) [CommRing R]

/-- Even subspace of `Fin 3 → R` (coordinate `0`, basis element `z`). -/
def witnessEven : Submodule R (Fin 3 → R) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  smul_mem' r {v} hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Odd subspace of `Fin 3 → R` (coordinates `1, 2`, basis elements `x, y`). -/
def witnessOdd : Submodule R (Fin 3 → R) where
  carrier := {v | v 0 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by change u 0 + v 0 = 0; rw [hu, hv, add_zero]
  smul_mem' r {v} hv := by change r * v 0 = 0; rw [hv, mul_zero]

/-- The `(1|2)`-grading on `Fin 3 → R` assigning parity `0` to coordinate `0` (`z`) and parity
`1` to coordinates `1, 2` (`x, y`). -/
def witnessGrading : ZMod 2 → Submodule R (Fin 3 → R)
  | 0 => witnessEven R
  | 1 => witnessOdd R

private lemma witness_z_mem : (Pi.single 0 1 : Fin 3 → R) ∈ witnessGrading R 0 := by
  change (Pi.single 0 (1 : R) : Fin 3 → R) 1 = 0 ∧ _
  simp

private lemma witness_x_mem : (Pi.single 1 1 : Fin 3 → R) ∈ witnessGrading R 1 := by
  change (Pi.single 1 (1 : R) : Fin 3 → R) 0 = 0
  simp

private lemma witness_y_mem : (Pi.single 2 1 : Fin 3 → R) ∈ witnessGrading R 1 := by
  change (Pi.single 2 (1 : R) : Fin 3 → R) 0 = 0
  simp

private lemma witnessGrading_zero_coord12 {v : Fin 3 → R} (hv : v ∈ witnessGrading R 0) :
    v 1 = 0 ∧ v 2 = 0 := hv

private lemma witnessGrading_one_coord0 {v : Fin 3 → R} (hv : v ∈ witnessGrading R 1) :
    v 0 = 0 := hv

/-- Linear projection decomposing `Fin 3 → R` into even and odd summands. -/
def witnessDecompose : (Fin 3 → R) →ₗ[R] DirectSum (ZMod 2) fun i ↦ witnessGrading R i where
  toFun v :=
    DirectSum.lof R (ZMod 2) (fun i ↦ witnessGrading R i) 0
      ⟨fun i : Fin 3 ↦ if i = 0 then v 0 else 0, by
        change (if (1 : Fin 3) = 0 then v 0 else 0) = 0 ∧
          (if (2 : Fin 3) = 0 then v 0 else 0) = 0
        simp⟩ +
    DirectSum.lof R (ZMod 2) (fun i ↦ witnessGrading R i) 1
      ⟨fun i : Fin 3 ↦ if i = 0 then 0 else v i, by
        change (if (0 : Fin 3) = 0 then 0 else v 0) = 0
        simp⟩
  map_add' u v := by
    rw [← add_add_add_comm, ← map_add, ← map_add]
    congr 2 <;> exact Subtype.ext (by ext i; fin_cases i <;> simp)
  map_smul' r v := by
    rw [RingHom.id_apply, smul_add, ← map_smul, ← map_smul]
    congr 2 <;> exact Subtype.ext (by ext i; fin_cases i <;> simp)

/-- Direct-sum decomposition instance for `witnessGrading R`. -/
@[instance_reducible]
def witnessDecomp : DirectSum.Decomposition (witnessGrading R) where
  decompose' := witnessDecompose R
  left_inv v := by
    ext i
    simp only [witnessDecompose, LinearMap.coe_mk, AddHom.coe_mk, map_add, DirectSum.lof_eq_of,
      DirectSum.coeAddMonoidHom_of, Pi.add_apply]
    fin_cases i <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i v =>
      rcases v with ⟨v, hv⟩
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rcases witnessGrading_zero_coord12 R hv with ⟨hv1, hv2⟩
        have hv0 : (fun j : Fin 3 ↦ if j = 0 then v 0 else (0 : R)) = v := by
          ext j; fin_cases j <;> simp [hv1, hv2]
        have hv12 : (fun j : Fin 3 ↦ if j = 0 then (0 : R) else v j) = 0 := by
          ext j; fin_cases j <;> simp [hv1, hv2]
        simp only [witnessDecompose, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of,
          DirectSum.coeAddMonoidHom_of]
        have h1 : (⟨fun j : Fin 3 ↦ if j = 0 then (0 : R) else v j, by
            change (if (0 : Fin 3) = 0 then (0 : R) else v 0) = 0; simp⟩ :
            witnessGrading R 1) = 0 := Subtype.ext hv12
        rw [h1, map_zero, add_zero]
        exact congrArg (DirectSum.of (fun j ↦ witnessGrading R j) 0) (Subtype.ext hv0)
      · have hv0 := witnessGrading_one_coord0 R hv
        have hz : (fun j : Fin 3 ↦ if j = 0 then v 0 else (0 : R)) = 0 := by
          ext j; fin_cases j <;> simp [hv0]
        have ho : (fun j : Fin 3 ↦ if j = 0 then (0 : R) else v j) = v := by
          ext j; fin_cases j <;> simp [hv0]
        simp only [witnessDecompose, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of,
          DirectSum.coeAddMonoidHom_of]
        have h0 : (⟨fun j : Fin 3 ↦ if j = 0 then v 0 else 0, by
            change (if (1 : Fin 3) = 0 then v 0 else 0) = 0 ∧
              (if (2 : Fin 3) = 0 then v 0 else 0) = 0
            simp⟩ : witnessGrading R 0) = 0 := Subtype.ext hz
        rw [h0, map_zero, zero_add]
        exact congrArg (DirectSum.of (fun j ↦ witnessGrading R j) 1) (Subtype.ext ho)
    | add d₁ d₂ ih₁ ih₂ =>
      simp only [map_add]
      rw [ih₁, ih₂]

/-- Bilinear multiplication on `Fin 3 → R` given by `x * x = z`, `z * x = 2 • y`, and `x * z = y`,
with all other basis products zero. -/
def witnessMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun u v i ↦
      if i = 0 then u 1 * v 1 else if i = 2 then 2 * (u 0 * v 1) + u 1 * v 0 else 0)
    (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r u v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r u v ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp] theorem witnessMul_apply (u v : Fin 3 → R) (i : Fin 3) :
    witnessMul R u v i =
      if i = 0 then u 1 * v 1 else if i = 2 then 2 * (u 0 * v 1) + u 1 * v 0 else 0 := rfl

/-- Parity involution `α(z) = z`, `α(x) = -x`, `α(y) = -y` on `Fin 3 → R`. -/
def witnessAlpha : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun u i := if i = 0 then u 0 else -u i
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp

@[simp] theorem witnessAlpha_apply (u : Fin 3 → R) (i : Fin 3) :
    witnessAlpha R u i = if i = 0 then u 0 else -u i := rfl

/-- `(Fin 3 → R, witnessGrading R, witnessMul R, witnessAlpha R)` is a multiplicative left
Hom-Leibniz superalgebra over any commutative ring `R`. -/
theorem witnessMul_isLeftHomLeibnizSuperalgebra :
    IsLeftHomLeibnizSuperalgebra (witnessGrading R) (witnessMul R) (witnessAlpha R) := by
  rw [isLeftHomLeibnizSuperalgebra_iff, isHomSuperalgebra_iff, isHomogeneousBilinearMap_iff]
  refine ⟨⟨fun i j u v hu hv ↦ ?_, TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦ ?_,
      fun u v ↦ ?_⟩, fun i j u v w hu hv ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases witnessGrading_zero_coord12 R hu with ⟨hu1, hu2⟩
      rcases witnessGrading_zero_coord12 R hv with ⟨hv1, hv2⟩
      rw [add_zero]
      exact ⟨rfl, by simp [hu1, hv1]⟩
    · rcases witnessGrading_zero_coord12 R hu with ⟨hu1, hu2⟩
      have hv0 := witnessGrading_one_coord0 R hv
      rw [zero_add]
      change ((witnessMul R) u v) 0 = 0
      simp [hu1]
    · have hu0 := witnessGrading_one_coord0 R hu
      rcases witnessGrading_zero_coord12 R hv with ⟨hv1, hv2⟩
      rw [add_zero]
      change ((witnessMul R) u v) 0 = 0
      simp [hv1]
    · have hu0 := witnessGrading_one_coord0 R hu
      have hv0 := witnessGrading_one_coord0 R hv
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]
      exact ⟨rfl, by simp [hu0, hv0]⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases witnessGrading_zero_coord12 R hu with ⟨hu1, hu2⟩
      rw [add_zero]
      exact ⟨by simp [hu1], by simp [hu2]⟩
    · have hu0 := witnessGrading_one_coord0 R hu
      rw [add_zero]
      change (witnessAlpha R u) 0 = 0
      simp [hu0]
  · ext k
    fin_cases k <;> simp; ring
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases witnessGrading_zero_coord12 R hu with ⟨hu1, hu2⟩
      rcases witnessGrading_zero_coord12 R hv with ⟨hv1, hv2⟩
      ext k; fin_cases k <;> simp [hu1, hv1]
    · rcases witnessGrading_zero_coord12 R hu with ⟨hu1, hu2⟩
      have hv0 := witnessGrading_one_coord0 R hv
      ext k; fin_cases k <;> simp [hu1, hv0]
    · have hu0 := witnessGrading_one_coord0 R hu
      rcases witnessGrading_zero_coord12 R hv with ⟨hv1, hv2⟩
      ext k; fin_cases k <;> simp [hu0, hv1]
    · have hu0 := witnessGrading_one_coord0 R hu
      have hv0 := witnessGrading_one_coord0 R hv
      ext k; fin_cases k <;> simp [hu0, hv0]; ring

/-- **Joint non-vacuity and non-degeneracy witness** for Theorem 4.1 over any nontrivial
torsion-free commutative ring `R`: `(Fin 3 → R, witnessGrading R, witnessMul R, witnessAlpha R)`
is a multiplicative left Hom-Leibniz superalgebra inducing a Hom-Lie-Yamaguti superalgebra with
non-identity twisting `α ≠ id`, non-zero supercommutator `[z, x] = y ≠ 0`, non-zero
Hom-associator `as_α(x, x, x) = -y ≠ 0`, and non-zero Yamaguti ternary bracket
`{x, x, x} = 2 • y ≠ 0`. -/
theorem witness_isHomLieYamagutiSuperalgebra [IsAddTorsionFree R] [Nontrivial R] :
    let d := witnessDecomp R
    let z : Fin 3 → R := Pi.single 0 1
    let x : Fin 3 → R := Pi.single 1 1
    let y : Fin 3 → R := Pi.single 2 1
    IsLeftHomLeibnizSuperalgebra (witnessGrading R) (witnessMul R) (witnessAlpha R) ∧
      @IsHomLieYamagutiSuperalgebra R (Fin 3 → R) _ _ _ (witnessGrading R)
        (@unnormSuperComm R (Fin 3 → R) _ _ _ (witnessGrading R) d (witnessMul R))
        (yamagutiTernary (witnessMul R) (witnessAlpha R)) (witnessAlpha R) ∧
      witnessAlpha R x ≠ x ∧
      @unnormSuperComm R (Fin 3 → R) _ _ _ (witnessGrading R) d (witnessMul R) z x = y ∧
      homAssociator (witnessMul R) (witnessAlpha R) x x x = -y ∧
      yamagutiTernary (witnessMul R) (witnessAlpha R) x x x = (2 : R) • y ∧
      y ≠ 0 := by
  let d := witnessDecomp R
  refine ⟨witnessMul_isLeftHomLeibnizSuperalgebra R,
    @leftHomLeibniz_has_homLieYamagutiSuperalgebra R (Fin 3 → R) _ _ _ (witnessGrading R) d
      (witnessMul R) (witnessAlpha R) (witnessMul_isLeftHomLeibnizSuperalgebra R),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp only [witnessAlpha_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h1
    exact one_ne_zero (neg_eq_self.mp h1)
  · rw [@unnormSuperComm_apply_of_mem R (Fin 3 → R) _ _ _ (witnessGrading R) d
      (witnessMul R) 0 1 _ _ (witness_z_mem R) (witness_x_mem R)]
    ext k
    fin_cases k <;> simp; ring
  · ext k
    fin_cases k <;> simp; ring
  · ext k
    fin_cases k <;> simp
  · intro h
    have h2 : (Pi.single 2 (1 : R) : Fin 3 → R) 2 = 0 := congrFun h 2
    simp at h2

/-- Counterexample refuting the ungraded associator difference
`as_α(y, x, z) - as_α(x, y, z) = -(x * y) * α(z)` printed in Eq. (16) (`main.tex:345`)
without the `(-1)^{|x||y|}` factor on `as_α(y, x, z)`: on the `(1|2)`-graded
multiplicative left Hom-Leibniz superalgebra `(Fin 3 → ℚ, witnessGrading ℚ, witnessMul ℚ,
witnessAlpha ℚ)` with odd element `x = e₁ ∈ witnessGrading ℚ 1`, the unsigned difference
`as_α(x, x, x) - as_α(x, x, x)` vanishes whereas `-(x * x) * α(x) = 2 • e₂ ≠ 0`. -/
theorem erratum_tlsr2_missing_koszul_sign_counterexample :
    let x : Fin 3 → ℚ := Pi.single 1 1
    IsLeftHomLeibnizSuperalgebra (witnessGrading ℚ) (witnessMul ℚ) (witnessAlpha ℚ) ∧
      x ∈ witnessGrading ℚ 1 ∧
      homAssociator (witnessMul ℚ) (witnessAlpha ℚ) x x x -
        homAssociator (witnessMul ℚ) (witnessAlpha ℚ) x x x ≠
        -witnessMul ℚ (witnessMul ℚ x x) (witnessAlpha ℚ x) := by
  refine ⟨witnessMul_isLeftHomLeibnizSuperalgebra ℚ, witness_x_mem ℚ, ?_⟩
  intro h
  have h2 := congrFun h 2
  simp at h2

end ConcreteWitness

end Papers.arxiv_1805_04998

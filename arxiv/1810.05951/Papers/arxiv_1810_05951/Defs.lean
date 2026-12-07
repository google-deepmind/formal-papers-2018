module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Shouchuan Zhang, Zhengtang Tan,
   "The relationship between graphs and Nichols braided Lie algebras", arXiv:1810.05951,
   https://arxiv.org/abs/1810.05951v2. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import
  PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsGrading
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoClassification

/-!
# Braided Lie Brackets, Ordinary Lie Brackets, Augmented Dynkin Graphs, and Monomial Support

Foundational objects and identities from the Preliminaries of Wu–Zhang–Tan
(`arXiv:1810.05951`, lines 84–143):

1. **Braided Lie bracket and Nichols braided Lie algebra $\mathfrak{L}(V)$**:
   `freeBraidedBracket`, `braidedBracket`, `braidedLieSubalgebra` (`[x, y] = yx - p_{yx} xy`
   on multi-homogeneous components extended bilinearly to `NicholsAlgebra q`, together with its
   2-block and 3-block closure lemmas).
2. **Braided Jacobi / Leibniz identities `(0.1)` and `(0.2)`**:
   `braidedBracket_bracket_left` and `braidedBracket_mul_right` (plus `braidedBracket_mul_left`).
3. **Ordinary Lie bracket and Nichols Lie algebra $\mathfrak{L}^-(V)$**:
   `lieBracketMinus` (`[x, y]^- = yx - xy`) and `lieSubalgebraMinus`.
4. **Augmented Dynkin graph $\Gamma_a(V)$ and monomial support $\mu(u)$**:
   `augmentedDynkinGraph` (undirected adjacency `i ≠ j ∧ (q i j ≠ 1 ∨ q j i ≠ 1)`),
   `IsMonomial`, `monomialSupport`, `AreMonomialsConnected`, `AreMonomialsDisconnected`, and the
   canonical support uniqueness / zero-ambiguity witnesses (`monomialSupport_list_prod`,
   `toFinset_eq_of_list_prod_eq_ne_zero`, `exists_zero_monomial_connected_and_disconnected`).
5. **Coordinate-free `BraidedNicholsAlgebra` transport**:
   `braidedBracketSpace`, `braidedLieSubalgebraSpace`, `lieSubalgebraMinusSpace` via
   `NicholsAlgebra.BraidedNicholsAlgebra.equivDiagonalNichols`.

## Main declarations

- `Papers.arxiv_1810_05951.braidedBracket`,
  `Papers.arxiv_1810_05951.braidedLieSubalgebra`,
  `Papers.arxiv_1810_05951.braidedBracket_bracket_left`,
  `Papers.arxiv_1810_05951.braidedBracket_mul_right`
- `Papers.arxiv_1810_05951.lieBracketMinus`,
  `Papers.arxiv_1810_05951.lieSubalgebraMinus`
- `Papers.arxiv_1810_05951.augmentedDynkinGraph`,
  `Papers.arxiv_1810_05951.IsMonomial`,
  `Papers.arxiv_1810_05951.monomialSupport`,
  `Papers.arxiv_1810_05951.AreMonomialsConnected`,
  `Papers.arxiv_1810_05951.AreMonomialsDisconnected`,
  `Papers.arxiv_1810_05951.toFinset_eq_of_list_prod_eq_ne_zero`,
  `Papers.arxiv_1810_05951.exists_zero_monomial_connected_and_disconnected`

## Source correspondence

- `main.tex` (`arXiv:1810.05951`): Preliminaries (`lines 84–143`),
  identities `(0.1)` and `(0.2)`, Remark (`line 138`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1810_05951

open NicholsAlgebra

/-! ### 1. Braided Lie bracket on `FreeAlgebra` and `NicholsAlgebra` -/

section BraidedBracket

variable {I R : Type*} [CommRing R]

private lemma basisFreeMonoid_mul_basisFreeMonoid (w₁ w₂ : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid R I w₁ * FreeAlgebra.basisFreeMonoid R I w₂ =
      FreeAlgebra.basisFreeMonoid R I (w₁ * w₂) := by
  simp [TauCeti.basisFreeMonoid_apply, List.map_append, List.prod_append]

private lemma list_prod_ι_eq_mk_basisFreeMonoid (q : Matrix I I R) (l : List I) :
    (l.map (ι q)).prod = mk q (FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l)) := by
  rw [TauCeti.basisFreeMonoid_apply]
  change (l.map (ι q)).prod = mk q (l.map (FreeAlgebra.ι R)).prod
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, ← mk_ι]

private lemma list_prod_ι_mem_multiDegSubmodule (q : Matrix I I R) (l : List I) :
    (l.map (ι q)).prod ∈
      nicholsMultiDegSubmodule q (wordMultiDeg (FreeMonoid.ofList l)) := by
  rw [list_prod_ι_eq_mk_basisFreeMonoid]
  exact mk_mem_nicholsMultiDegSubmodule q (basisFreeMonoid_mem_multiDegSubmodule R I rfl)

private lemma free_list_prod_ι_mem_multiDegSubmodule (l : List I) :
    (l.map (FreeAlgebra.ι R)).prod ∈
      multiDegSubmodule R I (wordMultiDeg (FreeMonoid.ofList l)) := by
  have hw : (l.map (FreeAlgebra.ι R)).prod =
      FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) := by
    simp [TauCeti.basisFreeMonoid_apply]
  rw [hw]
  exact basisFreeMonoid_mem_multiDegSubmodule R I rfl

/-- Bilinear braided Lie bracket `[u, v] = v * u - p_{v,u} u * v` on `FreeAlgebra R I`,
defined on multi-homogeneous word basis elements and extended `R`-bilinearly. -/
noncomputable def freeBraidedBracket (q : Matrix I I R) :
    FreeAlgebra R I →ₗ[R] FreeAlgebra R I →ₗ[R] FreeAlgebra R I := by
  classical
  exact (FreeAlgebra.basisFreeMonoid R I).constr R fun w₁ ↦
    (FreeAlgebra.basisFreeMonoid R I).constr R fun w₂ ↦
      FreeAlgebra.basisFreeMonoid R I w₂ * FreeAlgebra.basisFreeMonoid R I w₁ -
        bichar q (wordMultiDeg w₂) (wordMultiDeg w₁) •
          (FreeAlgebra.basisFreeMonoid R I w₁ * FreeAlgebra.basisFreeMonoid R I w₂)

theorem freeBraidedBracket_basisFreeMonoid (q : Matrix I I R) (w₁ w₂ : FreeMonoid I) :
    freeBraidedBracket q (FreeAlgebra.basisFreeMonoid R I w₁)
        (FreeAlgebra.basisFreeMonoid R I w₂) =
      FreeAlgebra.basisFreeMonoid R I w₂ * FreeAlgebra.basisFreeMonoid R I w₁ -
        bichar q (wordMultiDeg w₂) (wordMultiDeg w₁) •
          (FreeAlgebra.basisFreeMonoid R I w₁ * FreeAlgebra.basisFreeMonoid R I w₂) := by
  classical
  rw [freeBraidedBracket, Module.Basis.constr_basis, Module.Basis.constr_basis]

theorem freeBraidedBracket_of_mem_multiDeg (q : Matrix I I R) {d₁ d₂ : I →₀ ℕ}
    {u v : FreeAlgebra R I} (hu : u ∈ multiDegSubmodule R I d₁)
    (hv : v ∈ multiDegSubmodule R I d₂) :
    freeBraidedBracket q u v = v * u - bichar q d₂ d₁ • (u * v) := by
  classical
  rw [mem_multiDegSubmodule_iff] at hu hv
  rw [← hu, ← hv]
  refine LinearMap.congr_fun
    (f := (freeBraidedBracket q (multiDegProj R I d₁ u)).comp (multiDegProj R I d₂))
    (g := ((LinearMap.mulRight R (multiDegProj R I d₁ u)) -
      bichar q d₂ d₁ • (LinearMap.mulLeft R (multiDegProj R I d₁ u))).comp (multiDegProj R I d₂))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w₂ ↦ ?_) v
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, LinearMap.mulLeft_apply]
  by_cases hw₂ : wordMultiDeg w₂ = d₂
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₂]
    refine LinearMap.congr_fun
      (f := (freeBraidedBracket q).flip (FreeAlgebra.basisFreeMonoid R I w₂) |>.comp
        (multiDegProj R I d₁))
      (g := (LinearMap.mulLeft R (FreeAlgebra.basisFreeMonoid R I w₂) -
        bichar q d₂ d₁ • LinearMap.mulRight R (FreeAlgebra.basisFreeMonoid R I w₂)).comp
        (multiDegProj R I d₁))
      ((FreeAlgebra.basisFreeMonoid R I).ext fun w₁ ↦ ?_) u
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.mulRight_apply]
    by_cases hw₁ : wordMultiDeg w₁ = d₁
    · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₁, freeBraidedBracket_basisFreeMonoid,
        hw₁, hw₂]
    · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₁, map_zero, LinearMap.zero_apply, mul_zero,
        zero_mul, smul_zero, sub_self]
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₂, map_zero, zero_mul, mul_zero, smul_zero,
      sub_self]

theorem freeBraidedBracket_mem_nicholsRadical_left (q : Matrix I I R)
    {u : FreeAlgebra R I} (hu : u ∈ nicholsRadical q) (v : FreeAlgebra R I) :
    freeBraidedBracket q u v ∈ nicholsRadical q := by
  obtain ⟨s₁, hs₁⟩ := sum_multiDegProj_eq R I u
  obtain ⟨s₂, hs₂⟩ := sum_multiDegProj_eq R I v
  rw [← hs₁, map_sum, LinearMap.sum_apply]
  refine sum_mem fun d₁ _ ↦ ?_
  rw [← hs₂, map_sum]
  refine sum_mem fun d₂ _ ↦ ?_
  rw [freeBraidedBracket_of_mem_multiDeg q (multiDegProj_mem_multiDegSubmodule R I d₁ u)
    (multiDegProj_mem_multiDegSubmodule R I d₂ v)]
  have h1 : multiDegProj R I d₁ u ∈ nicholsRadical q := multiDegProj_mem_nicholsRadical d₁ hu
  exact sub_mem (mul_mem_nicholsRadical_left _ h1)
    ((nicholsRadical q).smul_mem _ (mul_mem_nicholsRadical_right h1 _))

theorem freeBraidedBracket_mem_nicholsRadical_right (q : Matrix I I R)
    (u : FreeAlgebra R I) {v : FreeAlgebra R I} (hv : v ∈ nicholsRadical q) :
    freeBraidedBracket q u v ∈ nicholsRadical q := by
  obtain ⟨s₁, hs₁⟩ := sum_multiDegProj_eq R I u
  obtain ⟨s₂, hs₂⟩ := sum_multiDegProj_eq R I v
  rw [← hs₁, map_sum, LinearMap.sum_apply]
  refine sum_mem fun d₁ _ ↦ ?_
  rw [← hs₂, map_sum]
  refine sum_mem fun d₂ _ ↦ ?_
  rw [freeBraidedBracket_of_mem_multiDeg q (multiDegProj_mem_multiDegSubmodule R I d₁ u)
    (multiDegProj_mem_multiDegSubmodule R I d₂ v)]
  have h2 : multiDegProj R I d₂ v ∈ nicholsRadical q := multiDegProj_mem_nicholsRadical d₂ hv
  exact sub_mem (mul_mem_nicholsRadical_right h2 _)
    ((nicholsRadical q).smul_mem _ (mul_mem_nicholsRadical_left _ h2))

/-- Bilinear braided Lie bracket `[x, y] = y * x - p_{y,x} x * y` on `NicholsAlgebra q`,
descended bilinearly from `freeBraidedBracket q`. -/
noncomputable def braidedBracket (q : Matrix I I R) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q →ₗ[R] NicholsAlgebra q :=
  let homR : FreeAlgebra R I →ₗ[R] (NicholsAlgebra q →ₗ[R] NicholsAlgebra q) :=
    { toFun := fun u ↦
        { toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
            ((mk q).toLinearMap.comp (freeBraidedBracket q u)).toAddMonoidHom
            (fun _ hv ↦ mk_eq_zero_iff.mpr (freeBraidedBracket_mem_nicholsRadical_right q u hv))
          map_add' := map_add _
          map_smul' := fun r y ↦ by
            obtain ⟨v, rfl⟩ := mk_surjective q y
            change mk q (freeBraidedBracket q u (r • v)) = r • mk q (freeBraidedBracket q u v)
            rw [map_smul, map_smul] }
      map_add' := fun u₁ u₂ ↦ by
        ext y
        obtain ⟨v, rfl⟩ := mk_surjective q y
        change mk q (freeBraidedBracket q (u₁ + u₂) v) =
          mk q (freeBraidedBracket q u₁ v) + mk q (freeBraidedBracket q u₂ v)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r u ↦ by
        ext y
        obtain ⟨v, rfl⟩ := mk_surjective q y
        change mk q (freeBraidedBracket q (r • u) v) = r • mk q (freeBraidedBracket q u v)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
  { toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup homR.toAddMonoidHom fun u hu ↦ by
      ext y
      obtain ⟨v, rfl⟩ := mk_surjective q y
      change mk q (freeBraidedBracket q u v) = 0
      exact mk_eq_zero_iff.mpr (freeBraidedBracket_mem_nicholsRadical_left q hu v)
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      ext y
      obtain ⟨u, rfl⟩ := mk_surjective q x
      obtain ⟨v, rfl⟩ := mk_surjective q y
      change mk q (freeBraidedBracket q (r • u) v) = r • mk q (freeBraidedBracket q u v)
      rw [map_smul, LinearMap.smul_apply, map_smul] }

@[simp, grind =]
theorem braidedBracket_mk (q : Matrix I I R) (u v : FreeAlgebra R I) :
    braidedBracket q (mk q u) (mk q v) = mk q (freeBraidedBracket q u v) := rfl

theorem braidedBracket_of_mem_multiDeg (q : Matrix I I R) {d₁ d₂ : I →₀ ℕ}
    {x y : NicholsAlgebra q} (hx : x ∈ nicholsMultiDegSubmodule q d₁)
    (hy : y ∈ nicholsMultiDegSubmodule q d₂) :
    braidedBracket q x y = y * x - bichar q d₂ d₁ • (x * y) := by
  rcases hx with ⟨x', rfl⟩
  rcases hy with ⟨y', rfl⟩
  rcases mk_surjective q x' with ⟨u, rfl⟩
  rcases mk_surjective q y' with ⟨v, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsMultiDegProj_mk, braidedBracket_mk,
    freeBraidedBracket_of_mem_multiDeg q (multiDegProj_mem_multiDegSubmodule R I d₁ u)
      (multiDegProj_mem_multiDegSubmodule R I d₂ v),
    map_sub, map_smul, map_mul, map_mul]

@[simp]
theorem braidedBracket_ι (q : Matrix I I R) (i j : I) :
    braidedBracket q (ι q i) (ι q j) = ι q j * ι q i - q j i • (ι q i * ι q j) := by
  rw [braidedBracket_of_mem_multiDeg q (ι_mem_nicholsMultiDegSubmodule q i)
    (ι_mem_nicholsMultiDegSubmodule q j), bichar_single_single]

theorem braidedBracket_mem_multiDegSubmodule (q : Matrix I I R) {d₁ d₂ : I →₀ ℕ}
    {x y : NicholsAlgebra q} (hx : x ∈ nicholsMultiDegSubmodule q d₁)
    (hy : y ∈ nicholsMultiDegSubmodule q d₂) :
    braidedBracket q x y ∈ nicholsMultiDegSubmodule q (d₁ + d₂) := by
  rw [braidedBracket_of_mem_multiDeg q hx hy]
  refine (nicholsMultiDegSubmodule q (d₁ + d₂)).sub_mem ?_
    (Submodule.smul_mem _ _ (nicholsMultiDegSubmodule_mul q hx hy))
  rw [add_comm]
  exact nicholsMultiDegSubmodule_mul q hy hx

@[simp]
theorem counit_braidedBracket (q : Matrix I I R) (x y : NicholsAlgebra q) :
    counit q (braidedBracket q x y) = 0 := by
  obtain ⟨s₁, hs₁⟩ := sum_nicholsMultiDegProj_eq q x
  obtain ⟨s₂, hs₂⟩ := sum_nicholsMultiDegProj_eq q y
  conv_lhs => rw [← hs₁, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
  conv_lhs => rw [← hs₂, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
  rw [braidedBracket_of_mem_multiDeg q ⟨x, rfl⟩ ⟨y, rfl⟩, map_sub, map_smul, map_mul, map_mul,
    smul_eq_mul, mul_comm (counit q _), ← mul_assoc, mul_comm (bichar q d₂ d₁) (counit q _),
    mul_assoc]
  by_cases hd₁ : d₁ = 0
  · subst hd₁
    rw [bichar_zero_right, one_mul, mul_comm (counit q _), sub_self]
  · simp [counit_nicholsMultiDegProj_of_ne_zero q hd₁]

/-! ### 2. Braided Jacobi / Leibniz identities (0.1) and (0.2) -/

/-- Identity `(0.2)` (, line 111):
`[u, v * w] = p_{w,u} [u, v] * w + v * [u, w]` for multi-homogeneous `u, v, w`. -/
theorem braidedBracket_mul_right (q : Matrix I I R) {d₁ d₂ d₃ : I →₀ ℕ}
    {u v w : NicholsAlgebra q} (hu : u ∈ nicholsMultiDegSubmodule q d₁)
    (hv : v ∈ nicholsMultiDegSubmodule q d₂) (hw : w ∈ nicholsMultiDegSubmodule q d₃) :
    braidedBracket q u (v * w) =
      bichar q d₃ d₁ • (braidedBracket q u v * w) + v * braidedBracket q u w := by
  have hvw : v * w ∈ nicholsMultiDegSubmodule q (d₂ + d₃) := nicholsMultiDegSubmodule_mul q hv hw
  rw [braidedBracket_of_mem_multiDeg q hu hvw, braidedBracket_of_mem_multiDeg q hu hv,
    braidedBracket_of_mem_multiDeg q hu hw, bichar_add_left]
  simp only [sub_mul, mul_sub, smul_sub, smul_smul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_assoc]
  rw [mul_comm (bichar q d₃ d₁) (bichar q d₂ d₁)]
  abel

/-- Left-product companion to `(0.2)`:
`[u * v, w] = [u, w] * v + p_{w,u} u * [v, w]` for multi-homogeneous `u, v, w`. -/
theorem braidedBracket_mul_left (q : Matrix I I R) {d₁ d₂ d₃ : I →₀ ℕ}
    {u v w : NicholsAlgebra q} (hu : u ∈ nicholsMultiDegSubmodule q d₁)
    (hv : v ∈ nicholsMultiDegSubmodule q d₂) (hw : w ∈ nicholsMultiDegSubmodule q d₃) :
    braidedBracket q (u * v) w =
      braidedBracket q u w * v + bichar q d₃ d₁ • (u * braidedBracket q v w) := by
  have huv : u * v ∈ nicholsMultiDegSubmodule q (d₁ + d₂) := nicholsMultiDegSubmodule_mul q hu hv
  rw [braidedBracket_of_mem_multiDeg q huv hw, braidedBracket_of_mem_multiDeg q hu hw,
    braidedBracket_of_mem_multiDeg q hv hw, bichar_add_right]
  simp only [sub_mul, mul_sub, smul_sub, smul_smul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_assoc]
  abel

/-- Identity `(0.1)` (, line 109) over a field `F` with nonzero braiding entries
(equivalently `IsUnit (bichar q d₂ d₃)`):
`[[u, v], w] = [u, [v, w]] + p_{v,w}^{-1} [[u, w], v] + (p_{w,v} - p_{v,w}^{-1}) v * [u, w]`. -/
theorem braidedBracket_bracket_left {F : Type*} [Field F] (q : Matrix I I Fˣ)
    {d₁ d₂ d₃ : I →₀ ℕ} {u v w : NicholsAlgebra (valMatrix q)}
    (hu : u ∈ nicholsMultiDegSubmodule (valMatrix q) d₁)
    (hv : v ∈ nicholsMultiDegSubmodule (valMatrix q) d₂)
    (hw : w ∈ nicholsMultiDegSubmodule (valMatrix q) d₃) :
    braidedBracket (valMatrix q) (braidedBracket (valMatrix q) u v) w =
      braidedBracket (valMatrix q) u (braidedBracket (valMatrix q) v w) +
        (bichar (valMatrix q) d₂ d₃)⁻¹ •
          braidedBracket (valMatrix q) (braidedBracket (valMatrix q) u w) v +
        (bichar (valMatrix q) d₃ d₂ - (bichar (valMatrix q) d₂ d₃)⁻¹) •
          (v * braidedBracket (valMatrix q) u w) := by
  let valQ := valMatrix q
  have huv : braidedBracket valQ u v ∈ nicholsMultiDegSubmodule valQ (d₁ + d₂) :=
    braidedBracket_mem_multiDegSubmodule valQ hu hv
  have hvw : braidedBracket valQ v w ∈ nicholsMultiDegSubmodule valQ (d₂ + d₃) :=
    braidedBracket_mem_multiDegSubmodule valQ hv hw
  have huw : braidedBracket valQ u w ∈ nicholsMultiDegSubmodule valQ (d₁ + d₃) :=
    braidedBracket_mem_multiDegSubmodule valQ hu hw
  have hpvw : bichar valQ d₂ d₃ ≠ 0 := by
    rw [bichar_def]
    exact Finsupp.prod_ne_zero_iff.mpr fun a _ ↦
      pow_ne_zero _ (Finsupp.prod_ne_zero_iff.mpr fun b _ ↦
        pow_ne_zero _ (by simp [valQ, Units.ne_zero]))
  rw [braidedBracket_of_mem_multiDeg valQ huv hw,
    braidedBracket_of_mem_multiDeg valQ hu hvw,
    braidedBracket_of_mem_multiDeg valQ huw hv,
    braidedBracket_of_mem_multiDeg valQ hu hv,
    braidedBracket_of_mem_multiDeg valQ hv hw,
    braidedBracket_of_mem_multiDeg valQ hu hw]
  simp only [bichar_add_left, bichar_add_right, sub_mul, mul_sub, smul_sub,
    smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
  have hsub_smul : ∀ (a b : F) (m : NicholsAlgebra valQ), (a - b) • m = a • m - b • m :=
    fun a b m ↦ by
      rw [Algebra.smul_def, map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def]
  have hinv : (bichar valQ d₂ d₃)⁻¹ * bichar valQ d₂ d₃ = 1 := inv_mul_cancel₀ hpvw
  have h1 : (bichar (valMatrix q) d₂ d₃)⁻¹ * (bichar valQ d₂ d₁ * bichar valQ d₂ d₃) =
      bichar valQ d₂ d₁ := by
    calc (bichar (valMatrix q) d₂ d₃)⁻¹ * (bichar valQ d₂ d₁ * bichar valQ d₂ d₃)
        = ((bichar valQ d₂ d₃)⁻¹ * bichar valQ d₂ d₃) * bichar valQ d₂ d₁ := by ring
      _ = bichar valQ d₂ d₁ := by rw [hinv, one_mul]
  have h2 : (bichar (valMatrix q) d₂ d₃)⁻¹ *
        (bichar valQ d₂ d₁ * (bichar valQ d₂ d₃ * bichar valQ d₃ d₁)) =
      bichar valQ d₂ d₁ * bichar valQ d₃ d₁ := by
    calc (bichar (valMatrix q) d₂ d₃)⁻¹ *
          (bichar valQ d₂ d₁ * (bichar valQ d₂ d₃ * bichar valQ d₃ d₁))
        = ((bichar valQ d₂ d₃)⁻¹ * bichar valQ d₂ d₃) *
          (bichar valQ d₂ d₁ * bichar valQ d₃ d₁) := by ring
      _ = bichar valQ d₂ d₁ * bichar valQ d₃ d₁ := by rw [hinv, one_mul]
  have h3 : bichar valQ d₃ d₁ * (bichar valQ d₃ d₂ * bichar valQ d₂ d₁) =
      bichar valQ d₂ d₁ * (bichar valQ d₃ d₁ * bichar valQ d₃ d₂) := by ring
  have h4 : (bichar (valMatrix q) d₂ d₃)⁻¹ * bichar valQ d₃ d₁ +
      (bichar (valMatrix q) d₃ d₂ * bichar valQ d₃ d₁ -
        (bichar (valMatrix q) d₂ d₃)⁻¹ * bichar valQ d₃ d₁) =
      bichar valQ d₃ d₁ * bichar valQ d₃ d₂ := by ring
  change w * (v * u) - bichar valQ d₂ d₁ • (w * (u * v)) -
      ((bichar valQ d₃ d₁ * bichar valQ d₃ d₂) • (v * (u * w)) -
        (bichar valQ d₃ d₁ * (bichar valQ d₃ d₂ * bichar valQ d₂ d₁)) • (u * (v * w))) = _
  rw [hsub_smul, hsub_smul, h1, h2, h3]
  have hterm1 : ((bichar (valMatrix q) d₂ d₃)⁻¹ * bichar valQ d₃ d₁) • (v * (u * w)) +
      (bichar (valMatrix q) d₃ d₂ * bichar valQ d₃ d₁ -
        (bichar (valMatrix q) d₂ d₃)⁻¹ * bichar valQ d₃ d₁) • (v * (u * w)) =
      (bichar valQ d₃ d₁ * bichar valQ d₃ d₂) • (v * (u * w)) := by
    rw [← add_smul, h4]
  have hterm2 : bichar valQ d₃ d₂ • (v * (w * u)) =
      (bichar (valMatrix q) d₂ d₃)⁻¹ • (v * (w * u)) +
      (bichar (valMatrix q) d₃ d₂ • (v * (w * u)) -
        (bichar (valMatrix q) d₂ d₃)⁻¹ • (v * (w * u))) := by
    abel
  have hcoeff1 : (bichar valQ d₃ d₁ * bichar valQ d₃ d₂) • (v * (u * w)) =
      ((bichar (valMatrix q) d₂ d₃)⁻¹ * bichar valQ d₃ d₁) • (v * (u * w)) +
      (bichar (valMatrix q) d₃ d₂ * bichar valQ d₃ d₁ -
        (bichar (valMatrix q) d₂ d₃)⁻¹ * bichar valQ d₃ d₁) • (v * (u * w)) := hterm1.symm
  rw [hcoeff1, hterm2, hsub_smul]
  abel

/-! ### 3. Nichols braided Lie algebra `L(V)` -/

/-- Inductive predicate characterizing membership in the Nichols braided Lie algebra
`\mathfrak{L}(V)`. -/
inductive InBraidedLie (q : Matrix I I R) : NicholsAlgebra q → Prop
  | ι (i : I) : InBraidedLie q (ι q i)
  | zero : InBraidedLie q 0
  | add {x y : NicholsAlgebra q} : InBraidedLie q x → InBraidedLie q y → InBraidedLie q (x + y)
  | smul (r : R) {x : NicholsAlgebra q} : InBraidedLie q x → InBraidedLie q (r • x)
  | bracket {x y : NicholsAlgebra q} :
      InBraidedLie q x → InBraidedLie q y → InBraidedLie q (braidedBracket q x y)

/-- The Nichols braided Lie algebra `\mathfrak{L}(V)` generated by `Set.range (ι q)` inside
`NicholsAlgebra q` under `braidedBracket q`. -/
noncomputable def braidedLieSubalgebra (q : Matrix I I R) : Submodule R (NicholsAlgebra q) where
  carrier := { x | InBraidedLie q x }
  zero_mem' := InBraidedLie.zero
  add_mem' := InBraidedLie.add
  smul_mem' := InBraidedLie.smul

theorem ι_mem_braidedLieSubalgebra (q : Matrix I I R) (i : I) :
    ι q i ∈ braidedLieSubalgebra q := InBraidedLie.ι i

theorem braidedBracket_mem_braidedLieSubalgebra (q : Matrix I I R) {x y : NicholsAlgebra q}
    (hx : x ∈ braidedLieSubalgebra q) (hy : y ∈ braidedLieSubalgebra q) :
    braidedBracket q x y ∈ braidedLieSubalgebra q := InBraidedLie.bracket hx hy

theorem braidedLieSubalgebra_le_of_closed (q : Matrix I I R)
    (S : Submodule R (NicholsAlgebra q)) (hι : ∀ i : I, ι q i ∈ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, braidedBracket q x y ∈ S) :
    braidedLieSubalgebra q ≤ S := by
  intro x hx
  induction hx with
  | ι i => exact hι i
  | zero => exact S.zero_mem
  | add _ _ ihx ihy => exact S.add_mem ihx ihy
  | smul r _ ihx => exact S.smul_mem r ihx
  | bracket _ _ ihx ihy => exact hbr _ ihx _ ihy

theorem counit_eq_zero_of_mem_braidedLieSubalgebra (q : Matrix I I R) {x : NicholsAlgebra q}
    (hx : x ∈ braidedLieSubalgebra q) : counit q x = 0 := by
  induction hx with
  | ι i => simp
  | zero => simp
  | add _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul r _ ihx => rw [map_smul, ihx, smul_zero]
  | bracket _ _ _ _ => exact counit_braidedBracket q _ _

theorem one_notMem_braidedLieSubalgebra [Nontrivial R] (q : Matrix I I R) :
    (1 : NicholsAlgebra q) ∉ braidedLieSubalgebra q := fun h1 ↦ by
  have hc := counit_eq_zero_of_mem_braidedLieSubalgebra q h1
  rw [map_one] at hc
  exact one_ne_zero hc

theorem nicholsMultiDegProj_mem_braidedLieSubalgebra (q : Matrix I I R) (d : I →₀ ℕ)
    {x : NicholsAlgebra q} (hx : x ∈ braidedLieSubalgebra q) :
    nicholsMultiDegProj q d x ∈ braidedLieSubalgebra q := by
  classical
  induction hx generalizing d with
  | ι i =>
    by_cases h : Finsupp.single i 1 = d
    · subst h
      rw [(mem_nicholsMultiDegSubmodule_iff q).mp (ι_mem_nicholsMultiDegSubmodule q i)]
      exact ι_mem_braidedLieSubalgebra q i
    · have h0 : nicholsMultiDegProj q d (ι q i) = 0 := by
        have hx := (mem_nicholsMultiDegSubmodule_iff q).mp (ι_mem_nicholsMultiDegSubmodule q i)
        rw [← hx, nicholsMultiDegProj_comp_of_ne q (Ne.symm h)]
      rw [h0]
      exact (braidedLieSubalgebra q).zero_mem
  | zero => rw [map_zero]; exact (braidedLieSubalgebra q).zero_mem
  | add _ _ ihx ihy => rw [map_add]; exact (braidedLieSubalgebra q).add_mem (ihx d) (ihy d)
  | smul r _ ihx => rw [map_smul]; exact (braidedLieSubalgebra q).smul_mem r (ihx d)
  | @bracket x y hx hy ihx ihy =>
    obtain ⟨sx, hsx⟩ := sum_nicholsMultiDegProj_eq q x
    obtain ⟨sy, hsy⟩ := sum_nicholsMultiDegProj_eq q y
    have hbr_eq : braidedBracket q x y = ∑ d₁ ∈ sx, ∑ d₂ ∈ sy,
        braidedBracket q (nicholsMultiDegProj q d₁ x) (nicholsMultiDegProj q d₂ y) := by
      conv_lhs => rw [← hsx, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      conv_lhs => rw [← hsy, map_sum]
    rw [hbr_eq, map_sum]
    refine sum_mem fun d₁ _ ↦ ?_
    rw [map_sum]
    refine sum_mem fun d₂ _ ↦ ?_
    have hmem : braidedBracket q (nicholsMultiDegProj q d₁ x) (nicholsMultiDegProj q d₂ y) ∈
        nicholsMultiDegSubmodule q (d₁ + d₂) :=
      braidedBracket_mem_multiDegSubmodule q ⟨x, rfl⟩ ⟨y, rfl⟩
    by_cases hd : d₁ + d₂ = d
    · subst hd
      rw [(mem_nicholsMultiDegSubmodule_iff q).mp hmem]
      exact braidedBracket_mem_braidedLieSubalgebra q (ihx d₁) (ihy d₂)
    · rw [← (mem_nicholsMultiDegSubmodule_iff q).mp hmem,
        nicholsMultiDegProj_comp_of_ne q (Ne.symm hd)]
      exact (braidedLieSubalgebra q).zero_mem

/-- Two-block closure lemma for `braidedLieSubalgebra` over a field `F`. -/
theorem mul_mem_braidedLieSubalgebra_of_mutual_ne_one {F : Type*} [Field F] (q : Matrix I I F)
    {d₁ d₂ : I →₀ ℕ} {x y : NicholsAlgebra q}
    (hx_deg : x ∈ nicholsMultiDegSubmodule q d₁) (hy_deg : y ∈ nicholsMultiDegSubmodule q d₂)
    (hx : x ∈ braidedLieSubalgebra q) (hy : y ∈ braidedLieSubalgebra q)
    (hm : bichar q d₁ d₂ * bichar q d₂ d₁ ≠ 1) :
    x * y ∈ braidedLieSubalgebra q ∧ y * x ∈ braidedLieSubalgebra q := by
  have hxy_br : braidedBracket q x y ∈ braidedLieSubalgebra q :=
    braidedBracket_mem_braidedLieSubalgebra q hx hy
  have hyx_br : braidedBracket q y x ∈ braidedLieSubalgebra q :=
    braidedBracket_mem_braidedLieSubalgebra q hy hx
  have hcomb : (1 - bichar q d₁ d₂ * bichar q d₂ d₁) • (x * y) =
      braidedBracket q y x + bichar q d₁ d₂ • braidedBracket q x y := by
    have hsub : ∀ (a b : F) (m : NicholsAlgebra q), (a - b) • m = a • m - b • m :=
      fun a b m ↦ by
        rw [Algebra.smul_def, map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [braidedBracket_of_mem_multiDeg q hy_deg hx_deg,
      braidedBracket_of_mem_multiDeg q hx_deg hy_deg,
      hsub, one_smul, smul_sub, smul_smul]
    abel
  have hmem_comb : (1 - bichar q d₁ d₂ * bichar q d₂ d₁) • (x * y) ∈ braidedLieSubalgebra q := by
    rw [hcomb]
    exact (braidedLieSubalgebra q).add_mem hyx_br ((braidedLieSubalgebra q).smul_mem _ hxy_br)
  have hc_ne : (1 - bichar q d₁ d₂ * bichar q d₂ d₁) ≠ 0 := sub_ne_zero.mpr hm.symm
  have hxy : x * y ∈ braidedLieSubalgebra q := by
    have hsm := (braidedLieSubalgebra q).smul_mem (1 - bichar q d₁ d₂ * bichar q d₂ d₁)⁻¹ hmem_comb
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsm
  have hyx : y * x ∈ braidedLieSubalgebra q := by
    have hadd := (braidedLieSubalgebra q).add_mem hxy_br
      ((braidedLieSubalgebra q).smul_mem (bichar q d₂ d₁) hxy)
    rw [braidedBracket_of_mem_multiDeg q hx_deg hy_deg, sub_add_cancel] at hadd
    exact hadd
  exact ⟨hxy, hyx⟩

private lemma mul_three_mem_braidedLieSubalgebra_first {F : Type*} [Field F] (q : Matrix I I F)
    {d₁ d₂ d₃ : I →₀ ℕ} {x y z : NicholsAlgebra q}
    (hx : x ∈ nicholsMultiDegSubmodule q d₁) (hy : y ∈ nicholsMultiDegSubmodule q d₂)
    (hz : z ∈ nicholsMultiDegSubmodule q d₃)
    (hxy : x * y ∈ braidedLieSubalgebra q) (hyz : y * z ∈ braidedLieSubalgebra q)
    (hzx : z * x ∈ braidedLieSubalgebra q)
    (hx_mem : x ∈ braidedLieSubalgebra q) (hy_mem : y ∈ braidedLieSubalgebra q)
    (hz_mem : z ∈ braidedLieSubalgebra q)
    (hpca : bichar q d₃ d₁ ≠ 0) (hpcb : bichar q d₃ d₂ ≠ 0)
    (hm12 : bichar q d₁ d₂ * bichar q d₂ d₁ ≠ 1) :
    x * y * z ∈ braidedLieSubalgebra q := by
  have h1 : braidedBracket q (x * y) z ∈ braidedLieSubalgebra q :=
    braidedBracket_mem_braidedLieSubalgebra q hxy hz_mem
  have h2 : braidedBracket q x (y * z) ∈ braidedLieSubalgebra q :=
    braidedBracket_mem_braidedLieSubalgebra q hx_mem hyz
  have h3 : braidedBracket q y (z * x) ∈ braidedLieSubalgebra q :=
    braidedBracket_mem_braidedLieSubalgebra q hy_mem hzx
  rw [braidedBracket_of_mem_multiDeg q (nicholsMultiDegSubmodule_mul q hx hy) hz,
    bichar_add_right] at h1
  rw [braidedBracket_of_mem_multiDeg q hx (nicholsMultiDegSubmodule_mul q hy hz),
    bichar_add_left] at h2
  rw [braidedBracket_of_mem_multiDeg q hy (nicholsMultiDegSubmodule_mul q hz hx),
    bichar_add_left] at h3
  have hlin : (bichar q d₃ d₁ * bichar q d₃ d₂ * (1 - bichar q d₁ d₂ * bichar q d₂ d₁)) •
      (x * y * z) =
      (bichar q d₃ d₂ * bichar q d₁ d₂) • (y * z * x - (bichar q d₂ d₁ * bichar q d₃ d₁) •
        (x * (y * z))) +
      (z * x * y - (bichar q d₃ d₂ * bichar q d₁ d₂) • (y * (z * x))) -
      (z * (x * y) - (bichar q d₃ d₁ * bichar q d₃ d₂) • (x * y * z)) := by
    have hsub : ∀ (a b : F) (m : NicholsAlgebra q), (a - b) • m = a • m - b • m :=
      fun a b m ↦ by
        rw [Algebra.smul_def, map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [mul_sub, mul_one, hsub, smul_sub, smul_smul]
    simp only [mul_assoc]
    have hcoeff : bichar q d₃ d₁ * (bichar q d₃ d₂ * (bichar q d₁ d₂ * bichar q d₂ d₁)) =
        bichar q d₃ d₂ * (bichar q d₁ d₂ * (bichar q d₂ d₁ * bichar q d₃ d₁)) := by ring
    rw [hcoeff]
    abel
  have hmem : (bichar q d₃ d₁ * bichar q d₃ d₂ * (1 - bichar q d₁ d₂ * bichar q d₂ d₁)) •
      (x * y * z) ∈ braidedLieSubalgebra q := by
    rw [hlin]
    exact (braidedLieSubalgebra q).sub_mem
      ((braidedLieSubalgebra q).add_mem ((braidedLieSubalgebra q).smul_mem _ h2) h3) h1
  have hne : bichar q d₃ d₁ * bichar q d₃ d₂ * (1 - bichar q d₁ d₂ * bichar q d₂ d₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpca hpcb) (sub_ne_zero.mpr hm12.symm)
  have hres := (braidedLieSubalgebra q).smul_mem
    (bichar q d₃ d₁ * bichar q d₃ d₂ * (1 - bichar q d₁ d₂ * bichar q d₂ d₁))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hres

/-- Three-block cycle closure lemma for `braidedLieSubalgebra` over a field `F` with nonzero
entries `q : Matrix I I Fˣ`. -/
theorem mul_three_mem_braidedLieSubalgebra {F : Type*} [Field F] (q : Matrix I I Fˣ)
    {d₁ d₂ d₃ : I →₀ ℕ} {x y z : NicholsAlgebra (valMatrix q)}
    (hx : x ∈ nicholsMultiDegSubmodule (valMatrix q) d₁)
    (hy : y ∈ nicholsMultiDegSubmodule (valMatrix q) d₂)
    (hz : z ∈ nicholsMultiDegSubmodule (valMatrix q) d₃)
    (hx_mem : x ∈ braidedLieSubalgebra (valMatrix q))
    (hy_mem : y ∈ braidedLieSubalgebra (valMatrix q))
    (hz_mem : z ∈ braidedLieSubalgebra (valMatrix q))
    (hxy : x * y ∈ braidedLieSubalgebra (valMatrix q))
    (hyz : y * z ∈ braidedLieSubalgebra (valMatrix q))
    (hzx : z * x ∈ braidedLieSubalgebra (valMatrix q))
    (hm : bichar (valMatrix q) d₁ d₂ * bichar (valMatrix q) d₂ d₁ ≠ 1 ∨
      bichar (valMatrix q) d₂ d₃ * bichar (valMatrix q) d₃ d₂ ≠ 1 ∨
      bichar (valMatrix q) d₃ d₁ * bichar (valMatrix q) d₁ d₃ ≠ 1) :
    x * y * z ∈ braidedLieSubalgebra (valMatrix q) := by
  let valQ := valMatrix q
  have hne : ∀ a b : I →₀ ℕ, bichar valQ a b ≠ 0 := fun a b ↦ by
    rw [bichar_def]
    exact Finsupp.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Finsupp.prod_ne_zero_iff.mpr fun j _ ↦
        pow_ne_zero _ (by simp [valQ, Units.ne_zero]))
  have rot_back : ∀ {a b c : I →₀ ℕ} {u v w : NicholsAlgebra valQ},
      u ∈ nicholsMultiDegSubmodule valQ a →
      v ∈ nicholsMultiDegSubmodule valQ b →
      w ∈ nicholsMultiDegSubmodule valQ c →
      u ∈ braidedLieSubalgebra valQ →
      v * w ∈ braidedLieSubalgebra valQ →
      v * w * u ∈ braidedLieSubalgebra valQ →
      u * v * w ∈ braidedLieSubalgebra valQ := by
    intro a b c u v w hu hv hw hu_m hvw_m hvwu
    have hbr := braidedBracket_mem_braidedLieSubalgebra valQ hu_m hvw_m
    rw [braidedBracket_of_mem_multiDeg valQ hu (nicholsMultiDegSubmodule_mul valQ hv hw)] at hbr
    have hsm : bichar valQ (b + c) a • (u * (v * w)) =
        v * w * u - (v * w * u - bichar valQ (b + c) a • (u * (v * w))) := by abel
    have hmem : bichar valQ (b + c) a • (u * (v * w)) ∈ braidedLieSubalgebra valQ := by
      rw [hsm]; exact (braidedLieSubalgebra valQ).sub_mem hvwu hbr
    have hres := (braidedLieSubalgebra valQ).smul_mem (bichar valQ (b + c) a)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ (hne (b + c) a), one_smul, ← mul_assoc] at hres
    exact hres
  rcases hm with h12 | h23 | h31
  · exact mul_three_mem_braidedLieSubalgebra_first valQ hx hy hz hxy hyz hzx
      hx_mem hy_mem hz_mem (hne d₃ d₁) (hne d₃ d₂) h12
  · have hyzx : y * z * x ∈ braidedLieSubalgebra valQ :=
      mul_three_mem_braidedLieSubalgebra_first valQ hy hz hx hyz hzx hxy
        hy_mem hz_mem hx_mem (hne d₁ d₂) (hne d₁ d₃) h23
    exact rot_back hx hy hz hx_mem hyz hyzx
  · have hzxy : z * x * y ∈ braidedLieSubalgebra valQ :=
      mul_three_mem_braidedLieSubalgebra_first valQ hz hx hy hzx hxy hyz
        hz_mem hx_mem hy_mem (hne d₂ d₃) (hne d₂ d₁) h31
    have hyzx : y * z * x ∈ braidedLieSubalgebra valQ :=
      rot_back hy hz hx hy_mem hzx hzxy
    exact rot_back hx hy hz hx_mem hyz hyzx

end BraidedBracket

/-! ### 4. Ordinary Lie bracket and Nichols Lie algebra `L⁻(V)` -/

section OrdinaryLie

variable {I R : Type*} [CommRing R]

/-- Ordinary commutator bracket `[x, y]⁻ = y * x - x * y` as in `arXiv:1810.05951` line 96. -/
def lieBracketMinus {A : Type*} [Ring A] [Algebra R A] : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ y * x - x * y
      map_add' := fun y₁ y₂ ↦ by rw [add_mul, mul_add]; abel
      map_smul' := fun r y ↦ by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]; rfl }
  map_add' x₁ x₂ := by ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_add, add_mul,
    LinearMap.add_apply]; abel
  map_smul' r x := by ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, LinearMap.smul_apply, smul_sub]; rfl

theorem lieBracketMinus_def {A : Type*} [Ring A] [Algebra R A] (x y : A) :
    lieBracketMinus (R := R) x y = y * x - x * y := rfl

@[simp]
theorem lieBracketMinus_apply {A : Type*} [Ring A] [Algebra R A] (x y : A) :
    lieBracketMinus (R := R) x y = y * x - x * y := rfl

theorem lieBracketMinus_eq_neg_lie {A : Type*} [Ring A] [Algebra R A] (x y : A) :
    lieBracketMinus (R := R) x y = -⁅x, y⁆ := by
  rw [lieBracketMinus_apply, Ring.lie_def]
  abel

/-- Inductive predicate characterizing membership in the Lie subalgebra generated by `S` under
`lieBracketMinus`. -/
inductive InLieMinus {A : Type*} [Ring A] [Algebra R A] (S : Set A) : A → Prop
  | mem {x : A} : x ∈ S → InLieMinus S x
  | zero : InLieMinus S 0
  | add {x y : A} : InLieMinus S x → InLieMinus S y → InLieMinus S (x + y)
  | smul (r : R) {x : A} : InLieMinus S x → InLieMinus S (r • x)
  | bracket {x y : A} :
      InLieMinus S x → InLieMinus S y → InLieMinus S (lieBracketMinus (R := R) x y)

/-- The Nichols Lie algebra `\mathfrak{L}^-(V)` generated by `Set.range (ι q)` inside
`NicholsAlgebra q` under `[x, y]⁻ = yx - xy`. -/
noncomputable def lieSubalgebraMinus (q : Matrix I I R) : Submodule R (NicholsAlgebra q) where
  carrier := { x | InLieMinus (R := R) (Set.range (ι q)) x }
  zero_mem' := InLieMinus.zero
  add_mem' := InLieMinus.add
  smul_mem' := InLieMinus.smul

theorem ι_mem_lieSubalgebraMinus (q : Matrix I I R) (i : I) :
    ι q i ∈ lieSubalgebraMinus q :=
  InLieMinus.mem ⟨i, rfl⟩

theorem lieBracketMinus_mem_lieSubalgebraMinus (q : Matrix I I R) {x y : NicholsAlgebra q}
    (hx : x ∈ lieSubalgebraMinus q) (hy : y ∈ lieSubalgebraMinus q) :
    lieBracketMinus (R := R) x y ∈ lieSubalgebraMinus q :=
  InLieMinus.bracket hx hy

theorem lieSubalgebraMinus_le_of_closed (q : Matrix I I R)
    (S : Submodule R (NicholsAlgebra q)) (hι : ∀ i : I, ι q i ∈ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, lieBracketMinus (R := R) x y ∈ S) :
    lieSubalgebraMinus q ≤ S := by
  intro x hx
  induction hx with
  | mem h => rcases h with ⟨i, rfl⟩; exact hι i
  | zero => exact S.zero_mem
  | add _ _ ihx ihy => exact S.add_mem ihx ihy
  | smul r _ ihx => exact S.smul_mem r ihx
  | bracket _ _ ihx ihy => exact hbr _ ihx _ ihy

end OrdinaryLie

/-! ### 5. Augmented Dynkin graph `Γ_a(V)` and monomial support `μ(u)` -/

section GraphsAndSupport

variable {I R : Type*}

/-- The augmented Dynkin graph `\Gamma_a(V)` of a diagonal braiding matrix `q : Matrix I I R`,
with undirected edges between distinct vertices `i ≠ j` whenever `q i j ≠ 1 ∨ q j i ≠ 1`. -/
def augmentedDynkinGraph [One R] (q : Matrix I I R) : SimpleGraph I where
  Adj i j := i ≠ j ∧ (q i j ≠ 1 ∨ q j i ≠ 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem augmentedDynkinGraph_adj [One R] (q : Matrix I I R) (i j : I) :
    (augmentedDynkinGraph q).Adj i j ↔ i ≠ j ∧ (q i j ≠ 1 ∨ q j i ≠ 1) := Iff.rfl

theorem diagramGraph_le_augmentedDynkinGraph [CommMonoid R] (q : Matrix I I R) :
    diagramGraph q ≤ augmentedDynkinGraph q := fun _ _ h ↦ by
  rw [diagramGraph_adj, mutualBraiding_def] at h
  refine ⟨h.1, ?_⟩
  by_contra h1
  push Not at h1
  exact h.2 (by rw [h1.1, h1.2, mul_one])

variable [CommRing R]

/-- An element `u : NicholsAlgebra q` is a monomial if it is a product of generators `ι q i`. -/
def IsMonomial (q : Matrix I I R) (u : NicholsAlgebra q) : Prop :=
  ∃ l : List I, (l.map (ι q)).prod = u

theorem isMonomial_def (q : Matrix I I R) (u : NicholsAlgebra q) :
    IsMonomial q u = ∃ l : List I, (l.map (ι q)).prod = u := rfl

@[simp]
theorem isMonomial_list_prod (q : Matrix I I R) (l : List I) :
    IsMonomial q (l.map (ι q)).prod := ⟨l, rfl⟩

/-- Canonical monomial letter-support `\mu(u)` defined via multi-degree projections:
equals `l.toFinset` whenever `u = (l.map (ι q)).prod ≠ 0`, and `∅` when `u = 0`. -/
noncomputable def monomialSupport (q : Matrix I I R) (u : NicholsAlgebra q) : Finset I := by
  classical
  exact if h : ∃ l : List I, (l.map (ι q)).prod = u ∧ u ≠ 0 then
    (h.choose).toFinset else ∅

theorem list_prod_ι_eq_zero_of_multiDeg_ne (q : Matrix I I R) {l₁ l₂ : List I}
    (heq : (l₁.map (ι q)).prod = (l₂.map (ι q)).prod)
    (hdeg : wordMultiDeg (FreeMonoid.ofList l₁) ≠ wordMultiDeg (FreeMonoid.ofList l₂)) :
    (l₁.map (ι q)).prod = 0 := by
  have hm₁ := list_prod_ι_mem_multiDegSubmodule q l₁
  have hm₂ := list_prod_ι_mem_multiDegSubmodule q l₂
  have hp : nicholsMultiDegProj q (wordMultiDeg (FreeMonoid.ofList l₁)) (l₁.map (ι q)).prod =
      nicholsMultiDegProj q (wordMultiDeg (FreeMonoid.ofList l₁)) (l₂.map (ι q)).prod :=
    congrArg _ heq
  rw [(mem_nicholsMultiDegSubmodule_iff q).mp hm₁, ← (mem_nicholsMultiDegSubmodule_iff q).mp hm₂,
    nicholsMultiDegProj_comp_of_ne q hdeg] at hp
  exact hp

/-- Remark (`main.tex` line 138): when a monomial `u ≠ 0` is written in two ways as a product of
generators, its multi-degree is identical and hence its letter-support `l.toFinset` is unique. -/
theorem toFinset_eq_of_list_prod_eq_ne_zero [DecidableEq I] (q : Matrix I I R) {l₁ l₂ : List I}
    (heq : (l₁.map (ι q)).prod = (l₂.map (ι q)).prod) (hne : (l₁.map (ι q)).prod ≠ 0) :
    l₁.toFinset = l₂.toFinset := by
  have hdeg : wordMultiDeg (FreeMonoid.ofList l₁) = wordMultiDeg (FreeMonoid.ofList l₂) := by
    by_contra hne_deg
    exact hne (list_prod_ι_eq_zero_of_multiDeg_ne q heq hne_deg)
  ext a
  have ha := congrArg (fun d : I →₀ ℕ ↦ d a) hdeg
  have hcount : ∀ (l : List I), wordMultiDeg (FreeMonoid.ofList l) a = l.count a := fun l ↦ by
    induction l with
    | nil =>
      rw [wordMultiDeg_ofList_nil, Finsupp.zero_apply, List.count_nil]
    | cons b l ih =>
      rw [wordMultiDeg_ofList_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
      by_cases hba : b = a
      · subst hba; simp [Nat.add_comm]
      · simp [hba]
  rw [hcount l₁, hcount l₂] at ha
  simp only [List.mem_toFinset]
  have h1 : a ∈ l₁ ↔ l₁.count a ≠ 0 :=
    ⟨fun hm ↦ Nat.ne_of_gt (List.count_pos_iff.mpr hm),
     fun hc ↦ List.count_pos_iff.mp (Nat.pos_of_ne_zero hc)⟩
  have h2 : a ∈ l₂ ↔ l₂.count a ≠ 0 :=
    ⟨fun hm ↦ Nat.ne_of_gt (List.count_pos_iff.mpr hm),
     fun hc ↦ List.count_pos_iff.mp (Nat.pos_of_ne_zero hc)⟩
  rw [h1, h2, ha]

@[simp]
theorem monomialSupport_list_prod [DecidableEq I] (q : Matrix I I R) {l : List I}
    (hne : (l.map (ι q)).prod ≠ 0) :
    monomialSupport q (l.map (ι q)).prod = l.toFinset := by
  classical
  have hex : ∃ l' : List I, (l'.map (ι q)).prod = (l.map (ι q)).prod ∧
      (l.map (ι q)).prod ≠ 0 := ⟨l, rfl, hne⟩
  rw [monomialSupport]
  simp only [hex, ↓reduceDIte]
  have hne' : (hex.choose.map (ι q)).prod ≠ 0 := by
    rw [hex.choose_spec.1]; exact hne
  convert toFinset_eq_of_list_prod_eq_ne_zero q hex.choose_spec.1 hne'

@[simp]
theorem monomialSupport_zero (q : Matrix I I R) : monomialSupport q 0 = ∅ := by
  classical
  have hnot : ¬ ∃ l : List I, (l.map (ι q)).prod = (0 : NicholsAlgebra q) ∧
      (0 : NicholsAlgebra q) ≠ 0 := fun ⟨_, _, h0⟩ ↦ h0 rfl
  rw [monomialSupport]
  simp only [hnot, ↓reduceDIte]

@[simp]
theorem monomialSupport_one [Nontrivial R] (q : Matrix I I R) :
    monomialSupport q 1 = ∅ := by
  classical
  have h1 : (1 : NicholsAlgebra q) ≠ 0 := by
    intro h0
    have := congrArg (counit q) h0
    simp at this
  have hprod : (([].map (ι q)) : List (NicholsAlgebra q)).prod = 1 := rfl
  rw [← hprod, monomialSupport_list_prod q (by simp [h1])]
  rfl

/-- Remark (`main.tex` line 138): for `u = 0`, `μ(u)` depends on the factorization — with
`q = [[-1, 1], [1, -1]]`, `x_0^2 = x_0^2 x_1 = 0`, giving both connected `{0}` and disconnected
`{0, 1}`. -/
theorem exists_zero_monomial_connected_and_disconnected :
    let q : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then (-1 : ℚ) else (1 : ℚ)
    (([0, 0] : List (Fin 2)).map (ι q)).prod = (0 : NicholsAlgebra q) ∧
      (([0, 0, 1] : List (Fin 2)).map (ι q)).prod = (0 : NicholsAlgebra q) ∧
      ((diagramGraph q).induce (([0, 0] : List (Fin 2)).toFinset : Set (Fin 2))).Connected ∧
      ¬ ((diagramGraph q).induce
          (([0, 0, 1] : List (Fin 2)).toFinset : Set (Fin 2))).Connected := by
  intro q
  have hsq : ι q 0 ^ 2 = 0 := by
    rw [ι_pow_eq_zero_iff]
    simp [q, QAnalogue.qFactorial_succ, QAnalogue.qInt_succ]
  have hp1 : (([0, 0] : List (Fin 2)).map (ι q)).prod = 0 := by
    simpa [List.prod_cons, sq] using hsq
  have hp2 : (([0, 0, 1] : List (Fin 2)).map (ι q)).prod = 0 := by
    simp [List.prod_cons, ← mul_assoc, ← sq, hsq]
  refine ⟨hp1, hp2, ?_, ?_⟩
  · have : Nonempty (([0, 0] : List (Fin 2)).toFinset : Set (Fin 2)) := ⟨⟨0, by simp⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    subst ha0 hb0
    exact SimpleGraph.Reachable.refl _
  · intro hconn
    have hreach := hconn.preconnected ⟨0, by simp⟩ ⟨1, by simp⟩
    obtain ⟨w⟩ := hreach
    cases w with
    | @cons _ u _ hadj _ =>
      have hadj' : (diagramGraph q).Adj 0 u.1 := hadj
      rw [diagramGraph_adj, mutualBraiding_def] at hadj'
      have hu : u.1 = 0 ∨ u.1 = 1 := Fin.exists_fin_two.mp ⟨u.1, rfl⟩
      rcases hu with hu0 | hu1
      · exact hadj'.1 hu0.symm
      · simp [q, hu1] at hadj'

/-- Connectedness between two monomials `u` and `v` in `Γ_a(V)` (`u ⋄ v`, `main.tex` line 135). -/
def AreMonomialsConnected (q : Matrix I I R) (u v : NicholsAlgebra q) : Prop :=
  ∃ i ∈ monomialSupport q u, ∃ j ∈ monomialSupport q v, (augmentedDynkinGraph q).Adj i j

/-- Disconnectedness between two monomials `u` and `v` in `Γ_a(V)` (`main.tex` lines 135, 177):
no edge of `Γ_a(V)` joins `μ(u)` to `μ(v)`. -/
def AreMonomialsDisconnected (q : Matrix I I R) (u v : NicholsAlgebra q) : Prop :=
  ∀ i ∈ monomialSupport q u, ∀ j ∈ monomialSupport q v, ¬ (augmentedDynkinGraph q).Adj i j

theorem areMonomialsDisconnected_iff_not_connected (q : Matrix I I R) (u v : NicholsAlgebra q) :
    AreMonomialsDisconnected q u v ↔ ¬ AreMonomialsConnected q u v := by
  simp [AreMonomialsDisconnected, AreMonomialsConnected]

end GraphsAndSupport

/-! ### 6. Transport to coordinate-free `BraidedNicholsAlgebra F V` -/

section BraidedSpaceDefs

/-- Ordinary Nichols Lie algebra `\mathfrak{L}^-(V)` inside `BraidedNicholsAlgebra F V`. -/
noncomputable def lieSubalgebraMinusSpace (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [BraidedVectorSpace F V] : Submodule F (BraidedNicholsAlgebra F V) where
  carrier := { x | InLieMinus (R := F) (Set.range (BraidedNicholsAlgebra.ι F V)) x }
  zero_mem' := InLieMinus.zero
  add_mem' := InLieMinus.add
  smul_mem' := InLieMinus.smul

end BraidedSpaceDefs

section BraidedSpaceTransport

variable {I F V : Type*} [Field F] [AddCommGroup V] [Module F V] [BraidedVectorSpace F V]

/-- Braided Lie bracket on `BraidedNicholsAlgebra F V` induced via `equivDiagonalNichols`
under `IsDiagonalBraiding b (valMatrix q)`. -/
noncomputable def braidedBracketSpace (b : Module.Basis I F V) (q : Matrix I I Fˣ)
    (hdiag : IsDiagonalBraiding b (valMatrix q)) (x y : BraidedNicholsAlgebra F V) :
    BraidedNicholsAlgebra F V :=
  let e := BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag
  e.symm (braidedBracket (valMatrix q) (e x) (e y))

/-- Nichols braided Lie algebra `\mathfrak{L}(V)` inside `BraidedNicholsAlgebra F V`
under `IsDiagonalBraiding b (valMatrix q)`. -/
noncomputable def braidedLieSubalgebraSpace (b : Module.Basis I F V) (q : Matrix I I Fˣ)
    (hdiag : IsDiagonalBraiding b (valMatrix q)) : Submodule F (BraidedNicholsAlgebra F V) :=
  (braidedLieSubalgebra (valMatrix q)).comap
    (BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag).toLinearMap

theorem mem_braidedLieSubalgebraSpace_iff (b : Module.Basis I F V) (q : Matrix I I Fˣ)
    (hdiag : IsDiagonalBraiding b (valMatrix q)) (x : BraidedNicholsAlgebra F V) :
    x ∈ braidedLieSubalgebraSpace b q hdiag ↔
      BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag x ∈
        braidedLieSubalgebra (valMatrix q) := Iff.rfl

theorem ι_mem_lieSubalgebraMinusSpace (v : V) :
    BraidedNicholsAlgebra.ι F V v ∈ lieSubalgebraMinusSpace F V :=
  InLieMinus.mem ⟨v, rfl⟩

theorem lieBracketMinus_mem_lieSubalgebraMinusSpace {x y : BraidedNicholsAlgebra F V}
    (hx : x ∈ lieSubalgebraMinusSpace F V) (hy : y ∈ lieSubalgebraMinusSpace F V) :
    lieBracketMinus (R := F) x y ∈ lieSubalgebraMinusSpace F V :=
  InLieMinus.bracket hx hy

theorem equivDiagonalNichols_lieSubalgebraMinusSpace (b : Module.Basis I F V)
    (q : Matrix I I Fˣ) (hdiag : IsDiagonalBraiding b (valMatrix q))
    (x : BraidedNicholsAlgebra F V) :
    x ∈ lieSubalgebraMinusSpace F V ↔
      BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag x ∈
        lieSubalgebraMinus (valMatrix q) := by
  let e := BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag
  have he_br : ∀ a b : BraidedNicholsAlgebra F V,
      e (lieBracketMinus (R := F) a b) = lieBracketMinus (R := F) (e a) (e b) := fun a b ↦ by
    simp [lieBracketMinus_apply]
  have he_symm_br : ∀ a b : NicholsAlgebra (valMatrix q),
      e.symm (lieBracketMinus (R := F) a b) =
        lieBracketMinus (R := F) (e.symm a) (e.symm b) := fun a b ↦ by
    simp [lieBracketMinus_apply]
  constructor
  · intro hx
    induction hx with
    | mem h =>
      rcases h with ⟨v, rfl⟩
      rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [map_sum, map_smul, BraidedNicholsAlgebra.equivDiagonalNichols_ι]
      exact sum_mem fun i _ ↦
        (lieSubalgebraMinus (valMatrix q)).smul_mem _ (ι_mem_lieSubalgebraMinus (valMatrix q) i)
    | zero => rw [map_zero]; exact (lieSubalgebraMinus _).zero_mem
    | add _ _ ihx ihy => rw [map_add]; exact (lieSubalgebraMinus _).add_mem ihx ihy
    | smul r _ ihx => rw [map_smul]; exact (lieSubalgebraMinus _).smul_mem r ihx
    | bracket _ _ ihx ihy => rw [he_br]; exact InLieMinus.bracket ihx ihy
  · intro hx
    have hsymm : e.symm (e x) ∈ lieSubalgebraMinusSpace F V := by
      have hy : InLieMinus (R := F) (Set.range (ι (valMatrix q))) (e x) := hx
      generalize h_ex : e x = y at hy
      clear h_ex
      induction hy with
      | mem h =>
        rcases h with ⟨i, rfl⟩
        rw [show e.symm (ι (valMatrix q) i) = BraidedNicholsAlgebra.ι F V (b i) by
          simp [e]]
        exact ι_mem_lieSubalgebraMinusSpace (b i)
      | zero => rw [map_zero]; exact (lieSubalgebraMinusSpace F V).zero_mem
      | add _ _ ihx ihy => rw [map_add]; exact (lieSubalgebraMinusSpace F V).add_mem ihx ihy
      | smul r _ ihx => rw [map_smul]; exact (lieSubalgebraMinusSpace F V).smul_mem r ihx
      | bracket _ _ ihx ihy => rw [he_symm_br]; exact InLieMinus.bracket ihx ihy
    simpa [e] using hsymm

end BraidedSpaceTransport

end Papers.arxiv_1810_05951

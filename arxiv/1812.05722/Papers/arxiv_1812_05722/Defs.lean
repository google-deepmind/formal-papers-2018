module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Mecheri, Sid Ahmed Ould Ahmed
   Mahmoud, "Classes of operators related to m-isometric operators", arXiv:1812.05722,
   https://arxiv.org/abs/1812.05722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation

/-!
# Core Definitions: $m$-Isometries, $(m, C)$-Isometries, and $n$-Quasi-$(m, C)$-Isometries

Foundational operator classes, operator-conjugation identities, endomorphism recursion, and
symmetric bilinear polarization for Salah Mecheri and Sid Ahmed Ould Ahmed Mahmoud,
*Classes of operators related to $m$-isometric operators* (`arXiv:1812.05722`), formalized in Lean
with standard Lean axioms:

1. **Operator conjugation `conjOp` ($A \mapsto C A C$)**: additive, conjugate-scalar, finite-sum,
   involution, adjoint, and operator-norm identities (`main.tex`, lines 63–69).
2. **$m$-isometries, $n$-quasi-$m$-isometries, $(m, C)$-isometries, and
   $n$-quasi-$(m, C)$-isometries**: defining operator polynomials `mIsometryOp` and `mcIsometryOp`
   ($\Lambda_m(T)$), norm-square equivalence (`isMIsometry_iff_norm_sq`), and inclusion/monotonicity
   properties (`main.tex`, lines 71–113 and 268–270).
3. **Endomorphism recursion and symmetric bilinear polarization**: the linear operator endomorphism
   `mcDeltaEnd` ($X \mapsto T^* X (C T C) - X$), power identity `(mcDeltaEnd C T ^ m) 1 =
   mcIsometryOp m C T`, successor recursion $\Lambda_{m+1}(T) = T^* \Lambda_m(T) (C T C) -
   \Lambda_m(T)$, and inner-product polarization (`main.tex`, lines 275 and 320–323).

## Main declarations

- `Papers.arxiv_1812_05722.conjOp_zero`, `Papers.arxiv_1812_05722.conjOp_add`,
  `Papers.arxiv_1812_05722.conjOp_sub`, `Papers.arxiv_1812_05722.conjOp_neg`,
  `Papers.arxiv_1812_05722.conjOp_smul`, `Papers.arxiv_1812_05722.conjOp_nsmul`,
  `Papers.arxiv_1812_05722.conjOp_zsmul`, `Papers.arxiv_1812_05722.conjOp_sum`,
  `Papers.arxiv_1812_05722.conjOp_conjOp`, `Papers.arxiv_1812_05722.adjoint_conjOp`,
  `Papers.arxiv_1812_05722.norm_conjOp`.
- `Papers.arxiv_1812_05722.mIsometryOp`, `Papers.arxiv_1812_05722.IsMIsometry`,
  `Papers.arxiv_1812_05722.IsNQuasiMIsometry`,
  `Papers.arxiv_1812_05722.isMIsometry_iff_norm_sq`,
  `Papers.arxiv_1812_05722.mcIsometryOp`, `Papers.arxiv_1812_05722.IsMCIsometry`,
  `Papers.arxiv_1812_05722.IsNQuasiMCIsometry`.
- `Papers.arxiv_1812_05722.mcDeltaEnd`,
  `Papers.arxiv_1812_05722.mcIsometryOp_eq_mcDeltaEnd_pow`,
  `Papers.arxiv_1812_05722.mcIsometryOp_succ`,
  `Papers.arxiv_1812_05722.mcIsometryOp_eq_zero_iff_inner`,
  `Papers.arxiv_1812_05722.isMCIsometry_iff_inner`.

## Source correspondence

- `main.tex` (`arXiv:1812.05722`):
  - Conjugation and $(C T C)^* = C T^* C$, $(C T C)^k = C T^k C$ (lines 63–69):
    `adjoint_conjOp`, `norm_conjOp`.
  - Equations `(1.1)`–`(1.5)` and $\Lambda_m(T)$ definition (lines 71–113, 268–270):
    `mIsometryOp`, `IsMIsometry`, `isMIsometry_iff_norm_sq`, `IsNQuasiMIsometry`,
    `mcIsometryOp`, `IsMCIsometry`, `IsNQuasiMCIsometry`,
    `IsMCIsometry.isNQuasiMCIsometry`, `IsNQuasiMCIsometry.mono_quasi`.
  - Recursion $\Lambda_{m+1}(T) = T^* \Lambda_m(T) (C T C) - \Lambda_m(T)$ and inner-product
    characterization (lines 275, 320–323): `mcDeltaEnd`, `mcIsometryOp_eq_mcDeltaEnd_pow`,
    `mcIsometryOp_succ`, `isMCIsometry_iff_inner`.
-/

@[expose] public section

namespace Papers.arxiv_1812_05722

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace
open scoped InnerProductSpace

/-! ### 1. Operator Conjugation Algebraic and Norm Identities -/

section ConjOpAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugating the zero operator by `C` gives `0`. -/
@[simp]
theorem conjOp_zero (C : H ≃ₗᵢ⋆[ℂ] H) : conjOp C (0 : H →L[ℂ] H) = 0 := by
  ext x
  simp

/-- Operator conjugation `conjOp C` preserves addition. -/
@[simp]
theorem conjOp_add (C : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    conjOp C (A + B) = conjOp C A + conjOp C B := by
  ext x
  simp

/-- Operator conjugation `conjOp C` preserves subtraction. -/
@[simp]
theorem conjOp_sub (C : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    conjOp C (A - B) = conjOp C A - conjOp C B := by
  ext x
  simp

/-- Operator conjugation `conjOp C` commutes with negation. -/
@[simp]
theorem conjOp_neg (C : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    conjOp C (-A) = -conjOp C A := by
  ext x
  simp

/-- Operator conjugation `conjOp C` is conjugate-linear in complex scalars:
`conjOp C (c • A) = conj c • conjOp C A`. -/
@[simp]
theorem conjOp_smul (C : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (A : H →L[ℂ] H) :
    conjOp C (c • A) = starRingEnd ℂ c • conjOp C A := by
  ext x
  simp [map_smulₛₗ]

/-- Operator conjugation `conjOp C` commutes with `ℕ`-scalar multiplication. -/
theorem conjOp_nsmul (C : H ≃ₗᵢ⋆[ℂ] H) (n : ℕ) (A : H →L[ℂ] H) :
    conjOp C (n • A) = n • conjOp C A := by
  ext x
  simp

/-- Operator conjugation `conjOp C` commutes with `ℤ`-scalar multiplication. -/
theorem conjOp_zsmul (C : H ≃ₗᵢ⋆[ℂ] H) (n : ℤ) (A : H →L[ℂ] H) :
    conjOp C (n • A) = n • conjOp C A := by
  ext x
  simp

/-- Operator conjugation `conjOp C` distributes over finite sums. -/
@[simp]
theorem conjOp_sum {ι : Type*} (C : H ≃ₗᵢ⋆[ℂ] H) (s : Finset ι) (f : ι → H →L[ℂ] H) :
    conjOp C (∑ i ∈ s, f i) = ∑ i ∈ s, conjOp C (f i) := by
  ext x
  simp

/-- When `C` is a conjugation ($C^2 = I$), `conjOp C` is an involution on `H →L[ℂ] H`. -/
theorem conjOp_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (A : H →L[ℂ] H) :
    conjOp C (conjOp C A) = A := by
  ext x
  simp [hC.apply_apply]

/-- When `C` is a conjugation on a complete Hilbert space, `(C A C)^* = C A^* C`. -/
theorem adjoint_conjOp [CompleteSpace H] {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (A : H →L[ℂ] H) : (conjOp C A).adjoint = conjOp C A.adjoint := by
  rw [eq_comm]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
  rw [conjOp_apply, conjOp_apply]
  calc
    ⟪C (A.adjoint (C x)), y⟫_ℂ = ⟪C (A.adjoint (C x)), C (C y)⟫_ℂ := by rw [hC.apply_apply y]
    _ = ⟪C y, A.adjoint (C x)⟫_ℂ := inner_conjLinearIsometryEquiv C _ _
    _ = ⟪A (C y), C x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A (C y) (C x)
    _ = ⟪C (C x), C (A (C y))⟫_ℂ := (inner_conjLinearIsometryEquiv C _ _).symm
    _ = ⟪x, C (A (C y))⟫_ℂ := by rw [hC.apply_apply x]

/-- Operator conjugation by an antiunitary equivalence preserves the operator norm. -/
@[simp]
theorem norm_conjOp (C : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) : ‖conjOp C A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    rw [conjOp_apply, C.norm_map]
    exact (A.le_opNorm (C x)).trans_eq (by rw [C.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : x = C (C.symm x) := (C.apply_symm_apply x).symm
    calc
      ‖A x‖ = ‖C (A (C (C.symm x)))‖ := by rw [C.norm_map, ← hx]
      _ = ‖conjOp C A (C.symm x)‖ := by rw [conjOp_apply]
      _ ≤ ‖conjOp C A‖ * ‖C.symm x‖ := (conjOp C A).le_opNorm (C.symm x)
      _ = ‖conjOp C A‖ * ‖x‖ := by rw [C.symm.norm_map]

end ConjOpAPI

/-! ### 2. $m$-Isometries, $n$-Quasi-$m$-Isometries, $(m, C)$-Isometries, and
$n$-Quasi-$(m, C)$-Isometries -/

section IsometryDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_pow_eq (T : H →L[ℂ] H) (k : ℕ) : (T ^ k).adjoint = T.adjoint ^ k := by
  simp [← star_eq_adjoint, star_pow]

/-- Defining operator polynomial $\sum_{k=0}^{m} (-1)^k \binom{m}{k} (T^*)^{m-k} T^{m-k}$ of an
$m$-isometry (`main.tex`, equation `(1.1)`). -/
noncomputable def mIsometryOp (m : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (m + 1),
    ((-1 : ℤ) ^ k * (m.choose k : ℤ)) • ((T.adjoint ^ (m - k)) * (T ^ (m - k)))

/-- Definitional expansion of `mIsometryOp`. -/
theorem mIsometryOp_def (m : ℕ) (T : H →L[ℂ] H) :
    mIsometryOp m T =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ k * (m.choose k : ℤ)) • ((T.adjoint ^ (m - k)) * (T ^ (m - k))) :=
  rfl

/-- Index-reversed expansion of `mIsometryOp`:
$\sum_{j=0}^{m} (-1)^{m-j} \binom{m}{j} (T^*)^j T^j$ (`main.tex`, equation `(1.1)`). -/
theorem mIsometryOp_eq_sum_pow (m : ℕ) (T : H →L[ℂ] H) :
    mIsometryOp m T =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) • ((T.adjoint ^ j) * (T ^ j)) := by
  rw [mIsometryOp_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_one_sub_one, Nat.sub_sub_self hjm, Nat.choose_symm hjm]

/-- At order `0`, `mIsometryOp 0 T = 1`. -/
@[simp]
theorem mIsometryOp_zero (T : H →L[ℂ] H) : mIsometryOp 0 T = 1 := by
  simp [mIsometryOp_def]

/-- At order `1`, `mIsometryOp 1 T = T.adjoint * T - 1`. -/
@[simp]
theorem mIsometryOp_one (T : H →L[ℂ] H) : mIsometryOp 1 T = T.adjoint * T - 1 := by
  rw [mIsometryOp_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

/-- `T : H →L[ℂ] H` is an *$m$-isometry* if `mIsometryOp m T = 0` (`main.tex`, equation `(1.1)`). -/
def IsMIsometry (m : ℕ) (T : H →L[ℂ] H) : Prop :=
  mIsometryOp m T = 0

/-- Definitional expansion of `IsMIsometry`. -/
theorem isMIsometry_def (m : ℕ) (T : H →L[ℂ] H) :
    IsMIsometry m T = (mIsometryOp m T = 0) :=
  rfl

/-- Operator-polynomial characterization of `IsMIsometry`. -/
@[grind =]
theorem isMIsometry_iff {m : ℕ} {T : H →L[ℂ] H} :
    IsMIsometry m T ↔ mIsometryOp m T = 0 :=
  Iff.rfl

/-- `T : H →L[ℂ] H` is an *$n$-quasi-$m$-isometry* if `(T^*)^n mIsometryOp m T T^n = 0`
(`main.tex`, equation `(1.3)`). -/
def IsNQuasiMIsometry (n m : ℕ) (T : H →L[ℂ] H) : Prop :=
  (T.adjoint ^ n) * mIsometryOp m T * (T ^ n) = 0

/-- Definitional expansion of `IsNQuasiMIsometry`. -/
theorem isNQuasiMIsometry_def (n m : ℕ) (T : H →L[ℂ] H) :
    IsNQuasiMIsometry n m T = ((T.adjoint ^ n) * mIsometryOp m T * (T ^ n) = 0) :=
  rfl

/-- Operator-polynomial characterization of `IsNQuasiMIsometry`. -/
@[grind =]
theorem isNQuasiMIsometry_iff {n m : ℕ} {T : H →L[ℂ] H} :
    IsNQuasiMIsometry n m T ↔ (T.adjoint ^ n) * mIsometryOp m T * (T ^ n) = 0 :=
  Iff.rfl

/-- Equivalence between the operator equation `IsMIsometry m T` and the norm-square identity
$\sum_{k=0}^{m} (-1)^{m-k} \binom{m}{k} \|T^k x\|^2 = 0$ (`main.tex`, equations `(1.1)`–`(1.2)`). -/
theorem isMIsometry_iff_norm_sq {m : ℕ} {T : H →L[ℂ] H} :
    IsMIsometry m T ↔
      ∀ x : H,
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) * ‖(T ^ k) x‖ ^ 2 = 0 := by
  rw [isMIsometry_iff, ← coe_inj, show ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 from rfl,
    ← inner_map_self_eq_zero]
  refine forall_congr' fun x ↦ ?_
  have hinner : ⟪(mIsometryOp m T : H →ₗ[ℂ] H) x, x⟫_ℂ =
      ((∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) * ‖(T ^ k) x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪mIsometryOp m T x, x⟫_ℂ = _
    rw [mIsometryOp_eq_sum_pow, sum_apply, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_left, map_intCast, mul_apply_eq_comp,
      ← adjoint_pow_eq, adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hinner, Complex.ofReal_eq_zero]

/-- Defining operator polynomial
$\Lambda_m(T) = \sum_{k=0}^{m} (-1)^k \binom{m}{k} (T^*)^{m-k} C T^{m-k} C$ of an
$(m, C)$-isometry (`main.tex`, equations `(1.4)` and line 269). -/
noncomputable def mcIsometryOp (m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (m + 1),
    ((-1 : ℤ) ^ k * (m.choose k : ℤ)) •
      ((T.adjoint ^ (m - k)) * conjOp C (T ^ (m - k)))

/-- Definitional expansion of `mcIsometryOp`. -/
theorem mcIsometryOp_def (m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    mcIsometryOp m C T =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ k * (m.choose k : ℤ)) •
          ((T.adjoint ^ (m - k)) * conjOp C (T ^ (m - k))) :=
  rfl

/-- `T : H →L[ℂ] H` is an *$(m, C)$-isometry* if `mcIsometryOp m C T = 0` (`main.tex`,
equation `(1.4)` and line 269). -/
def IsMCIsometry (m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  mcIsometryOp m C T = 0

/-- Definitional expansion of `IsMCIsometry`. -/
theorem isMCIsometry_def (m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    IsMCIsometry m C T = (mcIsometryOp m C T = 0) :=
  rfl

/-- Operator-polynomial characterization of `IsMCIsometry`. -/
@[grind =]
theorem isMCIsometry_iff {m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} :
    IsMCIsometry m C T ↔ mcIsometryOp m C T = 0 :=
  Iff.rfl

/-- `T : H →L[ℂ] H` is an *$n$-quasi-$(m, C)$-isometry* if `(T^*)^n mcIsometryOp m C T T^n = 0`
(`main.tex`, equation `(1.5)`). -/
def IsNQuasiMCIsometry (n m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  (T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n) = 0

/-- Definitional expansion of `IsNQuasiMCIsometry`. -/
theorem isNQuasiMCIsometry_def (n m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    IsNQuasiMCIsometry n m C T = ((T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n) = 0) :=
  rfl

/-- Operator-polynomial characterization of `IsNQuasiMCIsometry`. -/
@[grind =]
theorem isNQuasiMCIsometry_iff {n m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} :
    IsNQuasiMCIsometry n m C T ↔ (T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n) = 0 :=
  Iff.rfl

/-- Index-reversed expansion of `mcIsometryOp`:
$\Lambda_m(T) = \sum_{j=0}^{m} (-1)^{m-j} \binom{m}{j} (T^*)^j C T^j C$. -/
theorem mcIsometryOp_eq_sum_pow (m : ℕ) (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    mcIsometryOp m C T =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) •
          ((T.adjoint ^ j) * conjOp C (T ^ j)) := by
  rw [mcIsometryOp_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_one_sub_one, Nat.sub_sub_self hjm, Nat.choose_symm hjm]

/-- At order `0`, `mcIsometryOp 0 C T = 1` for a conjugation `C`. -/
@[simp]
theorem mcIsometryOp_zero {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T : H →L[ℂ] H) : mcIsometryOp 0 C T = 1 := by
  simp [mcIsometryOp_def, hC.conjOp_one]

/-- At order `1`, `mcIsometryOp 1 C T = T.adjoint * conjOp C T - 1` for a conjugation `C`. -/
@[simp]
theorem mcIsometryOp_one {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T : H →L[ℂ] H) : mcIsometryOp 1 C T = T.adjoint * conjOp C T - 1 := by
  rw [mcIsometryOp_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hC.conjOp_one, sub_eq_add_neg]

/-- A `0`-quasi-`(m, C)`-isometry is equivalently an `(m, C)`-isometry. -/
@[simp]
theorem isNQuasiMCIsometry_zero_left {m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} :
    IsNQuasiMCIsometry 0 m C T ↔ IsMCIsometry m C T := by
  simp [isNQuasiMCIsometry_iff, isMCIsometry_iff]

/-- Every `(m, C)`-isometry is an `n`-quasi-`(m, C)`-isometry for every `n : ℕ`
(`main.tex`, line 112). -/
theorem IsMCIsometry.isNQuasiMCIsometry {m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (h : IsMCIsometry m C T) (n : ℕ) : IsNQuasiMCIsometry n m C T := by
  rw [isNQuasiMCIsometry_iff, isMCIsometry_iff.mp h, mul_zero, zero_mul]

/-- Monotonicity in the quasi-order `n`: an `n`-quasi-`(m, C)`-isometry is an
`l`-quasi-`(m, C)`-isometry whenever `n ≤ l`. -/
theorem IsNQuasiMCIsometry.mono_quasi {n l m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (h : IsNQuasiMCIsometry n m C T) (hnl : n ≤ l) : IsNQuasiMCIsometry l m C T := by
  rw [isNQuasiMCIsometry_iff] at h ⊢
  have hl1 : T.adjoint ^ l = T.adjoint ^ (l - n) * T.adjoint ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnl]
  have hl2 : T ^ l = T ^ n * T ^ (l - n) := by
    rw [← pow_add, Nat.add_sub_of_le hnl]
  calc
    (T.adjoint ^ l) * mcIsometryOp m C T * (T ^ l)
        = (T.adjoint ^ (l - n)) * ((T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n)) *
            (T ^ (l - n)) := by
          rw [hl1, hl2]
          noncomm_ring
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- For `1 ≤ m` and a conjugation `C`, the identity operator satisfies `mcIsometryOp m C 1 = 0`. -/
theorem mcIsometryOp_one_op {m : ℕ} (hm : 1 ≤ m) {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) : mcIsometryOp m C (1 : H →L[ℂ] H) = 0 := by
  rw [mcIsometryOp_def]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ k * (m.choose k : ℤ)) •
        (((1 : H →L[ℂ] H).adjoint ^ (m - k)) * conjOp C ((1 : H →L[ℂ] H) ^ (m - k))) =
      ((-1 : ℤ) ^ k * (m.choose k : ℤ)) • (1 : H →L[ℂ] H) := by
    intro k _
    rw [show (1 : H →L[ℂ] H).adjoint = 1 from adjoint_id, one_pow, hC.conjOp_one, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  have hsum : ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) = 0 := by
    have hbinom := (add_pow (-1 : ℤ) (1 : ℤ) m).symm
    simpa [zero_pow (show m ≠ 0 by omega)] using hbinom
  rw [hsum, zero_smul]

/-- For `1 ≤ m` and a conjugation `C`, the identity operator `1` is an `(m, C)`-isometry. -/
theorem isMCIsometry_one {m : ℕ} (hm : 1 ≤ m) {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) : IsMCIsometry m C (1 : H →L[ℂ] H) :=
  isMCIsometry_iff.mpr (mcIsometryOp_one_op hm hC)

end IsometryDefs

/-! ### 3. Operator Endomorphism `mcDeltaEnd`, Recursion, and Symmetric Bilinear Polarization -/

section PolarizeHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Symmetric conjugate-bilinear polarization identity for `⟪u, A (C v)⟫_ℂ`. -/
theorem polarize_symm_conj_bilinear {C : H ≃ₗᵢ⋆[ℂ] H} {A : H →L[ℂ] H}
    (hsymm : ∀ u v : H, ⟪u, A (C v)⟫_ℂ = ⟪v, A (C u)⟫_ℂ) (u v : H) :
    (2 : ℂ) * ⟪u, A (C v)⟫_ℂ =
      ⟪u + v, A (C (u + v))⟫_ℂ - ⟪u, A (C u)⟫_ℂ - ⟪v, A (C v)⟫_ℂ := by
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, hsymm v u]
  ring

end PolarizeHelper

section DeltaAndPolarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Linear operator endomorphism $X \mapsto T^* X (C T C) - X$ generating $\Lambda_m(T)$ on `1`. -/
noncomputable def mcDeltaEnd (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    Module.End ℂ (H →L[ℂ] H) where
  toFun X := T.adjoint * X * conjOp C T - X
  map_add' X Y := by
    simp only [mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_sub]

/-- Definitional expansion of `mcDeltaEnd`. -/
theorem mcDeltaEnd_def (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    mcDeltaEnd C T =
      { toFun := fun X ↦ T.adjoint * X * conjOp C T - X
        map_add' := fun X Y ↦ by simp only [mul_add, add_mul]; abel
        map_smul' := fun c X ↦ by
          simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_sub] } :=
  rfl

/-- Evaluation of `mcDeltaEnd`. -/
@[simp, grind =]
theorem mcDeltaEnd_apply (C : H ≃ₗᵢ⋆[ℂ] H) (T X : H →L[ℂ] H) :
    mcDeltaEnd C T X = T.adjoint * X * conjOp C T - X :=
  rfl

private noncomputable def mcMulEnd (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    Module.End ℂ (H →L[ℂ] H) where
  toFun X := T.adjoint * X * conjOp C T
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private lemma mcMulEnd_pow_one (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    ∀ j : ℕ, (mcMulEnd C T ^ j) 1 = (T.adjoint ^ j) * (conjOp C T ^ j)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', mul_apply_eq_comp, mcMulEnd_pow_one C T j]
    change T.adjoint * ((T.adjoint ^ j) * (conjOp C T ^ j)) * conjOp C T = _
    rw [← mul_assoc, ← pow_succ', mul_assoc, ← pow_succ]

private lemma neg_one_end_pow_apply {V : Type*} [AddCommGroup V] [Module ℂ V] :
    ∀ k : ℕ, ∀ v : V, ((-1 : Module.End ℂ V) ^ k) v = ((-1 : ℤ) ^ k) • v
  | 0, v => by simp
  | k + 1, v => by
    rw [pow_succ', mul_apply_eq_comp, neg_one_end_pow_apply k v, pow_succ']
    simp

/-- Iterating `mcDeltaEnd C T` on `1` produces `mcIsometryOp m C T` when `C` is a conjugation. -/
theorem mcIsometryOp_eq_mcDeltaEnd_pow {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (m : ℕ) (T : H →L[ℂ] H) :
    (mcDeltaEnd C T ^ m) 1 = mcIsometryOp m C T := by
  have hsplit_end : mcDeltaEnd C T = mcMulEnd C T + (-1) := by
    ext X
    simp [mcDeltaEnd_apply, mcMulEnd, sub_eq_add_neg]
  rw [hsplit_end, ((Commute.one_right (mcMulEnd C T)).neg_right).add_pow m, LinearMap.sum_apply,
    mcIsometryOp_eq_sum_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, natCast_apply_eq_smul,
    neg_one_end_pow_apply, map_zsmul, map_nsmul, mcMulEnd_pow_one, ← hC.conjOp_pow]
  rw [← natCast_zsmul, smul_smul]

/-- Order-successor recursion $\Lambda_{m+1}(T) = T^* \Lambda_m(T) (C T C) - \Lambda_m(T)$
(`main.tex`, line 275, Chō–Ko–Lee [CKL]). -/
theorem mcIsometryOp_succ {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (m : ℕ) (T : H →L[ℂ] H) :
    mcIsometryOp (m + 1) C T =
      T.adjoint * mcIsometryOp m C T * conjOp C T - mcIsometryOp m C T := by
  rw [← mcIsometryOp_eq_mcDeltaEnd_pow hC, ← mcIsometryOp_eq_mcDeltaEnd_pow hC, pow_succ',
    mul_apply_eq_comp, mcDeltaEnd_apply]

/-- Inner-product expansion of `⟪x, mcIsometryOp m C T (C y)⟫_ℂ`. -/
theorem inner_mcIsometryOp_conj {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (m : ℕ) (T : H →L[ℂ] H) (x y : H) :
    ⟪x, mcIsometryOp m C T (C y)⟫_ℂ =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) • ⟪(T ^ j) x, C ((T ^ j) y)⟫_ℂ := by
  rw [mcIsometryOp_eq_sum_pow, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_right, mul_apply_eq_comp,
    conjOp_apply, hC.apply_apply y, ← adjoint_pow_eq, adjoint_inner_right,
    ← smul_eq_mul, Int.cast_smul_eq_zsmul ℂ]

/-- Symmetry of the conjugate-bilinear pairing `⟪x, mcIsometryOp m C T (C y)⟫_ℂ`. -/
theorem inner_mcIsometryOp_conj_comm {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (m : ℕ) (T : H →L[ℂ] H) (x y : H) :
    ⟪x, mcIsometryOp m C T (C y)⟫_ℂ = ⟪y, mcIsometryOp m C T (C x)⟫_ℂ := by
  rw [inner_mcIsometryOp_conj hC, inner_mcIsometryOp_conj hC]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  calc
    ⟪(T ^ j) x, C ((T ^ j) y)⟫_ℂ = ⟪C (C ((T ^ j) x)), C ((T ^ j) y)⟫_ℂ := by
      rw [hC.apply_apply]
    _ = ⟪(T ^ j) y, C ((T ^ j) x)⟫_ℂ := inner_conjLinearIsometryEquiv C _ _

/-- Symmetric bilinear polarization characterization of `mcIsometryOp m C T = 0` (`main.tex`,
lines 320–323). -/
theorem mcIsometryOp_eq_zero_iff_inner {m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H} :
    mcIsometryOp m C T = 0 ↔
      ∀ x : H,
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) • ⟪(T ^ j) x, C ((T ^ j) x)⟫_ℂ = 0 := by
  simp only [← inner_mcIsometryOp_conj hC m T]
  constructor
  · intro h x
    simp [h]
  · intro hdiag
    ext z
    rw [zero_apply, ← inner_self_eq_zero (𝕜 := ℂ)]
    have hpol := fun u v ↦ polarize_symm_conj_bilinear (inner_mcIsometryOp_conj_comm hC m T) u v
    have hzero : ∀ u v : H, ⟪u, mcIsometryOp m C T (C v)⟫_ℂ = 0 := by
      intro u v
      have h2 := hpol u v
      rw [hdiag (u + v), hdiag u, hdiag v, sub_zero, sub_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    simpa [hC.apply_apply z] using hzero (mcIsometryOp m C T z) (C z)

/-- Symmetric bilinear inner-product characterization of `IsMCIsometry m C T` (`main.tex`,
lines 320–323). -/
theorem isMCIsometry_iff_inner {m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {T : H →L[ℂ] H} :
    IsMCIsometry m C T ↔
      ∀ x : H,
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) • ⟪(T ^ j) x, C ((T ^ j) x)⟫_ℂ = 0 :=
  isMCIsometry_iff.trans (mcIsometryOp_eq_zero_iff_inner hC)

end DeltaAndPolarization

end Papers.arxiv_1812_05722

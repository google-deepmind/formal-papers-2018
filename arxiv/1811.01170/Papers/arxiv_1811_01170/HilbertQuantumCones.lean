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

public import Papers.arxiv_1811_01170.HilbertUnitalCone

import Mathlib.Analysis.Matrix.PosDef

/-!
# Quantum Cones `C_l, C_o, C_u` on `(H, e)` and Polar Characterizations (Section 3.5)

Formalization of Section 3.5 (`\label{subsecUCHE1}`, lines 1874–2138) of Anar Dosi's paper
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking
maps* (`arXiv:1811.01170`): matrix amplifications of the orthogonal projections `ϕ_e` and `φ_e`,
orthogonal matrix slices `M(H)^e`, `M(H)_h^e`, unit balls `\mathfrak{H}_h^e`, `\mathfrak{B}_h^e`,
`\mathfrak{K}_h^e`, the quantum cones `\mathfrak{C}_l`, `\mathfrak{C}_o`, `\mathfrak{C}_u` on
`(H, e)`, Proposition `\label{lHS21}`, and the direct boundedness proof of unitality for
`\mathfrak{C}_o` and `\mathfrak{C}_u`.

## Main declarations

* `Papers.«arxiv-1811.01170».perpMatrixSet`, `hermPerpMatrixSet`, `matHilbHermPerpBall`,
  `ohHermPerpBall`, `scaledMatHilbHermPerpBall`: orthogonal matrix slices `M(H)^e`, `M(H)_h^e`
  and quantum balls `\mathfrak{H}_h^e`, `\mathfrak{B}_h^e`, `\mathfrak{K}_h^e`.
* `Papers.«arxiv-1811.01170».lowerHilbertQuantumCone`, `ohQuantumCone`,
  `upperHilbertQuantumCone`: the quantum cones `\mathfrak{C}_l`, `\mathfrak{C}_o`, `\mathfrak{C}_u`
  on `(H, e)`.
* `Papers.«arxiv-1811.01170».lowerHilbertQuantumCone_eq_quantumPolar`,
  `ohQuantumCone_eq_quantumPolar`, `upperHilbertQuantumCone_eq_quantumPolar`, `lHS21`:
  Proposition `\label{lHS21}` (polar representations, inclusions `\mathfrak{C}_l ⊆q \mathfrak{C}_o
  ⊆q \mathfrak{C}_u`, separation, weak closedness, unitality, and quantizations of `hilbertCone e`).
* `Papers.«arxiv-1811.01170».mem_lowerHilbertQuantumCone_iff_projPerp_zero`,
  `levelOneSlice_lowerHilbertQuantumCone`, `lHS21_lowerCone_counterexample`: exact collapse of
  `\mathfrak{C}_l` to `{A • e_n : A ≥ 0}` due to unbounded `m^{1/2}` scaling across all `m`, with
  explicit 2-dimensional counterexample when `dim H ≥ 2`.

## Source correspondence

* `main.tex`, Section 3.5 (lines 1874–2138): `\label{subsecUCHE1}`,
  `\label{lHS21}`, and Remark (lines 2115–2137).

## Formalization notes

In Section 3.5 (lines 1937 and 1972–1973 / 2106–2111), `\mathfrak{C}_l ∩ M_n(H)` quantifies over
all `m ∈ ℕ` and `a ∈ M_{n,m}(ℂ)` with factor `m^{-1/2}`, which forces `ζ_0 = 0` as `m → ∞`.
Consequently `\mathfrak{C}_l ∩ H = ℝ_{≥ 0} e` rather than `\mathfrak{c}` (and `\mathfrak{C}_l` is
not unital) whenever `dim_ℂ H ≥ 2`; see `mem_lowerHilbertQuantumCone_iff_projPerp_zero` and
`lHS21_lowerCone_counterexample`. The polar identity `\mathfrak{C}_l = (\overline{\mathfrak{K}_h^e}
+ \overline{\mathfrak{e}})^⊞`, the inclusions `\mathfrak{C}_l ⊆ \mathfrak{C}_o ⊆ \mathfrak{C}_u`,
and all statements for `\mathfrak{C}_o` and `\mathfrak{C}_u` hold unconditionally as stated.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Matrix Projections `ϕ_e^{(n)}`, `φ_e^{(n)}` and Orthogonal Quantum Balls -/

section MatrixProjectionsAndBalls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix amplification `ϕ_e^{(n)}(ζ) = ⟪ζ, \overline{e}⟫ e^{⊕ n}` (lines 1881–1885). -/
theorem map_projAlong_eq (e : H) {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    ζ.map (projAlong e) = Matrix.of fun i j ↦ coeffMatrix ζ e i j • e := by
  ext i j; simp [projAlong_apply, coeffMatrix_apply]

/-- Matrix amplification `φ_e^{(n)}(ζ) = ζ - ⟪ζ, \overline{e}⟫ e^{⊕ n}` (lines 1888–1895). -/
theorem map_projPerp_eq (e : H) {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    ζ.map (projPerp e) = ζ - Matrix.of fun i j ↦ coeffMatrix ζ e i j • e := by
  ext i j; simp [projPerp_apply, coeffMatrix_apply]

/-- Entrywise Hilbert norm contractivity `‖φ_e^{(n)}(ζ)‖_2 ≤ ‖ζ‖_2` (line 1898). -/
theorem matHilbNorm_projPerp_le {e : H} (he_norm : ‖e‖ = 1) {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) :
    matHilbNorm (ζ.map (projPerp e)) ≤ matHilbNorm ζ := by
  refine (sq_le_sq₀ (matHilbNorm_nonneg _) (matHilbNorm_nonneg _)).mp ?_
  rw [matHilbNorm_sq, matHilbNorm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.map_apply]
  have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq he_norm (ζ i j)
  linarith [sq_nonneg ‖⟪e, ζ i j⟫_ℂ‖]

/-- Coarse bound `‖φ_e^{(n)}(ζ)‖_o ≤ 2 ‖ζ‖_o` noted in line 1893 (follows from complete
contractivity `ohMatrixNorm_projPerp_le`). -/
theorem ohMatrixNorm_projPerp_le_two_mul {e : H} (he_norm : ‖e‖ = 1) {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) :
    ohMatrixNorm (ζ.map (projPerp e)) ≤ 2 * ohMatrixNorm ζ :=
  (ohMatrixNorm_projPerp_le he_norm ζ).trans (by linarith [ohMatrixNorm_nonneg ζ])

/-- Bimodule equivariance `(a ζ b)_0 = a ζ_0 b` (lines 1903–1905). -/
theorem opBimodule_map_projPerp (e : H) {p m n q : ℕ} (a : Matrix (Fin p) (Fin m) ℂ)
    (ζ : Matrix (Fin m) (Fin n) H) (b : Matrix (Fin n) (Fin q) ℂ) :
    (Matrix.opBimodule a ζ b).map (projPerp e) = Matrix.opBimodule a (ζ.map (projPerp e)) b :=
  Matrix.map_opBimodule (projPerp e) a ζ b

omit [InnerProductSpace ℂ H] in
@[simp] theorem matHilbNorm_zero {m n : ℕ} :
    matHilbNorm (0 : Matrix (Fin m) (Fin n) H) = 0 :=
  sq_eq_zero_iff.mp (by simp [matHilbNorm_sq])

@[simp] theorem matHilbNorm_neg {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    matHilbNorm (-ζ) = matHilbNorm ζ := by
  simpa using matHilbNorm_smul (-1 : ℝ) ζ

@[simp] theorem coeffMatrix_map_projPerp_self {e : H} (he_norm : ‖e‖ = 1) {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) :
    coeffMatrix (ζ.map (projPerp e)) e = 0 := by
  ext i j
  simp only [coeffMatrix_apply, Matrix.map_apply, inner_projPerp_eq_zero he_norm, Matrix.zero_apply]

theorem coeffMatrix_map_projPerp_of_inner_zero (e : H) {f : H} (hef : ⟪e, f⟫_ℂ = 0) {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) :
    coeffMatrix (ζ.map (projPerp e)) f = coeffMatrix ζ f := by
  have hfe : ⟪f, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hef, map_zero]
  ext i j; simp [coeffMatrix_apply, projPerp_apply, inner_sub_right, inner_smul_right, hfe]

theorem conjTranspose_map_projPerp [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    {e : H} (he_star : star e = e) {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    (ζ.map (projPerp e))ᴴ = (ζᴴ).map (projPerp e) := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_projPerp he_star]

/-- The orthogonal matrix quantum set `M(H)^e = {ζ ∈ M(H) | ⟪ζ, \overline{e}⟫ = 0}`
(lines 1945–1947). -/
def perpMatrixSet (e : H) : QuantumSet H :=
  fun n ↦ {ζ : Matrix (Fin n) (Fin n) H | coeffMatrix ζ e = 0}

theorem perpMatrixSet_def (e : H) :
    perpMatrixSet e = fun n ↦ {ζ : Matrix (Fin n) (Fin n) H | coeffMatrix ζ e = 0} := rfl

@[simp] theorem mem_perpMatrixSet_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ perpMatrixSet e n ↔ coeffMatrix ζ e = 0 := Iff.rfl

section WithStarBalls

variable [Star H]

/-- The Hermitian orthogonal matrix quantum set `M(H)_h^e = M(H)_h ∩ M(H)^e` (lines 1947–1948). -/
def hermPerpMatrixSet (e : H) : QuantumSet H :=
  QuantumSet.hermitian H ∩q perpMatrixSet e

/-- The Hilbert-norm Hermitian orthogonal unit ball `\mathfrak{H}_h^e = \mathfrak{H}_h ∩ M(H)_h^e`
(lines 1948–1951). -/
def matHilbHermPerpBall (e : H) : QuantumSet H :=
  matHilbBall ∩q hermPerpMatrixSet e

/-- The operator-Hilbert Hermitian orthogonal unit ball
`\mathfrak{B}_h^e = \mathfrak{B}_h ∩ M(H)_h^e` (lines 1951–1953). -/
def ohHermPerpBall (e : H) : QuantumSet H :=
  ohBall ∩q hermPerpMatrixSet e

/-- The scaled Hilbert-norm quantum set `\mathfrak{K}_h^e = (n^{1/2} \mathfrak{H}_h^e)_n`
(lines 1954–1955). -/
def scaledMatHilbHermPerpBall (e : H) : QuantumSet H :=
  fun n : ℕ ↦ (Real.sqrt (n : ℝ) •q matHilbHermPerpBall e) n

theorem hermPerpMatrixSet_def (e : H) :
    hermPerpMatrixSet e = QuantumSet.hermitian H ∩q perpMatrixSet e := rfl

theorem matHilbHermPerpBall_def (e : H) :
    matHilbHermPerpBall e = matHilbBall ∩q hermPerpMatrixSet e := rfl

theorem ohHermPerpBall_def (e : H) :
    ohHermPerpBall e = ohBall ∩q hermPerpMatrixSet e := rfl

theorem scaledMatHilbHermPerpBall_def (e : H) :
    scaledMatHilbHermPerpBall e = fun n : ℕ ↦ (Real.sqrt (n : ℝ) •q matHilbHermPerpBall e) n := rfl

@[simp] theorem mem_hermPerpMatrixSet_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ hermPerpMatrixSet e n ↔ ζᴴ = ζ ∧ coeffMatrix ζ e = 0 := Iff.rfl

@[simp] theorem mem_matHilbHermPerpBall_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ matHilbHermPerpBall e n ↔ matHilbNorm ζ ≤ 1 ∧ ζᴴ = ζ ∧ coeffMatrix ζ e = 0 := Iff.rfl

@[simp] theorem mem_ohHermPerpBall_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ ohHermPerpBall e n ↔ ohMatrixNorm ζ ≤ 1 ∧ ζᴴ = ζ ∧ coeffMatrix ζ e = 0 := Iff.rfl

@[simp] theorem mem_scaledMatHilbHermPerpBall_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ scaledMatHilbHermPerpBall e n ↔
      ∃ η ∈ matHilbHermPerpBall e n, ζ = Real.sqrt (n : ℝ) • η := Iff.rfl

/-- Ball inclusion `\mathfrak{H}_h^e ⊆q \mathfrak{B}_h^e` (lines 2074–2079). -/
theorem matHilbHermPerpBall_subset_ohHermPerpBall (e : H) :
    matHilbHermPerpBall e ⊆q ohHermPerpBall e := fun _ ζ h ↦ by
  rw [mem_matHilbHermPerpBall_iff] at h
  exact (mem_ohHermPerpBall_iff ζ).mpr ⟨(lHS11_norm_bounds ζ).1.trans h.1, h.2⟩

end WithStarBalls

section NormCharacterizationAndInclusions

variable [StarAddMonoid H] [StarModule ℂ H]

theorem mem_scaledMatHilbHermPerpBall_iff_norm {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ scaledMatHilbHermPerpBall e n ↔
      matHilbNorm ζ ≤ Real.sqrt (n : ℝ) ∧ ζᴴ = ζ ∧ coeffMatrix ζ e = 0 := by
  rw [mem_scaledMatHilbHermPerpBall_iff]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [mem_matHilbHermPerpBall_iff] at hη
    rcases hη with ⟨hη_norm, hη_star, hη_perp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [matHilbNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hη_norm
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul, star_trivial]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ Real.sqrt (n : ℝ) • M i j) hη_star
    · ext i j
      have h0 : ⟪e, η i j⟫_ℂ = 0 :=
        congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hη_perp
      simp [coeffMatrix_apply, ← Complex.coe_smul, inner_smul_right, h0]
  · rintro ⟨hζ_norm, hζ_star, hζ_perp⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, (mem_matHilbHermPerpBall_iff 0).mpr
        ⟨by simp, Matrix.conjTranspose_zero, ?_⟩, Subsingleton.elim _ _⟩
      ext i; exact Fin.elim0 i
    · have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      refine ⟨(Real.sqrt (n : ℝ))⁻¹ • ζ, (mem_matHilbHermPerpBall_iff _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [matHilbNorm_smul, abs_of_pos (inv_pos.mpr hpos)]
        exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hζ_norm)
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul, star_trivial]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ (Real.sqrt (n : ℝ))⁻¹ • M i j) hζ_star
      · ext i j
        have h0 : ⟪e, ζ i j⟫_ℂ = 0 :=
          congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hζ_perp
        simp [coeffMatrix_apply, ← Complex.coe_smul, inner_smul_right, h0]
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `\mathfrak{K}_h^e` is levelwise convex over `ℝ` (line 1955). -/
theorem convex_scaledMatHilbHermPerpBall (e : H) (n : ℕ) :
    Convex ℝ (scaledMatHilbHermPerpBall e n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_scaledMatHilbHermPerpBall_iff_norm] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · have htri : matHilbNorm (a • x + b • y) ≤ a * matHilbNorm x + b * matHilbNorm y := by
      refine (sq_le_sq₀ (matHilbNorm_nonneg _)
        (add_nonneg (mul_nonneg ha (matHilbNorm_nonneg x))
          (mul_nonneg hb (matHilbNorm_nonneg y)))).mp ?_
      rw [matHilbNorm_sq]
      have hle : ∑ i : Fin n, ∑ j : Fin n, ‖(a • x + b • y) i j‖ ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, (a * ‖x i j‖ + b * ‖y i j‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have h1 : ‖a • x i j + b • y i j‖ ≤ a * ‖x i j‖ + b * ‖y i j‖ :=
            (norm_add_le _ _).trans_eq (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      refine hle.trans ?_
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (a * ‖x i j‖ + b * ‖y i j‖) ^ 2 =
          a ^ 2 * matHilbNorm x ^ 2 + b ^ 2 * matHilbNorm y ^ 2 +
            2 * a * b * ∑ i : Fin n, ∑ j : Fin n, ‖x i j‖ * ‖y i j‖ := by
        rw [matHilbNorm_sq, matHilbNorm_sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcs : ∑ i : Fin n, ∑ j : Fin n, ‖x i j‖ * ‖y i j‖ ≤ matHilbNorm x * matHilbNorm y := by
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n × Fin n))
          (fun p ↦ ‖x p.1 p.2‖) (fun p ↦ ‖y p.1 p.2‖)
        simp only [Fintype.sum_prod_type, ← matHilbNorm_sq,
          Real.sqrt_sq (matHilbNorm_nonneg _)] at h1
        exact h1
      rw [hexp]
      nlinarith [mul_nonneg ha hb]
    calc matHilbNorm (a • x + b • y)
        ≤ a * matHilbNorm x + b * matHilbNorm y := htri
      _ ≤ a * Real.sqrt (n : ℝ) + b * Real.sqrt (n : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = (a + b) * Real.sqrt (n : ℝ) := by ring
      _ = Real.sqrt (n : ℝ) := by rw [hab, one_mul]
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, star_add,
      star_smul, star_trivial]
    have hx' := congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i j) hx.2.1
    have hy' := congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i j) hy.2.1
    simp only [Matrix.conjTranspose_apply] at hx' hy'
    rw [hx', hy']
  · ext i j
    have hx' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hx.2.2
    have hy' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hy.2.2
    simp only [coeffMatrix_apply, Matrix.zero_apply] at hx' hy' ⊢
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      ← Complex.coe_smul, ← Complex.coe_smul, inner_add_right, inner_smul_right, inner_smul_right,
      hx', hy']
    simp

/-- Ball inclusion `\mathfrak{B}_h^e ⊆q \mathfrak{K}_h^e` (lines 2074–2079). -/
theorem ohHermPerpBall_subset_scaledMatHilbHermPerpBall (e : H) :
    ohHermPerpBall e ⊆q scaledMatHilbHermPerpBall e := fun n ζ h ↦ by
  rw [mem_ohHermPerpBall_iff] at h
  exact (mem_scaledMatHilbHermPerpBall_iff_norm ζ).mpr
    ⟨(lHS11_norm_bounds ζ).2.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) h.1), h.2.1, h.2.2⟩

end NormCharacterizationAndInclusions

end MatrixProjectionsAndBalls

/-! ### 2. Quantum Cones `C_l, C_o, C_u` on `(H, e)` (Section 3.5, lines 1906–1940) -/

section QuantumConesOnHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section ConeDefs

variable [Star H]

/-- Lower quantum cone `\mathfrak{C}_l` on `(H, e)` (lines 1910–1913):
`ζ ∈ \mathfrak{C}_l ∩ M_n(H)` iff `ζᴴ = ζ` and
`‖a^* ζ_0 a‖_2 ≤ m^{-1/2} Re τ(⟪a^* ζ a, \overline{e}⟫)` for all `m ∈ ℕ` and `a ∈ M_{n,m}(ℂ)`. -/
def lowerHilbertQuantumCone (e : H) : QuantumSet H :=
  fun n ↦ {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧
    ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        (Real.sqrt m)⁻¹ * ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re}

/-- Operator Hilbert quantum cone `\mathfrak{C}_o` on `(H, e)` (lines 1915–1919):
`ζ ∈ \mathfrak{C}_o ∩ M_n(H)` iff `ζᴴ = ζ` and
`‖a^* ζ_0 a‖_{so} ≤ Re τ(⟪a^* ζ a, \overline{e}⟫)` for all `m ∈ ℕ` and `a ∈ M_{n,m}(ℂ)`. -/
def ohQuantumCone (e : H) : QuantumSet H :=
  fun n ↦ {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧
    ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      soMatrixNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re}

/-- Upper quantum cone `\mathfrak{C}_u` on `(H, e)` (lines 1920–1924):
`ζ ∈ \mathfrak{C}_u ∩ M_n(H)` iff `ζᴴ = ζ` and
`‖a^* ζ_0 a‖_2 ≤ Re τ(⟪a^* ζ a, \overline{e}⟫)` for all `m ∈ ℕ` and `a ∈ M_{n,m}(ℂ)`. -/
def upperHilbertQuantumCone (e : H) : QuantumSet H :=
  fun n ↦ {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧
    ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re}

theorem lowerHilbertQuantumCone_def (e : H) : lowerHilbertQuantumCone e = fun n ↦
    {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        (Real.sqrt m)⁻¹ * ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re} := rfl

theorem ohQuantumCone_def (e : H) : ohQuantumCone e = fun n ↦
    {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      soMatrixNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re} := rfl

theorem upperHilbertQuantumCone_def (e : H) : upperHilbertQuantumCone e = fun n ↦
    {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re} := rfl

@[simp] theorem mem_lowerHilbertQuantumCone_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ lowerHilbertQuantumCone e n ↔ ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        (Real.sqrt m)⁻¹ * ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re := Iff.rfl

@[simp] theorem mem_ohQuantumCone_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ ohQuantumCone e n ↔ ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      soMatrixNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re := Iff.rfl

@[simp] theorem mem_upperHilbertQuantumCone_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ upperHilbertQuantumCone e n ↔ ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re := Iff.rfl

end ConeDefs

/-! ### 3. Polar Representations and Proposition `\label{lHS21}` -/

section PolarAndLHS21

private lemma soMatrixNorm_eq_sSup {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    soMatrixNorm ζ = sSup {‖scalarMatrixPairing hilbertPairing n n ζ w‖ |
      w ∈ QuantumSet.map toConj (ohBall (H := H)) n} := rfl

/-- Pairing with `\overline{e}^{⊕ m}` equals `τ(⟪ξ, \overline{e}⟫)` (lines 1931–1933). -/
theorem scalarMatrixPairing_unit_eq_trace_coeffMatrix (e : H) {m : ℕ}
    (ξ : Matrix (Fin m) (Fin m) H) :
    scalarMatrixPairing hilbertPairing m m ξ (Matrix.diagonal fun _ : Fin m ↦ toConj e) =
      (coeffMatrix ξ e).trace := by
  have hdiag : (Matrix.diagonal fun _ : Fin m ↦ toConj e) =
      Matrix.of fun i j : Fin m ↦ (1 : Matrix (Fin m) (Fin m) ℂ) i j • toConj e := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, (fND ξ 1 e).1, (fND ξ 1 e).2, Matrix.transpose_one, Matrix.one_mul]

/-- Pairing with `\overline{η}` for `η ∈ M_n(H)^e` depends only on `ζ_0 = φ_e^{(n)}(ζ)`
(lines 1988–1994). -/
theorem scalarMatrixPairing_eq_projPerp_of_mem_perp (e : H) {n : ℕ}
    (ζ : Matrix (Fin n) (Fin n) H) {η : Matrix (Fin n) (Fin n) H} (hη : η ∈ perpMatrixSet e n) :
    scalarMatrixPairing hilbertPairing n n ζ (η.map toConj) =
      scalarMatrixPairing hilbertPairing n n (ζ.map (projPerp e)) (η.map toConj) := by
  simp only [scalarMatrixPairing_apply, hilbertPairing_apply, Matrix.map_apply, ofConj_toConj,
    projPerp_apply, inner_sub_right, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : ⟪e, η i j⟫_ℂ = 0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hη
  have h0' : ⟪η i j, e⟫_ℂ = 0 := by rw [← inner_conj_symm, h0, map_zero]
  rw [h0', mul_zero, sub_zero]

variable [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

theorem coeffMatrix_isHermitian_of_hermitian {e : H} (he_star : star e = e) {n : ℕ}
    {ζ : Matrix (Fin n) (Fin n) H} (hζ : ζᴴ = ζ) :
    (coeffMatrix ζ e).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, coeffMatrix_apply]
  have hij : star (ζ j i) = ζ i j := congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i j) hζ
  rw [← hij, inner_star_right, he_star]

theorem trace_coeffMatrix_im_eq_zero {e : H} (he_star : star e = e) {n : ℕ}
    {ζ : Matrix (Fin n) (Fin n) H} (hζ : ζᴴ = ζ) :
    ((coeffMatrix ζ e).trace).im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hii : star (ζ i i) = ζ i i := congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i i) hζ
  exact inner_real_of_hermitian hii he_star

omit [IsHilbertStarSpace H] in
/-- Dual norm identity `sup |⟨ζ_0, \overline{\mathfrak{H}_h^e}⟩| = ‖ζ_0‖_2` for
`ζ_0 ∈ M_n(H)_h^e` (lines 2024–2034). -/
theorem sSup_pairing_matHilbHermPerpBall_eq {e : H} {n : ℕ} {ζ₀ : Matrix (Fin n) (Fin n) H}
    (hζ₀ : ζ₀ ∈ hermPerpMatrixSet e n) :
    sSup {‖scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)‖ |
      η ∈ matHilbHermPerpBall e n} = matHilbNorm ζ₀ := by
  rw [mem_hermPerpMatrixSet_iff] at hζ₀
  let S : Set ℝ := {‖scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)‖ |
    η ∈ matHilbHermPerpBall e n}
  have h0_mem : (0 : Matrix (Fin n) (Fin n) H) ∈ matHilbHermPerpBall e n :=
    (mem_matHilbHermPerpBall_iff 0).mpr
      ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩
  have hub : ∀ r ∈ S, r ≤ matHilbNorm ζ₀ := by
    rintro _ ⟨η, hη, rfl⟩
    exact (remlHS ζ₀ η).trans
      (mul_le_of_le_one_right (matHilbNorm_nonneg ζ₀) ((mem_matHilbHermPerpBall_iff η).mp hη).1)
  refine le_antisymm (csSup_le ⟨_, 0, h0_mem, rfl⟩ hub) ?_
  by_cases h0 : matHilbNorm ζ₀ = 0
  · rw [h0]; exact (norm_nonneg _).trans (le_csSup ⟨matHilbNorm ζ₀, hub⟩ ⟨0, h0_mem, rfl⟩)
  · have hpos : 0 < matHilbNorm ζ₀ := lt_of_le_of_ne (matHilbNorm_nonneg ζ₀) (Ne.symm h0)
    let c : ℝ := (matHilbNorm ζ₀)⁻¹
    let η : Matrix (Fin n) (Fin n) H := c • ζ₀
    have hη_mem : η ∈ matHilbHermPerpBall e n := (mem_matHilbHermPerpBall_iff η).mpr
      ⟨by rw [matHilbNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'],
       by ext i j; simp only [η, Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul,
            star_trivial]; exact congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ c • M i j) hζ₀.1,
       by ext i j; have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hζ₀.2
          simp only [coeffMatrix_apply, Matrix.zero_apply] at hij ⊢
          rw [show η i j = (c : ℂ) • ζ₀ i j from (Complex.coe_smul c (ζ₀ i j)).symm,
            inner_smul_right, hij, mul_zero]⟩
    have hval : ‖scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)‖ = matHilbNorm ζ₀ := by
      have hmap : η.map toConj = (c : ℂ) • (ζ₀.map toConj) := by
        ext i j; simp [η, ← Complex.coe_smul]
      rw [hmap, map_smul, ← matHilbNorm_sq_eq_scalarMatrixPairing, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _))]
      field_simp [c, hpos.ne']
    rw [← hval]; exact le_csSup ⟨matHilbNorm ζ₀, hub⟩ ⟨η, hη_mem, rfl⟩

/-- Dual norm identity `sup |⟨ζ_0, \overline{\mathfrak{B}_h^e}⟩| = ‖ζ_0‖_{so}` for
`ζ_0 ∈ M_n(H)_h^e` (lines 2056–2063). -/
theorem sSup_pairing_ohHermPerpBall_eq {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {n : ℕ} {ζ₀ : Matrix (Fin n) (Fin n) H} (hζ₀ : ζ₀ ∈ hermPerpMatrixSet e n) :
    sSup {‖scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)‖ |
      η ∈ ohHermPerpBall e n} = soMatrixNorm ζ₀ := by
  rw [mem_hermPerpMatrixSet_iff] at hζ₀
  let S : Set ℝ := {‖scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)‖ |
    η ∈ ohHermPerpBall e n}
  let T : Set ℝ := {‖scalarMatrixPairing hilbertPairing n n ζ₀ w‖ |
    w ∈ QuantumSet.map toConj (ohBall (H := H)) n}
  have h0_oh : (0 : Matrix (Fin n) (Fin n) H) ∈ ohHermPerpBall e n :=
    (mem_ohHermPerpBall_iff 0).mpr
      ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩
  have hSne : S.Nonempty := ⟨_, 0, h0_oh, rfl⟩
  have hTbdd : BddAbove T := ⟨Real.sqrt (n : ℝ) * matHilbNorm ζ₀, by
    rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
    calc ‖scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)‖
        ≤ matHilbNorm ζ₀ * matHilbNorm η := remlHS ζ₀ η
      _ ≤ matHilbNorm ζ₀ * (Real.sqrt (n : ℝ) * ohMatrixNorm η) :=
          mul_le_mul_of_nonneg_left (lHS11_norm_bounds η).2 (matHilbNorm_nonneg ζ₀)
      _ ≤ matHilbNorm ζ₀ * (Real.sqrt (n : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _)) (matHilbNorm_nonneg ζ₀)
      _ = Real.sqrt (n : ℝ) * matHilbNorm ζ₀ := by ring⟩
  have hST : S ⊆ T := by
    rintro _ ⟨η, hη, rfl⟩
    rw [mem_ohHermPerpBall_iff] at hη
    exact ⟨η.map toConj, ⟨η, hη.1, rfl⟩, rfl⟩
  have hSbdd : BddAbove S := hTbdd.mono hST
  rw [soMatrixNorm_eq_sSup]
  refine le_antisymm (csSup_le_csSup hTbdd hSne hST) ?_
  refine csSup_le ⟨_, (0 : Matrix (Fin n) (Fin n) H).map toConj, ⟨0, by simp, rfl⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  set z : ℂ := scalarMatrixPairing hilbertPairing n n ζ₀ (η.map toConj)
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact (norm_nonneg _).trans (le_csSup hSbdd ⟨0, h0_oh, rfl⟩)
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let c : ℂ := z / (‖z‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by simp [c, Complex.norm_real, div_self hz_pos.ne']
    let η₁ : Matrix (Fin n) (Fin n) H := c • η
    have hη₁_norm : ohMatrixNorm η₁ ≤ 1 := by rw [ohMatrixNorm_smul, hc_norm, one_mul]; exact hη
    let η₂ : Matrix (Fin n) (Fin n) H := ((2 : ℝ)⁻¹ : ℂ) • (η₁ + η₁ᴴ)
    have hη₂_herm : η₂ᴴ = η₂ := by
      simp [η₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
    have hη₂_norm : ohMatrixNorm η₂ ≤ 1 := by
      rw [ohMatrixNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
      have hadd : ohMatrixNorm (η₁ + η₁ᴴ) ≤ 2 :=
        (ohMatrixNorm_add_le η₁ η₁ᴴ).trans (by rw [ohMatrixNorm_star]; linarith)
      linarith
    let η₃ : Matrix (Fin n) (Fin n) H := η₂.map (projPerp e)
    have hη₃_mem : η₃ ∈ ohHermPerpBall e n :=
      (mem_ohHermPerpBall_iff η₃).mpr
        ⟨(ohMatrixNorm_projPerp_le he_norm η₂).trans hη₂_norm,
          by rw [conjTranspose_map_projPerp he_star, hη₂_herm],
          coeffMatrix_map_projPerp_self he_norm η₂⟩
    have hp₁ : scalarMatrixPairing hilbertPairing n n ζ₀ (η₁.map toConj) = (‖z‖ : ℂ) := by
      have hmap : η₁.map toConj = star c • (η.map toConj) := by ext i j; simp [η₁]
      rw [hmap, map_smul, smul_eq_mul]
      change star c * z = (‖z‖ : ℂ)
      have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      simp only [c, map_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div]
      rw [← Complex.star_def, hzz]
      push_cast; field_simp [hne_c]
    have hp₂ : scalarMatrixPairing hilbertPairing n n ζ₀ (η₂.map toConj) = (‖z‖ : ℂ) := by
      have hmap : η₂.map toConj =
          ((2 : ℝ)⁻¹ : ℂ) • (η₁.map toConj + (η₁.map toConj)ᴴ) := by
        ext i j; simp [η₂, toConj_smul]
      have hconj : scalarMatrixPairing hilbertPairing n n ζ₀ ((η₁.map toConj)ᴴ) = (‖z‖ : ℂ) := by
        rw [isDualStarPair_hilbertPairing.scalarMatrixPairing_conjTranspose, hζ₀.1, hp₁,
          Complex.star_def, Complex.conj_ofReal]
      rw [hmap, map_smul, map_add, hp₁, hconj, smul_eq_mul]
      push_cast; ring
    have hp₃ : scalarMatrixPairing hilbertPairing n n ζ₀ (η₃.map toConj) = (‖z‖ : ℂ) := by
      have heq : scalarMatrixPairing hilbertPairing n n ζ₀ (η₃.map toConj) =
          scalarMatrixPairing hilbertPairing n n ζ₀ (η₂.map toConj) := by
        simp only [η₃, scalarMatrixPairing_apply, hilbertPairing_apply, Matrix.map_apply,
          ofConj_toConj, projPerp_apply, inner_sub_left, inner_smul_left]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h0 : ⟪e, ζ₀ i j⟫_ℂ = 0 :=
          congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hζ₀.2
        rw [h0, mul_zero, sub_zero]
      rw [heq, hp₂]
    have hnorm₃ : ‖scalarMatrixPairing hilbertPairing n n ζ₀ (η₃.map toConj)‖ = ‖z‖ := by
      rw [hp₃, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
    rw [← hnorm₃]
    exact le_csSup hSbdd ⟨η₃, hη₃_mem, rfl⟩

/-- Master polar equivalence for quantum cones defined by symmetric Hermitian-orthogonal balls
`B ⊆q M(H)_h^e` (unifying lines 1977–2073). -/
private lemma mem_quantumPolar_shiftedBall_iff {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    (B : QuantumSet H) (hB_sub : B ⊆q hermPerpMatrixSet e)
    (hB_zero : ∀ m, (0 : Matrix (Fin m) (Fin m) H) ∈ B m)
    (hB_neg : ∀ m (η : Matrix (Fin m) (Fin m) H), η ∈ B m → -η ∈ B m)
    (N : ∀ m : ℕ, Matrix (Fin m) (Fin m) H → ℝ)
    (hN : ∀ (m : ℕ) (ξ₀ : Matrix (Fin m) (Fin m) H), ξ₀ ∈ hermPerpMatrixSet e m →
      BddAbove {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ | η ∈ B m} ∧
      sSup {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ | η ∈ B m} = N m ξ₀)
    {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj B +q QuantumSet.unitSet (toConj e)) n ↔
      ζᴴ = ζ ∧ ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
        N m (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
          ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re := by
  rw [mem_quantumPolar_iff]
  refine and_congr_right fun hζ ↦ ?_
  have hw_herm : ∀ (m : ℕ) (w : Matrix (Fin m) (Fin m) (ConjHilbert H)),
      w ∈ (QuantumSet.map toConj B +q QuantumSet.unitSet (toConj e)) m → wᴴ = w := by
    rintro m _ ⟨_, ⟨η, hη, rfl⟩, _, hu, rfl⟩
    have hu_eq : _ = Matrix.diagonal (fun _ : Fin m ↦ toConj e) := hu
    have hη_hp := (mem_hermPerpMatrixSet_iff η).mp (hB_sub m hη)
    rw [hu_eq, Matrix.conjTranspose_add, map_toConj_conjTranspose, hη_hp.1]
    congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp [he_star]
    · simp [hij, Ne.symm hij]
  have hflip_psd : ∀ (m : ℕ) (w : Matrix (Fin m) (Fin m) (ConjHilbert H)),
      wᴴ = w →
      ((matrixPairingProd hilbertPairing.flip w ζ).PosSemidef ↔
        ∀ a : Matrix (Fin n) (Fin m) ℂ,
          0 ≤ scalarMatrixPairing hilbertPairing m m (Matrix.opBimodule aᴴ ζ a) w) := by
    intro m w hw
    have hre : matrixPairingProd hilbertPairing.flip w ζ =
        (matrixPairingProd hilbertPairing ζ w).submatrix
          (Equiv.prodComm (Fin n) (Fin m)).symm (Equiv.prodComm (Fin n) (Fin m)).symm := by
      ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply]
    rw [hre, Matrix.posSemidef_submatrix_equiv, ← Matrix.nonneg_iff_posSemidef,
      matrixPairingProd_nonneg_iff]
    exact and_iff_right (isDualStarPair_hilbertPairing.matrixPairingProd_isHermitian hζ hw)
  have hstep : ∀ (m : ℕ) (a : Matrix (Fin n) (Fin m) ℂ),
      (∀ η ∈ B m, 0 ≤ scalarMatrixPairing hilbertPairing m m (Matrix.opBimodule aᴴ ζ a)
        (η.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e))) ↔
      N m (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a) ≤
        ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re := by
    intro m a
    let ξ : Matrix (Fin m) (Fin m) H := Matrix.opBimodule aᴴ ζ a
    let ξ₀ : Matrix (Fin m) (Fin m) H := Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a
    have hξ_herm : ξᴴ = ξ := opBimodule_conjTranspose_isHermitian a hζ
    have hξ₀_eq : ξ₀ = ξ.map (projPerp e) := (opBimodule_map_projPerp e aᴴ ζ a).symm
    have hξ₀_herm : ξ₀ᴴ = ξ₀ := by rw [hξ₀_eq, conjTranspose_map_projPerp he_star, hξ_herm]
    have hξ₀_perp : coeffMatrix ξ₀ e = 0 := by
      rw [hξ₀_eq]; exact coeffMatrix_map_projPerp_self he_norm ξ
    have hξ₀_mem : ξ₀ ∈ hermPerpMatrixSet e m :=
      (mem_hermPerpMatrixSet_iff ξ₀).mpr ⟨hξ₀_herm, hξ₀_perp⟩
    obtain ⟨hbdd, hsSup⟩ := hN m ξ₀ hξ₀_mem
    have him_pair : ∀ η ∈ B m,
        (scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)).im = 0 := by
      intro η hη
      have hη_hp := (mem_hermPerpMatrixSet_iff η).mp (hB_sub m hη)
      have hst := isDualStarPair_hilbertPairing.scalarMatrixPairing_star_eq hξ₀_herm
        (by rw [map_toConj_conjTranspose, hη_hp.1])
      rw [Complex.star_def] at hst
      exact Complex.conj_eq_iff_im.mp hst
    have hpair_eq : ∀ η ∈ B m,
        scalarMatrixPairing hilbertPairing m m ξ
          (η.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)) =
        (((scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)).re +
          ((coeffMatrix ξ e).trace).re : ℝ) : ℂ) := by
      intro η hη
      have hη_hp := (mem_hermPerpMatrixSet_iff η).mp (hB_sub m hη)
      rw [map_add,
        scalarMatrixPairing_eq_projPerp_of_mem_perp e ξ ((mem_perpMatrixSet_iff η).mpr hη_hp.2),
        ← hξ₀_eq, scalarMatrixPairing_unit_eq_trace_coeffMatrix]
      have hreal₁ := him_pair η hη
      have hreal₂ : ((coeffMatrix ξ e).trace).im = 0 := trace_coeffMatrix_im_eq_zero he_star hξ_herm
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re]
      · simp only [Complex.add_im, Complex.ofReal_im, hreal₁, hreal₂, add_zero]
    have hnorm_re : ∀ η ∈ B m,
        ‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ =
          |(scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)).re| := by
      intro η hη
      have him := him_pair η hη
      conv_lhs =>
        rw [show scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj) =
          (((scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)).re : ℝ) : ℂ) from
            Complex.ext rfl him]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hsSup]
    constructor
    · intro hall
      refine csSup_le ⟨_, 0, hB_zero m, rfl⟩ ?_
      rintro _ ⟨η, hη, rfl⟩
      rw [hnorm_re η hη, abs_le]
      have h1 := (Complex.nonneg_iff.mp ((hpair_eq η hη) ▸ hall η hη)).1
      have h2 := (Complex.nonneg_iff.mp ((hpair_eq (-η) (hB_neg m η hη)) ▸
        hall (-η) (hB_neg m η hη))).1
      have hneg_map : (-η).map toConj = -(η.map toConj) := by ext i j; simp
      rw [Complex.ofReal_re] at h1 h2
      rw [hneg_map, map_neg, Complex.neg_re] at h2
      exact ⟨by linarith, by linarith⟩
    · intro hle η hη
      rw [hpair_eq η hη, Complex.nonneg_iff]
      refine ⟨?_, by simp⟩
      simp only [Complex.ofReal_re]
      have h1 : |(scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)).re| ≤
          ((coeffMatrix ξ e).trace).re := by
        rw [← hnorm_re η hη]
        exact (le_csSup hbdd ⟨η, hη, rfl⟩).trans hle
      linarith [(abs_le.mp h1).1]
  constructor
  · intro h m a
    refine (hstep m a).mp fun η hη ↦ ?_
    let w := η.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)
    have hw_mem : w ∈ (QuantumSet.map toConj B +q QuantumSet.unitSet (toConj e)) m :=
      ⟨η.map toConj, ⟨η, hη, rfl⟩, _, rfl, rfl⟩
    exact (hflip_psd m w (hw_herm m w hw_mem)).mp (h m w hw_mem) a
  · rintro h m _ ⟨_, ⟨η, hη, rfl⟩, _, hu, rfl⟩
    have hu_eq : _ = Matrix.diagonal (fun _ : Fin m ↦ toConj e) := hu
    rw [hu_eq]
    let w := η.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)
    have hw_mem : w ∈ (QuantumSet.map toConj B +q QuantumSet.unitSet (toConj e)) m :=
      ⟨η.map toConj, ⟨η, hη, rfl⟩, _, rfl, rfl⟩
    exact (hflip_psd m w (hw_herm m w hw_mem)).mpr fun a ↦ (hstep m a).mpr (h m a) η hη

/-- **Proposition `\label{lHS21}` (upper cone polar identity, line 1968)**:
`\mathfrak{C}_u = (\overline{\mathfrak{H}_h^e} + \overline{\mathfrak{e}})^⊞`. -/
theorem upperHilbertQuantumCone_eq_quantumPolar {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) :
    upperHilbertQuantumCone e =
      quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj (matHilbHermPerpBall e) +q QuantumSet.unitSet (toConj e)) := by
  ext n ζ
  symm
  refine mem_quantumPolar_shiftedBall_iff he_star he_norm (matHilbHermPerpBall e)
    (fun _ η h ↦ (mem_hermPerpMatrixSet_iff η).mpr ((mem_matHilbHermPerpBall_iff η).mp h).2)
    (fun m ↦ (mem_matHilbHermPerpBall_iff 0).mpr
      ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩)
    (fun m η h ↦ by
      rw [mem_matHilbHermPerpBall_iff] at h ⊢
      exact ⟨by simpa using h.1, by rw [Matrix.conjTranspose_neg, h.2.1],
        by ext i j; have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) h.2.2
           simp only [coeffMatrix_apply, Matrix.zero_apply] at hij ⊢
           simp [hij]⟩)
    (fun _ ξ₀ ↦ matHilbNorm ξ₀)
    (fun m ξ₀ hξ₀ ↦ ⟨⟨matHilbNorm ξ₀, by
      rintro _ ⟨η, hη, rfl⟩
      rw [mem_matHilbHermPerpBall_iff] at hη
      exact (remlHS ξ₀ η).trans (mul_le_of_le_one_right (matHilbNorm_nonneg ξ₀) hη.1)⟩,
      sSup_pairing_matHilbHermPerpBall_eq hξ₀⟩) ζ

/-- **Proposition `\label{lHS21}` (operator Hilbert cone polar identity, line 1967)**:
`\mathfrak{C}_o = (\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}})^⊞`. -/
theorem ohQuantumCone_eq_quantumPolar {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    ohQuantumCone e =
      quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj (ohHermPerpBall e) +q QuantumSet.unitSet (toConj e)) := by
  ext n ζ
  symm
  refine mem_quantumPolar_shiftedBall_iff he_star he_norm (ohHermPerpBall e)
    (fun _ η h ↦ (mem_hermPerpMatrixSet_iff η).mpr ((mem_ohHermPerpBall_iff η).mp h).2)
    (fun m ↦ (mem_ohHermPerpBall_iff 0).mpr
      ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩)
    (fun m η h ↦ by
      rw [mem_ohHermPerpBall_iff] at h ⊢
      exact ⟨by rw [← neg_one_smul ℂ η, ohMatrixNorm_smul]; simpa using h.1,
        by rw [Matrix.conjTranspose_neg, h.2.1],
        by ext i j; have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) h.2.2
           simp only [coeffMatrix_apply, Matrix.zero_apply] at hij ⊢
           simp [hij]⟩)
    (fun _ ξ₀ ↦ soMatrixNorm ξ₀)
    (fun m ξ₀ hξ₀ ↦ ⟨⟨Real.sqrt (m : ℝ) * matHilbNorm ξ₀, by
      rintro _ ⟨η, hη, rfl⟩
      rw [mem_ohHermPerpBall_iff] at hη
      calc ‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖
          ≤ matHilbNorm ξ₀ * matHilbNorm η := remlHS ξ₀ η
        _ ≤ matHilbNorm ξ₀ * (Real.sqrt (m : ℝ) * ohMatrixNorm η) :=
            mul_le_mul_of_nonneg_left (lHS11_norm_bounds η).2 (matHilbNorm_nonneg ξ₀)
        _ ≤ matHilbNorm ξ₀ * (Real.sqrt (m : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hη.1 (Real.sqrt_nonneg _)) (matHilbNorm_nonneg ξ₀)
        _ = Real.sqrt (m : ℝ) * matHilbNorm ξ₀ := by ring⟩,
      sSup_pairing_ohHermPerpBall_eq he_star he_norm hξ₀⟩) ζ

/-- **Proposition `\label{lHS21}` (lower cone polar identity, line 1965)**:
`\mathfrak{C}_l = (\overline{\mathfrak{K}_h^e} + \overline{\mathfrak{e}})^⊞`. -/
theorem lowerHilbertQuantumCone_eq_quantumPolar {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) :
    lowerHilbertQuantumCone e =
      quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj (scaledMatHilbHermPerpBall e) +q QuantumSet.unitSet (toConj e)) := by
  have hsSup_K : ∀ (m : ℕ) (ξ₀ : Matrix (Fin m) (Fin m) H), ξ₀ ∈ hermPerpMatrixSet e m →
      BddAbove {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ |
        η ∈ scaledMatHilbHermPerpBall e m} ∧
      sSup {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ |
        η ∈ scaledMatHilbHermPerpBall e m} = Real.sqrt (m : ℝ) * matHilbNorm ξ₀ := by
    intro m ξ₀ hξ₀
    have h0_mem : (0 : Matrix (Fin m) (Fin m) H) ∈ scaledMatHilbHermPerpBall e m :=
      (mem_scaledMatHilbHermPerpBall_iff_norm 0).mpr
        ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩
    have hub : ∀ r ∈ {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ |
        η ∈ scaledMatHilbHermPerpBall e m}, r ≤ Real.sqrt (m : ℝ) * matHilbNorm ξ₀ := by
      rintro _ ⟨η, hη, rfl⟩
      rw [mem_scaledMatHilbHermPerpBall_iff_norm] at hη
      calc ‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖
          ≤ matHilbNorm ξ₀ * matHilbNorm η := remlHS ξ₀ η
        _ ≤ matHilbNorm ξ₀ * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_left hη.1 (matHilbNorm_nonneg ξ₀)
        _ = Real.sqrt (m : ℝ) * matHilbNorm ξ₀ := mul_comm _ _
    refine ⟨⟨_, hub⟩, le_antisymm (csSup_le ⟨_, 0, h0_mem, rfl⟩ hub) ?_⟩
    rw [← sSup_pairing_matHilbHermPerpBall_eq hξ₀]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
      exact (norm_nonneg _).trans (le_csSup ⟨_, hub⟩ ⟨0, h0_mem, rfl⟩)
    · have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
      have h0_mh : (0 : Matrix (Fin m) (Fin m) H) ∈ matHilbHermPerpBall e m :=
        (mem_matHilbHermPerpBall_iff 0).mpr
          ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩
      have hle_s : sSup {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ |
          η ∈ matHilbHermPerpBall e m} ≤
          (Real.sqrt (m : ℝ))⁻¹ *
            sSup {‖scalarMatrixPairing hilbertPairing m m ξ₀ (η.map toConj)‖ |
              η ∈ scaledMatHilbHermPerpBall e m} := by
        refine csSup_le ⟨_, 0, h0_mh, rfl⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        have hmap : (Real.sqrt (m : ℝ) • θ).map toConj =
            ((Real.sqrt (m : ℝ)) : ℂ) • (θ.map toConj) := by ext i j; simp [← Complex.coe_smul]
        have hle := le_csSup ⟨_, hub⟩ ⟨Real.sqrt (m : ℝ) • θ, ⟨θ, hθ, rfl⟩, rfl⟩
        rw [hmap, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hle
        calc ‖scalarMatrixPairing hilbertPairing m m ξ₀ (θ.map toConj)‖
            = (Real.sqrt (m : ℝ))⁻¹ *
                (Real.sqrt (m : ℝ) *
                  ‖scalarMatrixPairing hilbertPairing m m ξ₀ (θ.map toConj)‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ (Real.sqrt (m : ℝ))⁻¹ * _ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      calc Real.sqrt (m : ℝ) * sSup _ ≤ Real.sqrt (m : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * sSup _) :=
            mul_le_mul_of_nonneg_left hle_s hpos.le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  ext n ζ
  have hiff := mem_quantumPolar_shiftedBall_iff he_star he_norm (scaledMatHilbHermPerpBall e)
    (fun m η hη ↦ (mem_hermPerpMatrixSet_iff η).mpr
      ((mem_scaledMatHilbHermPerpBall_iff_norm η).mp hη).2)
    (fun m ↦ (mem_scaledMatHilbHermPerpBall_iff_norm 0).mpr
      ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩)
    (fun m η hη ↦ by
      rw [mem_scaledMatHilbHermPerpBall_iff_norm] at hη ⊢
      exact ⟨by simpa using hη.1, by rw [Matrix.conjTranspose_neg, hη.2.1],
        by ext i j; have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) hη.2.2
           simp only [coeffMatrix_apply, Matrix.zero_apply] at hij ⊢; simp [hij]⟩)
    (fun m ξ₀ ↦ Real.sqrt (m : ℝ) * matHilbNorm ξ₀) hsSup_K ζ
  rw [mem_lowerHilbertQuantumCone_iff, hiff]
  refine and_congr_right fun _ ↦ forall₂_congr fun m a ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a = 0 := Subsingleton.elim _ _
    simp [h0, Matrix.trace]
  · have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    exact ⟨fun h ↦ by
        calc Real.sqrt (m : ℝ) * matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a)
            ≤ Real.sqrt (m : ℝ) *
                ((Real.sqrt (m : ℝ))⁻¹ * ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re) :=
              mul_le_mul_of_nonneg_left h hpos.le
          _ = ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re := by
              rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul],
      fun h ↦ by
        calc matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a)
            = (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ) *
                matHilbNorm (Matrix.opBimodule aᴴ (ζ.map (projPerp e)) a)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ (Real.sqrt (m : ℝ))⁻¹ * ((coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace).re :=
              mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)⟩

/-- Inclusions `\mathfrak{C}_l ⊆q \mathfrak{C}_o ⊆q \mathfrak{C}_u` (lines 1971–1972, 2080–2084). -/
theorem lowerHilbertQuantumCone_subset_ohQuantumCone {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) : lowerHilbertQuantumCone e ⊆q ohQuantumCone e := by
  rw [lowerHilbertQuantumCone_eq_quantumPolar he_star he_norm,
    ohQuantumCone_eq_quantumPolar he_star he_norm]
  refine quantumPolar_antitone hilbertPairing.flip ?_
  rintro n _ ⟨_, ⟨η, hη, rfl⟩, u, hu, rfl⟩
  exact ⟨η.map toConj, ⟨η, ohHermPerpBall_subset_scaledMatHilbHermPerpBall e n hη, rfl⟩,
    u, hu, rfl⟩

theorem ohQuantumCone_subset_upperHilbertQuantumCone {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) : ohQuantumCone e ⊆q upperHilbertQuantumCone e := by
  rw [ohQuantumCone_eq_quantumPolar he_star he_norm,
    upperHilbertQuantumCone_eq_quantumPolar he_star he_norm]
  refine quantumPolar_antitone hilbertPairing.flip ?_
  rintro n _ ⟨_, ⟨η, hη, rfl⟩, u, hu, rfl⟩
  exact ⟨η.map toConj, ⟨η, matHilbHermPerpBall_subset_ohHermPerpBall e n hη, rfl⟩, u, hu, rfl⟩

theorem isQuantumCone_lowerHilbertQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsQuantumCone (lowerHilbertQuantumCone e) :=
  lowerHilbertQuantumCone_eq_quantumPolar he_star he_norm ▸
    isQuantumCone_quantumPolar hilbertPairing.flip _

theorem isQuantumCone_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsQuantumCone (ohQuantumCone e) :=
  ohQuantumCone_eq_quantumPolar he_star he_norm ▸ isQuantumCone_quantumPolar hilbertPairing.flip _

theorem isQuantumCone_upperHilbertQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsQuantumCone (upperHilbertQuantumCone e) :=
  upperHilbertQuantumCone_eq_quantumPolar he_star he_norm ▸
    isQuantumCone_quantumPolar hilbertPairing.flip _

private lemma isClosed_quantumPolar_hilbert_flip (D : QuantumSet (ConjHilbert H)) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (quantumPolar hilbertPairing.flip D n) :=
  (show ∀ p : H →ₗ[ℂ] ConjHilbert H →ₗ[ℂ] ℂ, p = hilbertPairing →
      _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin p))
        (quantumPolar hilbertPairing.flip D n) →
      _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
        (quantumPolar hilbertPairing.flip D n) by rintro _ rfl h; exact h)
    hilbertPairing.flip.flip (LinearMap.flip_flip hilbertPairing)
    (isClosed_quantumPolar hilbertPairing.flip isDualStarPair_hilbertPairing.flip
      isDualPair_hilbertPairing.1 D n)

theorem isClosed_lowerHilbertQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    (n : ℕ) : _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (lowerHilbertQuantumCone e n) :=
  lowerHilbertQuantumCone_eq_quantumPolar he_star he_norm ▸ isClosed_quantumPolar_hilbert_flip _ n

theorem isClosed_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (ohQuantumCone e n) :=
  ohQuantumCone_eq_quantumPolar he_star he_norm ▸ isClosed_quantumPolar_hilbert_flip _ n

theorem isClosed_upperHilbertQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    (n : ℕ) : _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (upperHilbertQuantumCone e n) :=
  upperHilbertQuantumCone_eq_quantumPolar he_star he_norm ▸ isClosed_quantumPolar_hilbert_flip _ n

/-- Positivity `⟪ζ, \overline{e}⟫ ≥ 0` in `M_n(ℂ)` for every `ζ ∈ \mathfrak{C}_u ∩ M_n(H)`
(lines 1927–1934). -/
theorem coeffMatrix_posSemidef_of_mem_upperHilbertQuantumCone {e : H} (he_star : star e = e)
    {n : ℕ} {ζ : Matrix (Fin n) (Fin n) H} (hζ : ζ ∈ upperHilbertQuantumCone e n) :
    (coeffMatrix ζ e).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨coeffMatrix_isHermitian_of_hermitian he_star hζ.1, fun v ↦ ?_⟩
  let a : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ v i
  have htr : (coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace =
      star v ⬝ᵥ (coeffMatrix ζ e *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, coeffMatrix_apply, Matrix.opBimodule_apply, Matrix.conjTranspose_apply,
      a, Matrix.of_apply, inner_sum, inner_smul_right, dotProduct, Matrix.mulVec, Pi.star_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← htr, Complex.nonneg_iff]
  exact ⟨(matHilbNorm_nonneg _).trans (hζ.2 1 a),
    (trace_coeffMatrix_im_eq_zero he_star (opBimodule_conjTranspose_isHermitian a hζ.1)).symm⟩

omit [StarModule ℂ H] [IsHilbertStarSpace H] in
private lemma zero_mem_lowerHilbertQuantumCone (e : H) (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) H) ∈ lowerHilbertQuantumCone e n := by
  rw [mem_lowerHilbertQuantumCone_iff]
  refine ⟨Matrix.conjTranspose_zero, fun m a ↦ ?_⟩
  have h0 : (0 : Matrix (Fin n) (Fin n) H).map (projPerp e) = 0 := by ext i j; simp
  rw [h0]; simp [Matrix.opBimodule_zero_mid, coeffMatrix_apply, Matrix.trace]

/-- `\mathfrak{C}_u` is a separated quantum cone (lines 2086–2104). -/
theorem isSeparatedQuantumCone_upperHilbertQuantumCone {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) :
    IsSeparatedQuantumCone (upperHilbertQuantumCone e) := by
  rw [isSeparatedQuantumCone_iff]
  have hC := isQuantumCone_upperHilbertQuantumCone he_star he_norm
  have h0_mem : ∀ n, (0 : Matrix (Fin n) (Fin n) H) ∈ upperHilbertQuantumCone e n := fun n ↦
    ohQuantumCone_subset_upperHilbertQuantumCone he_star he_norm n
      (lowerHilbertQuantumCone_subset_ohQuantumCone he_star he_norm n
        (zero_mem_lowerHilbertQuantumCone e n))
  refine ⟨hC, h0_mem, fun n ζ hζ hneg ↦ ?_⟩
  have hpsd₁ : 0 ≤ coeffMatrix ζ e :=
    (coeffMatrix_posSemidef_of_mem_upperHilbertQuantumCone he_star hζ).nonneg
  have hpsd₂ : coeffMatrix ζ e ≤ 0 := by
    have hneg_c : coeffMatrix (-ζ) e = -coeffMatrix ζ e := by ext i j; simp [coeffMatrix_apply]
    have hp := (coeffMatrix_posSemidef_of_mem_upperHilbertQuantumCone he_star hneg).nonneg
    rw [hneg_c] at hp; simpa [Matrix.le_iff] using hp
  have hcoeff0 : coeffMatrix ζ e = 0 := le_antisymm hpsd₂ hpsd₁
  have hζ₀_le : matHilbNorm (ζ.map (projPerp e)) ≤ 0 := by
    simpa [Matrix.conjTranspose_one, Matrix.opBimodule_one_one, hcoeff0] using
      hζ.2 n (1 : Matrix (Fin n) (Fin n) ℂ)
  have hζ₀_sq : ∑ i : Fin n, ∑ j : Fin n, ‖projPerp e (ζ i j)‖ ^ 2 = 0 := by
    have h0 : matHilbNorm (ζ.map (projPerp e)) = 0 := le_antisymm hζ₀_le (matHilbNorm_nonneg _)
    simpa [h0] using (matHilbNorm_sq (ζ.map (projPerp e))).symm
  ext i j
  have hp0 : projPerp e (ζ i j) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg ‖projPerp e (ζ i b)‖).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖projPerp e (ζ a b)‖).mp hζ₀_sq i
          (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hc0 : ⟪e, ζ i j⟫_ℂ = 0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hcoeff0
  have hsplit : ζ i j = projPerp e (ζ i j) + ⟪e, ζ i j⟫_ℂ • e := by simp [projPerp_apply]
  rw [hsplit, hp0, hc0, zero_smul, add_zero]; rfl

theorem isSeparatedQuantumCone_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsSeparatedQuantumCone (ohQuantumCone e) := by
  rw [isSeparatedQuantumCone_iff]
  have hsep := (isSeparatedQuantumCone_iff.mp
    (isSeparatedQuantumCone_upperHilbertQuantumCone he_star he_norm)).2.2
  have hsub := ohQuantumCone_subset_upperHilbertQuantumCone he_star he_norm
  exact ⟨isQuantumCone_ohQuantumCone he_star he_norm,
    fun n ↦ lowerHilbertQuantumCone_subset_ohQuantumCone he_star he_norm n
      (zero_mem_lowerHilbertQuantumCone e n),
    fun n ζ hζ hneg ↦ hsep n ζ (hsub n hζ) (hsub n hneg)⟩

theorem isSeparatedQuantumCone_lowerHilbertQuantumCone {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) :
    IsSeparatedQuantumCone (lowerHilbertQuantumCone e) := by
  rw [isSeparatedQuantumCone_iff]
  have hsep := (isSeparatedQuantumCone_iff.mp
    (isSeparatedQuantumCone_ohQuantumCone he_star he_norm)).2.2
  have hsub := lowerHilbertQuantumCone_subset_ohQuantumCone he_star he_norm
  exact ⟨isQuantumCone_lowerHilbertQuantumCone he_star he_norm,
    zero_mem_lowerHilbertQuantumCone e, fun n ζ hζ hneg ↦ hsep n ζ (hsub n hζ) (hsub n hneg)⟩

/-- Level-1 slice `\mathfrak{C}_u ∩ H = \mathfrak{c}` (lines 1937–1940). -/
theorem levelOneSlice_upperHilbertQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    levelOneSlice (upperHilbertQuantumCone e) = hilbertCone e := by
  ext v
  rw [mem_levelOneSlice_iff, mem_upperHilbertQuantumCone_iff,
    mem_hilbertCone_iff_projPerp he_star he_norm]
  let M : Matrix (Fin 1) (Fin 1) H := Matrix.of fun _ _ ↦ v
  have hherm : Mᴴ = M ↔ star v = v :=
    ⟨fun h ↦ by simpa [M, Matrix.conjTranspose_apply] using congrArg (fun X ↦ X 0 0) h,
     fun h ↦ by ext i j; fin_cases i; fin_cases j; simpa [M, Matrix.conjTranspose_apply] using h⟩
  rw [hherm]
  refine and_congr_right fun hv_star ↦ ⟨fun h ↦ ?_, fun hle m a ↦ ?_⟩
  · have h1 := h 1 (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [Matrix.conjTranspose_one, Matrix.opBimodule_one_one, Matrix.opBimodule_one_one,
      matHilbNorm_one_one_eq] at h1
    simpa [M, Matrix.trace, coeffMatrix_apply] using h1
  · let S : ℝ := ∑ k : Fin m, ‖a 0 k‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm : matHilbNorm (Matrix.opBimodule aᴴ (M.map (projPerp e)) a) =
        S * ‖projPerp e v‖ := by
      refine (sq_eq_sq₀ (matHilbNorm_nonneg _) (mul_nonneg hS_nn (norm_nonneg _))).mp ?_
      rw [matHilbNorm_sq, mul_pow]
      have hterm : ∀ i j : Fin m,
          ‖Matrix.opBimodule aᴴ (M.map (projPerp e)) a i j‖ ^ 2 =
            (‖a 0 i‖ ^ 2 * ‖a 0 j‖ ^ 2) * ‖projPerp e v‖ ^ 2 := fun i j ↦ by
        simp only [M, Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
          Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          norm_smul, norm_mul, norm_star]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← sq S]
    have htr : ((coeffMatrix (Matrix.opBimodule aᴴ M a) e).trace).re = S * (⟪e, v⟫_ℂ).re := by
      simp only [M, Matrix.trace, Matrix.diag, coeffMatrix_apply, Matrix.opBimodule_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, inner_smul_right, Complex.re_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : star (a 0 k) * a 0 k = ((‖a 0 k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, Complex.re_ofReal_mul]
    rw [hnorm, htr]; exact mul_le_mul_of_nonneg_left hle hS_nn

/-- Level-1 slice `\mathfrak{C}_o ∩ H = \mathfrak{c}` (lines 1937–1940). -/
theorem levelOneSlice_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    levelOneSlice (ohQuantumCone e) = hilbertCone e := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← levelOneSlice_upperHilbertQuantumCone he_star he_norm]
    exact fun v hv ↦ ohQuantumCone_subset_upperHilbertQuantumCone he_star he_norm 1 hv
  · intro v hv
    have hv_up : Matrix.of (fun (_ _ : Fin 1) ↦ v) ∈ upperHilbertQuantumCone e 1 := by
      rwa [← mem_levelOneSlice_iff, levelOneSlice_upperHilbertQuantumCone he_star he_norm]
    rw [mem_levelOneSlice_iff, mem_ohQuantumCone_iff]
    refine ⟨hv_up.1, fun m a ↦ ?_⟩
    let M : Matrix (Fin 1) (Fin 1) H := Matrix.of fun _ _ ↦ v
    let v₀ : H := projPerp e v
    have hle_norm : ‖v₀‖ ≤ (⟪e, v⟫_ℂ).re :=
      ((mem_hilbertCone_iff_projPerp he_star he_norm).mp hv).2
    let S : ℝ := ∑ k : Fin m, ‖a 0 k‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hso : soMatrixNorm (Matrix.opBimodule aᴴ (M.map (projPerp e)) a) ≤ S * ‖v₀‖ := by
      rw [soMatrixNorm_eq_sSup]
      refine csSup_le ⟨_, (0 : Matrix (Fin m) (Fin m) H).map toConj, ⟨0, by simp, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
      let M₀ : Matrix (Fin 1) (Fin 1) H := Matrix.of fun _ _ ↦ v₀
      let B : Matrix (Fin 1 × Fin m) (Fin 1 × Fin m) ℂ :=
        matrixPairingProd hilbertPairing M₀ (η.map toConj)
      have hB_norm : Matrix.l2OpNorm B ≤ ‖v₀‖ := by
        calc Matrix.l2OpNorm B ≤ ohMatrixNorm M₀ * ohMatrixNorm η := pisier_matrix_schwarz M₀ η
          _ ≤ ohMatrixNorm M₀ * 1 := mul_le_mul_of_nonneg_left hη (ohMatrixNorm_nonneg M₀)
          _ = ‖v₀‖ := by rw [mul_one, ohMatrixNorm_one_one]
      let ξ : EuclideanSpace ℂ (Fin 1 × Fin m) := WithLp.toLp 2 fun p ↦ a 0 p.2
      have hξ_sq : ‖ξ‖ ^ 2 = S := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [ξ, S]
      let T := Matrix.toEuclideanRectCLM B
      have hpair_eq : scalarMatrixPairing hilbertPairing m m
          (Matrix.opBimodule aᴴ (M.map (projPerp e)) a) (η.map toConj) = ⟪ξ, T ξ⟫_ℂ := by
        rw [PiLp.inner_apply, scalarMatrixPairing_apply]
        simp only [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, RCLike.inner_apply, starRingEnd_apply]
        have hT : ∀ k : Fin m, (T ξ).ofLp (0, k) = ∑ j : Fin m, B (0, k) (0, j) * a 0 j :=
          fun k ↦ by
            change (B *ᵥ ξ.ofLp) (0, k) = _
            simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ξ]
        simp only [hT, B, M₀, M, matrixPairingProd_apply, hilbertPairing_apply, Matrix.map_apply,
          ofConj_toConj, Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, inner_smul_right, v₀,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpair_eq]
      calc ‖⟪ξ, T ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖T ξ‖ := norm_inner_le_norm ξ (T ξ)
        _ ≤ ‖ξ‖ * (‖T‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg ξ)
        _ = ‖ξ‖ ^ 2 * Matrix.l2OpNorm B := by rw [Matrix.l2OpNorm_def]; ring
        _ ≤ S * ‖v₀‖ := by rw [hξ_sq]; exact mul_le_mul_of_nonneg_left hB_norm hS_nn
    have htr : ((coeffMatrix (Matrix.opBimodule aᴴ M a) e).trace).re = S * (⟪e, v⟫_ℂ).re := by
      simp only [M, Matrix.trace, Matrix.diag, coeffMatrix_apply, Matrix.opBimodule_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, inner_smul_right, Complex.re_sum]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : star (a 0 k) * a 0 k = ((‖a 0 k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, Complex.re_ofReal_mul]
    rw [htr]; exact hso.trans (mul_le_mul_of_nonneg_left hle_norm hS_nn)

/-- Direct boundedness proof that `\mathfrak{C}_o` is unital (Remark at lines 2115–2137). -/
theorem isUnitalQuantumCone_ohQuantumCone_direct {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) : IsUnitalQuantumCone e (ohQuantumCone e) := by
  refine ⟨isQuantumCone_ohQuantumCone he_star he_norm, fun n ζ hζ ↦ ?_⟩
  let r : ℝ := 2 * ohMatrixNorm ζ + 1
  refine ⟨r, by linarith [ohMatrixNorm_nonneg ζ], ?_⟩
  rw [ohQuantumCone_eq_quantumPolar he_star he_norm, mem_quantumPolar_iff]
  have he_herm : (Matrix.diagonal fun _ : Fin n ↦ e)ᴴ = Matrix.diagonal (fun _ : Fin n ↦ e) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm, he_star]
  refine ⟨by simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hζ, he_herm], ?_⟩
  rintro m _ ⟨_, ⟨η, hη, rfl⟩, _, hu, rfl⟩
  rw [mem_ohHermPerpBall_iff] at hη
  have hu_eq : _ = Matrix.diagonal (fun _ : Fin m ↦ toConj e) := hu; rw [hu_eq]
  let w : Matrix (Fin m) (Fin m) (ConjHilbert H) :=
    η.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)
  have hw_herm : wᴴ = w := by
    rw [Matrix.conjTranspose_add, map_toConj_conjTranspose, hη.2.1]; congr 1
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm, he_star]
  have hre : matrixPairingProd hilbertPairing.flip w
      (ζ + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)) =
      (matrixPairingProd hilbertPairing
        (ζ + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)) w).submatrix
        (Equiv.prodComm (Fin n) (Fin m)).symm (Equiv.prodComm (Fin n) (Fin m)).symm := by
    ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply]
  rw [hre, Matrix.posSemidef_submatrix_equiv]
  have hunit_pair : matrixPairingProd hilbertPairing
      (Matrix.diagonal fun _ : Fin n ↦ e) w = 1 := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [w, matrixPairingProd_apply, Matrix.add_apply, Matrix.map_apply, map_add,
      hilbertPairing_apply, ofConj_toConj]
    by_cases hij : i = j
    · subst hij
      have h0 : ⟪e, η s t⟫_ℂ = 0 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M s t) hη.2.2
      have h0' : ⟪η s t, e⟫_ℂ = 0 := by rw [← inner_conj_symm, h0, map_zero]
      by_cases hst : s = t
      · subst hst; simp [h0', he_norm]
      · simp [h0', hst, Prod.ext_iff]
    · simp [hij, Prod.ext_iff]
  have hsplit : matrixPairingProd hilbertPairing
      (ζ + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)) w =
      matrixPairingProd hilbertPairing ζ w + (r : ℂ) • 1 := by
    rw [← hunit_pair]; ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply]
  have hw_eq : w = (η + Matrix.diagonal (fun _ : Fin m ↦ e)).map toConj := by
    ext s t; by_cases hst : s = t <;> simp [w, hst]
  have hem_norm : ohMatrixNorm (Matrix.diagonal fun _ : Fin m ↦ e) ≤ 1 := by
    refine (sq_le_sq₀ (ohMatrixNorm_nonneg _) zero_le_one).mp ?_
    rw [ohMatrixNorm_sq, one_pow]
    have hid : matrixPairingProd hilbertPairing (Matrix.diagonal fun _ : Fin m ↦ e)
        ((Matrix.diagonal fun _ : Fin m ↦ e).map toConj) = 1 := by
      ext ⟨i, s⟩ ⟨j, t⟩
      by_cases hij : i = j
      · subst hij; by_cases hst : s = t
        · subst hst; simp [matrixPairingProd_apply, he_norm]
        · simp [matrixPairingProd_apply, hst, Prod.ext_iff]
      · simp [matrixPairingProd_apply, hij, Prod.ext_iff]
    rw [hid]; exact Matrix.l2OpNorm_one_le
  have hnorm_le : Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w) ≤
      2 * ohMatrixNorm ζ := by
    rw [hw_eq]
    calc Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ
          ((η + Matrix.diagonal (fun _ : Fin m ↦ e)).map toConj))
        ≤ ohMatrixNorm ζ * ohMatrixNorm (η + Matrix.diagonal (fun _ : Fin m ↦ e)) :=
          pisier_matrix_schwarz ζ _
      _ ≤ ohMatrixNorm ζ * (ohMatrixNorm η + ohMatrixNorm (Matrix.diagonal fun _ : Fin m ↦ e)) :=
          mul_le_mul_of_nonneg_left (ohMatrixNorm_add_le _ _) (ohMatrixNorm_nonneg ζ)
      _ ≤ ohMatrixNorm ζ * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hη.1 hem_norm) (ohMatrixNorm_nonneg ζ)
      _ = 2 * ohMatrixNorm ζ := by ring
  rw [hsplit, Matrix.posSemidef_iff_dotProduct_mulVec]
  let A := matrixPairingProd hilbertPairing ζ w
  have hA_herm : A.IsHermitian :=
    isDualStarPair_hilbertPairing.matrixPairingProd_isHermitian hζ hw_herm
  refine ⟨hA_herm.add (Matrix.isHermitian_one.smul (Complex.conj_ofReal r)), fun ξ ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin n × Fin m) := WithLp.toLp 2 ξ
  let T := Matrix.toEuclideanRectCLM A
  have hinner : star ξ ⬝ᵥ (A *ᵥ ξ) = ⟪v, T v⟫_ℂ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    change star (ξ p) * (A *ᵥ ξ) p = (A *ᵥ ξ) p * star (ξ p); ring
  have hquad_le : ‖star ξ ⬝ᵥ (A *ᵥ ξ)‖ ≤ 2 * ohMatrixNorm ζ * ‖v‖ ^ 2 := by
    rw [hinner]
    calc ‖⟪v, T v⟫_ℂ‖ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
      _ = Matrix.l2OpNorm A * ‖v‖ ^ 2 := by rw [Matrix.l2OpNorm_def]; ring
      _ ≤ 2 * ohMatrixNorm ζ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _)
  have h1_quad : star ξ ⬝ᵥ (((r : ℂ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)) *ᵥ ξ) =
      ((r * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]; push_cast; congr 1
    simp only [dotProduct, Pi.star_apply, v]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Complex.star_def, Complex.conj_mul']
  rw [Matrix.add_mulVec, dotProduct_add, h1_quad, Complex.nonneg_iff]
  refine ⟨?_, by simp only [Complex.add_im, Complex.ofReal_im, add_zero]
                 exact (hA_herm.im_star_dotProduct_mulVec_self ξ).symm⟩
  simp only [Complex.add_re, Complex.ofReal_re]
  have hre_ge : -(2 * ohMatrixNorm ζ * ‖v‖ ^ 2) ≤ (star ξ ⬝ᵥ (A *ᵥ ξ)).re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hquad_le)).1]
  have hr_ge : 2 * ohMatrixNorm ζ * ‖v‖ ^ 2 ≤ r * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) (sq_nonneg ‖v‖)
  linarith

/-- `\mathfrak{C}_o` is a unital quantum cone on `(H, e)` (also deduced via `max c ⊆q C_o`,
lines 2106–2112). -/
theorem maxQuantization_subset_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    maxQuantization hilbertPairing (hilbertCone e) ⊆q ohQuantumCone e :=
  maxQuantization_subset_of_quantization isDualStarPair_hilbertPairing
    ⟨0, (isUnitalCone_hilbertCone he_star he_norm).zero_mem⟩
    (isQuantumCone_ohQuantumCone he_star he_norm) (isClosed_ohQuantumCone he_star he_norm)
    (levelOneQuantumSet_subset_iff.mpr (levelOneSlice_ohQuantumCone he_star he_norm).symm.subset)

theorem isUnitalQuantumCone_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsUnitalQuantumCone e (ohQuantumCone e) :=
  (isUnitalQuantumCone_maxQuantization hilbertPairing
    (isUnitalCone_hilbertCone he_star he_norm)).mono
    (isQuantumCone_ohQuantumCone he_star he_norm)
    (maxQuantization_subset_ohQuantumCone he_star he_norm)

theorem isUnitalQuantumCone_upperHilbertQuantumCone {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) : IsUnitalQuantumCone e (upperHilbertQuantumCone e) :=
  (isUnitalQuantumCone_ohQuantumCone he_star he_norm).mono
    (isQuantumCone_upperHilbertQuantumCone he_star he_norm)
    (ohQuantumCone_subset_upperHilbertQuantumCone he_star he_norm)

theorem upperHilbertQuantumCone_subset_minQuantization {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) :
    upperHilbertQuantumCone e ⊆q minQuantization hilbertPairing e (hilbertCone e) :=
  subset_minQuantization_of_quantization isDualStarPair_hilbertPairing
    isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone he_star he_norm)
    (isQuantumCone_upperHilbertQuantumCone he_star he_norm)
    (levelOneSlice_upperHilbertQuantumCone he_star he_norm).subset

theorem isArchimedeanQuantumCone_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsArchimedeanQuantumCone e (ohQuantumCone e) :=
  isArchimedeanQuantumCone_of_isClosed hilbertPairing
    (isQuantumCone_ohQuantumCone he_star he_norm)
    (isUnitalQuantumCone_ohQuantumCone he_star he_norm).unitSet_subset
    (isClosed_ohQuantumCone he_star he_norm)

theorem isArchimedeanQuantumCone_upperHilbertQuantumCone {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) : IsArchimedeanQuantumCone e (upperHilbertQuantumCone e) :=
  isArchimedeanQuantumCone_of_isClosed hilbertPairing
    (isQuantumCone_upperHilbertQuantumCone he_star he_norm)
    (isUnitalQuantumCone_upperHilbertQuantumCone he_star he_norm).unitSet_subset
    (isClosed_upperHilbertQuantumCone he_star he_norm)

/-- **Proposition `\label{lHS21}`** (lines 1964–1974): polar representations of `\mathfrak{C}_l`,
`\mathfrak{C}_o`, `\mathfrak{C}_u`, inclusions `\mathfrak{C}_l ⊆q \mathfrak{C}_o ⊆q \mathfrak{C}_u`
of separated weakly closed quantum cones on `H`, and unital quantizations `\mathfrak{C}_o`,
`\mathfrak{C}_u` of `\mathfrak{c}`. -/
theorem lHS21 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    lowerHilbertQuantumCone e =
      quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj (scaledMatHilbHermPerpBall e) +q QuantumSet.unitSet (toConj e)) ∧
    ohQuantumCone e =
      quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj (ohHermPerpBall e) +q QuantumSet.unitSet (toConj e)) ∧
    upperHilbertQuantumCone e =
      quantumPolar hilbertPairing.flip
        (QuantumSet.map toConj (matHilbHermPerpBall e) +q QuantumSet.unitSet (toConj e)) ∧
    lowerHilbertQuantumCone e ⊆q ohQuantumCone e ∧
    ohQuantumCone e ⊆q upperHilbertQuantumCone e ∧
    IsSeparatedQuantumCone (lowerHilbertQuantumCone e) ∧
    IsSeparatedQuantumCone (ohQuantumCone e) ∧
    IsSeparatedQuantumCone (upperHilbertQuantumCone e) ∧
    (∀ n, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (lowerHilbertQuantumCone e n)) ∧
    (∀ n, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (ohQuantumCone e n)) ∧
    (∀ n, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (upperHilbertQuantumCone e n)) ∧
    IsUnitalQuantumCone e (ohQuantumCone e) ∧
    IsUnitalQuantumCone e (upperHilbertQuantumCone e) ∧
    levelOneSlice (ohQuantumCone e) = hilbertCone e ∧
    levelOneSlice (upperHilbertQuantumCone e) = hilbertCone e :=
  ⟨lowerHilbertQuantumCone_eq_quantumPolar he_star he_norm,
   ohQuantumCone_eq_quantumPolar he_star he_norm,
   upperHilbertQuantumCone_eq_quantumPolar he_star he_norm,
   lowerHilbertQuantumCone_subset_ohQuantumCone he_star he_norm,
   ohQuantumCone_subset_upperHilbertQuantumCone he_star he_norm,
   isSeparatedQuantumCone_lowerHilbertQuantumCone he_star he_norm,
   isSeparatedQuantumCone_ohQuantumCone he_star he_norm,
   isSeparatedQuantumCone_upperHilbertQuantumCone he_star he_norm,
   isClosed_lowerHilbertQuantumCone he_star he_norm,
   isClosed_ohQuantumCone he_star he_norm,
   isClosed_upperHilbertQuantumCone he_star he_norm,
   isUnitalQuantumCone_ohQuantumCone he_star he_norm,
   isUnitalQuantumCone_upperHilbertQuantumCone he_star he_norm,
   levelOneSlice_ohQuantumCone he_star he_norm,
   levelOneSlice_upperHilbertQuantumCone he_star he_norm⟩

/-! ### 4. Exact Characterization of `\mathfrak{C}_l` and 2D Counterexample -/

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] in
private lemma projPerp_smul_self {e : H} (he_norm : ‖e‖ = 1) (c : ℂ) :
    projPerp e (c • e) = 0 := by
  have hee : ⟪e, e⟫_ℂ = 1 := by simp [he_norm]
  rw [projPerp_apply, inner_smul_right, hee, mul_one, sub_self]

/-- Exact characterization of `\mathfrak{C}_l`: because `m^{-1/2} → 0` as `m → ∞` when padding a
column vector `v ∈ ℂ^n` into `M_{n,m}(ℂ)`, every `ζ ∈ \mathfrak{C}_l ∩ M_n(H)` satisfies
`ζ.map (projPerp e) = 0` and `(coeffMatrix ζ e).PosSemidef`. -/
theorem mem_lowerHilbertQuantumCone_iff_projPerp_zero {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ lowerHilbertQuantumCone e n ↔
      ζᴴ = ζ ∧ ζ.map (projPerp e) = 0 ∧ (coeffMatrix ζ e).PosSemidef := by
  constructor
  · intro hζ
    have hζ_up : ζ ∈ upperHilbertQuantumCone e n :=
      ohQuantumCone_subset_upperHilbertQuantumCone he_star he_norm n
        (lowerHilbertQuantumCone_subset_ohQuantumCone he_star he_norm n hζ)
    refine ⟨hζ.1, ?_, coeffMatrix_posSemidef_of_mem_upperHilbertQuantumCone he_star hζ_up⟩
    let ζ₀ := ζ.map (projPerp e)
    have hquad0 : ∀ v : Matrix (Fin n) (Fin 1) ℂ, (Matrix.opBimodule vᴴ ζ₀ v) 0 0 = 0 := by
      intro v
      let R : ℝ := ((coeffMatrix (Matrix.opBimodule vᴴ ζ v) e).trace).re
      have hbound : ∀ k : ℕ, ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖ ≤
          (Real.sqrt (k + 1 : ℝ))⁻¹ * R := by
        intro k
        let a : Matrix (Fin n) (Fin (k + 1)) ℂ := Matrix.of fun i j ↦ if j = 0 then v i 0 else 0
        have ha_norm : ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖ ≤
            matHilbNorm (Matrix.opBimodule aᴴ ζ₀ a) := by
          refine (sq_le_sq₀ (norm_nonneg _) (matHilbNorm_nonneg _)).mp ?_
          rw [matHilbNorm_sq]
          have h00 : Matrix.opBimodule aᴴ ζ₀ a 0 0 = (Matrix.opBimodule vᴴ ζ₀ v) 0 0 := by
            simp [a, Matrix.opBimodule_apply]
          rw [← h00]
          have hrow : ‖Matrix.opBimodule aᴴ ζ₀ a 0 0‖ ^ 2 ≤
              ∑ j : Fin (k + 1), ‖Matrix.opBimodule aᴴ ζ₀ a 0 j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ ‖Matrix.opBimodule aᴴ ζ₀ a 0 j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
          exact hrow.trans (Finset.single_le_sum
            (f := fun i : Fin (k + 1) ↦ ∑ j : Fin (k + 1), ‖Matrix.opBimodule aᴴ ζ₀ a i j‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
        have ha_tr : (coeffMatrix (Matrix.opBimodule aᴴ ζ a) e).trace =
            (coeffMatrix (Matrix.opBimodule vᴴ ζ v) e).trace := by
          simp only [Matrix.trace, Matrix.diag]
          rw [Finset.sum_eq_single (0 : Fin (k + 1)) (fun j _ hj ↦ by
            simp [a, coeffMatrix_apply, Matrix.opBimodule_apply, hj]) (by simp)]
          simp [a, coeffMatrix_apply, Matrix.opBimodule_apply]
        have hle := hζ.2 (k + 1) a
        rw [Nat.cast_add, Nat.cast_one, ha_tr] at hle
        exact ha_norm.trans hle
      by_contra hne
      have hpos : 0 < ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖ := norm_pos_iff.mpr hne
      obtain ⟨N, hN⟩ := exists_nat_gt ((R / ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖) ^ 2)
      have hsqrt_gt : R / ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖ < Real.sqrt (N + 1 : ℝ) := by
        rcases le_or_gt R 0 with hR | hR
        · exact (div_nonpos_of_nonpos_of_nonneg hR hpos.le).trans_lt
            (Real.sqrt_pos.mpr (by positivity))
        · exact (Real.lt_sqrt (div_pos hR hpos).le).mpr (by linarith [hN])
      have hpos_sq : 0 < Real.sqrt (N + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hmul : Real.sqrt (N + 1 : ℝ) * ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖ ≤ R := by
        calc Real.sqrt (N + 1 : ℝ) * ‖(Matrix.opBimodule vᴴ ζ₀ v) 0 0‖
            ≤ Real.sqrt (N + 1 : ℝ) * ((Real.sqrt (N + 1 : ℝ))⁻¹ * R) :=
              mul_le_mul_of_nonneg_left (hbound N) hpos_sq.le
          _ = R := by rw [← mul_assoc, mul_inv_cancel₀ hpos_sq.ne', one_mul]
      linarith [(div_lt_iff₀ hpos).mp hsqrt_gt]
    ext i j; change ζ₀ i j = 0
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.opBimodule_apply, Matrix.single_apply] using
        hquad0 (Matrix.single i (0 : Fin 1) (1 : ℂ))
    · have hdiag_i : ζ₀ i i = 0 := by
        simpa [Matrix.opBimodule_apply, Matrix.single_apply] using
          hquad0 (Matrix.single i (0 : Fin 1) (1 : ℂ))
      have hdiag_j : ζ₀ j j = 0 := by
        simpa [Matrix.opBimodule_apply, Matrix.single_apply] using
          hquad0 (Matrix.single j (0 : Fin 1) (1 : ℂ))
      let vec2 (c : ℂ) : Matrix (Fin n) (Fin 1) ℂ :=
        Matrix.single i (0 : Fin 1) (1 : ℂ) + Matrix.single j (0 : Fin 1) c
      have htwo : ∀ c : ℂ, (Matrix.opBimodule (vec2 c)ᴴ ζ₀ (vec2 c)) 0 0 =
          c • ζ₀ i j + star c • ζ₀ j i := fun c ↦ by
        have hexp : (Matrix.opBimodule (vec2 c)ᴴ ζ₀ (vec2 c)) 0 0 =
            ∑ k : Fin n, ∑ l : Fin n, (star (vec2 c k 0) * vec2 c l 0) • ζ₀ k l := by
          simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply]
        rw [hexp, Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij]
        · rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij,
            Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij]
          · simp [vec2, hij, Ne.symm hij, hdiag_i, hdiag_j]
          · intro l _ hl; simp [vec2, Ne.symm hl.1, Ne.symm hl.2]
          · intro l _ hl; simp [vec2, Ne.symm hl.1, Ne.symm hl.2]
        · intro k _ hk
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [vec2, Ne.symm hk.1, Ne.symm hk.2]
      have hz₁ : ζ₀ i j + ζ₀ j i = 0 := by simpa using (htwo 1).symm.trans (hquad0 (vec2 1))
      have hz₂ : Complex.I • ζ₀ i j - Complex.I • ζ₀ j i = 0 := by
        simpa [sub_eq_add_neg, neg_smul] using (htwo Complex.I).symm.trans (hquad0 (vec2 Complex.I))
      have hz₂' : ζ₀ i j - ζ₀ j i = 0 := by
        simpa [smul_sub, smul_smul, Complex.I_mul_I] using congrArg ((-Complex.I) • ·) hz₂
      have h2 : (2 : ℂ) • ζ₀ i j = 0 := by
        calc (2 : ℂ) • ζ₀ i j = (ζ₀ i j + ζ₀ j i) + (ζ₀ i j - ζ₀ j i) := by rw [two_smul]; abel
          _ = 0 := by rw [hz₁, hz₂', add_zero]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro ⟨hζ_herm, hζ₀, hpsd⟩
    refine ⟨hζ_herm, fun m a ↦ ?_⟩
    rw [hζ₀, Matrix.opBimodule_zero_mid, matHilbNorm_zero]
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
    have hcong : coeffMatrix (Matrix.opBimodule aᴴ ζ a) e = aᴴ * coeffMatrix ζ e * a := by
      ext r s
      simp only [coeffMatrix_apply, Matrix.opBimodule_apply, Matrix.conjTranspose_apply,
        inner_sum, inner_smul_right, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcong]
    have hpsd_a : (aᴴ * coeffMatrix ζ e * a).PosSemidef := hpsd.conjTranspose_mul_mul_same a
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      (Complex.nonneg_iff.mp (hpsd_a.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ)))).1

/-- Level-1 slice `\mathfrak{C}_l ∩ H = ℝ_{≥ 0} • e` (contrast with line 1937 when `dim H ≥ 2`). -/
theorem levelOneSlice_lowerHilbertQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    levelOneSlice (lowerHilbertQuantumCone e) = {ζ : H | ∃ r : ℝ, 0 ≤ r ∧ ζ = (r : ℂ) • e} := by
  ext v
  rw [mem_levelOneSlice_iff, mem_lowerHilbertQuantumCone_iff_projPerp_zero he_star he_norm]
  constructor
  · rintro ⟨hv_herm, hv₀, hpsd⟩
    have hp0 : projPerp e v = 0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) H ↦ M 0 0) hv₀
    have hv_star : star v = v := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M 0 0) hv_herm
    have hre_nn : 0 ≤ (⟪e, v⟫_ℂ).re := by
      simpa [dotProduct, Matrix.mulVec, coeffMatrix_apply] using
        (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (fun _ ↦ 1))).1
    refine ⟨(⟪e, v⟫_ℂ).re, hre_nn, ?_⟩
    have hsplit : v = projPerp e v + ⟪e, v⟫_ℂ • e := by simp [projPerp_apply]
    conv_lhs => rw [hsplit]
    rw [hp0, zero_add, inner_eq_re_of_hermitian hv_star he_star]
  · rintro ⟨r, hr, rfl⟩
    have hee : ⟪e, e⟫_ℂ = 1 := by simp [he_norm]
    refine ⟨by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [he_star],
      by ext i j; exact projPerp_smul_self he_norm (r : ℂ), ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have h00 : coeffMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (r : ℂ) • e) e 0 0 = (r : ℂ) := by
      change ⟪e, (r : ℂ) • e⟫_ℂ = (r : ℂ); rw [inner_smul_right, hee, mul_one]
    refine ⟨by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
               simp only [Matrix.conjTranspose_apply, h00, Complex.star_def, Complex.conj_ofReal],
      fun ξ ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, h00]
    have hval : star (ξ 0) * ((r : ℂ) * ξ 0) = ((r * ‖ξ 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm (star (ξ 0)) (r : ℂ), mul_assoc, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul]
    rw [hval, Complex.nonneg_iff]; exact ⟨mul_nonneg hr (sq_nonneg _), rfl⟩

/-- Any nonzero Hermitian vector `ζ_0 ∈ ball(H_h^e)` yields `ζ_0 + e ∈ \mathfrak{c} \setminus
(\mathfrak{C}_l ∩ H)` and refutes `IsUnitalQuantumCone e (\mathfrak{C}_l)`. -/
theorem not_mem_lowerHilbertQuantumCone_of_hermPerp_ne_zero {e ζ₀ : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (hζ₀ : ζ₀ ∈ closedUnitBallHermPerp e) (hne : ζ₀ ≠ 0) :
    ζ₀ + e ∈ hilbertCone e ∧
      ζ₀ + e ∉ levelOneSlice (lowerHilbertQuantumCone e) ∧
      ¬ IsUnitalQuantumCone e (lowerHilbertQuantumCone e) := by
  have hmem_c : ζ₀ + e ∈ hilbertCone e := by
    simpa using add_smul_unit_mem_hilbertCone he_star he_norm ⟨hζ₀.1, hζ₀.2.1⟩ hζ₀.2.2
  have hp_ζ₀ : projPerp e ζ₀ = ζ₀ := by rw [projPerp_apply, hζ₀.2.1, zero_smul, sub_zero]
  have hp_e : projPerp e e = 0 := by simpa using projPerp_smul_self he_norm (1 : ℂ)
  have hnot_slice : ζ₀ + e ∉ levelOneSlice (lowerHilbertQuantumCone e) := by
    rw [levelOneSlice_lowerHilbertQuantumCone he_star he_norm]
    rintro ⟨r, _, heq⟩
    have hp : projPerp e (ζ₀ + e) = ζ₀ := by rw [map_add, hp_ζ₀, hp_e, add_zero]
    exact hne (by rw [← hp, heq, projPerp_smul_self he_norm (r : ℂ)])
  have hnot_unital : ¬ IsUnitalQuantumCone e (lowerHilbertQuantumCone e) := by
    intro hunital
    obtain ⟨r, _, hrmem⟩ := hunital.isUnitalCone_levelOneSlice.exists_add_smul_mem hζ₀.1
    obtain ⟨s, _, hs_eq⟩ := (levelOneSlice_lowerHilbertQuantumCone he_star he_norm ▸ hrmem)
    have hp₁ : projPerp e (ζ₀ + (r : ℂ) • e) = ζ₀ := by
      rw [map_add, hp_ζ₀, projPerp_smul_self he_norm, add_zero]
    exact hne (by rw [← hp₁, hs_eq, projPerp_smul_self he_norm (s : ℂ)])
  exact ⟨hmem_c, hnot_slice, hnot_unital⟩

end PolarAndLHS21

section Counterexample2D

/-- Concrete 2-dimensional counterexample (`H = EuclideanSpace ℂ (Fin 2)` with coordinatewise
conjugation, `e = e_0`, `ζ = e_1 + e_0 ∈ \mathfrak{c}`) demonstrating that `\mathfrak{C}_l ∩ H ≠
\mathfrak{c}` and `\mathfrak{C}_l` is not unital when `dim_ℂ H ≥ 2`. -/
theorem lHS21_lowerCone_counterexample :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : StarAddMonoid K) (_ : StarModule ℂ K) (_ : IsHilbertStarSpace K) (e ζ : K),
      star e = e ∧ ‖e‖ = 1 ∧ ζ ∈ hilbertCone e ∧
      ζ ∉ levelOneSlice (lowerHilbertQuantumCone e) ∧
      ¬ IsUnitalQuantumCone e (lowerHilbertQuantumCone e) := by
  let K := EuclideanSpace ℂ (Fin 2)
  let instStar : StarAddMonoid K :=
    { star := fun x ↦ WithLp.toLp 2 (fun i ↦ star (x.ofLp i))
      star_involutive := fun x ↦ by ext i; exact star_star (x.ofLp i)
      star_add := fun x y ↦ by ext i; exact star_add (x.ofLp i) (y.ofLp i) }
  let _ : StarAddMonoid K := instStar
  let instStarMod : StarModule ℂ K :=
    { star_smul := fun c x ↦ by ext i; exact star_smul c (x.ofLp i) }
  let _ : StarModule ℂ K := instStarMod
  have instHSS : IsHilbertStarSpace K := ⟨fun x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, star_mul', starRingEnd_apply]; rfl⟩
  let _ : IsHilbertStarSpace K := instHSS
  let e : K := WithLp.toLp 2 ![1, 0]
  let f : K := WithLp.toLp 2 ![0, 1]
  have he_star : star e = e := by
    ext i; fin_cases i
    · change star (![(1 : ℂ), 0] 0) = ![(1 : ℂ), 0] 0; simp
    · change star (![(1 : ℂ), 0] 1) = ![(1 : ℂ), 0] 1; simp
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e]
    nlinarith [norm_nonneg e]
  have hf_ball : f ∈ closedUnitBallHermPerp e := (mem_closedUnitBallHermPerp_iff).mpr
    ⟨by ext i; fin_cases i
        · change star (![(0 : ℂ), 1] 0) = ![(0 : ℂ), 1] 0; simp
        · change star (![(0 : ℂ), 1] 1) = ![(0 : ℂ), 1] 1; simp,
     by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e, f],
     by have hsq : ‖f‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f]
        nlinarith [norm_nonneg f]⟩
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h1 : f.ofLp 1 = 0 := congrArg (fun v : K ↦ v.ofLp 1) h; simp [f] at h1
  obtain ⟨hc, hns, hnu⟩ :=
    not_mem_lowerHilbertQuantumCone_of_hermPerp_ne_zero he_star he_norm hf_ball hf_ne
  exact ⟨K, inferInstance, inferInstance, inferInstance, instStar, instStarMod, instHSS,
    e, f + e, he_star, he_norm, hc, hns, hnu⟩

end Counterexample2D

end QuantumConesOnHilbert

end

end Papers.arxiv_1811_01170

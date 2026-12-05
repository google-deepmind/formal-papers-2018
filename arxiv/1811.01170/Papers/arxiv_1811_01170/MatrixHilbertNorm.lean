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

public import Papers.arxiv_1811_01170.OperatorHilbertSpace

/-!
# Matrix Hilbert Norm `‖·‖_2` and Scalar-Operator Norm `‖·‖_{so}` (Section 3.2)

Formalization of the entrywise Hilbert norm `‖·‖_2`, coefficient matrices `⟪ζ, \overline{f}⟫`,
the trace expansion and norm comparison Lemma `\label{lHS11}`, Cauchy–Schwarz Remark
`\label{remlHS}`, the scalar-operator norm `‖·‖_{so}`, and Corollary `\label{corHS1}` from
Section 3.2 of Anar Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch
factorizations and entanglement breaking maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».matHilbNorm`, `matHilbBall`, `coeffMatrix`, `fND`: Hilbert norm
  `‖·‖_2` on `M_{m,n}(H)`, unit ball `\mathfrak{H}`, coefficient matrix, and trace identity
  `\eqref{fND}`.
* `Papers.«arxiv-1811.01170».lHS11_pairing_hasSum`, `lHS11_norm_bounds`, `lHS11_ball_subset`,
  `lHS11`: Lemma `\label{lHS11}`.
* `Papers.«arxiv-1811.01170».remlHS`, `soMatrixNorm`, `corHS1`, `level_one_norms_eq`:
  Remark `\label{remlHS}`, scalar-operator norm `‖·‖_{so}`, Corollary `\label{corHS1}`, and
  level-1 coincidence of all three matrix norms.

## Source correspondence

* `main.tex`, Section 3.2 (lines 1102–1260): `\label{fND}`,
  `\label{lHS11}`, `\label{remlHS}`, `\label{corHS1}`.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

section MatrixHilbertNorm

/-- The Hilbert–Schmidt / entrywise `ℓ²` norm `‖ζ‖_2 = (∑_{i,j} ‖ζ_{ij}‖^2)^{1/2}` on
`M_{m,n}(H)` (Section 3.2, line 1113). -/
def matHilbNorm {H : Type*} [NormedAddCommGroup H] {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖ζ i j‖ ^ 2)

/-- The quantum unit ball `\mathfrak{H} = ball ‖·‖_2` of the Hilbert norm on `M(H)`. -/
def matHilbBall {H : Type*} [NormedAddCommGroup H] : QuantumSet H :=
  fun _ ↦ {ζ | matHilbNorm ζ ≤ 1}

@[simp] theorem mem_matHilbBall_iff {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (ζ : Matrix (Fin n) (Fin n) H) : ζ ∈ matHilbBall n ↔ matHilbNorm ζ ≤ 1 := Iff.rfl
@[simp] theorem matHilbNorm_nonneg {H : Type*} [NormedAddCommGroup H] {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) : 0 ≤ matHilbNorm ζ := Real.sqrt_nonneg _

theorem matHilbNorm_sq {H : Type*} [NormedAddCommGroup H] {m n : ℕ}
    (ζ : Matrix (Fin m) (Fin n) H) :
    matHilbNorm ζ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖ζ i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem matHilbNorm_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m n : ℕ} (r : ℝ) (ζ : Matrix (Fin m) (Fin n) H) :
    matHilbNorm (r • ζ) = |r| * matHilbNorm ζ := by
  simp only [matHilbNorm, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_abs]

/-- At matrix level `1`, `‖ζ‖_2 = ‖ζ 0 0‖`. -/
theorem matHilbNorm_one_one_eq {H : Type*} [NormedAddCommGroup H]
    (ζ : Matrix (Fin 1) (Fin 1) H) : matHilbNorm ζ = ‖ζ 0 0‖ := by
  simp [matHilbNorm, Real.sqrt_sq (norm_nonneg _)]

section InnerProductNorms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem matHilbNorm_sq_eq_scalarMatrixPairing {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    ((matHilbNorm ζ ^ 2 : ℝ) : ℂ) = scalarMatrixPairing hilbertPairing m n ζ (ζ.map toConj) := by
  rw [matHilbNorm_sq]
  simp only [scalarMatrixPairing_apply, hilbertPairing_apply, Matrix.map_apply, ofConj_toConj,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ζ i j)).symm

/-- Coefficient matrix `⟪ζ, \overline{f}⟫ = [⟪f, ζ_{ij}⟫_ℂ]_{i,j}` of `ζ : M_{m,n}(H)` along a
vector `f : H`. -/
def coeffMatrix {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) (f : H) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ⟪f, ζ i j⟫_ℂ

@[simp] theorem coeffMatrix_apply {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) (f : H) (i : Fin m)
    (j : Fin n) : coeffMatrix ζ f i j = ⟪f, ζ i j⟫_ℂ := rfl

/-- Trace formula `\langle ζ, a \otimes \overline{f} \rangle = \tau(a ⟪ζ, \overline{f}⟫^t)
= \tau(a^t ⟪ζ, \overline{f}⟫)` (equation `\eqref{fND}`, lines 1102–1110). -/
theorem fND {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) (a : Matrix (Fin n) (Fin n) ℂ) (f : H) :
    scalarMatrixPairing hilbertPairing n n ζ (Matrix.of fun i j ↦ a i j • toConj f) =
      (a * (coeffMatrix ζ f)ᵀ).trace ∧
    (a * (coeffMatrix ζ f)ᵀ).trace = (aᵀ * coeffMatrix ζ f).trace := by
  constructor
  · simp [scalarMatrixPairing_apply, hilbertPairing_apply, Matrix.trace, Matrix.mul_apply,
      coeffMatrix_apply]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]

/-- **Lemma `\label{lHS11}` (part a)**: trace expansion of `⟨ζ, \overline{η}⟩` in any Hilbert
basis `b : HilbertBasis ι ℂ H` (lines 1129–1133). -/
theorem lHS11_pairing_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H) {n : ℕ}
    (ζ η : Matrix (Fin n) (Fin n) H) :
    HasSum (fun f : ι ↦ (coeffMatrix ζ (b f) * (coeffMatrix η (b f))ᴴ).trace)
      (scalarMatrixPairing hilbertPairing n n ζ (η.map toConj)) := by
  have hterm : ∀ f : ι, (coeffMatrix ζ (b f) * (coeffMatrix η (b f))ᴴ).trace =
      ∑ i : Fin n, ∑ j : Fin n, ⟪η i j, b f⟫_ℂ * ⟪b f, ζ i j⟫_ℂ := fun f ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      coeffMatrix_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_conj_symm, mul_comm]
  simp_rw [hterm, scalarMatrixPairing_apply, hilbertPairing_apply, Matrix.map_apply, ofConj_toConj]
  exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ b.hasSum_inner_mul_inner (η i j) (ζ i j)

/-- **Lemma `\label{lHS11}` (part b)**: norm comparison `‖ζ‖_o ≤ ‖ζ‖_2 ≤ √n ‖ζ‖_o`
(lines 1133–1134, 1170–1198). -/
theorem lHS11_norm_bounds {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ohMatrixNorm ζ ≤ matHilbNorm ζ ∧ matHilbNorm ζ ≤ Real.sqrt n * ohMatrixNorm ζ := by
  constructor
  · refine (sq_le_sq₀ (ohMatrixNorm_nonneg ζ) (matHilbNorm_nonneg ζ)).mp ?_
    rw [ohMatrixNorm_sq]
    refine (l2OpNorm_le_sqrt_sum_sq _).trans ?_
    have hsum : ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        ‖matrixPairingProd hilbertPairing ζ (ζ.map toConj) p q‖ ^ 2 ≤
        (matHilbNorm ζ ^ 2) ^ 2 := by
      simp only [Fintype.sum_prod_type, matrixPairingProd_apply, hilbertPairing_apply,
        Matrix.map_apply, ofConj_toConj]
      calc ∑ i, ∑ s, ∑ j, ∑ t, ‖⟪ζ s t, ζ i j⟫_ℂ‖ ^ 2
          ≤ ∑ i, ∑ s, ∑ j, ∑ t, (‖ζ s t‖ * ‖ζ i j‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦
                (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
                  (norm_inner_le_norm (ζ s t) (ζ i j))
        _ = (∑ s, ∑ t, ‖ζ s t‖ ^ 2) * (∑ i, ∑ j, ‖ζ i j‖ ^ 2) := by
            simp only [mul_pow, Finset.sum_mul, Finset.mul_sum]
            simp only [← Fintype.sum_prod_type']
            let e : Fin n × Fin n × Fin n × Fin n ≃ Fin n × Fin n × Fin n × Fin n :=
              { toFun := fun ⟨i, s, j, t⟩ ↦ ⟨s, t, i, j⟩
                invFun := fun ⟨s, t, i, j⟩ ↦ ⟨i, s, j, t⟩
                left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
            exact Fintype.sum_equiv e _ _ fun ⟨i, s, j, t⟩ ↦ by simp [e, mul_comm]
        _ = (matHilbNorm ζ ^ 2) ^ 2 := by rw [matHilbNorm_sq, sq]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (sq_nonneg _))
  · refine (sq_le_sq₀ (matHilbNorm_nonneg ζ)
      (mul_nonneg (Real.sqrt_nonneg _) (ohMatrixNorm_nonneg ζ))).mp ?_
    let ξ : EuclideanSpace ℂ (Fin n × Fin n) :=
      WithLp.toLp 2 fun p ↦ if p.1 = p.2 then (1 : ℂ) else 0
    let T := Matrix.toEuclideanRectCLM (matrixPairingProd hilbertPairing ζ (ζ.map toConj))
    have hT_apply : ∀ r : Fin n × Fin n,
        (T ξ).ofLp r = (matrixPairingProd hilbertPairing ζ (ζ.map toConj) *ᵥ ξ.ofLp) r :=
      fun _ ↦ rfl
    have hξ : ‖ξ‖ ^ 2 = (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [ξ, apply_ite norm]
    have hquad : ⟪ξ, T ξ⟫_ℂ = ((matHilbNorm ζ ^ 2 : ℝ) : ℂ) := by
      rw [matHilbNorm_sq_eq_scalarMatrixPairing, PiLp.inner_apply]
      simp only [hT_apply, Matrix.mulVec, dotProduct, matrixPairingProd_apply,
        scalarMatrixPairing_apply, hilbertPairing_apply, Matrix.map_apply, ofConj_toConj,
        Fintype.sum_prod_type, RCLike.inner_apply, starRingEnd_apply, ξ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun s _ hs ↦ by simp [Ne.symm hs])
        (fun h ↦ False.elim (h (Finset.mem_univ i)))]
      simp only [↓reduceIte, star_one, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun t _ ht ↦ by simp [Ne.symm ht])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      simp
    have hle : matHilbNorm ζ ^ 2 ≤ ‖ξ‖ * (‖T‖ * ‖ξ‖) := by
      rw [show matHilbNorm ζ ^ 2 = ‖((matHilbNorm ζ ^ 2 : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)], ← hquad]
      exact (norm_inner_le_norm ξ (T ξ)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg ξ))
    have hT : ‖T‖ = ohMatrixNorm ζ ^ 2 := (ohMatrixNorm_sq ζ).symm
    calc matHilbNorm ζ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖T‖ := by linarith
      _ = (n : ℝ) * ohMatrixNorm ζ ^ 2 := by rw [hξ, hT]
      _ = (Real.sqrt n * ohMatrixNorm ζ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Lemma `\label{lHS11}` (part c)**: unit-ball inclusions
`\mathfrak{H}_n ⊆ \mathfrak{B}_n ⊆ √n • \mathfrak{H}_n` (lines 1137–1139). -/
theorem lHS11_ball_subset (n : ℕ) :
    matHilbBall (H := H) n ⊆ ohBall n ∧
      ohBall (H := H) n ⊆ (Real.sqrt n : ℝ) • matHilbBall n := by
  refine ⟨fun ζ hζ ↦ (lHS11_norm_bounds ζ).1.trans hζ, fun ζ hζ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [mem_matHilbBall_iff, matHilbNorm], Subsingleton.elim _ _⟩
  · have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    refine ⟨((Real.sqrt n)⁻¹ : ℝ) • ζ, ?_, ?_⟩
    · rw [mem_matHilbBall_iff, matHilbNorm_smul, abs_of_pos (inv_pos.mpr hpos)]
      calc (Real.sqrt n)⁻¹ * matHilbNorm ζ
          ≤ (Real.sqrt n)⁻¹ * (Real.sqrt n * ohMatrixNorm ζ) :=
            mul_le_mul_of_nonneg_left (lHS11_norm_bounds ζ).2 (inv_nonneg.mpr hpos.le)
        _ = ohMatrixNorm ζ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ 1 := hζ
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **Lemma `\label{lHS11}`**: combined trace expansion, norm bounds, and ball inclusions
(lines 1128–1140). -/
theorem lHS11 {ι : Type*} (b : HilbertBasis ι ℂ H) {n : ℕ} (ζ η : Matrix (Fin n) (Fin n) H) :
    HasSum (fun f : ι ↦ (coeffMatrix ζ (b f) * (coeffMatrix η (b f))ᴴ).trace)
      (scalarMatrixPairing hilbertPairing n n ζ (η.map toConj)) ∧
    ohMatrixNorm ζ ≤ matHilbNorm ζ ∧
    matHilbNorm ζ ≤ Real.sqrt n * ohMatrixNorm ζ ∧
    matHilbBall (H := H) n ⊆ ohBall n ∧
    ohBall (H := H) n ⊆ (Real.sqrt n : ℝ) • matHilbBall n :=
  ⟨lHS11_pairing_hasSum b ζ η, (lHS11_norm_bounds ζ).1, (lHS11_norm_bounds ζ).2,
    (lHS11_ball_subset n).1, (lHS11_ball_subset n).2⟩

/-- **Remark `\label{remlHS}`**: Cauchy–Schwarz inequality for the scalar matrix pairing on
`(H, \overline{H})` (lines 1201–1217). -/
theorem remlHS {n : ℕ} (ζ η : Matrix (Fin n) (Fin n) H) :
    ‖scalarMatrixPairing hilbertPairing n n ζ (η.map toConj)‖ ≤
      matHilbNorm ζ * matHilbNorm η := by
  rw [scalarMatrixPairing_apply]
  have h1 : ‖∑ i : Fin n, ∑ j : Fin n, hilbertPairing (ζ i j) ((η.map toConj) i j)‖ ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖ζ i j‖ * ‖η i j‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        simpa [hilbertPairing_apply, mul_comm] using norm_inner_le_norm (η i j) (ζ i j)
  refine h1.trans ?_
  rw [matHilbNorm, matHilbNorm, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The scalar-operator norm `‖ζ‖_{so} = sup |⟨ζ, \overline{\mathfrak{B}}_n⟩|` on `M_n(H)`
(Section 3.2, lines 1219–1222). -/
def soMatrixNorm {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) : ℝ :=
  sSup {‖scalarMatrixPairing hilbertPairing n n ζ w‖ |
    w ∈ QuantumSet.map toConj (ohBall (H := H)) n}

private lemma soMatrixNorm_mem_le {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ∀ r ∈ {‖scalarMatrixPairing hilbertPairing n n ζ w‖ |
      w ∈ QuantumSet.map toConj (ohBall (H := H)) n}, r ≤ Real.sqrt n * matHilbNorm ζ := by
  rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  calc ‖scalarMatrixPairing hilbertPairing n n ζ (η.map toConj)‖
      ≤ matHilbNorm ζ * matHilbNorm η := remlHS ζ η
    _ ≤ matHilbNorm ζ * (Real.sqrt n * ohMatrixNorm η) :=
        mul_le_mul_of_nonneg_left (lHS11_norm_bounds η).2 (matHilbNorm_nonneg ζ)
    _ ≤ matHilbNorm ζ * (Real.sqrt n * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _)) (matHilbNorm_nonneg ζ)
    _ = Real.sqrt n * matHilbNorm ζ := by ring

@[simp] theorem soMatrixNorm_nonneg {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    0 ≤ soMatrixNorm ζ :=
  (norm_nonneg _).trans (le_csSup ⟨_, soMatrixNorm_mem_le ζ⟩
    ⟨(0 : Matrix (Fin n) (Fin n) H).map toConj, ⟨0, by simp [mem_ohBall_iff], rfl⟩, rfl⟩)

/-- **Corollary `\label{corHS1}`**: `‖ζ‖_{so} ≤ √n ‖ζ‖_2` and `‖ζ‖_o ≤ ‖ζ‖_{so} ≤ n ‖ζ‖_o`
for all `ζ ∈ M_n(H)` (lines 1224–1255). -/
theorem corHS1 {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    soMatrixNorm ζ ≤ Real.sqrt n * matHilbNorm ζ ∧
      ohMatrixNorm ζ ≤ soMatrixNorm ζ ∧
      soMatrixNorm ζ ≤ (n : ℝ) * ohMatrixNorm ζ := by
  have hso_le_sqrt : soMatrixNorm ζ ≤ Real.sqrt n * matHilbNorm ζ :=
    csSup_le ⟨_, (0 : Matrix (Fin n) (Fin n) H).map toConj,
      ⟨0, by simp [mem_ohBall_iff], rfl⟩, rfl⟩ (soMatrixNorm_mem_le ζ)
  have hoh_le_so : ohMatrixNorm ζ ≤ soMatrixNorm ζ := by
    rw [ohMatrixNorm_eq_sSup_matrixPairingProd]
    refine csSup_le ⟨_, (0 : Matrix (Fin n) (Fin n) H).map toConj,
      ⟨0, by simp [mem_ohBall_iff], rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
    rw [l2OpNorm_matrixPairingProd_le_iff _ _ _ (soMatrixNorm_nonneg ζ)]
    intro ξ y hξ hη_vec
    let a : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j t ↦ ξ (j, t)
    let b : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i s ↦ y (i, s)
    have ha : Matrix.l2OpNorm a ≤ 1 := (l2OpNorm_le_sqrt_sum_sq a).trans <|
      Real.sqrt_le_one.mpr <| by
        simpa [a, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using
          (sq_le_sq₀ (norm_nonneg ξ) zero_le_one).mpr hξ
    have hb : Matrix.l2OpNorm b ≤ 1 := (l2OpNorm_le_sqrt_sum_sq b).trans <|
      Real.sqrt_le_one.mpr <| by
        simpa [b, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using
          (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr hη_vec
    let η' : Matrix (Fin n) (Fin n) H := Matrix.opBimodule b η aᴴ
    have hη' : η' ∈ ohBall n := (ohMatrixNorm_opBimodule_le b η aᴴ).trans <| by
      rw [Matrix.l2OpNorm_conjTranspose]
      exact (mul_le_mul (mul_le_mul hb hη (ohMatrixNorm_nonneg _) zero_le_one) ha
        (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by ring)
    have heq : ∑ i : Fin n, ∑ s : Fin n, ∑ j : Fin n, ∑ t : Fin n,
        star (y (i, s)) * hilbertPairing (ζ i j) ((η.map toConj) s t) * ξ (j, t) =
        scalarMatrixPairing hilbertPairing n n ζ (η'.map toConj) := by
      simp only [η', faeb, scalarMatrixPairing_apply, Matrix.opBimodule_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, map_sum, map_smul, smul_eq_mul,
        star_star, a, b, Matrix.of_apply]
      simp only [← Fintype.sum_prod_type']
      let e : Fin n × Fin n × Fin n × Fin n ≃ Fin n × Fin n × Fin n × Fin n :=
        { toFun := fun ⟨i, s, j, t⟩ ↦ ⟨i, j, s, t⟩
          invFun := fun ⟨i, j, s, t⟩ ↦ ⟨i, s, j, t⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      refine Fintype.sum_equiv e _ _ fun ⟨i, s, j, t⟩ ↦ ?_
      simp only [e, Equiv.coe_fn_mk]; ring
    rw [heq]
    exact le_csSup ⟨_, soMatrixNorm_mem_le ζ⟩ ⟨η'.map toConj, ⟨η', hη', rfl⟩, rfl⟩
  have hso_le_n : soMatrixNorm ζ ≤ (n : ℝ) * ohMatrixNorm ζ := by
    calc soMatrixNorm ζ ≤ Real.sqrt n * matHilbNorm ζ := hso_le_sqrt
      _ ≤ Real.sqrt n * (Real.sqrt n * ohMatrixNorm ζ) :=
          mul_le_mul_of_nonneg_left (lHS11_norm_bounds ζ).2 (Real.sqrt_nonneg _)
      _ = (Real.sqrt n * Real.sqrt n) * ohMatrixNorm ζ := by ring
      _ = (n : ℝ) * ohMatrixNorm ζ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact ⟨hso_le_sqrt, hoh_le_so, hso_le_n⟩

/-- At matrix level `1`, `‖ζ‖_o = ‖ζ 0 0‖`. -/
theorem ohMatrixNorm_one_one_eq (ζ : Matrix (Fin 1) (Fin 1) H) : ohMatrixNorm ζ = ‖ζ 0 0‖ := by
  have hζ : ζ = Matrix.of fun (_ _ : Fin 1) ↦ ζ 0 0 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  conv_lhs => rw [hζ]; exact ohMatrixNorm_one_one (ζ 0 0)

/-- At matrix level `1`, `‖ζ‖_{so} = ‖ζ 0 0‖`. -/
theorem soMatrixNorm_one_one_eq (ζ : Matrix (Fin 1) (Fin 1) H) : soMatrixNorm ζ = ‖ζ 0 0‖ := by
  have ⟨_, h1, h2⟩ := corHS1 ζ
  rw [ohMatrixNorm_one_one_eq] at h1 h2; norm_num at h2; exact le_antisymm h2 h1

/-- Level-1 coincidence `‖ζ‖ = ‖ζ‖_2 = ‖ζ‖_o = ‖ζ‖_{so}` (Section 3.2, lines 1257–1259). -/
theorem level_one_norms_eq (ζ : Matrix (Fin 1) (Fin 1) H) :
    ‖ζ 0 0‖ = matHilbNorm ζ ∧ matHilbNorm ζ = ohMatrixNorm ζ ∧
      ohMatrixNorm ζ = soMatrixNorm ζ := by
  rw [matHilbNorm_one_one_eq, ohMatrixNorm_one_one_eq, soMatrixNorm_one_one_eq]
  exact ⟨rfl, rfl, rfl⟩

end InnerProductNorms

end MatrixHilbertNorm

end

end Papers.arxiv_1811_01170

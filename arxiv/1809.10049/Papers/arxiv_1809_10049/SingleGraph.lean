module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Varma, Jelena Kovačević, "Sampling
   Theory for Graph Signals on Product Graphs", arXiv:1809.10049 (v1),
   https://arxiv.org/abs/1809.10049. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Single-Graph Fourier Transform and Bandlimited Sampling

Formalizes the single-graph signal processing and sampling foundation from Sections II, III-A, and
IV (preamble and Theorem 1) of Rohan Varma and Jelena Kovačević, *Sampling Theory for Graph Signals
on Product Graphs* (`arXiv:1809.10049v1`).

## Main declarations

- `IsEigendecomposition`: spectral decomposition `A = V * diagonal lam * V⁻¹` with `IsUnit V`.
- `gft` / `igft`: graph Fourier transform `V⁻¹ *ᵥ x` and inverse graph Fourier transform `V *ᵥ x̂`.
- `IsBandlimited`: `K`-bandlimited graph signals (Definition 1), whose GFT vanishes on `k ≥ K`.
- `samplingMatrix`: row-selection sampling matrix `Ψ` (Eq. (7)).
- `no_perfect_recovery_all_signals`: rank obstruction `Φ * Ψ ≠ 1` whenever `m < N`.
- `singleGraphRecovery_leftInv` / `singleGraphRecovery`: perfect recovery and sampled graph shift
  `A_M = W⁻¹ * diagonal Λ_{(K)} * W` for `K`-bandlimited signals (Theorem 1, Eqs. (8)–(9)).
- `exists_admissible_sampling`: existence of `K` linearly independent rows in `V_{(K)}`.

## Source correspondence

- `main.tex` (`arXiv:1809.10049v1`), Sections II, III-A, and IV:
  - Section II (`main.tex:55-61`, unnumbered display): graph signal `x : Fin N → ℝ`.
  - Section III-A: spectral decomposition, symmetry for orthogonal `V`, `gft`, `igft`.
  - Definition 1 (`main.tex:147-156`): `IsBandlimited`.
  - Eq. (7) (`main.tex:165-173`) and rank bound: `samplingMatrix`,
    `no_perfect_recovery_all_signals`.
  - Theorem 1 (Eqs. (8)–(9), `main.tex:188-205`): `singleGraphRecovery` and
    `exists_admissible_sampling`.

## Formalization notes

Theorem 1 in `main.tex:190` prints `\mathrm{BL}_K(\mathbf{U})` for `\mathrm{BL}_K(\mathbf{V})`,
matching Definition 1 and `V_{(K)}`; `singleGraphRecovery` uses `IsBandlimited V K x`. See
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1809_10049

open Matrix

section SpectralAndGFT

/-- Spectral decomposition `A = V * diagonal lam * V⁻¹` of a graph shift
`A : Matrix (Fin N) (Fin N) ℝ` with invertible eigenvector matrix `V`. -/
@[expose] def IsEigendecomposition {N : ℕ} (A V : Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin N → ℝ) : Prop :=
  IsUnit V ∧ A = V * diagonal lam * V⁻¹

theorem isEigendecomposition_iff {N : ℕ} (A V : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    IsEigendecomposition A V lam ↔ IsUnit V ∧ A = V * diagonal lam * V⁻¹ :=
  Iff.rfl

/-- If `A = V * diagonal lam * V⁻¹` has orthogonal eigenvector matrix `V⁻¹ = Vᵀ`, then `A` is
symmetric (`main.tex`, Section III-A). -/
theorem IsEigendecomposition.isSymm_of_orthogonal {N : ℕ} {A V : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (h : IsEigendecomposition A V lam) (horth : V⁻¹ = Vᵀ) : A.IsSymm := by
  rcases h with ⟨_, rfl⟩
  rw [IsSymm, transpose_mul, transpose_mul, diagonal_transpose, ← horth, horth, transpose_transpose,
    Matrix.mul_assoc]

/-- Graph Fourier transform `x̂ = V⁻¹ *ᵥ x` of a graph signal `x : Fin N → ℝ` with respect to an
eigenvector basis matrix `V`. -/
@[expose] noncomputable def gft {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ :=
  V⁻¹ *ᵥ x

/-- Inverse graph Fourier transform `x = V *ᵥ x̂` of a spectral vector `x̂ : Fin N → ℝ`. -/
@[expose] def igft {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (xhat : Fin N → ℝ) : Fin N → ℝ :=
  V *ᵥ xhat

theorem gft_def {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    gft V x = V⁻¹ *ᵥ x :=
  rfl

theorem igft_def {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (xhat : Fin N → ℝ) :
    igft V xhat = V *ᵥ xhat :=
  rfl

@[simp]
theorem gft_zero {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) : gft V 0 = 0 := by
  simp [gft]

@[simp]
theorem igft_zero {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) : igft V 0 = 0 := by
  simp [igft]

@[simp]
theorem gft_add {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) :
    gft V (x + y) = gft V x + gft V y := by
  simp [gft, mulVec_add]

@[simp]
theorem igft_add {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) :
    igft V (x + y) = igft V x + igft V y := by
  simp [igft, mulVec_add]

@[simp]
theorem gft_smul {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (x : Fin N → ℝ) :
    gft V (c • x) = c • gft V x := by
  simp [gft, mulVec_smul]

@[simp]
theorem igft_smul {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (x : Fin N → ℝ) :
    igft V (c • x) = c • igft V x := by
  simp [igft, mulVec_smul]

/-- Inverse GFT followed by GFT recovers the original graph signal when `V` is invertible. -/
@[simp]
theorem igft_gft {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V) (x : Fin N → ℝ) :
    igft V (gft V x) = x := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [igft, gft, mulVec_mulVec, Matrix.mul_nonsing_inv V hdet, one_mulVec]

/-- GFT followed by inverse GFT recovers the spectral coefficients when `V` is invertible. -/
@[simp]
theorem gft_igft {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V) (xhat : Fin N → ℝ) :
    gft V (igft V xhat) = xhat := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [gft, igft, mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, one_mulVec]

end SpectralAndGFT

section Bandlimited

/-- Definition 1 (`main.tex:147-156`): a graph signal `x : Fin N → ℝ` is `K`-bandlimited with
respect to `V` if its graph Fourier transform `gft V x` vanishes at every index `k ≥ K`. -/
@[expose] def IsBandlimited {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x : Fin N → ℝ) : Prop :=
  ∀ k : Fin N, K ≤ (k : ℕ) → gft V x k = 0

theorem isBandlimited_iff {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (x : Fin N → ℝ) :
    IsBandlimited V K x ↔ ∀ k : Fin N, K ≤ (k : ℕ) → gft V x k = 0 :=
  Iff.rfl

theorem isBandlimited_zero {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) :
    IsBandlimited V K 0 := by
  intro k _
  simp

theorem IsBandlimited.add {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} {K : ℕ} {x y : Fin N → ℝ}
    (hx : IsBandlimited V K x) (hy : IsBandlimited V K y) : IsBandlimited V K (x + y) := by
  intro k hk
  simp [hx k hk, hy k hk]

theorem IsBandlimited.smul {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} {K : ℕ} (c : ℝ) {x : Fin N → ℝ}
    (hx : IsBandlimited V K x) : IsBandlimited V K (c • x) := by
  intro k hk
  simp [hx k hk]

theorem IsBandlimited.mono {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {x : Fin N → ℝ} (hx : IsBandlimited V K₁ x) : IsBandlimited V K₂ x := by
  intro k hk
  exact hx k (le_trans hK hk)

theorem isBandlimited_of_le {N K : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (hK : N ≤ K)
    (x : Fin N → ℝ) : IsBandlimited V K x := by
  intro k hk
  omega

/-- First `K` columns `V_{(K)} : Matrix (Fin N) (Fin K) ℝ` of `V` for `K ≤ N`. -/
@[expose] def firstCols {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (hK : K ≤ N) :
    Matrix (Fin N) (Fin K) ℝ :=
  V.submatrix id (Fin.castLE hK)

/-- First `K` spectral coefficients `x̂_{(K)} : Fin K → ℝ` of `xhat : Fin N → ℝ`. -/
@[expose] def firstFreqs {N : ℕ} (xhat : Fin N → ℝ) (K : ℕ) (hK : K ≤ N) : Fin K → ℝ :=
  fun k ↦ xhat (Fin.castLE hK k)

/-- First `K` eigenvalues `Λ_{(K)} : Fin K → ℝ` of `lam : Fin N → ℝ`. -/
@[expose] def firstEigvals {N : ℕ} (lam : Fin N → ℝ) (K : ℕ) (hK : K ≤ N) : Fin K → ℝ :=
  fun k ↦ lam (Fin.castLE hK k)

@[simp]
theorem firstCols_apply {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (hK : K ≤ N)
    (i : Fin N) (k : Fin K) :
    firstCols V K hK i k = V i (Fin.castLE hK k) :=
  rfl

@[simp]
theorem firstFreqs_apply {N : ℕ} (xhat : Fin N → ℝ) (K : ℕ) (hK : K ≤ N) (k : Fin K) :
    firstFreqs xhat K hK k = xhat (Fin.castLE hK k) :=
  rfl

@[simp]
theorem firstEigvals_apply {N : ℕ} (lam : Fin N → ℝ) (K : ℕ) (hK : K ≤ N) (k : Fin K) :
    firstEigvals lam K hK k = lam (Fin.castLE hK k) :=
  rfl

private theorem firstCols_mulVec_eq_igft {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (hK : K ≤ N) (c : Fin K → ℝ) :
    firstCols V K hK *ᵥ c =
      igft V (fun l : Fin N ↦ if h : (l : ℕ) < K then c ⟨l, h⟩ else 0) := by
  ext i
  simp only [igft, mulVec, dotProduct, firstCols_apply]
  have hsub :
      ∑ k : Fin K, V i (Fin.castLE hK k) * c k =
        ∑ l ∈ Finset.univ.image (Fin.castLE hK),
          V i l * (if h : (l : ℕ) < K then c ⟨l, h⟩ else 0) := by
    rw [Finset.sum_image (Fin.castLE_injective hK).injOn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
  have hnotlt : ¬ (l : ℕ) < K := by
    intro hlt
    exact hl (Finset.mem_image.mpr ⟨⟨l, hlt⟩, Finset.mem_univ _, rfl⟩)
  simp [hnotlt]

/-- Every `K`-bandlimited signal `x` equals `V_{(K)} *ᵥ x̂_{(K)}`. -/
theorem eq_firstCols_mulVec_firstFreqs {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    {K : ℕ} (hK : K ≤ N) {x : Fin N → ℝ} (hx : IsBandlimited V K x) :
    x = firstCols V K hK *ᵥ firstFreqs (gft V x) K hK := by
  calc
    x = igft V (gft V x) := (igft_gft hV x).symm
    _ = firstCols V K hK *ᵥ firstFreqs (gft V x) K hK := by
      ext i
      simp only [igft, mulVec, dotProduct, firstCols_apply, firstFreqs_apply]
      symm
      calc
        ∑ k : Fin K, V i (Fin.castLE hK k) * gft V x (Fin.castLE hK k)
          = ∑ l ∈ Finset.univ.image (Fin.castLE hK), V i l * gft V x l := by
            rw [Finset.sum_image (Fin.castLE_injective hK).injOn]
        _ = ∑ l : Fin N, V i l * gft V x l := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            have hjk : K ≤ (j : ℕ) := by
              by_contra hlt
              push Not at hlt
              exact hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
            simp [hx j hjk]

/-- Any linear combination `V_{(K)} *ᵥ c` of the first `K` columns of an invertible `V` is
`K`-bandlimited. -/
theorem isBandlimited_firstCols_mulVec {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    {K : ℕ} (hK : K ≤ N) (c : Fin K → ℝ) :
    IsBandlimited V K (firstCols V K hK *ᵥ c) := by
  intro j hj
  rw [firstCols_mulVec_eq_igft, gft_igft hV]
  have hnotlt : ¬ (j : ℕ) < K := Nat.not_lt.mpr hj
  simp [hnotlt]

/-- First `K` frequency coefficients of `V_{(K)} *ᵥ c` recover `c`. -/
theorem firstFreqs_gft_firstCols_mulVec {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    {K : ℕ} (hK : K ≤ N) (c : Fin K → ℝ) :
    firstFreqs (gft V (firstCols V K hK *ᵥ c)) K hK = c := by
  ext k
  rw [firstFreqs_apply, firstCols_mulVec_eq_igft, gft_igft hV]
  simp

end Bandlimited

section SamplingAndTheorem1

/-- Row-selection sampling matrix `Ψ : Matrix (Fin m) (Fin N) ℝ` (Eq. (7), `main.tex:165-173`)
associated with a sampling index map `M : Fin m → Fin N`: `Ψ_{i,j} = 1` if `j = M i` and `0`
otherwise. -/
@[expose] def samplingMatrix {m N : ℕ} (M : Fin m → Fin N) : Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = M i then 1 else 0

theorem samplingMatrix_def {m N : ℕ} (M : Fin m → Fin N) :
    samplingMatrix M = Matrix.of fun i j ↦ if j = M i then 1 else 0 :=
  rfl

@[simp]
theorem samplingMatrix_apply {m N : ℕ} (M : Fin m → Fin N) (i : Fin m) (j : Fin N) :
    samplingMatrix M i j = if j = M i then 1 else 0 :=
  rfl

@[simp]
theorem samplingMatrix_mulVec {m N : ℕ} (M : Fin m → Fin N) (x : Fin N → ℝ) (i : Fin m) :
    (samplingMatrix M *ᵥ x) i = x (M i) := by
  simp [samplingMatrix, mulVec, dotProduct]

@[simp]
theorem samplingMatrix_mul_apply {m N P : ℕ} (M : Fin m → Fin N) (A : Matrix (Fin N) (Fin P) ℝ)
    (i : Fin m) (j : Fin P) :
    (samplingMatrix M * A) i j = A (M i) j := by
  simp [samplingMatrix, Matrix.mul_apply]

/-- Rank obstruction (`main.tex`, Section IV): if `m < N`, no pair of linear sampling and
interpolation operators `Ψ : Matrix (Fin m) (Fin N) ℝ` and `Φ : Matrix (Fin N) (Fin m) ℝ` can
satisfy `Φ * Ψ = 1`. -/
theorem no_perfect_recovery_all_signals {m N : ℕ} (hm : m < N)
    (Φ : Matrix (Fin N) (Fin m) ℝ) (Ψ : Matrix (Fin m) (Fin N) ℝ) :
    Φ * Ψ ≠ 1 := by
  intro h
  have hle : (Φ * Ψ).rank ≤ m :=
    le_trans (Matrix.rank_mul_le_right Φ Ψ) (by simpa using Matrix.rank_le_height Ψ)
  rw [h, Matrix.rank_one, Fintype.card_fin] at hle
  exact Nat.not_le_of_lt hm hle

/-- Rectangular left-inverse recovery for `K`-bandlimited graph signals: whenever `W` is a left
inverse of `Ψ * V_{(K)}`, setting `Φ = V_{(K)} * W` achieves `Φ *ᵥ (Ψ *ᵥ x) = x` for every
`x ∈ BL_K(V)`. -/
theorem singleGraphRecovery_leftInv {N m K : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    (hK : K ≤ N) (Ψ : Matrix (Fin m) (Fin N) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    (hW : W * (Ψ * firstCols V K hK) = 1) {x : Fin N → ℝ} (hx : IsBandlimited V K x) :
    (firstCols V K hK * W) *ᵥ (Ψ *ᵥ x) = x ∧
      W *ᵥ (Ψ *ᵥ x) = firstFreqs (gft V x) K hK := by
  have hx_eq := eq_firstCols_mulVec_firstFreqs hV hK hx
  have hfreq : W *ᵥ (Ψ *ᵥ x) = firstFreqs (gft V x) K hK := by
    calc
      W *ᵥ (Ψ *ᵥ x) = W *ᵥ (Ψ *ᵥ (firstCols V K hK *ᵥ firstFreqs (gft V x) K hK)) := by
        rw [← hx_eq]
      _ = (W * (Ψ * firstCols V K hK)) *ᵥ firstFreqs (gft V x) K hK := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = firstFreqs (gft V x) K hK := by
        rw [hW, one_mulVec]
  refine ⟨?_, hfreq⟩
  calc
    (firstCols V K hK * W) *ᵥ (Ψ *ᵥ x) = firstCols V K hK *ᵥ (W *ᵥ (Ψ *ᵥ x)) := by
      rw [← mulVec_mulVec]
    _ = firstCols V K hK *ᵥ firstFreqs (gft V x) K hK := by
      rw [hfreq]
    _ = x := hx_eq.symm

private theorem isUnit_of_rank_eq_fin {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) (h : B.rank = K) :
    IsUnit B := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  dsimp only [Set.finrank]
  rw [← Matrix.rank_eq_finrank_span_cols, h, Fintype.card_fin]

/-- Theorem 1 (Eqs. (8)–(9), `main.tex:188-205`): for a `K`-bandlimited signal `x ∈ BL_K(V)` and a
`K × N` sampling operator `Ψ` with `rank(Ψ * V_{(K)}) = K`, setting `W = (Ψ * V_{(K)})⁻¹` and
`Φ = V_{(K)} * W` achieves exact recovery `x = Φ *ᵥ (Ψ *ᵥ x)`, and `Ψ *ᵥ x` is a graph signal
on the sampled graph shift `A_M = W⁻¹ * diagonal Λ_{(K)} * W` with GFT matrix `W`. -/
theorem singleGraphRecovery {N K : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    (lam : Fin N → ℝ) (hK : K ≤ N) (Ψ : Matrix (Fin K) (Fin N) ℝ)
    (hrank : (Ψ * firstCols V K hK).rank = K) :
    let B := Ψ * firstCols V K hK
    let W := B⁻¹
    let Φ := firstCols V K hK * W
    let AM := W⁻¹ * diagonal (firstEigvals lam K hK) * W
    IsUnit B ∧ IsUnit W ∧ W⁻¹ = B ∧
      (∀ x : Fin N → ℝ, IsBandlimited V K x →
        Φ *ᵥ (Ψ *ᵥ x) = x ∧ gft W⁻¹ (Ψ *ᵥ x) = firstFreqs (gft V x) K hK) ∧
      IsEigendecomposition AM W⁻¹ (firstEigvals lam K hK) := by
  dsimp only
  set B := Ψ * firstCols V K hK
  have hB : IsUnit B := isUnit_of_rank_eq_fin B hrank
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hW : IsUnit B⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hB
  have hWinv : (B⁻¹)⁻¹ = B := Matrix.nonsing_inv_nonsing_inv B hBdet
  have hWB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hBW : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  refine ⟨hB, hW, hWinv, ?_, ⟨⟨⟨B, B⁻¹, hBW, hWB⟩, hWinv.symm⟩, by rw [hWinv]⟩⟩
  intro x hx
  have hrec := singleGraphRecovery_leftInv hV hK Ψ B⁻¹ hWB hx
  refine ⟨hrec.1, ?_⟩
  rw [gft, hWinv, hrec.2]

/-- Existence of an admissible `K`-row sampling set (`main.tex`, Section IV): when `V` is
invertible and `K ≤ N`, the first `K` columns `V_{(K)}` have rank `K`, so there exists an
injective row selection `M : Fin K → Fin N` with `rank(samplingMatrix M * V_{(K)}) = K`. -/
theorem exists_admissible_sampling {N K : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    (hK : K ≤ N) :
    ∃ M : Fin K → Fin N, Function.Injective M ∧ (samplingMatrix M * firstCols V K hK).rank = K := by
  have hcol_li : LinearIndependent ℝ (fun k : Fin K ↦ (firstCols V K hK).col k) := by
    have hV_li : LinearIndependent ℝ V.col := (Matrix.linearIndependent_col_iff_isUnit).mpr hV
    exact hV_li.comp (Fin.castLE hK) (Fin.castLE_injective hK)
  have hrank_cols : (firstCols V K hK).rank = K := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol_li, Fintype.card_fin]
  have hrank_rows : Module.finrank ℝ (Submodule.span ℝ (Set.range (firstCols V K hK).row)) = K := by
    have htr : (firstCols V K hK)ᵀ.rank = K := by
      rw [Matrix.rank_transpose, hrank_cols]
    rw [Matrix.rank_eq_finrank_span_cols] at htr
    exact htr
  have hspan_top : Submodule.span ℝ (Set.range (firstCols V K hK).row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using hrank_rows)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range (firstCols V K hK).row)
  have : Finite s := ((Set.finite_range _).subset hs_sub).to_subtype
  have : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = K := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin K → ℝ))) = K := by
      rw [hs_span, hspan_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
    rw [finrank_span_set_eq_card (R := ℝ) hs_li] at hfin
    simpa using hfin
  let e : Fin K ≃ s := Fintype.equivOfCardEq (by simp [hcard])
  choose idx hidx using fun a : s ↦ hs_sub a.2
  refine ⟨fun k ↦ idx (e k), ?_, ?_⟩
  · intro k₁ k₂ h
    dsimp only at h
    have hrow : (firstCols V K hK).row (idx (e k₁)) = (firstCols V K hK).row (idx (e k₂)) := by
      rw [h]
    rw [hidx (e k₁), hidx (e k₂)] at hrow
    exact e.injective (Subtype.ext hrow)
  · have hM_li : LinearIndependent ℝ
        (fun k : Fin K ↦ (samplingMatrix (fun i ↦ idx (e i)) * firstCols V K hK).row k) := by
      have hrows_eq : (fun k : Fin K ↦
          (samplingMatrix (fun i ↦ idx (e i)) * firstCols V K hK).row k) =
          (fun a : s ↦ (a : Fin K → ℝ)) ∘ e := by
        ext k j
        simp only [Matrix.row, Function.comp_apply, samplingMatrix_mul_apply]
        exact congrFun (hidx (e k)) j
      rw [hrows_eq]
      exact hs_li.comp e e.injective
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hcols_eq : (samplingMatrix (fun i ↦ idx (e i)) * firstCols V K hK)ᵀ.col =
        fun k : Fin K ↦ (samplingMatrix (fun i ↦ idx (e i)) * firstCols V K hK).row k := by
      ext k j
      rfl
    rw [hcols_eq, finrank_span_eq_card hM_li, Fintype.card_fin]

end SamplingAndTheorem1

end Papers.arxiv_1809_10049

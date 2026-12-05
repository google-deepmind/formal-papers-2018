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

public import Papers.arxiv_1811_01170.HilbertQuantumCones
public import Papers.arxiv_1811_01170.QuantumBipolar

/-!
# Quantum Polars, Bipolar Equivalences, and Self-Duality of `H_o` (Section 3.6)

Formalization of the first half of Section 3.6 (lines 2139–2256) of Anar Dosi, *Separable
morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking maps*
(`arXiv:1811.01170v1`): `\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}}`, `\mathfrak{B}_e`,
Lemma `\label{lBP1}`, the order matrix norm `‖·‖_e`, and norm equivalence Lemma `\label{lBP2}`
(`10⁻¹ \mathfrak{B}_e ⊆q \mathfrak{B} ⊆q 2 \mathfrak{B}_e`). See `OperatorHilbertSelfDual.lean`
for Theorem `\label{tMm1}`, Remarks `\label{remBPL1}` and `\label{remBPL2}`, and `\mathrm{SOH}(n)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Shifted State Set and Polar Ball `\mathfrak{B}_e` -/

section PolarBallDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem diag_conjTranspose {V : Type*} [AddCommMonoid V] [StarAddMonoid V]
    {e : V} (he_star : star e = e) (n : ℕ) :
    (Matrix.diagonal fun _ : Fin n ↦ e)ᴴ = Matrix.diagonal (fun _ : Fin n ↦ e) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm, he_star]

theorem diag_unit_ohMatrixNorm_le_one {e : H} (he_norm : ‖e‖ = 1) (n : ℕ) :
    ohMatrixNorm (Matrix.diagonal fun _ : Fin n ↦ e) ≤ 1 := by
  refine (sq_le_sq₀ (ohMatrixNorm_nonneg _) zero_le_one).mp ?_
  rw [ohMatrixNorm_sq, one_pow, show matrixPairingProd hilbertPairing
      (Matrix.diagonal fun _ : Fin n ↦ e) ((Matrix.diagonal fun _ : Fin n ↦ e).map toConj) = 1 by
    ext ⟨i, s⟩ ⟨j, t⟩; by_cases hij : i = j <;> by_cases hst : s = t <;>
      simp_all [matrixPairingProd_apply, Matrix.one_apply, Prod.ext_iff]]
  exact Matrix.l2OpNorm_one_le

theorem l2OpNorm_matrixPairingProd_flip_eq {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {p q m n : ℕ}
    (w : Matrix (Fin m) (Fin n) W) (ζ : Matrix (Fin p) (Fin q) V) :
    Matrix.l2OpNorm (matrixPairingProd pair.flip w ζ) =
      Matrix.l2OpNorm (matrixPairingProd pair ζ w) := by
  rw [show matrixPairingProd pair.flip w ζ =
      Matrix.reindex (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm
        (matrixPairingProd pair ζ w) by ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply],
    Matrix.l2OpNorm_reindex]

theorem eq_zero_of_matrixPairingProd_self_eq_zero {n : ℕ} {η : Matrix (Fin n) (Fin n) H}
    (h0 : matrixPairingProd hilbertPairing η (η.map toConj) = 0) : η = 0 := by
  ext i j; rw [Matrix.zero_apply, ← norm_le_zero_iff]
  have hre := congrArg (fun M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ ↦ (M (i, i) (j, j)).re) h0
  simp only [matrixPairingProd_apply, Matrix.map_apply, hilbertPairing_apply, ofConj_toConj,
    inner_self_eq_norm_sq_to_K, Matrix.zero_apply, Complex.zero_re] at hre
  nlinarith [norm_nonneg (η i j), show ‖η i j‖ ^ 2 = 0 by simpa [← Complex.ofReal_pow] using hre]

theorem eq_zero_of_ohMatrixNorm_le_zero {n : ℕ} {η : Matrix (Fin n) (Fin n) H}
    (h0 : ohMatrixNorm η ≤ 0) : η = 0 := by
  have hsq : Matrix.l2OpNorm (matrixPairingProd hilbertPairing η (η.map toConj)) = 0 := by
    rw [← ohMatrixNorm_sq η, le_antisymm h0 (ohMatrixNorm_nonneg η)]; norm_num
  exact eq_zero_of_matrixPairingProd_self_eq_zero <| by
    ext p q; rw [Matrix.zero_apply, ← norm_le_zero_iff]
    exact hsq ▸ Matrix.norm_entry_le_l2OpNorm _ p q

theorem ohMatrixNorm_le_one_of_scaled_l2OpNorm {n : ℕ} {η : Matrix (Fin n) (Fin n) H}
    (h : ∀ _ : 0 < ohMatrixNorm η, Matrix.l2OpNorm
      (matrixPairingProd hilbertPairing (((ohMatrixNorm η)⁻¹ : ℂ) • η) (η.map toConj)) ≤ 1) :
    ohMatrixNorm η ≤ 1 := by
  by_cases h0 : ohMatrixNorm η ≤ 0
  · linarith
  · have hpos := lt_of_not_ge h0
    have hle := h hpos
    rw [show matrixPairingProd hilbertPairing (((ohMatrixNorm η)⁻¹ : ℂ) • η) (η.map toConj) =
        ((ohMatrixNorm η)⁻¹ : ℂ) • matrixPairingProd hilbertPairing η (η.map toConj) by
          ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply, hilbertPairing_apply],
      Matrix.l2OpNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      ← ohMatrixNorm_sq η, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hle
    exact hle

theorem matrixPairingProd_add_diag_unit {e : H} (he_norm : ‖e‖ = 1) {n : ℕ}
    {θ η₀ : Matrix (Fin n) (Fin n) H} (hθ : coeffMatrix θ e = 0) (hη₀ : coeffMatrix η₀ e = 0) :
    matrixPairingProd hilbertPairing (θ + Matrix.diagonal fun _ : Fin n ↦ e)
        (η₀.map toConj + Matrix.diagonal fun _ : Fin n ↦ toConj e) =
      1 + matrixPairingProd hilbertPairing θ (η₀.map toConj) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  have hθ0 : ⟪e, θ i j⟫_ℂ = 0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hθ
  have hη0' : ⟪η₀ s t, e⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      show ⟪e, η₀ s t⟫_ℂ = 0 from congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M s t) hη₀,
      map_zero]
  simp only [matrixPairingProd_apply, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply,
    hilbertPairing_apply, ofConj_add, ofConj_toConj, Matrix.one_apply, Prod.ext_iff,
    inner_add_left, inner_add_right]
  by_cases hij : i = j <;> by_cases hst : s = t <;>
    simp [hij, hst, hθ0, hη0', he_norm, show ⟪e, θ j j⟫_ℂ = 0 from by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M j j) hθ,
      show ⟪η₀ t t, e⟫_ℂ = 0 from by
        rw [← inner_conj_symm,
          show ⟪e, η₀ t t⟫_ℂ = 0 from congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M t t) hη₀,
          map_zero], add_comm]

section WithStar

variable [Star H]

/-- The shifted conjugate state set `\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}}`
(lines 2141–2143). -/
def conjOhStateSet (e : H) : QuantumSet (ConjHilbert H) :=
  QuantumSet.map toConj (ohHermPerpBall e) +q QuantumSet.unitSet (toConj e)

/-- The shifted state set `\mathfrak{B}_h^e + \mathfrak{e}` on `H` (lines 2265–2266). -/
def ohStateSet (e : H) : QuantumSet H := ohHermPerpBall e +q QuantumSet.unitSet e

/-- The polar unit ball `\mathfrak{B}_e = (\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}})^⊙`
(lines 2154–2156). -/
def ohUnitBall (e : H) : QuantumSet H :=
  QuantumSet.absMatrixPolar hilbertPairing.flip (conjOhStateSet e)

theorem conjOhStateSet_def (e : H) : conjOhStateSet e =
    QuantumSet.map toConj (ohHermPerpBall e) +q QuantumSet.unitSet (toConj e) := rfl

theorem ohStateSet_def (e : H) : ohStateSet e = ohHermPerpBall e +q QuantumSet.unitSet e := rfl

theorem ohUnitBall_def (e : H) :
    ohUnitBall e = QuantumSet.absMatrixPolar hilbertPairing.flip (conjOhStateSet e) := rfl

@[simp] theorem mem_conjOhStateSet_iff {e : H} {n : ℕ}
    (w : Matrix (Fin n) (Fin n) (ConjHilbert H)) :
    w ∈ conjOhStateSet e n ↔ ∃ η ∈ ohHermPerpBall e n,
      w = η.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e) :=
  ⟨fun ⟨_, ⟨η, hη, rfl⟩, _, hu, hw⟩ ↦ ⟨η, hη, by
      have hu' : _ = Matrix.diagonal (fun _ : Fin n ↦ toConj e) := hu
      rw [hw, hu']⟩,
   fun ⟨η, hη, hw⟩ ↦ ⟨η.map toConj, ⟨η, hη, rfl⟩, Matrix.diagonal (fun _ : Fin n ↦ toConj e),
     rfl, hw⟩⟩

@[simp] theorem mem_ohStateSet_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ ohStateSet e n ↔ ∃ η ∈ ohHermPerpBall e n,
      ζ = η + Matrix.diagonal (fun _ : Fin n ↦ e) :=
  ⟨fun ⟨η, hη, _, hu, hζ⟩ ↦ ⟨η, hη, by
      have hu' : _ = Matrix.diagonal (fun _ : Fin n ↦ e) := hu
      rw [hζ, hu']⟩,
   fun ⟨η, hη, hζ⟩ ↦ ⟨η, hη, Matrix.diagonal (fun _ : Fin n ↦ e), rfl, hζ⟩⟩

@[simp] theorem mem_ohUnitBall_iff {e : H} {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ ohUnitBall e n ↔ ∀ (m : ℕ), ∀ w ∈ conjOhStateSet e m,
      Matrix.l2OpNorm (matrixPairingProd hilbertPairing.flip w ζ) ≤ 1 := Iff.rfl

theorem isAbsMatrixConvex_ohUnitBall (e : H) : (ohUnitBall e).IsAbsMatrixConvex :=
  QuantumSet.isAbsMatrixConvex_absMatrixPolar hilbertPairing.flip (conjOhStateSet e)

/-- Every `absMatrixPolar pair.flip D` is levelwise closed in `σ(V, W)^{n²}`. -/
theorem isClosed_absMatrixPolar_weakBilin {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (D : QuantumSet W) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair))
      (QuantumSet.absMatrixPolar pair.flip D n) := by
  let Idx := Σ m : ℕ, {w : Matrix (Fin m) (Fin m) W // w ∈ D m} ×
    {ξ : EuclideanSpace ℂ (Fin n × Fin m) // ‖ξ‖ ≤ 1} ×
    {η : EuclideanSpace ℂ (Fin n × Fin m) // ‖η‖ ≤ 1}
  let F (p : Idx) : Set (Matrix (Fin n) (Fin n) (WeakBilin pair)) :=
    {u | ‖(∑ i : Fin n, ∑ s : Fin p.1, ∑ j : Fin n, ∑ t : Fin p.1,
      star (p.2.2.2.1 (i, s)) * pair (u i j : V) (p.2.1.1 s t) *
        p.2.2.1.1 (j, t) : ℂ)‖ ≤ 1}
  have heq : (QuantumSet.absMatrixPolar pair.flip D n :
      Set (Matrix (Fin n) (Fin n) (WeakBilin pair))) = ⋂ p : Idx, F p := by
    ext u
    rw [show u ∈ (QuantumSet.absMatrixPolar pair.flip D n :
        Set (Matrix (Fin n) (Fin n) (WeakBilin pair))) ↔
        ∀ (m : ℕ), ∀ w ∈ D m,
          Matrix.l2OpNorm (matrixPairingProd pair.flip w (u : Matrix (Fin n) (Fin n) V)) ≤ 1 from
      Iff.rfl]
    refine ⟨fun hu ↦ Set.mem_iInter.mpr fun ⟨m, ⟨w, hw⟩, ⟨ξ, hξ⟩, ⟨η, hη⟩⟩ ↦
        (l2OpNorm_matrixPairingProd_le_iff pair _ _ zero_le_one).mp
          (l2OpNorm_matrixPairingProd_flip_eq pair w u ▸ hu m w hw) ξ η hξ hη,
      fun hu m w hw ↦ (l2OpNorm_matrixPairingProd_flip_eq pair w u).trans_le <|
        (l2OpNorm_matrixPairingProd_le_iff pair _ _ zero_le_one).mpr
          fun ξ η hξ hη ↦ Set.mem_iInter.mp hu ⟨m, ⟨w, hw⟩, ⟨ξ, hξ⟩, ⟨η, hη⟩⟩⟩
  rw [heq]; refine isClosed_iInter fun p ↦ isClosed_le ?_ continuous_const
  exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun s _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun t _ ↦
      (continuous_const.mul ((WeakBilin.eval_continuous pair (p.2.1.1 s t)).comp
        ((continuous_apply j).comp (continuous_apply i)))).mul continuous_const).norm

theorem isClosed_ohUnitBall (e : H) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing)) (ohUnitBall e n) :=
  isClosed_absMatrixPolar_weakBilin hilbertPairing (conjOhStateSet e) n

omit [Star H] in
/-- Pairing `ζ ∈ M_n(H)^e` with `\overline{η_0} + \overline{e}^{⊕ m}` ignores
`\overline{e}^{⊕ m}`. -/
theorem matrixPairingProd_of_perp_conjOhStateSet {e : H} {n m : ℕ}
    {ζ : Matrix (Fin n) (Fin n) H} (hζ : coeffMatrix ζ e = 0) {η₀ : Matrix (Fin m) (Fin m) H} :
    matrixPairingProd hilbertPairing ζ
        (η₀.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)) =
      matrixPairingProd hilbertPairing ζ (η₀.map toConj) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  have h0 : ⟪e, ζ i j⟫_ℂ = 0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hζ
  simp only [matrixPairingProd_apply, Matrix.add_apply, Matrix.map_apply, map_add,
    hilbertPairing_apply, ofConj_toConj, add_eq_left]
  by_cases hst : s = t <;> simp [hst, h0]

/-- `\mathfrak{B}_h^e ⊆q \mathfrak{B}_e`. -/
theorem ohHermPerpBall_subset_ohUnitBall (e : H) : ohHermPerpBall e ⊆q ohUnitBall e := by
  intro n ζ hζ m w hw; rw [mem_ohHermPerpBall_iff] at hζ
  obtain ⟨η₀, hη₀, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw; rw [mem_ohHermPerpBall_iff] at hη₀
  rw [l2OpNorm_matrixPairingProd_flip_eq, matrixPairingProd_of_perp_conjOhStateSet hζ.2.2]
  exact (pisier_matrix_schwarz ζ η₀).trans
    ((mul_le_mul hζ.1 hη₀.1 (ohMatrixNorm_nonneg _) zero_le_one).trans_eq (mul_one 1))

/-- `\mathfrak{e} ⊆q \mathfrak{B}_e`. -/
theorem unitSet_subset_ohUnitBall {e : H} (he_norm : ‖e‖ = 1) :
    QuantumSet.unitSet e ⊆q ohUnitBall e := by
  intro n u hu m w hw; have hu_eq : u = Matrix.diagonal (fun _ : Fin n ↦ e) := hu
  obtain ⟨η₀, hη₀, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw; rw [mem_ohHermPerpBall_iff] at hη₀
  rw [show matrixPairingProd hilbertPairing.flip
      (η₀.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)) u = 1 by
    ext ⟨s, i⟩ ⟨t, j⟩
    have h0' : ⟪η₀ s t, e⟫_ℂ = 0 := by
      rw [← inner_conj_symm,
        show ⟪e, η₀ s t⟫_ℂ = 0 from congrArg (fun M ↦ M s t) hη₀.2.2, map_zero]
    rw [hu_eq, matrixPairingProd_apply, LinearMap.flip_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hst : s = t
    · subst hij hst; simp [hilbertPairing_apply, inner_add_left, h0', he_norm]
    · simp [hij, hst, hilbertPairing_apply, h0', Prod.ext_iff]
    · simp [hij, hst]
    · simp [hij, hst]]
  exact Matrix.l2OpNorm_one_le

end WithStar

section StarAddMonoidProps

variable [StarAddMonoid H]

theorem zero_mem_ohHermPerpBall (e : H) (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) H) ∈ ohHermPerpBall e n :=
  (mem_ohHermPerpBall_iff 0).mpr
    ⟨by simp, Matrix.conjTranspose_zero, by ext i j; simp [coeffMatrix_apply]⟩

/-- `\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}} ⊆q M(\overline{H})_{he}`
(lines 2143–2153). -/
theorem conjOhStateSet_subset_hermUnitSlice {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    conjOhStateSet e ⊆q hermUnitSlice hilbertPairing e := by
  intro n w hw; obtain ⟨η, hη, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw
  rw [mem_ohHermPerpBall_iff] at hη; rw [mem_hermUnitSlice_iff]
  refine ⟨by rw [Matrix.conjTranspose_add, map_toConj_conjTranspose, hη.2.1,
      diag_conjTranspose (by rw [← toConj_star, he_star])], fun i j ↦ ?_⟩
  have h0' : ∀ a b, ⟪η a b, e⟫_ℂ = 0 := fun a b ↦ by
    rw [← inner_conj_symm, show ⟪e, η a b⟫_ℂ = 0 from congrArg (fun M ↦ M a b) hη.2.2, map_zero]
  by_cases hij : i = j
  · subst hij; simp [hilbertPairing_apply, inner_add_left, h0', he_norm]
  · simp [hij, hilbertPairing_apply, h0']

/-- Unique decomposition of `w ∈ M_n(\overline{H})_{he}` as
`\overline{η_0} + \overline{e}^{⊕ n}`. -/
theorem hermUnitSlice_hilbert_decomp {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {n : ℕ} {w : Matrix (Fin n) (Fin n) (ConjHilbert H)}
    (hw : w ∈ hermUnitSlice hilbertPairing e n) :
    let η₀ : Matrix (Fin n) (Fin n) H :=
      w.map ConjHilbert.ofConj - Matrix.diagonal (fun _ : Fin n ↦ e)
    η₀ᴴ = η₀ ∧ coeffMatrix η₀ e = 0 ∧
      w = η₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e) := by
  rw [mem_hermUnitSlice_iff] at hw; dsimp only
  set η₀ : Matrix (Fin n) (Fin n) H :=
    w.map ConjHilbert.ofConj - Matrix.diagonal (fun _ : Fin n ↦ e)
  have hw_of : (w.map ConjHilbert.ofConj)ᴴ = w.map ConjHilbert.ofConj := by
    ext i j; exact congrArg ConjHilbert.ofConj (congrArg (fun M ↦ M i j) hw.1)
  refine ⟨by simp only [η₀, Matrix.conjTranspose_sub, hw_of, diag_conjTranspose he_star], ?_, ?_⟩
  · ext i j; have hij := hw.2 i j; simp only [hilbertPairing_apply] at hij
    have hij' : ⟪e, (w i j).ofConj⟫_ℂ = if i = j then 1 else 0 := by
      rw [← inner_conj_symm, hij]; split_ifs <;> simp
    by_cases h : i = j
    · subst h; simp [η₀, coeffMatrix_apply, inner_sub_right, hij', he_norm]
    · simp [η₀, coeffMatrix_apply, hij', h]
  · ext i j; by_cases hij : i = j <;> simp [η₀, hij]

/-- `\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}}` is matrix additive (lines 2156–2158). -/
theorem isMatrixAdditive_conjOhStateSet (e : H) : (conjOhStateSet e).IsMatrixAdditive := by
  intro m n w₁ w₂ hw₁ hw₂; rw [mem_conjOhStateSet_iff] at hw₁ hw₂ ⊢
  obtain ⟨η₁, hη₁, rfl⟩ := hw₁; obtain ⟨η₂, hη₂, rfl⟩ := hw₂
  rw [mem_ohHermPerpBall_iff] at hη₁ hη₂
  refine ⟨Matrix.finBlockDiag η₁ η₂, (mem_ohHermPerpBall_iff _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ohMatrixNorm_finBlockDiag]; exact max_le hη₁.1 hη₂.1
  · simp [hη₁.2.1, hη₂.2.1]
  · ext i j
    refine Fin.addCases
      (fun i₁ ↦ Fin.addCases
        (fun j₁ ↦ by
          have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i₁ j₁) hη₁.2.2
          simpa [coeffMatrix_apply] using h1)
        (fun j₂ ↦ by simp [coeffMatrix_apply]) j)
      (fun i₂ ↦ Fin.addCases
        (fun j₁ ↦ by simp [coeffMatrix_apply])
        (fun j₂ ↦ by
          have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i₂ j₂) hη₂.2.2
          simpa [coeffMatrix_apply] using h2) j) i
  · ext i j
    refine Fin.addCases
      (fun i₁ ↦ Fin.addCases
        (fun j₁ ↦ by
          simp [Matrix.add_apply, Matrix.map_apply, Matrix.finBlockDiag_castAdd_castAdd,
            Matrix.diagonal_apply, Fin.castAdd_inj])
        (fun j₂ ↦ by
          simp [Matrix.finBlockDiag_castAdd_natAdd,
            show Fin.castAdd n i₁ ≠ Fin.natAdd m j₂ by simp [Fin.ext_iff]; omega]) j)
      (fun i₂ ↦ Fin.addCases
        (fun j₁ ↦ by
          simp [Matrix.finBlockDiag_natAdd_castAdd,
            show Fin.natAdd m i₂ ≠ Fin.castAdd n j₁ by simp [Fin.ext_iff]; omega])
        (fun j₂ ↦ by
          simp [Matrix.add_apply, Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd,
            Matrix.diagonal_apply, Fin.natAdd_inj]) j) i

end StarAddMonoidProps

section StarModuleProps

variable [StarAddMonoid H] [StarModule ℂ H]

theorem inv_norm_smul_mem_ohHermPerpBall {e : H} {n : ℕ} {η : Matrix (Fin n) (Fin n) H}
    (hη_h : ηᴴ = η) (hη_p : coeffMatrix η e = 0) (hpos : 0 < ohMatrixNorm η) :
    ((ohMatrixNorm η)⁻¹ : ℂ) • η ∈ ohHermPerpBall e n :=
  (mem_ohHermPerpBall_iff _).mpr
    ⟨by rw [ohMatrixNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne'],
     by simp [Matrix.conjTranspose_smul, hη_h],
     by ext i j; simp [coeffMatrix_apply, inner_smul_right,
          show ⟪e, η i j⟫_ℂ = 0 from congrArg (fun M ↦ M i j) hη_p]⟩

/-- `\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}}` is closed under isometric compressions
`a w a^*` (`a a^* = I_m`, lines 2156–2158). -/
theorem opBimodule_conjOhStateSet_mem_of_isometry {n m : ℕ}
    {a : Matrix (Fin m) (Fin n) ℂ} (ha : a * aᴴ = 1)
    {e : H} {w : Matrix (Fin n) (Fin n) (ConjHilbert H)} (hw : w ∈ conjOhStateSet e n) :
    Matrix.opBimodule a w aᴴ ∈ conjOhStateSet e m := by
  obtain ⟨η, hη, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw; rw [mem_ohHermPerpBall_iff] at hη
  have ha_norm : Matrix.l2OpNorm a ≤ 1 := by
    rw [← Matrix.l2OpNorm_conjTranspose a]
    exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (by simp [ha])
  let η' : Matrix (Fin m) (Fin m) H := Matrix.opBimodule aᴴᵀ η aᵀ
  refine (mem_conjOhStateSet_iff _).mpr ⟨η', (mem_ohHermPerpBall_iff _).mpr
    ⟨(ohMatrixNorm_opBimodule_le aᴴᵀ η aᵀ).trans ?_, ?_, ?_⟩, ?_⟩
  · have h1 : Matrix.l2OpNorm aᴴᵀ ≤ 1 := by
      rwa [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_conjTranspose]
    have h2 : Matrix.l2OpNorm aᵀ ≤ 1 := (Matrix.l2OpNorm_transpose a).le.trans ha_norm
    nlinarith [ohMatrixNorm_nonneg η, Matrix.l2OpNorm_nonneg aᵀ, mul_le_mul h1 hη.1
      (ohMatrixNorm_nonneg _) zero_le_one]
  · ext i j; simp only [η', Matrix.conjTranspose_apply, Matrix.opBimodule_apply,
      Matrix.transpose_apply, star_sum, star_smul, star_mul', star_star]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show star (η l k) = η k l from congrArg (fun M ↦ M k l) hη.2.1, mul_comm]
  · ext i j; simp only [η', coeffMatrix_apply, Matrix.opBimodule_apply, inner_sum,
      inner_smul_right, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [show ⟪e, η k l⟫_ℂ = 0 from congrArg (fun M ↦ M k l) hη.2.2, mul_zero]
  · rw [Matrix.opBimodule_add_mid, show η'.map toConj = Matrix.opBimodule a (η.map toConj) aᴴ by
        have hL : aᴴᵀᴴᵀ = a := by ext i j; simp
        have hR : aᵀᴴᵀ = aᴴ := by ext i j; simp
        simpa [η', hL, hR] using faeb aᴴᵀ η aᵀ,
      show Matrix.opBimodule a (Matrix.diagonal fun _ : Fin n ↦ toConj e) aᴴ =
          Matrix.diagonal (fun _ : Fin m ↦ toConj e) by
        ext i j; simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply]
        have hrow : ∀ k : Fin n, (∑ l : Fin n, (a i k * star (a j l)) •
            (if k = l then toConj e else 0)) = (a i k * aᴴ k j) • toConj e := fun k ↦ by
          rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]; simp
        simp_rw [hrow, ← Finset.sum_smul, ← Matrix.mul_apply, ha, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]]

end StarModuleProps

end PolarBallDefinitions

/-! ### 2. Lemma `\label{lBP1}` (Lines 2160–2205) -/

section LemmaLBP1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H]

/-- **Lemma `\label{lBP1}`** (lines 2160–2163):
`\mathfrak{B}_e^⊙ ∩ M(\overline{H})_{he} = \overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}}`.
-/
theorem lBP1 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    QuantumSet.absMatrixPolar hilbertPairing (ohUnitBall e) ∩q hermUnitSlice hilbertPairing e =
      conjOhStateSet e := by
  refine QuantumSet.subset_antisymm ?_ fun n w hw ↦
    ⟨QuantumSet.subset_absMatrixBipolar hilbertPairing.flip (conjOhStateSet e) n hw,
      conjOhStateSet_subset_hermUnitSlice he_star he_norm n hw⟩
  intro n w ⟨hpol, hw_slice⟩
  obtain ⟨hη₀_herm, hη₀_perp, hw_eq⟩ := hermUnitSlice_hilbert_decomp he_star he_norm hw_slice
  let η₀ : Matrix (Fin n) (Fin n) H :=
    w.map ConjHilbert.ofConj - Matrix.diagonal (fun _ : Fin n ↦ e)
  change η₀ᴴ = η₀ at hη₀_herm; change coeffMatrix η₀ e = 0 at hη₀_perp
  change w = η₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e) at hw_eq
  refine (mem_conjOhStateSet_iff w).mpr ⟨η₀, (mem_ohHermPerpBall_iff η₀).mpr
    ⟨ohMatrixNorm_le_one_of_scaled_l2OpNorm fun hpos ↦ ?_, hη₀_herm, hη₀_perp⟩, hw_eq⟩
  have hζ_mem := inv_norm_smul_mem_ohHermPerpBall hη₀_herm hη₀_perp hpos
  have hle := hpol n (((ohMatrixNorm η₀)⁻¹ : ℂ) • η₀) (ohHermPerpBall_subset_ohUnitBall e n hζ_mem)
  rwa [hw_eq, matrixPairingProd_of_perp_conjOhStateSet ((mem_ohHermPerpBall_iff _).mp hζ_mem).2.2]
    at hle

/-- Closed absolutely matrix convex hull consequence in Lemma `\label{lBP1}` (lines 2194–2204). -/
theorem closedAbsMatrixConvexHull_conjOhStateSet_inter_hermUnitSlice {e : H}
    (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    let _ : TopologicalSpace (ConjHilbert H) :=
      inferInstanceAs (TopologicalSpace (WeakBilin hilbertPairing.flip))
    (conjOhStateSet e).closedAbsMatrixConvexHull ∩q hermUnitSlice hilbertPairing e =
      conjOhStateSet e := by
  let _ : TopologicalSpace (ConjHilbert H) :=
    inferInstanceAs (TopologicalSpace (WeakBilin hilbertPairing.flip))
  refine QuantumSet.subset_antisymm ?_ fun n w hw ↦
    ⟨QuantumSet.subset_closedAbsMatrixConvexHull (conjOhStateSet e) n hw,
      conjOhStateSet_subset_hermUnitSlice he_star he_norm n hw⟩
  intro n w ⟨hcl, hw_slice⟩; rw [← lBP1 he_star he_norm]; refine ⟨?_, hw_slice⟩
  exact Set.mem_iInter.mp hcl ⟨QuantumSet.absMatrixPolar hilbertPairing (ohUnitBall e),
    fun m ↦ by
      rw [show QuantumSet.absMatrixPolar hilbertPairing (ohUnitBall e) =
        QuantumSet.absMatrixPolar hilbertPairing.flip.flip (ohUnitBall e) by
          rw [LinearMap.flip_flip]]
      exact isClosed_absMatrixPolar_weakBilin hilbertPairing.flip (ohUnitBall e) m,
    QuantumSet.isAbsMatrixConvex_absMatrixPolar _ _,
    ohUnitBall_def e ▸ QuantumSet.subset_absMatrixBipolar hilbertPairing.flip (conjOhStateSet e)⟩

end LemmaLBP1

/-! ### 3. Order Matrix Norm `‖·‖_e` and Lemma `\label{lBP2}` (Lines 2207–2256) -/

section LemmaLBP2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The order matrix norm `‖ζ‖_e = sup ‖⟪ζ, \overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}}⟫‖`
on `M_{p,q}(H)` (lines 2210–2212, 2248–2255). -/
def ohOrderMatrixNorm [Star H] (e : H) {p q : ℕ} (ζ : Matrix (Fin p) (Fin q) H) : ℝ :=
  sSup {r : ℝ | ∃ (m : ℕ), ∃ w ∈ conjOhStateSet e m,
    r = Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w)}

theorem ohOrderMatrixNorm_def [Star H] (e : H) {p q : ℕ} (ζ : Matrix (Fin p) (Fin q) H) :
    ohOrderMatrixNorm e ζ = sSup {r : ℝ | ∃ (m : ℕ), ∃ w ∈ conjOhStateSet e m,
      r = Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w)} := rfl

@[simp] theorem ohOrderMatrixNorm_nonneg [Star H] (e : H) {p q : ℕ} (ζ : Matrix (Fin p) (Fin q) H) :
    0 ≤ ohOrderMatrixNorm e ζ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Matrix.l2OpNorm_nonneg _

@[simp] theorem ohOrderMatrixNorm_zero [Star H] (e : H) (p q : ℕ) :
    ohOrderMatrixNorm e (0 : Matrix (Fin p) (Fin q) H) = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ by
    rw [show matrixPairingProd hilbertPairing (0 : Matrix (Fin p) (Fin q) H) _ = 0 by
      ext ⟨i, s⟩ ⟨j, t⟩; simp]; simp) le_rfl) (ohOrderMatrixNorm_nonneg e _)

section OrderNormProps

variable [Star H]

private lemma l2OpNorm_matrixPairingProd_le_two_mul_ohMatrixNorm {e : H} (he_norm : ‖e‖ = 1)
    {p q m : ℕ} (ζ : Matrix (Fin p) (Fin q) H) {w : Matrix (Fin m) (Fin m) (ConjHilbert H)}
    (hw : w ∈ conjOhStateSet e m) :
    Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w) ≤ 2 * ohMatrixNorm ζ := by
  obtain ⟨η, hη, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw; rw [mem_ohHermPerpBall_iff] at hη
  rw [show η.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e) =
      (η + Matrix.diagonal (fun _ : Fin m ↦ e)).map toConj by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  have h1 := pisier_matrix_schwarz ζ (η + Matrix.diagonal (fun _ : Fin m ↦ e))
  have h2 := (ohMatrixNorm_add_le η (Matrix.diagonal (fun _ : Fin m ↦ e))).trans
    (add_le_add hη.1 (diag_unit_ohMatrixNorm_le_one he_norm m))
  nlinarith [ohMatrixNorm_nonneg ζ]

private lemma bddAbove_ohOrderMatrixNorm_set {e : H} (he_norm : ‖e‖ = 1) {p q : ℕ}
    (ζ : Matrix (Fin p) (Fin q) H) :
    BddAbove {r : ℝ | ∃ (m : ℕ), ∃ w ∈ conjOhStateSet e m,
      r = Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w)} :=
  ⟨2 * ohMatrixNorm ζ, fun _ ⟨_, _, hw, hr⟩ ↦
    hr ▸ l2OpNorm_matrixPairingProd_le_two_mul_ohMatrixNorm he_norm ζ hw⟩

private lemma ohOrderMatrixNorm_le_two_mul_ohMatrixNorm {e : H} (he_norm : ‖e‖ = 1) {p q : ℕ}
    (ζ : Matrix (Fin p) (Fin q) H) : ohOrderMatrixNorm e ζ ≤ 2 * ohMatrixNorm ζ :=
  Real.sSup_le (fun _ ⟨_, _, hw, hr⟩ ↦
    hr ▸ l2OpNorm_matrixPairingProd_le_two_mul_ohMatrixNorm he_norm ζ hw)
    (mul_nonneg zero_le_two (ohMatrixNorm_nonneg ζ))

theorem ohOrderMatrixNorm_add_le {e : H} (he_norm : ‖e‖ = 1) {p q : ℕ}
    (ζ₁ ζ₂ : Matrix (Fin p) (Fin q) H) :
    ohOrderMatrixNorm e (ζ₁ + ζ₂) ≤ ohOrderMatrixNorm e ζ₁ + ohOrderMatrixNorm e ζ₂ := by
  refine Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ ?_)
    (add_nonneg (ohOrderMatrixNorm_nonneg e ζ₁) (ohOrderMatrixNorm_nonneg e ζ₂))
  rw [show matrixPairingProd hilbertPairing (ζ₁ + ζ₂) w =
      matrixPairingProd hilbertPairing ζ₁ w + matrixPairingProd hilbertPairing ζ₂ w by
    ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply], Matrix.l2OpNorm_def, map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [← Matrix.l2OpNorm_def] <;>
    exact le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm _) ⟨m, w, hw, rfl⟩

theorem ohOrderMatrixNorm_smul {e : H} (he_norm : ‖e‖ = 1) (c : ℂ) {p q : ℕ}
    (ζ : Matrix (Fin p) (Fin q) H) :
    ohOrderMatrixNorm e (c • ζ) = ‖c‖ * ohOrderMatrixNorm e ζ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [ohOrderMatrixNorm_zero]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hsm : ∀ (m : ℕ) (w : Matrix (Fin m) (Fin m) (ConjHilbert H)),
        matrixPairingProd hilbertPairing (c • ζ) w = c • matrixPairingProd hilbertPairing ζ w :=
      fun m w ↦ by ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply]
    refine le_antisymm
      (Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ by
        rw [hsm, Matrix.l2OpNorm_smul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm ζ) ⟨m, w, hw, rfl⟩) hc_pos.le)
        (mul_nonneg hc_pos.le (ohOrderMatrixNorm_nonneg e ζ)))
      ((le_div_iff₀' hc_pos).mp <| Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ by
        rw [le_div_iff₀' hc_pos, ← Matrix.l2OpNorm_smul, ← hsm]
        exact le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm (c • ζ)) ⟨m, w, hw, rfl⟩)
        (div_nonneg (ohOrderMatrixNorm_nonneg e (c • ζ)) hc_pos.le))

/-- Ruan's axiom `(R₁)` for `ohOrderMatrixNorm`: bimodule submultiplicativity. -/
theorem ohOrderMatrixNorm_opBimodule_le {e : H} (he_norm : ‖e‖ = 1) {p' p q q' : ℕ}
    (α : Matrix (Fin p') (Fin p) ℂ) (ζ : Matrix (Fin p) (Fin q) H)
    (β : Matrix (Fin q) (Fin q') ℂ) :
    ohOrderMatrixNorm e (Matrix.opBimodule α ζ β) ≤
      Matrix.l2OpNorm α * ohOrderMatrixNorm e ζ * Matrix.l2OpNorm β := by
  refine Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ ?_)
    (mul_nonneg (mul_nonneg (Matrix.l2OpNorm_nonneg α) (ohOrderMatrixNorm_nonneg e ζ))
      (Matrix.l2OpNorm_nonneg β))
  rw [matrixPairingProd_opBimodule_left]
  exact (Matrix.l2OpNorm_mul_le _ _).trans <| mul_le_mul
    ((Matrix.l2OpNorm_mul_le _ _).trans
      (mul_le_mul (l2OpNorm_kronecker_one_le (k := m) α)
        (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm ζ) ⟨m, w, hw, rfl⟩)
        (Matrix.l2OpNorm_nonneg _) (Matrix.l2OpNorm_nonneg α)))
    (l2OpNorm_kronecker_one_le (k := m) β) (Matrix.l2OpNorm_nonneg _)
    (mul_nonneg (Matrix.l2OpNorm_nonneg α) (ohOrderMatrixNorm_nonneg e ζ))

/-- Ruan's axiom `(R₂)` for `ohOrderMatrixNorm`: block-diagonal identity. -/
theorem ohOrderMatrixNorm_finBlockDiag {e : H} (he_norm : ‖e‖ = 1) {p₁ q₁ p₂ q₂ : ℕ}
    (ζ₁ : Matrix (Fin p₁) (Fin q₁) H) (ζ₂ : Matrix (Fin p₂) (Fin q₂) H) :
    ohOrderMatrixNorm e (Matrix.finBlockDiag ζ₁ ζ₂) =
      max (ohOrderMatrixNorm e ζ₁) (ohOrderMatrixNorm e ζ₂) := by
  have hpair_bd : ∀ (m : ℕ) (w : Matrix (Fin m) (Fin m) (ConjHilbert H)),
      Matrix.l2OpNorm (matrixPairingProd hilbertPairing (Matrix.finBlockDiag ζ₁ ζ₂) w) =
      max (Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ₁ w))
          (Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ₂ w)) := fun m w ↦ by
    let mkE (a b : ℕ) : Fin (a + b) × Fin m ≃ Fin (a * m + b * m) :=
      ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin m))).trans
        (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin m))).trans
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    rw [show matrixPairingProd hilbertPairing (Matrix.finBlockDiag ζ₁ ζ₂) w =
        Matrix.reindex (mkE p₁ p₂).symm (mkE q₁ q₂).symm
          (Matrix.finBlockDiag (matrixPairing hilbertPairing ζ₁ w)
            (matrixPairing hilbertPairing ζ₂ w)) by
      ext ⟨i, s⟩ ⟨j, t⟩
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
        simp [mkE, matrixPairingProd_apply, Matrix.finBlockDiag_def, Equiv.sumProdDistrib],
      Matrix.l2OpNorm_reindex, Matrix.l2OpNorm_finBlockDiag,
      l2OpNorm_matrixPairing_eq, l2OpNorm_matrixPairing_eq]
  refine le_antisymm
    (Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ hpair_bd m w ▸ max_le
      (le_max_of_le_left (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm ζ₁) ⟨m, w, hw, rfl⟩))
      (le_max_of_le_right (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm ζ₂) ⟨m, w, hw, rfl⟩)))
      (le_max_of_le_left (ohOrderMatrixNorm_nonneg e ζ₁)))
    (max_le
      (Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ (le_max_left _ _).trans
        ((hpair_bd m w).symm.trans_le
          (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm _) ⟨m, w, hw, rfl⟩)))
        (ohOrderMatrixNorm_nonneg e _))
      (Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸ (le_max_right _ _).trans
        ((hpair_bd m w).symm.trans_le
          (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm _) ⟨m, w, hw, rfl⟩)))
        (ohOrderMatrixNorm_nonneg e _)))

/-- `\mathfrak{B}_e` is the closed unit ball of `‖·‖_e` (lines 2210–2212). -/
theorem mem_ohUnitBall_iff_ohOrderMatrixNorm {e : H} (he_norm : ‖e‖ = 1) {n : ℕ}
    (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ ohUnitBall e n ↔ ohOrderMatrixNorm e ζ ≤ 1 := by
  rw [mem_ohUnitBall_iff]
  refine ⟨fun h ↦ Real.sSup_le (fun _ ⟨m, w, hw, hr⟩ ↦ hr ▸
      (l2OpNorm_matrixPairingProd_flip_eq hilbertPairing w ζ ▸ h m w hw)) zero_le_one,
    fun h m w hw ↦ (l2OpNorm_matrixPairingProd_flip_eq hilbertPairing w ζ).trans_le <|
      (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm ζ) ⟨m, w, hw, rfl⟩).trans h⟩

end OrderNormProps

section NormEquivalence

variable [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

private lemma ohMatrixNorm_le_ten_of_ohOrderMatrixNorm_le_one {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {n : ℕ} {x : Matrix (Fin n) (Fin n) H} (hx : ohOrderMatrixNorm e x ≤ 1) :
    ohMatrixNorm x ≤ 10 := by
  have hherm_bound : ∀ z : Matrix (Fin n) (Fin n) H, zᴴ = z → ohMatrixNorm z ≤ 1 →
      Matrix.l2OpNorm (matrixPairingProd hilbertPairing x (z.map toConj)) ≤ 5 := by
    intro z hz_herm hz_norm
    let w₀ : Matrix (Fin n) (Fin n) H := z.map (projPerp e)
    let a : Matrix (Fin n) (Fin n) ℂ := coeffMatrix z e
    let u₀ : Matrix (Fin n) (Fin n) (ConjHilbert H) :=
      (0 : Matrix (Fin n) (Fin n) H).map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e)
    have ha_norm : Matrix.l2OpNorm a ≤ 1 := by
      let e₁ : Fin n ≃ Fin 1 × Fin n := ⟨fun i ↦ (0, i), fun p ↦ p.2, fun _ ↦ rfl,
        fun ⟨k, _⟩ ↦ by fin_cases k; rfl⟩
      rw [← Matrix.l2OpNorm_conjTranspose, ← Matrix.l2OpNorm_transpose,
        show aᴴᵀ = Matrix.reindex e₁.symm e₁.symm
          (matrixPairingProd hilbertPairing (Matrix.of fun (_ _ : Fin 1) ↦ e) (z.map toConj)) by
          ext i j; simp [a, e₁, coeffMatrix_apply, matrixPairingProd_apply, inner_conj_symm],
        Matrix.l2OpNorm_reindex]
      exact (pisier_matrix_schwarz _ z).trans <| by rw [ohMatrixNorm_one_one, he_norm]; linarith
    have ha1_norm : Matrix.l2OpNorm (a - 1) ≤ 2 :=
      (sub_eq_add_neg a 1 ▸ Matrix.l2OpNorm_add_le a (-1)).trans <| by
        rw [Matrix.l2OpNorm_neg]; linarith [Matrix.l2OpNorm_one_le (n := Fin n) (𝕜 := ℂ)]
    have hz_split : z.map toConj = (w₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e)) +
        Matrix.opBimodule ((a - 1)ᴴᵀ) u₀ (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have hbim : ∀ i j, Matrix.opBimodule (a - 1) (Matrix.diagonal fun _ : Fin n ↦ e) 1 i j =
          (a i j - if i = j then 1 else 0) • e := fun i j ↦ by
        simp only [Matrix.opBimodule_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
            by_cases hlj : l = j <;> simp [hk, hlj]) (by simp),
          Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
      have hu₀ : (Matrix.diagonal fun _ : Fin n ↦ e).map toConj = u₀ := by
        ext i j; by_cases hij : i = j <;> simp [u₀, hij]
      have h1ht : (1 : Matrix (Fin n) (Fin n) ℂ)ᴴᵀ = 1 := by
        ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply, Ne.symm]
      have hfaeb : (Matrix.opBimodule (a - 1) (Matrix.diagonal fun _ : Fin n ↦ e) 1).map toConj =
          Matrix.opBimodule ((a - 1)ᴴᵀ) u₀ (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [faeb (a - 1) (Matrix.diagonal fun _ : Fin n ↦ e) 1, hu₀, h1ht]
      rw [← hfaeb]
      ext i j; simp only [Matrix.add_apply, Matrix.map_apply, ofConj_add, ofConj_toConj, hbim,
        w₀, a, projPerp_apply, coeffMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, sub_smul]
    have hterm₁ : Matrix.l2OpNorm (matrixPairingProd hilbertPairing x
        (w₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e))) ≤ 1 :=
      (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm x) ⟨n, _, (mem_conjOhStateSet_iff _).mpr
        ⟨w₀, (mem_ohHermPerpBall_iff w₀).mpr ⟨(ohMatrixNorm_projPerp_le he_norm z).trans hz_norm,
          by rw [conjTranspose_map_projPerp he_star, hz_herm],
          coeffMatrix_map_projPerp_self he_norm z⟩, rfl⟩, rfl⟩).trans hx
    have hterm₂ : Matrix.l2OpNorm (matrixPairingProd hilbertPairing x
        (Matrix.opBimodule ((a - 1)ᴴᵀ) u₀ (1 : Matrix (Fin n) (Fin n) ℂ))) ≤ 2 := by
      rw [matrixPairingProd_opBimodule_right]
      have hmid : Matrix.l2OpNorm (matrixPairingProd hilbertPairing x u₀) ≤ 1 :=
        (le_csSup (bddAbove_ohOrderMatrixNorm_set he_norm x) ⟨n, u₀,
          (mem_conjOhStateSet_iff _).mpr ⟨0, zero_mem_ohHermPerpBall e n, rfl⟩, rfl⟩).trans hx
      have hleft : Matrix.l2OpNorm
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (a - 1)ᴴᵀ) ≤ 2 :=
        (l2OpNorm_one_kronecker_le _).trans <| by
          rwa [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_conjTranspose]
      exact (Matrix.l2OpNorm_mul_le _ _).trans <| (mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans
        (mul_le_mul hleft hmid (Matrix.l2OpNorm_nonneg _) zero_le_two))
        ((l2OpNorm_one_kronecker_le _).trans Matrix.l2OpNorm_one_le)
        (Matrix.l2OpNorm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hz_split, show ∀ w₁ w₂ : Matrix (Fin n) (Fin n) (ConjHilbert H),
        matrixPairingProd hilbertPairing x (w₁ + w₂) =
          matrixPairingProd hilbertPairing x w₁ + matrixPairingProd hilbertPairing x w₂ from
      fun w₁ w₂ ↦ by ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply, inner_add_left]]
    exact (Matrix.l2OpNorm_add_le _ _).trans (by linarith)
  rw [ohMatrixNorm_eq_sSup_matrixPairingProd x]
  refine csSup_le ⟨_, (0 : Matrix (Fin n) (Fin n) H).map toConj, ⟨0, by simp, rfl⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩; rw [mem_ohBall_iff] at hη
  let η₁ : Matrix (Fin n) (Fin n) H := ((2 : ℝ)⁻¹ : ℂ) • (η + ηᴴ)
  let η₂ : Matrix (Fin n) (Fin n) H := ((2 : ℝ)⁻¹ : ℂ) • ((-Complex.I) • (η - ηᴴ))
  have hη₁_norm : ohMatrixNorm η₁ ≤ 1 := by
    have hadd : ohMatrixNorm (η + ηᴴ) ≤ 2 :=
      (ohMatrixNorm_add_le η ηᴴ).trans (by rw [ohMatrixNorm_star]; linarith)
    rw [ohMatrixNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg zero_le_two]; linarith
  have hη₂_norm : ohMatrixNorm η₂ ≤ 1 := by
    have h2 : ohMatrixNorm (η - ηᴴ) ≤ 2 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ ηᴴ]
      exact (ohMatrixNorm_add_le _ _).trans <| by
        rw [ohMatrixNorm_smul, norm_neg, norm_one, one_mul, ohMatrixNorm_star]; linarith
    rw [ohMatrixNorm_smul, ohMatrixNorm_smul, norm_inv, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg zero_le_two, one_mul]; linarith
  have hη_eq : η.map toConj = η₁.map toConj + (-Complex.I) • (η₂.map toConj) := by
    ext i j; simp only [η₁, η₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, ofConj_add, ofConj_smul, ofConj_toConj,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    rw [smul_smul, smul_smul, show Complex.I * ((2 : ℝ)⁻¹ : ℂ) * (-Complex.I) = ((2 : ℝ)⁻¹ : ℂ) by
      rw [mul_comm, ← mul_assoc, neg_mul, Complex.I_mul_I]; norm_num, ← smul_add,
      show (η i j + star (η j i)) + (η i j - star (η j i)) = (2 : ℂ) • η i j by
        rw [two_smul]; abel, smul_smul]; norm_num
  rw [show matrixPairingProd hilbertPairing x (η.map toConj) =
      matrixPairingProd hilbertPairing x (η₁.map toConj) +
      (-Complex.I) • matrixPairingProd hilbertPairing x (η₂.map toConj) by
    rw [hη_eq]; ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply, inner_add_left, inner_smul_left]]
  refine (Matrix.l2OpNorm_add_le _ _).trans ?_
  rw [Matrix.l2OpNorm_smul, norm_neg, Complex.norm_I, one_mul]
  linarith [hherm_bound η₁ (by simp [η₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      add_comm]) hη₁_norm,
    hherm_bound η₂ (by ext i j; simp [η₂, Matrix.conjTranspose_apply, sub_eq_add_neg, add_comm])
      hη₂_norm]

/-- **Lemma `\label{lBP2}` (ball inclusions, lines 2208–2246)**:
`10⁻¹ \mathfrak{B}_e ⊆q \mathfrak{B} ⊆q 2 \mathfrak{B}_e`. -/
theorem lBP2_ball_inclusions {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    (10 : ℝ)⁻¹ •q ohUnitBall e ⊆q (ohBall (H := H)) ∧
      (ohBall (H := H)) ⊆q (2 : ℝ) •q ohUnitBall e :=
  ⟨fun _ _ ⟨x, hx, h⟩ ↦ h ▸ by
    rw [mem_ohUnitBall_iff_ohOrderMatrixNorm he_norm] at hx
    rw [mem_ohBall_iff, ← Complex.coe_smul, ohMatrixNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith [ohMatrixNorm_le_ten_of_ohOrderMatrixNorm_le_one he_star he_norm hx],
   fun _ ζ hζ ↦ ⟨((2 : ℝ)⁻¹ : ℂ) • ζ, by
      rw [mem_ohBall_iff] at hζ
      rw [mem_ohUnitBall_iff_ohOrderMatrixNorm he_norm, ohOrderMatrixNorm_smul he_norm, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg zero_le_two]
      linarith [ohOrderMatrixNorm_le_two_mul_ohMatrixNorm he_norm ζ],
    by rw [← Complex.coe_smul, smul_smul]; push_cast; norm_num⟩⟩

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] in
private lemma padToSquare_props {p q : ℕ} (ζ : Matrix (Fin p) (Fin q) H) :
    let n := max p q
    let α : Matrix (Fin n) (Fin p) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let β : Matrix (Fin q) (Fin n) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    Matrix.l2OpNorm α ≤ 1 ∧ Matrix.l2OpNorm β ≤ 1 ∧
      Matrix.opBimodule αᴴ (Matrix.opBimodule α ζ β) βᴴ = ζ := by
  intro n α β
  have hiso : ∀ {a b : ℕ} (h : a ≤ b),
      (Matrix.of fun (i : Fin b) (j : Fin a) ↦ if i.1 = j.1 then (1 : ℂ) else 0)ᴴ *
        (Matrix.of fun (i : Fin b) (j : Fin a) ↦ if i.1 = j.1 then (1 : ℂ) else 0) = 1 := by
    intro a b h; ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj; rw [Finset.sum_eq_single ⟨j₁.1, Nat.lt_of_lt_of_le j₁.2 h⟩
        (fun i _ hne ↦ by simp [show i.1 ≠ j₁.1 from fun h ↦ hne (Fin.ext h)]) (by simp)]; simp
    · simp only [hj, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : i.1 = j₁.1 <;> simp [h1, show j₁.1 ≠ j₂.1 from fun h ↦ hj (Fin.ext h)]
  refine ⟨Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (hiso (le_max_left p q)),
    by rw [← Matrix.l2OpNorm_conjTranspose, show βᴴ = Matrix.of fun (i : Fin n) (j : Fin q) ↦
          if i.1 = j.1 then (1 : ℂ) else 0 by ext i j; simp [β, eq_comm]]
       exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (hiso (le_max_right p q)), ?_⟩
  ext i j; simp only [α, β, Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_left p q)⟩
      (fun k _ hk ↦ by simp [show k.1 ≠ i.1 from fun h ↦ hk (Fin.ext h)]) (by simp),
    Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.2 (le_max_right p q)⟩
      (fun l _ hl ↦ by simp [show j.1 ≠ l.1 from fun h ↦ hl (Fin.ext h.symm)]) (by simp),
    Finset.sum_eq_single i (fun k _ hk ↦ by simp [show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])
      (by simp),
    Finset.sum_eq_single j (fun l _ hl ↦ by simp [show l.1 ≠ j.1 from fun h ↦ hl (Fin.ext h)])
      (by simp)]; simp

/-- **Lemma `\label{lBP2}` (norm equivalence, lines 2248–2255)**:
`2⁻¹ ‖ζ‖_e ≤ ‖ζ‖_o ≤ 10 ‖ζ‖_e` for all `ζ ∈ M_{p,q}(H)`. -/
theorem lBP2 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) {p q : ℕ}
    (ζ : Matrix (Fin p) (Fin q) H) :
    2⁻¹ * ohOrderMatrixNorm e ζ ≤ ohMatrixNorm ζ ∧
      ohMatrixNorm ζ ≤ 10 * ohOrderMatrixNorm e ζ := by
  refine ⟨by linarith [ohOrderMatrixNorm_le_two_mul_ohMatrixNorm he_norm ζ], ?_⟩
  let n := max p q
  let α : Matrix (Fin n) (Fin p) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let β : Matrix (Fin q) (Fin n) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let ζ' : Matrix (Fin n) (Fin n) H := Matrix.opBimodule α ζ β
  obtain ⟨hα, hβ, hback⟩ := padToSquare_props ζ
  have hnorm_le : ohMatrixNorm ζ ≤ ohMatrixNorm ζ' := by
    rw [← hback]
    have hαH : Matrix.l2OpNorm αᴴ ≤ 1 := by rwa [Matrix.l2OpNorm_conjTranspose]
    have hβH : Matrix.l2OpNorm βᴴ ≤ 1 := by rwa [Matrix.l2OpNorm_conjTranspose]
    refine (ohMatrixNorm_opBimodule_le αᴴ ζ' βᴴ).trans ?_
    calc Matrix.l2OpNorm αᴴ * ohMatrixNorm ζ' * Matrix.l2OpNorm βᴴ
        ≤ (1 * ohMatrixNorm ζ') * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hαH (ohMatrixNorm_nonneg ζ')) hβH
            (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one (ohMatrixNorm_nonneg ζ'))
      _ = ohMatrixNorm ζ' := by ring
  have hord_le : ohOrderMatrixNorm e ζ' ≤ ohOrderMatrixNorm e ζ := by
    refine (ohOrderMatrixNorm_opBimodule_le he_norm α ζ β).trans ?_
    calc Matrix.l2OpNorm α * ohOrderMatrixNorm e ζ * Matrix.l2OpNorm β
        ≤ (1 * ohOrderMatrixNorm e ζ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hα (ohOrderMatrixNorm_nonneg e ζ)) hβ
            (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one (ohOrderMatrixNorm_nonneg e ζ))
      _ = ohOrderMatrixNorm e ζ := by ring
  have hscale : ∀ r : ℝ, 0 < r → ohOrderMatrixNorm e ζ' ≤ r → ohMatrixNorm ζ' ≤ 10 * r := by
    intro r hr hle
    have h10 := ohMatrixNorm_le_ten_of_ohOrderMatrixNorm_le_one he_star he_norm
      (x := ((r⁻¹ : ℝ) : ℂ) • ζ') (by
        rw [ohOrderMatrixNorm_smul he_norm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]; exact hle)
    rw [ohMatrixNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr] at h10; linarith
  suffices hsq : ohMatrixNorm ζ' ≤ 10 * ohOrderMatrixNorm e ζ' by linarith
  by_cases h0 : ohOrderMatrixNorm e ζ' ≤ 0
  · rw [le_antisymm h0 (ohOrderMatrixNorm_nonneg e ζ'), mul_zero]
    exact le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [hscale (ε / 10) (by positivity) (by linarith)]
  · exact hscale _ (lt_of_not_ge h0) le_rfl

end NormEquivalence

end LemmaLBP2

end

end Papers.arxiv_1811_01170

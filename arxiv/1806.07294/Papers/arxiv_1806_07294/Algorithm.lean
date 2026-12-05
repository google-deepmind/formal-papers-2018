module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v1),
   https://arxiv.org/abs/1806.07294v1 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.Defs

/-!
# VR-TOS Algorithms, Uniform `q`-Memorization Laws, and Lyapunov Functionals

Variance-reduced three-operator splitting iterations (`memAvg`, `memUpdate`, `vrtosGradEst`,
`vrtosSparseStep`, `vrtosStep`, `vrtosSparseIter`, `dualIterate`, `ergodicAvg`), exact finite
uniform `q`-memorization probability laws (`UniformQMemLaw`, `stepExpect`, `pathProb`, `pathExpect`,
`sagaMemLaw`, `svrgMemLaw`), and Lyapunov functionals (`memLyapunovStep`, `memLyapunov`,
`lyapunovH`, `lyapunovVal`) for Pedregosa–Fatras–Casotto VR-TOS.

## Main declarations

* `memAvg`, `memAvg_def`, `memUpdate`, `memUpdate_def`, `memUpdate_apply_mem`,
  `memUpdate_apply_notMem`, `memUpdate_empty`, `memUpdate_univ`, `ergodicAvg`, `ergodicAvg_def`,
  `splittingLagrangian_ergodicAvg_le`, `neg_splittingLagrangian_ergodicAvg_le`, `dualIterate`,
  `dualIterate_def`.
* `vrtosGradEst`, `vrtosGradEst_def`, `blockProj_vrtosGradEst_eq`, `avg_vrtosGradEst_eq`,
  `vrtosGradEst_univ`, `vrtosSparseStep`, `vrtosSparseStep_def`, `vrtosStep`, `vrtosStep_def`,
  `vrtosStep_eq`, `vrtosSparseStep_univ_eq_vrtosStep`, `vrtosSparseIter`, `vrtosSparseIter_def`,
  `vrtosSparseIter_zero`, `vrtosSparseIter_succ`.
* `UniformQMemLaw`, `UniformQMemLaw.n_pos`, `stepExpect`, `stepExpect_def`, `stepExpect_add`,
  `stepExpect_mono`, `stepExpect_fst_eq_avg`, `stepExpect_ite_mem_eq`, `pathProb`, `pathProb_def`,
  `pathProb_nonneg`, `sum_pathProb_eq_one`, `pathProb_snoc`, `pathExpect`, `pathExpect_def`,
  `pathExpect_zero`, `pathExpect_succ`, `pathExpect_mono`, `sagaMemLaw`, `sagaMemLaw_prob`,
  `svrgMemLaw`, `svrgMemLaw_prob`.
* `memLyapunovStep`, `memLyapunovStep_def`, `memLyapunovStep_nonneg`, `memLyapunov`,
  `memLyapunov_def`, `memLyapunov_zero`, `memLyapunov_succ`, `memLyapunov_nonneg`, `lyapunovH`,
  `lyapunovH_def`, `lyapunovH_nonneg`, `stepExpect_lyapunovH_memLyapunovStep`, `lyapunovVal`,
  `lyapunovVal_def`, `lyapunovVal_nonneg`.

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v1`):
Definition 1 / Eq. (1), Algorithm 1, and Algorithm 2 (`memAvg`,
`memUpdate`, `vrtosGradEst`, `vrtosSparseStep`, `vrtosStep`, `vrtosSparseIter`, `dualIterate`,
`ergodicAvg`, `UniformQMemLaw`, `stepExpect`, `pathProb`, `pathExpect`, `sagaMemLaw`,
`svrgMemLaw`), and Appendix C definitions of `H_t` and `V_t` (`memLyapunovStep`,
`memLyapunov`, `lyapunovH`, `lyapunovVal`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Memory Tables, Dual Iterates, and Ergodic Jensen Bounds -/

section VRTOSPure
variable {ι : Type*}

/-- Average of the gradient memory table `α : Fin n → EuclideanSpace ℝ ι`. -/
def memAvg {n : ℕ} (α : Fin n → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, α j
/-- Defining formula for `memAvg`. -/
theorem memAvg_def {n : ℕ} (α : Fin n → EuclideanSpace ℝ ι) :
    memAvg α = (n : ℝ)⁻¹ • ∑ j : Fin n, α j := rfl
/-- Memory-table update `α_{j, t+1} = dψ j z` if `j ∈ J`, else `α j`. -/
def memUpdate {n : ℕ} (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι) (J : Finset (Fin n)) (α : Fin n → EuclideanSpace ℝ ι)
    (j : Fin n) : EuclideanSpace ℝ ι := if j ∈ J then dψ j z else α j
/-- Defining formula for `memUpdate`. -/
theorem memUpdate_def {n : ℕ} (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι) (J : Finset (Fin n)) (α : Fin n → EuclideanSpace ℝ ι) (j : Fin n) :
    memUpdate dψ z J α j = if j ∈ J then dψ j z else α j := rfl
/-- Updating a memory entry in `J` sets it to `dψ j z`. -/
@[simp, grind =] theorem memUpdate_apply_mem {n : ℕ}
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    {J : Finset (Fin n)} (α : Fin n → EuclideanSpace ℝ ι) {j : Fin n} (hj : j ∈ J) :
    memUpdate dψ z J α j = dψ j z := by simp [memUpdate_def, hj]
/-- Updating a memory table leaves entries outside `J` unchanged. -/
@[simp, grind =] theorem memUpdate_apply_notMem {n : ℕ}
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    {J : Finset (Fin n)} (α : Fin n → EuclideanSpace ℝ ι) {j : Fin n} (hj : j ∉ J) :
    memUpdate dψ z J α j = α j := by simp [memUpdate_def, hj]
/-- Updating `∅` leaves the memory table unchanged. -/
@[simp, grind =] theorem memUpdate_empty {n : ℕ}
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) : memUpdate dψ z ∅ α = α := by ext j; simp
/-- Updating `Finset.univ` refreshes every entry to `dψ · z`. -/
@[simp, grind =] theorem memUpdate_univ {n : ℕ}
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) : memUpdate dψ z Finset.univ α = fun j ↦ dψ j z := by
  ext j; simp
/-- Ergodic (Cesàro) average `(t + 1)⁻¹ • ∑ k ∈ Finset.range (t + 1), seq k`. -/
def ergodicAvg (seq : ℕ → EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  ((t + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (t + 1), seq k
/-- Defining formula for `ergodicAvg`. -/
theorem ergodicAvg_def (seq : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ergodicAvg seq t = ((t + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (t + 1), seq k := rfl

end VRTOSPure

section VRTOSDualAndJensen
variable {ι : Type*} [Fintype ι]

private lemma ergodicAvg_weights_sum_one (t : ℕ) :
    ∑ _k ∈ Finset.range (t + 1), ((t : ℝ) + 1)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)
/-- Jensen's inequality in the primal variable for `splittingLagrangian` at `ergodicAvg`. -/
theorem splittingLagrangian_ergodicAvg_le {f : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι → EReal} (hf : ConvexOn ℝ univ f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (xSeq : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (hx : ∀ k ∈ Finset.range (t + 1), g (xSeq k) ≠ ⊤) (u : EuclideanSpace ℝ ι) :
    splittingLagrangian f g h (ergodicAvg xSeq t) u ≤
      ((t + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (t + 1), splittingLagrangian f g h (xSeq k) u := by
  have hj := (convexOn_splittingLagrangian_left (h := h) hf hg hg_conv u).map_sum_le
    (fun _ _ ↦ by positivity) (ergodicAvg_weights_sum_one t) hx
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.smul_sum] at hj
  simpa [ergodicAvg_def] using hj
/-- Jensen's inequality in the dual variable for `-splittingLagrangian` at `ergodicAvg`. -/
theorem neg_splittingLagrangian_ergodicAvg_le (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EReal) {h : EuclideanSpace ℝ ι → EReal} (hh : TauCeti.IsProper h)
    (x : EuclideanSpace ℝ ι) (uSeq : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (hu : ∀ k ∈ Finset.range (t + 1),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h (uSeq k) ≠ ⊤) :
    -splittingLagrangian f g h x (ergodicAvg uSeq t) ≤
      ((t + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (t + 1), -splittingLagrangian f g h x (uSeq k) := by
  have hj := (convexOn_neg_splittingLagrangian_right f g hh x).map_sum_le
    (fun _ _ ↦ by positivity) (ergodicAvg_weights_sum_one t) hu
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.smul_sum] at hj
  simpa [ergodicAvg_def] using hj
/-- Dual iterate `u_t = γ⁻¹ • D⁻¹ (y_t - z_t)` associated with `(y_t, z_t)`. -/
def dualIterate [DecidableEq ι] (D : Matrix ι ι ℝ) (γ : ℝ) (y z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := γ⁻¹ • D⁻¹.toEuclideanLin (y - z)
/-- Defining formula for `dualIterate`. -/
theorem dualIterate_def [DecidableEq ι] (D : Matrix ι ι ℝ) (γ : ℝ) (y z : EuclideanSpace ℝ ι) :
    dualIterate D γ y z = γ⁻¹ • D⁻¹.toEuclideanLin (y - z) := rfl

end VRTOSDualAndJensen

/-! ### VR-TOS Gradient Estimator, Single-Step Updates, and Path Recursion -/

section VRTOSSteps
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Sparse VR-TOS gradient estimator `v = dψ i z - α i + (P_i * D)(memAvg α + dω z)`. -/
def vrtosGradEst {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) (i : Fin n) : EuclideanSpace ℝ ι :=
  dψ i z - α i + (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin
    (memAvg α + dω z)
/-- Defining formula for `vrtosGradEst`. -/
theorem vrtosGradEst_def {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) (i : Fin n) : vrtosGradEst blockOf T dψ dω z α i =
      dψ i z - α i + (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin
        (memAvg α + dω z) := rfl
/-- When `α i` and `dψ i z` are supported on `T i`, `vrtosGradEst` is supported on `T i`. -/
theorem blockProj_vrtosGradEst_eq {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) (i : Fin n)
    (hα : (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    (hdψ : (blockProj blockOf (T i)).toEuclideanLin (dψ i z) = dψ i z) :
    (blockProj blockOf (T i)).toEuclideanLin (vrtosGradEst blockOf T dψ dω z α i) =
      vrtosGradEst blockOf T dψ dω z α i := by
  rw [vrtosGradEst_def, map_add, map_sub, hdψ, hα, ← Matrix.mul_toEuclideanLin_apply,
    ← Matrix.mul_assoc, blockProj_mul_self]
/-- Unconditional unbiasedness: under block coverage, the average of `vrtosGradEst` equals
`smoothGrad dψ dω z`. -/
theorem avg_vrtosGradEst_eq {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, vrtosGradEst blockOf T dψ dω z α i = smoothGrad dψ dω z := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin.toLinearMap
  have hsumP : ∑ i : Fin n, (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin
      (memAvg α + dω z) = L ((∑ i : Fin n, blockProj blockOf (T i)) *
        reweightMatrix blockOf T) (memAvg α + dω z) := by
    change ∑ i : Fin n, L (blockProj blockOf (T i) * reweightMatrix blockOf T) (memAvg α + dω z) =
      _
    rw [← LinearMap.sum_apply, ← map_sum L, ← Finset.sum_mul]
  have hmul : ((n : ℝ)⁻¹ • ∑ i : Fin n, blockProj blockOf (T i)) * reweightMatrix blockOf T =
      1 := by
    rw [avg_blockProj_eq_reweightMatrix_inv blockOf hcov, Matrix.nonsing_inv_mul _
      (posDef_reweightMatrix blockOf hcov).det_pos.ne'.isUnit]
  simp only [vrtosGradEst_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub,
    hsumP]
  have hterm : (n : ℝ)⁻¹ • (L ((∑ i : Fin n, blockProj blockOf (T i)) *
      reweightMatrix blockOf T) (memAvg α + dω z)) = memAvg α + dω z := by
    rw [← LinearMap.smul_apply, ← map_smul L, ← smul_mul_assoc, hmul]
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hterm]
  change TauCeti.finiteSumGrad dψ z - memAvg α + (memAvg α + dω z) = smoothGrad dψ dω z
  rw [smoothGrad_def]; abel
/-- On the full cover `fun _ ↦ Finset.univ` (`0 < n`), `vrtosGradEst` simplifies to
`dψ i z - α i + (memAvg α + dω z)`. -/
@[simp, grind =] theorem vrtosGradEst_univ {n : ℕ} [Fintype β] (hn : 0 < n) (blockOf : ι → β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι) (i : Fin n) :
    vrtosGradEst blockOf (fun _ ↦ Finset.univ) dψ dω z α i =
      dψ i z - α i + (memAvg α + dω z) := by
  simp [vrtosGradEst_def, hn, Matrix.toEuclideanLin, Matrix.toLpLin_one]

section StepDefs
variable {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
  (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal) (γ : ℝ)

/-- Single step of Sparse VR-TOS updating `(y, α)` on random draw `(i, J)`. -/
def vrtosSparseStep (state : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (draw : Fin n × Finset (Fin n)) : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) :=
  let y := state.1; let α := state.2; let D := reweightMatrix blockOf T
  let z := scaledProx D⁻¹ γ h y; let v := vrtosGradEst blockOf T dψ dω z α draw.1
  let x := scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • v)
  (y + (blockProj blockOf (T draw.1)).toEuclideanLin (x - z), memUpdate dψ z draw.2 α)
/-- Defining formula for `vrtosSparseStep`. -/
theorem vrtosSparseStep_def (state : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (draw : Fin n × Finset (Fin n)) :
    vrtosSparseStep blockOf T dψ dω g h γ state draw =
      let y := state.1; let α := state.2; let D := reweightMatrix blockOf T
      let z := scaledProx D⁻¹ γ h y; let v := vrtosGradEst blockOf T dψ dω z α draw.1
      let x := scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • v)
      (y + (blockProj blockOf (T draw.1)).toEuclideanLin (x - z), memUpdate dψ z draw.2 α) := rfl
/-- Single step of Dense VR-TOS, specializing `vrtosSparseStep` to `blockOf = id` and
`T = fun _ ↦ Finset.univ`. -/
def vrtosStep (state : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (draw : Fin n × Finset (Fin n)) : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) :=
  vrtosSparseStep id (fun _ ↦ Finset.univ) dψ dω g h γ state draw
/-- Defining formula for `vrtosStep`. -/
theorem vrtosStep_def (state : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (draw : Fin n × Finset (Fin n)) :
    vrtosStep dψ dω g h γ state draw =
      vrtosSparseStep id (fun _ ↦ Finset.univ) dψ dω g h γ state draw := rfl
/-- Explicit dense VR-TOS step formula without block projections or reweighting matrices. -/
theorem vrtosStep_eq (state : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (draw : Fin n × Finset (Fin n)) :
    vrtosStep dψ dω g h γ state draw =
      let y := state.1; let α := state.2; let z := scaledProx 1 γ h y
      let v := dψ draw.1 z - α draw.1 + (memAvg α + dω z)
      let x := scaledProx 1 γ g ((2 : ℝ) • z - y - γ • v)
      (y + (x - z), memUpdate dψ z draw.2 α) := by
  have hn : 0 < n := Fin.pos draw.1
  simp [vrtosStep_def, vrtosSparseStep_def, hn, Matrix.toEuclideanLin, Matrix.toLpLin_one]
/-- Any `blockOf` with full cover `fun _ ↦ Finset.univ` produces the same step as `vrtosStep`. -/
theorem vrtosSparseStep_univ_eq_vrtosStep [Fintype β]
    (state : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (draw : Fin n × Finset (Fin n)) :
    vrtosSparseStep blockOf (fun _ ↦ Finset.univ) dψ dω g h γ state draw =
      vrtosStep dψ dω g h γ state draw := by
  have hn : 0 < n := Fin.pos draw.1; rw [vrtosStep_eq, vrtosSparseStep_def]
  simp [hn, Matrix.toEuclideanLin, Matrix.toLpLin_one]

variable (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))

/-- Trajectory of Sparse VR-TOS states `(y_t, α_t)` driven by a tape `ωPath`. -/
def vrtosSparseIter : (t : ℕ) → (Fin t → Fin n × Finset (Fin n)) →
    EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)
  | 0, _ => init
  | t + 1, ωPath => vrtosSparseStep blockOf T dψ dω g h γ
      (vrtosSparseIter t (fun k ↦ ωPath k.castSucc)) (ωPath (Fin.last t))
/-- Defining formula for `vrtosSparseIter`. -/
theorem vrtosSparseIter_def (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) :
    vrtosSparseIter blockOf T dψ dω g h γ init t ωPath = match t, ωPath with
      | 0, _ => init
      | m + 1, ωP => vrtosSparseStep blockOf T dψ dω g h γ
          (vrtosSparseIter blockOf T dψ dω g h γ init m (fun k ↦ ωP k.castSucc))
          (ωP (Fin.last m)) := by cases t <;> rfl
/-- Initial state of `vrtosSparseIter` at `t = 0`. -/
@[simp, grind =] theorem vrtosSparseIter_zero (ωPath : Fin 0 → Fin n × Finset (Fin n)) :
    vrtosSparseIter blockOf T dψ dω g h γ init 0 ωPath = init := rfl
/-- Recursive step equation of `vrtosSparseIter` at `t + 1`. -/
@[simp, grind =] theorem vrtosSparseIter_succ (t : ℕ)
    (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
    vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath =
      vrtosSparseStep blockOf T dψ dω g h γ
        (vrtosSparseIter blockOf T dψ dω g h γ init t (fun k ↦ ωPath k.castSucc))
        (ωPath (Fin.last t)) := rfl

end StepDefs
end VRTOSSteps

/-! ### Uniform `q`-Memorization Laws and Expectations -/

section MemLaws

/-- Finite joint probability distribution for a uniform `q`-memorization update `(i, J)`. -/
@[ext] structure UniformQMemLaw (n : ℕ) (q : ℝ) where
  /-- Joint probability mass function on `Fin n × Finset (Fin n)`. -/
  prob : Fin n × Finset (Fin n) → ℝ
  /-- Nonnegativity of point masses. -/
  prob_nonneg : ∀ s, 0 ≤ prob s
  /-- Total probability mass equals `1`. -/
  sum_prob_eq_one : ∑ s : Fin n × Finset (Fin n), prob s = 1
  /-- Uniform marginal over sampled component index `i : Fin n`. -/
  sum_prob_snd_eq_inv : ∀ i : Fin n, (∑ J : Finset (Fin n), prob (i, J)) = (n : ℝ)⁻¹
  /-- Uniform `q / n` marginal probability of updating each memory slot `j : Fin n`. -/
  sum_prob_mem_eq_div : ∀ j : Fin n,
    (∑ s ∈ Finset.univ.filter (fun s : Fin n × Finset (Fin n) ↦ j ∈ s.2), prob s) = q / (n : ℝ)

/-- Every `UniformQMemLaw n q` forces `0 < n`. -/
theorem UniformQMemLaw.n_pos {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) : 0 < n := by
  by_contra hn; have hn0 : n = 0 := Nat.le_zero.1 (not_lt.1 hn); subst hn0
  have hsum := law.sum_prob_eq_one; simp at hsum

/-- One-step expectation with respect to weights `p : Fin n × Finset (Fin n) → ℝ`. -/
def stepExpect {n : ℕ} (p φ : Fin n × Finset (Fin n) → ℝ) : ℝ :=
  ∑ s : Fin n × Finset (Fin n), p s * φ s
/-- Defining formula for `stepExpect`. -/
theorem stepExpect_def {n : ℕ} (p φ : Fin n × Finset (Fin n) → ℝ) :
    stepExpect p φ = ∑ s : Fin n × Finset (Fin n), p s * φ s := rfl
/-- Additivity of `stepExpect`. -/
theorem stepExpect_add {n : ℕ} (p φ₁ φ₂ : Fin n × Finset (Fin n) → ℝ) :
    stepExpect p (fun s ↦ φ₁ s + φ₂ s) = stepExpect p φ₁ + stepExpect p φ₂ := by
  simp only [stepExpect_def, mul_add, Finset.sum_add_distrib]
/-- Monotonicity of `stepExpect` under nonnegative weights. -/
theorem stepExpect_mono {n : ℕ} {p : Fin n × Finset (Fin n) → ℝ} (hp : ∀ s, 0 ≤ p s)
    {φ₁ φ₂ : Fin n × Finset (Fin n) → ℝ} (hle : ∀ s, φ₁ s ≤ φ₂ s) :
    stepExpect p φ₁ ≤ stepExpect p φ₂ :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hle s) (hp s)
/-- Expectation under `law` of a function of `s.1` equals the uniform average over `Fin n`. -/
theorem stepExpect_fst_eq_avg {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (φ : Fin n → ℝ) :
    stepExpect law.prob (fun s ↦ φ s.1) = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i := by
  rw [stepExpect_def, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, law.sum_prob_snd_eq_inv, ← Finset.mul_sum]
/-- Expectation under `law` of `if j ∈ s.2 then a else b` equals `(q / n) * a + (1 - q / n) * b`.
-/
theorem stepExpect_ite_mem_eq {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (j : Fin n) (a b : ℝ) :
    stepExpect law.prob (fun s ↦ if j ∈ s.2 then a else b) =
      (q / (n : ℝ)) * a + (1 - q / (n : ℝ)) * b := by
  rw [stepExpect_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Fin n × Finset (Fin n) ↦ j ∈ s.2)]
  have h1 : ∑ s ∈ Finset.univ.filter (fun s : Fin n × Finset (Fin n) ↦ j ∈ s.2),
      law.prob s * (if j ∈ s.2 then a else b) = (q / (n : ℝ)) * a := by
    rw [← law.sum_prob_mem_eq_div j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.1 hs).2]
  have h2 : ∑ s ∈ Finset.univ.filter (fun s : Fin n × Finset (Fin n) ↦ j ∉ s.2),
      law.prob s * (if j ∈ s.2 then a else b) = (1 - q / (n : ℝ)) * b := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun s : Fin n × Finset (Fin n) ↦ j ∈ s.2) law.prob
    rw [law.sum_prob_mem_eq_div j, law.sum_prob_eq_one] at htot
    rw [show (1 - q / (n : ℝ)) = ∑ s ∈ Finset.univ.filter (fun s : Fin n × Finset (Fin n) ↦
      j ∉ s.2), law.prob s by linarith, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.1 hs).2]
  rw [h1, h2]

/-- Product path weight `∏ k : Fin t, p (ω k)` on random tapes. -/
def pathProb {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (t : ℕ)
    (ωPath : Fin t → Fin n × Finset (Fin n)) : ℝ := ∏ k : Fin t, p (ωPath k)
/-- Defining formula for `pathProb`. -/
theorem pathProb_def {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (t : ℕ)
    (ωPath : Fin t → Fin n × Finset (Fin n)) :
    pathProb p t ωPath = ∏ k : Fin t, p (ωPath k) := rfl
/-- Nonnegativity of `pathProb` when step weights are nonnegative. -/
theorem pathProb_nonneg {n : ℕ} {p : Fin n × Finset (Fin n) → ℝ} (hp : ∀ s, 0 ≤ p s)
    (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) : 0 ≤ pathProb p t ωPath :=
  Finset.prod_nonneg fun k _ ↦ hp (ωPath k)
/-- Product path weights sum to `1` whenever step weights sum to `1`. -/
theorem sum_pathProb_eq_one {n : ℕ} {p : Fin n × Finset (Fin n) → ℝ} (hsum : ∑ s, p s = 1)
    (t : ℕ) : ∑ ωPath : Fin t → Fin n × Finset (Fin n), pathProb p t ωPath = 1 := by
  simp only [pathProb_def, ← Fintype.prod_sum (fun (_ : Fin t) s ↦ p s), hsum,
    Finset.prod_const_one]
/-- Path weight of `Fin.snoc ωPath s` factors as `pathProb p t ωPath * p s`. -/
theorem pathProb_snoc {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (t : ℕ)
    (ωPath : Fin t → Fin n × Finset (Fin n)) (s : Fin n × Finset (Fin n)) :
    pathProb p (t + 1) (Fin.snoc ωPath s) = pathProb p t ωPath * p s := by
  rw [pathProb_def, Fin.prod_univ_castSucc]; simp [pathProb_def]
/-- Full `t`-step expectation `∑ ωPath, pathProb p t ωPath * φ ωPath`. -/
def pathExpect {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (t : ℕ)
    (φ : (Fin t → Fin n × Finset (Fin n)) → ℝ) : ℝ :=
  ∑ ωPath : Fin t → Fin n × Finset (Fin n), pathProb p t ωPath * φ ωPath
/-- Defining formula for `pathExpect`. -/
theorem pathExpect_def {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (t : ℕ)
    (φ : (Fin t → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect p t φ =
      ∑ ωPath : Fin t → Fin n × Finset (Fin n), pathProb p t ωPath * φ ωPath := rfl
/-- At `t = 0`, `pathExpect` evaluates `φ` at `Fin.elim0`. -/
@[simp, grind =] theorem pathExpect_zero {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ)
    (φ : (Fin 0 → Fin n × Finset (Fin n)) → ℝ) : pathExpect p 0 φ = φ Fin.elim0 := by
  rw [pathExpect_def]
  have huniq : ∀ ωPath : Fin 0 → Fin n × Finset (Fin n), ωPath = Fin.elim0 :=
    fun ωPath ↦ Subsingleton.elim ωPath Fin.elim0
  simp [pathProb_def, Finset.sum_eq_single Fin.elim0, huniq]
/-- Discrete tower property for `(t + 1)`-step expectation. -/
theorem pathExpect_succ {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (t : ℕ)
    (φ : (Fin (t + 1) → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect p (t + 1) φ =
      pathExpect p t (fun ωPath ↦ stepExpect p (fun s ↦ φ (Fin.snoc ωPath s))) := by
  let e : (Fin t → Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n)) ≃
      (Fin (t + 1) → Fin n × Finset (Fin n)) :=
    { toFun := fun q ↦ Fin.snoc q.1 q.2
      invFun := fun ωPath ↦ (fun k ↦ ωPath k.castSucc, ωPath (Fin.last t))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
      right_inv := fun _ ↦ funext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k }
  rw [pathExpect_def, ← Fintype.sum_equiv e (fun q ↦ pathProb p (t + 1) (e q) * φ (e q))
    (fun ωPath ↦ pathProb p (t + 1) ωPath * φ ωPath) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, pathProb_snoc, mul_assoc, ← Finset.mul_sum, pathExpect_def,
    stepExpect_def]
/-- Monotonicity of `pathExpect` under nonnegative step weights. -/
theorem pathExpect_mono {n : ℕ} {p : Fin n × Finset (Fin n) → ℝ} (hp : ∀ s, 0 ≤ p s)
    (t : ℕ) {φ₁ φ₂ : (Fin t → Fin n × Finset (Fin n)) → ℝ}
    (hle : ∀ ωPath, φ₁ ωPath ≤ φ₂ ωPath) : pathExpect p t φ₁ ≤ pathExpect p t φ₂ :=
  Finset.sum_le_sum fun ωPath _ ↦ mul_le_mul_of_nonneg_left (hle ωPath) (pathProb_nonneg hp t ωPath)

/-- SAGA `1`-memorization law (`J = {i}` with uniform `i : Fin n`). -/
def sagaMemLaw {n : ℕ} (hn : 0 < n) : UniformQMemLaw n 1 where
  prob s := if s.2 = {s.1} then (n : ℝ)⁻¹ else 0
  prob_nonneg s := by split_ifs <;> positivity
  sum_prob_eq_one := by rw [Fintype.sum_prod_type]; simp [(Nat.cast_pos.2 hn).ne']
  sum_prob_snd_eq_inv i := by simp
  sum_prob_mem_eq_div j := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner (i : Fin n) : ∑ J : Finset (Fin n),
        (if j ∈ J then (if J = ({i} : Finset (Fin n)) then (n : ℝ)⁻¹ else 0) else 0) =
        if i = j then (n : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
      · by_cases hij : i = j <;> simp [hij, Ne.symm]
      · intro J _ hJ; simp [hJ]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp [hinner]
/-- Explicit point-mass formula for `sagaMemLaw`. -/
@[simp, grind =] theorem sagaMemLaw_prob {n : ℕ} (hn : 0 < n) (s : Fin n × Finset (Fin n)) :
    (sagaMemLaw hn).prob s = if s.2 = {s.1} then (n : ℝ)⁻¹ else 0 := rfl

private lemma sum_finset_univ_empty {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    ∑ J : Finset (Fin n), (if J = Finset.univ then a else if J = ∅ then b else 0) = a + b := by
  let U : Finset (Fin n) := Finset.univ
  have hne : U ≠ (∅ : Finset (Fin n)) :=
    Finset.nonempty_iff_ne_empty.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let E : Finset (Finset (Fin n)) := Finset.univ (α := Finset (Fin n))
  rw [← Finset.add_sum_erase E _ (Finset.mem_univ U),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ ∅⟩)]
  have hrest : ∑ J ∈ (E.erase U).erase ∅, (if J = U then a else if J = ∅ then b else 0) = 0 :=
    Finset.sum_eq_zero fun J hJ ↦ by
      have h1 : J ≠ ∅ := (Finset.mem_erase.1 hJ).1
      have h2 : J ≠ U := (Finset.mem_erase.1 (Finset.mem_erase.1 hJ).2).1; simp [h1, h2]
  have hp1 : (if U = U then a else if U = ∅ then b else 0) = a := ite_eq_left rfl
  have hp2 : (if (∅ : Finset (Fin n)) = U then a else if (∅ : Finset (Fin n)) = ∅ then b else 0) =
      b := by rw [ite_eq_right hne.symm, ite_eq_left rfl]
  exact (by rw [hp1, hp2, hrest, add_zero] :
    (if U = U then a else if U = ∅ then b else 0) +
      ((if (∅ : Finset (Fin n)) = U then a else if (∅ : Finset (Fin n)) = ∅ then b else 0) +
        ∑ J ∈ (E.erase U).erase ∅, (if J = U then a else if J = ∅ then b else 0)) = a + b)

/-- Randomized SVRG `q`-memorization law (`0 ≤ q ≤ n`). -/
def svrgMemLaw {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q) (hqn : q ≤ n) :
    UniformQMemLaw n q where
  prob s := if s.2 = Finset.univ then q / ((n : ℝ) ^ 2)
    else if s.2 = ∅ then (1 - q / (n : ℝ)) / (n : ℝ) else 0
  prob_nonneg s := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hqn_le : q / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hqn
    split_ifs <;> positivity [sub_nonneg.2 hqn_le]
  sum_prob_eq_one := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; rw [Fintype.sum_prod_type]
    have hrow (i : Fin n) : ∑ J : Finset (Fin n),
        (if J = Finset.univ then q / ((n : ℝ) ^ 2)
          else if J = ∅ then (1 - q / (n : ℝ)) / (n : ℝ) else 0) = (n : ℝ)⁻¹ := by
      rw [sum_finset_univ_empty hn]; field_simp [hn_pos.ne']; ring
    rw [Fintype.sum_congr _ _ hrow]; simp [hn_pos.ne']
  sum_prob_snd_eq_inv i := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    dsimp only; rw [sum_finset_univ_empty hn]; field_simp [hn_pos.ne']; ring
  sum_prob_mem_eq_div j := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hrow (i : Fin n) : ∑ J : Finset (Fin n),
        (if j ∈ J then (if J = Finset.univ then q / ((n : ℝ) ^ 2)
          else if J = ∅ then (1 - q / (n : ℝ)) / (n : ℝ) else 0) else 0) =
        q / ((n : ℝ) ^ 2) := by
      rw [Finset.sum_eq_single Finset.univ]
      · simp
      · intro J _ hJ; by_cases hj : j ∈ J
        · by_cases h0 : J = ∅
          · subst h0; simp at hj
          · simp [hj, hJ, h0]
        · simp [hj]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Fintype.sum_congr _ _ hrow]; simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
/-- Explicit point-mass formula for `svrgMemLaw`. -/
@[simp, grind =] theorem svrgMemLaw_prob {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q) (hqn : q ≤ n)
    (s : Fin n × Finset (Fin n)) :
    (svrgMemLaw hn hq0 hqn).prob s = if s.2 = Finset.univ then q / ((n : ℝ) ^ 2)
      else if s.2 = ∅ then (1 - q / (n : ℝ)) / (n : ℝ) else 0 := rfl

end MemLaws

/-! ### Lyapunov Functionals -/

section Lyapunov

/-- Single-step update of the memory Lyapunov weights `m_{j, t}`. -/
def memLyapunovStep {ι : Type*} [Fintype ι] {n : ℕ} (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (z xStar : EuclideanSpace ℝ ι) (J : Finset (Fin n))
    (m : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ J then bregmanDivergence (smoothComp ψ ω j) z xStar else m j
/-- Defining formula for `memLyapunovStep`. -/
theorem memLyapunovStep_def {ι : Type*} [Fintype ι] {n : ℕ} (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (z xStar : EuclideanSpace ℝ ι) (J : Finset (Fin n))
    (m : Fin n → ℝ) (j : Fin n) :
    memLyapunovStep ψ ω z xStar J m j =
      if j ∈ J then bregmanDivergence (smoothComp ψ ω j) z xStar else m j := rfl
/-- Nonnegativity of `memLyapunovStep` for convex differentiable `smoothComp ψ ω j`. -/
theorem memLyapunovStep_nonneg {ι : Type*} [Fintype ι] {n : ℕ}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    (hconv : ∀ j, ConvexOn ℝ univ (smoothComp ψ ω j))
    (hdiff : ∀ j, Differentiable ℝ (smoothComp ψ ω j))
    (z xStar : EuclideanSpace ℝ ι) (J : Finset (Fin n)) {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j)
    (j : Fin n) : 0 ≤ memLyapunovStep ψ ω z xStar J m j := by
  rw [memLyapunovStep_def]; split_ifs
  · exact (convexOn_univ_iff_bregmanDivergence_nonneg (hdiff j)).1 (hconv j) z xStar
  · exact hm j

section MemLyapunovPath
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] {n : ℕ}
  (blockOf : ι → β) (T : Fin n → Finset β) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
  (ω : EuclideanSpace ℝ ι → ℝ) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
  (γ Lf : ℝ) (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
  (xStar : EuclideanSpace ℝ ι)

/-- Trajectory of memory Lyapunov weights `m_{j, t}`. -/
def memLyapunov : (t : ℕ) → (Fin t → Fin n × Finset (Fin n)) → (Fin n → ℝ)
  | 0, _ => fun j ↦ (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
  | t + 1, ωPath =>
    let prevPath : Fin t → Fin n × Finset (Fin n) := fun k ↦ ωPath k.castSucc
    let z := scaledProx (reweightMatrix blockOf T)⁻¹ γ h
      (vrtosSparseIter blockOf T dψ dω g h γ init t prevPath).1
    memLyapunovStep ψ ω z xStar (ωPath (Fin.last t)).2 (memLyapunov t prevPath)
/-- Defining formula for `memLyapunov`. -/
theorem memLyapunov_def (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) :
    memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar t ωPath = match t, ωPath with
      | 0, _ => fun j ↦ (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
      | m + 1, ωP =>
        let prevPath : Fin m → Fin n × Finset (Fin n) := fun k ↦ ωP k.castSucc
        memLyapunovStep ψ ω (scaledProx (reweightMatrix blockOf T)⁻¹ γ h
          (vrtosSparseIter blockOf T dψ dω g h γ init m prevPath).1) xStar (ωP (Fin.last m)).2
          (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar m prevPath) := by cases t <;> rfl
/-- Initial value of `memLyapunov` at `t = 0`. -/
@[simp, grind =] theorem memLyapunov_zero (ωPath : Fin 0 → Fin n × Finset (Fin n)) :
    memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar 0 ωPath =
      fun j ↦ (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2 := rfl
/-- Recursive step equation of `memLyapunov` at `t + 1`. -/
@[simp, grind =] theorem memLyapunov_succ (t : ℕ)
    (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
    memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar (t + 1) ωPath =
      let prevPath : Fin t → Fin n × Finset (Fin n) := fun k ↦ ωPath k.castSucc
      memLyapunovStep ψ ω (scaledProx (reweightMatrix blockOf T)⁻¹ γ h
        (vrtosSparseIter blockOf T dψ dω g h γ init t prevPath).1) xStar (ωPath (Fin.last t)).2
        (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar t prevPath) := rfl
/-- Nonnegativity of `memLyapunov` for `0 ≤ Lf` and convex differentiable `smoothComp ψ ω j`. -/
theorem memLyapunov_nonneg {Lf : ℝ} (hLf : 0 ≤ Lf)
    (hconv : ∀ j, ConvexOn ℝ univ (smoothComp ψ ω j))
    (hdiff : ∀ j, Differentiable ℝ (smoothComp ψ ω j)) :
    ∀ (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) (j : Fin n),
      0 ≤ memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar t ωPath j := by
  intro t; induction t with
  | zero => intro ωPath j; rw [memLyapunov_zero]; positivity
  | succ t ih =>
    intro ωPath j; rw [memLyapunov_succ]
    exact memLyapunovStep_nonneg hconv hdiff _ xStar _ (ih _) j

end MemLyapunovPath

/-- Average memory Lyapunov term `H_t = n⁻¹ ∑ j, m_j`. -/
def lyapunovH {n : ℕ} (m : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, m j
/-- Defining formula for `lyapunovH`. -/
theorem lyapunovH_def {n : ℕ} (m : Fin n → ℝ) : lyapunovH m = (n : ℝ)⁻¹ * ∑ j : Fin n, m j := rfl
/-- Nonnegativity of `lyapunovH` when all entries of `m` are nonnegative. -/
theorem lyapunovH_nonneg {n : ℕ} {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) : 0 ≤ lyapunovH m :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun j _ ↦ hm j)
/-- Expected one-step evolution of `lyapunovH` under a uniform `q`-memorization law. -/
theorem stepExpect_lyapunovH_memLyapunovStep {ι : Type*} [Fintype ι] {n : ℕ} {q : ℝ}
    (law : UniformQMemLaw n q) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (z xStar : EuclideanSpace ℝ ι) (m : Fin n → ℝ) :
    stepExpect law.prob (fun s ↦ lyapunovH (memLyapunovStep ψ ω z xStar s.2 m)) =
      (q / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, bregmanDivergence (smoothComp ψ ω j) z xStar) +
        (1 - q / (n : ℝ)) * lyapunovH m := by
  simp only [lyapunovH_def, stepExpect_def, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (j : Fin n) :
      ∑ s : Fin n × Finset (Fin n),
          law.prob s * ((n : ℝ)⁻¹ * memLyapunovStep ψ ω z xStar s.2 m j) =
        (n : ℝ)⁻¹ * ((q / (n : ℝ)) * bregmanDivergence (smoothComp ψ ω j) z xStar +
          (1 - q / (n : ℝ)) * m j) := by
    have hmul : ∀ s, law.prob s * ((n : ℝ)⁻¹ * memLyapunovStep ψ ω z xStar s.2 m j) =
        (n : ℝ)⁻¹ * (law.prob s * memLyapunovStep ψ ω z xStar s.2 m j) := fun s ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]
    exact congrArg ((n : ℝ)⁻¹ * ·)
      (stepExpect_ite_mem_eq law j (bregmanDivergence (smoothComp ψ ω j) z xStar) (m j))
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- VR-TOS Lyapunov function `V_t = c * ‖y - yStar‖ ^ 2 + H_t`. -/
def lyapunovVal {ι : Type*} [Fintype ι] {n : ℕ} (c : ℝ) (y yStar : EuclideanSpace ℝ ι)
    (m : Fin n → ℝ) : ℝ := c * ‖y - yStar‖ ^ 2 + lyapunovH m
/-- Defining formula for `lyapunovVal`. -/
theorem lyapunovVal_def {ι : Type*} [Fintype ι] {n : ℕ} (c : ℝ) (y yStar : EuclideanSpace ℝ ι)
    (m : Fin n → ℝ) : lyapunovVal c y yStar m = c * ‖y - yStar‖ ^ 2 + lyapunovH m := rfl
/-- Nonnegativity of `lyapunovVal` when `0 ≤ c` and all entries of `m` are nonnegative. -/
theorem lyapunovVal_nonneg {ι : Type*} [Fintype ι] {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (y yStar : EuclideanSpace ℝ ι) {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) :
    0 ≤ lyapunovVal c y yStar m :=
  add_nonneg (mul_nonneg hc (sq_nonneg _)) (lyapunovH_nonneg hm)

end Lyapunov

end Papers.arxiv_1806_07294

end

end

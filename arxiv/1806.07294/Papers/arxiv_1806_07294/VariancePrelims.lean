module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v2),
   https://arxiv.org/abs/1806.07294v2 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.AppendixLemmas
public import Papers.arxiv_1806_07294.FixedPoint

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variance Preliminaries and Strong-Convexity Bounds for VR-TOS

Formalizes Appendix C.1 (Lemmas 8–10) and Lemma 13 of Pedregosa–Fatras–Casotto
(`arXiv:1806.07294v2`).
Main declarations: `blockProj_vrtosSparseIter_mem_eq`, `norm_vrtosSparseIter_mem_sub_sq_le`,
`avg_auxSmoothCompGrad_eq_smoothGrad`, `avg_bregmanDivergence_smoothComp_eq`,
`auxSmoothComp_bregman_bound`, `strongly_convex_bound`, `inner_smoothGrad_sub_ge_auxSmoothCompGrad`,
`stepExpect_norm_vrtosGradEst_sub_le`, `stepExpect_lyapunovH_memLyapunovStep_bregman`,
`stepExpect_norm_vrtosGradEst_sparse_sub_proj_le`,
`stepExpect_norm_vrtosGradEst_dense_sub_smoothGrad_le`,
`exists_counterexample_variance_bound_unrestricted_mem`.

## Formalization notes

* **Support restriction on initial memory (Lemma 9, `index.tex:1393–1418`,
  and `index.tex:354, 1325, 2182`)**: Proof line 1418 invokes Lemma 3 with `Q_i = P_i` and
  `A = D` on `α_{i,t} - ∇ψ_i(x⋆)`, which requires `P_i α_{i,t} = α_{i,t}`. Without this support
  invariant, off-support entries of `α_j` enter `memAvg α` and are scaled by `P_i D`, breaking
  Lemma 9 (even for `P_i v_t`) as shown by `exists_counterexample_variance_bound_unrestricted_mem`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Path Invariants along `vrtosSparseIter` and `memLyapunov` -/

section PathInvariants

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Along every tape `ωPath`, memory entries `(vrtosSparseIter ... t ωPath).2 j` stay
supported in `T j` under `IsBlockSupportCover blockOf dψ T` and `hinit`. -/
theorem blockProj_vrtosSparseIter_mem_eq {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal) (γ : ℝ)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (hcov : IsBlockSupportCover blockOf dψ T)
    (hinit : ∀ j : Fin n, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) :
    ∀ (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) (j : Fin n),
      (blockProj blockOf (T j)).toEuclideanLin
          ((vrtosSparseIter blockOf T dψ dω g h γ init t ωPath).2 j) =
        (vrtosSparseIter blockOf T dψ dω g h γ init t ωPath).2 j := by
  intro t; induction t with
  | zero => intro ωPath j; rw [vrtosSparseIter_zero]; exact hinit j
  | succ t ih =>
    intro ωPath j; rw [vrtosSparseIter_succ, vrtosSparseStep_def]; dsimp only; rw [memUpdate_def]
    split_ifs <;> [exact hcov.1 j _; exact ih (fun k ↦ ωPath k.castSucc) j]

/-- Along every tape `ωPath`, memory error is bounded by `2 * Lf * memLyapunov ... t ωPath j`
for `0 < Lf`, `Lψ ≤ Lf`, convex `Lψ`-smooth `ψ j`, and convex differentiable `ω`. -/
theorem norm_vrtosSparseIter_mem_sub_sq_le {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    {γ Lψ Lf : ℝ} (hLf : 0 < Lf) (hLψ : Lψ ≤ Lf)
    (hψ_conv : ∀ j : Fin n, ConvexOn ℝ Set.univ (ψ j))
    (hψ_smooth : ∀ j : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ j) (dψ j))
    (hω_conv : ConvexOn ℝ Set.univ ω) (hω_diff : Differentiable ℝ ω)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) (xStar : EuclideanSpace ℝ ι) :
    ∀ (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) (j : Fin n),
      ‖(vrtosSparseIter blockOf T dψ dω g h γ init t ωPath).2 j - dψ j xStar‖ ^ 2 ≤
        2 * Lf * memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar t ωPath j := by
  intro t; induction t with
  | zero =>
    intro ωPath j; rw [vrtosSparseIter_zero, memLyapunov_zero, ← mul_assoc,
      mul_one_div_cancel (by positivity : (2 * Lf) ≠ 0), one_mul]
  | succ t ih =>
    intro ωPath j; rw [vrtosSparseIter_succ, vrtosSparseStep_def, memLyapunov_succ]
    dsimp only; rw [memUpdate_def, memLyapunovStep_def]
    split_ifs with hj
    · set z := scaledProx (reweightMatrix blockOf T)⁻¹ γ h
        (vrtosSparseIter blockOf T dψ dω g h γ init t (fun k ↦ ωPath k.castSucc)).1
      have hψ_diff : Differentiable ℝ (ψ j) :=
        fun x ↦ ((hψ_smooth j).hasFDerivAt x).differentiableAt
      have hψ_nn := (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).1 (hψ_conv j) z xStar
      have hω_nn := (convexOn_univ_iff_bregmanDivergence_nonneg hω_diff).1 hω_conv z xStar
      have hadd : bregmanDivergence (smoothComp ψ ω j) z xStar =
          bregmanDivergence (ψ j) z xStar + bregmanDivergence ω z xStar :=
        (show smoothComp ψ ω j = fun x ↦ ψ j x + ω x from funext (smoothComp_def ψ ω j)) ▸
          bregmanDivergence_add (hψ_diff xStar) (hω_diff xStar) z
      exact (norm_grad_sub_sq_le_two_mul_bregmanDivergence (hψ_conv j) (hψ_smooth j) z xStar).trans
        ((mul_le_mul_of_nonneg_right (by linarith : 2 * Lψ ≤ 2 * Lf) hψ_nn).trans
          (mul_le_mul_of_nonneg_left (hadd ▸ le_add_of_nonneg_right hω_nn) (by positivity)))
    · exact ih (fun k ↦ ωPath k.castSucc) j

end PathInvariants

/-! ### Strong-Convexity and Smoothness Interpolation (Lemma 8) -/

section StronglyConvexBound

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

private lemma avg_blockProj_mul_reweight_eq [DecidableEq β] {n : ℕ} (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, blockProj blockOf (T i)) * reweightMatrix blockOf T = 1 := by
  rw [avg_blockProj_eq_reweightMatrix_inv blockOf hcov]
  exact Matrix.nonsing_inv_mul _ (posDef_reweightMatrix blockOf hcov).det_pos.ne'.isUnit

private lemma avg_blockProj_mul_reweight_apply [DecidableEq β] {n : ℕ} (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) (v : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ • ∑ i : Fin n,
        (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin v = v := by
  simpa only [smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearEquiv.coe_coe,
    LinearMap.id_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin v)
    (avg_blockProj_mul_reweight_eq blockOf hcov)

/-- Under block coverage, the uniform average of `auxSmoothCompGrad` equals `smoothGrad`. -/
theorem avg_auxSmoothCompGrad_eq_smoothGrad [DecidableEq β] {n : ℕ} (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, auxSmoothCompGrad blockOf T dψ dω i x = smoothGrad dψ dω x := by
  simp only [auxSmoothCompGrad_def, Finset.sum_add_distrib, smul_add,
    avg_blockProj_mul_reweight_apply blockOf hcov, smoothGrad_def, TauCeti.finiteSumGrad_def]

omit [DecidableEq ι] in
/-- For `0 < n`, the uniform average of `bregmanDivergence (smoothComp ψ ω j) z xStar` equals
`bregmanDivergence (smoothObj ψ ω) z xStar`. -/
theorem avg_bregmanDivergence_smoothComp_eq {n : ℕ} (hn : 0 < n)
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    (z xStar : EuclideanSpace ℝ ι)
    (hψ_diff : ∀ j : Fin n, DifferentiableAt ℝ (ψ j) xStar)
    (hω_diff : DifferentiableAt ℝ ω xStar) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, bregmanDivergence (smoothComp ψ ω j) z xStar =
      bregmanDivergence (smoothObj ψ ω) z xStar := by
  have hcomp_deriv (j : Fin n) : HasFDerivAt (smoothComp ψ ω j)
      (fderiv ℝ (ψ j) xStar + fderiv ℝ ω xStar) xStar :=
    (show smoothComp ψ ω j = fun w ↦ ψ j w + ω w from funext (smoothComp_def ψ ω j)) ▸
      (hψ_diff j).hasFDerivAt.add hω_diff.hasFDerivAt
  have havg_deriv : HasFDerivAt (smoothObj ψ ω)
      ((n : ℝ)⁻¹ • ∑ j : Fin n, (fderiv ℝ (ψ j) xStar + fderiv ℝ ω xStar)) xStar :=
    (show (fun w ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, smoothComp ψ ω j w) = smoothObj ψ ω from
      funext (avg_smoothComp_eq_smoothObj ψ ω hn)) ▸
        (HasFDerivAt.fun_sum fun j _ ↦ hcomp_deriv j).const_mul (n : ℝ)⁻¹
  rw [havg_deriv.bregmanDivergence_eq z, ← avg_smoothComp_eq_smoothObj ψ ω hn z,
    ← avg_smoothComp_eq_smoothObj ψ ω hn xStar]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  simp_rw [fun j ↦ (hcomp_deriv j).bregmanDivergence_eq z, Finset.sum_sub_distrib]; ring

private lemma inner_blockProj_right_eq_of_fix [DecidableEq β] {blockOf : ι → β} {S : Finset β}
    {u v : EuclideanSpace ℝ ι} (hu : (blockProj blockOf S).toEuclideanLin u = u) :
    ⟪u, (blockProj blockOf S).toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf S).eq, hu]

private lemma psi_proj_eq [DecidableEq β] {n : ℕ} {blockOf : ι → β} {T : Fin n → Finset β}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T)
    (hψ_diff : ∀ i x, HasFDerivAt (ψ i) (innerSL ℝ (dψ i x)) x)
    (i : Fin n) (x : EuclideanSpace ℝ ι) :
    ψ i ((blockProj blockOf (T i)).toEuclideanLin x) = ψ i x := by
  let px := (blockProj blockOf (T i)).toEuclideanLin x
  have hPr : (blockProj blockOf (T i)).toEuclideanLin (x - px) = 0 := by
    simp only [px, map_sub, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self, sub_self]
  have hcomp (t : ℝ) :=
    (hψ_diff i _).comp_hasDerivAt t (((hasDerivAt_id t).smul_const (x - px)).const_add px)
  simpa [px] using is_const_of_deriv_eq_zero (fun t ↦ (hcomp t).differentiableAt) (fun t ↦ by
    rw [(hcomp t).deriv, one_smul, innerSL_apply_apply,
      ← inner_blockProj_right_eq_of_fix (hcov.1 i _), hPr, inner_zero_right]) 0 1

omit [Fintype ι] in
private lemma sum_blockProj_singleton_subset [DecidableEq β] (blockOf : ι → β) (S : Finset β) :
    blockProj blockOf S = ∑ b ∈ S, blockProj blockOf {b} := by
  ext c₁ c₂; simp only [Matrix.sum_apply, blockProj_apply, Finset.mem_singleton]
  by_cases h1 : c₁ = c₂
  · subst h1; by_cases h2 : blockOf c₁ ∈ S
    · simp only [↓reduceIte, h2]; exact (Finset.sum_eq_single (blockOf c₁)
        (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ (h h2).elim)).trans (by simp) |>.symm
    · simp only [↓reduceIte, h2]
      exact (Finset.sum_eq_zero fun b hb ↦ by simp [show blockOf c₁ ≠ b from (h2 <| · ▸ hb)]).symm
  · simp [h1]

private lemma mul_reweightMatrix_toEuclideanLin_eq_sum [DecidableEq β] {n : ℕ} (blockOf : ι → β)
    (T : Fin n → Finset β) (i : Fin n) (v : EuclideanSpace ℝ ι) :
    (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin v =
      ∑ b ∈ T i, blockInvFreq T b • (blockProj blockOf {b}).toEuclideanLin v := by
  apply PiLp.ext; intro c
  rw [Matrix.mul_toEuclideanLin_apply, blockProj_toEuclideanLin_apply, reweightMatrix_def,
    show ∀ (d : ι → ℝ) (w : EuclideanSpace ℝ ι), (Matrix.diagonal d).toEuclideanLin w c =
      d c * w c by intro d w; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal], WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, blockProj_toEuclideanLin_apply,
    Finset.mem_singleton]
  by_cases hc : blockOf c ∈ T i
  · rw [ite_eq_left hc, Finset.sum_eq_single (blockOf c) (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ (h hc).elim)]; simp
  · rw [ite_eq_right hc]
    exact (Finset.sum_eq_zero fun b hb ↦ by simp [show blockOf c ≠ b from (hc <| · ▸ hb)]).symm

section BlockBounds

variable [Fintype β] [DecidableEq β]

private lemma convexOn_blockSeparable_component {blockOf : ι → β}
    {ω : EuclideanSpace ℝ ι → ℝ} (hω_conv : ConvexOn ℝ Set.univ ω)
    {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x)
    (hsum : ∀ x, ω x = ∑ b : β, ωB b x) (b : β) : ConvexOn ℝ Set.univ (ωB b) := by
  have hval (x : EuclideanSpace ℝ ι) :
      ωB b x = ω ((blockProj blockOf {b}).toEuclideanLin x) - ω 0 + ωB b 0 := by
    have hzero (b' : β) (hb' : b' ∈ Finset.univ.erase b) :
        ωB b' ((blockProj blockOf {b}).toEuclideanLin x) = ωB b' 0 := by
      rw [← hblk b' _, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_eq_inter,
        Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton.2 (Finset.mem_erase.1 hb').1),
        blockProj_empty, map_zero, LinearMap.zero_apply]
    have h1 := hsum ((blockProj blockOf {b}).toEuclideanLin x)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), hblk b,
      Finset.sum_congr rfl hzero] at h1
    have h0 := hsum 0; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)] at h0
    linarith
  exact (show ωB b = fun x ↦ ω ((blockProj blockOf {b}).toEuclideanLin x) + (-ω 0 + ωB b 0) by
    ext x; linarith [hval x]) ▸ ConvexOn.add_const
    ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ by
      simpa only [map_add, map_smul, smul_eq_mul] using
        hω_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb' hab⟩ (-ω 0 + ωB b 0)

private lemma convexOn_auxSmoothComp {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) {ψ : Fin n → EuclideanSpace ℝ ι → ℝ}
    {ω : EuclideanSpace ℝ ι → ℝ} (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i))
    (hω_conv : ConvexOn ℝ Set.univ ω) {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x)
    (hsum : ∀ x, ω x = ∑ b : β, ωB b x) (i : Fin n) :
    ConvexOn ℝ Set.univ (auxSmoothComp T ψ ωB i) := by
  rw [show auxSmoothComp T ψ ωB i = fun x ↦ ψ i x + ∑ b ∈ T i, blockInvFreq T b * ωB b x from
    funext (auxSmoothComp_def T ψ ωB i)]
  refine (hψ_conv i).add ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hc := (convexOn_blockSeparable_component hω_conv hblk hsum b).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb' hab
  simp only [smul_eq_mul] at hc
  linarith [mul_le_mul_of_nonneg_left hc (blockInvFreq_pos hcov b).le]

/-- Convex (`μ = 0`) smoothness Bregman bound for `auxSmoothCompGrad`
(Lemma 8 at `μ = 0`). -/
theorem auxSmoothComp_bregman_bound {n : ℕ} (hn : 0 < n) (blockOf : ι → β) {T : Fin n → Finset β}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    {Lψ Lω : ℝ} (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i))
    (hω_conv : ConvexOn ℝ Set.univ ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) (x y : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖auxSmoothCompGrad blockOf T dψ dω i x - auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2 ≤
      2 * (Lψ + maxReweight T * Lω) * bregmanDivergence (smoothObj ψ ω) x y := by
  obtain ⟨ωB, hblk, hsum⟩ := hω_sep.2
  have hobj : TauCeti.finiteSumObj (auxSmoothComp T ψ ωB) = smoothObj ψ ω := by
    ext z; rw [TauCeti.finiteSumObj_def]; exact avg_auxSmoothComp_eq_smoothObj hn hcov.2 ψ hsum z
  simpa only [hobj] using avg_norm_grad_sub_sq_le_two_mul_bregmanDivergence hn
    (convexOn_auxSmoothComp blockOf hcov.2 hψ_conv hω_conv hblk hsum)
    (fun i ↦ hasLipschitzGrad_auxSmoothComp blockOf hcov.2 i (hψ_smooth i) hω_smooth hblk hsum)
    x y

private lemma bregman_strong_smooth_shifted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {φ : E → ℝ} {g : E → E}
    (hμL : μ ≤ L) (hφ_sc : StrongConvexOn Set.univ μ φ)
    (hφ_lip : TauCeti.HasLipschitzGrad L φ g) (x y : E) :
    ‖g x - g y‖ ^ 2 + μ * L * ‖x - y‖ ^ 2 ≤
      2 * (L - μ) * bregmanDivergence φ x y + 2 * μ * ⟪g x - g y, x - y⟫_ℝ := by
  let φt : E → ℝ := fun z ↦ φ z - μ / 2 * ‖z‖ ^ 2; let gt : E → E := fun z ↦ g z - μ • z
  have hφt_conv : ConvexOn ℝ Set.univ φt := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hφ_sc
  have hφt_deriv (z : E) : HasFDerivAt φt (innerSL ℝ (gt z)) z :=
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hφ_lip.hasFDerivAt z)
  have hφt_ub (u v : E) : φt v ≤ φt u + ⟪gt u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    have hfu := hφ_lip.apply_le_add_inner_add_div_norm_sq u v
    dsimp only [φt, gt]
    rw [inner_sub_left, real_inner_smul_left, show ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ +
      ‖v - u‖ ^ 2 by simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)]; linarith
  have hgt_bound : ‖gt x - gt y‖ ^ 2 ≤ 2 * (L - μ) * bregmanDivergence φt x y := by
    rcases hμL.eq_or_lt with rfl | hlt
    · have hlin (v : E) : φt v = φt 0 + ⟪gt 0, v⟫_ℝ := by
        have hup := hφt_ub 0 v; have hlo := hφt_conv.add_inner_le_of_hasFDerivAt (hφt_deriv 0) v
        simp only [sub_zero, sub_self, zero_div, zero_mul, add_zero] at hup hlo; linarith
      have hderiv0 (z : E) : HasFDerivAt φt (innerSL ℝ (gt 0)) z := by
        rw [show φt = fun v : E ↦ φt 0 + ⟪gt 0, v⟫_ℝ from funext hlin]
        exact (innerSL ℝ (gt 0)).hasFDerivAt.const_add (φt 0)
      have hconst (z : E) : gt z = gt 0 := by
        have h0 := ContinuousLinearMap.ext_iff.1 ((hφt_deriv z).unique (hderiv0 z)) (gt z - gt 0)
        simp only [innerSL_apply_apply] at h0
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, h0, sub_self])))
      simp [hconst x, hconst y]
    · have hmul := mul_le_mul_of_nonneg_left (TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman
        (sub_pos.2 hlt) hφt_conv hφt_deriv hφt_ub y x) (by linarith : 0 ≤ 2 * (L - μ))
      rw [← mul_assoc, mul_one_div_cancel (by linarith : 2 * (L - μ) ≠ 0), one_mul] at hmul
      rwa [(hφt_deriv y).bregmanDivergence_eq x, innerSL_apply_apply]
  have hbreg_eq : bregmanDivergence φt x y = bregmanDivergence φ x y - μ / 2 * ‖x - y‖ ^ 2 := by
    rw [(hφt_deriv y).bregmanDivergence_eq x, (hφ_lip.hasFDerivAt y).bregmanDivergence_eq x]
    simp only [φt, gt, innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
    rw [show ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 by
      simpa only [add_sub_cancel] using norm_add_sq_real y (x - y)]; ring
  have hgt_eq : ‖gt x - gt y‖ ^ 2 =
      ‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫_ℝ + μ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [show gt x - gt y = (g x - g y) - μ • (x - y) by dsimp only [gt]; rw [smul_sub]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
  rw [hbreg_eq, hgt_eq] at hgt_bound; linarith

private lemma blockProj_dω_comp_eq {blockOf : ι → β} {ω : EuclideanSpace ℝ ι → ℝ}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hω_diff : ∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x)
    {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x)
    (hsum : ∀ x, ω x = ∑ b : β, ωB b x) (b : β) (x : EuclideanSpace ℝ ι) :
    (blockProj blockOf {b}).toEuclideanLin (dω ((blockProj blockOf {b}).toEuclideanLin x)) =
      (blockProj blockOf {b}).toEuclideanLin (dω x) := by
  let CL := Matrix.toEuclideanCLM (𝕜 := ℝ) (blockProj blockOf {b})
  have hd2 := (hasFDerivAt_of_isBlockSeparableSmooth hω_diff hblk hsum b (CL x)).comp x
    CL.hasFDerivAt
  rw [show ωB b ∘ ⇑CL = ωB b from funext fun y ↦ hblk b y] at hd2
  refine ext_inner_right ℝ fun v ↦ ?_
  have hclm := ContinuousLinearMap.ext_iff.1
    ((hasFDerivAt_of_isBlockSeparableSmooth hω_diff hblk hsum b x).unique hd2) v
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, CL,
    Matrix.toEuclideanCLM_apply] at hclm
  rw [hclm, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    (isSymm_blockProj blockOf {b}).eq, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self]

omit [Fintype β] in
private lemma auxSmoothComp_proj_eq {n : ℕ} {blockOf : ι → β} {T : Fin n → Finset β}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T)
    (hψ_smooth : ∀ i x, HasFDerivAt (ψ i) (innerSL ℝ (dψ i x)) x)
    {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x)
    (i : Fin n) (x : EuclideanSpace ℝ ι) :
    auxSmoothComp T ψ ωB i ((blockProj blockOf (T i)).toEuclideanLin x) =
      auxSmoothComp T ψ ωB i x := by
  simp only [auxSmoothComp_def]; congr 1
  · exact psi_proj_eq hcov hψ_smooth i x
  · refine Finset.sum_congr rfl fun b hb ↦ ?_; congr 1
    rw [← hblk b, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_eq_inter,
      Finset.singleton_inter_of_mem hb, hblk b]

omit [Fintype β] in
private lemma blockProj_auxSmoothCompGrad_eq {n : ℕ} {blockOf : ι → β} {T : Fin n → Finset β}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n) (x : EuclideanSpace ℝ ι) :
    (blockProj blockOf (T i)).toEuclideanLin (auxSmoothCompGrad blockOf T dψ dω i x) =
      auxSmoothCompGrad blockOf T dψ dω i x := by
  simp only [auxSmoothCompGrad_def, map_add, hcov.1 i x, ← Matrix.mul_toEuclideanLin_apply,
    ← Matrix.mul_assoc, blockProj_mul_self]

private lemma auxSmoothCompGrad_proj_eq {n : ℕ} {blockOf : ι → β} {T : Fin n → Finset β}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T)
    (hψ_smooth : ∀ i x, HasFDerivAt (ψ i) (innerSL ℝ (dψ i x)) x)
    (hω_diff : ∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x)
    {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x)
    (hsum : ∀ x, ω x = ∑ b : β, ωB b x) (i : Fin n) (x : EuclideanSpace ℝ ι) :
    auxSmoothCompGrad blockOf T dψ dω i ((blockProj blockOf (T i)).toEuclideanLin x) =
      auxSmoothCompGrad blockOf T dψ dω i x := by
  let CL := Matrix.toEuclideanCLM (𝕜 := ℝ) (blockProj blockOf (T i))
  have hd2 := (hasFDerivAt_auxSmoothComp blockOf T i (CL x) (hψ_smooth i (CL x))
    hω_diff hblk hsum).comp x CL.hasFDerivAt
  rw [show auxSmoothComp T ψ ωB i ∘ ⇑CL = auxSmoothComp T ψ ωB i from
    funext fun y ↦ auxSmoothComp_proj_eq hcov hψ_smooth hblk i y] at hd2
  refine ext_inner_right ℝ fun v ↦ ?_
  have hclm := ContinuousLinearMap.ext_iff.1 ((hasFDerivAt_auxSmoothComp blockOf T i x
    (hψ_smooth i x) hω_diff hblk hsum).unique hd2) v
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, CL,
    Matrix.toEuclideanCLM_apply] at hclm
  rw [hclm]; exact (inner_blockProj_right_eq_of_fix
    (blockProj_auxSmoothCompGrad_eq hcov dω i _)).symm

private lemma auxSmoothComp_component_bound {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T) {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b z, ωB b ((blockProj blockOf {b}).toEuclideanLin z) = ωB b z)
    (hsum : ∀ z, ω z = ∑ b : β, ωB b z) {μψ μω Lψ Lω : ℝ} (hμω : 0 ≤ μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hμL : μψ + μω ≤ Lψ + maxReweight T * Lω) (i : Fin n) (x y : EuclideanSpace ℝ ι) :
    let Lf := Lψ + maxReweight T * Lω; let μ := μψ + μω
    ‖auxSmoothCompGrad blockOf T dψ dω i x - auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2 +
        μ * Lf * ‖(blockProj blockOf (T i)).toEuclideanLin (x - y)‖ ^ 2 ≤
      2 * (Lf - μ) * bregmanDivergence (auxSmoothComp T ψ ωB i) x y +
        2 * μ * ⟪auxSmoothCompGrad blockOf T dψ dω i x -
          auxSmoothCompGrad blockOf T dψ dω i y, x - y⟫_ℝ := by
  intro Lf μ
  let P := (blockProj blockOf (T i)).toEuclideanLin
  let g := auxSmoothCompGrad blockOf T dψ dω i
  let S : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range P
  let proj (z : EuclideanSpace ℝ ι) : S := ⟨P z, LinearMap.mem_range_self _ z⟩
  let φS : S → ℝ := fun u ↦ auxSmoothComp T ψ ωB i u; let gS : S → S := fun u ↦ proj (g u)
  have hpg := blockProj_auxSmoothCompGrad_eq hcov dω i
  have hgS_coe (u : S) : (gS u : EuclideanSpace ℝ ι) = g u := hpg _
  have hφS_deriv (u : S) : HasFDerivAt φS (innerSL ℝ (gS u)) u := by
    refine ((hasFDerivAt_auxSmoothComp blockOf T i u ((hψ_smooth i).hasFDerivAt _)
      hω_smooth.hasFDerivAt hblk hsum).comp u S.subtypeL.hasFDerivAt).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, innerSL_apply_apply]
    change ⟪g u, (v : EuclideanSpace ℝ ι)⟫_ℝ = ⟪(gS u : EuclideanSpace ℝ ι), v⟫_ℝ; rw [hgS_coe]
  have hφS_lip : TauCeti.HasLipschitzGrad Lf φS gS := by
    have hax := hasLipschitzGrad_auxSmoothComp blockOf hcov.2 i (hψ_smooth i) hω_smooth hblk hsum
    refine ⟨hax.nonneg, hφS_deriv, fun u v ↦ ?_⟩
    change ‖((gS u - gS v : S) : EuclideanSpace ℝ ι)‖ ≤ Lf * ‖u - v‖
    rw [Submodule.coe_sub, hgS_coe, hgS_coe]; exact hax.lipschitz u v
  have hφS_sc : StrongConvexOn Set.univ μ φS := by
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun u _ ↦ (hφS_deriv u).hasFDerivWithinAt)]
    intro u _ v _; simp only [sub_apply, innerSL_apply_apply]; rw [← inner_sub_left]
    change μ * ‖(u : EuclideanSpace ℝ ι) - v‖ ^ 2 ≤
      ⟪((gS u - gS v : S) : EuclideanSpace ℝ ι), ((u - v : S) : EuclideanSpace ℝ ι)⟫_ℝ
    rw [Submodule.coe_sub, Submodule.coe_sub, hgS_coe, hgS_coe]
    have hψ_mono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn (hψ_sc i)
      (hψ_smooth i).hasFDerivAt (u : EuclideanSpace ℝ ι) v
    have hPi_uv : P ((u : EuclideanSpace ℝ ι) - v) = (u : EuclideanSpace ℝ ι) - v := by
      obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (S.sub_mem u.2 v.2)
      rw [← hw]; simp only [P, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self]
    have hblock (b : β) (_ : b ∈ T i) :
        μω * ‖(blockProj blockOf {b}).toEuclideanLin ((u : EuclideanSpace ℝ ι) - v)‖ ^ 2 ≤
          blockInvFreq T b * ⟪(blockProj blockOf {b}).toEuclideanLin (dω u - dω v),
            (u : EuclideanSpace ℝ ι) - v⟫_ℝ := by
      have hsc_b := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hω_sc
        hω_smooth.hasFDerivAt ((blockProj blockOf {b}).toEuclideanLin u)
        ((blockProj blockOf {b}).toEuclideanLin v)
      rw [map_sub _ (dω u) (dω v), ← blockProj_dω_comp_eq hω_smooth.hasFDerivAt hblk hsum b u,
        ← blockProj_dω_comp_eq hω_smooth.hasFDerivAt hblk hsum b v, ← map_sub, real_inner_comm,
        Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf {b}).eq,
        map_sub, real_inner_comm]
      rw [← map_sub] at hsc_b ⊢
      exact hsc_b.trans (le_mul_of_one_le_left
        ((mul_nonneg hμω (sq_nonneg _)).trans hsc_b) (one_le_blockInvFreq hcov.2 b))
    have hsum_norm : ∑ b ∈ T i, ‖(blockProj blockOf {b}).toEuclideanLin
          ((u : EuclideanSpace ℝ ι) - v)‖ ^ 2 = ‖(u : EuclideanSpace ℝ ι) - v‖ ^ 2 := by
      simp_rw [norm_blockProj_toEuclideanLin_sq]; rw [← inner_sum,
        show ∑ b ∈ T i, (blockProj blockOf {b}).toEuclideanLin ((u : EuclideanSpace ℝ ι) - v) =
          P ((u : EuclideanSpace ℝ ι) - v) by
          rw [show P = (blockProj blockOf (T i)).toEuclideanLin from rfl,
            sum_blockProj_singleton_subset blockOf (T i), Matrix.toEuclideanLin]
          simp [LinearMap.sum_apply], hPi_uv, real_inner_self_eq_norm_sq]
    have hsum_ω : μω * ‖(u : EuclideanSpace ℝ ι) - v‖ ^ 2 ≤
        ⟪(blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin
          (dω u - dω v), (u : EuclideanSpace ℝ ι) - v⟫_ℝ := by
      rw [mul_reweightMatrix_toEuclideanLin_eq_sum, sum_inner,
        show μω * ‖(u : EuclideanSpace ℝ ι) - v‖ ^ 2 = ∑ b ∈ T i,
          μω * ‖(blockProj blockOf {b}).toEuclideanLin ((u : EuclideanSpace ℝ ι) - v)‖ ^ 2 by
          rw [← Finset.mul_sum, hsum_norm]]
      exact (Finset.sum_le_sum hblock).trans_eq
        (Finset.sum_congr rfl fun b _ ↦ (real_inner_smul_left _ _ _).symm)
    simp only [g, auxSmoothCompGrad_def, add_sub_add_comm, inner_add_left, ← map_sub]; linarith
  have hsh := bregman_strong_smooth_shifted hμL hφS_sc hφS_lip (proj x) (proj y)
  have hψ_d (j : Fin n) w := (hψ_smooth j).hasFDerivAt w
  have hgx (z : EuclideanSpace ℝ ι) : (gS (proj z) : EuclideanSpace ℝ ι) = g z :=
    (hgS_coe _).trans (auxSmoothCompGrad_proj_eq hcov hψ_d hω_smooth.hasFDerivAt hblk hsum i z)
  have hg_norm : ‖gS (proj x) - gS (proj y)‖ ^ 2 = ‖g x - g y‖ ^ 2 := by
    change ‖((gS (proj x) - gS (proj y) : S) : EuclideanSpace ℝ ι)‖ ^ 2 = _
    rw [Submodule.coe_sub, hgx, hgx]
  have hxy_norm : ‖proj x - proj y‖ ^ 2 = ‖P (x - y)‖ ^ 2 := by
    change ‖P x - P y‖ ^ 2 = _; rw [← map_sub]
  have hin_diff : ⟪gS (proj x) - gS (proj y), proj x - proj y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ := by
    change ⟪((gS (proj x) - gS (proj y) : S) : EuclideanSpace ℝ ι), P x - P y⟫_ℝ = _
    rw [Submodule.coe_sub, hgx, hgx, ← map_sub]
    exact inner_blockProj_right_eq_of_fix (by rw [map_sub, hpg, hpg])
  have hbreg_eq : bregmanDivergence φS (proj x) (proj y) =
      bregmanDivergence (auxSmoothComp T ψ ωB i) x y := by
    rw [(hφS_deriv (proj y)).bregmanDivergence_eq (proj x),
      (hasFDerivAt_auxSmoothComp blockOf T i y (hψ_d i y)
        hω_smooth.hasFDerivAt hblk hsum).bregmanDivergence_eq x]
    change auxSmoothComp T ψ ωB i (P x) - auxSmoothComp T ψ ωB i (P y) -
        ⟪(gS (proj y) : EuclideanSpace ℝ ι), P x - P y⟫_ℝ =
      auxSmoothComp T ψ ωB i x - auxSmoothComp T ψ ωB i y - ⟪g y, x - y⟫_ℝ
    rw [auxSmoothComp_proj_eq hcov hψ_d hblk i x, auxSmoothComp_proj_eq hcov hψ_d hblk i y,
      hgx y, ← map_sub, inner_blockProj_right_eq_of_fix (hpg y)]
  rwa [hbreg_eq, hg_norm, hxy_norm, hin_diff] at hsh

private lemma avg_blockProj_norm_sq_ge {n : ℕ} (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) (v : EuclideanSpace ℝ ι) :
    (maxReweight T)⁻¹ * ‖v‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(blockProj blockOf (T i)).toEuclideanLin v‖ ^ 2 := by
  rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(blockProj blockOf (T i)).toEuclideanLin v‖ ^ 2 =
      Matrix.weightedNorm (reweightMatrix blockOf T)⁻¹ v ^ 2 by
    simp_rw [norm_blockProj_toEuclideanLin_sq]
    rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_reweightMatrix_inv blockOf hcov).posSemidef,
      ← avg_blockProj_eq_reweightMatrix_inv blockOf hcov, map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply, real_inner_smul_right, inner_sum, Finset.mul_sum],
    reweightMatrix_inv blockOf hcov]
  exact (weightedNorm_diagonal_sq_bounds (dMax := 1)
    (inv_pos.2 (zero_lt_one.trans_le (one_le_maxReweight hcov))).le
    (fun c ↦ inv_anti₀ (blockInvFreq_pos hcov _) (blockInvFreq_le_maxReweight T (blockOf c)))
    (fun c ↦ inv_le_one_of_one_le₀ (one_le_blockInvFreq hcov _)) v).1

omit [DecidableEq ι] in
private lemma mu_le_Lf_of_nonempty [Nonempty ι] {n : ℕ} (hn : 0 < n)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    {μψ μω Lψ Lω : ℝ} {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) :
    μψ + μω ≤ Lψ + maxReweight T * Lω := by
  classical
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨EuclideanSpace.single c₀ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v c₀) h; simp at h0⟩⟩
  linarith [(hψ_sc ⟨0, hn⟩).le_of_hasLipschitzGrad (hψ_smooth ⟨0, hn⟩),
    hω_sc.le_of_hasLipschitzGrad hω_smooth,
    le_mul_of_one_le_left hω_smooth.nonneg (one_le_maxReweight hcov)]

private lemma avg_bregmanDivergence_auxSmoothComp_eq {n : ℕ} (hn : 0 < n) (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b z, ωB b ((blockProj blockOf {b}).toEuclideanLin z) = ωB b z)
    (hsum : ∀ z, ω z = ∑ b : β, ωB b z)
    (hψ_diff : ∀ i x, HasFDerivAt (ψ i) (innerSL ℝ (dψ i x)) x)
    (hω_diff : ∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x) (x y : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence (auxSmoothComp T ψ ωB i) x y =
      bregmanDivergence (smoothObj ψ ω) x y := by
  have hderiv (i : Fin n) := hasFDerivAt_auxSmoothComp blockOf T i y (hψ_diff i y) hω_diff hblk hsum
  have havg_deriv : HasFDerivAt (smoothObj ψ ω) (innerSL ℝ (smoothGrad dψ dω y)) y := by
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hderiv i).const_mul (n : ℝ)⁻¹
    rw [show (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, auxSmoothComp T ψ ωB i w) = smoothObj ψ ω from
      funext fun w ↦ avg_auxSmoothComp_eq_smoothObj hn hcov ψ hsum w] at hs
    refine hs.congr_fderiv ?_
    ext v; simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul,
      ← real_inner_smul_left, ← sum_inner, avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov]
  rw [havg_deriv.bregmanDivergence_eq x, innerSL_apply_apply,
    ← avg_auxSmoothComp_eq_smoothObj hn hcov ψ hsum x,
    ← avg_auxSmoothComp_eq_smoothObj hn hcov ψ hsum y]
  simp_rw [fun i ↦ (hderiv i).bregmanDivergence_eq x, innerSL_apply_apply,
    Finset.sum_sub_distrib, ← sum_inner, ← avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov dψ dω y,
    real_inner_smul_left]; ring

private lemma avg_auxSmoothComp_interpolation [Nonempty ι] {n : ℕ} (hn : 0 < n) (blockOf : ι → β)
    {T : Fin n → Finset β} {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    {μψ μω Lψ Lω : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hLf_nn : 0 ≤ Lψ + maxReweight T * Lω) (x y : EuclideanSpace ℝ ι) :
    let Lf := Lψ + maxReweight T * Lω; let μ := μψ + μω
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i x -
          auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2 +
        μ * Lf * ((maxReweight T)⁻¹ * ‖x - y‖ ^ 2) ≤
      2 * (Lf - μ) * bregmanDivergence (smoothObj ψ ω) x y +
        2 * μ * ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ := by
  intro Lf μ
  obtain ⟨ωB, hblk, hsum⟩ := hω_sep.2
  have hbreg_avg := avg_bregmanDivergence_auxSmoothComp_eq hn blockOf hcov.2 hblk hsum
    (fun i z ↦ (hψ_smooth i).hasFDerivAt z) hω_smooth.hasFDerivAt x y
  let ξ (i : Fin n) :=
    auxSmoothCompGrad blockOf T dψ dω i x - auxSmoothCompGrad blockOf T dψ dω i y
  let P (i : Fin n) := (blockProj blockOf (T i)).toEuclideanLin (x - y)
  have hgrad_avg : (n : ℝ)⁻¹ * ∑ i, ⟪ξ i, x - y⟫_ℝ =
      ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ := by
    rw [← sum_inner, ← real_inner_smul_left, Finset.sum_sub_distrib, smul_sub,
      avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov.2,
      avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov.2]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    auxSmoothComp_component_bound blockOf hcov hblk hsum hμω hψ_sc hω_sc hψ_smooth hω_smooth
      (mu_le_Lf_of_nonempty hn hcov.2 hψ_sc hω_sc hψ_smooth hω_smooth) i x y)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  change (n : ℝ)⁻¹ * ∑ i, (‖ξ i‖ ^ 2 + μ * Lf * ‖P i‖ ^ 2) ≤ (n : ℝ)⁻¹ * ∑ i,
    (2 * (Lf - μ) * bregmanDivergence (auxSmoothComp T ψ ωB i) x y + 2 * μ * ⟪ξ i, x - y⟫_ℝ) at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    show (n : ℝ)⁻¹ * (∑ i, ‖ξ i‖ ^ 2 + ∑ i, μ * Lf * ‖P i‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i, ‖ξ i‖ ^ 2 + μ * Lf * ((n : ℝ)⁻¹ * ∑ i, ‖P i‖ ^ 2) by
      rw [← Finset.mul_sum]; ring,
    show (n : ℝ)⁻¹ * (∑ i, 2 * (Lf - μ) * bregmanDivergence (auxSmoothComp T ψ ωB i) x y +
        ∑ i, 2 * μ * ⟪ξ i, x - y⟫_ℝ) = 2 * (Lf - μ) * bregmanDivergence (smoothObj ψ ω) x y +
      2 * μ * ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ by
      rw [mul_add, ← Finset.mul_sum, ← Finset.mul_sum, ← hbreg_avg, ← hgrad_avg]; ring] at hsum
  linarith [mul_le_mul_of_nonneg_left (avg_blockProj_norm_sq_ge blockOf hcov.2 (x - y))
    (mul_nonneg (add_nonneg hμψ hμω) hLf_nn)]

/-- **Strong convexity and smoothness interpolation (Lemma 8)**
for `0 ≤ μψ`, `0 ≤ μω`, `μ = μψ + μω < Lf = Lψ + maxReweight T * Lω`, and `[Nonempty ι]`. -/
theorem strongly_convex_bound [Nonempty ι] {n : ℕ} (hn : 0 < n) (blockOf : ι → β)
    {T : Fin n → Finset β} {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    {μψ μω Lψ Lω : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hμ_lt : μψ + μω < Lψ + maxReweight T * Lω) (x y : EuclideanSpace ℝ ι) :
    let Lf := Lψ + maxReweight T * Lω; let μ := μψ + μω
    smoothObj ψ ω x ≥ smoothObj ψ ω y + ⟪smoothGrad dψ dω y, x - y⟫_ℝ +
      (1 / (2 * (n : ℝ) * (Lf - μ))) * ∑ i : Fin n,
        ‖auxSmoothCompGrad blockOf T dψ dω i x - auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2 +
      (μ * Lf / (2 * maxReweight T * (Lf - μ))) * ‖x - y‖ ^ 2 +
      (μ / (Lf - μ)) * ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, y - x⟫_ℝ := by
  intro Lf μ
  have hdiv := mul_le_mul_of_nonneg_left (avg_auxSmoothComp_interpolation hn blockOf hcov hω_sep
    hμψ hμω hψ_sc hω_sc hψ_smooth hω_smooth (by linarith [add_nonneg hμψ hμω] : 0 ≤ Lf) x y)
    (inv_pos.2 (by linarith : 0 < 2 * (Lf - μ))).le
  rw [((hasLipschitzGrad_smoothObj hn hψ_smooth hω_smooth).hasFDerivAt y).bregmanDivergence_eq x,
    innerSL_apply_apply, show ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ =
      -⟪smoothGrad dψ dω x - smoothGrad dψ dω y, y - x⟫_ℝ by
      rw [← neg_sub y x, inner_neg_right]] at hdiv
  have hmax_ne : maxReweight T ≠ 0 := (zero_lt_one.trans_le (one_le_maxReweight hcov.2)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hdm_ne : Lf - μ ≠ 0 := (sub_pos.2 hμ_lt).ne'
  let S := ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i x -
    auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2
  let g := smoothGrad dψ dω x - smoothGrad dψ dω y
  let D := smoothObj ψ ω x - smoothObj ψ ω y - ⟪smoothGrad dψ dω y, x - y⟫_ℝ
  change (2 * (Lf - μ))⁻¹ * ((n : ℝ)⁻¹ * S + μ * Lf * ((maxReweight T)⁻¹ * ‖x - y‖ ^ 2)) ≤
    (2 * (Lf - μ))⁻¹ * (2 * (Lf - μ) * D + 2 * μ * -⟪g, y - x⟫_ℝ) at hdiv
  rw [show (2 * (Lf - μ))⁻¹ * ((n : ℝ)⁻¹ * S + μ * Lf * ((maxReweight T)⁻¹ * ‖x - y‖ ^ 2)) =
      (1 / (2 * (n : ℝ) * (Lf - μ))) * S + (μ * Lf / (2 * maxReweight T * (Lf - μ))) * ‖x - y‖ ^ 2
      by field_simp,
    show (2 * (Lf - μ))⁻¹ * (2 * (Lf - μ) * D + 2 * μ * -⟪g, y - x⟫_ℝ) =
      D - (μ / (Lf - μ)) * ⟪g, y - x⟫_ℝ by field_simp; ring] at hdiv
  linarith

/-- **Denominator-free strong-convexity and smoothness interpolation** holding for all
`0 ≤ μ ≤ Lf` (including `μ = Lf`) whenever `0 < Lf` and `[Nonempty ι]`. -/
theorem inner_smoothGrad_sub_ge_auxSmoothCompGrad [Nonempty ι] {n : ℕ} (hn : 0 < n)
    (blockOf : ι → β) {T : Fin n → Finset β} {ψ : Fin n → EuclideanSpace ℝ ι → ℝ}
    {ω : EuclideanSpace ℝ ι → ℝ} {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    {μψ μω Lψ Lω : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hLf : 0 < Lψ + maxReweight T * Lω) (x y : EuclideanSpace ℝ ι) :
    let Lf := Lψ + maxReweight T * Lω; let μ := μψ + μω
    ((Lf - μ) / Lf) * bregmanDivergence (smoothObj ψ ω) x y +
      (1 / (2 * (n : ℝ) * Lf)) * ∑ i : Fin n,
        ‖auxSmoothCompGrad blockOf T dψ dω i x - auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2 +
      (μ / (2 * maxReweight T)) * ‖x - y‖ ^ 2 ≤
      ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ := by
  intro Lf μ
  have hsw := avg_auxSmoothComp_interpolation hn blockOf hcov hω_sep hμψ hμω hψ_sc hω_sc
    hψ_smooth hω_smooth hLf.le y x
  have hsymm : bregmanDivergence (smoothObj ψ ω) x y + bregmanDivergence (smoothObj ψ ω) y x =
      ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ := by
    have hs := hasLipschitzGrad_smoothObj hn hψ_smooth hω_smooth
    rw [(hs.hasFDerivAt x).bregmanDivergence_add_symm (hs.hasFDerivAt y)]; simp [inner_sub_left]
  simp_rw [norm_sub_rev (auxSmoothCompGrad blockOf T dψ dω _ y)] at hsw
  rw [norm_sub_rev y x, show ⟪smoothGrad dψ dω y - smoothGrad dψ dω x, y - x⟫_ℝ =
      ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ by
    rw [← neg_sub (smoothGrad dψ dω x), ← neg_sub x y, inner_neg_neg]] at hsw
  let S := ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i x -
    auxSmoothCompGrad blockOf T dψ dω i y‖ ^ 2
  let ip := ⟪smoothGrad dψ dω x - smoothGrad dψ dω y, x - y⟫_ℝ
  have hdiv := mul_le_mul_of_nonneg_left
    (show 2 * (Lf - μ) * bregmanDivergence (smoothObj ψ ω) x y +
        (n : ℝ)⁻¹ * S + μ * Lf * ((maxReweight T)⁻¹ * ‖x - y‖ ^ 2) ≤ 2 * Lf * ip by
      linarith [show 2 * (Lf - μ) * bregmanDivergence (smoothObj ψ ω) x y +
          2 * (Lf - μ) * bregmanDivergence (smoothObj ψ ω) y x = 2 * (Lf - μ) * ip by
        rw [← mul_add, hsymm], show 2 * (Lf - μ) * ip + 2 * μ * ip = 2 * Lf * ip by ring])
    (inv_pos.2 (by positivity : 0 < 2 * Lf)).le
  have hmax_ne : maxReweight T ≠ 0 := (zero_lt_one.trans_le (one_le_maxReweight hcov.2)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'; have hLf_ne : Lf ≠ 0 := hLf.ne'
  rwa [show (2 * Lf)⁻¹ * (2 * (Lf - μ) * bregmanDivergence (smoothObj ψ ω) x y + (n : ℝ)⁻¹ * S +
        μ * Lf * ((maxReweight T)⁻¹ * ‖x - y‖ ^ 2)) =
      ((Lf - μ) / Lf) * bregmanDivergence (smoothObj ψ ω) x y + (1 / (2 * (n : ℝ) * Lf)) * S +
        (μ / (2 * maxReweight T)) * ‖x - y‖ ^ 2 by field_simp,
    show (2 * Lf)⁻¹ * (2 * Lf * ip) = ip by field_simp] at hdiv

end BlockBounds

end StronglyConvexBound

/-! ### Conditional Gradient Variance Bounds (Lemmas 9, 10, and 13) -/

section VarianceAndLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma avg_norm_sub_sq_le_young {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {β' : ℝ} (hβ : 0 < β') (a b : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b i - a i‖ ^ 2 ≤
      (1 + β'⁻¹) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖a i‖ ^ 2) +
        (1 + β') * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖b i‖ ^ 2) := by
  have hy (i : Fin n) : ‖b i - a i‖ ^ 2 ≤ (1 + β'⁻¹) * ‖a i‖ ^ 2 + (1 + β') * ‖b i‖ ^ 2 := by
    have hsq : 0 ≤ ‖a i + β' • b i‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow,
      real_inner_smul_right] at hsq
    have hinv : β' * (1 + β'⁻¹) = β' + 1 := by field_simp [hβ.ne']
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (by
      rw [norm_sub_sq_real (b i) (a i), real_inner_comm]; nlinarith [hinv]) hβ)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hy i)
    (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring)

private lemma avg_proj_sub_reweight_sq_le {β : Type*} [DecidableEq β]
    {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) (ζ : Fin n → EuclideanSpace ℝ ι)
    (hζ : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (ζ i) = ζ i)
    (mζ : EuclideanSpace ℝ ι) (hmζ : (n : ℝ)⁻¹ • ∑ i : Fin n, ζ i = mζ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ζ i -
        (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin mζ‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ζ i‖ ^ 2 := by
  have hvar := uniform_generalized_variance_decomposition
    (fun i ↦ isSymm_blockProj blockOf (T i)) (fun i ↦ blockProj_mul_self blockOf (T i))
    hζ (posDef_reweightMatrix blockOf hcov).posSemidef (avg_blockProj_mul_reweight_eq blockOf hcov)
  dsimp only at hvar; rw [hmζ] at hvar; rw [hvar]; exact sub_le_self _ (sq_nonneg _)

private lemma avg_sub_mem_proj_le_young {β : Type*} [DecidableEq β]
    {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hcov : IsBlockSupportCover blockOf dψ T) (xStar : EuclideanSpace ℝ ι)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    {m : Fin n → ℝ} {Lf ρ : ℝ} (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i)
    (hρ : 0 < ρ) (b : Fin n → EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b i - ((α i - dψ i xStar) - (blockProj blockOf (T i) *
        reweightMatrix blockOf T).toEuclideanLin
          (memAvg α - TauCeti.finiteSumGrad dψ xStar))‖ ^ 2 ≤
      (1 + ρ⁻¹) * 2 * Lf * lyapunovH m + (1 + ρ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖b i‖ ^ 2) := by
  let a (i : Fin n) := (α i - dψ i xStar) - (blockProj blockOf (T i) *
    reweightMatrix blockOf T).toEuclideanLin (memAvg α - TauCeti.finiteSumGrad dψ xStar)
  have ha_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖a i‖ ^ 2 ≤ 2 * Lf * lyapunovH m := by
    refine (avg_proj_sub_reweight_sq_le blockOf hcov.2 (fun i ↦ α i - dψ i xStar)
      (fun i ↦ by simp only [map_sub, hα i, hcov.1 i xStar]) _ (by
        simp only [Finset.sum_sub_distrib, smul_sub, memAvg_def,
          TauCeti.finiteSumGrad_def])).trans ?_
    rw [lyapunovH_def]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm i)
      (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq (by rw [← Finset.mul_sum]; ring)
  have h1 := mul_le_mul_of_nonneg_left ha_le (by positivity : 0 ≤ 1 + ρ⁻¹)
  linarith [avg_norm_sub_sq_le_young hρ a b]

/-- **Conditional gradient variance bound (Lemma 9)** around
`(P_{s.1} * D)(smoothGrad dψ dω xStar)` for `UniformQMemLaw n q`, support cover `T`, `0 < β'`. -/
theorem stepExpect_norm_vrtosGradEst_sub_le {β : Type*} [DecidableEq β]
    {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (blockOf : ι → β) {T : Fin n → Finset β}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcov : IsBlockSupportCover blockOf dψ T)
    {z xStar : EuclideanSpace ℝ ι} {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    {m : Fin n → ℝ} {Lf : ℝ} (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i)
    {β' : ℝ} (hβ : 0 < β') :
    stepExpect law.prob (fun s ↦
        ‖vrtosGradEst blockOf T dψ dω z α s.1 -
          (blockProj blockOf (T s.1) * reweightMatrix blockOf T).toEuclideanLin
            (smoothGrad dψ dω xStar)‖ ^ 2) ≤
      (1 + β'⁻¹) * 2 * Lf * lyapunovH m +
        (1 + β') * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) -
        β' * ‖smoothGrad dψ dω z - smoothGrad dψ dω xStar‖ ^ 2 := by
  let ζ (i : Fin n) := vrtosGradEst blockOf T dψ dω z α i -
    (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar)
  let gd := smoothGrad dψ dω z - smoothGrad dψ dω xStar
  let ξ (i : Fin n) :=
    auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar
  rw [stepExpect_fst_eq_avg law (fun i ↦ ‖ζ i‖ ^ 2)]
  have hvar1 := uniform_variance_decomposition law.n_pos ζ
  rw [show (n : ℝ)⁻¹ • ∑ i : Fin n, ζ i = gd by
    simp only [ζ, gd, Finset.sum_sub_distrib, smul_sub, avg_vrtosGradEst_eq blockOf hcov.2,
      avg_blockProj_mul_reweight_apply blockOf hcov.2]] at hvar1
  have hy := avg_sub_mem_proj_le_young blockOf hcov xStar hα hm hβ (fun i ↦ ξ i - gd)
  simp_rw [show ∀ i : Fin n, (ξ i - gd) - ((α i - dψ i xStar) - (blockProj blockOf (T i) *
      reweightMatrix blockOf T).toEuclideanLin (memAvg α - TauCeti.finiteSumGrad dψ xStar)) =
      ζ i - gd by
    intro i; simp only [ζ, gd, ξ, vrtosGradEst_def, auxSmoothCompGrad_def, smoothGrad_def,
      map_add, map_sub]; abel] at hy
  have hb_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ξ i - gd‖ ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ξ i‖ ^ 2) - ‖gd‖ ^ 2 := by
    have hvar2 := uniform_variance_decomposition law.n_pos ξ
    rwa [show (n : ℝ)⁻¹ • ∑ i : Fin n, ξ i = gd by
      rw [Finset.sum_sub_distrib, smul_sub, avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov.2,
        avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov.2]] at hvar2
  linarith [mul_le_mul_of_nonneg_left hb_eq.le (by positivity : 0 ≤ 1 + β')]

omit [DecidableEq ι] in
/-- **Expected evolution of `lyapunovH` (Lemma 10)** under
`UniformQMemLaw n q` and differentiability of `ψ j` and `ω` at `xStar`. -/
theorem stepExpect_lyapunovH_memLyapunovStep_bregman {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    (z xStar : EuclideanSpace ℝ ι) (hψ_diff : ∀ j : Fin n, DifferentiableAt ℝ (ψ j) xStar)
    (hω_diff : DifferentiableAt ℝ ω xStar) (m : Fin n → ℝ) :
    stepExpect law.prob (fun s ↦ lyapunovH (memLyapunovStep ψ ω z xStar s.2 m)) =
      (q / (n : ℝ)) * bregmanDivergence (smoothObj ψ ω) z xStar +
        (1 - q / (n : ℝ)) * lyapunovH m := by
  rw [stepExpect_lyapunovH_memLyapunovStep law ψ ω z xStar m,
    avg_bregmanDivergence_smoothComp_eq law.n_pos z xStar hψ_diff hω_diff]

/-- **Variant 2 gradient variance bound — sparse form (Lemma 13)** around
`(P_{s.1} * D)(smoothGrad dψ dω z)` for `UniformQMemLaw n q`, support cover `T`, and `0 < η`. -/
theorem stepExpect_norm_vrtosGradEst_sparse_sub_proj_le {β : Type*} [DecidableEq β]
    {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (blockOf : ι → β) {T : Fin n → Finset β}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcov : IsBlockSupportCover blockOf dψ T)
    {z xStar : EuclideanSpace ℝ ι} {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    {m : Fin n → ℝ} {Lf : ℝ} (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i)
    {η : ℝ} (hη : 0 < η) :
    stepExpect law.prob (fun s ↦
        ‖vrtosGradEst blockOf T dψ dω z α s.1 -
          (blockProj blockOf (T s.1) * reweightMatrix blockOf T).toEuclideanLin
            (smoothGrad dψ dω z)‖ ^ 2) ≤
      (1 + η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        2 * (1 + η⁻¹) * Lf * lyapunovH m := by
  let ξ (i : Fin n) :=
    auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar
  let lhs (i : Fin n) := vrtosGradEst blockOf T dψ dω z α i -
    (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω z)
  let b (i : Fin n) := ξ i - (blockProj blockOf (T i) *
    reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω z - smoothGrad dψ dω xStar)
  rw [stepExpect_fst_eq_avg law (fun i ↦ ‖lhs i‖ ^ 2)]
  have hy := avg_sub_mem_proj_le_young blockOf hcov xStar hα hm hη b
  simp_rw [show ∀ i : Fin n, b i - ((α i - dψ i xStar) - (blockProj blockOf (T i) *
      reweightMatrix blockOf T).toEuclideanLin (memAvg α - TauCeti.finiteSumGrad dψ xStar)) =
      lhs i by
    intro i; simp only [b, ξ, lhs, vrtosGradEst_def, auxSmoothCompGrad_def, smoothGrad_def,
      map_add, map_sub]; abel] at hy
  have hb_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ξ i‖ ^ 2 :=
    avg_proj_sub_reweight_sq_le blockOf hcov.2 ξ (fun i ↦ by
      simp only [ξ, map_sub, blockProj_auxSmoothCompGrad_eq hcov dω i]) _ (by
        simp only [ξ, Finset.sum_sub_distrib, smul_sub,
          avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov.2])
  linarith [mul_le_mul_of_nonneg_left hb_le (by positivity : 0 ≤ 1 + η)]

omit [DecidableEq ι] in
/-- **Variant 2 gradient variance bound — dense form (Lemma 13)** around
`smoothGrad dψ dω z` for `UniformQMemLaw n q` and `0 < η`. -/
theorem stepExpect_norm_vrtosGradEst_dense_sub_smoothGrad_le {n : ℕ} {q : ℝ}
    (law : UniformQMemLaw n q) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z xStar : EuclideanSpace ℝ ι)
    (α : Fin n → EuclideanSpace ℝ ι)
    {m : Fin n → ℝ} {Lf : ℝ} (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i)
    {η : ℝ} (hη : 0 < η) :
    stepExpect law.prob (fun s ↦
        ‖(dψ s.1 z - α s.1 + (memAvg α + dω z)) - smoothGrad dψ dω z‖ ^ 2) ≤
      (1 + η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖smoothCompGrad dψ dω i z - smoothCompGrad dψ dω i xStar‖ ^ 2) +
        2 * (1 + η⁻¹) * Lf * lyapunovH m := by
  classical
  let T : Fin n → Finset ι := fun _ ↦ (Finset.univ : Finset ι)
  have hsp := stepExpect_norm_vrtosGradEst_sparse_sub_proj_le law (id : ι → ι) (T := T) dω
    (isBlockSupportCover_univ law.n_pos id dψ) (z := z) (xStar := xStar) (α := α)
    (fun i ↦ by simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_one]) hm hη
  rw [show (fun s : Fin n × Finset (Fin n) ↦ ‖vrtosGradEst id T dψ dω z α s.1 -
      (blockProj id (T s.1) * reweightMatrix id T).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2) =
      fun s : Fin n × Finset (Fin n) ↦
        ‖(dψ s.1 z - α s.1 + (memAvg α + dω z)) - smoothGrad dψ dω z‖ ^ 2 by
      ext s; dsimp only [T]
      rw [vrtosGradEst_univ law.n_pos, blockProj_univ, reweightMatrix_univ law.n_pos,
        Matrix.one_mul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]] at hsp
  simpa only [show ∀ i : Fin n, auxSmoothCompGrad id T dψ dω i z -
      auxSmoothCompGrad id T dψ dω i xStar =
      smoothCompGrad dψ dω i z - smoothCompGrad dψ dω i xStar by
    intro i; dsimp only [T]
    rw [auxSmoothCompGrad_def, auxSmoothCompGrad_def, blockProj_univ,
      reweightMatrix_univ law.n_pos, Matrix.one_mul, smoothCompGrad_def, smoothCompGrad_def]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]] using hsp

/-- **Counterexample to unrestricted-memory Lemma 9 (`index.tex:1393–1402`) and sparse Lemma 13
without `hα`.**
On `EuclideanSpace ℝ (Fin 2)` with `n = 4`, `sagaMemLaw`, `T = ![{0}, {0}, {0}, {0, 1}]`
(`maxReweight T = 4`), `ψ_0..ψ_2(x) = (1 / 2) (x 0)^2`, `ψ_3(x) = (1 / 2) ‖x‖^2` (`Lψ = 1`),
`ω(x) = (1 / 2) ‖x‖^2` (`Lω = 1`, `Lf = 5`), `z = xStar = 0`, `β' = 2`, and
`α = ![e1, e1, e1, 0]` (`e1 = ![0, 1]` outside `T 0, T 1, T 2`): all hypotheses other than `hα`
hold, both Lemma 9 and sparse Lemma 13 give RHS `9 / 8`, yet
`E[‖v_t - P_i D ∇f(x⋆)‖^2] = 3 > 9 / 8` and `E[‖P_i v_t - P_i D ∇f(x⋆)‖^2] = 9 / 4 > 9 / 8`. -/
theorem exists_counterexample_variance_bound_unrestricted_mem :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 4 → Finset (Fin 2) := ![{0}, {0}, {0}, {0, 1}]
    let law := sagaMemLaw (n := 4) (by decide)
    let ψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i.val < 3 then (1 / 2 : ℝ) * (x 0) ^ 2 else (1 / 2 : ℝ) * ‖x‖ ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let dψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ if i.val < 3 then WithLp.toLp 2 ![x 0, 0] else x
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let Lψ : ℝ := 1; let Lω : ℝ := 1
    let Lf := Lψ + maxReweight T * Lω
    let z : EuclideanSpace ℝ (Fin 2) := 0; let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let α : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e1, e1, e1, 0]
    let m : Fin 4 → ℝ := fun i ↦ (1 / (2 * Lf)) * ‖α i - dψ i xStar‖ ^ 2
    let β' : ℝ := 2
    let D := reweightMatrix blockOf T
    maxReweight T = 4 ∧
      0 < Lf ∧
      IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧
      (∀ i : Fin 4, ConvexOn ℝ Set.univ (ψ i)) ∧
      ConvexOn ℝ Set.univ ω ∧
      (∀ i : Fin 4, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      (∀ i : Fin 4, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i) ∧
      0 < β' ∧
      ((1 + β'⁻¹) * 2 * Lf * lyapunovH m +
        (1 + β') * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) -
        β' * ‖smoothGrad dψ dω z - smoothGrad dψ dω xStar‖ ^ 2) <
        stepExpect law.prob (fun s ↦
          ‖vrtosGradEst blockOf T dψ dω z α s.1 -
            (blockProj blockOf (T s.1) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2) ∧
      ((1 + β') * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        2 * (1 + β'⁻¹) * Lf * lyapunovH m) <
        stepExpect law.prob (fun s ↦
          ‖vrtosGradEst blockOf T dψ dω z α s.1 -
            (blockProj blockOf (T s.1) * D).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2) ∧
      ((1 + β') * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        2 * (1 + β'⁻¹) * Lf * lyapunovH m) <
        stepExpect law.prob (fun s ↦
          ‖(blockProj blockOf (T s.1)).toEuclideanLin (vrtosGradEst blockOf T dψ dω z α s.1) -
            (blockProj blockOf (T s.1) * D).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2) := by
  intro blockOf T law ψ ω dψ dω Lψ Lω Lf z xStar e1 α m β' D
  have hd0 : blockInvFreq T 0 = 1 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 4 ↦ (0 : Fin 2) ∈ T i) =
      Finset.univ by ext i; fin_cases i <;> simp [T]]
    simp
  have hd1 : blockInvFreq T 1 = 4 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 4 ↦ (1 : Fin 2) ∈ T i) = {3} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hdMax : maxReweight T = 4 := by
    rw [maxReweight_def, dite_eq_left Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · fin_cases b
      · exact hd0.le.trans (by norm_num)
      · exact hd1.le
    · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
  have hLf_eq : Lf = 5 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨3, by fin_cases b <;> simp [T]⟩⟩
    fin_cases i <;>
      · ext c; rw [blockProj_toEuclideanLin_apply]; fin_cases c <;> simp [T, blockOf, dψ]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := by
    simpa only [one_smul] using
      TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_conv : ConvexOn ℝ Set.univ ω := by
    simpa only [ω, one_div] using
      TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω := by
    refine ⟨hω_smooth.hasFDerivAt, fun b x ↦ (1 / 2 : ℝ) * (x b) ^ 2, fun b x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases b <;> simp [blockOf]
    · simp only [ω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
  have hψ_conv : ∀ i : Fin 4, ConvexOn ℝ Set.univ (ψ i) := by
    intro i; by_cases hi : i.val < 3
    · refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
      simp only [ψ, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
    · simpa only [ψ, hi, ↓reduceIte] using hω_conv
  have hψ_smooth : ∀ i : Fin 4, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have hp0 (x : EuclideanSpace ℝ (Fin 2)) : p0 x = x 0 := by
      simp [p0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro i; by_cases hi : i.val < 3
    · refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x y ↦ ?_⟩
      · simp only [ψ, dψ, hi, ↓reduceIte]
        have hd := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
        simpa only [hp0] using hd.congr_fderiv
          (by ext v; simp [hp0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      · simp only [dψ, hi, ↓reduceIte, Lψ, one_mul]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (x 1 - y 1)]
    · simpa only [ψ, dψ, hi, ↓reduceIte, Lψ] using hω_smooth
  have hm_le (i : Fin 4) : ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i := by
    dsimp only [m]; rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hdψ0 (i : Fin 4) : dψ i 0 = 0 := by
    ext c; by_cases hi : i.val < 3 <;> fin_cases c <;> simp [dψ, hi]
  have hsg0 : smoothGrad dψ dω 0 = 0 := by
    ext c; fin_cases c <;> simp [smoothGrad_def, TauCeti.finiteSumGrad_def, hdψ0, dω]
  have hH : lyapunovH m = 3 / 40 := by
    have he1_sq : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e1]
    rw [lyapunovH_def, Fin.sum_univ_four]
    have hm_val (i : Fin 4) : m i = if i.val < 3 then 1 / 10 else 0 := by
      fin_cases i <;> simp [m, xStar, hdψ0, α, he1_sq, hLf_eq] <;> norm_num
    rw [hm_val 0, hm_val 1, hm_val 2, hm_val 3]; norm_num
  have hRHS1 : (1 + β'⁻¹) * 2 * Lf * lyapunovH m +
      (1 + β') * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
        ‖auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) -
      β' * ‖smoothGrad dψ dω z - smoothGrad dψ dω xStar‖ ^ 2 = 9 / 8 := by
    simp only [show z = xStar from rfl, sub_self, norm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero, mul_zero, add_zero, sub_zero, hH, hLf_eq]
    norm_num [β']
  have hRHS2 : (1 + β') * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
        ‖auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
      2 * (1 + β'⁻¹) * Lf * lyapunovH m = 9 / 8 := by
    simp only [show z = xStar from rfl, sub_self, norm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero, mul_zero, zero_add, hH, hLf_eq]
    norm_num [β']
  have hD_diag : D = Matrix.diagonal (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 4) := by
    dsimp only [D]; rw [reweightMatrix_def]; ext a b
    fin_cases a <;> fin_cases b <;> simp [blockOf, hd0, hd1]
  have hmem : memAvg α = WithLp.toLp 2 ![0, 3 / 4] := by
    rw [memAvg_def, Fin.sum_univ_four]; ext c; fin_cases c
    · simp [α, e1]
    · simp [α, e1]; norm_num
  have hv_val (i : Fin 4) : vrtosGradEst blockOf T dψ dω z α i =
      if i.val < 3 then -e1 else WithLp.toLp 2 ![0, 3] := by
    rw [vrtosGradEst_def, show z = 0 from rfl, hdψ0, show dω 0 = 0 from rfl, add_zero,
      show reweightMatrix blockOf T = D from rfl, hD_diag, hmem]
    fin_cases i
    · ext c; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
        blockProj_toEuclideanLin_apply]
      fin_cases c <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
    · ext c; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
        blockProj_toEuclideanLin_apply]
      fin_cases c <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
    · ext c; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
        blockProj_toEuclideanLin_apply]
      fin_cases c <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
    · ext c; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
        blockProj_toEuclideanLin_apply]
      fin_cases c
      · simp [T, blockOf, α, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      · simp [T, blockOf, α, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        norm_num
  have hLHS1 : stepExpect law.prob (fun s ↦
      ‖vrtosGradEst blockOf T dψ dω z α s.1 -
        (blockProj blockOf (T s.1) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2) = 3 := by
    rw [stepExpect_fst_eq_avg law (fun i ↦ ‖vrtosGradEst blockOf T dψ dω z α i -
        (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2),
      Fin.sum_univ_four]
    have h012 (i : Fin 4) (hi : i.val < 3) :
        ‖vrtosGradEst blockOf T dψ dω z α i -
          (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2 = 1 := by
      simp only [hv_val i, hi, ↓reduceIte, show xStar = 0 from rfl, hsg0, map_zero, sub_zero,
        norm_neg]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e1]
    have h3 : ‖vrtosGradEst blockOf T dψ dω z α 3 -
        (blockProj blockOf (T 3) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2 = 9 := by
      simp only [hv_val 3, show ¬((3 : Fin 4).val < 3) by decide, ↓reduceIte,
        show xStar = 0 from rfl, hsg0, map_zero, sub_zero]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [h012 0 (by decide), h012 1 (by decide), h012 2 (by decide), h3]; norm_num
  have hLHS2 : stepExpect law.prob (fun s ↦
      ‖(blockProj blockOf (T s.1)).toEuclideanLin (vrtosGradEst blockOf T dψ dω z α s.1) -
        (blockProj blockOf (T s.1) * D).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2) = 9 / 4 := by
    rw [stepExpect_fst_eq_avg law (fun i ↦
        ‖(blockProj blockOf (T i)).toEuclideanLin (vrtosGradEst blockOf T dψ dω z α i) -
          (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2),
      Fin.sum_univ_four]
    have h012 (i : Fin 4) (hi : i.val < 3) :
        ‖(blockProj blockOf (T i)).toEuclideanLin (vrtosGradEst blockOf T dψ dω z α i) -
          (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2 = 0 := by
      rw [hv_val i]
      simp only [hi, ↓reduceIte, show z = 0 from rfl, hsg0, map_zero, sub_zero, map_neg]
      rw [show (blockProj blockOf (T i)).toEuclideanLin e1 = 0 by
          ext c; rw [blockProj_toEuclideanLin_apply]
          have hT : T i = {0} := by fin_cases i <;> simp_all [T]
          fin_cases c <;> simp [hT, blockOf, e1],
        neg_zero, norm_zero]; norm_num
    have h3 : ‖(blockProj blockOf (T 3)).toEuclideanLin (vrtosGradEst blockOf T dψ dω z α 3) -
        (blockProj blockOf (T 3) * D).toEuclideanLin (smoothGrad dψ dω z)‖ ^ 2 = 9 := by
      rw [hv_val 3]
      simp only [show ¬((3 : Fin 4).val < 3) by decide, ↓reduceIte,
        show z = 0 from rfl, hsg0, map_zero, sub_zero]
      rw [show (blockProj blockOf (T 3)).toEuclideanLin (WithLp.toLp 2 ![0, 3]) =
          WithLp.toLp 2 ![0, 3] by
          ext c; rw [blockProj_toEuclideanLin_apply]; fin_cases c <;> simp [T, blockOf],
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [h012 0 (by decide), h012 1 (by decide), h012 2 (by decide), h3]; norm_num
  refine ⟨hdMax, hLf_pos, hcov, hω_sep, hψ_conv, hω_conv, hψ_smooth, hω_smooth, hm_le,
    by norm_num [β'], ?_, ?_, ?_⟩
  · rw [hRHS1, hLHS1]; norm_num
  · rw [hRHS2, show z = xStar from rfl, hLHS1]; norm_num
  · rw [hRHS2, hLHS2]; norm_num

end VarianceAndLyapunov

end Papers.arxiv_1806_07294

end

end

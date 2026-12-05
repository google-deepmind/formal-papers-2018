module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04809.VariationalFormulation

/-!
# Auxiliary Error Energy Identity and Bounds on $\mathbb{T}_1, \mathbb{T}_2, \mathbb{T}_3$

This module formalizes the error energy identity and individual term bounds in Section 3.4 of
Amanbek and Wheeler (`arXiv:1812.04809v1`, lines 501–609):

1. `error_energy_identity` (Equation `(44)`): substituting `w = E_p^{A, k, θ} ∈ W_h` into the
   discrete error mass equation (Eq. `(42)`), testing the discrete error flux equation (Eq. `(43)`)
   with `v = E_u^{A, k, θ} ∈ V_h^*`, cancelling `(∇ · E_u^{A, k, θ}, E_p^{A, k, θ})_Ω` by symmetry,
   and eliminating the interpolation errors via Equations `(21)` and `(24)`.
2. `bound_T1_step`: Cauchy–Schwarz and Young's inequality bound on
   `-2 (K⁻¹ E_u^{I, k, θ}, E_u^{A, k, θ})_Ω` (lines 573–576).
3. `bound_T2_step`: Cauchy–Schwarz and Young's inequality bound on
   `2 (ρ^{p, k, θ}, E_p^{A, k, θ})_Ω` (lines 578–581).
4. `bound_T3_step`: interface-strip reduction `(E_p^I, ∇ · E_u^A)_Ω = (E_p^I, ∇ · E_u^A)_{Ω^*}`
   (Equation `(46)`), interface pressure interpolation estimate (Remark 1, lines 596–603), and
   discrete inverse inequality (`norm_enhancedDiv_le`, Equation `(29)` and Remark 1, lines 605–608).

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Section 3.4, lines 501–609).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1812_04809

open FiniteElement PaperLib.FiniteElement

/-! ### 1. First-Order `L^2` Inner-Product and Young Helpers -/

section Helpers

variable {n : ℕ} {Ω : Opens (Vec n)}

private lemma inner_kInvOp_add_left (K : PermeabilityTensor n Ω)
    (u₁ u₂ v : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n)))) :
    ⟪K.kInvOp (u₁ + u₂), v⟫_ℝ = ⟪K.kInvOp u₁, v⟫_ℝ + ⟪K.kInvOp u₂, v⟫_ℝ := by
  have hint : ∀ w : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))),
      IntegrableOn (fun x ↦ ⟪K.invApply x (w x), v x⟫_ℝ) (Ω : Set (Vec n)) volume := fun w ↦
    (L2.integrable_inner (𝕜 := ℝ) (K.kInvOp w) v).congr
      (by filter_upwards [K.kInvOp_coeFn_ae w] with x hx; rw [hx])
  rw [K.kInvOp_inner_eq, K.kInvOp_inner_eq, K.kInvOp_inner_eq, ← integral_add (hint u₁) (hint u₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
  simp only [Pi.add_apply] at hx
  rw [hx, K.invApply_add, inner_add_left]

private lemma young_eps_two_mul {a b eps : ℝ} (heps : 0 < eps) :
    2 * a * b ≤ (1 / eps) * a ^ 2 + eps * b ^ 2 := by
  have hsq : 0 ≤ (a - eps * b) ^ 2 := sq_nonneg _
  have hexp : (1 / eps) * a ^ 2 + eps * b ^ 2 - 2 * a * b =
      (a - eps * b) ^ 2 / eps := by
    field_simp [heps.ne']
    ring
  have hpos : 0 ≤ (a - eps * b) ^ 2 / eps := div_nonneg hsq heps.le
  linarith

private lemma theta_combo_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ℝ) (d1 d0 pi1 pi0 uh1 uh0 wA : H)
    (h1 : ⟪d1 - pi1, wA⟫_ℝ = 0) (h0 : ⟪d0 - pi0, wA⟫_ℝ = 0) :
    ⟪((1 / 2 : ℝ) * (1 + θ)) • d1 + ((1 / 2 : ℝ) * (1 - θ)) • d0 -
        (((1 / 2 : ℝ) * (1 + θ)) • uh1 + ((1 / 2 : ℝ) * (1 - θ)) • uh0), wA⟫_ℝ =
      ⟪((1 / 2 : ℝ) * (1 + θ)) • (pi1 - uh1) +
        ((1 / 2 : ℝ) * (1 - θ)) • (pi0 - uh0), wA⟫_ℝ := by
  have hdiff : (((1 / 2 : ℝ) * (1 + θ)) • d1 + ((1 / 2 : ℝ) * (1 - θ)) • d0 -
        (((1 / 2 : ℝ) * (1 + θ)) • uh1 + ((1 / 2 : ℝ) * (1 - θ)) • uh0)) -
      (((1 / 2 : ℝ) * (1 + θ)) • (pi1 - uh1) + ((1 / 2 : ℝ) * (1 - θ)) • (pi0 - uh0)) =
      ((1 / 2 : ℝ) * (1 + θ)) • (d1 - pi1) + ((1 / 2 : ℝ) * (1 - θ)) • (d0 - pi0) := by
    module
  have hzero : ⟪(((1 / 2 : ℝ) * (1 + θ)) • d1 + ((1 / 2 : ℝ) * (1 - θ)) • d0 -
        (((1 / 2 : ℝ) * (1 + θ)) • uh1 + ((1 / 2 : ℝ) * (1 - θ)) • uh0)) -
      (((1 / 2 : ℝ) * (1 + θ)) • (pi1 - uh1) +
        ((1 / 2 : ℝ) * (1 - θ)) • (pi0 - uh0)), wA⟫_ℝ = 0 := by
    rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h0]
    ring
  rw [inner_sub_left] at hzero
  linarith

private lemma sub_sub_split {G : Type*} [AddCommGroup G] (a b c d e f : G) :
    (a - c) - (b - d) = ((a - e) - (b - f)) + ((e - c) - (f - d)) := by
  abel

private lemma theta_sub_split {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (θ : ℝ) (a₁ a₀ b₁ b₀ c₁ c₀ : G) :
    (((1 / 2 : ℝ) * (1 + θ)) • a₁ + ((1 / 2 : ℝ) * (1 - θ)) • a₀) -
      (((1 / 2 : ℝ) * (1 + θ)) • c₁ + ((1 / 2 : ℝ) * (1 - θ)) • c₀) =
      (((1 / 2 : ℝ) * (1 + θ)) • (a₁ - b₁) + ((1 / 2 : ℝ) * (1 - θ)) • (a₀ - b₀)) +
        (((1 / 2 : ℝ) * (1 + θ)) • (b₁ - c₁) + ((1 / 2 : ℝ) * (1 - θ)) • (b₀ - c₀)) := by
  module

private lemma energy_algebra_aux
    {m_lhs div_term flux_k_a flux_k_i flux_div_a flux_div_i rhs_m : ℝ}
    (hmass : m_lhs + div_term = rhs_m)
    (hflux : flux_k_i + flux_k_a - flux_div_i - flux_div_a = 0)
    (hsymm : flux_div_a = div_term) :
    m_lhs + flux_k_a = -flux_k_i + flux_div_i + rhs_m := by
  linarith

end Helpers

/-! ### 2. Error Energy Identity (Eq. `(44)`) -/

namespace ThetaDiscreteScheme

variable {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
  {K : PermeabilityTensor n Ω} {T : ℝ} {prob : StrongTransientProblem mesh K T}
  {hT : 0 < T} {θ : ℝ} {N : ℕ} {hN : 0 < N}
  (scheme : ThetaDiscreteScheme prob hT θ N hN)

private lemma hmass_div_eq_aux {k : ℕ} (hk : k < N)
    {wA : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hwA : wA ∈ piecewiseConstantSpace mesh) :
    ⟪thetaEval θ (fun j ↦
          if hj : j ≤ N then
            (prob.u_piecewiseC1 (timeNode T N j)
              (timeNode_mem_Icc hT.le hN hj)).memLp_strongDiv.toLp
              (strongDiv (prob.u (timeNode T N j)))
          else 0) k - enhancedDiv mesh (thetaEval θ scheme.uDof k), wA⟫_ℝ =
      ⟪enhancedDiv mesh
        (thetaEval θ (fun j ↦ piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k),
        wA⟫_ℝ := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  have h1 : ⟪(prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv.toLp
        (strongDiv (prob.u (timeNode T N (k + 1)))) -
      enhancedDiv mesh (piStarDof mesh (prob.u (timeNode T N (k + 1)))), wA⟫_ℝ = 0 := by
    rw [← neg_sub, inner_neg_left,
      inner_enhancedDiv_piStar_sub_div_eq_zero mesh (prob.u_piecewiseC1 _ ht1) hwA, neg_zero]
  have h0 : ⟪(prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv.toLp
        (strongDiv (prob.u (timeNode T N k))) -
      enhancedDiv mesh (piStarDof mesh (prob.u (timeNode T N k))), wA⟫_ℝ = 0 := by
    rw [← neg_sub, inner_neg_left,
      inner_enhancedDiv_piStar_sub_div_eq_zero mesh (prob.u_piecewiseC1 _ ht0) hwA, neg_zero]
  simp only [thetaEval_def, dite_eq_left hk1, dite_eq_left hk0]
  rw [enhancedDiv_add, enhancedDiv_add, enhancedDiv_smul, enhancedDiv_smul,
    enhancedDiv_smul, enhancedDiv_smul, enhancedDiv_sub, enhancedDiv_sub]
  exact theta_combo_inner_eq θ _ _ _ _ _ _ wA h1 h0

private lemma lp_theta_add {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {μ : Measure (Vec n)} (θ : ℝ) (x₁ x₀ y₁ y₀ : Lp E₀ 2 μ) :
    (((1 / 2 : ℝ) * (1 + θ)) • x₁ + ((1 / 2 : ℝ) * (1 - θ)) • x₀) +
      (((1 / 2 : ℝ) * (1 + θ)) • y₁ + ((1 / 2 : ℝ) * (1 - θ)) • y₀) =
      ((1 / 2 : ℝ) * (1 + θ)) • (x₁ + y₁) + ((1 / 2 : ℝ) * (1 - θ)) • (x₀ + y₀) := by
  module

private lemma lp_theta_sub {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {μ : Measure (Vec n)} (θ : ℝ) (x₁ x₀ y₁ y₀ : Lp E₀ 2 μ) :
    (((1 / 2 : ℝ) * (1 + θ)) • x₁ + ((1 / 2 : ℝ) * (1 - θ)) • x₀) -
      (((1 / 2 : ℝ) * (1 + θ)) • y₁ + ((1 / 2 : ℝ) * (1 - θ)) • y₀) =
      ((1 / 2 : ℝ) * (1 + θ)) • (x₁ - y₁) + ((1 / 2 : ℝ) * (1 - θ)) • (x₀ - y₀) := by
  module

private lemma hu_split_aux {k : ℕ} (hk : k < N) :
    thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
      reconstructVelocity mesh (thetaEval θ scheme.uDof k) =
      thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k + thetaEval θ scheme.errAuxU k := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have hrec_uDof : reconstructVelocity mesh (thetaEval θ scheme.uDof k) =
      thetaEval θ scheme.uh k := by
    rw [thetaEval_def, thetaEval_def, uh_def, uh_def]
    rw [reconstructVelocity_add, reconstructVelocity_smul, reconstructVelocity_smul]
  have hu_node : ∀ (j : ℕ) (hj : j ≤ N),
      prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.uh j =
        prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) + scheme.errAuxU j := by
    intro j hj
    refine Eq.trans ?_
      (congrArg (fun x ↦ prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) + x)
        (scheme.errAuxU_eq j).symm)
    rw [StrongTransientProblem.errInterpU_def]
    exact (sub_add_sub_cancel _ _ _).symm
  calc thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
        reconstructVelocity mesh (thetaEval θ scheme.uDof k)
      = thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
        thetaEval θ scheme.uh k := by congr 1
    _ = thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k + thetaEval θ scheme.errAuxU k := by
        simp only [thetaEval_def, dite_eq_left hk1, dite_eq_left hk0]
        rw [lp_theta_sub, hu_node (k + 1) hk1, hu_node k hk0]
        exact (lp_theta_add θ _ _ _ _).symm

private lemma hp_theta_split_aux {k : ℕ} (hk : k < N) :
    thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
      thetaEval θ scheme.ph k =
      thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k + thetaEval θ scheme.errAuxP k := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have hp_node : ∀ (j : ℕ) (hj : j ≤ N),
      prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.ph j =
        prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) + scheme.errAuxP j := by
    intro j hj
    refine Eq.trans ?_
      (congrArg (fun x ↦ prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) + x)
        (scheme.errAuxP_eq hj).symm)
    rw [StrongTransientProblem.errInterpP_def]
    exact (sub_add_sub_cancel _ _ _).symm
  simp only [thetaEval_def, dite_eq_left hk1, dite_eq_left hk0]
  rw [lp_theta_sub, hp_node (k + 1) hk1, hp_node k hk0]
  exact (lp_theta_add θ _ _ _ _).symm

private lemma rec_thetaEval_errAuxU_aux (k : ℕ) :
    reconstructVelocity mesh
        (thetaEval θ (fun j ↦ piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k) =
      thetaEval θ scheme.errAuxU k := by
  rw [thetaEval_def θ _ k, thetaEval_def θ scheme.errAuxU k,
    errAuxU_def scheme (k + 1), errAuxU_def scheme k]
  rw [reconstructVelocity_add, reconstructVelocity_smul, reconstructVelocity_smul]

private lemma p_step_split_aux {k : ℕ} (hk : k < N) :
    (prob.pL2 (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)) -
        scheme.ph (k + 1)) -
      (prob.pL2 (timeNode T N k) (timeNode_mem_Icc hT.le hN hk.le) - scheme.ph k) =
      (prob.errInterpP (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)) -
        prob.errInterpP (timeNode T N k) (timeNode_mem_Icc hT.le hN hk.le)) +
        (scheme.errAuxP (k + 1) - scheme.errAuxP k) := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  rw [scheme.errAuxP_eq hk1, scheme.errAuxP_eq hk0,
    StrongTransientProblem.errInterpP_def prob (timeNode T N (k + 1)) ht1,
    StrongTransientProblem.errInterpP_def prob (timeNode T N k) ht0]
  exact sub_sub_split (prob.pL2 _ ht1) (prob.pL2 _ ht0) (scheme.ph (k + 1))
    (scheme.ph k) (prob.pHat _ ht1) (prob.pHat _ ht0)

/-- Discrete error energy identity (`arXiv:1812.04809v1`, Equation `(44)`):
`((E_p^{A, k+1} - E_p^{A, k}) / Δt, E_p^{A, k, θ})_Ω + (K⁻¹ E_u^{A, k, θ}, E_u^{A, k, θ})_Ω
  = -(K⁻¹ E_u^{I, k, θ}, E_u^{A, k, θ})_Ω + (E_p^{I, k, θ}, ∇ · E_u^{A, k, θ})_Ω
    + (ρ^{p, k, θ}, E_p^{A, k, θ})_Ω`. -/
theorem error_energy_identity {k : ℕ} (hk : k < N) :
    ⟪(1 / timeStep T N) • (scheme.errAuxP (k + 1) - scheme.errAuxP k),
        thetaEval θ scheme.errAuxP k⟫_ℝ +
      ⟪K.kInvOp (thetaEval θ scheme.errAuxU k), thetaEval θ scheme.errAuxU k⟫_ℝ =
      -⟪K.kInvOp (thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k), thetaEval θ scheme.errAuxU k⟫_ℝ +
      ⟪thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k,
        enhancedDiv mesh (thetaEval θ (fun j ↦
          piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k)⟫_ℝ +
      ⟪timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk,
        thetaEval θ scheme.errAuxP k⟫_ℝ := by
  have hwA := scheme.thetaEval_errAuxP_mem hk
  have hαA := scheme.thetaEval_errAuxU_conforming hk
  have hmass := scheme.discrete_error_mass_eq hk hwA
  have hflux := scheme.discrete_error_flux_eq hk hαA
  have hmass_p : ⟪(1 / timeStep T N) •
        ((prob.pL2 (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)) -
            scheme.ph (k + 1)) -
          (prob.pL2 (timeNode T N k) (timeNode_mem_Icc hT.le hN hk.le) - scheme.ph k)),
        thetaEval θ scheme.errAuxP k⟫_ℝ =
      ⟪(1 / timeStep T N) • (scheme.errAuxP (k + 1) - scheme.errAuxP k),
        thetaEval θ scheme.errAuxP k⟫_ℝ := by
    rw [scheme.p_step_split_aux hk, smul_add, inner_add_left,
      time_diff_errInterpP_inner_eq_zero prob hT hN hk hwA, zero_add]
  rw [hmass_p, scheme.hmass_div_eq_aux hk hwA] at hmass
  have hflux1 := hflux
  rw [scheme.hu_split_aux hk, scheme.rec_thetaEval_errAuxU_aux k,
    scheme.hp_theta_split_aux hk] at hflux1
  rw [inner_kInvOp_add_left, inner_add_left, ← sub_sub] at hflux1
  exact energy_algebra_aux hmass hflux1 (real_inner_comm _ _)

/-! ### 3. Stepwise Bounds on $\mathbb{T}_1$, $\mathbb{T}_2$, and $\mathbb{T}_3$ -/

/-- Stepwise bound for $\mathbb{T}_1 = -2 (\mathbf{K}^{-1} E_{\mathbf{u}}^{I, k, \theta},
E_{\mathbf{u}}^{A, k, \theta})_\Omega$ (`arXiv:1812.04809v1`, lines 573–576). -/
theorem bound_T1_step {eps : ℝ} (heps : 0 < eps)
    (eI eA : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n)))) :
    -2 * ⟪K.kInvOp eI, eA⟫_ℝ ≤ (1 / (eps * K.kMin ^ 2)) * ‖eI‖ ^ 2 + eps * ‖eA‖ ^ 2 := by
  have hcs : -⟪K.kInvOp eI, eA⟫_ℝ ≤ ‖K.kInvOp eI‖ * ‖eA‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hk : ‖K.kInvOp eI‖ * ‖eA‖ ≤ (K.kMin⁻¹ * ‖eI‖) * ‖eA‖ :=
    mul_le_mul_of_nonneg_right (K.norm_kInvOp_le eI) (norm_nonneg eA)
  have hy : 2 * (K.kMin⁻¹ * ‖eI‖) * ‖eA‖ ≤
      (1 / eps) * (K.kMin⁻¹ * ‖eI‖) ^ 2 + eps * ‖eA‖ ^ 2 :=
    young_eps_two_mul heps
  have hcoeff : (1 / eps) * (K.kMin⁻¹ * ‖eI‖) ^ 2 = (1 / (eps * K.kMin ^ 2)) * ‖eI‖ ^ 2 := by
    field_simp [heps.ne', K.kMin_pos.ne']
  linarith

/-- Stepwise bound for $\mathbb{T}_2 = 2 (\rho^{p, k, \theta}, E_p^{A, k, \theta})_\Omega$
(`arXiv:1812.04809v1`, lines 578–581). -/
theorem bound_T2_step {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ρ : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))))
    (eA : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) (k : ℕ) :
    2 * ⟪ρ, thetaEval θ eA k⟫_ℝ ≤ ‖ρ‖ ^ 2 + 2 * (‖eA (k + 1)‖ ^ 2 + ‖eA k‖ ^ 2) := by
  have hcs : ⟪ρ, thetaEval θ eA k⟫_ℝ ≤ ‖ρ‖ * ‖thetaEval θ eA k‖ := real_inner_le_norm _ _
  have hy : 2 * ‖ρ‖ * ‖thetaEval θ eA k‖ ≤ ‖ρ‖ ^ 2 + ‖thetaEval θ eA k‖ ^ 2 := by
    nlinarith [sq_nonneg (‖ρ‖ - ‖thetaEval θ eA k‖)]
  have hth := thetaEval_norm_sq_le hθ0 hθ1 eA k
  linarith

private lemma inner_errInterpP_enhancedDiv_eq_interfaceStrip {k : ℕ} (hk : k < N)
    (αA : FluxDof mesh) :
    ⟪thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k, enhancedDiv mesh αA⟫_ℝ =
      ∫ x in mesh.interfaceStrip,
        (thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k) x * (enhancedDiv mesh αA) x := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  have htheta_eq : thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k =
      ((1 / 2 : ℝ) * (1 + θ)) • prob.errInterpP (timeNode T N (k + 1)) ht1 +
        ((1 / 2 : ℝ) * (1 - θ)) • prob.errInterpP (timeNode T N k) ht0 := by
    rw [thetaEval_def, dite_eq_left hk1, dite_eq_left hk0]
  rw [htheta_eq]
  set eI := ((1 / 2 : ℝ) * (1 + θ)) • prob.errInterpP (timeNode T N (k + 1)) ht1 +
    ((1 / 2 : ℝ) * (1 - θ)) • prob.errInterpP (timeNode T N k) ht0
  have hsub_strip : mesh.interfaceStrip ⊆ (Ω : Set (Vec n)) := by
    rw [EnhancedMesh.interfaceStrip_def]
    exact Set.iUnion_subset fun T_el ↦
      Set.iUnion_subset fun _ ↦ SetLike.coe_subset_coe.mpr (mesh.cell_subset T_el)
  have hmeas_strip : MeasurableSet mesh.interfaceStrip := by
    rw [EnhancedMesh.interfaceStrip_def]
    exact MeasurableSet.iUnion fun T_el ↦
      MeasurableSet.iUnion fun _ ↦ (mesh.cell T_el).openSet.isOpen.measurableSet
  have hmeas_ext : MeasurableSet ((Ω : Set (Vec n)) \ mesh.interfaceStrip) :=
    Ω.isOpen.measurableSet.diff hmeas_strip
  have hext_zero_j : ∀ (j : ℕ) (hj : j ≤ N),
      ∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
        (prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)) x *
          (enhancedDiv mesh αA) x = 0 := by
    intro j hj
    have hpt_ae : (prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) : Vec n → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Vec n))]
        fun x ↦ prob.p (timeNode T N j) x -
          (pressureProjVal mesh
            ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
              (prob.p (timeNode T N j)))) x := by
      rw [StrongTransientProblem.errInterpP_def, StrongTransientProblem.pHat_def,
        StrongTransientProblem.pL2_def]
      filter_upwards [Lp.coeFn_sub
        ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
          (prob.p (timeNode T N j)))
        (pressureProjVal mesh
          ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
            (prob.p (timeNode T N j)))),
        (prob.p_piecewiseC1 (timeNode T N j)
          (timeNode_mem_Icc hT.le hN hj)).memLp.coeFn_toLp] with x h1 h2
      simp only [Pi.sub_apply] at h1
      rw [h1, h2]
    have hcongr : (∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
        (prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)) x *
          (enhancedDiv mesh αA) x) =
        ∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
          (prob.p (timeNode T N j) x -
            (pressureProjVal mesh
              ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
                (prob.p (timeNode T N j)))) x) * (enhancedDiv mesh αA) x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hpt_ae] with x hx
      rw [hx]
    rw [hcongr]
    exact inner_pressure_sub_proj_enhancedDiv_exterior_eq_zero mesh
      (prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)) αA
  have hint1 : IntegrableOn (fun x ↦
        (prob.errInterpP (timeNode T N (k + 1)) ht1) x * (enhancedDiv mesh αA) x)
      ((Ω : Set (Vec n)) \ mesh.interfaceStrip) volume :=
    IntegrableOn.mono_set ((Lp.memLp (prob.errInterpP (timeNode T N (k + 1)) ht1)).integrable_mul
      (Lp.memLp (enhancedDiv mesh αA))) sdiff_subset
  have hint0 : IntegrableOn (fun x ↦
        (prob.errInterpP (timeNode T N k) ht0) x * (enhancedDiv mesh αA) x)
      ((Ω : Set (Vec n)) \ mesh.interfaceStrip) volume :=
    IntegrableOn.mono_set ((Lp.memLp (prob.errInterpP (timeNode T N k) ht0)).integrable_mul
      (Lp.memLp (enhancedDiv mesh αA))) sdiff_subset
  have hext_zero : ∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
      eI x * (enhancedDiv mesh αA) x = 0 := by
    have hcongr : (∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
          eI x * (enhancedDiv mesh αA) x) =
        ∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
          (((1 / 2 : ℝ) * (1 + θ)) *
              ((prob.errInterpP (timeNode T N (k + 1)) ht1) x * (enhancedDiv mesh αA) x) +
            ((1 / 2 : ℝ) * (1 - θ)) *
              ((prob.errInterpP (timeNode T N k) ht0) x * (enhancedDiv mesh αA) x)) := by
      refine integral_congr_ae ?_
      have hae : (eI : Vec n → ℝ) =ᵐ[volume.restrict (Ω : Set (Vec n))]
          fun x ↦ ((1 / 2 : ℝ) * (1 + θ)) * (prob.errInterpP (timeNode T N (k + 1)) ht1) x +
            ((1 / 2 : ℝ) * (1 - θ)) * (prob.errInterpP (timeNode T N k) ht0) x := by
        dsimp only [eI]
        filter_upwards [Lp.coeFn_add
          (((1 / 2 : ℝ) * (1 + θ)) • prob.errInterpP (timeNode T N (k + 1)) ht1)
          (((1 / 2 : ℝ) * (1 - θ)) • prob.errInterpP (timeNode T N k) ht0),
          Lp.coeFn_smul ((1 / 2 : ℝ) * (1 + θ)) (prob.errInterpP (timeNode T N (k + 1)) ht1),
          Lp.coeFn_smul ((1 / 2 : ℝ) * (1 - θ)) (prob.errInterpP (timeNode T N k) ht0)] with
          x ha hs1 hs0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs0
        rw [ha, hs1, hs0]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hae] with x hx
      rw [hx]
      ring
    rw [hcongr]
    have hadd_int : (∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
          (((1 / 2 : ℝ) * (1 + θ)) *
              ((prob.errInterpP (timeNode T N (k + 1)) ht1) x * (enhancedDiv mesh αA) x) +
            ((1 / 2 : ℝ) * (1 - θ)) *
              ((prob.errInterpP (timeNode T N k) ht0) x * (enhancedDiv mesh αA) x))) =
        (∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
          ((1 / 2 : ℝ) * (1 + θ)) *
            ((prob.errInterpP (timeNode T N (k + 1)) ht1) x * (enhancedDiv mesh αA) x)) +
        (∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip,
          ((1 / 2 : ℝ) * (1 - θ)) *
            ((prob.errInterpP (timeNode T N k) ht0) x * (enhancedDiv mesh αA) x)) :=
      integral_add (hint1.const_mul _) (hint0.const_mul _)
    rw [hadd_int, integral_const_mul, integral_const_mul,
      hext_zero_j (k + 1) hk1, hext_zero_j k hk0]
    ring
  have hintΩ := ((Lp.memLp eI).integrable_mul (Lp.memLp (enhancedDiv mesh αA)))
  have hunion : mesh.interfaceStrip ∪ ((Ω : Set (Vec n)) \ mesh.interfaceStrip) =
      (Ω : Set (Vec n)) := union_sdiff_cancel hsub_strip
  rw [L2.inner_def]
  have hcongrΩ : (∫ x in (Ω : Set (Vec n)), ⟪eI x, (enhancedDiv mesh αA) x⟫_ℝ) =
      ∫ x in (Ω : Set (Vec n)), eI x * (enhancedDiv mesh αA) x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hunion_int : (∫ x in (Ω : Set (Vec n)), eI x * (enhancedDiv mesh αA) x) =
      (∫ x in mesh.interfaceStrip, eI x * (enhancedDiv mesh αA) x) +
      (∫ x in (Ω : Set (Vec n)) \ mesh.interfaceStrip, eI x * (enhancedDiv mesh αA) x) := by
    let prodFun : Vec n → ℝ := fun x ↦ eI x * (enhancedDiv mesh αA) x
    have hsu := setIntegral_union (μ := volume) (f := prodFun)
      disjoint_sdiff_self_right hmeas_ext
      (IntegrableOn.mono_set hintΩ hsub_strip) (IntegrableOn.mono_set hintΩ sdiff_subset)
    rwa [hunion] at hsu
  rw [hcongrΩ, hunion_int, hext_zero, add_zero]

private lemma errInterpP_theta_interfaceStrip_sq_le {Mp : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    {k : ℕ} (hk : k < N) :
    ∫ x in mesh.interfaceStrip,
      (thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k) x ^ 2 ≤
      4 * mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * Mp ^ 2 := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  have htheta_eq : thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k =
      ((1 / 2 : ℝ) * (1 + θ)) • prob.errInterpP (timeNode T N (k + 1)) ht1 +
        ((1 / 2 : ℝ) * (1 - θ)) • prob.errInterpP (timeNode T N k) ht0 := by
    rw [thetaEval_def, dite_eq_left hk1, dite_eq_left hk0]
  rw [htheta_eq]
  set eI := ((1 / 2 : ℝ) * (1 + θ)) • prob.errInterpP (timeNode T N (k + 1)) ht1 +
    ((1 / 2 : ℝ) * (1 - θ)) • prob.errInterpP (timeNode T N k) ht0
  have hsub_strip : mesh.interfaceStrip ⊆ (Ω : Set (Vec n)) := by
    rw [EnhancedMesh.interfaceStrip_def]
    exact Set.iUnion_subset fun T_el ↦
      Set.iUnion_subset fun _ ↦ SetLike.coe_subset_coe.mpr (mesh.cell_subset T_el)
  have hint1 : IntegrableOn (fun x ↦ (prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2)
      mesh.interfaceStrip volume :=
    (IntegrableOn.mono_set
      (Lp.memLp (prob.errInterpP (timeNode T N (k + 1)) ht1)).norm.integrable_sq
      hsub_strip).congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hint0 : IntegrableOn (fun x ↦ (prob.errInterpP (timeNode T N k) ht0) x ^ 2)
      mesh.interfaceStrip volume :=
    (IntegrableOn.mono_set
      (Lp.memLp (prob.errInterpP (timeNode T N k) ht0)).norm.integrable_sq
      hsub_strip).congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hw1_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 + θ) := by linarith
  have hw1_le : (1 / 2 : ℝ) * (1 + θ) ≤ 1 := by linarith
  have hw0_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 - θ) := by linarith
  have hw0_le : (1 / 2 : ℝ) * (1 - θ) ≤ 1 := by linarith
  have hae : ∀ᵐ x ∂volume.restrict mesh.interfaceStrip,
      eI x ^ 2 ≤
      2 * ((prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2 +
        (prob.errInterpP (timeNode T N k) ht0) x ^ 2) := by
    have haeΩ : (eI : Vec n → ℝ) =ᵐ[volume.restrict (Ω : Set (Vec n))]
        fun x ↦ ((1 / 2 : ℝ) * (1 + θ)) * (prob.errInterpP (timeNode T N (k + 1)) ht1) x +
          ((1 / 2 : ℝ) * (1 - θ)) * (prob.errInterpP (timeNode T N k) ht0) x := by
      dsimp only [eI]
      filter_upwards [Lp.coeFn_add
        (((1 / 2 : ℝ) * (1 + θ)) • prob.errInterpP (timeNode T N (k + 1)) ht1)
        (((1 / 2 : ℝ) * (1 - θ)) • prob.errInterpP (timeNode T N k) ht0),
        Lp.coeFn_smul ((1 / 2 : ℝ) * (1 + θ)) (prob.errInterpP (timeNode T N (k + 1)) ht1),
        Lp.coeFn_smul ((1 / 2 : ℝ) * (1 - θ)) (prob.errInterpP (timeNode T N k) ht0)] with
        x ha hs1 hs0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs0
      rw [ha, hs1, hs0]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_strip haeΩ] with x hx
    rw [hx]
    have hsq1 : (((1 / 2 : ℝ) * (1 + θ)) * (prob.errInterpP (timeNode T N (k + 1)) ht1) x) ^ 2 ≤
        (prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hsq0 : (((1 / 2 : ℝ) * (1 - θ)) * (prob.errInterpP (timeNode T N k) ht0) x) ^ 2 ≤
        (prob.errInterpP (timeNode T N k) ht0) x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    nlinarith [sq_nonneg (((1 / 2 : ℝ) * (1 + θ)) * (prob.errInterpP (timeNode T N (k + 1)) ht1) x -
      ((1 / 2 : ℝ) * (1 - θ)) * (prob.errInterpP (timeNode T N k) ht0) x)]
  have hmono := integral_mono_ae
    ((IntegrableOn.mono_set (Lp.memLp eI).norm.integrable_sq hsub_strip).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs]))
    ((hint1.add hint0).const_mul 2) hae
  have hadd_int : (∫ x in mesh.interfaceStrip,
        ((prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2 +
          (prob.errInterpP (timeNode T N k) ht0) x ^ 2)) =
      (∫ x in mesh.interfaceStrip, (prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2) +
      (∫ x in mesh.interfaceStrip, (prob.errInterpP (timeNode T N k) ht0) x ^ 2) :=
    integral_add hint1 hint0
  rw [integral_const_mul] at hmono
  change ∫ x in mesh.interfaceStrip, eI x ^ 2 ≤
    2 * ∫ x in mesh.interfaceStrip,
      ((prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2 +
        (prob.errInterpP (timeNode T N k) ht0) x ^ 2) at hmono
  rw [hadd_int] at hmono
  have hb_j : ∀ (j : ℕ) (hj : j ≤ N),
      ∫ x in mesh.interfaceStrip,
        (prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)) x ^ 2 ≤
        mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * Mp ^ 2 := by
    intro j hj
    have hpt_ae : (prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) : Vec n → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Vec n))]
        fun x ↦ prob.p (timeNode T N j) x -
          (pressureProjVal mesh
            ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
              (prob.p (timeNode T N j)))) x := by
      rw [StrongTransientProblem.errInterpP_def, StrongTransientProblem.pHat_def,
        StrongTransientProblem.pL2_def]
      filter_upwards [Lp.coeFn_sub
        ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
          (prob.p (timeNode T N j)))
        (pressureProjVal mesh
          ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
            (prob.p (timeNode T N j)))),
        (prob.p_piecewiseC1 (timeNode T N j)
          (timeNode_mem_Icc hT.le hN hj)).memLp.coeFn_toLp] with x h1' h2'
      simp only [Pi.sub_apply] at h1'
      rw [h1', h2']
    have hcongr : (∫ x in mesh.interfaceStrip,
        (prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)) x ^ 2) =
        ∫ x in mesh.interfaceStrip,
          ‖prob.p (timeNode T N j) x -
            (pressureProjVal mesh
              ((prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp.toLp
                (prob.p (timeNode T N j)))) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_strip hpt_ae] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    exact pressureProjVal_sub_interfaceStrip_le_of_grad_bound mesh
      (prob.p_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)) (hMp j hj)
  calc ∫ x in mesh.interfaceStrip, eI x ^ 2
      ≤ 2 * ((∫ x in mesh.interfaceStrip,
            (prob.errInterpP (timeNode T N (k + 1)) ht1) x ^ 2) +
          (∫ x in mesh.interfaceStrip,
            (prob.errInterpP (timeNode T N k) ht0) x ^ 2)) := hmono
    _ ≤ 2 * (mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * Mp ^ 2 +
          mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * Mp ^ 2) := by
        gcongr
        · exact hb_j (k + 1) hk1
        · exact hb_j k hk0
    _ = 4 * mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * Mp ^ 2 := by ring

private lemma enhancedDiv_interfaceStrip_sq_le {γ σ : ℝ} (hqu : mesh.IsQuasiUniform γ σ)
    (k : ℕ) :
    ∫ x in mesh.interfaceStrip,
      (enhancedDiv mesh (thetaEval θ (fun j ↦
        piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k)) x ^ 2 ≤
      12 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * mesh.meshSize⁻¹ ^ 2 *
        ‖thetaEval θ scheme.errAuxU k‖ ^ 2 := by
  have hsub_strip : mesh.interfaceStrip ⊆ (Ω : Set (Vec n)) := by
    rw [EnhancedMesh.interfaceStrip_def]
    exact Set.iUnion_subset fun T_el ↦
      Set.iUnion_subset fun _ ↦ SetLike.coe_subset_coe.mpr (mesh.cell_subset T_el)
  generalize hα : thetaEval θ (fun j ↦
    piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k = αA
  have hintΩ : IntegrableOn (fun x ↦ (enhancedDiv mesh αA) x ^ 2)
      (Ω : Set (Vec n)) volume :=
    (Lp.memLp (enhancedDiv mesh αA)).norm.integrable_sq.congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hleΩ : ∫ x in mesh.interfaceStrip, (enhancedDiv mesh αA) x ^ 2 ≤
      ∫ x in (Ω : Set (Vec n)), (enhancedDiv mesh αA) x ^ 2 :=
    setIntegral_mono_set hintΩ (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_strip.eventuallySubset
  have hnormΩ : ∫ x in (Ω : Set (Vec n)), (enhancedDiv mesh αA) x ^ 2 =
      ‖enhancedDiv mesh αA‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hinv := norm_enhancedDiv_le mesh hqu αA
  have hrec_αA : reconstructVelocity mesh αA = thetaEval θ scheme.errAuxU k := by
    rw [← hα]
    rw [thetaEval_def, thetaEval_def, errAuxU_def, errAuxU_def]
    rw [reconstructVelocity_add, reconstructVelocity_smul, reconstructVelocity_smul]
  rw [hrec_αA] at hinv
  have hinv_sq : ‖enhancedDiv mesh αA‖ ^ 2 ≤
      (Real.sqrt (12 * (n + 1 : ℝ)) * σ * γ * mesh.meshSize⁻¹ *
        ‖thetaEval θ scheme.errAuxU k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hinv 2
  have hsq12 : Real.sqrt (12 * (n + 1 : ℝ)) ^ 2 = 12 * (n + 1 : ℝ) :=
    Real.sq_sqrt (by positivity)
  have h2 : σ ^ 2 * γ ^ 2 ≤ (σ ^ 2 + 1) * (γ ^ 2 + 1) := by
    nlinarith [sq_nonneg σ, sq_nonneg γ]
  calc ∫ x in mesh.interfaceStrip, (enhancedDiv mesh αA) x ^ 2
      ≤ ∫ x in (Ω : Set (Vec n)), (enhancedDiv mesh αA) x ^ 2 := hleΩ
    _ = ‖enhancedDiv mesh αA‖ ^ 2 := hnormΩ
    _ ≤ (Real.sqrt (12 * (n + 1 : ℝ)) * σ * γ * mesh.meshSize⁻¹ *
          ‖thetaEval θ scheme.errAuxU k‖) ^ 2 := hinv_sq
    _ = (Real.sqrt (12 * (n + 1 : ℝ)) ^ 2 * mesh.meshSize⁻¹ ^ 2 *
          ‖thetaEval θ scheme.errAuxU k‖ ^ 2) * (σ ^ 2 * γ ^ 2) := by ring
    _ = (12 * (n + 1 : ℝ) * mesh.meshSize⁻¹ ^ 2 *
          ‖thetaEval θ scheme.errAuxU k‖ ^ 2) * (σ ^ 2 * γ ^ 2) := by rw [hsq12]
    _ ≤ (12 * (n + 1 : ℝ) * mesh.meshSize⁻¹ ^ 2 *
          ‖thetaEval θ scheme.errAuxU k‖ ^ 2) * ((σ ^ 2 + 1) * (γ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 12 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * mesh.meshSize⁻¹ ^ 2 *
          ‖thetaEval θ scheme.errAuxU k‖ ^ 2 := by ring

/-- Interface-strip reduction and inverse estimate for $\mathbb{T}_3$
(`arXiv:1812.04809v1`, Equation `(46)` and Remark 1, lines 596–609). -/
theorem bound_T3_step {γ σ eps Mp : ℝ} (hqu : mesh.IsQuasiUniform γ σ)
    (heps : 0 < eps) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    {k : ℕ} (hk : k < N) :
    2 * ⟪thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k,
        enhancedDiv mesh (thetaEval θ (fun j ↦
          piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k)⟫_ℝ ≤
      ((48 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) / eps) *
          mesh.interfaceStripMeasure * Mp ^ 2 +
        eps * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 := by
  have hsub_strip : mesh.interfaceStrip ⊆ (Ω : Set (Vec n)) := by
    rw [EnhancedMesh.interfaceStrip_def]
    exact Set.iUnion_subset fun T_el ↦
      Set.iUnion_subset fun _ ↦ SetLike.coe_subset_coe.mpr (mesh.cell_subset T_el)
  have hmeas_strip : MeasurableSet mesh.interfaceStrip := by
    rw [EnhancedMesh.interfaceStrip_def]
    exact MeasurableSet.iUnion fun T_el ↦
      MeasurableSet.iUnion fun _ ↦ (mesh.cell T_el).openSet.isOpen.measurableSet
  have hsplit := inner_errInterpP_enhancedDiv_eq_interfaceStrip
    (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk
    (thetaEval θ (fun j ↦ piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k)
  have hp_sq := errInterpP_theta_interfaceStrip_sq_le
    (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hθ0 hθ1 hMp hk
  have hdiv_sq := scheme.enhancedDiv_interfaceStrip_sq_le hqu k
  generalize heI : thetaEval θ (fun j ↦
    if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
    else 0) k = eI_theta at hsplit hp_sq ⊢
  generalize hα : thetaEval θ (fun j ↦
    piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k = αA at hsplit hdiv_sq ⊢
  have hCinv_pos :
      0 < 12 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * mesh.meshSize⁻¹ ^ 2 := by
    have hh : 0 < mesh.meshSize⁻¹ := inv_pos.mpr mesh.meshSize_pos
    positivity
  generalize hδ_def :
    eps / (12 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * mesh.meshSize⁻¹ ^ 2) = δ
  have hδ_pos : 0 < δ := by rw [← hδ_def]; exact div_pos heps hCinv_pos
  have hint_prod : IntegrableOn (fun x ↦ eI_theta x * (enhancedDiv mesh αA) x)
      mesh.interfaceStrip volume :=
    IntegrableOn.mono_set ((Lp.memLp eI_theta).integrable_mul (Lp.memLp (enhancedDiv mesh αA)))
      hsub_strip
  have hint_sq1 : IntegrableOn (fun x ↦ eI_theta x ^ 2) mesh.interfaceStrip volume :=
    (IntegrableOn.mono_set (Lp.memLp eI_theta).norm.integrable_sq hsub_strip).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hint_sq2 : IntegrableOn (fun x ↦ (enhancedDiv mesh αA) x ^ 2) mesh.interfaceStrip volume :=
    (IntegrableOn.mono_set (Lp.memLp (enhancedDiv mesh αA)).norm.integrable_sq hsub_strip).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hy_pt : ∀ x ∈ mesh.interfaceStrip,
      2 * (eI_theta x * (enhancedDiv mesh αA) x) ≤
        (1 / δ) * eI_theta x ^ 2 + δ * (enhancedDiv mesh αA) x ^ 2 := fun x _ ↦ by
    have h := young_eps_two_mul (a := eI_theta x) (b := (enhancedDiv mesh αA) x) hδ_pos
    linarith
  have hy_int := setIntegral_mono_on (hint_prod.const_mul 2)
    ((hint_sq1.const_mul (1 / δ)).add (hint_sq2.const_mul δ)) hmeas_strip hy_pt
  have hadd_y : (∫ x in mesh.interfaceStrip,
        ((1 / δ) * eI_theta x ^ 2 + δ * (enhancedDiv mesh αA) x ^ 2)) =
      (∫ x in mesh.interfaceStrip, (1 / δ) * eI_theta x ^ 2) +
        (∫ x in mesh.interfaceStrip, δ * (enhancedDiv mesh αA) x ^ 2) :=
    integral_add (hint_sq1.const_mul _) (hint_sq2.const_mul _)
  rw [integral_const_mul] at hy_int
  change 2 * ∫ x in mesh.interfaceStrip, eI_theta x * (enhancedDiv mesh αA) x ≤
    ∫ x in mesh.interfaceStrip, ((1 / δ) * eI_theta x ^ 2 + δ * (enhancedDiv mesh αA) x ^ 2)
    at hy_int
  rw [hadd_y, integral_const_mul, integral_const_mul] at hy_int
  have hterm1 : (1 / δ) * ∫ x in mesh.interfaceStrip, eI_theta x ^ 2 ≤
      ((48 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) / eps) *
        mesh.interfaceStripMeasure * Mp ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hp_sq (one_div_nonneg.mpr hδ_pos.le)
    have hsimp : (1 / δ) * (4 * mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * Mp ^ 2) =
        ((48 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) / eps) *
          mesh.interfaceStripMeasure * Mp ^ 2 := by
      have hh : mesh.meshSize ≠ 0 := mesh.meshSize_pos.ne'
      rw [← hδ_def]
      field_simp [heps.ne', hh]
      ring
    linarith
  have hterm2 : δ * ∫ x in mesh.interfaceStrip, (enhancedDiv mesh αA) x ^ 2 ≤
      eps * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_sq hδ_pos.le
    have hsimp : δ * (12 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * mesh.meshSize⁻¹ ^ 2 *
          ‖thetaEval θ scheme.errAuxU k‖ ^ 2) = eps * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 := by
      rw [← hδ_def]
      field_simp [hCinv_pos.ne', mesh.meshSize_pos.ne']
    linarith
  rw [hsplit]
  linarith

end ThetaDiscreteScheme

end Papers.arxiv_1812_04809

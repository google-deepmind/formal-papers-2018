module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Sh. Ilyasov, N. F. Valeev, "On an
   inverse spectral problem and a generalized Sturm's nodal theorem for nonlinear boundary value
   problems", arXiv:1809.00229, https://arxiv.org/abs/1809.00229. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.PruferCore
public import Papers.arxiv_1809_00229.Defs

import PaperLib.Analysis.SturmLiouville.Basic
import PaperLib.Analysis.SturmLiouville.Perturbation
import PaperLib.Analysis.SturmLiouville.Witnesses
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.LocalExtr
import Papers.arxiv_1809_00229.NodalNonexistence
import Papers.arxiv_1809_00229.Preliminaries
import Papers.arxiv_1809_00229.SpectralMinimization
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Main Theorems and Generalized Sturm's Nodal Theorem (`arXiv:1809.00229`)

Formalizes Theorem 1 (`(1°)–(3°)`), Corollary 1 (`(1°)–(3°)`), and concrete intended-domain
non-vacuity and boundary-space sharpness witnesses on `(0, π)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1809_00229.thm1_lagrange_of_min`,
  `Papers.arxiv_1809_00229.thm1_part2_and_part3`, `Papers.arxiv_1809_00229.thm1`: full
  Theorem 1 (`P(k)` minimization, Lagrange multiplier representation `q̂ = q₀ - δ û_δ²` a.e. for
  `(NP_δ)`, and exact interior root count `k - 1` for every `k ≥ 1` and `λ ∈ ℝ`).
* `Papers.arxiv_1809_00229.cor1_part1`, `Papers.arxiv_1809_00229.cor1_part2`,
  `Papers.arxiv_1809_00229.cor1_part3`, `Papers.arxiv_1809_00229.cor1`: generalized Sturm's
  nodal theorem (Corollary 1) for `(NP_1)` and `(NP_{-1})`.
* `Papers.arxiv_1809_00229.dirichlet_joint_nonvacuity_witness`: concrete non-vacuity witness on
  `(0, π)` with `α = 0`, `q₀ = 0`, `k = 2`.
* `Papers.arxiv_1809_00229.neumann_weakSol_not_mem_w1p0`: concrete witness for `α = π / 2`
  showing weak solutions of `(NP_δ)` belong to `EnergySpace Real.pi_pos α α` rather than
  `W^{1,2}_0(0, π)`.

## Source correspondence

* `main.tex` (, L183-201; , L219-231;
  Section 3 proofs, L465-506).

## Formalization Notes

* Separated-boundary domain: weak solutions for `sin α ≠ 0` belong to `V_{α,α}(0, π)` rather than
  `W^{1,2}_0(0, π)` (Remark 3, `L207`; Section 3, `L419`), witnessed by
  `neumann_weakSol_not_mem_w1p0`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_1809_00229

section Theorem1

private lemma energyFunPowLp_two_ne_zero {α : ℝ}
    (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    energyFunPowLp (slEigvec α q k) 2 ≠ 0 := by
  intro h0
  let φ := slEigvec α q k
  have h1 : ‖SturmLiouville.energyValL Real.pi_pos α α φ‖ = 1 :=
    norm_energyValL_slEigvec α q k
  have hsq : ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun φ x ^ 2 = 1 := by
    have hnorm_sq : ‖SturmLiouville.energyValL Real.pi_pos α α φ‖ ^ 2 = 1 := by
      rw [h1, one_pow]
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def] at hnorm_sq
    refine Eq.trans ?_ hnorm_sq
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [energyValL_ae_eq_energyFun φ] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, sq]
  have hae0 : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      energyFun φ x ^ 2 = 0 := by
    filter_upwards [energyFunPowLp_ae φ 2,
      MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))]
      with x hx hz
    rw [← hx, h0, hz, Pi.zero_apply]
  have hint0 : ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun φ x ^ 2 = 0 :=
    MeasureTheory.integral_eq_zero_of_ae hae0
  linarith

/-- Given any minimizer `qHat` of `P(k)` with `λ ≠ λ_k(q₀)`, the Lagrange multiplier rule plus
nodal nonexistence yields `δ = 1` (when `λ < λ_k(q₀)`) or `δ = -1` (when `λ > λ_k(q₀)`) and a
nonzero weak solution `uHat` of `(NP_δ)` with `k - 1` roots in `(0, π)` and
`qHat = q₀ - δ uHat²` a.e. -/
theorem thm1_lagrange_of_min (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hne : lam ≠ slEigval α q₀ k)
    {qHat : SturmLiouville.IntervalL2 0 Real.pi}
    (hmin : IsInverseSpectralMin α q₀ k lam qHat) :
    let δ : ℝ := if lam < slEigval α q₀ k then 1 else -1
    ∃ uHat : SturmLiouville.EnergySpace Real.pi_pos α α,
      uHat ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam δ uHat ∧
      qHat = nonlinearShiftPotential α q₀ δ uHat ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
        qHat x = q₀ x - δ * energyFun uHat x ^ 2) ∧
      SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi (k - 1) := by
  intro δ
  obtain ⟨hqHat_mem, hmin_sq⟩ := (isInverseSpectralMin_iff_sq α q₀ k lam qHat).mp hmin
  rw [mem_spectralLevelSet_iff] at hqHat_mem
  let Q : SturmLiouville.IntervalL2 0 Real.pi → ℝ := fun q ↦ ‖q - q₀‖ ^ 2
  have hminQ : IsMinOn Q {q | slEigval α q k = slEigval α qHat k} qHat := by
    rw [isMinOn_iff]
    intro q hq
    have hq' : q ∈ spectralLevelSet α k lam := by
      rw [mem_spectralLevelSet_iff]
      exact hq.trans hqHat_mem
    simpa only [Q, norm_sub_rev] using (isMinOn_iff.mp hmin_sq) q hq'
  have hextr : IsLocalExtrOn Q {q | slEigval α q k = slEigval α qHat k} qHat :=
    Or.inl hminQ.isLocalMinOn
  have hDQ : HasStrictFDerivAt Q (2 • innerSL ℝ (qHat - q₀)) qHat :=
    (hasStrictFDerivAt_norm_sq (qHat - q₀)).comp qHat ((hasStrictFDerivAt_id qHat).sub_const q₀)
  have hDlam := lem3_hasStrictFDerivAt_slEigval α qHat k
  obtain ⟨μ₂, μ₁, hμ_ne, hmult⟩ :=
    hextr.exists_multipliers_of_hasStrictFDerivAt_1d hDlam hDQ
  have hcomb : μ₂ • energyFunPowLp (slEigvec α qHat k) 2 + (2 * μ₁) • (qHat - q₀) = 0 := by
    have hortho : ∀ h : SturmLiouville.IntervalL2 0 Real.pi,
        ⟪μ₂ • energyFunPowLp (slEigvec α qHat k) 2 + (2 * μ₁) • (qHat - q₀), h⟫_ℝ = 0 := by
      intro h
      have heval := congrArg (fun T : StrongDual ℝ (SturmLiouville.IntervalL2 0 Real.pi) ↦ T h)
        hmult
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, innerSL_apply_apply] at heval
      rw [eigvalDeriv_apply_slEigvec qHat h k, ← inner_energyFunPowLp_two] at heval
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith [heval]
    have hself := hortho (μ₂ • energyFunPowLp (slEigvec α qHat k) 2 + (2 * μ₁) • (qHat - q₀))
    rw [real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro hμ₁
    have hμ₂_ne : μ₂ ≠ 0 := fun hμ₂ ↦ hμ_ne (Prod.ext hμ₂ hμ₁)
    rw [hμ₁, mul_zero, zero_smul, add_zero] at hcomb
    exact energyFunPowLp_two_ne_zero qHat k ((smul_eq_zero.mp hcomb).resolve_left hμ₂_ne)
  have hμ₂_ne : μ₂ ≠ 0 := by
    intro hμ₂
    rw [hμ₂, zero_smul, zero_add] at hcomb
    have hdiff0 : qHat - q₀ = 0 :=
      (smul_eq_zero.mp hcomb).resolve_left (mul_ne_zero two_ne_zero hμ₁_ne)
    have hqq : qHat = q₀ := sub_eq_zero.mp hdiff0
    exact hne (by rw [← hqHat_mem, hqq])
  let ν : ℝ := μ₂ / (2 * μ₁)
  have hν_ne : ν ≠ 0 := div_ne_zero hμ₂_ne (mul_ne_zero two_ne_zero hμ₁_ne)
  have hqHat_nu : qHat = q₀ - ν • energyFunPowLp (slEigvec α qHat k) 2 := by
    have htwo : (2 * μ₁) • (qHat - q₀) = -(μ₂ • energyFunPowLp (slEigvec α qHat k) 2) :=
      eq_neg_of_add_eq_zero_right hcomb
    have hmul : qHat - q₀ = -(ν • energyFunPowLp (slEigvec α qHat k) 2) := by
      calc qHat - q₀ = ((2 * μ₁)⁻¹ * (2 * μ₁)) • (qHat - q₀) := by
            rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ₁_ne), one_smul]
        _ = (2 * μ₁)⁻¹ • ((2 * μ₁) • (qHat - q₀)) := mul_smul _ _ _
        _ = (2 * μ₁)⁻¹ • -(μ₂ • energyFunPowLp (slEigvec α qHat k) 2) := by rw [htwo]
        _ = -(ν • energyFunPowLp (slEigvec α qHat k) 2) := by
            rw [smul_neg, ← mul_smul]
            congr 2
            dsimp only [ν]
            ring
    calc qHat = q₀ + (qHat - q₀) := (add_sub_cancel q₀ qHat).symm
      _ = q₀ - ν • energyFunPowLp (slEigvec α qHat k) 2 := by
          rw [hmul, sub_eq_add_neg]
  let δ' : ℝ := if 0 < ν then 1 else -1
  let c : ℝ := Real.sqrt |ν|
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (abs_pos.mpr hν_ne)
  have hδ'_mul : δ' * c ^ 2 = ν := by
    have hsq : c ^ 2 = |ν| := Real.sq_sqrt (abs_nonneg ν)
    dsimp only [δ']
    rw [hsq]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : ν < 0 := lt_of_le_of_ne (not_lt.mp hpos) hν_ne
      rw [abs_of_neg hneg]
      ring
  let uHat : SturmLiouville.EnergySpace Real.pi_pos α α := c • slEigvec α qHat k
  have hqHat_shift : qHat = nonlinearShiftPotential α q₀ δ' uHat := by
    rw [hqHat_nu, nonlinearShiftPotential_def]
    dsimp only [uHat]
    rw [energyFunPowLp_smul_two, ← mul_smul, hδ'_mul]
  have huHat_sol : IsWeakNonlinearSol α q₀ lam δ' uHat :=
    isWeakNonlinearSol_smul_slEigvec hqHat_mem hqHat_shift
  have huHat_ne : uHat ≠ 0 := by
    intro h0
    have hnorm := norm_energyValL_slEigvec α qHat k
    have hu_norm : SturmLiouville.energyValL Real.pi_pos α α uHat = 0 := by rw [h0, map_zero]
    dsimp only [uHat] at hu_norm
    rw [map_smul, smul_eq_zero] at hu_norm
    rcases hu_norm with hc0 | hval0
    · exact hc_pos.ne' hc0
    · rw [hval0, norm_zero] at hnorm
      exact zero_ne_one hnorm
  have huHat_roots : SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi (k - 1) := by
    have hfun : (fun x ↦ c * energyFun (slEigvec α qHat k) x) = energyFun uHat := by
      ext x
      dsimp only [uHat]
      rw [energyFun_smul]
    rw [← hfun]
    exact (hasExactRoots_slEigvec α qHat k).const_mul hc_pos.ne'
  have hδ'_eq : δ' = δ := by
    dsimp only [δ]
    split_ifs with hlt
    · by_contra! hne1
      have hδ'_neg : δ' = -1 := by
        dsimp only [δ'] at hne1 ⊢
        split_ifs at hne1 ⊢
        · exact False.elim (hne1 rfl)
        · rfl
      rw [hδ'_neg] at huHat_sol
      exact lem1_ii α q₀ hk hlt.le ⟨uHat, huHat_ne, huHat_sol, huHat_roots.hasAtLeastRoots⟩
    · have hgt : slEigval α q₀ k < lam := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      by_contra! hne_neg1
      have hδ'_pos : δ' = 1 := by
        dsimp only [δ'] at hne_neg1 ⊢
        split_ifs at hne_neg1 ⊢
        · rfl
        · exact False.elim (hne_neg1 rfl)
      rw [hδ'_pos] at huHat_sol
      exact lem1_i α q₀ hk hgt.le ⟨uHat, huHat_ne, huHat_sol, huHat_roots.hasAtMostRoots⟩
  rw [hδ'_eq] at hqHat_shift huHat_sol
  have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      qHat x = q₀ x - δ * energyFun uHat x ^ 2 := by
    filter_upwards [nonlinearShiftPotential_ae α q₀ δ uHat] with x hx
    rwa [← hqHat_shift] at hx
  exact ⟨uHat, huHat_ne, huHat_sol, hqHat_shift, hae, huHat_roots⟩

/-- For `λ < λ_k(q₀)` (resp. `λ > λ_k(q₀)`), there exist a minimizer `qHat` of `P(k)` and a
nonzero weak solution `uHat` of `(NP_1)` (resp. `(NP_{-1})`) with `qHat = q₀ - δ uHat²` a.e. and
precisely `k - 1` roots in `(0, π)`. -/
theorem thm1_part2_and_part3 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hne : lam ≠ slEigval α q₀ k) :
    let δ : ℝ := if lam < slEigval α q₀ k then 1 else -1
    ∃ (qHat : SturmLiouville.IntervalL2 0 Real.pi)
      (uHat : SturmLiouville.EnergySpace Real.pi_pos α α),
      IsInverseSpectralMin α q₀ k lam qHat ∧
      uHat ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam δ uHat ∧
      qHat = nonlinearShiftPotential α q₀ δ uHat ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
        qHat x = q₀ x - δ * energyFun uHat x ^ 2) ∧
      SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi (k - 1) := by
  obtain ⟨qHat, hmin⟩ := thm1_part1 α q₀ hk lam
  obtain ⟨uHat, hu_ne, hu_sol, hshift, hae, hroots⟩ :=
    thm1_lagrange_of_min α q₀ hk hne hmin
  exact ⟨qHat, uHat, hmin, hu_ne, hu_sol, hshift, hae, hroots⟩

/-- For every `α : ℝ`, `q₀ ∈ L²(0, π)`, `k ≥ 1`, and `λ ∈ ℝ`, `P(k)` admits a minimizer `qHat`,
which for `λ ≠ λ_k(q₀)` is given by `qHat = q₀ - δ uHat²` a.e. (`δ = 1` if `λ < λ_k(q₀)`,
`δ = -1` if `λ > λ_k(q₀)`) for a nonzero weak solution `uHat` of `(NP_δ)` having precisely
`k - 1` roots in `(0, π)`. -/
theorem thm1 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    ∃ qHat : SturmLiouville.IntervalL2 0 Real.pi,
      IsInverseSpectralMin α q₀ k lam qHat ∧
      (lam < slEigval α q₀ k →
        ∃ uHat : SturmLiouville.EnergySpace Real.pi_pos α α,
          uHat ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 uHat ∧
          qHat = nonlinearShiftPotential α q₀ 1 uHat ∧
          (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
            qHat x = q₀ x - energyFun uHat x ^ 2) ∧
          SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi (k - 1)) ∧
      (slEigval α q₀ k < lam →
        ∃ uHat : SturmLiouville.EnergySpace Real.pi_pos α α,
          uHat ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) uHat ∧
          qHat = nonlinearShiftPotential α q₀ (-1) uHat ∧
          (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
            qHat x = q₀ x + energyFun uHat x ^ 2) ∧
          SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi (k - 1)) := by
  obtain ⟨qHat, hmin⟩ := thm1_part1 α q₀ hk lam
  refine ⟨qHat, hmin, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hspec := thm1_lagrange_of_min α q₀ hk hlt.ne hmin
    simpa only [hlt, ↓reduceIte, one_mul] using hspec
  · have hspec := thm1_lagrange_of_min α q₀ hk hgt.ne' hmin
    have hnot : ¬ lam < slEigval α q₀ k := not_lt.mpr hgt.le
    simpa only [hnot, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add] using hspec

end Theorem1

section Corollary1

/-- At any eigenvalue `λ = λ_k(q₀)` (`k ≥ 1`), `(NP_1)` has no nonzero weak solution with
`≤ k - 1` roots in `(0, π)` and `(NP_{-1})` has no nonzero weak solution with `≥ k - 1` roots in
`(0, π)`. -/
theorem cor1_part1 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) :
    (¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
      u ≠ 0 ∧ IsWeakNonlinearSol α q₀ (slEigval α q₀ k) 1 u ∧
      SturmLiouville.HasAtMostRoots (energyFun u) 0 Real.pi (k - 1)) ∧
    (¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
      u ≠ 0 ∧ IsWeakNonlinearSol α q₀ (slEigval α q₀ k) (-1) u ∧
      SturmLiouville.HasAtLeastRoots (energyFun u) 0 Real.pi (k - 1)) :=
  ⟨lem1_i α q₀ hk le_rfl, lem1_ii α q₀ hk le_rfl⟩

/-- For any `k ≥ 1` and `λ ∈ (λ_{k-1}(q₀), λ_k(q₀))` (with `λ_0(q₀) = -∞`), `(NP_1)` admits an
infinite sequence `(u^l)_{l ≥ k}` of pairwise distinct nonzero weak solutions where `u^l` has
precisely `l - 1` roots in `(0, π)` (and for `k ≥ 2`, no nonzero weak solution exists with
`≤ k - 2` roots). -/
theorem cor1_part2 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hprev : 2 ≤ k → slEigval α q₀ (k - 1) < lam) (hlt : lam < slEigval α q₀ k) :
    (∃ u : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α,
      (∀ l : ℕ, k ≤ l →
        u l ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 (u l) ∧
        SturmLiouville.HasExactRoots (energyFun (u l)) 0 Real.pi (l - 1)) ∧
      (∀ l₁ l₂ : ℕ, k ≤ l₁ → k ≤ l₂ → l₁ ≠ l₂ → u l₁ ≠ u l₂)) ∧
    (2 ≤ k → ¬ ∃ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      v ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 v ∧
      SturmLiouville.HasAtMostRoots (energyFun v) 0 Real.pi (k - 2)) := by
  have hex : ∀ l : ℕ, ∃ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      k ≤ l → v ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 v ∧
        SturmLiouville.HasExactRoots (energyFun v) 0 Real.pi (l - 1) := fun l ↦ by
    by_cases hkl : k ≤ l
    · have hl1 : 1 ≤ l := hk.trans hkl
      have hlt_l : lam < slEigval α q₀ l :=
        hlt.trans_le (slEigval_monotone α q₀ hk hkl)
      obtain ⟨_, _, hpos, _⟩ := thm1 α q₀ hl1 lam
      obtain ⟨v, hv_ne, hv_sol, -, -, hv_roots⟩ := hpos hlt_l
      exact ⟨v, fun _ ↦ ⟨hv_ne, hv_sol, hv_roots⟩⟩
    · exact ⟨0, fun h ↦ (hkl h).elim⟩
  choose u hu_spec using hex
  refine ⟨⟨u, hu_spec, fun l₁ l₂ hl₁ hl₂ hne heq ↦ ?_⟩, fun hk2 ↦ ?_⟩
  · have hr₁ := (hu_spec l₁ hl₁).2.2
    have hr₂ := (hu_spec l₂ hl₂).2.2
    rw [heq] at hr₁
    have heq_sub := SturmLiouville.hasExactRoots_unique hr₁ hr₂
    omega
  · have hkm1 : 1 ≤ k - 1 := by omega
    rw [show k - 2 = k - 1 - 1 by omega]
    exact lem1_i α q₀ hkm1 (hprev hk2).le

/-- For any `k ≥ 1` and `λ ∈ (λ_k(q₀), λ_{k+1}(q₀))`, `(NP_{-1})` admits at least `k` pairwise
distinct nonzero weak solutions `(u^l)_{l=1}^k` where `u^l` has precisely `l - 1` roots in
`(0, π)` (and no nonzero weak solution exists with `≥ k` roots). -/
theorem cor1_part3 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hgt : slEigval α q₀ k < lam) (hnext : lam < slEigval α q₀ (k + 1)) :
    (∃ u : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α,
      (∀ l : ℕ, 1 ≤ l → l ≤ k →
        u l ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) (u l) ∧
        SturmLiouville.HasExactRoots (energyFun (u l)) 0 Real.pi (l - 1)) ∧
      (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ k → 1 ≤ l₂ → l₂ ≤ k → l₁ ≠ l₂ → u l₁ ≠ u l₂)) ∧
    (¬ ∃ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      v ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) v ∧
      SturmLiouville.HasAtLeastRoots (energyFun v) 0 Real.pi k) := by
  have hex : ∀ l : ℕ, ∃ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      1 ≤ l → l ≤ k → v ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) v ∧
        SturmLiouville.HasExactRoots (energyFun v) 0 Real.pi (l - 1) := fun l ↦ by
    by_cases hl : 1 ≤ l ∧ l ≤ k
    · have hgt_l : slEigval α q₀ l < lam :=
        (slEigval_monotone α q₀ hl.1 hl.2).trans_lt hgt
      obtain ⟨_, _, _, hneg⟩ := thm1 α q₀ hl.1 lam
      obtain ⟨v, hv_ne, hv_sol, -, -, hv_roots⟩ := hneg hgt_l
      exact ⟨v, fun _ _ ↦ ⟨hv_ne, hv_sol, hv_roots⟩⟩
    · exact ⟨0, fun h1 h2 ↦ (hl ⟨h1, h2⟩).elim⟩
  choose u hu_spec using hex
  refine ⟨⟨u, hu_spec, fun l₁ l₂ hl₁ hk₁ hl₂ hk₂ hne heq ↦ ?_⟩, ?_⟩
  · have hr₁ := (hu_spec l₁ hl₁ hk₁).2.2
    have hr₂ := (hu_spec l₂ hl₂ hk₂).2.2
    rw [heq] at hr₁
    have heq_sub := SturmLiouville.hasExactRoots_unique hr₁ hr₂
    omega
  · have hk1 : 1 ≤ k + 1 := Nat.le_succ_of_le hk
    simpa only [Nat.add_sub_cancel] using lem1_ii α q₀ hk1 hnext.le

/-- Generalized Sturm's nodal theorem for `(NP_1)` and `(NP_{-1})` on `(0, π)` for any `α : ℝ` and
`q₀ ∈ L²(0, π)`. -/
theorem cor1 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi) :
    (∀ {k : ℕ}, 1 ≤ k →
      (¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
        u ≠ 0 ∧ IsWeakNonlinearSol α q₀ (slEigval α q₀ k) 1 u ∧
        SturmLiouville.HasAtMostRoots (energyFun u) 0 Real.pi (k - 1)) ∧
      (¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
        u ≠ 0 ∧ IsWeakNonlinearSol α q₀ (slEigval α q₀ k) (-1) u ∧
        SturmLiouville.HasAtLeastRoots (energyFun u) 0 Real.pi (k - 1))) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ {lam : ℝ},
      (2 ≤ k → slEigval α q₀ (k - 1) < lam) → lam < slEigval α q₀ k →
      ∃ u : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α,
        (∀ l : ℕ, k ≤ l →
          u l ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 (u l) ∧
          SturmLiouville.HasExactRoots (energyFun (u l)) 0 Real.pi (l - 1)) ∧
        (∀ l₁ l₂ : ℕ, k ≤ l₁ → k ≤ l₂ → l₁ ≠ l₂ → u l₁ ≠ u l₂)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ {lam : ℝ},
      slEigval α q₀ k < lam → lam < slEigval α q₀ (k + 1) →
      ∃ u : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α,
        (∀ l : ℕ, 1 ≤ l → l ≤ k →
          u l ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) (u l) ∧
          SturmLiouville.HasExactRoots (energyFun (u l)) 0 Real.pi (l - 1)) ∧
        (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ k → 1 ≤ l₂ → l₂ ≤ k → l₁ ≠ l₂ → u l₁ ≠ u l₂)) :=
  ⟨fun hk ↦ cor1_part1 α q₀ hk,
   fun hk _ hprev hlt ↦ (cor1_part2 α q₀ hk hprev hlt).1,
   fun hk _ hgt hnext ↦ (cor1_part3 α q₀ hk hgt hnext).1⟩

end Corollary1

section IntendedDomainWitnesses

/-- Concrete Dirichlet non-vacuity witness on `(0, π)`: for `α = 0`, `q₀ = 0`, and `k = 2`, the
spectral thresholds are `λ_1(0) = 1`, `λ_2(0) = 4`, `λ_3(0) = 9`, yielding nontrivial minimizers
and `1`-node weak solutions of `(NP_1)` at `λ = 2 ∈ (1, 4)` and of `(NP_{-1})` at
`λ = 6 ∈ (4, 9)`. -/
theorem dirichlet_joint_nonvacuity_witness :
    slEigval 0 0 1 = 1 ∧ slEigval 0 0 2 = 4 ∧ slEigval 0 0 3 = 9 ∧
    (∃ qHat : SturmLiouville.IntervalL2 0 Real.pi,
      ∃ uHat : SturmLiouville.EnergySpace Real.pi_pos 0 0,
        IsInverseSpectralMin 0 0 2 2 qHat ∧
        uHat ≠ 0 ∧ IsWeakNonlinearSol 0 0 2 1 uHat ∧
        SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi 1) ∧
    (∃ qHat : SturmLiouville.IntervalL2 0 Real.pi,
      ∃ uHat : SturmLiouville.EnergySpace Real.pi_pos 0 0,
        IsInverseSpectralMin 0 0 2 6 qHat ∧
        uHat ≠ 0 ∧ IsWeakNonlinearSol 0 0 6 (-1) uHat ∧
        SturmLiouville.HasExactRoots (energyFun uHat) 0 Real.pi 1) := by
  have he1 : slEigval 0 0 1 = 1 := by
    rw [slEigval_apply, SturmLiouville.dirichlet_eigval_Ioo_pi]; norm_num
  have he2 : slEigval 0 0 2 = 4 := by
    rw [slEigval_apply, SturmLiouville.dirichlet_eigval_Ioo_pi]; norm_num
  have he3 : slEigval 0 0 3 = 9 := by
    rw [slEigval_apply, SturmLiouville.dirichlet_eigval_Ioo_pi]; norm_num
  obtain ⟨q₂, hmin₂, hpos₂, -⟩ := thm1 0 0 (by norm_num : (1 : ℕ) ≤ 2) 2
  obtain ⟨u₂, hu₂_ne, hu₂_sol, -, -, hu₂_roots⟩ := hpos₂ (by linarith)
  obtain ⟨q₆, hmin₆, -, hneg₆⟩ := thm1 0 0 (by norm_num : (1 : ℕ) ≤ 2) 6
  obtain ⟨u₆, hu₆_ne, hu₆_sol, -, -, hu₆_roots⟩ := hneg₆ (by linarith)
  exact ⟨he1, he2, he3,
    ⟨q₂, u₂, hmin₂, hu₂_ne, hu₂_sol, hu₂_roots⟩,
    ⟨q₆, u₆, hmin₆, hu₆_ne, hu₆_sol, hu₆_roots⟩⟩

/-- Separated-boundary energy-space counterexample to `W^{1,2}_0(0, π)`: for Neumann boundary
conditions `α = π / 2`, zero potential `q₀ = 0`, and `λ = 1`, the constant function `u₀ = 1`
belongs to `EnergySpace Real.pi_pos (π / 2) (π / 2)` and is a nonzero weak solution of
`(NP_{-1})` (`-u'' + 0·u = 1·u - u³`) that does not belong to `W^{1,2}_0(0, π)`. -/
theorem neumann_weakSol_not_mem_w1p0 :
    let u₁ : SturmLiouville.IntervalH1 0 Real.pi :=
      TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (1, 1)
    ∃ u : SturmLiouville.EnergySpace Real.pi_pos (Real.pi / 2) (Real.pi / 2),
      (u : SturmLiouville.IntervalH1 0 Real.pi) = u₁ ∧
      u ≠ 0 ∧
      IsWeakNonlinearSol (Real.pi / 2) 0 1 (-1) u ∧
      (u : SturmLiouville.IntervalH1 0 Real.pi) ∉ TauCeti.w1p0Submodule
        MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  let u₁ : SturmLiouville.IntervalH1 0 Real.pi :=
    TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (1, 1)
  have hu₁_mem : u₁ ∈ SturmLiouville.energySubmodule Real.pi_pos (Real.pi / 2) (Real.pi / 2) := by
    rw [SturmLiouville.mem_energySubmodule_iff]
    simp [Real.sin_pi_div_two]
  let u : SturmLiouville.EnergySpace Real.pi_pos (Real.pi / 2) (Real.pi / 2) := ⟨u₁, hu₁_mem⟩
  have hu₁_const : u₁ = TauCeti.W1p.const (mu := MeasureTheory.volume)
      (Omega := SturmLiouville.IntervalDomain 0 Real.pi) (p := 2) 1 := by
    apply TauCeti.W1p.ext_value
    apply MeasureTheory.Lp.ext
    rw [TauCeti.W1p.value_const]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos u₁,
      MeasureTheory.Lp.coeFn_const 2 _ (1 : ℝ)] with _ hx1 hx2
    rw [hx1, TauCeti.W1p.intervalRepresentativeL_intervalLiftL, hx2]
    norm_num
  have hrep_u : ∀ x : ℝ, energyFun u x = 1 := fun x ↦ by
    rw [energyFun_apply, SturmLiouville.energyRepL_apply]
    change TauCeti.W1p.intervalRepresentativeL Real.pi_pos u₁ _ = 1
    rw [TauCeti.W1p.intervalRepresentativeL_intervalLiftL]
    norm_num
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hpt := congrArg (fun w ↦ energyFun w 0) h0
    rw [hrep_u 0, energyFun_zero] at hpt
    exact one_ne_zero hpt
  have hu_not_w1p0 : u₁ ∉ TauCeti.w1p0Submodule MeasureTheory.volume
      (SturmLiouville.IntervalDomain 0 Real.pi) 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.pi_pos]
    intro htr0
    have htr : TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos u₁ = (1, 1) :=
      TauCeti.W1p.intervalTraceL_intervalLiftL Real.pi_pos (1, 1)
    rw [htr] at htr0
    exact one_ne_zero (congrArg Prod.fst htr0)
  refine ⟨u, rfl, hu_ne, ?_, hu_not_w1p0⟩
  rw [isWeakNonlinearSol_iff]
  intro v
  have hbilin : SturmLiouville.slBilinForm Real.pi_pos (Real.pi / 2) (Real.pi / 2) 0 u v = 0 := by
    rw [SturmLiouville.slBilinForm_apply_eq_integral_value]
    have hgrad0 : (∫ x in Set.Ioo (0 : ℝ) Real.pi,
        TauCeti.W1p.gradient (u : SturmLiouville.IntervalH1 0 Real.pi) x *
          TauCeti.W1p.gradient (v : SturmLiouville.IntervalH1 0 Real.pi) x) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      change ∀ᵐ x ∂_, TauCeti.W1p.gradient u₁ x * _ = 0
      rw [hu₁_const, TauCeti.W1p.gradient_const]
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))] with _ hx
      rw [hx, Pi.zero_apply, zero_mul]
    have hbd0 : SturmLiouville.boundaryPairing Real.pi_pos (Real.pi / 2) (Real.pi / 2)
        (u : SturmLiouville.IntervalH1 0 Real.pi)
        (v : SturmLiouville.IntervalH1 0 Real.pi) = 0 := by
      simp [SturmLiouville.boundaryPairing_apply]
    have hq0 : (∫ x in Set.Ioo (0 : ℝ) Real.pi,
        (0 : SturmLiouville.IntervalL2 0 Real.pi) x *
          TauCeti.W1p.value (u : SturmLiouville.IntervalH1 0 Real.pi) x *
          TauCeti.W1p.value (v : SturmLiouville.IntervalH1 0 Real.pi) x) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))] with _ hx
      change (0 : SturmLiouville.IntervalL2 0 Real.pi) _ * _ * _ = 0
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    linarith
  have hinner_eq : ⟪SturmLiouville.energyValL Real.pi_pos (Real.pi / 2) (Real.pi / 2) u,
      SturmLiouville.energyValL Real.pi_pos (Real.pi / 2) (Real.pi / 2) v⟫_ℝ =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [energyValL_ae_eq_energyFun u, energyValL_ae_eq_energyFun v] with x hxu hxv
    rw [hxu, hxv, hrep_u x, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  rw [hbilin, hinner_eq]
  ring

end IntendedDomainWitnesses

end Papers.arxiv_1809_00229

end

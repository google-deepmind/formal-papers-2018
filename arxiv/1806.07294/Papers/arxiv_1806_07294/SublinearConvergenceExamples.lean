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

public import Papers.arxiv_1806_07294.SublinearConvergence

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import Papers.arxiv_1806_07294.PenaltiesAndKTerms
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Sublinear Dense Convergence Counterexample and Joint Non-Vacuity Witness

Provides a concrete 1-dimensional SAGA counterexample refuting the pathwise (un-averaged)
primal objective bound in Theorem 1, Eq. (8) (`index.tex:606, 1858, 1928`) where the
expectation `E[·]` was omitted on the left-hand side,
together with a joint intended-domain non-vacuity witness instantiating both parts of Theorem 1
(`sublinear_convergence_saddle_at_step` and `sublinear_convergence_obj_at_step`) on a
2-dimensional non-strongly-convex problem with non-smooth `ℓ₁` and fused-difference penalties.

## Main declarations

* `exists_counterexample_sublinear_obj_unaveraged`: 1-dimensional `n = 2` SAGA (`q = 1`)
  counterexample showing that on the positive-probability path `ωPath _ := (0, {0})` at `t = 180`,
  `P(x̄_t) - P(x⋆) ≥ 1/18 > 10/181 = (10n/(q(t+1))) C̃_0`, refuting the un-averaged claim in
  `index.tex:606, 1858, 1928`.
* `exists_nontrivial_sublinear_witness`: joint non-vacuity witness instantiating
  `sublinear_convergence_saddle_at_step` and `sublinear_convergence_obj_at_step` on a
  2-dimensional non-strongly-convex problem (`ψ_i(x) = (x 0)²`, `ω = 0`, `g(x) = |x 0| + |x 1|`,
  and `2`-Lipschitz non-smooth `h(x) = |x 0 - x 1|`).

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`):
Theorem 1, Eq. (7), and Eq. (8) (`index.tex:597–609, 1849–1931`).

## Formalization notes

* **Omitted expectation `E[·]` on the LHS of Theorem 1, Eq. (8)
  (`index.tex:606, 1858, 1928`)**: Verified by
  `exists_counterexample_sublinear_obj_unaveraged`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

section ErrataAndWitness

private lemma hasLipschitzGrad_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : E ↦ (0 : ℝ)) fun _ ↦ 0 :=
  ⟨le_rfl, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x, fun _ _ ↦ by simp⟩

private lemma hasFDerivAt_const_zero_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (innerSL ℝ (0 : E)) x :=
  (hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext v; simp)

private lemma scaledProx_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ}
    (hγ : 0 < γ) (w : EuclideanSpace ℝ ι) :
    scaledProx (1 : Matrix ι ι ℝ) γ (fun _ ↦ (0 : EReal)) w = w := by
  have hz : IsProperConvexLSC (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  symm
  rw [eq_scaledProx_iff_mem_subdifferential Matrix.PosDef.one hγ hz.1 hz.2.1 hz.2.2]
  rw [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
      (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL w)]
  simp

private lemma convexOn_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  have hc := (TauCeti.strongConvexOn_half_mul_norm_sq (E := E) (1 : ℝ)).convexOn
    (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r))
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • u + b • v) - c = a • (u - c) + b • (v - c) := by
    rw [smul_sub, smul_sub]
    calc a • u + b • v - c = a • u + b • v - (a + b) • c := by rw [hab, one_smul]
      _ = a • u - a • c + (b • v - b • c) := by rw [add_smul]; abel
  have h2 := hc.2 (mem_univ (u - c)) (mem_univ (v - c)) ha hb hab
  simpa only [← hlin, smul_eq_mul] using h2

private lemma hasLipschitzGrad_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (fun x ↦ x - c) := by
  have h0 := TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := E) zero_le_one
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcomp := (h0.hasFDerivAt (x - c)).comp x ((hasFDerivAt_id x).sub_const c)
    simpa [Function.comp_def] using hcomp.congr_fderiv (by ext v; simp)
  · rw [show (x - c) - (y - c) = x - y by abel, one_mul]

/-- **Counterexample to the omitted `E[·]` in Theorem 1, Eq. (8) (`index.tex:606, 1858, 1928`).**
On `EuclideanSpace ℝ (Fin 1)` with `n = 2`, `sagaMemLaw` (`q = 1`), `ψ_0(x) = (1/2) ‖x - e‖²`,
`ψ_1(x) = (1/2) ‖x + e‖²` (`e = ![1]`, `Lψ = 1`), `ω = g = h = 0` (`βh = 0`, `γ = 1/3`), and
`init = (0, fun _ ↦ 0)`:
all hypotheses of Theorem 1 hold (`x⋆ = y⋆ = 0`, `C̃_0 = 1/2`), and along the
positive-probability (`(1/2)^181 > 0`) SAGA path `ωPath _ := (0, {0})` at `t = 180`, every
iterate satisfies `(x_k) 0 ≥ 1/3`, yielding `P(x̄_{180}) - P(x⋆) ≥ 1/18 > 10/181 =
(10n / (q(t+1))) C̃_0`. -/
theorem exists_counterexample_sublinear_obj_unaveraged :
    let law := sagaMemLaw (n := 2) (by decide)
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun x ↦ (1 / 2 : ℝ) * ‖x - e‖ ^ 2, fun x ↦ (1 / 2 : ℝ) * ‖x + e‖ ^ 2]
    let ω : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let dψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      ![fun x ↦ x - e, fun x ↦ x + e]
    let dω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
    let hReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let Lψ : ℝ := 1; let Lω : ℝ := 0; let βh : NNReal := 0
    let Lf := Lψ + Lω; let γ := 1 / (3 * Lf); let yStar : EuclideanSpace ℝ (Fin 1) := 0
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx 1 γ h yStar; let z0 := scaledProx 1 γ h (0 : EuclideanSpace ℝ (Fin 1))
    let init : EuclideanSpace ℝ (Fin 1) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) := (0, fun _ ↦ 0)
    let m0 (j : Fin 2) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let t : ℕ := 180
    let ωPath : Fin (t + 1) → Fin 2 × Finset (Fin 2) := fun _ ↦ (0, {0})
    let printedRHS := (10 * (2 : ℝ) / (1 * ((t : ℝ) + 1))) *
      ((6 * Lf * 1 / (20 * (2 : ℝ))) * ‖z0 - xStar‖ ^ 2 +
        (3 * Lf * 1 / (2 * (2 : ℝ))) * ‖init.1 - yStar‖ ^ 2 +
        (1 / (15 * (2 : ℝ) * Lf)) * (βh : ℝ) ^ 2 + lyapunovH m0)
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (ψ i)) ∧
      ConvexOn ℝ Set.univ ω ∧
      0 < Lf ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      IsProperConvexLSC g ∧
      ConvexOn ℝ Set.univ hReal ∧
      LipschitzWith βh hReal ∧
      tosMap 1 γ (smoothGrad dψ dω) g h yStar = yStar ∧
      0 < pathProb law.prob (t + 1) ωPath ∧
      printedRHS <
        (primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t)).toReal -
          (primalObj (smoothObj ψ ω) g h xStar).toReal := by
  intro law e ψ ω dψ dω g hReal Lψ Lω βh Lf γ yStar h xStar z0 init m0 t ωPath printedRHS
  have hψ_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (ψ i) := fun i ↦ by
    fin_cases i
    · exact convexOn_half_norm_sq_sub e
    · change ConvexOn ℝ Set.univ (ψ 1)
      rw [show ψ 1 = fun x ↦ (1 / 2 : ℝ) * ‖x - (-e)‖ ^ 2 by ext x; simp [ψ, sub_neg_eq_add]]
      exact convexOn_half_norm_sq_sub (-e)
  have hω_conv : ConvexOn ℝ Set.univ ω := convexOn_const (0 : ℝ) convex_univ
  have hLf_eq : Lf = 1 := by dsimp only [Lf, Lψ, Lω]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hγ_eq : γ = 1 / 3 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hψ_smooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := fun i ↦ by
    fin_cases i
    · exact hasLipschitzGrad_half_norm_sq_sub e
    · change TauCeti.HasLipschitzGrad 1 (ψ 1) (dψ 1)
      rw [show ψ 1 = fun x ↦ (1 / 2 : ℝ) * ‖x - (-e)‖ ^ 2 by ext x; simp [ψ, sub_neg_eq_add],
        show dψ 1 = fun x ↦ x - (-e) by ext x; simp [dψ, sub_neg_eq_add]]
      exact hasLipschitzGrad_half_norm_sq_sub (-e)
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := hasLipschitzGrad_const_zero
  have hg : IsProperConvexLSC g :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  have hh_conv : ConvexOn ℝ Set.univ hReal := convexOn_const (0 : ℝ) convex_univ
  have hh_lip : LipschitzWith βh hReal :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [hReal, βh]
  have hh_zero : h = fun _ ↦ (0 : EReal) := rfl
  have hg_zero : g = fun _ ↦ (0 : EReal) := rfl
  have hsg (y : EuclideanSpace ℝ (Fin 1)) : smoothGrad dψ dω y = y := by
    ext c; fin_cases c
    simp only [smoothGrad_def, TauCeti.finiteSumGrad_def, Fin.sum_univ_two, dψ, dω,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply]
    ring
  have htos : tosMap 1 γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_one, hh_zero, hg_zero, scaledProx_one_zero hγ_pos]
    dsimp only
    rw [hsg, show yStar = 0 from rfl]
    simp [scaledProx_one_zero hγ_pos]
  have hxStar : xStar = 0 := by dsimp only [xStar]; rw [hh_zero, scaledProx_one_zero hγ_pos]
  have hz0 : z0 = 0 := by dsimp only [z0]; rw [hh_zero, scaledProx_one_zero hγ_pos]
  have hprob : 0 < pathProb law.prob (t + 1) ωPath := by
    rw [pathProb_def]
    refine Finset.prod_pos fun k _ ↦ ?_
    simp [law, ωPath]
  have hrhs_val : printedRHS = 10 / 181 := by
    have hm00 : m0 0 = 1 / 2 := by
      dsimp only [m0]; rw [hLf_eq, hxStar]
      have hdiff : init.2 0 - dψ 0 0 = e := by
        simp [init, dψ]
      rw [hdiff, show ‖e‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq]; simp [e]]
      norm_num
    have hm01 : m0 1 = 1 / 2 := by
      dsimp only [m0]; rw [hLf_eq, hxStar]
      have hdiff : init.2 1 - dψ 1 0 = -e := by
        simp [init, dψ]
      rw [hdiff, norm_neg, show ‖e‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq]; simp [e]]
      norm_num
    have hH0 : lyapunovH m0 = 1 / 2 := by
      rw [lyapunovH_def, Fin.sum_univ_two, hm00, hm01]; norm_num
    dsimp only [printedRHS]
    rw [hz0, hxStar, show init.1 = 0 from rfl, show yStar = 0 from rfl, sub_self, norm_zero,
      zero_pow (by norm_num), mul_zero, mul_zero, add_zero, hH0]
    norm_num [t, βh]
  let ySeq (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
    (vrtosIter dψ dω g h γ init k (fun _ ↦ (0, {0}))).1
  let αSeq (k : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    (vrtosIter dψ dω g h γ init k (fun _ ↦ (0, {0}))).2
  have hstep_seq (k : ℕ) :
      (ySeq (k + 1), αSeq (k + 1)) = vrtosStep dψ dω g h γ (ySeq k, αSeq k) (0, {0}) := by
    dsimp only [ySeq, αSeq]
    rw [Prod.mk.eta, vrtosIter_succ]
  have hj0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have hj1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hinv : ∀ k : ℕ, 0 ≤ ySeq k 0 ∧ 1 / 3 ≤ ySeq (k + 1) 0 ∧
      αSeq (k + 1) 1 = 0 ∧ αSeq (k + 1) 0 = ySeq k - e := by
    intro k; induction k with
    | zero =>
      have hy0 : ySeq 0 = 0 := by simp [ySeq, init]
      have hα00 : αSeq 0 0 = 0 := by simp [αSeq, init]
      have hα01 : αSeq 0 1 = 0 := by simp [αSeq, init]
      have h1 := hstep_seq 0
      rw [vrtosStep_eq, hh_zero, hg_zero] at h1
      dsimp only at h1
      rw [scaledProx_one_zero hγ_pos, scaledProx_one_zero hγ_pos] at h1
      have hmem0 : memAvg (αSeq 0) = 0 := by simp [memAvg_def, hα00, hα01]
      have hst1 := congrArg Prod.fst h1
      have hst2 := congrArg Prod.snd h1
      dsimp only at hst1 hst2
      rw [hy0, hα00, hmem0, show dω 0 = 0 from rfl, show dψ 0 0 = -e by simp [dψ], hγ_eq]
        at hst1
      rw [hy0] at hst2
      refine ⟨by rw [hy0]; simp, ?_, ?_, ?_⟩
      · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hst1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          e] at hc
        norm_num at hc; linarith
      · rw [hst2, memUpdate_apply_notMem _ _ _ hj1, hα01]
      · rw [hst2, memUpdate_apply_mem _ _ _ hj0, hy0, zero_sub]; simp [dψ]
    | succ k ih =>
      obtain ⟨_, hk1_ge, hα1, hα0⟩ := ih
      have h1 := hstep_seq (k + 1)
      rw [vrtosStep_eq, hh_zero, hg_zero] at h1
      dsimp only at h1
      rw [scaledProx_one_zero hγ_pos, scaledProx_one_zero hγ_pos] at h1
      have hst1 := congrArg Prod.fst h1
      have hst2 := congrArg Prod.snd h1
      dsimp only at hst1 hst2
      have hk1_nn : 0 ≤ ySeq (k + 1) 0 := by linarith
      have hmem : memAvg (αSeq (k + 1)) = (1 / 2 : ℝ) • (ySeq k - e) := by
        rw [memAvg_def, Fin.sum_univ_two, hα0, hα1, add_zero, Nat.cast_ofNat, one_div]
      have hdψ0 : dψ 0 (ySeq (k + 1)) = ySeq (k + 1) - e := by simp [dψ]
      have hdω0 : dω (ySeq (k + 1)) = 0 := rfl
      rw [hα0, hmem, hdψ0, hdω0, hγ_eq] at hst1
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hst1
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_zero, e,
        Matrix.cons_val_zero] at hc
      refine ⟨hk1_nn, ?_, ?_, ?_⟩
      · norm_num at hc; linarith
      · rw [hst2, memUpdate_apply_notMem _ _ _ hj1, hα1]
      · rw [hst2, memUpdate_apply_mem _ _ _ hj0, hdψ0]
  have hySeq_pref (k : ℕ) (hk : k ≤ t + 1) :
      vrtosDenseY dψ dω g h γ init (t + 1) ωPath k = ySeq k := by
    rw [vrtosDenseY_of_le dψ dω g h γ init ωPath hk]
  have hx_ge (k : ℕ) (hk : k ∈ Finset.range (t + 1)) :
      1 / 3 ≤ vrtosDenseX dψ dω g h γ init (t + 1) ωPath k 0 := by
    have hk_lt : k < t + 1 := Finset.mem_range.1 hk
    have hsucc := vrtosDenseY_succ_of_lt dψ dω g h γ init ωPath hk_lt
    have hz_eq : vrtosDenseZ dψ dω g h γ init (t + 1) ωPath k =
        vrtosDenseY dψ dω g h γ init (t + 1) ωPath k := by
      rw [vrtosDenseZ_apply, hh_zero, scaledProx_one_zero hγ_pos]
    have hx_eq : vrtosDenseX dψ dω g h γ init (t + 1) ωPath k = ySeq (k + 1) := by
      rw [← hySeq_pref (k + 1) (Nat.succ_le_of_lt hk_lt), hsucc, hz_eq]
      abel
    rw [hx_eq]
    exact (hinv k).2.1
  have hxBar_ge : 1 / 3 ≤ ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t 0 := by
    rw [ergodicAvg_def, PiLp.smul_apply, smul_eq_mul]
    have hsum_apply :
        (∑ k ∈ Finset.range (t + 1), vrtosDenseX dψ dω g h γ init (t + 1) ωPath k) 0 =
          ∑ k ∈ Finset.range (t + 1), vrtosDenseX dψ dω g h γ init (t + 1) ωPath k 0 := by
      simp
    rw [hsum_apply]
    have hsum : (t + 1 : ℝ) * (1 / 3 : ℝ) ≤
        ∑ k ∈ Finset.range (t + 1), vrtosDenseX dψ dω g h γ init (t + 1) ωPath k 0 := by
      have hc : (t + 1 : ℝ) * (1 / 3 : ℝ) = ∑ _k ∈ Finset.range (t + 1), (1 / 3 : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hc]
      exact Finset.sum_le_sum hx_ge
    nlinarith [show (0 : ℝ) < ((t : ℝ) + 1)⁻¹ by positivity,
      mul_inv_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0)]
  have hf_val (z : EuclideanSpace ℝ (Fin 1)) :
      (primalObj (smoothObj ψ ω) g h z).toReal = (1 / 2 : ℝ) * (z 0) ^ 2 + 1 / 2 := by
    rw [primalObj_def, hh_zero, hg_zero, add_zero, add_zero, EReal.toReal_coe,
      smoothObj_def, TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    simp only [ψ, ω, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply, PiLp.add_apply,
      Real.norm_eq_abs, sq_abs, e, add_zero]
    ring
  refine ⟨hψ_conv, hω_conv, hLf_pos, hψ_smooth, hω_smooth, hg, hh_conv, hh_lip, htos, hprob, ?_⟩
  rw [hrhs_val, hf_val, hf_val, hxStar, PiLp.zero_apply, zero_pow (by norm_num), mul_zero,
    zero_add]
  nlinarith

/-- **Joint intended-domain non-vacuity witness for `sublinear_convergence_saddle_at_step` and
`sublinear_convergence_obj_at_step`.**
Instantiates all hypotheses jointly on `EuclideanSpace ℝ (Fin 2)` with `sagaMemLaw (n := 2)`,
non-strongly-convex `ψ_i(x) = (x 0)²`, `ω = 0` (`γ = 1/6`), non-smooth `ℓ₁`
regularizer `g(x) = |x 0| + |x 1|`, `2`-Lipschitz non-smooth fused-difference term
`h(x) = |x 0 - x 1|`, fixed point `y⋆ = x⋆ = 0`, and non-zero initial point `init.1 = (1, -1)`
(so `z_0 = (5/6, -5/6) ≠ 0`). -/
theorem exists_nontrivial_sublinear_witness :
    let law := sagaMemLaw (n := 2) (by decide)
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (x 0) ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let dψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![2 * x 0, 0]
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let hReal : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0 - x 1|
    let Lψ : ℝ := 2; let Lω : ℝ := 0; let βh : NNReal := 2
    let Lf := Lψ + Lω; let γ := 1 / (3 * Lf); let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx 1 γ h yStar
    let init : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.toLp 2 ![1, -1], fun _ ↦ 0)
    0 < Lf ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (ψ i)) ∧
      ConvexOn ℝ Set.univ ω ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      IsProperConvexLSC g ∧
      IsProperConvexLSC h ∧
      ConvexOn ℝ Set.univ hReal ∧
      LipschitzWith βh hReal ∧
      tosMap 1 γ (smoothGrad dψ dω) g h yStar = yStar ∧
      scaledProx 1 γ h init.1 = WithLp.toLp 2 ![5 / 6, -5 / 6] ∧
      (∀ (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)),
        g x ≠ ⊤ →
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) h u ≠ ⊤ →
        pathExpect law.prob (t + 1) (fun ωPath ↦
          splittingLagrangian (smoothObj ψ ω) g h
              (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) u -
            splittingLagrangian (smoothObj ψ ω) g h x
              (ergodicAvg (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t)) ≤
          (20 / ((t : ℝ) + 1)) *
            ((3 / 20 : ℝ) * ‖init.1 - (x + γ • u)‖ ^ 2 + 3)) ∧
      ∀ t : ℕ,
        pathExpect law.prob (t + 1) (fun ωPath ↦
          (primalObj (smoothObj ψ ω) g h
              (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t)).toReal -
            (primalObj (smoothObj ψ ω) g h xStar).toReal) ≤
          209 / (3 * ((t : ℝ) + 1)) := by
  intro law ψ ω dψ dω g hReal Lψ Lω βh Lf γ yStar h xStar init
  have hLf_eq : Lf = 2 := by dsimp only [Lf, Lψ, Lω]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hγ_eq : γ = 1 / 6 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hψ_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (ψ i) := fun _ ↦
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      dsimp only [ψ]; norm_num [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]⟩
  have hω_conv : ConvexOn ℝ Set.univ ω := convexOn_const (0 : ℝ) convex_univ
  have hψ_smooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have he0 (z : EuclideanSpace ℝ (Fin 2)) : e0 z = z 0 := by
      simp [e0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro _
    refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa only [ψ, he0] using ((e0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by
        ext v; simp [dψ, he0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
    · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num [Lψ]) (norm_nonneg _))
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [dψ, Lψ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg (x 1 - y 1)]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := hasLipschitzGrad_const_zero
  have hg : IsProperConvexLSC g := by
    have hc : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) :=
      ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 := (abs_add_le (a * u 0) (b * v 0)).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        have h1 := (abs_add_le (a * u 1) (b * v 1)).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        linarith⟩
    exact ⟨TauCeti.isProper_coe _, by simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hc,
      (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous⟩
  have hh_conv : ConvexOn ℝ Set.univ hReal :=
    ⟨convex_univ, fun u _ v _ a c ha hc _ ↦ by
      simp only [hReal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show a * u 0 + c * v 0 - (a * u 1 + c * v 1) =
        a * (u 0 - u 1) + c * (v 0 - v 1) by ring]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])⟩
  have hh : IsProperConvexLSC h :=
    ⟨TauCeti.isProper_coe _, by simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hh_conv,
      (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous⟩
  have hh_lip : LipschitzWith βh hReal := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h0 : |u 0 - v 0| ≤ ‖u - v‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (u - v))]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg (u 1 - v 1)]
    have h1 : |u 1 - v 1| ≤ ‖u - v‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (u - v))]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg (u 0 - v 0)]
    have htri : |(|u 0 - u 1| - |v 0 - v 1|)| ≤ |(u 0 - u 1) - (v 0 - v 1)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have hsub : |(u 0 - u 1) - (v 0 - v 1)| ≤ |u 0 - v 0| + |u 1 - v 1| := by
      rw [show (u 0 - u 1) - (v 0 - v 1) = (u 0 - v 0) - (u 1 - v 1) by ring]
      exact abs_sub _ _
    dsimp only [hReal, βh]; norm_num; linarith
  have hprox_h0 : scaledProx 1 γ h yStar = 0 := by
    symm
    rw [eq_scaledProx_iff_mem_subdifferential Matrix.PosDef.one hγ_pos hh.1 hh.2.1 hh.2.2]
    dsimp only [yStar]; rw [sub_self, map_zero, smul_zero]
    rw [show h = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0 - x 1| : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [Fin.isValue, PiLp.zero_apply, sub_zero, abs_zero, innerₗ_apply_apply,
      inner_zero_right, add_zero, abs_nonneg]
  have hprox_g0 : scaledProx 1 γ g 0 = 0 := by
    symm
    rw [eq_scaledProx_iff_mem_subdifferential Matrix.PosDef.one hγ_pos hg.1 hg.2.1 hg.2.2]
    rw [sub_self, map_zero, smul_zero,
      show g = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1| : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [Fin.isValue, PiLp.zero_apply, abs_zero, add_zero, sub_zero, innerₗ_apply_apply,
      inner_zero_right]
    positivity
  have htos : tosMap 1 γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_one]
    dsimp only
    have hsg0 : smoothGrad dψ dω 0 = 0 := by
      ext c; fin_cases c <;>
        simp [smoothGrad_def, TauCeti.finiteSumGrad_def, dψ, dω]
    rw [hprox_h0, show yStar = 0 from rfl, hsg0, smul_zero, sub_zero, smul_zero, sub_zero,
      hprox_g0, add_zero]
  have hz0_val : scaledProx 1 γ h init.1 = WithLp.toLp 2 ![5 / 6, -5 / 6] := by
    have hdiag1 : (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hinv1 : ((Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1 := by
      rw [hdiag1, inv_one]
    have hfp : h = fusedPair := rfl
    rw [hfp, ← hinv1]
    have hsp := scaledProx_fusedPair_eq (q := ![1, 1]) (by norm_num) (by norm_num) hγ_pos init.1
    rw [hsp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, init, hγ_eq]
    split_ifs with h1 h2
    · ext i; fin_cases i <;> norm_num
    · exfalso; norm_num at h1
    · exfalso; norm_num at h1
  have hsad := sublinear_convergence_saddle_at_step law one_pos ψ ω dψ dω g h hψ_conv hω_conv
    hLf_pos hψ_smooth hω_smooth hg hh (by simpa only [γ, Lf] using htos) init
  have hobj := sublinear_convergence_obj_at_step law one_pos ψ ω dψ dω g hReal hψ_conv hω_conv
    hLf_pos hψ_smooth hω_smooth hg hh_conv hh_lip (by simpa only [γ, Lf] using htos) init
  have hy0 : ‖init.1 - yStar‖ ^ 2 = 2 := by
    rw [show yStar = 0 from rfl, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [init]
  have hm0_val (j : Fin 2) : (1 / (2 * (Lψ + Lω))) *
      ‖init.2 j - dψ j (scaledProx 1 (1 / (3 * (Lψ + Lω))) h yStar)‖ ^ 2 = 0 := by
    have hxStar' : scaledProx 1 (1 / (3 * (Lψ + Lω))) h yStar = 0 := hprox_h0
    rw [hxStar']
    have hzero : init.2 j - dψ j 0 = 0 := by
      ext c; fin_cases c <;> simp [init, dψ]
    rw [hzero, norm_zero]; norm_num
  have hH0 : lyapunovH (fun j ↦ (1 / (2 * (Lψ + Lω))) *
      ‖init.2 j - dψ j (scaledProx 1 (1 / (3 * (Lψ + Lω))) h yStar)‖ ^ 2) = 0 := by
    rw [lyapunovH_def, Fin.sum_univ_two, hm0_val 0]; norm_num
  have hz0_norm : ‖scaledProx 1 (1 / (3 * (Lψ + Lω))) h init.1 -
      scaledProx 1 (1 / (3 * (Lψ + Lω))) h yStar‖ ^ 2 = 25 / 18 := by
    change ‖scaledProx 1 γ h init.1 - xStar‖ ^ 2 = 25 / 18
    rw [hz0_val, show xStar = 0 from hprox_h0, sub_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    norm_num
  refine ⟨hLf_pos, hψ_conv, hω_conv, hψ_smooth, hω_smooth, hg, hh, hh_conv, hh_lip, htos,
    hz0_val, fun t x u hx hu ↦ ?_, fun t ↦ ?_⟩
  · have hbt := (hsad t x u hx hu).2
    rw [hH0, hy0] at hbt
    refine hbt.trans (le_of_eq ?_)
    dsimp only [Lf, γ, Lψ, Lω]
    ring
  · have hbt := (hobj t).2
    rw [hH0, hy0, hz0_norm] at hbt
    refine hbt.trans (le_of_eq ?_)
    dsimp only [Lf, γ, Lψ, Lω, βh]
    push_cast; field_simp; ring

end ErrataAndWitness

end Papers.arxiv_1806_07294

end

end

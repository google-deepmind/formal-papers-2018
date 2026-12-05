module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, "On the Fenchel Duality
   between Strong Convexity and Lipschitz Continuous Gradient", arXiv:1803.06573v1,
   https://arxiv.org/abs/1803.06573. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_06573.FenchelConjugate
public import Papers.arxiv_1803_06573.LipschitzGradient
public import Papers.arxiv_1803_06573.StrongConvexity

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Fenchel Duality Between Strong Convexity and Lipschitz Continuous Gradient

This module formalizes Section 2 (Theorem 1) and Section 7
(*Proof of Theorem 1*) of Xingyu Zhou, *On the Fenchel Duality between
Strong Convexity and Lipschitz Continuous Gradient* (`arXiv:1803.06573v1`), together with
concrete quadratic non-vacuity and sharpness witnesses on nontrivial real Hilbert spaces.

## Main declarations

* `Papers.arxiv_1803_06573.fenchel_conjugate_hasLipschitzGrad_of_strongConvexOn`: **Theorem 1(i)**
  — if `f : H → ℝ` on a real Hilbert space `H` is closed (`LowerSemicontinuous f`) and
  `μ`-strongly convex (`StrongConvexOn Set.univ μ f`) with `0 < μ`, then `f*(s)` is finite
  everywhere and `s ↦ (f*(s)).toReal` has `(1 / μ)`-Lipschitz continuous gradient on `H`.
* `Papers.arxiv_1803_06573.subdifferential_fenchelConjugate_strongMonotone_of_hasLipschitzGrad`:
  the intermediate subgradient strong-monotonicity step in the proof of **Theorem 1(ii)**.
* `Papers.arxiv_1803_06573.fenchel_conjugate_strongConvexOn_of_hasLipschitzGrad`:
  **Theorem 1(ii)** — if `f : H → ℝ` is convex (`ConvexOn ℝ Set.univ f`) with `L`-Lipschitz
  continuous gradient `g` and `0 < L`, then `s ↦ (f*(s)).toReal` is `(1 / L)`-strongly convex
  on `{s : H | f*(s) ≠ ⊤}`.
* `Papers.arxiv_1803_06573.fenchel_duality_strongConvex_lipschitzGrad`: combined statement of
  **Theorem 1(i)–(ii)**.
* `Papers.arxiv_1803_06573.fenchel_duality_quadratic_witness` and
  `Papers.arxiv_1803_06573.fenchel_duality_quadratic_sharpness`: non-vacuity and sharpness
  witnesses for `f(x) = (μ / 2) * ‖x‖ ^ 2` on any nontrivial real Hilbert space `H`.

## Source correspondence

* `ms.tex`, Section 2 (`Main Result`), Theorem 1
  (lines 86–93), and Section 7 (`Proof of Theorem 1`, lines 338–362).
-/

public section

namespace Papers.arxiv_1803_06573

open Filter InnerProductSpace Set TauCeti
open scoped RealInnerProductSpace Topology

section MainResult

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma flip_innerₗ_eq : (innerₗ H).flip = innerₗ H := by
  ext x y; simp [innerₗ_apply_apply]

omit [CompleteSpace H] in
private lemma exists_affine_minorant_of_strongConvexOn {μ : ℝ} {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) (hf_lsc : LowerSemicontinuous f) :
    ∃ (ℓ : H →L[ℝ] ℝ) (c : ℝ), ∀ z : H, ℓ z + c + (μ / 2) * ‖z‖ ^ 2 ≤ f z := by
  let g : H → ℝ := fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2
  have hg_conv : ConvexOn ℝ univ g := strongConvexOn_iff_convex.1 hf_sc
  have hg_lsc : LowerSemicontinuous g :=
    hf_lsc.add (continuous_const.mul (continuous_norm.pow 2)).neg.lowerSemicontinuous
  let gE : H → EReal := fun z ↦ (g z : EReal)
  have hepi : Convex ℝ {p : H × ℝ | gE p.1 ≤ p.2} := by
    simpa only [gE, mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hg_conv
  have hlsc_E : LowerSemicontinuous gE :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hg_lsc
      (fun _ _ h ↦ EReal.coe_le_coe_iff.2 h)
  have hlt : ((g 0 - 1 : ℝ) : EReal) < gE 0 :=
    EReal.coe_lt_coe_iff.2 (sub_one_lt (g 0))
  obtain ⟨ℓ, c, hle, _⟩ := exists_affine_le_of_lt hepi hlsc_E
    (fun _ ↦ EReal.coe_ne_bot _) hlt
  refine ⟨ℓ, c, fun z ↦ ?_⟩
  have hz := EReal.coe_le_coe_iff.1 (hle z)
  dsimp only [g] at hz
  linarith

private lemma exists_isMaxOn_tilted_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ) {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) (hf_lsc : LowerSemicontinuous f) (s : H) :
    ∃ x₀ : H, IsMaxOn (fun z ↦ ⟪s, z⟫ - f z) univ x₀ := by
  let φ : H → ℝ := fun z ↦ f z - ⟪s, z⟫
  obtain ⟨ℓ, c, hmin_aff⟩ := exists_affine_minorant_of_strongConvexOn hf_sc hf_lsc
  let B : ℝ := ‖ℓ‖ + ‖s‖
  have hbdd_pt : ∀ z : H, c - B ^ 2 / (2 * μ) ≤ φ z := fun z ↦ by
    have hℓ : -(‖ℓ‖ * ‖z‖) ≤ ℓ z := (abs_le.1 (ℓ.le_opNorm z)).1
    have hs : -(‖s‖ * ‖z‖) ≤ -⟪s, z⟫ := by
      have h1 := (abs_le.1 (abs_real_inner_le_norm s z)).2
      linarith
    have hsq : 0 ≤ (μ * ‖z‖ - B) ^ 2 / (2 * μ) := by positivity
    have hident : (μ / 2) * ‖z‖ ^ 2 - B * ‖z‖ + B ^ 2 / (2 * μ) =
        (μ * ‖z‖ - B) ^ 2 / (2 * μ) := by
      have hμne : μ ≠ 0 := hμ.ne'
      field_simp
      ring
    have hfz := hmin_aff z
    dsimp only [φ, B] at *
    linarith
  have hbdd : BddBelow (range φ) := ⟨c - B ^ 2 / (2 * μ), by rintro _ ⟨z, rfl⟩; exact hbdd_pt z⟩
  let m : ℝ := sInf (range φ)
  have hex_seq : ∀ n : ℕ, ∃ x : H, φ x < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (range_nonempty φ)
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨x, hy⟩
  classical
  choose u hu using hex_seq
  have hφ_sc : StrongConvexOn univ μ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hf_sc.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [φ, inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢
    linarith
  have hdiff_sq : ∀ n k : ℕ,
      ‖u n - u k‖ ^ 2 ≤ (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := fun n k ↦ by
    have hmid_le : m ≤ φ ((1 / 2 : ℝ) • u n + (1 / 2 : ℝ) • u k) :=
      csInf_le hbdd ⟨_, rfl⟩
    have hsc_mid := hφ_sc.2 (mem_univ (u n)) (mem_univ (u k))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hsc_mid
    have hn := hu n
    have hk := hu k
    have hnorm_sq : (μ / 8) * ‖u n - u k‖ ^ 2 ≤
        (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ 8 / μ)
    have hμne : μ ≠ 0 := hμ.ne'
    have hlhs : (8 / μ) * ((μ / 8) * ‖u n - u k‖ ^ 2) = ‖u n - u k‖ ^ 2 := by field_simp
    have hrhs : (8 / μ) * ((1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1))) =
        (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by ring
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (μ * ε ^ 2))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    have hk1 : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hinv_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hN_pos hn1
    have hinv_k : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hN_pos hk1
    have hsum_inv : 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by
      calc 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)
          ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hinv_n hinv_k
        _ = 2 / ((N : ℝ) + 1) := by ring
    have hlt_eps2 : (4 / μ) * (2 / ((N : ℝ) + 1)) < ε ^ 2 := by
      have h8 : 8 / (μ * ε ^ 2) < (N : ℝ) + 1 := lt_trans hN (lt_add_one _)
      have hmul : 8 < ε ^ 2 * (μ * ((N : ℝ) + 1)) := by
        have := (div_lt_iff₀ (by positivity)).1 h8
        linarith
      have hμne : μ ≠ 0 := hμ.ne'
      have hNne : (N : ℝ) + 1 ≠ 0 := by positivity
      rw [show (4 / μ) * (2 / ((N : ℝ) + 1)) = 8 / (μ * ((N : ℝ) + 1)) by field_simp; ring,
        div_lt_iff₀ (by positivity)]
      exact hmul
    have hsq : ‖u n - u k‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt ((hdiff_sq n k).trans (mul_le_mul_of_nonneg_left hsum_inv (by positivity)))
        hlt_eps2
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hφ_lsc : LowerSemicontinuous φ :=
    hf_lsc.add ((innerSL ℝ s).continuous.neg.lowerSemicontinuous)
  have hx₀_le_m : φ x₀ ≤ m := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have h1 : 1 < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).1 hN]
    have hinv_lt : 1 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hclosed : IsClosed {z : H | φ z ≤ m + 1 / ((N : ℝ) + 1)} :=
      hφ_lsc.isClosed_preimage (m + 1 / ((N : ℝ) + 1))
    have hmem : ∀ᶠ n in atTop, u n ∈ {z : H | φ z ≤ m + 1 / ((N : ℝ) + 1)} := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn1
      exact ((hu n).le).trans (by linarith)
    exact (hclosed.mem_of_tendsto hx₀ hmem).trans_lt (by linarith)
  refine ⟨x₀, fun z _ ↦ ?_⟩
  have hm_le : m ≤ φ z := csInf_le hbdd ⟨z, rfl⟩
  change ⟪s, z⟫ - f z ≤ ⟪s, x₀⟫ - f x₀
  dsimp only [φ] at hx₀_le_m hm_le
  linarith

/-- **Theorem 1(i)**: on a real Hilbert space `H`, if `f : H → ℝ` is closed
(`LowerSemicontinuous f`) and `μ`-strongly convex (`StrongConvexOn Set.univ μ f`) with `0 < μ`,
then:
1. `f*(s)` is finite everywhere on `H`,
2. `y ↦ (f*(y)).toReal` is Fréchet differentiable everywhere on `H`, and
3. `y ↦ (f*(y)).toReal` has `(1 / μ)`-Lipschitz continuous gradient on `H`. -/
theorem fenchel_conjugate_hasLipschitzGrad_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) (hf_lsc : LowerSemicontinuous f) :
    (∀ s : H, fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤ ∧
      fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊥) ∧
    HasLipschitzGrad (1 / μ)
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
      (gradient (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)) := by
  have hf_conv : ConvexOn ℝ univ f := hf_sc.convexOn (fun _ ↦ by positivity)
  have hex_max : ∀ s : H, ∃ x : H, IsMaxOn (fun z ↦ ⟪s, z⟫ - f z) univ x :=
    fun s ↦ exists_isMaxOn_tilted_of_strongConvexOn hμ hf_sc hf_lsc s
  choose xStar hxStar_max using hex_max
  have hxStar_sub : ∀ s : H, s ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) (xStar s) := by
    intro s
    have hmem := mem_subdifferential_fenchelConjugate_of_isMaxOn_sub (hxStar_max s)
    exact ((fenchel_conjugate_coe_reciprocity_tfae hf_conv hf_lsc (xStar s) s).out 3 2).1 hmem
  have hxStar_lip : ∀ s₁ s₂ : H, ‖xStar s₁ - xStar s₂‖ ≤ (1 / μ) * ‖s₁ - s₂‖ := by
    intro s₁ s₂
    have hsc_imp := sc_implies_norm_sub_le hf_sc (hxStar_sub s₂) (hxStar_sub s₁)
    have hmul := mul_le_mul_of_nonneg_left hsc_imp (by positivity : 0 ≤ 1 / μ)
    have hμne : μ ≠ 0 := hμ.ne'
    have hlhs : (1 / μ) * (μ * ‖xStar s₁ - xStar s₂‖) = ‖xStar s₁ - xStar s₂‖ := by field_simp
    linarith
  have hxStar_cont : Continuous xStar := by
    have hlip : LipschitzWith (Real.toNNReal (1 / μ)) xStar :=
      LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 / μ) (by positivity)]
        exact hxStar_lip s₁ s₂
    exact hlip.continuous
  obtain ⟨hfin, hgrad_at, hgrad_eq⟩ :=
    hasGradientAt_toReal_fenchelConjugate_of_continuous_argmax hxStar_cont hxStar_max
  refine ⟨hfin, ⟨by positivity, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩⟩
  · rw [hgrad_eq s]
    exact (hgrad_at s).hasFDerivAt
  · rw [hgrad_eq s₁, hgrad_eq s₂]
    exact hxStar_lip s₁ s₂

omit [CompleteSpace H] in
private lemma mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt {f : H → ℝ} {g : H → H}
    {x y : H} (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x ↔ y = g x := by
  rw [mem_subdifferential_coe_iff]
  refine ⟨fun hy ↦ ?_, (by
    rintro rfl z; rw [innerₗ_apply_apply, real_inner_comm]
    exact hf.add_inner_le_of_hasFDerivAt hd z)⟩
  have hinner : ∀ v : H, ⟪g x - y, v⟫ = 0 := fun v ↦ by
    let φ : ℝ → ℝ := fun t ↦ f (x + t • v) - t * ⟪y, v⟫
    have hmin : IsLocalMin φ 0 := Eventually.of_forall fun t ↦ by
      have hstep := hy (x + t • v)
      simp only [φ, zero_smul, add_zero, zero_mul, sub_zero, add_sub_cancel_left,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_comm v y] at hstep ⊢
      linarith
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hd
    have hderiv := (hf0.comp_hasDerivAt (0 : ℝ) hpath).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const ⟪y, v⟫)
    have hzero := IsLocalMin.hasDerivAt_eq_zero hmin hderiv
    simp only [innerSL_apply_apply, one_mul] at hzero
    rw [inner_sub_left, hzero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (g x - y)))).symm

omit [CompleteSpace H] in
private lemma mem_subdifferential_fenchelConjugate_coe_iff {f : H → ℝ} {g : H → H} {x y : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) y ↔
      g x = y := by
  have hsub : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
    (mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf hd).mpr rfl
  have hrec := mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := y)
    (fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub)
  rw [flip_innerₗ_eq] at hrec
  rw [hrec, mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf hd, eq_comm]

omit [CompleteSpace H] in
private lemma toReal_fenchelConjugate_coe_grad {f : H → ℝ} {g : H → H} {x : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x)).toReal = ⟪x, g x⟫ - f x := by
  have hsub : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
    (mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf hd).mpr rfl
  have heq := fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub
  simp only [innerₗ_apply_apply] at heq
  rw [heq, ← EReal.coe_sub, EReal.toReal_coe]

omit [CompleteSpace H] in
private lemma toReal_fenchelConjugate_grad_add_inner_add_sq_le
    {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L) (hf : ConvexOn ℝ univ f)
    (hLip : HasLipschitzGrad L f g) (x : H) {y : H}
    (hy : fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤) :
    (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x)).toReal + ⟪x, y - g x⟫ +
      (1 / (2 * L)) * ‖y - g x‖ ^ 2 ≤
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal := by
  let x' : H := x + (1 / L) • (y - g x)
  have hfy : ⟪x', y⟫ - (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal ≤ f x' := by
    have h := le_toReal_add_toReal_fenchelConjugate (innerₗ H)
      (f := fun z ↦ (f z : EReal)) (x := x') (EReal.coe_ne_top (f x')) hy
    simp only [innerₗ_apply_apply, EReal.toReal_coe] at h
    linarith
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq x x'
  rw [show x' - x = (1 / L) • (y - g x) from add_sub_cancel_left x _] at hdesc
  have heq_gx := toReal_fenchelConjugate_coe_grad hf (hLip.hasFDerivAt x)
  have hinner :
      ⟪x', y⟫ - ⟪g x, (1 / L) • (y - g x)⟫ =
        ⟪x, g x⟫ + ⟪x, y - g x⟫ + (1 / L) * ‖y - g x‖ ^ 2 := by
    have h1 : ⟪x', y⟫ = ⟪x, y⟫ + ⟪(1 / L) • (y - g x), y⟫ := inner_add_left x _ y
    have h2 :
        ⟪(1 / L) • (y - g x), y⟫ - ⟪g x, (1 / L) • (y - g x)⟫ = (1 / L) * ‖y - g x‖ ^ 2 := by
      rw [real_inner_comm ((1 / L) • (y - g x)) (g x), ← inner_sub_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have h3 : ⟪x, y⟫ = ⟪x, g x⟫ + ⟪x, y - g x⟫ := by rw [inner_sub_right]; ring
    linarith
  have hnorm : (L / 2) * ‖(1 / L) • (y - g x)‖ ^ 2 = (1 / (2 * L)) * ‖y - g x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hLne : L ≠ 0 := hL.ne'; field_simp
  have hhalves : (1 / L) * ‖y - g x‖ ^ 2 - (1 / (2 * L)) * ‖y - g x‖ ^ 2 =
      (1 / (2 * L)) * ‖y - g x‖ ^ 2 := by ring
  linarith

/-- Intermediate subgradient inequality in the proof of **Theorem 1(ii)** (Section 7):
if `f : H → ℝ` is convex with `L`-Lipschitz gradient `g` (`0 < L`), then for all `s_x, s_y : H`
and any `x ∈ ∂f*(s_x)`, `y ∈ ∂f*(s_y)`, `(1 / L) * ‖s_x - s_y‖ ^ 2 ≤ ⟪s_x - s_y, x - y⟫`. -/
theorem subdifferential_fenchelConjugate_strongMonotone_of_hasLipschitzGrad
    {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hLip : HasLipschitzGrad L f g)
    {s_x s_y x y : H}
    (hx : x ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s_x)
    (hy : y ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s_y) :
    (1 / L) * ‖s_x - s_y‖ ^ 2 ≤ ⟪s_x - s_y, x - y⟫ := by
  have h0 : LCGCond0 L g := lcgCond0_iff.2 hLip.lipschitz
  have h6 : LCGCond6 L g :=
    ((lcg_conditions_tfae_of_convexOn hL hf hLip.hasFDerivAt).out 1 7).1 h0
  have hgx : g x = s_x :=
    (mem_subdifferential_fenchelConjugate_coe_iff hf (hLip.hasFDerivAt x)).1 hx
  have hgy : g y = s_y :=
    (mem_subdifferential_fenchelConjugate_coe_iff hf (hLip.hasFDerivAt y)).1 hy
  simpa only [hgx, hgy] using lcgCond6_iff.1 h6 x y

omit [CompleteSpace H] in
/-- **Theorem 1(ii)**: on a real Hilbert space `H`, if `f : H → ℝ` is
convex (`ConvexOn ℝ Set.univ f`) and has `L`-Lipschitz continuous gradient `g` with `0 < L`,
then `s ↦ (f*(s)).toReal` is `(1 / L)`-strongly convex on `{s : H | f*(s) ≠ ⊤}`. -/
theorem fenchel_conjugate_strongConvexOn_of_hasLipschitzGrad
    {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hLip : HasLipschitzGrad L f g) :
    StrongConvexOn {s : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤} (1 / L)
      (fun s ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s).toReal) := by
  let fConj : H → EReal := fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))
  have hdom : Convex ℝ {y : H | fConj y ≠ ⊤} :=
    convex_setOf_ne_top (convex_epigraph_fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)))
  have hbot : ∀ y : H, fConj y ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ H) (x := 0) (EReal.coe_ne_top (f 0))
  refine ⟨hdom, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let w : H := a • y₁ + b • y₂
  have hw_top : fConj w ≠ ⊤ := hdom hy₁ hy₂ ha hb hab
  have hfw : ((fConj w).toReal : EReal) = fConj w := EReal.coe_toReal hw_top (hbot w)
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hex : ∃ x : H, (((fConj w).toReal - ε : ℝ) : EReal) < ((⟪x, w⟫ - f x : ℝ) : EReal) := by
    by_contra! hle
    exact not_lt_of_ge (fenchelConjugate_le (innerₗ H) fun x ↦ by
      simpa only [innerₗ_apply_apply, EReal.coe_sub] using hle x)
      (hfw ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε))
  obtain ⟨x, hx⟩ := hex
  rw [EReal.coe_lt_coe_iff] at hx
  have h₁ := toReal_fenchelConjugate_grad_add_inner_add_sq_le hL hf hLip x hy₁
  have h₂ := toReal_fenchelConjugate_grad_add_inner_add_sq_le hL hf hLip x hy₂
  have hgx := toReal_fenchelConjugate_coe_grad hf (hLip.hasFDerivAt x)
  change (fConj (g x)).toReal = ⟪x, g x⟫ - f x at hgx
  change (fConj (g x)).toReal + ⟪x, y₁ - g x⟫ + (1 / (2 * L)) * ‖y₁ - g x‖ ^ 2 ≤ (fConj y₁).toReal
    at h₁
  change (fConj (g x)).toReal + ⟪x, y₂ - g x⟫ + (1 / (2 * L)) * ‖y₂ - g x‖ ^ 2 ≤ (fConj y₂).toReal
    at h₂
  rw [hgx] at h₁ h₂
  have hw_sub : w - g x = a • (y₁ - g x) + b • (y₂ - g x) := by
    calc a • y₁ + b • y₂ - g x = a • y₁ + b • y₂ - (a + b) • g x := by rw [hab, one_smul]
      _ = a • (y₁ - g x) + b • (y₂ - g x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hvar :
      a * ‖y₁ - g x‖ ^ 2 + b * ‖y₂ - g x‖ ^ 2 - a * b * ‖y₁ - y₂‖ ^ 2 = ‖w - g x‖ ^ 2 := by
    let u₁ : H := y₁ - g x; let u₂ : H := y₂ - g x
    rw [hw_sub, show y₁ - y₂ = u₁ - u₂ by dsimp [u₁, u₂]; abel, norm_add_sq_real,
      norm_sub_sq_real u₁ u₂, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
    obtain rfl := eq_sub_of_add_eq' hab; ring
  have hcomb_inner : a * ⟪x, y₁ - g x⟫ + b * ⟪x, y₂ - g x⟫ = ⟪x, w - g x⟫ := by
    rw [hw_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hinner_xw : ⟪x, g x⟫ - f x + ⟪x, w - g x⟫ = ⟪x, w⟫ - f x := by rw [inner_sub_right]; ring
  have hsum_ab : a * (⟪x, g x⟫ - f x) + b * (⟪x, g x⟫ - f x) = ⟪x, g x⟫ - f x := by
    rw [← add_mul, hab, one_mul]
  have hnorm_lin :
      a * ((1 / (2 * L)) * ‖y₁ - g x‖ ^ 2) + b * ((1 / (2 * L)) * ‖y₂ - g x‖ ^ 2) =
        (1 / (2 * L)) * ‖w - g x‖ ^ 2 + a * b * ((1 / (2 * L)) * ‖y₁ - y₂‖ ^ 2) := by
    linear_combination (1 / (2 * L)) * hvar
  have hnn : 0 ≤ (1 / (2 * L)) * ‖w - g x‖ ^ 2 := by positivity
  have ha₁ := mul_le_mul_of_nonneg_left h₁ ha
  have hb₂ := mul_le_mul_of_nonneg_left h₂ hb
  rw [show (1 / L) / 2 = 1 / (2 * L) by ring]
  linarith

/-- **Theorem 1 (Fenchel Duality between Strong Convexity and Lipschitz
Continuous Gradient)**: combines parts `(i)` and `(ii)` on a real Hilbert space `H`. -/
theorem fenchel_duality_strongConvex_lipschitzGrad
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) {f₁ f₂ : H → ℝ} {g₂ : H → H}
    (hf₁_sc : StrongConvexOn univ μ f₁) (hf₁_lsc : LowerSemicontinuous f₁)
    (hf₂_conv : ConvexOn ℝ univ f₂) (hf₂_lip : HasLipschitzGrad L f₂ g₂) :
    HasLipschitzGrad (1 / μ)
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f₁ z : EReal)) y).toReal)
      (gradient (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f₁ z : EReal)) y).toReal)) ∧
    StrongConvexOn {s : H | fenchelConjugate (innerₗ H) (fun z ↦ (f₂ z : EReal)) s ≠ ⊤} (1 / L)
      (fun s ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f₂ z : EReal)) s).toReal) :=
  ⟨(fenchel_conjugate_hasLipschitzGrad_of_strongConvexOn hμ hf₁_sc hf₁_lsc).2,
    fenchel_conjugate_strongConvexOn_of_hasLipschitzGrad hL hf₂_conv hf₂_lip⟩

end MainResult

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Intended-domain non-vacuity witness for Theorem 1**: for any `0 < μ`, the quadratic
function `f(x) = (μ / 2) * ‖x‖ ^ 2` on a real Hilbert space `H` is continuous, `μ`-strongly
convex, and `μ`-smooth with gradient `x ↦ μ • x`, and its Fenchel conjugate has `(1 / μ)`-Lipschitz
gradient and `(1 / μ)`-strong convexity. -/
theorem fenchel_duality_quadratic_witness {μ : ℝ} (hμ : 0 < μ) :
    let f : H → ℝ := fun x ↦ (μ / 2) * ‖x‖ ^ 2
    let g : H → H := fun x ↦ μ • x
    StrongConvexOn univ μ f ∧ LowerSemicontinuous f ∧
    ConvexOn ℝ univ f ∧ HasLipschitzGrad μ f g ∧
    HasLipschitzGrad (1 / μ)
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
      (gradient (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)) ∧
    StrongConvexOn {s : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤} (1 / μ)
      (fun s ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s).toReal) := by
  intro f g
  have hsc : StrongConvexOn univ μ f := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun x : H ↦ f x - μ / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x; simp [f]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hlsc : LowerSemicontinuous f :=
    (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous
  have hconv : ConvexOn ℝ univ f := hsc.convexOn (fun _ ↦ by positivity)
  have hlip : HasLipschitzGrad μ f g := by
    refine ⟨hμ.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasFDerivAt (fun z : H ↦ (μ / 2) * ‖z‖ ^ 2) ((μ / 2) • (2 • innerSL ℝ x)) x :=
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (μ / 2)
      refine hd.congr_fderiv ?_
      ext v
      simp only [g, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ.le]
  obtain ⟨hgrad_conj, hsc_conj⟩ :=
    fenchel_duality_strongConvex_lipschitzGrad hμ hμ hsc hlsc hconv hlip
  exact ⟨hsc, hlsc, hconv, hlip, hgrad_conj, hsc_conj⟩

omit [CompleteSpace H] in
private lemma fenchelConjugate_half_mul_norm_sq {μ : ℝ} (hμ : 0 < μ) (y : H) :
    fenchelConjugate (innerₗ H) (fun z : H ↦ (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y =
      (((1 / (2 * μ)) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  let x : H := (1 / μ) • y
  let f : H → ℝ := fun z ↦ (μ / 2) * ‖z‖ ^ 2
  have hsc : StrongConvexOn univ μ f := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun z : H ↦ f z - μ / 2 * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext z; simp [f]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hconv : ConvexOn ℝ univ f := hsc.convexOn (fun _ ↦ by positivity)
  have hd : HasFDerivAt f (innerSL ℝ (μ • x)) x := by
    have h1 : HasFDerivAt f ((μ / 2) • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (μ / 2)
    refine h1.congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hgx : μ • x = y := by dsimp only [x]; rw [smul_smul, mul_one_div_cancel hμ.ne', one_smul]
  have hsub : (μ • x) ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
    (mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconv hd).mpr rfl
  have heq := fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub
  simp only [innerₗ_apply_apply] at heq
  rw [hgx] at heq
  rw [heq, ← EReal.coe_sub]
  congr 1
  dsimp only [f, x]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hμ), mul_pow]
  have hμne : μ ≠ 0 := hμ.ne'
  field_simp
  ring

/-- **Sharpness witness for Theorem 1**: on any nontrivial real Hilbert space `H`, for
`f(x) = (μ / 2) * ‖x‖ ^ 2` (`0 < μ`), the dual strong-convexity modulus `1 / μ` cannot be
improved to any `m > 1 / μ`, and the dual Lipschitz constant `1 / μ` cannot be improved to any
`L' < 1 / μ`. -/
theorem fenchel_duality_quadratic_sharpness [Nontrivial H] {μ : ℝ} (hμ : 0 < μ) :
    let f : H → ℝ := fun x ↦ (μ / 2) * ‖x‖ ^ 2
    (∀ m : ℝ, 1 / μ < m →
      ¬ StrongConvexOn {s : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤} m
        (fun s ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s).toReal)) ∧
    (∀ L' : ℝ, L' < 1 / μ →
      ¬ HasLipschitzGrad L'
        (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
        (gradient (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal))) := by
  intro f
  have hconj : ∀ y : H, fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y =
      (((1 / (2 * μ)) * ‖y‖ ^ 2 : ℝ) : EReal) :=
    fun y ↦ fenchelConjugate_half_mul_norm_sq hμ y
  have hdom : {s : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤} = univ := by
    ext s
    simp only [mem_ofPred_eq, hconj s, ne_eq, EReal.coe_ne_top, not_false_eq_true, mem_univ]
  have heq : (fun y : H ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) =
      fun y : H ↦ (1 / (2 * μ)) * ‖y‖ ^ 2 := by
    ext y; simp only [hconj y, EReal.toReal_coe]
  refine ⟨fun m hm hsc ↦ ?_, fun L' hL' hlip ↦ ?_⟩
  · rw [hdom, heq] at hsc
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hineq := hsc.2 (mem_univ (0 : H)) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_zero, zero_add, zero_sub, norm_neg, smul_eq_mul, norm_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hineq
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have h1 : (1 / (2 * μ)) * (1 / 2 * ‖v‖) ^ 2 = (1 / (8 * μ)) * ‖v‖ ^ 2 := by ring
    have h2 :
        1 / 2 * ((1 / (2 * μ)) * (0 : ℝ) ^ 2) + 1 / 2 * ((1 / (2 * μ)) * ‖v‖ ^ 2) -
          1 / 2 * (1 / 2) * (m / 2 * ‖v‖ ^ 2) = (1 / (4 * μ) - m / 8) * ‖v‖ ^ 2 := by ring
    rw [h1, h2] at hineq
    have hcoef : 1 / (8 * μ) ≤ 1 / (4 * μ) - m / 8 := le_of_mul_le_mul_right hineq hv_sq
    have hμne : μ ≠ 0 := hμ.ne'
    have heq' : 8 * (1 / (4 * μ) - 1 / (8 * μ)) = 1 / μ := by field_simp; ring
    linarith
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hgrad_0 : gradient
        (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) 0 = 0 := by
      rw [heq]
      have hd : HasFDerivAt (fun z : H ↦ (1 / (2 * μ)) * ‖z‖ ^ 2)
          ((1 / (2 * μ)) • (2 • innerSL ℝ (0 : H))) 0 :=
        ((hasStrictFDerivAt_norm_sq (0 : H)).hasFDerivAt).const_smul (1 / (2 * μ))
      have hd0 : HasFDerivAt (fun z : H ↦ (1 / (2 * μ)) * ‖z‖ ^ 2)
          (InnerProductSpace.toDual ℝ H 0) 0 := by
        refine hd.congr_fderiv ?_
        ext w; simp
      rw [hd0.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
    have hgrad_v : gradient
        (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) v =
        (1 / μ) • v := by
      rw [heq]
      have hd : HasFDerivAt (fun z : H ↦ (1 / (2 * μ)) * ‖z‖ ^ 2)
          ((1 / (2 * μ)) • (2 • innerSL ℝ v)) v :=
        ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_smul (1 / (2 * μ))
      have hdv : HasFDerivAt (fun z : H ↦ (1 / (2 * μ)) * ‖z‖ ^ 2)
          (InnerProductSpace.toDual ℝ H ((1 / μ) • v)) v := by
        refine hd.congr_fderiv ?_
        ext w
        simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
          real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        have hμne : μ ≠ 0 := hμ.ne'
        field_simp
      rw [hdv.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
    have hlip_v0 := hlip.lipschitz v 0
    rw [hgrad_v, hgrad_0, sub_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hlip_v0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith

end Witnesses

end Papers.arxiv_1803_06573
